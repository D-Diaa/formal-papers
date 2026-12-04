module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Quotient
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic

/-!
# Simultaneous Modular Curve `Y₁(M; q)` over General Bases

This module constructs the simultaneous modular curve `Y₁(M; q)` over an arbitrary base scheme `B`
and over `Spec R` for any commutative ring `R`, proving its moduli representability, structural
properties (finiteness, étaleness, surjectivity, affineness, smoothness), base-change and quotient
compatibility, and commuting `(ZMod q)ˣ`-deck and `(ZMod M)ˣ`-diamond actions, under standard Lean
axioms:

1. **Generic `Y₁(M)` over `Spec R`**: defines `Y1Ring R M`, `Y1Field R M`, and the `R`-algebra
   diamond automorphisms `yOneDiamondCoordAlgAut` and `yOneDiamondAlgAut`, matching
   `ModCurveCoordRing`, `ModCurveFunctionField`, and `modCurveDiamondAut` for `R = ZMod ℓ`.
2. **Simultaneous curve `Y₁(M; q)`**: defines `yOneSimObj B M q` representing
   `[Γ₁(q)] ⊗ [Γ₁(M)]_naive` (and `[Γ₁(q)] ⊗ [Γ₁(M)]` when `M` is invertible on `B`), with
   forgetful projection `yOneSimForget B M q : yOneSimObj B M q ⟶ EllObj.yOne B M`. Proves
   finiteness, étaleness, surjectivity, affineness, and smoothness, and finiteness of the
   coordinate ring map `yOneSimForgetCoordHom`.
3. **Base-change and quotient compatibility**: proves `yOneBaseChangeIsPullback` and
   `yOneSimBaseChangeIsPullback`, deducing the `S`-algebra isomorphism
   `S ⊗[R] yOneSimCoordRing R M q ≃ₐ[S] yOneSimCoordRing S M q` and the quotient isomorphism
   `yOneSimCoordRing R M q ⧸ I.map (algebraMap R _) ≃ₐ[R ⧸ I] yOneSimCoordRing (R ⧸ I) M q`.
4. **Deck and diamond actions**: constructs the commuting `(ZMod q)ˣ`-deck automorphisms
   `yOneSimDeckEllIso` (fixing `Y₁(M)`) and `(ZMod M)ˣ`-diamond automorphisms
   `yOneSimDiamondEllIso` (covering `yOneDiamondEllIso`), and their coordinate-ring counterparts
   `yOneSimDeckCoordAut` and `yOneSimDiamondCoordAut`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 2–4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 5–7.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase

/-! ### 1. Generic `Y₁(M)` over `Spec R` and Compatibility with `ModCurveCoordRing` -/

section GenericY1

/-- Global coordinate ring `Γ((EllObj.yOne (Spec R) M).base, ⊤)` over any commutative ring `R`. -/
noncomputable abbrev Y1Ring (R : Type) [CommRing R] (M : ℕ) [NeZero M] : Type _ :=
  Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)

/-- Function field `FractionRing (Y1Ring R M)` of `Y₁(M)` over `R`. -/
noncomputable abbrev Y1Field (R : Type) [CommRing R] (M : ℕ) [NeZero M] : Type _ :=
  FractionRing (Y1Ring R M)

/-- Canonical `R`-algebra structure on `Y1Ring R M` induced by `structureMap`. -/
@[instance_reducible]
noncomputable instance instAlgebraY1Ring (R : Type) [CommRing R] (M : ℕ) [NeZero M] :
    Algebra R (Y1Ring R M) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫
    (EllObj.yOne (Spec (.of R)) M).structureMap.appTop).hom.toAlgebra

/-- `R`-algebra diamond automorphism of `Y1Ring R M`. -/
noncomputable def yOneDiamondCoordAlgAut (R : Type) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) : Y1Ring R M ≃ₐ[R] Y1Ring R M :=
  AlgEquiv.ofRingEquiv (f := yOneDiamondCoordAut R M h4 u)
    (yOneDiamondCoordAut_structureMap R M h4 u)

/-- `R`-algebra diamond automorphism of `Y1Field R M`. -/
noncomputable def yOneDiamondAlgAut (R : Type) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (Y1Ring R M)] (u : (ZMod M)ˣ) : Y1Field R M ≃ₐ[R] Y1Field R M :=
  AlgEquiv.ofRingEquiv (f := yOneDiamondFuncAut R M h4 u) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply R (Y1Ring R M) (Y1Field R M)]
    change fractionRingRingEquiv (yOneDiamondCoordAut R M h4 u)
        (algebraMap (Y1Ring R M) (Y1Field R M)
          (((Scheme.ΓSpecIso (.of R)).inv ≫
            (EllObj.yOne (Spec (.of R)) M).structureMap.appTop).hom c)) = _
    rw [fractionRingRingEquiv_algebraMap, yOneDiamondCoordAut_structureMap R M h4 u c]
    rfl

@[simp]
theorem yOneDiamondAlgAut_algebraMap (R : Type) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (Y1Ring R M)] (u : (ZMod M)ˣ) (a : Y1Ring R M) :
    yOneDiamondAlgAut R M h4 u (algebraMap (Y1Ring R M) (Y1Field R M) a) =
      algebraMap (Y1Ring R M) (Y1Field R M) (yOneDiamondCoordAlgAut R M h4 u a) := by
  change fractionRingRingEquiv (yOneDiamondCoordAut R M h4 u)
      (algebraMap (Y1Ring R M) (Y1Field R M) a) = _
  rw [fractionRingRingEquiv_algebraMap]
  rfl

@[simp]
theorem yOneDiamondAlgAut_one (R : Type) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (Y1Ring R M)] :
    yOneDiamondAlgAut R M h4 1 = 1 := by
  ext x
  change yOneDiamondFuncAut R M h4 1 x = x
  rw [yOneDiamondFuncAut_one]; rfl

theorem yOneDiamondAlgAut_mul (R : Type) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (Y1Ring R M)] (u v : (ZMod M)ˣ) :
    yOneDiamondAlgAut R M h4 (u * v) =
      yOneDiamondAlgAut R M h4 u * yOneDiamondAlgAut R M h4 v := by
  ext x
  change yOneDiamondFuncAut R M h4 (u * v) x =
    yOneDiamondFuncAut R M h4 u (yOneDiamondFuncAut R M h4 v x)
  rw [yOneDiamondFuncAut_mul]; rfl

@[simp]
theorem yOneDiamondAlgAut_inv (R : Type) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (Y1Ring R M)] (u : (ZMod M)ˣ) :
    yOneDiamondAlgAut R M h4 u⁻¹ = (yOneDiamondAlgAut R M h4 u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← yOneDiamondAlgAut_mul, inv_mul_cancel, yOneDiamondAlgAut_one]

/-- Over `ZMod ℓ`, `yOneDiamondAlgAut` agrees with `modCurveDiamondAut`. -/
@[simp]
theorem yOneDiamondAlgAut_zmod_eq (M ℓ : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)] (u : (ZMod M)ˣ) :
    yOneDiamondAlgAut (ZMod ℓ) M h4 u = modCurveDiamondAut M ℓ h4 u := by
  ext x
  rfl

/-- Converting `IsUnit (n : R)` into residue-field invertibility on `Spec R`. -/
theorem natCast_residueField_ne_zero_of_isUnit {R : Type*} [CommRing R] {n : ℕ}
    (hn : IsUnit (n : R)) (b : Spec (.of R)) :
    (n : (Spec (.of R)).residueField b) ≠ 0 := by
  let hring : R →+* (Spec (.of R)).residueField b :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ ((Spec (.of R)).fromSpecResidueField b).appTop ≫
      (Scheme.ΓSpecIso _).hom).hom
  have hne : hring (n : R) ≠ 0 := (hn.map hring).ne_zero
  simpa [map_natCast] using hne

end GenericY1

/-! ### 2. Simultaneous Modular Curve `Y₁(M; q)` over `B` and `Spec R` -/

section SimultaneousCurve

universe u

/-- Composition law for `EllipticCurveGeom.pointsPullback` along arrows of `EllObj B`. -/
theorem pointsPullback_comp_ellObj {B : Scheme.{u}} {X Y Z : EllObj B}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P) =
      EllipticCurveGeom.pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P := by
  refine (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_
  have h1 := EllipticCurveGeom.pointsPullback_left_comp f.isPullback f.zero_total
    (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P)
  have h2 := EllipticCurveGeom.pointsPullback_left_comp g.isPullback g.zero_total P
  rw [EllObj.comp_total, EllObj.comp_base, ← Category.assoc, h1, Category.assoc, h2,
    Category.assoc]

/-- `EllObj.yOnePoint` is the pullback of `EllObj.universalTatePoint` along `EllObj.yOneι`. -/
theorem yOnePoint_eq_pullback_universalTate {B : Scheme.{u}} {M : ℕ} [NeZero M] (h4 : 4 ≤ M) :
    EllObj.yOnePoint (B := B) (N := M) =
      EllipticCurveGeom.pointsPullback (EllObj.yOneι B M).isPullback
        (EllObj.yOneι B M).zero_total (EllObj.universalTatePoint B) := by
  have hid : EllipticCurveGeom.pointsPullback
      (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).isPullback
      (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).zero_total
      (EllObj.universalTatePoint B) = EllObj.yOnePoint (B := B) (N := M) :=
    (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 (𝟙 _)).symm.trans
      (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4)
  rw [← hid]
  refine (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_
  have h2 := EllipticCurveGeom.pointsPullback_left_comp
    (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).isPullback
    (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).zero_total
    (EllObj.universalTatePoint B)
  simpa [EllObj.comp_total, EllObj.comp_base, EllObj.id_total, EllObj.id_base] using h2

variable (B : Scheme.{u}) (M q : ℕ) [NeZero M]

/-- **The simultaneous modular curve `Y₁(M; q)`** over `B`, as an object of `Ell/B`: the base
change of the universal elliptic curve over `Y₁(M)` to the scheme of points of Drinfeld exact order
`q`. For `4 ≤ M`, it represents `[Γ₁(q)] ⊗ [Γ₁(M)]_naive` (and `[Γ₁(q)] ⊗ [Γ₁(M)]` when `M` is
invertible on `B`). -/
@[expose]
noncomputable def yOneSimObj : EllObj B :=
  (EllObj.yOne B M).baseChangeFunctor.obj
    ((ModuliProblem.gammaOneRelRepData B q).rep (EllObj.yOne B M))

/-- The forgetful arrow `yOneSimObj B M q ⟶ EllObj.yOne B M` forgetting the exact-order-`q`
point. -/
noncomputable def yOneSimForget : yOneSimObj B M q ⟶ EllObj.yOne B M :=
  (EllObj.yOne B M).baseChangeFunctorHom
    ((ModuliProblem.gammaOneRelRepData B q).rep (EllObj.yOne B M))

@[simp]
theorem yOneSimForget_base :
    (yOneSimForget B M q).base =
      ((ModuliProblem.gammaOneRelRepData B q).rep (EllObj.yOne B M)).hom :=
  EllObj.baseChangeFunctorHom_base _

@[simp]
theorem yOneSimObj_structureMap :
    (yOneSimObj B M q).structureMap =
      (yOneSimForget B M q).base ≫ (EllObj.yOne B M).structureMap :=
  (yOneSimForget B M q).base_structureMap.symm

/-- For `4 ≤ M`, `yOneSimObj B M q` represents `[Γ₁(q)] ⊗ [Γ₁(M)]_naive` over `Ell/B`. -/
noncomputable def yOneSimRepresentableByNaive (h4 : 4 ≤ M) :
    (ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOneNaive B M).RepresentableBy
      (yOneSimObj B M q) :=
  (ModuliProblem.gammaOneRelRepData B q).tensorRepresentableBy
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4)

/-- For `4 ≤ M` with `M` invertible on `B`, `yOneSimObj B M q` represents `[Γ₁(q)] ⊗ [Γ₁(M)]`. -/
noncomputable def yOneSimRepresentableBy (hM : ∀ b : B, (M : B.residueField b) ≠ 0)
    (h4 : 4 ≤ M) :
    (ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M).RepresentableBy
      (yOneSimObj B M q) :=
  (ModuliProblem.gammaOneRelRepData B q).tensorRepresentableBy
    (ModuliProblem.gammaOneRepresentableBy (B := B) (hN := hM) h4)

/-- The universal exact-order-`M` point on `yOneSimObj B M q`, pulled back from `Y₁(M)`. -/
noncomputable def yOneSimPointM :
    𝟙_ (Over (yOneSimObj B M q).base) ⟶ Over.mk (yOneSimObj B M q).curve.structureMap :=
  EllipticCurveGeom.pointsPullback (yOneSimForget B M q).isPullback
    (yOneSimForget B M q).zero_total EllObj.yOnePoint

theorem yOneSimPointM_eq_pointsPullback :
    yOneSimPointM B M q =
      EllipticCurveGeom.pointsPullback (yOneSimForget B M q).isPullback
        (yOneSimForget B M q).zero_total EllObj.yOnePoint := by
  rfl

/-- The universal exact-order-`q` point on `yOneSimObj B M q`. -/
noncomputable def yOneSimPointQ :
    𝟙_ (Over (yOneSimObj B M q).base) ⟶ Over.mk (yOneSimObj B M q).curve.structureMap :=
  (ModuliProblem.gammaOneEquiv (yOneSimObj B M q)
    ((ModuliProblem.gammaOneRelRepData B q).universal (EllObj.yOne B M))).1

theorem isOfNaiveExactOrder_yOneSimPointM :
    (yOneSimObj B M q).curve.IsOfNaiveExactOrder (yOneSimPointM B M q) M :=
  EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback
    (yOneSimForget B M q).isPullback (yOneSimForget B M q).zero_total

theorem isOfExactOrder_yOneSimPointQ :
    (yOneSimObj B M q).curve.IsOfExactOrder (yOneSimPointQ B M q) q :=
  (ModuliProblem.gammaOneEquiv (yOneSimObj B M q)
    ((ModuliProblem.gammaOneRelRepData B q).universal (EllObj.yOne B M))).2

theorem yOneSimPointM_eq_pullback_universalTate (h4 : 4 ≤ M) :
    yOneSimPointM B M q =
      EllipticCurveGeom.pointsPullback
        (yOneSimForget B M q ≫ EllObj.yOneι B M).isPullback
        (yOneSimForget B M q ≫ EllObj.yOneι B M).zero_total
        (EllObj.universalTatePoint B) := by
  rw [yOneSimPointM, yOnePoint_eq_pullback_universalTate h4, pointsPullback_comp_ellObj]

end SimultaneousCurve

section SimultaneousCurveUniversal

universe u

/-- **Universal property of `Y₁(M; q)` in terms of points**: for `4 ≤ M`, an elliptic curve
`X = (E/S)` over `B` equipped with an `S`-point `P` of naive exact order `M` and an `S`-point `Q`
of Drinfeld exact order `q` admits a unique arrow `k : X ⟶ yOneSimObj B M q` pulling back the
universal points `(yOneSimPointM, yOneSimPointQ)` to `(P, Q)`. -/
theorem existsUnique_hom_yOneSim {B : Scheme.{u}} {M q : ℕ} [NeZero M] (h4 : 4 ≤ M)
    {X : EllObj B}
    {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    {Q : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hP : X.curve.IsOfNaiveExactOrder P M) (hQ : X.curve.IsOfExactOrder Q q) :
    ∃! k : X ⟶ yOneSimObj B M q,
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointM B M q) = P ∧
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointQ B M q) = Q := by
  let R := yOneSimRepresentableByNaive B M q h4
  let αQ : (ModuliProblem.gammaOne B q).obj (op X) := (ModuliProblem.gammaOneEquiv X).symm ⟨Q, hQ⟩
  let αP : (ModuliProblem.gammaOneNaive B M).obj (op X) :=
    (ModuliProblem.naiveLevelEquiv X).symm
      ⟨(zmodMonoidHomEquiv M _).symm ⟨P, hP.pow_eq_one⟩,
        EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
          rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]; exact hP)⟩
  let α : (ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOneNaive B M).obj (op X) := (αQ, αP)
  have hcomp_M (k : X ⟶ yOneSimObj B M q) :
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointM B M q) =
        (ModuliProblem.naiveLevelEquiv X ((R.homEquiv k).2)).1 (.ofAdd 1) := by
    rw [yOneSimPointM_eq_pullback_universalTate B M q h4, pointsPullback_comp_ellObj]
    have hR : (R.homEquiv k).2 =
        (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv
          (k ≫ yOneSimForget B M q) :=
      congrArg Prod.snd (ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv _ _ k)
    rw [hR, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4]
    exact (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr (by simp [Category.assoc])
  have hcomp_Q (k : X ⟶ yOneSimObj B M q) :
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointQ B M q) =
        (ModuliProblem.gammaOneEquiv X ((R.homEquiv k).1)).1 := by
    have hR : (R.homEquiv k).1 =
        (ModuliProblem.gammaOne B q).map (X := op (yOneSimObj B M q)) k.op
          ((ModuliProblem.gammaOneRelRepData B q).universal (EllObj.yOne B M)) :=
      congrArg Prod.fst (ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv _ _ k)
    rw [hR]
    exact (ModuliProblem.gammaOneEquiv_map
      (B := B) (N := q) (X := X) (Y := yOneSimObj B M q) k
      ((ModuliProblem.gammaOneRelRepData B q).universal (EllObj.yOne B M))).symm
  refine ⟨R.homEquiv.symm α, ?_, fun k ⟨hkP, hkQ⟩ ↦ R.homEquiv.injective ?_⟩
  · constructor
    · rw [hcomp_M, R.homEquiv.apply_symm_apply α]
      simp only [α, αP, Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]
    · rw [hcomp_Q, R.homEquiv.apply_symm_apply α]
      simp [α, αQ]
  · rw [R.homEquiv.apply_symm_apply α]
    refine Prod.ext ?_ ?_
    · apply (ModuliProblem.gammaOneEquiv X).injective
      apply Subtype.ext
      rw [← hcomp_Q k, hkQ]; simp [α, αQ]
    · apply (ModuliProblem.naiveLevelEquiv X).injective
      apply Subtype.ext
      apply (zmodMonoidHomEquiv M _).injective
      apply Subtype.ext
      rw [coe_zmodMonoidHomEquiv_apply, coe_zmodMonoidHomEquiv_apply, ← hcomp_M k, hkP]
      simp only [α, αP, Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

section SimultaneousCurveProps

variable (B : Scheme.{u}) (M q : ℕ) [NeZero M]

/-- The forgetful morphism `Y₁(M; q) ⟶ Y₁(M)` is finite for `q ≠ 0`. -/
instance isFinite_yOneSimForget_base [NeZero q] : IsFinite (yOneSimForget B M q).base := by
  rw [yOneSimForget_base]
  exact ((ModuliProblem.RelRepData.hasProperty_iff _).mp
    (ModuliProblem.hasProperty_isFinite_gammaOneRelRepData B q)) (EllObj.yOne B M)

/-- Where `q` is invertible on `B`, the moduli problem `[Γ₁(q)]` is étale over `Ell/B`. -/
theorem hasProperty_etale_gammaOneRelRepData [NeZero q]
    (hq : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (ModuliProblem.gammaOneRelRepData B q).HasProperty @Etale :=
  ((ModuliProblem.gammaOneRelRepData B q).hasProperty_iff_of_iso
    (ModuliProblem.gammaOneNaiveRelRepData (B := B) (N := q))
    (asIso (ModuliProblem.gammaOneToGammaOneNaive B q hq)) @Etale).mpr
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hq)

/-- Where `q` is invertible on `B`, the moduli problem `[Γ₁(q)]` is surjective over `Ell/B`. -/
theorem hasProperty_surjective_gammaOneRelRepData [NeZero q]
    (hq : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (ModuliProblem.gammaOneRelRepData B q).HasProperty @Surjective :=
  ((ModuliProblem.gammaOneRelRepData B q).hasProperty_iff_of_iso
    (ModuliProblem.gammaOneNaiveRelRepData (B := B) (N := q))
    (asIso (ModuliProblem.gammaOneToGammaOneNaive B q hq)) @Surjective).mpr
    (ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData hq)

/-- The forgetful morphism `Y₁(M; q) ⟶ Y₁(M)` is étale when `q` is invertible on `B`. -/
theorem etale_yOneSimForget_base [NeZero q] (hq : ∀ b : B, (q : B.residueField b) ≠ 0) :
    Etale (yOneSimForget B M q).base := by
  rw [yOneSimForget_base]
  exact ((ModuliProblem.RelRepData.hasProperty_iff _).mp
    (hasProperty_etale_gammaOneRelRepData B q hq)) (EllObj.yOne B M)

/-- The forgetful morphism `Y₁(M; q) ⟶ Y₁(M)` is surjective when `q` is invertible on `B`. -/
theorem surjective_yOneSimForget_base [NeZero q] (hq : ∀ b : B, (q : B.residueField b) ≠ 0) :
    Surjective (yOneSimForget B M q).base := by
  rw [yOneSimForget_base]
  exact ((ModuliProblem.RelRepData.hasProperty_iff _).mp
    (hasProperty_surjective_gammaOneRelRepData B q hq)) (EllObj.yOne B M)

/-- `Y₁(M; q)` is affine over `B` when `M` is invertible on `B` and `q ≠ 0`. -/
theorem isAffineHom_yOneSim_structureMap [NeZero q]
    (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    IsAffineHom (yOneSimObj B M q).structureMap := by
  have := EllObj.isAffineHom_yOne_structureMap B M hM
  rw [yOneSimObj_structureMap]
  infer_instance

/-- `Y₁(M; q)` is affine when `B` is affine, `M` is invertible on `B`, and `q ≠ 0`. -/
theorem isAffine_yOneSim_base [IsAffine B] [NeZero q]
    (hM : ∀ b : B, (M : B.residueField b) ≠ 0) :
    IsAffine (yOneSimObj B M q).base :=
  have := isAffineHom_yOneSim_structureMap B M q hM
  isAffine_of_isAffineHom (yOneSimObj B M q).structureMap

/-- `Y₁(M; q)` is smooth over `B` when `4 ≤ M`, `q ≠ 0`, and `M, q` are invertible on `B`. -/
theorem smooth_yOneSim_structureMap [NeZero q] (h4 : 4 ≤ M)
    (hM : ∀ b : B, (M : B.residueField b) ≠ 0) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) :
    Smooth (yOneSimObj B M q).structureMap := by
  have := etale_yOneSimForget_base B M q hq
  have := EllObj.smooth_yOne_structureMap B M hM h4
  rw [yOneSimObj_structureMap]
  infer_instance

end SimultaneousCurveProps

/-- Coordinate ring `Γ((yOneSimObj (Spec R) M q).base, ⊤)` over a commutative ring `R`. -/
noncomputable abbrev yOneSimCoordRing (R : Type) [CommRing R] (M q : ℕ) [NeZero M] : Type _ :=
  Γ((yOneSimObj (Spec (.of R)) M q).base, ⊤)

/-- Canonical `R`-algebra structure on `yOneSimCoordRing R M q`. -/
@[instance_reducible]
noncomputable instance instAlgebraY1SimCoordRing (R : Type) [CommRing R] (M q : ℕ) [NeZero M] :
    Algebra R (yOneSimCoordRing R M q) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫
    (yOneSimObj (Spec (.of R)) M q).structureMap.appTop).hom.toAlgebra

/-- The forgetful `R`-algebra homomorphism `Y1Ring R M →ₐ[R] yOneSimCoordRing R M q`. -/
noncomputable def yOneSimForgetCoordHom (R : Type) [CommRing R] (M q : ℕ) [NeZero M] :
    Y1Ring R M →ₐ[R] yOneSimCoordRing R M q where
  toRingHom := (yOneSimForget (Spec (.of R)) M q).base.appTop.hom
  commutes' r := by
    change (yOneSimForget (Spec (.of R)) M q).base.appTop.hom
        ((EllObj.yOne (Spec (.of R)) M).structureMap.appTop.hom
          ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
      (yOneSimObj (Spec (.of R)) M q).structureMap.appTop.hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      (yOneSimForget (Spec (.of R)) M q).base_structureMap]

/-- `yOneSimCoordRing R M q` is a finite `Y1Ring R M`-module when `IsUnit (M : R)` and `q ≠ 0`. -/
theorem finite_yOneSimForgetCoordHom (R : Type) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (hM : IsUnit (M : R)) :
    (yOneSimForgetCoordHom R M q).toRingHom.Finite := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hM
  have : IsAffine (EllObj.yOne (Spec (.of R)) M).base := EllObj.isAffine_yOne_base _ M hM'
  exact (yOneSimForget (Spec (.of R)) M q).base.finite_appTop

end SimultaneousCurveUniversal

/-! ### 3. Base-Change and Quotient Compatibility for `Y₁(M)` and `Y₁(M; q)` -/

section BaseChangeCompatibility

universe u

/-- Pushing an object of `Ell/B'` forward to `Ell/B` along `f : B' ⟶ B`. -/
@[expose]
def ellObjPushforward {B' B : Scheme.{u}} (f : B' ⟶ B) : EllObj B' ⥤ EllObj B where
  obj X := ⟨X.base, X.structureMap ≫ f, X.curve⟩
  map φ :=
    { base := φ.base
      base_structureMap := by rw [← Category.assoc, φ.base_structureMap]
      total := φ.total
      isPullback := φ.isPullback
      zero_total := φ.zero_total }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pulling back an object `U` of `Ell/B` along `f : B' ⟶ B` to an object of `Ell/B'`. -/
@[expose]
noncomputable def ellObjPullback {B' B : Scheme.{u}} (f : B' ⟶ B) (U : EllObj B) : EllObj B' where
  base := pullback U.structureMap f
  structureMap := pullback.snd U.structureMap f
  curve := U.curve.baseChange (pullback.fst U.structureMap f)

/-- Canonical arrow `ellObjPushforward f (ellObjPullback f U) ⟶ U` in `Ell/B`. -/
noncomputable def ellObjPullbackHom {B' B : Scheme.{u}} (f : B' ⟶ B) (U : EllObj B) :
    (ellObjPushforward f).obj (ellObjPullback f U) ⟶ U where
  base := pullback.fst U.structureMap f
  base_structureMap := pullback.condition
  total := (U.curve.baseChangeIso (pullback.fst U.structureMap f)).hom ≫ pullback.fst _ _
  isPullback := U.curve.isPullback_baseChange (pullback.fst U.structureMap f)
  zero_total :=
    (U.curve.zero_baseChangeIso_hom_assoc (pullback.fst U.structureMap f) _).trans
      (pullbackSection_fst _ _ _ _)

/-- Arrows `X ⟶ ellObjPullback f U` in `Ell/B'` correspond naturally to arrows
`(ellObjPushforward f).obj X ⟶ U` in `Ell/B`. -/
noncomputable def ellObjPullbackHomEquiv {B' B : Scheme.{u}} (f : B' ⟶ B) (U : EllObj B)
    (X : EllObj B') :
    (X ⟶ ellObjPullback f U) ≃ ((ellObjPushforward f).obj X ⟶ U) where
  toFun k := (ellObjPushforward f).map k ≫ ellObjPullbackHom f U
  invFun g :=
    let b : X.base ⟶ pullback U.structureMap f :=
      pullback.lift g.base X.structureMap g.base_structureMap
    have hb : b ≫ (ellObjPullbackHom f U).base = g.base := pullback.lift_fst _ _ _
    let l := EllObj.Hom.lift (ellObjPullbackHom f U) g b hb
    { base := l.base
      base_structureMap := by
        have hl : l.base = b := EllObj.Hom.lift_base (ellObjPullbackHom f U) g b hb
        rw [hl]
        exact pullback.lift_snd _ _ _
      total := l.total
      isPullback := l.isPullback
      zero_total := l.zero_total }
  left_inv k := by
    ext1
    let g := (ellObjPushforward f).map k ≫ ellObjPullbackHom f U
    let b : X.base ⟶ pullback U.structureMap f :=
      pullback.lift g.base X.structureMap g.base_structureMap
    have hb : b ≫ (ellObjPullbackHom f U).base = g.base := pullback.lift_fst _ _ _
    have hbk : b = k.base :=
      pullback.hom_ext (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans k.base_structureMap.symm)
    have h := EllObj.Hom.eq_lift (ellObjPullbackHom f U) g b hb
      ((ellObjPushforward f).map k) rfl hbk.symm
    exact (congrArg EllObj.Hom.total h).symm
  right_inv g := by
    ext1
    exact EllObj.Hom.lift_total_total _ _ _ _

/-- Equivalence identifying naive `[Γ₁(M)]`-structures over `B'` with those over `B` on the
pushforward object. -/
private noncomputable def gammaOneNaivePushforwardEquiv {B' B : Scheme.{u}} (f : B' ⟶ B) (M : ℕ)
    (X : EllObj B') :
    (ModuliProblem.gammaOneNaive B M).obj (op ((ellObjPushforward f).obj X)) ≃
      (ModuliProblem.gammaOneNaive B' M).obj (op X) :=
  (ModuliProblem.naiveLevelEquiv ((ellObjPushforward f).obj X)).trans
    (ModuliProblem.naiveLevelEquiv X).symm

/-- Equivalence identifying Drinfeld `[Γ₁(q)]`-structures over `B'` with those over `B` on the
pushforward object. -/
private noncomputable def gammaOnePushforwardEquiv {B' B : Scheme.{u}} (f : B' ⟶ B) (q : ℕ)
    (X : EllObj B') :
    (ModuliProblem.gammaOne B q).obj (op ((ellObjPushforward f).obj X)) ≃
      (ModuliProblem.gammaOne B' q).obj (op X) :=
  (ModuliProblem.gammaOneEquiv ((ellObjPushforward f).obj X)).trans
    (ModuliProblem.gammaOneEquiv X).symm

private theorem naiveLevelEquiv_gammaOneNaivePushforwardEquiv {B' B : Scheme.{u}} (f : B' ⟶ B)
    (M : ℕ) (X : EllObj B')
    (α : (ModuliProblem.gammaOneNaive B M).obj (op ((ellObjPushforward f).obj X))) :
    ModuliProblem.naiveLevelEquiv X (gammaOneNaivePushforwardEquiv f M X α) =
      ModuliProblem.naiveLevelEquiv ((ellObjPushforward f).obj X) α :=
  (ModuliProblem.naiveLevelEquiv X).apply_symm_apply _

private theorem gammaOneEquiv_gammaOnePushforwardEquiv {B' B : Scheme.{u}} (f : B' ⟶ B)
    (q : ℕ) (X : EllObj B')
    (α : (ModuliProblem.gammaOne B q).obj (op ((ellObjPushforward f).obj X))) :
    ModuliProblem.gammaOneEquiv X (gammaOnePushforwardEquiv f q X α) =
      ModuliProblem.gammaOneEquiv ((ellObjPushforward f).obj X) α :=
  (ModuliProblem.gammaOneEquiv X).apply_symm_apply _

/-- Base-change compatibility of `Y₁(M)`: for `4 ≤ M` and any `f : B' ⟶ B`, `Y₁(M)_{B'}` is
isomorphic in `Ell/B'` to the pullback of `Y₁(M)_B` along `f`. -/
noncomputable def yOneBaseChangeEllIso {B' B : Scheme.{u}} (f : B' ⟶ B) (M : ℕ) [NeZero M]
    (h4 : 4 ≤ M) :
    EllObj.yOne B' M ≅ ellObjPullback f (EllObj.yOne B M) := by
  let R' := ModuliProblem.gammaOneNaiveRepresentableBy (B := B') (N := M) h4
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) (N := M) h4
  let RP : (ModuliProblem.gammaOneNaive B' M).RepresentableBy
      (ellObjPullback f (EllObj.yOne B M)) :=
    { homEquiv := fun {X} ↦ (ellObjPullbackHomEquiv f (EllObj.yOne B M) X).trans
        ((R.homEquiv (X := (ellObjPushforward f).obj X)).trans
          (gammaOneNaivePushforwardEquiv f M X))
      homEquiv_comp := fun {X Y} k g ↦ by
        apply (ModuliProblem.naiveLevelEquiv X).injective
        apply Subtype.ext
        rw [ModuliProblem.naiveLevelEquiv_map]
        dsimp only [Equiv.trans_apply]
        rw [naiveLevelEquiv_gammaOneNaivePushforwardEquiv,
          naiveLevelEquiv_gammaOneNaivePushforwardEquiv]
        dsimp only [ellObjPullbackHomEquiv, Equiv.coe_fn_mk]
        rw [Functor.map_comp, Category.assoc, R.homEquiv_comp, ModuliProblem.naiveLevelEquiv_map]
        rfl }
  exact R'.uniqueUpToIso RP

/-- Base-change compatibility of `Y₁(M)` as a pullback square of schemes. -/
theorem yOneBaseChangeIsPullback {B' B : Scheme.{u}} (f : B' ⟶ B) (M : ℕ) [NeZero M]
    (h4 : 4 ≤ M) :
    IsPullback ((yOneBaseChangeEllIso f M h4).hom.base ≫
        pullback.fst (EllObj.yOne B M).structureMap f)
      (EllObj.yOne B' M).structureMap (EllObj.yOne B M).structureMap f := by
  let p : (EllObj.yOne B' M).base ⟶ pullback (EllObj.yOne B M).structureMap f :=
    (yOneBaseChangeEllIso f M h4).hom.base
  have h2 : p ≫ pullback.snd _ f = (EllObj.yOne B' M).structureMap :=
    (yOneBaseChangeEllIso f M h4).hom.base_structureMap
  refine IsPullback.of_iso_pullback ⟨?_⟩
    ((EllObj.forget B' ⋙ Over.forget B').mapIso (yOneBaseChangeEllIso f M h4)) rfl h2
  change (p ≫ pullback.fst _ f) ≫ (EllObj.yOne B M).structureMap = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, h2]

/-- Base-change compatibility of `Y₁(M; q)`: for `4 ≤ M` and any `f : B' ⟶ B`, `Y₁(M; q)_{B'}` is
isomorphic in `Ell/B'` to the pullback of `Y₁(M; q)_B` along `f`. -/
noncomputable def yOneSimBaseChangeEllIso {B' B : Scheme.{u}} (f : B' ⟶ B) (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) :
    yOneSimObj B' M q ≅ ellObjPullback f (yOneSimObj B M q) := by
  let R' := yOneSimRepresentableByNaive B' M q h4
  let R := yOneSimRepresentableByNaive B M q h4
  let RP : (ModuliProblem.gammaOne B' q ⊗ ModuliProblem.gammaOneNaive B' M).RepresentableBy
      (ellObjPullback f (yOneSimObj B M q)) :=
    { homEquiv := fun {X} ↦ (ellObjPullbackHomEquiv f (yOneSimObj B M q) X).trans
        ((R.homEquiv (X := (ellObjPushforward f).obj X)).trans
          (Equiv.prodCongr (gammaOnePushforwardEquiv f q X) (gammaOneNaivePushforwardEquiv f M X)))
      homEquiv_comp := fun {X Y} k g ↦ by
        refine Prod.ext ?_ ?_
        · apply (ModuliProblem.gammaOneEquiv X).injective
          apply Subtype.ext
          rw [Functor.Monoidal.tensorObj_map_apply_fst, ModuliProblem.gammaOneEquiv_map]
          change (ModuliProblem.gammaOneEquiv X (gammaOnePushforwardEquiv f q X
            (R.homEquiv (ellObjPullbackHomEquiv f (yOneSimObj B M q) X (k ≫ g))).1)).1 =
            EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
              (ModuliProblem.gammaOneEquiv Y (gammaOnePushforwardEquiv f q Y
                (R.homEquiv (ellObjPullbackHomEquiv f (yOneSimObj B M q) Y g)).1)).1
          rw [gammaOneEquiv_gammaOnePushforwardEquiv, gammaOneEquiv_gammaOnePushforwardEquiv]
          dsimp only [ellObjPullbackHomEquiv, Equiv.coe_fn_mk]
          rw [Functor.map_comp, Category.assoc, R.homEquiv_comp,
            Functor.Monoidal.tensorObj_map_apply_fst, ModuliProblem.gammaOneEquiv_map]
          rfl
        · apply (ModuliProblem.naiveLevelEquiv X).injective
          apply Subtype.ext
          rw [Functor.Monoidal.tensorObj_map_apply_snd, ModuliProblem.naiveLevelEquiv_map]
          change (ModuliProblem.naiveLevelEquiv X (gammaOneNaivePushforwardEquiv f M X
            (R.homEquiv (ellObjPullbackHomEquiv f (yOneSimObj B M q) X (k ≫ g))).2)).1 =
            (EllipticCurveGeom.pointsPullback k.isPullback k.zero_total).comp
              (ModuliProblem.naiveLevelEquiv Y (gammaOneNaivePushforwardEquiv f M Y
                (R.homEquiv (ellObjPullbackHomEquiv f (yOneSimObj B M q) Y g)).2)).1
          rw [naiveLevelEquiv_gammaOneNaivePushforwardEquiv,
            naiveLevelEquiv_gammaOneNaivePushforwardEquiv]
          dsimp only [ellObjPullbackHomEquiv, Equiv.coe_fn_mk]
          rw [Functor.map_comp, Category.assoc, R.homEquiv_comp,
            Functor.Monoidal.tensorObj_map_apply_snd, ModuliProblem.naiveLevelEquiv_map]
          rfl }
  exact R'.uniqueUpToIso RP

/-- Base-change compatibility of `Y₁(M; q)` as a pullback square of schemes. -/
theorem yOneSimBaseChangeIsPullback {B' B : Scheme.{u}} (f : B' ⟶ B) (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) :
    IsPullback ((yOneSimBaseChangeEllIso f M q h4).hom.base ≫
        pullback.fst (yOneSimObj B M q).structureMap f)
      (yOneSimObj B' M q).structureMap (yOneSimObj B M q).structureMap f := by
  let p : (yOneSimObj B' M q).base ⟶ pullback (yOneSimObj B M q).structureMap f :=
    (yOneSimBaseChangeEllIso f M q h4).hom.base
  have h2 : p ≫ pullback.snd _ f = (yOneSimObj B' M q).structureMap :=
    (yOneSimBaseChangeEllIso f M q h4).hom.base_structureMap
  refine IsPullback.of_iso_pullback ⟨?_⟩
    ((EllObj.forget B' ⋙ Over.forget B').mapIso (yOneSimBaseChangeEllIso f M q h4)) rfl h2
  change (p ≫ pullback.fst _ f) ≫ (yOneSimObj B M q).structureMap = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, h2]

/-- For an affine scheme `X` over `Spec R`, `X.isoSpec.inv ≫ sX = Spec.map (algebraMap R Γ(X, ⊤))`.
-/
theorem isoSpec_inv_comp_structure {R : Type} [CommRing R] {X : Scheme.{0}} [IsAffine X]
    (sX : X ⟶ Spec (.of R)) :
    let : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ sX.appTop).hom.toAlgebra
    X.isoSpec.inv ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))) := by
  let : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ sX.appTop).hom.toAlgebra
  have h1 : sX = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ sX.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have h2 : X.isoSpec.hom = X.toSpecΓ := rfl
  rw [← h2, ← Iso.inv_comp_eq] at h1
  exact h1

/-- Given a pullback square of affine schemes `X' ≅ X ×_{Spec R} Spec S`, produces the canonical
`S`-algebra isomorphism `S ⊗[R] Γ(X, ⊤) ≃ₐ[S] Γ(X', ⊤)`. -/
private noncomputable def affinePullbackCoordEquiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {X X' : Scheme.{0}} [IsAffine X] [IsAffine X']
    (sX : X ⟶ Spec (.of R)) (sX' : X' ⟶ Spec (.of S))
    (g : X' ⟶ X)
    (hpb : IsPullback g sX' sX (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    let : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ sX.appTop).hom.toAlgebra
    let : Algebra S Γ(X', ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ sX'.appTop).hom.toAlgebra
    S ⊗[R] Γ(X, ⊤) ≃ₐ[S] Γ(X', ⊤) := by
  let : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ sX.appTop).hom.toAlgebra
  let : Algebra S Γ(X', ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ sX'.appTop).hom.toAlgebra
  have hsX_eq : X.isoSpec.inv ≫ sX = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))) :=
    isoSpec_inv_comp_structure sX
  have hsX'_eq : X'.isoSpec.inv ≫ sX' = Spec.map (CommRingCat.ofHom (algebraMap S Γ(X', ⊤))) :=
    isoSpec_inv_comp_structure sX'
  have hpb_spec : IsPullback (X'.isoSpec.inv ≫ g ≫ X.isoSpec.hom)
      (X'.isoSpec.inv ≫ sX')
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    hpb.of_iso X'.isoSpec X.isoSpec (.refl _) (.refl _)
      (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id, ← hsX_eq, Iso.hom_inv_id_assoc]) (by simp)
  let e1 : Spec (.of Γ(X', ⊤)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    hpb_spec.isoPullback
  let e2 : pullback (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅
      Spec (.of (Γ(X, ⊤) ⊗[R] S)) :=
    pullbackSpecIso R Γ(X, ⊤) S
  let e3 : Spec (.of Γ(X', ⊤)) ≅ Spec (.of (Γ(X, ⊤) ⊗[R] S)) := e1 ≪≫ e2
  have he3_snd : e3.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, ⊤)) (B := S)).toRingHom) =
      X'.isoSpec.inv ≫ sX' :=
    (Category.assoc _ _ _).trans
      ((congrArg (e1.hom ≫ ·) (pullbackSpecIso_hom_snd R Γ(X, ⊤) S)).trans
        hpb_spec.isoPullback_hom_snd)
  let φ : CommRingCat.of (Γ(X, ⊤) ⊗[R] S) ≅ CommRingCat.of Γ(X', ⊤) :=
    (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso e3.op ≪≫ Scheme.ΓSpecIso _
  have hφ_spec : Spec.map φ.hom = e3.hom := by
    change Spec.map ((Scheme.ΓSpecIso _).inv ≫ e3.hom.appTop ≫ (Scheme.ΓSpecIso _).hom) = e3.hom
    rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hφ_S : ∀ s : S, φ.hom.hom (1 ⊗ₜ[R] s) = algebraMap S Γ(X', ⊤) s := fun s ↦ by
    have hsp : Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := Γ(X, ⊤)) (B := S)).toRingHom ≫
        φ.hom) = Spec.map (CommRingCat.ofHom (algebraMap S Γ(X', ⊤))) := by
      rw [Spec.map_comp, hφ_spec, he3_snd, hsX'_eq]
    have hring := Spec.map_injective hsp
    have happ := congrArg (fun f : CommRingCat.of S ⟶ CommRingCat.of Γ(X', ⊤) ↦ f.hom s) hring
    simpa using happ
  let reφ : (Γ(X, ⊤) ⊗[R] S) ≃+* Γ(X', ⊤) :=
    { toFun := φ.hom.hom
      invFun := φ.inv.hom
      left_inv := fun x ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, φ.hom_inv_id]; rfl
      right_inv := fun x ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, φ.inv_hom_id]; rfl
      map_mul' := map_mul _
      map_add' := map_add _ }
  let re : (S ⊗[R] Γ(X, ⊤)) ≃+* Γ(X', ⊤) :=
    (Algebra.TensorProduct.comm R S Γ(X, ⊤)).toRingEquiv.trans reφ
  exact AlgEquiv.ofRingEquiv (f := re) fun s ↦ by
    change φ.hom.hom (Algebra.TensorProduct.comm R S Γ(X, ⊤) (s ⊗ₜ[R] 1)) = _
    simpa [Algebra.TensorProduct.comm_tmul] using hφ_S s

/-- **Base-change isomorphism for `Y1Ring`**: for `4 ≤ M`, `IsUnit (M : R)`, and any `R`-algebra
`S`, `S ⊗[R] Y1Ring R M ≃ₐ[S] Y1Ring S M`. -/
noncomputable def yOneCoordRingBaseChangeEquiv (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (M : ℕ) [NeZero M] (h4 : 4 ≤ M) (hM : IsUnit (M : R)) :
    S ⊗[R] Y1Ring R M ≃ₐ[S] Y1Ring S M := by
  have hMR : ∀ b : Spec (.of R), (M : (Spec (.of R)).residueField b) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit hM
  have hMS : ∀ b : Spec (.of S), (M : (Spec (.of S)).residueField b) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit (by
      simpa [map_natCast] using hM.map (algebraMap R S))
  have : IsAffine (EllObj.yOne (Spec (.of R)) M).base := EllObj.isAffine_yOne_base _ M hMR
  have : IsAffine (EllObj.yOne (Spec (.of S)) M).base := EllObj.isAffine_yOne_base _ M hMS
  exact affinePullbackCoordEquiv
    (EllObj.yOne (Spec (.of R)) M).structureMap
    (EllObj.yOne (Spec (.of S)) M).structureMap _
    (yOneBaseChangeIsPullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) M h4)

/-- **Base-change isomorphism for `yOneSimCoordRing`**: for `4 ≤ M`, `q ≠ 0`, `IsUnit (M : R)`,
and any `R`-algebra `S`, `S ⊗[R] yOneSimCoordRing R M q ≃ₐ[S] yOneSimCoordRing S M q`. -/
noncomputable def yOneSimCoordRingBaseChangeEquiv (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hM : IsUnit (M : R)) :
    S ⊗[R] yOneSimCoordRing R M q ≃ₐ[S] yOneSimCoordRing S M q := by
  have hMR : ∀ b : Spec (.of R), (M : (Spec (.of R)).residueField b) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit hM
  have hMS : ∀ b : Spec (.of S), (M : (Spec (.of S)).residueField b) ≠ 0 :=
    natCast_residueField_ne_zero_of_isUnit (by
      simpa [map_natCast] using hM.map (algebraMap R S))
  have : IsAffine (yOneSimObj (Spec (.of R)) M q).base := isAffine_yOneSim_base _ M q hMR
  have : IsAffine (yOneSimObj (Spec (.of S)) M q).base := isAffine_yOneSim_base _ M q hMS
  exact affinePullbackCoordEquiv
    (yOneSimObj (Spec (.of R)) M q).structureMap
    (yOneSimObj (Spec (.of S)) M q).structureMap _
    (yOneSimBaseChangeIsPullback (Spec.map (CommRingCat.ofHom (algebraMap R S))) M q h4)

/-- **Quotient compatibility for `yOneSimCoordRing`**: for `4 ≤ M`, `q ≠ 0`, `IsUnit (M : R)`,
and any ideal `I : Ideal R`,
`yOneSimCoordRing R M q ⧸ I.map (algebraMap R _) ≃ₐ[R ⧸ I] yOneSimCoordRing (R ⧸ I) M q`. -/
noncomputable def yOneSimCoordRingQuotEquiv (R : Type) [CommRing R] (I : Ideal R)
    (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hM : IsUnit (M : R)) :
    (yOneSimCoordRing R M q ⧸ I.map (algebraMap R (yOneSimCoordRing R M q))) ≃ₐ[R ⧸ I]
      yOneSimCoordRing (R ⧸ I) M q :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (yOneSimCoordRing R M q) I).trans
    (yOneSimCoordRingBaseChangeEquiv R (R ⧸ I) M q h4 hM)

end BaseChangeCompatibility

/-! ### 4. `(ZMod q)ˣ`-Deck Action and `(ZMod M)ˣ`-Diamond Action on `Y₁(M; q)` -/

section DeckAndDiamond

universe u

private theorem pow_eq_pow_of_zmod_eq_aux {G : Type*} [Monoid G] {x : G} {N : ℕ}
    (hxN : x ^ N = 1) {a b : ℕ} (hab : (a : ZMod N) = (b : ZMod N)) :
    x ^ a = x ^ b := by
  have hmod : a % N = b % N := by
    have h1 := congrArg ZMod.val hab
    rcases eq_or_ne N 0 with rfl | hN
    · simpa using hab
    · have _ : NeZero N := ⟨hN⟩
      simpa [ZMod.val_natCast] using h1
  have hrem (n : ℕ) : x ^ n = x ^ (n % N) := by
    conv_lhs => rw [← Nat.div_add_mod n N]
    rw [pow_add, pow_mul, hxN, one_pow, _root_.one_mul]
  rw [hrem a, hrem b, hmod]

/-- Where `q` is invertible on `S`, scaling a point of Drinfeld exact order `q` by a unit
`c : (ZMod q)ˣ` preserves Drinfeld exact order `q`. -/
theorem isOfExactOrder_pow_unit {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {q : ℕ} [NeZero q]
    (hq : ∀ s : S, (q : S.residueField s) ≠ 0)
    (hP : E.IsOfExactOrder P q) (c : (ZMod q)ˣ) :
    E.IsOfExactOrder (P ^ c.val.val) q := by
  rw [EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder hq] at hP ⊢
  exact isOfNaiveExactOrder_pow_unit hP c

/-- The `(ZMod q)ˣ`-deck endomorphism of `yOneSimObj B M q` sending
`(E, P_M, Q_q) ↦ (E, P_M, c · Q_q)` for `4 ≤ M`, `q ≠ 0`, and `q` invertible on `B`. -/
noncomputable def yOneSimDeckEllHom (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (c : (ZMod q)ˣ) :
    yOneSimObj B M q ⟶ yOneSimObj B M q :=
  (existsUnique_hom_yOneSim h4 (isOfNaiveExactOrder_yOneSimPointM B M q)
    (isOfExactOrder_pow_unit
      (fun _ ↦ (yOneSimObj B M q).structureMap.natCast_residueField_ne_zero (hq _))
      (isOfExactOrder_yOneSimPointQ B M q) c)).choose

theorem yOneSimDeckEllHom_spec (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (c : (ZMod q)ˣ) :
    EllipticCurveGeom.pointsPullback (yOneSimDeckEllHom B M q h4 hq c).isPullback
        (yOneSimDeckEllHom B M q h4 hq c).zero_total (yOneSimPointM B M q) =
      yOneSimPointM B M q ∧
    EllipticCurveGeom.pointsPullback (yOneSimDeckEllHom B M q h4 hq c).isPullback
        (yOneSimDeckEllHom B M q h4 hq c).zero_total (yOneSimPointQ B M q) =
      (yOneSimPointQ B M q) ^ c.val.val :=
  (existsUnique_hom_yOneSim h4 (isOfNaiveExactOrder_yOneSimPointM B M q)
    (isOfExactOrder_pow_unit
      (fun _ ↦ (yOneSimObj B M q).structureMap.natCast_residueField_ne_zero (hq _))
      (isOfExactOrder_yOneSimPointQ B M q) c)).choose_spec.1

theorem yOneSimDeckEllHom_unique (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (c : (ZMod q)ˣ)
    (k : yOneSimObj B M q ⟶ yOneSimObj B M q)
    (hM : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointM B M q) =
      yOneSimPointM B M q)
    (hQ : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointQ B M q) =
      (yOneSimPointQ B M q) ^ c.val.val) :
    k = yOneSimDeckEllHom B M q h4 hq c :=
  (existsUnique_hom_yOneSim h4 (isOfNaiveExactOrder_yOneSimPointM B M q)
    (isOfExactOrder_pow_unit
      (fun _ ↦ (yOneSimObj B M q).structureMap.natCast_residueField_ne_zero (hq _))
      (isOfExactOrder_yOneSimPointQ B M q) c)).choose_spec.2 k ⟨hM, hQ⟩

private theorem pointsPullback_id_eq {B : Scheme.{u}} {X : EllObj B}
    (P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) :
    EllipticCurveGeom.pointsPullback (EllObj.Hom.isPullback (𝟙 X))
      (EllObj.Hom.zero_total (𝟙 X)) P = P :=
  ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr (by simp)).symm

@[simp]
theorem yOneSimDeckEllHom_one (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) :
    yOneSimDeckEllHom B M q h4 hq 1 = 𝟙 (yOneSimObj B M q) := by
  symm
  refine yOneSimDeckEllHom_unique B M q h4 hq 1 (𝟙 _) (pointsPullback_id_eq _) ?_
  rw [pointsPullback_id_eq]
  conv_lhs => rw [← pow_one (yOneSimPointQ B M q)]
  exact pow_eq_pow_of_zmod_eq_aux (isOfExactOrder_yOneSimPointQ B M q).pow_eq_one (by simp)

theorem yOneSimDeckEllHom_comp (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (c₁ c₂ : (ZMod q)ˣ) :
    yOneSimDeckEllHom B M q h4 hq c₁ ≫ yOneSimDeckEllHom B M q h4 hq c₂ =
      yOneSimDeckEllHom B M q h4 hq (c₁ * c₂) := by
  refine yOneSimDeckEllHom_unique B M q h4 hq (c₁ * c₂) _ ?_ ?_
  · rw [← pointsPullback_comp_ellObj, (yOneSimDeckEllHom_spec B M q h4 hq c₂).1,
      (yOneSimDeckEllHom_spec B M q h4 hq c₁).1]
  · rw [← pointsPullback_comp_ellObj, (yOneSimDeckEllHom_spec B M q h4 hq c₂).2,
      map_pow, (yOneSimDeckEllHom_spec B M q h4 hq c₁).2, ← pow_mul]
    exact pow_eq_pow_of_zmod_eq_aux (isOfExactOrder_yOneSimPointQ B M q).pow_eq_one (by simp)

/-- The `(ZMod q)ˣ`-deck isomorphism of `yOneSimObj B M q` fixing `Y₁(M)`. -/
noncomputable def yOneSimDeckEllIso (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (c : (ZMod q)ˣ) :
    yOneSimObj B M q ≅ yOneSimObj B M q where
  hom := yOneSimDeckEllHom B M q h4 hq c
  inv := yOneSimDeckEllHom B M q h4 hq c⁻¹
  hom_inv_id := by rw [yOneSimDeckEllHom_comp, mul_inv_cancel, yOneSimDeckEllHom_one]
  inv_hom_id := by rw [yOneSimDeckEllHom_comp, inv_mul_cancel, yOneSimDeckEllHom_one]

/-- The `(ZMod q)ˣ`-deck action commutes with the forgetful arrow `yOneSimForget B M q`. -/
@[reassoc (attr := simp)]
theorem yOneSimDeckEllHom_comp_forget (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (c : (ZMod q)ˣ) :
    yOneSimDeckEllHom B M q h4 hq c ≫ yOneSimForget B M q = yOneSimForget B M q := by
  refine (EllObj.existsUnique_hom_yOne (B := B) (N := M) (X := yOneSimObj B M q) h4
    (isOfNaiveExactOrder_yOneSimPointM B M q)).unique ?_
    (yOneSimPointM_eq_pullback_universalTate B M q h4).symm
  rw [Category.assoc, ← pointsPullback_comp_ellObj,
    ← yOneSimPointM_eq_pullback_universalTate B M q h4, (yOneSimDeckEllHom_spec B M q h4 hq c).1]

/-- The `(ZMod M)ˣ`-diamond endomorphism of `yOneSimObj B M q` sending
`(E, P_M, Q_q) ↦ (E, u · P_M, Q_q)`. -/
noncomputable def yOneSimDiamondEllHom (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) : yOneSimObj B M q ⟶ yOneSimObj B M q :=
  (existsUnique_hom_yOneSim h4
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimPointM B M q) u)
    (isOfExactOrder_yOneSimPointQ B M q)).choose

theorem yOneSimDiamondEllHom_spec (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    EllipticCurveGeom.pointsPullback (yOneSimDiamondEllHom B M q h4 u).isPullback
        (yOneSimDiamondEllHom B M q h4 u).zero_total (yOneSimPointM B M q) =
      (yOneSimPointM B M q) ^ u.val.val ∧
    EllipticCurveGeom.pointsPullback (yOneSimDiamondEllHom B M q h4 u).isPullback
        (yOneSimDiamondEllHom B M q h4 u).zero_total (yOneSimPointQ B M q) =
      yOneSimPointQ B M q :=
  (existsUnique_hom_yOneSim h4
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimPointM B M q) u)
    (isOfExactOrder_yOneSimPointQ B M q)).choose_spec.1

theorem yOneSimDiamondEllHom_unique (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) (k : yOneSimObj B M q ⟶ yOneSimObj B M q)
    (hM : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointM B M q) =
      (yOneSimPointM B M q) ^ u.val.val)
    (hQ : EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimPointQ B M q) =
      yOneSimPointQ B M q) :
    k = yOneSimDiamondEllHom B M q h4 u :=
  (existsUnique_hom_yOneSim h4
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimPointM B M q) u)
    (isOfExactOrder_yOneSimPointQ B M q)).choose_spec.2 k ⟨hM, hQ⟩

@[simp]
theorem yOneSimDiamondEllHom_one (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M) :
    yOneSimDiamondEllHom B M q h4 1 = 𝟙 (yOneSimObj B M q) := by
  symm
  refine yOneSimDiamondEllHom_unique B M q h4 1 (𝟙 _) ?_ (pointsPullback_id_eq _)
  rw [pointsPullback_id_eq]
  conv_lhs => rw [← pow_one (yOneSimPointM B M q)]
  exact pow_eq_pow_of_zmod_eq_aux (isOfNaiveExactOrder_yOneSimPointM B M q).pow_eq_one (by simp)

theorem yOneSimDiamondEllHom_comp (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u v : (ZMod M)ˣ) :
    yOneSimDiamondEllHom B M q h4 u ≫ yOneSimDiamondEllHom B M q h4 v =
      yOneSimDiamondEllHom B M q h4 (u * v) := by
  refine yOneSimDiamondEllHom_unique B M q h4 (u * v) _ ?_ ?_
  · rw [← pointsPullback_comp_ellObj, (yOneSimDiamondEllHom_spec B M q h4 v).1,
      map_pow, (yOneSimDiamondEllHom_spec B M q h4 u).1, ← pow_mul]
    exact pow_eq_pow_of_zmod_eq_aux (isOfNaiveExactOrder_yOneSimPointM B M q).pow_eq_one (by simp)
  · rw [← pointsPullback_comp_ellObj, (yOneSimDiamondEllHom_spec B M q h4 v).2,
      (yOneSimDiamondEllHom_spec B M q h4 u).2]

/-- The `(ZMod M)ˣ`-diamond isomorphism of `yOneSimObj B M q`. -/
noncomputable def yOneSimDiamondEllIso (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) : yOneSimObj B M q ≅ yOneSimObj B M q where
  hom := yOneSimDiamondEllHom B M q h4 u
  inv := yOneSimDiamondEllHom B M q h4 u⁻¹
  hom_inv_id := by rw [yOneSimDiamondEllHom_comp, mul_inv_cancel, yOneSimDiamondEllHom_one]
  inv_hom_id := by rw [yOneSimDiamondEllHom_comp, inv_mul_cancel, yOneSimDiamondEllHom_one]

/-- The `(ZMod M)ˣ`-diamond action on `Y₁(M; q)` covers `yOneDiamondEllHom` on `Y₁(M)`. -/
@[reassoc]
theorem yOneSimDiamondEllHom_comp_forget (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    yOneSimDiamondEllHom B M q h4 u ≫ yOneSimForget B M q =
      yOneSimForget B M q ≫ yOneDiamondEllHom B M h4 u := by
  refine (EllObj.existsUnique_hom_yOne (B := B) (N := M) (X := yOneSimObj B M q) h4
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimPointM B M q) u)).unique ?_ ?_
  · rw [Category.assoc, ← pointsPullback_comp_ellObj,
      ← yOneSimPointM_eq_pullback_universalTate B M q h4, (yOneSimDiamondEllHom_spec B M q h4 u).1]
  · rw [Category.assoc, ← pointsPullback_comp_ellObj,
      yOneDiamondEllHom_pointsPullback B M h4 u, map_pow]
    rfl

/-- The `(ZMod M)ˣ`-diamond and `(ZMod q)ˣ`-deck actions on `Y₁(M; q)` commute. -/
theorem yOneSimDiamondEllHom_comm_deck (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : ∀ b : B, (q : B.residueField b) ≠ 0) (u : (ZMod M)ˣ) (c : (ZMod q)ˣ) :
    yOneSimDiamondEllHom B M q h4 u ≫ yOneSimDeckEllHom B M q h4 hq c =
      yOneSimDeckEllHom B M q h4 hq c ≫ yOneSimDiamondEllHom B M q h4 u := by
  refine (existsUnique_hom_yOneSim h4
    (isOfNaiveExactOrder_pow_unit (isOfNaiveExactOrder_yOneSimPointM B M q) u)
    (isOfExactOrder_pow_unit
      (fun _ ↦ (yOneSimObj B M q).structureMap.natCast_residueField_ne_zero (hq _))
      (isOfExactOrder_yOneSimPointQ B M q) c)).unique ?_ ?_
  · constructor
    · rw [← pointsPullback_comp_ellObj, (yOneSimDeckEllHom_spec B M q h4 hq c).1,
        (yOneSimDiamondEllHom_spec B M q h4 u).1]
    · rw [← pointsPullback_comp_ellObj, (yOneSimDeckEllHom_spec B M q h4 hq c).2,
        map_pow, (yOneSimDiamondEllHom_spec B M q h4 u).2]
  · constructor
    · rw [← pointsPullback_comp_ellObj, (yOneSimDiamondEllHom_spec B M q h4 u).1,
        map_pow, (yOneSimDeckEllHom_spec B M q h4 hq c).1]
    · rw [← pointsPullback_comp_ellObj, (yOneSimDiamondEllHom_spec B M q h4 u).2,
        (yOneSimDeckEllHom_spec B M q h4 hq c).2]

/-- Induced `R`-algebra deck automorphism of `yOneSimCoordRing R M q`. -/
noncomputable def yOneSimDeckCoordAut (R : Type) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : R)) (c : (ZMod q)ˣ) :
    yOneSimCoordRing R M q ≃ₐ[R] yOneSimCoordRing R M q :=
  let hq' := natCast_residueField_ne_zero_of_isUnit hq
  let iso := yOneSimDeckEllIso (Spec (.of R)) M q h4 hq' c
  let re : yOneSimCoordRing R M q ≃+* yOneSimCoordRing R M q :=
    { toFun := iso.hom.base.appTop.hom
      invFun := iso.inv.base.appTop.hom
      left_inv := fun x ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
          ← EllObj.comp_base, iso.inv_hom_id, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
      right_inv := fun x ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
          ← EllObj.comp_base, iso.hom_inv_id, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
      map_mul' := map_mul _
      map_add' := map_add _ }
  AlgEquiv.ofRingEquiv (f := re) fun r ↦ by
    change iso.hom.base.appTop.hom ((yOneSimObj (Spec (.of R)) M q).structureMap.appTop.hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r)) = _
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      iso.hom.base_structureMap]
    rfl

@[simp]
theorem yOneSimDeckCoordAut_forget (R : Type) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : R)) (c : (ZMod q)ˣ) (a : Y1Ring R M) :
    yOneSimDeckCoordAut R M q h4 hq c (yOneSimForgetCoordHom R M q a) =
      yOneSimForgetCoordHom R M q a := by
  let hq' := natCast_residueField_ne_zero_of_isUnit hq
  change (yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' c).base.appTop.hom
      ((yOneSimForget (Spec (.of R)) M q).base.appTop.hom a) = _
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    ← EllObj.comp_base, yOneSimDeckEllHom_comp_forget]
  rfl

@[simp]
theorem yOneSimDeckCoordAut_one (R : Type) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : R)) :
    yOneSimDeckCoordAut R M q h4 hq 1 = 1 := by
  ext x
  let hq' := natCast_residueField_ne_zero_of_isUnit hq
  change (yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' 1).base.appTop.hom x = x
  rw [yOneSimDeckEllHom_one, EllObj.id_base, Scheme.Hom.id_appTop]; rfl

theorem yOneSimDeckCoordAut_mul (R : Type) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : R)) (c₁ c₂ : (ZMod q)ˣ) :
    yOneSimDeckCoordAut R M q h4 hq (c₁ * c₂) =
      yOneSimDeckCoordAut R M q h4 hq c₁ * yOneSimDeckCoordAut R M q h4 hq c₂ := by
  ext x
  let hq' := natCast_residueField_ne_zero_of_isUnit hq
  change (yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' (c₁ * c₂)).base.appTop.hom x =
    (yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' c₁).base.appTop.hom
      ((yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' c₂).base.appTop.hom x)
  rw [← yOneSimDeckEllHom_comp, EllObj.comp_base, Scheme.Hom.comp_appTop]; rfl

/-- Induced `R`-algebra diamond automorphism of `yOneSimCoordRing R M q`. -/
noncomputable def yOneSimDiamondCoordAut (R : Type) [CommRing R] (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) (u : (ZMod M)ˣ) :
    yOneSimCoordRing R M q ≃ₐ[R] yOneSimCoordRing R M q :=
  let iso := yOneSimDiamondEllIso (Spec (.of R)) M q h4 u
  let re : yOneSimCoordRing R M q ≃+* yOneSimCoordRing R M q :=
    { toFun := iso.hom.base.appTop.hom
      invFun := iso.inv.base.appTop.hom
      left_inv := fun x ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
          ← EllObj.comp_base, iso.inv_hom_id, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
      right_inv := fun x ↦ by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
          ← EllObj.comp_base, iso.hom_inv_id, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
      map_mul' := map_mul _
      map_add' := map_add _ }
  AlgEquiv.ofRingEquiv (f := re) fun r ↦ by
    change iso.hom.base.appTop.hom ((yOneSimObj (Spec (.of R)) M q).structureMap.appTop.hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r)) = _
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      iso.hom.base_structureMap]
    rfl

theorem yOneSimDiamondCoordAut_forget (R : Type) [CommRing R] (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) (u : (ZMod M)ˣ) (a : Y1Ring R M) :
    yOneSimDiamondCoordAut R M q h4 u (yOneSimForgetCoordHom R M q a) =
      yOneSimForgetCoordHom R M q (yOneDiamondCoordAlgAut R M h4 u a) := by
  change (yOneSimDiamondEllHom (Spec (.of R)) M q h4 u).base.appTop.hom
      ((yOneSimForget (Spec (.of R)) M q).base.appTop.hom a) =
    (yOneSimForget (Spec (.of R)) M q).base.appTop.hom
      ((yOneDiamondEllHom (Spec (.of R)) M h4 u).base.appTop.hom a)
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    ← EllObj.comp_base, ← EllObj.comp_base, yOneSimDiamondEllHom_comp_forget]

theorem yOneSimDiamondCoordAut_comm_deck (R : Type) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : R)) (u : (ZMod M)ˣ) (c : (ZMod q)ˣ)
    (x : yOneSimCoordRing R M q) :
    yOneSimDiamondCoordAut R M q h4 u (yOneSimDeckCoordAut R M q h4 hq c x) =
      yOneSimDeckCoordAut R M q h4 hq c (yOneSimDiamondCoordAut R M q h4 u x) := by
  let hq' := natCast_residueField_ne_zero_of_isUnit hq
  change (yOneSimDiamondEllHom (Spec (.of R)) M q h4 u).base.appTop.hom
      ((yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' c).base.appTop.hom x) =
    (yOneSimDeckEllHom (Spec (.of R)) M q h4 hq' c).base.appTop.hom
      ((yOneSimDiamondEllHom (Spec (.of R)) M q h4 u).base.appTop.hom x)
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    ← EllObj.comp_base, ← EllObj.comp_base, yOneSimDiamondEllHom_comm_deck]

end DeckAndDiamond

end PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
