module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Algebraic Diamond Automorphisms on `Y₁(M)` and Full Hecke Algebra Reduction

Building on `CorrSpanFunctoriality`, `CastelnuovoCorrespondence`, and `CastelnuovoSemisimplicity`,
this module develops two further algebraic-geometric ingredients under standard Lean axioms:

1. **Algebraic diamond automorphisms on `EllObj.yOne`**: for any commutative ring `R`, `4 ≤ M`,
   and `u : (ZMod M)ˣ`, using the fine moduli property `EllObj.existsUnique_hom_yOne` we construct
   the diamond scheme automorphism `yOneDiamondAut R M h4 u` sending `(E, P) ↦ (E, u · P)` over
   `Spec R` (verifying `yOneDiamondAut_one`, `yOneDiamondAut_mul`, `yOneDiamondAut_inv`), induce
   the global coordinate-ring automorphism `yOneDiamondCoordAut` and fraction-field automorphism
   `yOneDiamondFuncAut`, and specialize to `R = ZMod ℓ` (`modCurveDiamondCoordAut`,
   `modCurveDiamondAut`, `modCurveDiamondCorr`), immediately obtaining both Frobenius commutativity
   and inverse transpose symmetry via `CorrSpanFunctoriality`.
2. **Full Hecke algebra reduction homomorphism and assembly**: given any faithful
   characteristic-`0` lift `(R₀, red, act, T₀, D₀)` matching the prime `heckeTCuspNat` and
   `diamondOpCusp` generators of `HidaFamily.fullHeckeAlgebraInt M k`, we construct the canonical
   ring homomorphism `fullHeckeAlgebraIntHomOfFaithful` (and uniqueness/existence theorem
   `ringHom_fullHeckeAlgebraInt_of_commuting_faithful`), verify compatibility with
   `CastelnuovoSemisimplicity.restrictFullHeckeHom`, and assemble the end-to-end specialization
   `modCurve_degenerate_frobenius_power_of_hecke_spans`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 2 and Ch. 4.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton University
  Press (1971), Ch. 7.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), §5.2, §5.8, and §6.5.
-/

public section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup HeckeRing.GL2 Limits
open Matrix.SpecialLinearGroup MonObj MonoidalCategory ModularForm
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation

export CorrSpanFunctoriality (
  baseChangeSpanCorr
  mkSpanCorr_comm_frobCorr
  baseChangeSpanCorr_comm_frobCorr
  autCorr_comm_frobCorr
  autCorrTranspose_eq_inv
  spanCorr_transpose_of_dual_involution
  spanCorr_transpose_of_dual_involution_inv
  baseChangeSpanCorr_transpose_of_dual_involution
)

/-! ### 1. Algebraic Diamond Automorphisms on `EllObj.yOne` -/

section AlgebraicDiamond

universe u

private theorem pow_eq_pow_of_zmod_eq {G : Type*} [Monoid G] {x : G} {M : ℕ}
    (hxM : x ^ M = 1) {a b : ℕ} (hab : (a : ZMod M) = (b : ZMod M)) :
    x ^ a = x ^ b := by
  have hmod : a % M = b % M := by
    have h1 := congrArg ZMod.val hab
    rcases eq_or_ne M 0 with rfl | hM
    · simpa using hab
    · have _ : NeZero M := ⟨hM⟩
      simpa [ZMod.val_natCast] using h1
  have hrem (n : ℕ) : x ^ n = x ^ (n % M) := by
    conv_lhs => rw [← Nat.div_add_mod n M]
    rw [pow_add, pow_mul, hxM, one_pow, _root_.one_mul]
  rw [hrem a, hrem b, hmod]

/-- Raising a point of naive exact order `M` on an elliptic curve `E / S` to a power coprime to
`M` preserves naive exact order `M`. -/
theorem isOfNaiveExactOrder_pow_of_coprime {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {Z : Over S} {P : Z ⟶ Over.mk E.structureMap} {M k : ℕ}
    (hP : E.IsOfNaiveExactOrder P M) (hk : Nat.Coprime k M) :
    E.IsOfNaiveExactOrder (P ^ k) M := by
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff]
  refine ⟨by rw [← pow_mul, mul_comm, pow_mul, hP.pow_eq_one, one_pow], fun d hd hdM ↦ ?_⟩
  rcases eq_or_ne M 0 with rfl | hM
  · have hk1 : k = 1 := by simpa using hk
    subst hk1; simpa using hP.isEmpty_equalizer hd hdM
  have _ : NeZero M := ⟨hM⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime k hk
  let l : ℕ := (u⁻¹ : (ZMod M)ˣ).val.val
  have hkl : ((k * l : ℕ) : ZMod M) = (1 : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_one, l, ZMod.natCast_zmod_val]
    have hu : (k : ZMod M) = u.val := by simp [u]
    rw [hu]
    exact Units.mul_inv u
  have hpow : ((P ^ k) ^ d) ^ l = P ^ d := by
    rw [← pow_mul, ← pow_mul, show k * (d * l) = d * (k * l) by ring]
    exact pow_eq_pow_of_zmod_eq hP.pow_eq_one (by
      push_cast; rw [show (k : ZMod M) * (l : ZMod M) = 1 from by simpa using hkl, _root_.mul_one])
  have _ := hP.isEmpty_equalizer hd hdM
  refine Function.isEmpty (equalizer.lift (equalizer.ι ((P ^ k) ^ d) 1)
      (f := P ^ d) (g := 1) ?_).left
  rw [← hpow, MonObj.comp_pow, equalizer.condition, MonObj.comp_one, one_pow]

theorem isOfNaiveExactOrder_pow_unit {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {Z : Over S} {P : Z ⟶ Over.mk E.structureMap} {M : ℕ} [NeZero M]
    (hP : E.IsOfNaiveExactOrder P M) (u : (ZMod M)ˣ) :
    E.IsOfNaiveExactOrder (P ^ u.val.val) M := by
  have hcop : Nat.Coprime u.val.val M := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  exact isOfNaiveExactOrder_pow_of_coprime hP hcop

/-- Diamond endomorphism `⟨u⟩ : EllObj.yOne B M ⟶ EllObj.yOne B M` over any base scheme `B`
classifying `(E, P) ↦ (E, u · P)` for `4 ≤ M` and `u : (ZMod M)ˣ`. -/
noncomputable def yOneDiamondEllHom (B : Scheme.{u}) (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) : EllObj.yOne B M ⟶ EllObj.yOne B M :=
  (EllObj.existsUnique_hom_yOne h4
    (isOfNaiveExactOrder_pow_unit
      (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := M)) u)).choose

theorem yOneDiamondEllHom_pointsPullback (B : Scheme.{u}) (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    EllipticCurveGeom.pointsPullback
        (yOneDiamondEllHom B M h4 u ≫ EllObj.yOneι B M).isPullback
        (yOneDiamondEllHom B M h4 u ≫ EllObj.yOneι B M).zero_total
        (EllObj.universalTatePoint B) =
      (EllObj.yOnePoint (B := B) (N := M)) ^ u.val.val :=
  (EllObj.existsUnique_hom_yOne h4
    (isOfNaiveExactOrder_pow_unit
      (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := M)) u)).choose_spec.1

theorem yOneDiamondEllHom_unique (B : Scheme.{u}) (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) (k : EllObj.yOne B M ⟶ EllObj.yOne B M)
    (hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B M).isPullback
      (k ≫ EllObj.yOneι B M).zero_total (EllObj.universalTatePoint B) =
      (EllObj.yOnePoint (B := B) (N := M)) ^ u.val.val) :
    k = yOneDiamondEllHom B M h4 u :=
  (EllObj.existsUnique_hom_yOne h4
    (isOfNaiveExactOrder_pow_unit
      (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := M)) u)).choose_spec.2
    k hk

@[simp]
theorem yOneDiamondEllHom_one (B : Scheme.{u}) (M : ℕ) [NeZero M] (h4 : 4 ≤ M) :
    yOneDiamondEllHom B M h4 1 = 𝟙 (EllObj.yOne B M) := by
  symm
  refine yOneDiamondEllHom_unique B M h4 1 (𝟙 _) ?_
  have h1 : ((1 : (ZMod M)ˣ).val.val) = 1 := by
    change (1 : ZMod M).val = 1
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h1, pow_one]
  exact (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 (𝟙 _)).symm.trans
    (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4)

theorem yOneDiamondEllHom_comp (B : Scheme.{u}) (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u v : (ZMod M)ˣ) :
    yOneDiamondEllHom B M h4 u ≫ yOneDiamondEllHom B M h4 v =
      yOneDiamondEllHom B M h4 (u * v) := by
  refine yOneDiamondEllHom_unique B M h4 (u * v) _ ?_
  let ku := yOneDiamondEllHom B M h4 u
  let kv := yOneDiamondEllHom B M h4 v
  have hid : EllipticCurveGeom.pointsPullback
      (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).isPullback
      (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).zero_total
      (EllObj.universalTatePoint B) = EllObj.yOnePoint (B := B) (N := M) :=
    (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 (𝟙 _)).symm.trans
      (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4)
  have hp : EllipticCurveGeom.pointsPullback
      ((ku ≫ kv) ≫ EllObj.yOneι B M).isPullback
      ((ku ≫ kv) ≫ EllObj.yOneι B M).zero_total
      (EllObj.universalTatePoint B) =
    EllipticCurveGeom.pointsPullback ku.isPullback ku.zero_total
      (EllipticCurveGeom.pointsPullback
        (kv ≫ EllObj.yOneι B M).isPullback
        (kv ≫ EllObj.yOneι B M).zero_total
        (EllObj.universalTatePoint B)) := by
    refine ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_).symm
    have h1 := EllipticCurveGeom.pointsPullback_left_comp ku.isPullback ku.zero_total
      (EllipticCurveGeom.pointsPullback
        (kv ≫ EllObj.yOneι B M).isPullback
        (kv ≫ EllObj.yOneι B M).zero_total
        (EllObj.universalTatePoint B))
    have h2 := EllipticCurveGeom.pointsPullback_left_comp
      (kv ≫ EllObj.yOneι B M).isPullback
      (kv ≫ EllObj.yOneι B M).zero_total
      (EllObj.universalTatePoint B)
    rw [Category.assoc ku kv (EllObj.yOneι B M),
      EllObj.comp_total ku (kv ≫ EllObj.yOneι B M), EllObj.comp_base ku (kv ≫ EllObj.yOneι B M),
      ← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  have hu : EllipticCurveGeom.pointsPullback ku.isPullback ku.zero_total
      (EllObj.yOnePoint (B := B) (N := M)) =
      (EllObj.yOnePoint (B := B) (N := M)) ^ u.val.val := by
    have h1 := EllipticCurveGeom.pointsPullback_left_comp ku.isPullback ku.zero_total
      (EllObj.yOnePoint (B := B) (N := M))
    have h2 : (EllObj.yOnePoint (B := B) (N := M)).left ≫ (EllObj.yOneι B M).total =
        (EllObj.yOneι B M).base ≫ (EllObj.universalTatePoint B).left := by
      have h2' := EllipticCurveGeom.pointsPullback_left_comp
        (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).isPullback
        (𝟙 (EllObj.yOne B M) ≫ EllObj.yOneι B M).zero_total
        (EllObj.universalTatePoint B)
      rw [hid] at h2'
      simpa [EllObj.comp_total, EllObj.comp_base, EllObj.id_total, EllObj.id_base] using h2'
    have h3 : EllipticCurveGeom.pointsPullback ku.isPullback ku.zero_total
        (EllObj.yOnePoint (B := B) (N := M)) =
      EllipticCurveGeom.pointsPullback (ku ≫ EllObj.yOneι B M).isPullback
        (ku ≫ EllObj.yOneι B M).zero_total (EllObj.universalTatePoint B) :=
      (EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr (by
        rw [EllObj.comp_total, EllObj.comp_base, ← Category.assoc, h1, Category.assoc, h2,
          Category.assoc])
    exact h3.trans (yOneDiamondEllHom_pointsPullback B M h4 u)
  rw [hp, yOneDiamondEllHom_pointsPullback B M h4 v, map_pow, hu, ← pow_mul]
  exact pow_eq_pow_of_zmod_eq
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := M)).pow_eq_one
    (by simp)

/-- Diamond isomorphism `EllObj.yOne B M ≅ EllObj.yOne B M` over any base scheme `B`. -/
noncomputable def yOneDiamondEllIso (B : Scheme.{u}) (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) : EllObj.yOne B M ≅ EllObj.yOne B M where
  hom := yOneDiamondEllHom B M h4 u
  inv := yOneDiamondEllHom B M h4 u⁻¹
  hom_inv_id := by rw [yOneDiamondEllHom_comp, mul_inv_cancel, yOneDiamondEllHom_one]
  inv_hom_id := by rw [yOneDiamondEllHom_comp, inv_mul_cancel, yOneDiamondEllHom_one]

/-- **Algebraic Diamond Automorphism on `Y₁(M)_R`**: for any commutative ring `R`, `4 ≤ M`, and
`u : (ZMod M)ˣ`, the scheme automorphism `(EllObj.yOne (Spec (.of R)) M).base ≅ ...` sending
`(E, P) ↦ (E, u · P)` over `Spec R`. -/
noncomputable def yOneDiamondAut (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    (EllObj.yOne (Spec (.of R)) M).base ≅ (EllObj.yOne (Spec (.of R)) M).base where
  hom := (yOneDiamondEllIso (Spec (.of R)) M h4 u).hom.base
  inv := (yOneDiamondEllIso (Spec (.of R)) M h4 u).inv.base
  hom_inv_id := by
    rw [← EllObj.comp_base, (yOneDiamondEllIso (Spec (.of R)) M h4 u).hom_inv_id, EllObj.id_base]
  inv_hom_id := by
    rw [← EllObj.comp_base, (yOneDiamondEllIso (Spec (.of R)) M h4 u).inv_hom_id, EllObj.id_base]

theorem yOneDiamondAut_hom_structureMap (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    (yOneDiamondAut R M h4 u).hom ≫ (EllObj.yOne (Spec (.of R)) M).structureMap =
      (EllObj.yOne (Spec (.of R)) M).structureMap :=
  (yOneDiamondEllIso (Spec (.of R)) M h4 u).hom.base_structureMap

@[simp]
theorem yOneDiamondAut_one (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M) :
    yOneDiamondAut R M h4 1 = Iso.refl _ := by
  ext
  change (yOneDiamondEllHom (Spec (.of R)) M h4 1).base = 𝟙 _
  rw [yOneDiamondEllHom_one, EllObj.id_base]

theorem yOneDiamondAut_mul (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u v : (ZMod M)ˣ) :
    yOneDiamondAut R M h4 (u * v) = yOneDiamondAut R M h4 u ≪≫ yOneDiamondAut R M h4 v := by
  ext
  change (yOneDiamondEllHom (Spec (.of R)) M h4 (u * v)).base =
    (yOneDiamondEllHom (Spec (.of R)) M h4 u).base ≫
      (yOneDiamondEllHom (Spec (.of R)) M h4 v).base
  rw [← EllObj.comp_base, yOneDiamondEllHom_comp]

@[simp]
theorem yOneDiamondAut_inv (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    yOneDiamondAut R M h4 u⁻¹ = (yOneDiamondAut R M h4 u).symm := by
  ext; rfl

private theorem appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

private theorem appTop_id_apply {X : Scheme.{u}} (x : Γ(X, ⊤)) :
    (Scheme.Hom.appTop (𝟙 X)).hom x = x := by
  rw [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply]

/-- Ring automorphism on global sections `Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)` induced by
the diamond automorphism `yOneDiamondAut R M h4 u`. -/
noncomputable def yOneDiamondCoordAut (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤) ≃+*
      Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤) where
  toFun := (yOneDiamondAut R M h4 u).hom.appTop.hom
  invFun := (yOneDiamondAut R M h4 u).inv.appTop.hom
  left_inv x := by
    rw [← appTop_comp_apply, (yOneDiamondAut R M h4 u).inv_hom_id, appTop_id_apply]
  right_inv x := by
    rw [← appTop_comp_apply, (yOneDiamondAut R M h4 u).hom_inv_id, appTop_id_apply]
  map_mul' := map_mul _
  map_add' := map_add _

theorem yOneDiamondCoordAut_structureMap (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) (r : R) :
    yOneDiamondCoordAut R M h4 u
        (((Scheme.ΓSpecIso (.of R)).inv ≫
          (EllObj.yOne (Spec (.of R)) M).structureMap.appTop).hom r) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (EllObj.yOne (Spec (.of R)) M).structureMap.appTop).hom r := by
  change (yOneDiamondAut R M h4 u).hom.appTop.hom
      ((EllObj.yOne (Spec (.of R)) M).structureMap.appTop.hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
    (EllObj.yOne (Spec (.of R)) M).structureMap.appTop.hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r)
  rw [← appTop_comp_apply, yOneDiamondAut_hom_structureMap]

@[simp]
theorem yOneDiamondCoordAut_one (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M) :
    yOneDiamondCoordAut R M h4 1 = RingEquiv.refl _ := by
  ext x
  change (yOneDiamondAut R M h4 1).hom.appTop.hom x = x
  rw [yOneDiamondAut_one]
  exact appTop_id_apply x

theorem yOneDiamondCoordAut_mul (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u v : (ZMod M)ˣ) :
    yOneDiamondCoordAut R M h4 (u * v) =
      (yOneDiamondCoordAut R M h4 v).trans (yOneDiamondCoordAut R M h4 u) := by
  ext x
  change (yOneDiamondAut R M h4 (u * v)).hom.appTop.hom x =
    (yOneDiamondAut R M h4 u).hom.appTop.hom ((yOneDiamondAut R M h4 v).hom.appTop.hom x)
  rw [yOneDiamondAut_mul]
  exact appTop_comp_apply (yOneDiamondAut R M h4 u).hom (yOneDiamondAut R M h4 v).hom x

@[simp]
theorem yOneDiamondCoordAut_inv (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    yOneDiamondCoordAut R M h4 u⁻¹ = (yOneDiamondCoordAut R M h4 u).symm := by
  ext x; rfl

/-- Canonical lift of a ring automorphism `e : A ≃+* A` of an integral domain to its fraction
field `FractionRing A ≃+* FractionRing A`. -/
noncomputable def fractionRingRingEquiv {A : Type*} [CommRing A] [IsDomain A] (e : A ≃+* A) :
    FractionRing A ≃+* FractionRing A :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors A) (T := nonZeroDivisors A)
    (FractionRing A) (FractionRing A) e
    (by
      ext x
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ (map_ne_zero_iff e e.injective).mpr ha,
        fun hx ↦ ⟨e.symm x, (map_ne_zero_iff e.symm e.symm.injective).mpr hx,
          e.apply_symm_apply x⟩⟩)

@[simp]
theorem fractionRingRingEquiv_algebraMap {A : Type*} [CommRing A] [IsDomain A] (e : A ≃+* A)
    (a : A) :
    fractionRingRingEquiv e (algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors A) (T := nonZeroDivisors A) _ a

@[simp]
theorem fractionRingRingEquiv_refl {A : Type*} [CommRing A] [IsDomain A] :
    fractionRingRingEquiv (RingEquiv.refl A) = RingEquiv.refl (FractionRing A) := by
  apply RingEquiv.toRingHom_injective
  exact IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a ↦ by simp)

theorem fractionRingRingEquiv_trans {A : Type*} [CommRing A] [IsDomain A] (e₁ e₂ : A ≃+* A) :
    fractionRingRingEquiv (e₁.trans e₂) =
      (fractionRingRingEquiv e₁).trans (fractionRingRingEquiv e₂) := by
  apply RingEquiv.toRingHom_injective
  exact IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a ↦ by simp)

@[simp]
theorem fractionRingRingEquiv_symm {A : Type*} [CommRing A] [IsDomain A] (e : A ≃+* A) :
    fractionRingRingEquiv e.symm = (fractionRingRingEquiv e).symm := by
  ext x
  apply (fractionRingRingEquiv e).injective
  have hinv := congrArg (fun f : FractionRing A ≃+* FractionRing A ↦ f x)
    ((fractionRingRingEquiv_trans e.symm e).symm.trans (by
      rw [RingEquiv.symm_trans_self, fractionRingRingEquiv_refl]))
  simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at hinv
  exact hinv.trans (RingEquiv.apply_symm_apply _ x).symm

/-- Field automorphism on `FractionRing Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)` induced by the
algebraic diamond automorphism `yOneDiamondAut R M h4 u`. -/
noncomputable def yOneDiamondFuncAut (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)] (u : (ZMod M)ˣ) :
    FractionRing Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤) ≃+*
      FractionRing Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤) :=
  fractionRingRingEquiv (yOneDiamondCoordAut R M h4 u)

@[simp]
theorem yOneDiamondFuncAut_one (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)] :
    yOneDiamondFuncAut R M h4 1 = RingEquiv.refl _ := by
  rw [yOneDiamondFuncAut, yOneDiamondCoordAut_one, fractionRingRingEquiv_refl]

theorem yOneDiamondFuncAut_mul (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)] (u v : (ZMod M)ˣ) :
    yOneDiamondFuncAut R M h4 (u * v) =
      (yOneDiamondFuncAut R M h4 v).trans (yOneDiamondFuncAut R M h4 u) := by
  rw [yOneDiamondFuncAut, yOneDiamondCoordAut_mul, fractionRingRingEquiv_trans]; rfl

@[simp]
theorem yOneDiamondFuncAut_inv (R : Type u) [CommRing R] (M : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain Γ((EllObj.yOne (Spec (.of R)) M).base, ⊤)] (u : (ZMod M)ˣ) :
    yOneDiamondFuncAut R M h4 u⁻¹ = (yOneDiamondFuncAut R M h4 u).symm := by
  rw [yOneDiamondFuncAut, yOneDiamondCoordAut_inv, fractionRingRingEquiv_symm]; rfl

/-- `ZMod ℓ`-algebra diamond automorphism of `ModCurveCoordRing M ℓ`. -/
noncomputable def modCurveDiamondCoordAut (M ℓ : ℕ) [NeZero M] (h4 : 4 ≤ M) (u : (ZMod M)ˣ) :
    ModCurveCoordRing M ℓ ≃ₐ[ZMod ℓ] ModCurveCoordRing M ℓ :=
  AlgEquiv.ofRingEquiv (f := yOneDiamondCoordAut (ZMod ℓ) M h4 u)
    (yOneDiamondCoordAut_structureMap (ZMod ℓ) M h4 u)

/-- `ZMod ℓ`-algebra diamond automorphism `modCurveDiamondAut M ℓ h4 u` of
`ModCurveFunctionField M ℓ`. -/
noncomputable def modCurveDiamondAut (M ℓ : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)] (u : (ZMod M)ˣ) :
    ModCurveFunctionField M ℓ ≃ₐ[ZMod ℓ] ModCurveFunctionField M ℓ :=
  AlgEquiv.ofRingEquiv (f := yOneDiamondFuncAut (ZMod ℓ) M h4 u) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (ZMod ℓ) (ModCurveCoordRing M ℓ)
      (ModCurveFunctionField M ℓ)]
    change fractionRingRingEquiv (yOneDiamondCoordAut (ZMod ℓ) M h4 u)
        (algebraMap (ModCurveCoordRing M ℓ) (ModCurveFunctionField M ℓ)
          (((Scheme.ΓSpecIso (.of (ZMod ℓ))).inv ≫
            (EllObj.yOne (Spec (.of (ZMod ℓ))) M).structureMap.appTop).hom c)) = _
    rw [fractionRingRingEquiv_algebraMap, yOneDiamondCoordAut_structureMap (ZMod ℓ) M h4 u c]
    rfl

@[simp]
theorem modCurveDiamondAut_one (M ℓ : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)] :
    modCurveDiamondAut M ℓ h4 1 = 1 := by
  ext x
  change yOneDiamondFuncAut (ZMod ℓ) M h4 1 x = x
  rw [yOneDiamondFuncAut_one]; rfl

theorem modCurveDiamondAut_mul (M ℓ : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)] (u v : (ZMod M)ˣ) :
    modCurveDiamondAut M ℓ h4 (u * v) =
      modCurveDiamondAut M ℓ h4 u * modCurveDiamondAut M ℓ h4 v := by
  ext x
  change yOneDiamondFuncAut (ZMod ℓ) M h4 (u * v) x =
    yOneDiamondFuncAut (ZMod ℓ) M h4 u (yOneDiamondFuncAut (ZMod ℓ) M h4 v x)
  rw [yOneDiamondFuncAut_mul]; rfl

@[simp]
theorem modCurveDiamondAut_inv (M ℓ : ℕ) [NeZero M] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)] (u : (ZMod M)ˣ) :
    modCurveDiamondAut M ℓ h4 u⁻¹ = (modCurveDiamondAut M ℓ h4 u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← modCurveDiamondAut_mul, inv_mul_cancel, modCurveDiamondAut_one]

/-- Diamond correspondence `modCurveDiamondCorr M ℓ h4 hF hex u : CorrZero hF hex` on
`ModCurveFunctionField M ℓ`. -/
noncomputable def modCurveDiamondCorr (M ℓ : ℕ) [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (u : (ZMod M)ˣ) : CorrZero hF hex :=
  autCorr hF hex (modCurveDiamondAut M ℓ h4 u)

@[simp]
theorem modCurveDiamondCorr_one (M ℓ : ℕ) [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ)) :
    modCurveDiamondCorr M ℓ h4 hF hex 1 = 1 := by
  rw [modCurveDiamondCorr, modCurveDiamondAut_one, autCorr_one]

theorem modCurveDiamondCorr_mul (M ℓ : ℕ) [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (u v : (ZMod M)ˣ) :
    modCurveDiamondCorr M ℓ h4 hF hex (u * v) =
      modCurveDiamondCorr M ℓ h4 hF hex u * modCurveDiamondCorr M ℓ h4 hF hex v := by
  rw [modCurveDiamondCorr, modCurveDiamondAut_mul, autCorr_mul]; rfl

theorem modCurveDiamondCorr_comm_frobCorr (M ℓ : ℕ) [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (u : (ZMod M)ˣ) :
    modCurveDiamondCorr M ℓ h4 hF hex u * frobCorr hF hex =
      frobCorr hF hex * modCurveDiamondCorr M ℓ h4 hF hex u :=
  autCorr_comm_frobCorr hF hex (modCurveDiamondAut M ℓ h4 u)

theorem modCurveDiamondCorr_transpose_eq_inv (M ℓ : ℕ) [NeZero M] [Fact ℓ.Prime] (h4 : 4 ≤ M)
    [IsDomain (ModCurveCoordRing M ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField M ℓ))
    (u : (ZMod M)ˣ) :
    autCorrTranspose hF hex (modCurveDiamondAut M ℓ h4 u) =
      modCurveDiamondCorr M ℓ h4 hF hex u⁻¹ := by
  rw [autCorrTranspose_eq_inv, ← modCurveDiamondAut_inv]; rfl

end AlgebraicDiamond

/-! ### 2. Full Hecke Algebra Reduction Homomorphism and Assembly -/

section FullHeckeReduction

/-- Two ring homomorphisms out of `HidaFamily.fullHeckeAlgebraInt M k` coincide whenever they
agree on all prime Hecke operators `heckeTCuspNat k q` and all diamond operators
`diamondOpCusp k u`. -/
theorem ringHom_fullHeckeAlgebraInt_ext {M : ℕ} [NeZero M] {k : ℤ} {R : Type*} [Ring R]
    {φ₁ φ₂ : HidaFamily.fullHeckeAlgebraInt M k →+* R}
    (hT : ∀ (q : ℕ) (hq : q.Prime),
      φ₁ ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M k hq⟩ =
      φ₂ ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M k hq⟩)
    (hD : ∀ u : (ZMod M)ˣ,
      φ₁ ⟨diamondOpCusp k u, HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M k u⟩ =
      φ₂ ⟨diamondOpCusp k u, HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M k u⟩) :
    φ₁ = φ₂ := by
  refine RingHom.ext fun ⟨x, hx⟩ ↦ ?_
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨⟨q, hq⟩, rfl⟩ | ⟨u, rfl⟩
    · exact hT q hq
    · exact hD u
  | algebraMap z =>
    change φ₁ (z : HidaFamily.fullHeckeAlgebraInt M k) =
      φ₂ (z : HidaFamily.fullHeckeAlgebraInt M k)
    rw [map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change φ₁ (⟨x, hx⟩ + ⟨y, hy⟩) = φ₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [φ₁.map_add ⟨x, hx⟩ ⟨y, hy⟩, φ₂.map_add ⟨x, hx⟩ ⟨y, hy⟩, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change φ₁ (⟨x, hx⟩ * ⟨y, hy⟩) = φ₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [φ₁.map_mul ⟨x, hx⟩ ⟨y, hy⟩, φ₂.map_mul ⟨x, hx⟩ ⟨y, hy⟩, ihx, ihy]

/-- If `act : R₀ →+* End_ℂ(S_k(Γ₁(M)))` hits every prime `heckeTCuspNat` and every `diamondOpCusp`,
then `HidaFamily.fullHeckeAlgebraInt M k` is contained in the range of `act`. -/
theorem fullHeckeAlgebraInt_le_range {M : ℕ} [NeZero M] {k : ℤ} {R₀ : Type*} [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u) :
    HidaFamily.fullHeckeAlgebraInt M k ≤ act.toIntAlgHom.range := by
  rw [HidaFamily.fullHeckeAlgebraInt_le_iff]
  exact ⟨fun q hq ↦ ⟨T₀ q, hT q hq⟩, fun u ↦ ⟨D₀ u, hD u⟩⟩

/-- Canonical injective lift `HidaFamily.fullHeckeAlgebraInt M k →+* R₀` along an injective
representation `act : R₀ →+* End_ℂ(S_k(Γ₁(M)))` matching all prime Hecke and diamond generators. -/
noncomputable def fullHeckeAlgebraIntLiftOfFaithful {M : ℕ} [NeZero M] {k : ℤ} {R₀ : Type*}
    [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u) :
    HidaFamily.fullHeckeAlgebraInt M k →+* R₀ :=
  let hle := fullHeckeAlgebraInt_le_range act T₀ D₀ hT hD
  let e : R₀ ≃+* act.range :=
    RingEquiv.ofBijective act.rangeRestrict
      ⟨fun _ _ h ↦ hact_inj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩
  let inc : HidaFamily.fullHeckeAlgebraInt M k →+* act.range :=
    { toFun := fun x ↦ ⟨x.1, hle x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  e.symm.toRingHom.comp inc

@[simp]
theorem act_fullHeckeAlgebraIntLiftOfFaithful {M : ℕ} [NeZero M] {k : ℤ} {R₀ : Type*} [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u)
    (x : HidaFamily.fullHeckeAlgebraInt M k) :
    act (fullHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD x) = x.1 := by
  let hle := fullHeckeAlgebraInt_le_range act T₀ D₀ hT hD
  let e : R₀ ≃+* act.range :=
    RingEquiv.ofBijective act.rangeRestrict
      ⟨fun _ _ h ↦ hact_inj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hle x.2⟩)

@[simp]
theorem fullHeckeAlgebraIntLiftOfFaithful_hecke {M : ℕ} [NeZero M] {k : ℤ} {R₀ : Type*} [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u)
    {q : ℕ} (hq : q.Prime) :
    fullHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD
        ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
          HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M k hq⟩ = T₀ q :=
  hact_inj
    ((act_fullHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD _).trans (hT q hq).symm)

@[simp]
theorem fullHeckeAlgebraIntLiftOfFaithful_diamond {M : ℕ} [NeZero M] {k : ℤ} {R₀ : Type*}
    [Ring R₀]
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u)
    (u : (ZMod M)ˣ) :
    fullHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD
        ⟨diamondOpCusp k u, HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M k u⟩ = D₀ u :=
  hact_inj ((act_fullHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT hD _).trans (hD u).symm)

/-- **Full Hecke Algebra Reduction Homomorphism**: given a target ring `R` and a faithful
characteristic-`0` lift `(R₀, red, act, T₀, D₀)` matching `heckeTCuspNat` and `diamondOpCusp`,
constructs the canonical ring homomorphism `HidaFamily.fullHeckeAlgebraInt M k →+* R` sending
`heckeTCuspNat k q ↦ red (T₀ q)` and `diamondOpCusp k u ↦ red (D₀ u)`. -/
noncomputable def fullHeckeAlgebraIntHomOfFaithful {M : ℕ} [NeZero M] {k : ℤ}
    {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u) :
    HidaFamily.fullHeckeAlgebraInt M k →+* R :=
  red.comp (fullHeckeAlgebraIntLiftOfFaithful act hact_inj T₀ D₀ hT_act hD_act)

theorem fullHeckeAlgebraIntHomOfFaithful_hecke {M : ℕ} [NeZero M] {k : ℤ}
    {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀) (T_R : ℕ → R)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u)
    (hT_red : ∀ (q : ℕ), q.Prime → red (T₀ q) = T_R q)
    {q : ℕ} (hq : q.Prime) :
    fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
        ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
          HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M k hq⟩ = T_R q := by
  rw [fullHeckeAlgebraIntHomOfFaithful, RingHom.comp_apply,
    fullHeckeAlgebraIntLiftOfFaithful_hecke act hact_inj T₀ D₀ hT_act hD_act hq, hT_red q hq]

theorem fullHeckeAlgebraIntHomOfFaithful_diamond {M : ℕ} [NeZero M] {k : ℤ}
    {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀) (D_R : (ZMod M)ˣ → R)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u)
    (hD_red : ∀ u : (ZMod M)ˣ, red (D₀ u) = D_R u)
    (u : (ZMod M)ˣ) :
    fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
        ⟨diamondOpCusp k u, HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M k u⟩ = D_R u := by
  rw [fullHeckeAlgebraIntHomOfFaithful, RingHom.comp_apply,
    fullHeckeAlgebraIntLiftOfFaithful_diamond, hD_red u]

/-- Existence and uniqueness of the full Hecke algebra reduction homomorphism
`HidaFamily.fullHeckeAlgebraInt M k →+* R` sending `heckeTCuspNat k q ↦ T_R q` and
`diamondOpCusp k u ↦ D_R u` from a faithful characteristic-`0` lift. -/
theorem ringHom_fullHeckeAlgebraInt_of_commuting_faithful {M : ℕ} [NeZero M] {k : ℤ}
    {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) k))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀) (T_R : ℕ → R) (D_R : (ZMod M)ˣ → R)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ k q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp k u)
    (hT_red : ∀ (q : ℕ), q.Prime → red (T₀ q) = T_R q)
    (hD_red : ∀ u : (ZMod M)ˣ, red (D₀ u) = D_R u) :
    ∃! redFull : HidaFamily.fullHeckeAlgebraInt M k →+* R,
      (∀ (q : ℕ) (hq : q.Prime),
        redFull ⟨@heckeTCuspNat M _ k q ⟨hq.ne_zero⟩,
          HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M k hq⟩ = T_R q) ∧
      ∀ u : (ZMod M)ˣ,
        redFull ⟨diamondOpCusp k u,
          HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M k u⟩ = D_R u := by
  refine ⟨fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act,
    ⟨fun q hq ↦ fullHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj T₀ D₀ T_R hT_act hD_act
        hT_red hq,
     fun u ↦ fullHeckeAlgebraIntHomOfFaithful_diamond red act hact_inj T₀ D₀ D_R hT_act hD_act
        hD_red u⟩,
    fun φ ⟨hφT, hφD⟩ ↦ ringHom_fullHeckeAlgebraInt_ext
      (fun q hq ↦ (hφT q hq).trans (fullHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj
        T₀ D₀ T_R hT_act hD_act hT_red hq).symm)
      (fun u ↦ (hφD u).trans (fullHeckeAlgebraIntHomOfFaithful_diamond red act hact_inj
        T₀ D₀ D_R hT_act hD_act hD_red u).symm)⟩

theorem restrictFullHeckeHom_of_commuting_faithful_hecke {M ℓ : ℕ} [NeZero M]
    {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀) (T_R : ℕ → R)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (hT_red : ∀ (q : ℕ), q.Prime → red (T₀ q) = T_R q)
    {q : ℕ} (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ) :
    restrictFullHeckeHom (ℓ := ℓ)
        (fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act)
        ⟨@heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt M ℓ hq hqMℓ⟩ = T_R q :=
  fullHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj T₀ D₀ T_R hT_act hD_act hT_red hq

theorem restrictFullHeckeHom_of_commuting_faithful_diamond {M ℓ : ℕ} [NeZero M]
    {R₀ R : Type*} [Ring R₀] [Ring R]
    (red : R₀ →+* R)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod M)ˣ → R₀) (D_R : (ZMod M)ˣ → R)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime), act (T₀ q) = @heckeTCuspNat M _ 2 q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (hD_red : ∀ u : (ZMod M)ˣ, red (D₀ u) = D_R u)
    (u : (ZMod M)ˣ) :
    restrictFullHeckeHom (ℓ := ℓ)
        (fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act)
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt M ℓ u⟩ = D_R u :=
  fullHeckeAlgebraIntHomOfFaithful_diamond red act hact_inj T₀ D₀ D_R hT_act hD_act hD_red u

/-- **End-to-End Assembly for `ModCurveFunctionField (auxLevel N ℓ) ℓ`**: given a faithful
characteristic-`0` Hecke lift reducing to `ZMod ℓ`-defined dual-involution Hecke spans and the
algebraic diamond correspondences `modCurveDiamondCorr`, automatically discharges `redFull`,
`hstar_frob`, `hstar_hecke`, `hstar_diamond`, `hcomm_hecke`, and `hcomm_diamond` and invokes
`CastelnuovoSemisimplicity.modCurve_degenerate_frobenius_power`. -/
theorem modCurve_degenerate_frobenius_power_of_hecke_spans {N ℓ : ℕ} [NeZero N] [hℓ : Fact ℓ.Prime]
    (hℓN : ¬ ℓ ∣ N) (f : Newform N 2)
    (hGal : ∀ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
      ∃ f' : Newform N 2,
        (∀ u : (ZMod N)ˣ,
          (f'.χ u : ℂ) = (σ ⟨(f.χ u : ℂ),
            mem_algebraicClosure_iff'.mpr (f.χ.isIntegral_coe_apply u).tower_top⟩ : ℂ)) ∧
        ∀ n : ℕ, (qExpansion 1 f'.toCuspForm).coeff n =
          (σ ⟨(qExpansion 1 f.toCuspForm).coeff n,
            mem_algebraicClosure_iff'.mpr
              (f.isIntegral_qExpansion_coeff le_rfl n).tower_top⟩ : ℂ))
    (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
      4 * (f.χ (ZMod.unitOfCoprime ℓ
        ((hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2).coprime_dvd_right
          (auxLevel_spec N ℓ hℓ.out hℓN).2.1)) : ℂ) * (ℓ : ℂ))
    [IsDomain (ModCurveCoordRing (auxLevel N ℓ) ℓ)]
    (hF : IsFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    (hex : IsIntegrallyClosedIn (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ))
    [StarRing (CorrZero hF hex)]
    (hstar_span : ∀ {E : Type} [Field E] [Algebra (AlgebraicClosure (ZMod ℓ)) E]
      (hE : IsFunctionField (AlgebraicClosure (ZMod ℓ)) E)
      (ι₁ ι₂ : GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex →ₐ[
        AlgebraicClosure (ZMod ℓ)] E)
      [FiniteDimensional ι₁.fieldRange E] [FiniteDimensional ι₂.fieldRange E],
      star (mkSpanCorr hF hex hE ι₁ ι₂) = mkSpanCorr hF hex hE ι₂ ι₁)
    (d' : CorrZero hF hex →+ ℤ)
    (hd'_pos : ∀ ξ : CorrZero hF hex, ξ ≠ 0 → 0 < d' (star ξ * ξ))
    {R₀ : Type*} [Ring R₀]
    (red : R₀ →+* CorrZero hF hex)
    (act : R₀ →+* Module.End ℂ (CuspForm ((Gamma1 (auxLevel N ℓ)).map (mapGL ℝ)) 2))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → R₀) (D₀ : (ZMod (auxLevel N ℓ))ˣ → R₀)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime),
      act (T₀ q) = @heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod (auxLevel N ℓ))ˣ, act (D₀ u) = diamondOpCusp 2 u)
    (hD_red : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      red (D₀ u) = modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex u)
    (hT_spans : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod ℓ) E)
        (hE : IsFunctionField (ZMod ℓ) E) (hexE : IsIntegrallyClosedIn (ZMod ℓ) E)
        (ι₁ ι₂ : ModCurveFunctionField (auxLevel N ℓ) ℓ →ₐ[ZMod ℓ] E)
        (_ : FiniteDimensional ι₁.fieldRange E) (_ : FiniteDimensional ι₂.fieldRange E)
        (w : E ≃ₐ[ZMod ℓ] E),
        w.toAlgHom.comp ι₁ = ι₂ ∧
        w.toAlgHom.comp ι₂ = ι₁.comp
          (modCurveDiamondAut (auxLevel N ℓ) ℓ
            (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega)
            (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
              fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))).toAlgHom ∧
        red (T₀ q) = baseChangeSpanCorr hF hex hE hexE ι₂ ι₁)
    (hes : frobCorr hF hex ^ 2 -
      red (T₀ ℓ) * frobCorr hF hex +
      modCurveDiamondCorr (auxLevel N ℓ) ℓ
        (by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega) hF hex
        (ZMod.unitOfCoprime ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
        (ℓ : CorrZero hF hex) = 0) :
    let M := auxLevel N ℓ
    let hNM := (auxLevel_spec N ℓ hℓ.out hℓN).2.1
    let s := totientExponent M
    let redFull :=
      fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
    5 ≤ M ∧ 4 ≤ s ∧ Even s ∧ IsAffine (ModCurveBase M ℓ) ∧
      ∃ (N₁ : ℕ) (E₁ : primeToLevelEllHeckeAlgebraInt M ℓ),
        0 < N₁ ∧
        E₁.1 (oldspaceEigenform f hNM) = (N₁ : ℂ) • oldspaceEigenform f hNM ∧
        restrictFullHeckeHom redFull E₁ * frobCorr hF hex ^ s =
          (ℓ ^ (s / 2) : ℕ) • restrictFullHeckeHom redFull E₁ := by
  have h4 : 4 ≤ auxLevel N ℓ := by have := (auxLevel_spec N ℓ hℓ.out hℓN).1; omega
  let redFull :=
    fullHeckeAlgebraIntHomOfFaithful red act hact_inj T₀ D₀ hT_act hD_act
  have hredT (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ) :
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ =
        red (T₀ q) :=
    restrictFullHeckeHom_of_commuting_faithful_hecke red act hact_inj T₀ D₀ (fun q ↦ red (T₀ q))
      hT_act hD_act (fun _ _ ↦ rfl) hq hqMℓ
  have hredD (u : (ZMod (auxLevel N ℓ))ˣ) :
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ =
        modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex u :=
    restrictFullHeckeHom_of_commuting_faithful_diamond red act hact_inj T₀ D₀
      (modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex) hT_act hD_act hD_red u
  have hstar_frob : star (frobCorr hF hex) = verschiebungCorr hF hex := by
    let _ := (finrank_and_purelyInseparable_geomRelFrobenius hF hex).1
    let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex)
    exact hstar_span (isFunctionField_geomFunctionField hF hex)
      (geomRelFrobeniusAlgHom hF hex) (AlgHom.id _ _)
  have hstar_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      star (restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩) =
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u⁻¹,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⁻¹⟩ := fun u ↦ by
    rw [hredD u, hredD u⁻¹]
    let _ := finiteDimensional_algEquiv_fieldRange
      (geomBaseChangeAut hF hex (modCurveDiamondAut (auxLevel N ℓ) ℓ h4 u))
    let _ := finiteDimensional_id_fieldRange (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) (ModCurveFunctionField (auxLevel N ℓ) ℓ) hF hex)
    exact (hstar_span (isFunctionField_geomFunctionField hF hex)
      (geomBaseChangeAut hF hex (modCurveDiamondAut (auxLevel N ℓ) ℓ h4 u)).toAlgHom
      (AlgHom.id _ _)).trans (modCurveDiamondCorr_transpose_eq_inv (auxLevel N ℓ) ℓ h4 hF hex u)
  have hstar_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      star (restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩) =
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2
          (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr
            fun hdiv ↦ hqMℓ (dvd_mul_of_dvd_left hdiv ℓ)))⁻¹,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ _⟩ *
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ := by
    intro q hq hqMℓ
    obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, w, hw₁, hw₂, hTq⟩ := hT_spans q hq hqMℓ
    let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₁
    let _ := finiteDimensional_geomBaseChangeAlgHom_fieldRange hF hex hE hexE ι₂
    rw [hredT q hq hqMℓ, hredD, hTq]
    have hst : star (baseChangeSpanCorr hF hex hE hexE ι₂ ι₁) =
        baseChangeSpanCorr hF hex hE hexE ι₁ ι₂ :=
      hstar_span (isFunctionField_geomFunctionField hE hexE)
        (geomBaseChangeAlgHom hF hex hE hexE ι₂)
        (geomBaseChangeAlgHom hF hex hE hexE ι₁)
    rw [hst, (baseChangeSpanCorr_transpose_of_dual_involution hF hex hE hexE ι₁ ι₂ w _ hw₁ hw₂).2,
      modCurveDiamondCorr, modCurveDiamondAut_inv]
  have hcomm_hecke : ∀ (q : ℕ) (hq : q.Prime) (hqMℓ : ¬ q ∣ auxLevel N ℓ * ℓ),
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
          heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ *
          frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom (ℓ := ℓ) redFull
          ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 q ⟨hq.ne_zero⟩,
            heckeTCuspNat_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ hq hqMℓ⟩ := by
    intro q hq hqMℓ
    obtain ⟨E, _, _, hE, hexE, ι₁, ι₂, _, _, _, _, _, hTq⟩ := hT_spans q hq hqMℓ
    rw [hredT q hq hqMℓ, hTq]
    exact baseChangeSpanCorr_comm_frobCorr hF hex hE hexE ι₂ ι₁
  have hcomm_diamond : ∀ u : (ZMod (auxLevel N ℓ))ˣ,
      restrictFullHeckeHom (ℓ := ℓ) redFull
        ⟨diamondOpCusp 2 u,
          diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ * frobCorr hF hex =
      frobCorr hF hex *
        restrictFullHeckeHom (ℓ := ℓ) redFull
          ⟨diamondOpCusp 2 u,
            diamondOpCusp_mem_primeToLevelEllHeckeAlgebraInt (auxLevel N ℓ) ℓ u⟩ := fun u ↦ by
    rw [hredD u]
    exact modCurveDiamondCorr_comm_frobCorr (auxLevel N ℓ) ℓ h4 hF hex u
  have hes' : frobCorr hF hex ^ 2 -
      redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ *
          frobCorr hF hex +
      restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) *
          (ℓ : CorrZero hF hex) = 0 := by
    have hTℓ : redFull ⟨@heckeTCuspNat (auxLevel N ℓ) _ 2 ℓ ⟨hℓ.out.ne_zero⟩,
        HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt (auxLevel N ℓ) 2 hℓ.out⟩ = red (T₀ ℓ) :=
      fullHeckeAlgebraIntHomOfFaithful_hecke red act hact_inj T₀ D₀
        (fun q ↦ red (T₀ q)) hT_act hD_act (fun _ _ ↦ rfl) hℓ.out
    have hDℓ : restrictFullHeckeHom redFull
        (diamondEllInt (auxLevel N ℓ) ℓ
          (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) =
        modCurveDiamondCorr (auxLevel N ℓ) ℓ h4 hF hex
          (ZMod.unitOfCoprime ℓ
            (hℓ.out.coprime_iff_not_dvd.mpr (auxLevel_spec N ℓ hℓ.out hℓN).2.2)) :=
      hredD _
    rw [hTℓ, hDℓ]
    exact hes
  exact modCurve_degenerate_frobenius_power hℓN f hGal hdeg hF hex d' hd'_pos redFull
    hstar_frob hstar_hecke hstar_diamond hcomm_hecke hcomm_diamond hes'

end FullHeckeReduction

end PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
