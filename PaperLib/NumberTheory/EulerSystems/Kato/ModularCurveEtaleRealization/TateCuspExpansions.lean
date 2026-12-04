module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.TateTorsionSections

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Defs
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# Tate Cusp Expansions, Rescaling Symmetry, and Function-Field Degree of `Y₁(L)`

Building on `TateTorsionSections`, this module constructs the formal Tate cusp expansions of the
fine modular curve `Y₁(L)` (`4 ≤ L`) over `CycloBase L = (𝓞 ℚ(ζ_L))[1/L]` and computes the exact
degree `[ℚ(Y₁(L)) : ℚ(j)] = [ℚ(ζ_L)(Y₁(L)) : ℚ(ζ_L)(j)]`:

1. **Classifying homomorphisms `tateClassifyingHom L h4 p`**: every exact-order pair
   `p : ExactOrderPair L` defines a `ℤ[1/L]`-algebra homomorphism
   `Y1CoordRing (Localization.Away (L : ℤ)) L →ₐ[Localization.Away (L : ℤ)] PowerSeriesLoc D`
   sending `y1JInvariant` to `(tateCurveOverLoc D L).j`, invariant under negation `p ↦ -p`,
   equivariant under rescaling `u ↦ ζ^k u` (`tateClassifyingHom_rescale`), and separating non-signed
   pairs `p₂ ≠ ± p₁` after specialization to ANY field `Ω` of arbitrary characteristic
   (`tateClassifyingHom_comp_ne_of_ne_pm`).
2. **Cusps `CuspIndex L` and `v_c`-expansions `tateCuspHom`**: taking `ZMod L`-orbits of
   `SignedExactOrderPair L` gives the finite cusp index set `CuspIndex L` with widths `cuspWidth c`
   and stabilizer orders `cuspStabCard c` (`cuspWidth c * cuspStabCard c = L`). Descending
   `tateClassifyingHom` to the `rescaleLocAut`-invariants yields the cusp expansion
   `tateCuspHom L h4 c : Y1CoordRing R L →ₐ[R] PowerSeriesLoc D` with
   `j ↦ (tateCurveOverLoc D (cuspWidth c)).j`.
3. **Exact function-field degree**: over `Ω_q := AlgebraicClosure (LaurentField (CycloField L))`,
   combining `WeierstrassCurve.exists_variableChange_of_j_eq` with
   `EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker` bijects `SignedExactOrderPair L` onto
   `Y1FunctionField K L →ₐ[RatFunc K] Ω_q`, proving
   `Module.finrank (RatFunc K) (Y1FunctionField K L) = ∑ c : CuspIndex L, (cuspWidth c : ℕ)` for
   every field `K` embedding into `CycloField L` (in particular `K = ℚ` and `K = CycloField L`).

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Limits MonoidalCategory Polynomial PowerSeries Topology
open TauCeti TauCeti.AlgebraicGeometry
open scoped LaurentSeries MonObj

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. Tate Classifying Homomorphisms, Negation Invariance, and Field Separation -/

section TateClassifying

/-- Canonical ring homomorphism `ℤ[1/L] →+* PowerSeriesLoc (CycloBase L)`. -/
noncomputable def awayIntToPowerSeriesLoc (L : ℕ) :
    Localization.Away (L : ℤ) →+* PowerSeriesLoc (CycloBase L) :=
  (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))).comp
    (PowerSeries.C.comp (awayIntToCycloBase L))

/-- The formal Tate curve over `Spec (PowerSeriesLoc (CycloBase L))` as an `EllObj` over
`Spec (Localization.Away (L : ℤ))`. -/
noncomputable abbrev tateEllObj (L : ℕ) [NeZero L] :
    EllObj (Spec (.of (Localization.Away (L : ℤ)))) :=
  weierstrassEllObj (awayIntToPowerSeriesLoc L) (tateCurveOverLoc (CycloBase L) L)

/-- Classifying arrow `tateEllObj L ⟶ EllObj.yOne (Spec ℤ[1/L]) L` for `p : ExactOrderPair L`. -/
noncomputable def tateClassifyingEllHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (p : ExactOrderPair L) :
    tateEllObj L ⟶ EllObj.yOne (Spec (.of (Localization.Away (L : ℤ)))) L :=
  (exists_hom_yOne_of_point h4 (X := tateEllObj L) (isOfNaiveExactOrder_tateTorsionHom L p)).choose

theorem pointsPullback_tateClassifyingEllHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (p : ExactOrderPair L) :
    EllipticCurveGeom.pointsPullback (tateClassifyingEllHom L h4 p).isPullback
        (tateClassifyingEllHom L h4 p).zero_total
        (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L)) =
      tateTorsionHom L (.ofAdd p.1) :=
  (exists_hom_yOne_of_point h4 (X := tateEllObj L)
    (isOfNaiveExactOrder_tateTorsionHom L p)).choose_spec

/-- Algebra instance `Localization.Away (L : ℤ) →+* PowerSeriesLoc (CycloBase L)` via
`awayIntToPowerSeriesLoc L`. -/
noncomputable instance instAlgebraAwayIntPowerSeriesLoc (L : ℕ) :
    Algebra (Localization.Away (L : ℤ)) (PowerSeriesLoc (CycloBase L)) :=
  (awayIntToPowerSeriesLoc L).toAlgebra

/-- The Tate classifying homomorphism
`Y1CoordRing (Localization.Away (L : ℤ)) L →ₐ[Localization.Away (L : ℤ)] PowerSeriesLoc D`
associated to an exact-order pair `p : ExactOrderPair L`. -/
noncomputable def tateClassifyingHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (p : ExactOrderPair L) :
    Y1CoordRing (Localization.Away (L : ℤ)) L →ₐ[Localization.Away (L : ℤ)]
      PowerSeriesLoc (CycloBase L) where
  toRingHom :=
    ((Scheme.ΓSpecIso (.of (PowerSeriesLoc (CycloBase L)))).hom.hom).comp
      (tateClassifyingEllHom L h4 p).base.appTop.hom
  commutes' r := by
    let R := Localization.Away (L : ℤ)
    let A := PowerSeriesLoc (CycloBase L)
    let k := tateClassifyingEllHom L h4 p
    have hw : k.base ≫ (EllObj.yOne (Spec (.of R)) L).structureMap =
        Spec.map (CommRingCat.ofHom (awayIntToPowerSeriesLoc L)) := k.base_structureMap
    change ((Scheme.ΓSpecIso (.of A)).hom.hom)
      ((k.base.appTop).hom (((EllObj.yOne (Spec (.of R)) L).structureMap.appTop).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r))) = awayIntToPowerSeriesLoc L r
    rw [← CommRingCat.comp_apply ((EllObj.yOne (Spec (.of R)) L).structureMap.appTop) k.base.appTop,
      ← Scheme.Hom.comp_appTop, hw]
    have hnat := congrArg (fun g : CommRingCat.of R ⟶ _ ↦ g.hom r)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (awayIntToPowerSeriesLoc L)))
    dsimp at hnat
    rw [← hnat]
    exact congrArg (fun g : CommRingCat.of A ⟶ _ ↦ g.hom (awayIntToPowerSeriesLoc L r))
      (Scheme.ΓSpecIso (.of A)).inv_hom_id

private theorem gammaSpecIso_hom_naturality {A B : CommRingCat} (f : A ⟶ B) :
    (Spec.map f).appTop ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso A).hom ≫ f := by
  rw [← cancel_epi (Scheme.ΓSpecIso A).inv, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality f, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- `tateClassifyingHom L h4 p` maps `y1JInvariant` to the formal Tate `j`-invariant. -/
@[simp]
theorem tateClassifyingHom_y1JInvariant (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (p : ExactOrderPair L) :
    tateClassifyingHom L h4 p (y1JInvariant (Localization.Away (L : ℤ)) L) =
      (tateCurveOverLoc (CycloBase L) L).j := by
  let A := PowerSeriesLoc (CycloBase L)
  let k := tateClassifyingEllHom L h4 p
  have hj := EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total
  rw [WeierstrassCurve.j_toEllipticCurveGeom] at hj
  rw [y1JInvariant_eq_j]
  change ((Scheme.ΓSpecIso (.of A)).hom.hom)
    ((k.base.appTop).hom (EllipticCurveGeom.j (EllObj.yOne _ L).curve)) = _
  dsimp only [A]
  erw [hj]
  exact congrArg (fun g : CommRingCat.of (PowerSeriesLoc (CycloBase L)) ⟶ _ ↦
    g.hom (tateCurveOverLoc (CycloBase L) L).j)
    (Scheme.ΓSpecIso (.of (PowerSeriesLoc (CycloBase L)))).inv_hom_id

/-- Negation of an exact-order pair. -/
def negExactOrderPair {L : ℕ} (p : ExactOrderPair L) : ExactOrderPair L :=
  ⟨-p.1, by simp [p.2]⟩

@[simp]
theorem negExactOrderPair_val {L : ℕ} (p : ExactOrderPair L) :
    (negExactOrderPair p).1 = -p.1 := (rfl)

/-- Negating the torsion point leaves `tateClassifyingHom` unchanged. -/
theorem tateClassifyingHom_neg (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (p : ExactOrderPair L) :
    tateClassifyingHom L h4 (negExactOrderPair p) = tateClassifyingHom L h4 p := by
  let W := tateCurveOverLoc (CycloBase L) L
  let E := W.toEllipticCurveGeom
  have : IsIso E.neg := ⟨⟨E.neg, E.neg_neg, E.neg_neg⟩⟩
  let fneg : tateEllObj L ⟶ tateEllObj L := {
    base := 𝟙 _
    base_structureMap := Category.id_comp _
    total := E.neg
    isPullback := IsPullback.of_horiz_isIso ⟨by rw [E.neg_structureMap, Category.comp_id]⟩
    zero_total := by rw [Category.id_comp, E.zero_neg] }
  let k := tateClassifyingEllHom L h4 p
  let k' := tateClassifyingEllHom L h4 (negExactOrderPair p)
  have hpb : EllipticCurveGeom.pointsPullback (fneg ≫ k).isPullback (fneg ≫ k).zero_total
      (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L)) =
      EllipticCurveGeom.pointsPullback k'.isPullback k'.zero_total
      (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L)) := by
    rw [pointsPullback_tateClassifyingEllHom]
    have hcomp := EllipticCurveGeom.pointsPullback_left_comp (fneg ≫ k).isPullback
      (fneg ≫ k).zero_total
      (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L))
    have hk_left := EllipticCurveGeom.pointsPullback_left_comp k.isPullback k.zero_total
      (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L))
    rw [pointsPullback_tateClassifyingEllHom] at hk_left
    ext1
    apply (fneg ≫ k).isPullback.hom_ext
    · have h1 : (tateTorsionHom L (.ofAdd (negExactOrderPair p).1)).left ≫ E.neg =
          (tateTorsionHom L (.ofAdd p.1)).left := by
        have hinv : tateTorsionHom L (.ofAdd (negExactOrderPair p).1) =
            (tateTorsionHom L (.ofAdd p.1))⁻¹ := by
          rw [← map_inv, negExactOrderPair]
          rfl
        rw [hinv, EllipticCurveGeom.hom_inv_left, Category.assoc, E.neg_neg]
        exact Category.comp_id _
      rw [hcomp, EllObj.comp_total, EllObj.comp_base, Category.id_comp, ← Category.assoc]
      change _ = ((tateTorsionHom L (.ofAdd (negExactOrderPair p).1)).left ≫ E.neg) ≫ k.total
      rw [h1, hk_left]
    · rw [EllipticCurveGeom.left_comp_structureMap, EllipticCurveGeom.left_comp_structureMap]
  have hkeq : fneg ≫ k = k' := hom_yOne_Unique h4 hpb
  have hbase_eq : k.base = k'.base := by
    have h := congrArg EllObj.Hom.base hkeq
    simpa only [EllObj.comp_base, fneg, Category.id_comp] using h
  apply AlgHom.ext
  intro x
  change ((Scheme.ΓSpecIso _).hom.hom) ((k'.base.appTop).hom x) =
    ((Scheme.ΓSpecIso _).hom.hom) ((k.base.appTop).hom x)
  rw [hbase_eq]

/-- Base-change morphism in `EllObj (Spec R)` for a Weierstrass curve along a ring hom `ψ`. -/
private noncomputable def weierstrassEllObjBaseChange {R A B : Type} [CommRing R] [CommRing A]
    [CommRing B] (φ : R →+* A) (ψ : A →+* B) (W : WeierstrassCurve A) [W.IsElliptic] :
    weierstrassEllObj (ψ.comp φ) (W.map ψ) ⟶ weierstrassEllObj φ W where
  base := Spec.map (CommRingCat.ofHom ψ)
  base_structureMap := by
    simp only [weierstrassEllObj, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  total := (W.map ψ).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange ψ ≫
    W.toEllipticCurveGeomIso.inv
  isPullback := by
    have h1 := W.isPullback_projModelBaseChange ψ
    have hinv : ∀ {C : Type} [CommRing C] (U : WeierstrassCurve C) [U.IsElliptic],
        U.projModelOver = U.toEllipticCurveGeomIso.inv ≫ U.toEllipticCurveGeom.structureMap := by
      intro C _ U _
      rw [← U.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    exact h1.of_iso (W.map ψ).toEllipticCurveGeomIso.symm W.toEllipticCurveGeomIso.symm
      (.refl _) (.refl _) (by simp) (by simpa using hinv (W.map ψ)) (by simpa using hinv W)
      (by simp)
  zero_total := by
    simp only [weierstrassEllObj,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc,
      WeierstrassCurve.projModelZero_projModelBaseChange_assoc]
    rw [← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- Pulling back `tateClassifyingEllHom` along `ψ : PowerSeriesLoc D →+* Ω` recovers
`tateTorsionHomBaseChange L ψ`. -/
private theorem pointsPullback_weierstrassEllObjBaseChange_tate (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    {Ω : Type} [CommRing Ω] (ψ : PowerSeriesLoc (CycloBase L) →+* Ω) (p : ExactOrderPair L) :
    let f := weierstrassEllObjBaseChange (awayIntToPowerSeriesLoc L) ψ
      (tateCurveOverLoc (CycloBase L) L)
    let k := f ≫ tateClassifyingEllHom L h4 p
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L)) =
      tateTorsionHomBaseChange L ψ (.ofAdd p.1) := by
  intro f k
  let W := tateCurveOverLoc (CycloBase L) L
  let k₀ := tateClassifyingEllHom L h4 p
  have hpne : p.1 ≠ 0 := by
    intro h0
    have h1 := p.2
    rw [h0, addOrderOf_zero] at h1
    omega
  ext1
  rw [← cancel_mono (W.map ψ).toEllipticCurveGeomIso.hom]
  rw [tateTorsionHomBaseChange_left_comp_iso_hom L ψ hpne]
  apply (W.isPullback_projModelBaseChange ψ).hom_ext
  · have hk_left := EllipticCurveGeom.pointsPullback_left_comp k.isPullback k.zero_total
      (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L))
    have hk₀_left := EllipticCurveGeom.pointsPullback_left_comp k₀.isPullback k₀.zero_total
      (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L))
    rw [pointsPullback_tateClassifyingEllHom] at hk₀_left
    have h1 : (EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (EllObj.yOnePoint (B := Spec (.of (Localization.Away (L : ℤ)))) (N := L))).left ≫
        (W.map ψ).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange ψ ≫
        W.toEllipticCurveGeomIso.inv =
        Spec.map (CommRingCat.ofHom ψ) ≫ (tateTorsionHom L (.ofAdd p.1)).left := by
      apply k₀.isPullback.hom_ext
      · change (_ ≫ f.total) ≫ k₀.total = _
        rw [Category.assoc, ← EllObj.comp_total, hk_left, EllObj.comp_base, Category.assoc,
          ← hk₀_left]
        rfl
      · simp only [Category.assoc]
        have hstr : f.total ≫ W.toEllipticCurveGeom.structureMap =
            (W.map ψ).toEllipticCurveGeom.structureMap ≫ Spec.map (CommRingCat.ofHom ψ) :=
          f.isPullback.w
        change _ ≫ f.total ≫ W.toEllipticCurveGeom.structureMap = _
        rw [hstr, ← Category.assoc, EllipticCurveGeom.left_comp_structureMap,
          EllipticCurveGeom.left_comp_structureMap]
        simp
    have h2 := congrArg (· ≫ W.toEllipticCurveGeomIso.hom) h1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
    rw [Category.assoc, h2, tateTorsionHom_left_comp_iso_hom L hpne,
      WeierstrassCurve.projModelAffinePoint_projModelBaseChange]
  · rw [Category.assoc, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
      EllipticCurveGeom.left_comp_structureMap,
      WeierstrassCurve.projModelAffinePoint_projModelOver]

/-- **Fiberwise separation in ALL characteristics**: for any field `Ω`, any ring homomorphism
`ψ : PowerSeriesLoc (CycloBase L) →+* Ω`, and any two exact-order pairs `p₁, p₂` with
`p₂ ≠ ± p₁`, the specialized classifying homomorphisms `Y1CoordRing ℤ[1/L] L →+* Ω` are
distinct. -/
theorem tateClassifyingHom_comp_ne_of_ne_pm (L : ℕ) [NeZero L] (h4 : 4 ≤ L) {Ω : Type} [Field Ω]
    (ψ : PowerSeriesLoc (CycloBase L) →+* Ω) {p₁ p₂ : ExactOrderPair L}
    (hne₁ : p₂.1 ≠ p₁.1) (hne₂ : p₂.1 ≠ -p₁.1) :
    ψ.comp (tateClassifyingHom L h4 p₁).toRingHom ≠
      ψ.comp (tateClassifyingHom L h4 p₂).toRingHom := by
  let R := Localization.Away (L : ℤ)
  let W := tateCurveOverLoc (CycloBase L) L
  let Wψ := W.map ψ
  let f := weierstrassEllObjBaseChange (awayIntToPowerSeriesLoc L) ψ W
  let k₁ := f ≫ tateClassifyingEllHom L h4 p₁
  let k₂ := f ≫ tateClassifyingEllHom L h4 p₂
  have hp₁ : p₁.1 ≠ 0 := by intro h0; have h := p₁.2; rw [h0, addOrderOf_zero] at h; omega
  have hp₂ : p₂.1 ≠ 0 := by intro h0; have h := p₂.2; rw [h0, addOrderOf_zero] at h; omega
  have ha₁ : Wψ.a₁ = 1 := by simp [Wψ, W]
  have ha₂ : Wψ.a₂ = 0 := by simp [Wψ, W]
  have ha₃ : Wψ.a₃ = 0 := by simp [Wψ, W]
  have hc₄ : Wψ.c₄ ≠ 0 := by
    rw [WeierstrassCurve.map_c₄]
    exact ((isUnit_tateCurveOverLoc_c₄ (CycloBase L) L).map ψ).ne_zero
  have hc₆ : Wψ.c₆ ≠ 0 := by
    rw [WeierstrassCurve.map_c₆]
    exact ((isUnit_tateCurveOverLoc_c₆ (CycloBase L) L).map ψ).ne_zero
  have hP₁ : (EllipticCurveGeom.pointsPullback k₁.isPullback k₁.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫ Wψ.toEllipticCurveGeomIso.hom =
      Wψ.projModelAffinePoint ((tateCoord_equation L p₁.1.1 p₁.1.2 hp₁).map ψ) := by
    rw [pointsPullback_weierstrassEllObjBaseChange_tate]
    exact tateTorsionHomBaseChange_left_comp_iso_hom L ψ hp₁
  have hP₂ : (EllipticCurveGeom.pointsPullback k₂.isPullback k₂.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫ Wψ.toEllipticCurveGeomIso.hom =
      Wψ.projModelAffinePoint ((tateCoord_equation L p₂.1.1 p₂.1.2 hp₂).map ψ) := by
    rw [pointsPullback_weierstrassEllObjBaseChange_tate]
    exact tateTorsionHomBaseChange_left_comp_iso_hom L ψ hp₂
  have hpt_ne₁ : Wψ.projModelAffinePoint ((tateCoord_equation L p₁.1.1 p₁.1.2 hp₁).map ψ) ≠
      Wψ.projModelAffinePoint ((tateCoord_equation L p₂.1.1 p₂.1.2 hp₂).map ψ) := by
    intro heq
    rw [← tateTorsionHomBaseChange_left_comp_iso_hom L ψ hp₁,
      ← tateTorsionHomBaseChange_left_comp_iso_hom L ψ hp₂] at heq
    have hleft := (cancel_mono Wψ.toEllipticCurveGeomIso.hom).mp heq
    have hinj := tateTorsionHomBaseChange_injective L ψ (Over.OverMorphism.ext hleft)
    exact hne₁ (congrArg Multiplicative.toAdd hinj).symm
  have hpt_ne₂ : Wψ.projModelAffinePoint ((tateCoord_equation L p₁.1.1 p₁.1.2 hp₁).map ψ) ≫
      Wψ.projModelNeg ≠
      Wψ.projModelAffinePoint ((tateCoord_equation L p₂.1.1 p₂.1.2 hp₂).map ψ) := by
    intro heq
    have hneg_eq : Wψ.projModelAffinePoint ((tateCoord_equation L p₁.1.1 p₁.1.2 hp₁).map ψ) ≫
        Wψ.projModelNeg =
        (tateTorsionHomBaseChange L ψ (.ofAdd (-p₁.1))).left ≫ Wψ.toEllipticCurveGeomIso.hom := by
      rw [← tateTorsionHomBaseChange_left_comp_iso_hom L ψ hp₁, Category.assoc,
        ← WeierstrassCurve.neg_toEllipticCurveGeomIso_hom, ← Category.assoc,
        ← EllipticCurveGeom.hom_inv_left, ← map_inv]
      rfl
    rw [hneg_eq, ← tateTorsionHomBaseChange_left_comp_iso_hom L ψ hp₂] at heq
    have hleft := (cancel_mono Wψ.toEllipticCurveGeomIso.hom).mp heq
    have hinj := tateTorsionHomBaseChange_injective L ψ (Over.OverMorphism.ext hleft)
    exact hne₂ (congrArg Multiplicative.toAdd hinj).symm
  have hbase_ne : k₁.base ≠ k₂.base :=
    base_ne_of_tateForm_affinePoints_ne_pm (ψ.comp (awayIntToPowerSeriesLoc L)) Wψ ha₁ ha₂ ha₃
      hc₄ hc₆ ((tateCoord_equation L p₁.1.1 p₁.1.2 hp₁).map ψ)
      ((tateCoord_equation L p₂.1.1 p₂.1.2 hp₂).map ψ) k₁ k₂ hP₁ hP₂ hpt_ne₁ hpt_ne₂
  intro hcomp_eq
  apply hbase_ne
  have : IsAffine (EllObj.yOne (Spec (.of R)) L).base :=
    (smooth_and_isAffine_yOne_over_away L h4).2
  let Y := (EllObj.yOne (Spec (.of R)) L).base
  have happ : k₁.base.appTop = k₂.base.appTop := by
    have hcomp_app (p : ExactOrderPair L) :
        ((f ≫ tateClassifyingEllHom L h4 p).base.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom =
          ψ.comp (tateClassifyingHom L h4 p).toRingHom := by
      refine RingHom.ext fun x ↦ ?_
      change ((Scheme.ΓSpecIso (.of Ω)).hom.hom)
        (((Spec.map (CommRingCat.ofHom ψ) ≫ (tateClassifyingEllHom L h4 p).base).appTop).hom x) =
        ψ (((Scheme.ΓSpecIso (.of (PowerSeriesLoc (CycloBase L)))).hom.hom)
          (((tateClassifyingEllHom L h4 p).base.appTop).hom x))
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact congrArg (fun g : Γ(Spec (.of (PowerSeriesLoc (CycloBase L))), ⊤) ⟶ _ ↦
        g.hom (((tateClassifyingEllHom L h4 p).base.appTop).hom x))
        (gammaSpecIso_hom_naturality (CommRingCat.ofHom ψ))
    have h1 : k₁.base.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
        k₂.base.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom :=
      CommRingCat.hom_ext ((hcomp_app p₁).trans (hcomp_eq.trans (hcomp_app p₂).symm))
    exact (cancel_mono (Scheme.ΓSpecIso (.of Ω)).hom).mp h1
  let f₁ : Spec (.of Ω) ⟶ Spec Γ(Y, ⊤) := k₁.base ≫ Y.isoSpec.hom
  let f₂ : Spec (.of Ω) ⟶ Spec Γ(Y, ⊤) := k₂.base ≫ Y.isoSpec.hom
  have hfapp : f₁.appTop = f₂.appTop := by
    simp only [f₁, f₂, Scheme.Hom.comp_appTop, happ]
  have hpre : (Scheme.Spec.preimage f₁).unop = (Scheme.Spec.preimage f₂).unop := by
    have h1 := Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.preimage f₁).unop
    have h2 := Scheme.ΓSpecIso_inv_naturality (Scheme.Spec.preimage f₂).unop
    change (Scheme.Spec.preimage f₁).unop ≫ (Scheme.ΓSpecIso (.of Ω)).inv =
        (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ (Scheme.Spec.map (Scheme.Spec.preimage f₁)).appTop at h1
    change (Scheme.Spec.preimage f₂).unop ≫ (Scheme.ΓSpecIso (.of Ω)).inv =
        (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ (Scheme.Spec.map (Scheme.Spec.preimage f₂)).appTop at h2
    rw [Scheme.Spec.map_preimage] at h1 h2
    rw [hfapp] at h1
    exact (cancel_mono (Scheme.ΓSpecIso (.of Ω)).inv).mp (h1.trans h2.symm)
  have hfeq : f₁ = f₂ := by
    rw [← Scheme.Spec.map_preimage f₁, ← Scheme.Spec.map_preimage f₂, Quiver.Hom.unop_inj hpre]
  exact (cancel_mono Y.isoSpec.hom).mp hfeq

end TateClassifying

/-! ### 2. Rescaling Automorphisms and Equivariance of `tateClassifyingHom` -/

section RescalingEquivariance

/-- Additive-order-preserving shear action of `k : ZMod L` on `(a, b) ↦ (a + k * b, b)`. -/
def zmodShearEquiv (L : ℕ) (k : ZMod L) : (ZMod L × ZMod L) ≃+ (ZMod L × ZMod L) where
  toFun p := (p.1 + k * p.2, p.2)
  invFun p := (p.1 - k * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := Prod.ext (by dsimp; ring) rfl

/-- Induced action of `k : ZMod L` on `ExactOrderPair L`. -/
def zmodActExactOrder {L : ℕ} (k : ZMod L) (p : ExactOrderPair L) : ExactOrderPair L :=
  ⟨zmodShearEquiv L k p.1, (AddEquiv.addOrderOf_eq (zmodShearEquiv L k) p.1).trans p.2⟩

private theorem isUnit_rescale_X (L : ℕ) [NeZero L] (k : ZMod L) :
    IsUnit (((algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))).comp
      (PowerSeries.rescale (cycloZeta L ^ k.val))) PowerSeries.X) := by
  let D := CycloBase L
  let a : D := cycloZeta L ^ k.val
  have hX : PowerSeries.rescale a (PowerSeries.X : D⟦X⟧) = PowerSeries.C a * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp
    · simp
  change IsUnit (algebraMap D⟦X⟧ (PowerSeriesLoc D) (PowerSeries.rescale a PowerSeries.X))
  rw [hX, map_mul]
  have haU : IsUnit a := ⟨(cycloZetaUnit L) ^ k.val, by simp [a]⟩
  exact ((haU.map PowerSeries.C).map _).mul
    (IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc D) (PowerSeries.X : D⟦X⟧))

/-- The `CycloBase L`-algebra automorphism `f(u) ↦ f(ζ^k u)` of `PowerSeriesLoc (CycloBase L)`. -/
noncomputable def rescaleLocAut (L : ℕ) [NeZero L] (k : ZMod L) :
    PowerSeriesLoc (CycloBase L) ≃ₐ[CycloBase L] PowerSeriesLoc (CycloBase L) := by
  let D := CycloBase L
  let a : D := cycloZeta L ^ k.val
  let b : D := cycloZeta L ^ (-k).val
  have hab : a * b = 1 := by
    dsimp only [a, b]
    rw [← pow_add]
    have hmod : k.val + (-k).val ≡ 0 [MOD L] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp)
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [hm, pow_mul, (isPrimitiveRoot_cycloZeta L).pow_eq_one, one_pow]
  have hba : b * a = 1 := mul_comm a b ▸ hab
  let toF : PowerSeriesLoc (CycloBase L) →+* PowerSeriesLoc (CycloBase L) :=
    IsLocalization.Away.lift PowerSeries.X (isUnit_rescale_X L k)
  let invF : PowerSeriesLoc (CycloBase L) →+* PowerSeriesLoc (CycloBase L) :=
    IsLocalization.Away.lift PowerSeries.X (isUnit_rescale_X L (-k))
  have hcomp₁ : invF.comp toF = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : (CycloBase L)⟦X⟧))
      (RingHom.ext fun s ↦ ?_)
    change invF (toF (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) s)) = _
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
      RingHom.comp_apply, PowerSeries.rescale_rescale, hab, PowerSeries.rescale_one]
    rfl
  have hcomp₂ : toF.comp invF = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : (CycloBase L)⟦X⟧))
      (RingHom.ext fun s ↦ ?_)
    change toF (invF (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) s)) = _
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
      RingHom.comp_apply, PowerSeries.rescale_rescale, hba, PowerSeries.rescale_one]
    rfl
  let e : PowerSeriesLoc (CycloBase L) ≃+* PowerSeriesLoc (CycloBase L) := {
    toF with
    invFun := invF
    left_inv := fun x ↦ RingHom.congr_fun hcomp₁ x
    right_inv := fun x ↦ RingHom.congr_fun hcomp₂ x }
  refine AlgEquiv.ofRingEquiv (f := e) fun r ↦ ?_
  change toF (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) (PowerSeries.C r)) =
    algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) (PowerSeries.C r)
  rw [IsLocalization.Away.lift_eq]
  change algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))
    (PowerSeries.rescale a (PowerSeries.C r)) = _
  congr 1
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescaleLocAut_algebraMap (L : ℕ) [NeZero L] (k : ZMod L) (f : (CycloBase L)⟦X⟧) :
    rescaleLocAut L k (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) f) =
      algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))
        (PowerSeries.rescale (cycloZeta L ^ k.val) f) :=
  IsLocalization.Away.lift_eq (S := PowerSeriesLoc (CycloBase L))
    (PowerSeries.X : (CycloBase L)⟦X⟧) (isUnit_rescale_X L k) f

/-- Rescaling by `ζ^k` fixes `tateCurveOverLoc (CycloBase L) L`. -/
theorem map_tateCurveOverLoc_rescaleLocAut (L : ℕ) [NeZero L] (k : ZMod L) :
    (tateCurveOverLoc (CycloBase L) L).map (rescaleLocAut L k).toRingHom =
      tateCurveOverLoc (CycloBase L) L := by
  have hfix (f : ℤ⟦X⟧) :
      PowerSeries.rescale (cycloZeta L ^ k.val)
        (PowerSeries.map (Int.castRingHom (CycloBase L)) (PowerSeries.expand L (NeZero.ne L) f)) =
      PowerSeries.map (Int.castRingHom (CycloBase L)) (PowerSeries.expand L (NeZero.ne L) f) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_expand]
    by_cases hdvd : L ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hpow : (cycloZeta L ^ k.val) ^ (L * m) = 1 := by
        rw [← pow_mul, show k.val * (L * m) = L * (k.val * m) by ring, pow_mul,
          (isPrimitiveRoot_cycloZeta L).pow_eq_one, one_pow]
      rw [hpow, one_mul]
    · simp [hdvd]
  rw [tateCurveOverLoc_eq, WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun f ↦ ?_
  change rescaleLocAut L k (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))
      (PowerSeries.map (Int.castRingHom (CycloBase L)) (PowerSeries.expand L (NeZero.ne L) f))) =
    algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))
      (PowerSeries.map (Int.castRingHom (CycloBase L)) (PowerSeries.expand L (NeZero.ne L) f))
  rw [rescaleLocAut_algebraMap, hfix]

/-- Isometric rescaling automorphism `u ↦ ζ^k u` on `LaurentField (CycloField L)`. -/
private noncomputable def laurentRescaleEquiv (L : ℕ) [NeZero L] (k : ZMod L) :
    LaurentField (CycloField L) ≃+* LaurentField (CycloField L) :=
  let K := CycloField L
  let ζK : Kˣ := Units.map (algebraMap (CycloBase L) K).toMonoidHom (cycloZetaUnit L)
  (WithAbs.equiv (laurentAbsVal K)).trans
    ((TauCeti.LaurentSeries.rescale (ζK ^ k.val)).toRingEquiv.trans
      (WithAbs.equiv (laurentAbsVal K)).symm)

private theorem norm_laurentRescaleEquiv (L : ℕ) [NeZero L] (k : ZMod L)
    (f : LaurentField (CycloField L)) :
    ‖laurentRescaleEquiv L k f‖ = ‖f‖ := by
  classical
  let K := CycloField L
  let ζK : Kˣ := Units.map (algebraMap (CycloBase L) K).toMonoidHom (cycloZetaUnit L)
  let ev := WithAbs.equiv (laurentAbsVal K)
  let s : K⸨X⸩ := ev f
  have hev : ev (laurentRescaleEquiv L k f) = TauCeti.LaurentSeries.rescale (ζK ^ k.val) s :=
    RingEquiv.apply_symm_apply _ _
  by_cases hs : s = 0
  · have hf0 : f = 0 := ev.injective (hs.trans (map_zero ev).symm)
    subst hf0
    simp
  · rw [laurentField_norm_eq, laurentField_norm_eq, hev]
    have hne : TauCeti.LaurentSeries.rescale (ζK ^ k.val) s ≠ 0 := by
      intro h0
      exact hs ((TauCeti.LaurentSeries.rescale (ζK ^ k.val)).injective (h0.trans (map_zero _).symm))
    change (if TauCeti.LaurentSeries.rescale (ζK ^ k.val) s = 0 then (0 : ℝ) else _) =
      if s = 0 then (0 : ℝ) else _
    simp only [hs, hne, ↓reduceIte]
    have hsupp : (TauCeti.LaurentSeries.rescale (ζK ^ k.val) s).support = s.support := by
      ext n
      simp only [HahnSeries.mem_support, TauCeti.LaurentSeries.coeff_rescale]
      exact mul_ne_zero_iff_left ((ζK ^ k.val) ^ n).ne_zero
    have hord : (TauCeti.LaurentSeries.rescale (ζK ^ k.val) s).order = s.order := by
      have htop : (TauCeti.LaurentSeries.rescale (ζK ^ k.val) s).orderTop = s.orderTop := by
        simp only [HahnSeries.orderTop, hne, hs, ↓reduceDIte, hsupp]
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hs] at htop
      exact WithTop.coe_injective htop
    rw [hord]

private theorem continuous_laurentRescaleEquiv (L : ℕ) [NeZero L] (k : ZMod L) :
    Continuous (laurentRescaleEquiv L k) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_laurentRescaleEquiv]

private theorem laurentRescaleEquiv_powerSeries (L : ℕ) [NeZero L] (k : ZMod L)
    (g : (CycloBase L)⟦X⟧) :
    laurentRescaleEquiv L k
        (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L)) g) =
      powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))
        (PowerSeries.rescale (cycloZeta L ^ k.val) g) := by
  apply (WithAbs.equiv (laurentAbsVal (CycloField L))).injective
  ext n
  have hev : WithAbs.equiv (laurentAbsVal (CycloField L)) (laurentRescaleEquiv L k
      (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L)) g)) =
      TauCeti.LaurentSeries.rescale
        ((Units.map (algebraMap (CycloBase L) (CycloField L)).toMonoidHom
          (cycloZetaUnit L)) ^ k.val)
        (WithAbs.equiv (laurentAbsVal (CycloField L))
          (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L)) g)) :=
    RingEquiv.apply_symm_apply _ _
  rw [hev, TauCeti.LaurentSeries.coeff_rescale]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat,
      equiv_powerSeriesToLaurentField_coeff_nat, PowerSeries.coeff_rescale, map_mul, map_pow,
      map_pow]
    simp [zpow_natCast]
  | negSucc m =>
    rw [equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m),
      equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m), mul_zero]

/-- Rescaling by `ζ^k` transforms `(tateCoordX, tateCoordY)` by the shear
`(a, b) ↦ (a + k*b, b)`. -/
theorem rescale_tateCoord (L : ℕ) [NeZero L] (k a b : ZMod L) (hab : (a, b) ≠ 0) :
    have hab' : (a + k * b, b) ≠ 0 := fun h ↦ hab (by
      have hb : b = 0 := congrArg Prod.snd h
      have ha : a = 0 := by simpa [hb] using congrArg Prod.fst h
      exact Prod.ext ha hb)
    PowerSeries.rescale (cycloZeta L ^ k.val) (tateCoordX L a b hab) =
      tateCoordX L (a + k * b) b hab' ∧
    PowerSeries.rescale (cycloZeta L ^ k.val) (tateCoordY L a b hab) =
      tateCoordY L (a + k * b) b hab' := by
  intro hab'
  let K := CycloField L
  let i := algebraMap (CycloBase L) K
  let hi : Function.Injective i := IsFractionRing.injective (CycloBase L) K
  let q₀ := laurentTateParam K L
  let hq₀ := norm_laurentTateParam_lt_one K L
  let σ := laurentRescaleEquiv L k
  have hσ_cont : Continuous σ := continuous_laurentRescaleEquiv L k
  have hσ_ζ : σ (laurentZeta L : LaurentField K) = (laurentZeta L : LaurentField K) := by
    rw [coe_laurentZeta, laurentRescaleEquiv_powerSeries]
    congr 1
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  have hσ_u : σ (laurentUniformizer K : LaurentField K) =
      (laurentZeta L : LaurentField K) ^ k.val * (laurentUniformizer K : LaurentField K) := by
    rw [coe_laurentUniformizer, ← powerSeriesToLaurentField_X i, laurentRescaleEquiv_powerSeries,
      coe_laurentZeta, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp
    · simp
  have hσ_q : σ (q₀ : LaurentField K) = (q₀ : LaurentField K) := by
    dsimp only [q₀]
    rw [laurentTateParam_eq, Units.val_pow_eq_pow_val, map_pow, hσ_u, mul_pow,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm k.val L, pow_mul,
      laurentZeta_pow_L, one_pow, Units.val_one, one_mul]
  have hσ_param : σ (tateParam L a b : LaurentField K) =
      (tateParam L (a + k * b) b : LaurentField K) := by
    simp only [tateParam_eq, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [map_mul, map_pow, map_pow, hσ_ζ, hσ_u, mul_pow, ← mul_assoc, ← pow_mul, ← pow_add]
    congr 1
    have hmod : a.val + k.val * b.val ≡ (a + k * b).val [MOD L] := by
      have h1 : ((a.val + k.val * b.val : ℕ) : ZMod L) = ((a + k * b).val : ZMod L) := by simp
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    have hdvd : (L : ℤ) ∣ ((a.val + k.val * b.val : ℕ) : ℤ) - ((a + k * b).val : ℤ) :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod.symm)
    obtain ⟨m, hm⟩ := hdvd
    have hpow_u : laurentZeta L ^ (a.val + k.val * b.val) = laurentZeta L ^ (a + k * b).val := by
      have h1 : laurentZeta L ^ ((a.val + k.val * b.val : ℕ) : ℤ) =
          laurentZeta L ^ ((a + k * b).val : ℤ) * (laurentZeta L ^ L) ^ m := by
        rw [← zpow_natCast (laurentZeta L) L, ← zpow_mul, ← zpow_add]
        congr 1; omega
      simpa only [laurentZeta_pow_L, one_zpow, mul_one, zpow_natCast] using h1
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hpow_u
  have hσ_div1 : σ (TauCeti.divisorSumAt 1 (q₀ : LaurentField K)) =
      TauCeti.divisorSumAt 1 (q₀ : LaurentField K) := by
    have hq_norm :
        ‖(WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single (L : ℤ) (1 : K))‖ < 1 := by
      simpa only [← coe_laurentTateParam K L] using hq₀
    have heq : TauCeti.divisorSumAt 1 (q₀ : LaurentField K) =
        powerSeriesToLaurentField i
          (PowerSeries.map (Int.castRingHom (CycloBase L))
            (PowerSeries.expand L (NeZero.ne L) (TauCeti.divisorSumSeries 1))) := by
      rw [← TauCeti.evalIntSeries_divisorSumSeries 1 _ hq₀]
      have hcast : ∀ (q₁ q₂ : LaurentField K) (h₁ : ‖q₁‖ < 1) (h₂ : ‖q₂‖ < 1),
          q₁ = q₂ → evalIntSeries q₁ h₁ (TauCeti.divisorSumSeries 1) =
            evalIntSeries q₂ h₂ (TauCeti.divisorSumSeries 1) := by rintro q _ _ _ rfl; rfl
      rw [hcast _ _ hq₀ hq_norm (coe_laurentTateParam K L),
        evalIntSeries_eq_powerSeriesToLaurentField_expand L hq_norm]
      apply (WithAbs.equiv (laurentAbsVal K)).injective
      ext n
      cases n with
      | ofNat m =>
        simp only [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat,
          PowerSeries.coeff_map, Int.coe_castRingHom, map_intCast]
      | negSucc m =>
        rw [equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m),
          equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m)]
    rw [heq, laurentRescaleEquiv_powerSeries]
    congr 1
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_expand]
    by_cases hdvd : L ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hpow : (cycloZeta L ^ k.val) ^ (L * m) = 1 := by
        rw [← pow_mul, show k.val * (L * m) = L * (k.val * m) by ring, pow_mul,
          (isPrimitiveRoot_cycloZeta L).pow_eq_one, one_pow]
      rw [hpow, one_mul]
    · simp [hdvd]
  constructor
  · apply powerSeriesToLaurentField_injective hi
    rw [← laurentRescaleEquiv_powerSeries, powerSeriesToLaurentField_tateCoordX,
      powerSeriesToLaurentField_tateCoordX]
    rw [TauCeti.tateUniformizationX_def, TauCeti.tateUniformizationX_def, map_sub, map_mul,
      map_ofNat, hσ_div1]
    congr 1
    have hsumX := ((TauCeti.summable_tateUniformizationX q₀ hq₀ (tateParam L a b)).hasSum.map
      σ.toRingHom.toAddMonoidHom hσ_cont).tsum_eq.symm
    refine hsumX.trans (tsum_congr fun n ↦ ?_)
    change σ _ = _
    rw [map_div₀, map_mul, map_zpow₀, map_pow, map_sub, map_one, map_mul, map_zpow₀, hσ_q,
      hσ_param]
  · apply powerSeriesToLaurentField_injective hi
    rw [← laurentRescaleEquiv_powerSeries, powerSeriesToLaurentField_tateCoordY,
      powerSeriesToLaurentField_tateCoordY]
    rw [TauCeti.tateUniformizationY_def, TauCeti.tateUniformizationY_def, map_add, hσ_div1]
    congr 1
    have hsumY := ((TauCeti.summable_tateUniformizationY q₀ hq₀ (tateParam L a b)).hasSum.map
      σ.toRingHom.toAddMonoidHom hσ_cont).tsum_eq.symm
    refine hsumY.trans (tsum_congr fun n ↦ ?_)
    change σ _ = _
    rw [map_div₀, map_pow, map_mul, map_zpow₀, map_pow, map_sub, map_one, map_mul, map_zpow₀, hσ_q,
      hσ_param]

private noncomputable def weierstrassEllObjCarrierEq {A : Type} [CommRing A]
    {V W : WeierstrassCurve A} [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    V.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier := by
  subst h; exact Iso.refl _

private theorem weierstrassEllObjCarrierEq_hom_structureMap {A : Type} [CommRing A]
    {V W : WeierstrassCurve A} [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    (weierstrassEllObjCarrierEq h).hom ≫ W.toEllipticCurveGeom.structureMap =
      V.toEllipticCurveGeom.structureMap := by
  subst h; simp [weierstrassEllObjCarrierEq]

private theorem weierstrassEllObjCarrierEq_inv_zero {A : Type} [CommRing A]
    {V W : WeierstrassCurve A} [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    W.toEllipticCurveGeom.zero ≫ (weierstrassEllObjCarrierEq h).inv =
      V.toEllipticCurveGeom.zero := by
  subst h; simp [weierstrassEllObjCarrierEq]

private theorem weierstrassEllObjCarrierEq_inv_iso_hom {A : Type} [CommRing A]
    {V W : WeierstrassCurve A} [V.IsElliptic] [W.IsElliptic] (h : V = W) :
    (weierstrassEllObjCarrierEq h).inv ≫ V.toEllipticCurveGeomIso.hom =
      W.toEllipticCurveGeomIso.hom ≫ eqToHom (congrArg WeierstrassCurve.projModel h.symm) := by
  subst h; simp [weierstrassEllObjCarrierEq]

/-- Rescaling equivariance: `(rescaleLocAut L k) ∘ tateClassifyingHom L h4 p =
tateClassifyingHom L h4 (zmodActExactOrder k p)`. -/
theorem tateClassifyingHom_rescale (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (k : ZMod L)
    (p : ExactOrderPair L) :
    (rescaleLocAut L k).toRingHom.comp (tateClassifyingHom L h4 p).toRingHom =
      (tateClassifyingHom L h4 (zmodActExactOrder k p)).toRingHom := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let A := PowerSeriesLoc D
  let W := tateCurveOverLoc D L
  let σ : A →+* A := (rescaleLocAut L k).toRingHom
  have hWσ : W.map σ = W := map_tateCurveOverLoc_rescaleLocAut L k
  have hstr : σ.comp (awayIntToPowerSeriesLoc L) = awayIntToPowerSeriesLoc L := by
    refine RingHom.ext fun r ↦ ?_
    change rescaleLocAut L k (algebraMap D⟦X⟧ A (PowerSeries.C (awayIntToCycloBase L r))) =
      algebraMap D⟦X⟧ A (PowerSeries.C (awayIntToCycloBase L r))
    exact (rescaleLocAut L k).commutes (awayIntToCycloBase L r)
  let eW : (W.map σ).toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
    weierstrassEllObjCarrierEq hWσ
  let fσ : tateEllObj L ⟶ tateEllObj L := {
    base := Spec.map (CommRingCat.ofHom σ)
    base_structureMap := by
      simp only [tateEllObj, weierstrassEllObj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hstr]
    total := eW.inv ≫ (W.map σ).toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange σ ≫
      W.toEllipticCurveGeomIso.inv
    isPullback := by
      have h2 := (weierstrassEllObjBaseChange (awayIntToPowerSeriesLoc L) σ W).isPullback
      refine h2.of_iso eW (.refl _) (.refl _) (.refl _) (by simp; rfl) ?_ (by simp; rfl)
        (by simp; rfl)
      simpa using (weierstrassEllObjCarrierEq_hom_structureMap hWσ).symm
    zero_total := by
      rw [← Category.assoc, ← Category.assoc, weierstrassEllObjCarrierEq_inv_zero hWσ,
        Category.assoc, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc,
        WeierstrassCurve.projModelZero_projModelBaseChange_assoc]
      rw [← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id] }
  let kp := tateClassifyingEllHom L h4 p
  let kq := tateClassifyingEllHom L h4 (zmodActExactOrder k p)
  have hp_ne : p.1 ≠ 0 := by intro h0; have h := p.2; rw [h0, addOrderOf_zero] at h; omega
  have hq_ne : (zmodActExactOrder k p).1 ≠ 0 := by
    intro h0; have h := (zmodActExactOrder k p).2; rw [h0, addOrderOf_zero] at h; omega
  have hpb : EllipticCurveGeom.pointsPullback (fσ ≫ kp).isPullback (fσ ≫ kp).zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L)) =
      EllipticCurveGeom.pointsPullback kq.isPullback kq.zero_total
      (EllObj.yOnePoint (B := Spec (.of R)) (N := L)) := by
    rw [pointsPullback_tateClassifyingEllHom]
    ext1
    rw [← cancel_mono W.toEllipticCurveGeomIso.hom]
    have hq_left : (tateTorsionHom L (.ofAdd (zmodActExactOrder k p).1)).left ≫
        W.toEllipticCurveGeomIso.hom =
        W.projModelAffinePoint (tateCoord_equation L (p.1.1 + k * p.1.2) p.1.2 hq_ne) :=
      tateTorsionHom_left_comp_iso_hom L hq_ne
    rw [hq_left, ← cancel_mono (eqToHom (congrArg WeierstrassCurve.projModel hWσ.symm))]
    apply (W.isPullback_projModelBaseChange σ).hom_ext
    · have h1 := EllipticCurveGeom.pointsPullback_left_comp
        (fσ ≫ kp).isPullback (fσ ≫ kp).zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
      have h2 := EllipticCurveGeom.pointsPullback_left_comp kp.isPullback kp.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := L))
      rw [pointsPullback_tateClassifyingEllHom] at h2
      have htot : (EllipticCurveGeom.pointsPullback (fσ ≫ kp).isPullback (fσ ≫ kp).zero_total
          (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫ fσ.total =
          Spec.map (CommRingCat.ofHom σ) ≫ (tateTorsionHom L (.ofAdd p.1)).left := by
        apply kp.isPullback.hom_ext
        · change (_ ≫ fσ.total) ≫ kp.total = _
          rw [Category.assoc, ← EllObj.comp_total, h1, EllObj.comp_base, Category.assoc, ← h2]
          rfl
        · rw [Category.assoc, fσ.isPullback.w, ← Category.assoc,
            EllipticCurveGeom.left_comp_structureMap, Category.assoc,
            EllipticCurveGeom.left_comp_structureMap]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
      have htot' := congrArg (· ≫ W.toEllipticCurveGeomIso.hom) htot
      simp only [fσ, Category.assoc, Iso.inv_hom_id, Category.comp_id] at htot'
      have hrew : (EllipticCurveGeom.pointsPullback (fσ ≫ kp).isPullback (fσ ≫ kp).zero_total
          (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫
          W.toEllipticCurveGeomIso.hom ≫ eqToHom (congrArg WeierstrassCurve.projModel hWσ.symm) ≫
          W.projModelBaseChange σ =
          Spec.map (CommRingCat.ofHom σ) ≫
            (tateTorsionHom L (.ofAdd p.1)).left ≫ W.toEllipticCurveGeomIso.hom := by
        calc _ = (EllipticCurveGeom.pointsPullback (fσ ≫ kp).isPullback (fσ ≫ kp).zero_total
              (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫
              ((W.toEllipticCurveGeomIso.hom ≫
                eqToHom (congrArg WeierstrassCurve.projModel hWσ.symm)) ≫
              W.projModelBaseChange σ) := by simp only [Category.assoc]
          _ = (EllipticCurveGeom.pointsPullback (fσ ≫ kp).isPullback (fσ ≫ kp).zero_total
              (EllObj.yOnePoint (B := Spec (.of R)) (N := L))).left ≫
              ((eW.inv ≫ (W.map σ).toEllipticCurveGeomIso.hom) ≫ W.projModelBaseChange σ) := by
            rw [← weierstrassEllObjCarrierEq_inv_iso_hom hWσ]
          _ = Spec.map (CommRingCat.ofHom σ) ≫
              (tateTorsionHom L (.ofAdd p.1)).left ≫ W.toEllipticCurveGeomIso.hom := by
            simpa only [Category.assoc] using htot'
      rw [tateTorsionHom_left_comp_iso_hom L hp_ne] at hrew
      have hcoord := rescale_tateCoord L k p.1.1 p.1.2 hp_ne
      have hpt_eq : W.projModelAffinePoint (tateCoord_equation L (p.1.1 + k * p.1.2) p.1.2 hq_ne) ≫
          eqToHom (congrArg WeierstrassCurve.projModel hWσ.symm) =
          (W.map σ).projModelAffinePoint ((tateCoord_equation L p.1.1 p.1.2 hp_ne).map σ) := by
        rw [WeierstrassCurve.projModelAffinePoint_eqToHom _ hWσ.symm,
          WeierstrassCurve.projModelAffinePoint_inj]
        exact ⟨by
            change algebraMap D⟦X⟧ A (tateCoordX L (p.1.1 + k * p.1.2) p.1.2 hq_ne) =
              rescaleLocAut L k (algebraMap D⟦X⟧ A (tateCoordX L p.1.1 p.1.2 hp_ne))
            rw [rescaleLocAut_algebraMap, hcoord.1],
          by
            change algebraMap D⟦X⟧ A (tateCoordY L (p.1.1 + k * p.1.2) p.1.2 hq_ne) =
              rescaleLocAut L k (algebraMap D⟦X⟧ A (tateCoordY L p.1.1 p.1.2 hp_ne))
            rw [rescaleLocAut_algebraMap, hcoord.2]⟩
      have hcomp_eq :
          W.projModelAffinePoint (tateCoord_equation L (p.1.1 + k * p.1.2) p.1.2 hq_ne) ≫
            eqToHom (congrArg WeierstrassCurve.projModel hWσ.symm) ≫ W.projModelBaseChange σ =
          Spec.map (CommRingCat.ofHom σ) ≫
            W.projModelAffinePoint (tateCoord_equation L p.1.1 p.1.2 hp_ne) := by
        rw [← Category.assoc, hpt_eq, WeierstrassCurve.projModelAffinePoint_projModelBaseChange]
      simpa only [Category.assoc] using hrew.trans hcomp_eq.symm
    · have hgen_over : ∀ {U V : WeierstrassCurve A} (h : U = V),
          eqToHom (congrArg WeierstrassCurve.projModel h.symm) ≫ U.projModelOver =
            V.projModelOver := by
        rintro _ _ rfl; simp
      have heq_over := hgen_over hWσ
      rw [Category.assoc, Category.assoc, heq_over, Category.assoc, heq_over,
        WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
        EllipticCurveGeom.left_comp_structureMap,
        WeierstrassCurve.projModelAffinePoint_projModelOver]
  have heq : fσ ≫ kp = kq := hom_yOne_Unique h4 hpb
  have hbase : Spec.map (CommRingCat.ofHom σ) ≫ kp.base = kq.base := congrArg EllObj.Hom.base heq
  refine RingHom.ext fun x ↦ ?_
  change σ (((Scheme.ΓSpecIso (.of A)).hom.hom) ((kp.base.appTop).hom x)) =
    ((Scheme.ΓSpecIso (.of A)).hom.hom) ((kq.base.appTop).hom x)
  rw [← hbase, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hnat := congrArg (fun g : Γ(Spec (.of A), ⊤) ⟶ _ ↦ g.hom ((kp.base.appTop).hom x))
    (gammaSpecIso_hom_naturality (CommRingCat.ofHom σ))
  exact hnat.symm

end RescalingEquivariance

/-! ### 3. Cusps, Widths, `v_c`-Expansions, and Exact Function-Field Degree -/

section CuspsAndDegree

/-- Equivalence relation identifying `p` and `-p` on `ExactOrderPair L`. -/
def signedPairSetoid (L : ℕ) : Setoid (ExactOrderPair L) where
  r p₁ p₂ := p₁.1 = p₂.1 ∨ p₁.1 = -p₂.1
  iseqv := {
    refl := fun _ ↦ .inl rfl
    symm := fun h ↦ h.elim (fun h1 ↦ .inl h1.symm) (fun h2 ↦ .inr (by rw [h2, neg_neg]))
    trans := fun h₁ h₂ ↦ by
      rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
      · exact .inl (h1.trans h2)
      · exact .inr (h1.trans h2)
      · exact .inr (h1.trans (congrArg Neg.neg h2))
      · exact .inl (h1.trans (by rw [h2, neg_neg])) }

/-- Explicit characterization of the equivalence relation on `signedPairSetoid L`. -/
theorem signedPairSetoid_r_iff {L : ℕ} {p₁ p₂ : ExactOrderPair L} :
    (signedPairSetoid L).r p₁ p₂ ↔ p₁.1 = p₂.1 ∨ p₁.1 = -p₂.1 :=
  Iff.rfl

/-- Signed pairs `±(a, b)` of exact order `L` in `(ℤ/Lℤ)²`. -/
abbrev SignedExactOrderPair (L : ℕ) : Type :=
  Quotient (signedPairSetoid L)

noncomputable instance instFintypeSignedExactOrderPair (L : ℕ) [NeZero L] :
    Fintype (SignedExactOrderPair L) := by
  classical
  exact Quotient.fintype (signedPairSetoid L)

/-- Action of `ZMod L` on `SignedExactOrderPair L` by `k +ᵥ ⟦(a, b)⟧ = ⟦(a + k * b, b)⟧`. -/
instance instAddActionSignedExactOrderPair (L : ℕ) :
    AddAction (ZMod L) (SignedExactOrderPair L) where
  vadd k := Quotient.lift (fun p ↦ ⟦zmodActExactOrder k p⟧) fun p₁ p₂ h ↦ by
    apply Quotient.sound
    change p₁.1 = p₂.1 ∨ p₁.1 = -p₂.1 at h
    rcases h with h1 | h2
    · left; exact congrArg (zmodShearEquiv L k) h1
    · right; dsimp only [zmodActExactOrder]; rw [h2, map_neg]
  zero_vadd s := by
    refine Quotient.inductionOn s fun p ↦ Quotient.sound (.inl ?_)
    ext <;> simp [zmodActExactOrder, zmodShearEquiv]
  add_vadd k₁ k₂ s := by
    refine Quotient.inductionOn s fun p ↦ Quotient.sound (.inl ?_)
    exact Prod.ext (by dsimp [zmodActExactOrder, zmodShearEquiv]; ring) rfl

/-- Finite index set of cusps of `X₁(L)`, defined as `ZMod L`-orbits on `SignedExactOrderPair L`. -/
abbrev CuspIndex (L : ℕ) : Type :=
  Quotient (AddAction.orbitRel (ZMod L) (SignedExactOrderPair L))

noncomputable instance instFintypeCuspIndex (L : ℕ) [NeZero L] : Fintype (CuspIndex L) := by
  classical
  exact Quotient.fintype (AddAction.orbitRel (ZMod L) (SignedExactOrderPair L))

/-- Width `d_c ≥ 1` of the cusp `c : CuspIndex L` (cardinality of its `ZMod L`-orbit). -/
noncomputable def cuspWidth {L : ℕ} [NeZero L] (c : CuspIndex L) : ℕ+ := by
  classical
  exact ⟨Fintype.card (AddAction.orbit (ZMod L) c.out),
    Fintype.card_pos_iff.mpr ⟨⟨c.out, AddAction.mem_orbit_self c.out⟩⟩⟩

/-- Stabilizer order `s_c ≥ 1` of the cusp `c : CuspIndex L`
(`cuspWidth c * cuspStabCard c = L`). -/
noncomputable def cuspStabCard {L : ℕ} [NeZero L] (c : CuspIndex L) : ℕ+ := by
  classical
  exact ⟨Fintype.card (AddAction.stabilizer (ZMod L) c.out),
    Fintype.card_pos_iff.mpr ⟨⟨0, AddSubgroup.zero_mem _⟩⟩⟩

/-- Orbit-stabilizer identity: `cuspWidth c * cuspStabCard c = L`. -/
theorem cuspWidth_mul_cuspStabCard {L : ℕ} [NeZero L] (c : CuspIndex L) :
    (cuspWidth c : ℕ) * (cuspStabCard c : ℕ) = L := by
  classical
  have h := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (ZMod L) c.out
  simpa only [cuspWidth, cuspStabCard, PNat.mk_coe, ZMod.card] using h

/-- Sum of cusp widths equals the number of signed exact-order pairs. -/
theorem sum_cuspWidth (L : ℕ) [NeZero L] :
    ∑ c : CuspIndex L, (cuspWidth c : ℕ) = Fintype.card (SignedExactOrderPair L) := by
  classical
  have heq : ∀ c : CuspIndex L,
      (cuspWidth c : ℕ) =
        Fintype.card {s : SignedExactOrderPair L // Quotient.mk _ s = c} := by
    intro c
    refine Fintype.card_congr ?_
    refine Equiv.subtypeEquivRight fun s ↦ ?_
    conv_rhs => rw [← Quotient.out_eq c]
    rw [Quotient.eq]
    exact (@AddAction.orbitRel_apply (ZMod L) (SignedExactOrderPair L) _ _ _).symm
  simp_rw [heq]
  exact Fintype.card_sigma.symm.trans
    (Fintype.card_congr (Equiv.sigmaFiberEquiv
      (Quotient.mk (AddAction.orbitRel (ZMod L) (SignedExactOrderPair L)))))

/-- `(cuspWidth c : ZMod L)` stabilizes `c.out`. -/
theorem cuspWidth_mem_stabilizer {L : ℕ} [NeZero L] (c : CuspIndex L) :
    ((cuspWidth c : ℕ) : ZMod L) ∈ AddAction.stabilizer (ZMod L) c.out := by
  classical
  let d : ℕ := cuspWidth c
  let s : ℕ := cuspStabCard c
  have hds : d * s = L := cuspWidth_mul_cuspStabCard c
  let H := AddAction.stabilizer (ZMod L) c.out
  let H' : AddSubgroup (ZMod L) := AddSubgroup.zmultiples (d : ZMod L)
  have hle : H ≤ H' := by
    intro x hx
    have hxs : s • x = 0 := by
      have hcard : Fintype.card H = s := rfl
      have h1 : Fintype.card H • (⟨x, hx⟩ : H) = 0 := by
        obtain ⟨m, hm⟩ := addOrderOf_dvd_card (x := (⟨x, hx⟩ : H))
        rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      rw [hcard] at h1
      exact congrArg Subtype.val h1
    have hL_dvd : L ∣ s * x.val := by
      have h0 : ((s * x.val : ℕ) : ZMod L) = 0 := by
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hxs
      exact (ZMod.natCast_eq_zero_iff (s * x.val) L).mp h0
    have hd_dvd : d ∣ x.val := by
      obtain ⟨q, hq⟩ := hL_dvd
      refine ⟨q, ?_⟩
      have hs0 : 0 < s := (cuspStabCard c).pos
      have hmul : s * x.val = s * (d * q) := by
        calc s * x.val = L * q := hq
          _ = d * s * q := by rw [hds]
          _ = s * (d * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hs0 hmul
    obtain ⟨q, hq⟩ := hd_dvd
    refine ⟨(q : ℤ), ?_⟩
    dsimp only
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm q d, ← hq, ZMod.natCast_zmod_val]
  have hcard_H' : Fintype.card H' ≤ s := by
    have hs_dvd : addOrderOf (d : ZMod L) ∣ s := by
      refine addOrderOf_dvd_of_nsmul_eq_zero ?_
      rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm s d, hds, ZMod.natCast_self]
    have hpos : 0 < s := (cuspStabCard c).pos
    have hcard_zm : Fintype.card H' = addOrderOf (d : ZMod L) := by
      rw [Nat.card_eq_fintype_card.symm]
      exact Nat.card_zmultiples (d : ZMod L)
    rw [hcard_zm]
    exact Nat.le_of_dvd hpos hs_dvd
  have hEq : H = H' := by
    apply SetLike.ext'
    exact Set.eq_of_subset_of_card_le hle (by simpa [H, s, cuspStabCard] using hcard_H')
  change (d : ZMod L) ∈ H
  rw [hEq]
  exact AddSubgroup.mem_zmultiples (d : ZMod L)

/-- The expansion ring homomorphism `v ↦ u ^ s` on `PowerSeriesLoc A`. -/
noncomputable def expandLoc {A : Type*} [CommRing A] (s : ℕ) [NeZero s] :
    PowerSeriesLoc A →+* PowerSeriesLoc A :=
  IsLocalization.Away.lift (PowerSeries.X : A⟦X⟧)
    (g := (algebraMap A⟦X⟧ (PowerSeriesLoc A)).comp (PowerSeries.expand s (NeZero.ne s)).toRingHom)
    (by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        PowerSeries.expand_X, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc A)
        (PowerSeries.X : A⟦X⟧)).pow s)

theorem expandLoc_algebraMap {A : Type*} [CommRing A] (s : ℕ) [NeZero s] (f : A⟦X⟧) :
    expandLoc s (algebraMap A⟦X⟧ (PowerSeriesLoc A) f) =
      algebraMap A⟦X⟧ (PowerSeriesLoc A) (PowerSeries.expand s (NeZero.ne s) f) :=
  IsLocalization.Away.lift_eq (PowerSeries.X : A⟦X⟧) _ f

theorem expandLoc_injective {A : Type*} [CommRing A] [IsDomain A] (s : ℕ) [NeZero s] :
    Function.Injective (expandLoc (A := A) s) := by
  have hX_nzd : Submonoid.powers (PowerSeries.X : A⟦X⟧) ≤ nonZeroDivisors A⟦X⟧ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n PowerSeries.X_ne_zero)
  have halg_inj : Function.Injective (algebraMap A⟦X⟧ (PowerSeriesLoc A)) :=
    IsLocalization.injective (PowerSeriesLoc A) hX_nzd
  have hexp_inj : Function.Injective (PowerSeries.expand (R := A) s (NeZero.ne s)) := by
    intro f g hfg
    ext n
    have h := congrArg (PowerSeries.coeff (s * n)) hfg
    rwa [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at h
  refine (IsLocalization.lift_injective_iff _).mpr fun f g ↦ ?_
  constructor
  · intro h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← expandLoc_algebraMap s f, ← expandLoc_algebraMap s g]
    exact congrArg (expandLoc s) h
  · intro h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    exact congrArg _ (hexp_inj (halg_inj h))

/-- Any element of `PowerSeriesLoc (CycloBase L)` fixed by `rescaleLocAut L d` (with `d * s = L`)
lies in the image of `expandLoc s`. -/
theorem exists_expandLoc_eq_of_rescaleLocAut_fixed (L : ℕ) [NeZero L] {d s : ℕ} [NeZero s]
    (hds : d * s = L) {x : PowerSeriesLoc (CycloBase L)}
    (hx : rescaleLocAut L (d : ZMod L) x = x) :
    ∃ y : PowerSeriesLoc (CycloBase L), expandLoc s y = x := by
  let D := CycloBase L
  have hX_nzd : Submonoid.powers (PowerSeries.X : D⟦X⟧) ≤ nonZeroDivisors D⟦X⟧ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n PowerSeries.X_ne_zero)
  have halg_inj : Function.Injective (algebraMap D⟦X⟧ (PowerSeriesLoc D)) :=
    IsLocalization.injective (PowerSeriesLoc D) hX_nzd
  obtain ⟨⟨f, ⟨_, m, rfl⟩⟩, hxm⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : D⟦X⟧)) x
  -- Multiply by `X ^ ((s - m % s) % s)` so the denominator exponent is a multiple of `s`
  let r := (s - m % s) % s
  let q := (m + r) / s
  have hmr : m + r = s * q := by
    have hdvd : s ∣ m + r := by
      have hspos : 0 < s := NeZero.pos s
      have hmod : (m + r) % s = 0 := by
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod]
        by_cases hm0 : m % s = 0
        · simp [hm0]
        · have hlt : m % s < s := Nat.mod_lt m hspos
          rw [Nat.mod_eq_of_lt (by omega : s - m % s < s), Nat.add_sub_cancel' hlt.le,
            Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod
    exact (Nat.mul_div_cancel' hdvd).symm
  let f' : D⟦X⟧ := f * PowerSeries.X ^ r
  have hxm' : x * algebraMap D⟦X⟧ (PowerSeriesLoc D) (PowerSeries.X ^ (s * q)) =
      algebraMap D⟦X⟧ (PowerSeriesLoc D) f' := by
    rw [← hmr, pow_add, map_mul, ← mul_assoc, hxm, ← map_mul]
  have hXsq_fix : PowerSeries.rescale (cycloZeta L ^ (d : ZMod L).val)
      (PowerSeries.X ^ (s * q) : D⟦X⟧) = PowerSeries.X ^ (s * q) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst hn
      have hd_val : (d : ZMod L).val * (s * q) ≡ 0 [MOD L] := by
        have h1 : (((d : ZMod L).val * (s * q) : ℕ) : ZMod L) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, ← mul_assoc, ← Nat.cast_mul, hds, ZMod.natCast_self, zero_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hd_val
      rw [← pow_mul, ht, pow_mul, (isPrimitiveRoot_cycloZeta L).pow_eq_one, one_pow, one_mul]
    · simp
  have hf'_fix : PowerSeries.rescale (cycloZeta L ^ (d : ZMod L).val) f' = f' := by
    apply halg_inj
    rw [← rescaleLocAut_algebraMap L (d : ZMod L) f', ← hxm', map_mul, hx,
      rescaleLocAut_algebraMap L (d : ZMod L), hXsq_fix, hxm']
  have hcoeff_zero : ∀ n : ℕ, ¬ s ∣ n → PowerSeries.coeff n f' = 0 := by
    intro n hndvd
    have hcn := congrArg (PowerSeries.coeff n) hf'_fix
    rw [PowerSeries.coeff_rescale] at hcn
    have hmul0 : (1 - cycloZeta L ^ ((d : ZMod L).val * n % L)) * PowerSeries.coeff n f' = 0 := by
      have hpow_mod : (cycloZeta L ^ (d : ZMod L).val) ^ n =
          cycloZeta L ^ ((d : ZMod L).val * n % L) := by
        rw [← pow_mul]
        conv_lhs => rw [← Nat.div_add_mod ((d : ZMod L).val * n) L]
        rw [pow_add, pow_mul, (isPrimitiveRoot_cycloZeta L).pow_eq_one, one_pow, one_mul]
      rw [hpow_mod] at hcn
      linear_combination -hcn
    have hmod_pos : 0 < (d : ZMod L).val * n % L := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hndvd ?_
      have hdvdL : L ∣ (d : ZMod L).val * n := Nat.dvd_of_mod_eq_zero h0
      have hdvdL' : L ∣ d * n := by
        have h1 : ((d * n : ℕ) : ZMod L) = 0 := by
          have h2 : (((d : ZMod L).val * n : ℕ) : ZMod L) = 0 :=
            (ZMod.natCast_eq_zero_iff _ L).mpr hdvdL
          simpa [ZMod.natCast_zmod_val] using h2
        exact (ZMod.natCast_eq_zero_iff _ L).mp h1
      obtain ⟨t, ht⟩ := hdvdL'
      have hd_pos : 0 < d := by
        by_contra hd0
        have : d = 0 := by omega
        subst this
        exact NeZero.ne L (by simpa using hds.symm)
      refine ⟨t, ?_⟩
      have hmul : d * n = d * (s * t) := by
        calc d * n = L * t := ht
          _ = d * s * t := by rw [hds]
          _ = d * (s * t) := by ring
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have hu : IsUnit (1 - cycloZeta L ^ ((d : ZMod L).val * n % L)) :=
      isUnit_one_sub_cycloZeta_pow L hmod_pos (Nat.mod_lt _ (NeZero.pos L))
    exact (hu.mul_right_eq_zero).mp hmul0
  let g : D⟦X⟧ := PowerSeries.mk fun k ↦ PowerSeries.coeff (s * k) f'
  have hg_exp : PowerSeries.expand s (NeZero.ne s) g = f' := by
    ext n
    rw [PowerSeries.coeff_expand]
    by_cases hn : s ∣ n
    · obtain ⟨k, rfl⟩ := hn
      simp [g, Nat.mul_div_cancel_left k (NeZero.pos s)]
    · simp [hn, hcoeff_zero n hn]
  let Xq : Submonoid.powers (PowerSeries.X : D⟦X⟧) := ⟨PowerSeries.X ^ q, q, rfl⟩
  refine ⟨IsLocalization.mk' (PowerSeriesLoc D) g Xq, ?_⟩
  have hXsq_unit : IsUnit (algebraMap D⟦X⟧ (PowerSeriesLoc D) (PowerSeries.X ^ (s * q))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc D)
      (PowerSeries.X : D⟦X⟧)).pow _
  apply hXsq_unit.mul_right_cancel
  rw [hxm', ← hg_exp, ← expandLoc_algebraMap s g]
  have hspec := congrArg (expandLoc s) (IsLocalization.mk'_spec (PowerSeriesLoc D) g Xq)
  rw [map_mul, expandLoc_algebraMap s (PowerSeries.X ^ q), map_pow, PowerSeries.expand_X,
    ← pow_mul] at hspec
  exact hspec

private theorem rescaleLocAut_tateClassifyingHom_cuspWidth (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (c : CuspIndex L) (x : Y1CoordRing (Localization.Away (L : ℤ)) L) :
    rescaleLocAut L ((cuspWidth c : ℕ) : ZMod L) (tateClassifyingHom L h4 c.out.out x) =
      tateClassifyingHom L h4 c.out.out x := by
  let p₀ : ExactOrderPair L := c.out.out
  let d : ℕ := cuspWidth c
  have h1 := RingHom.congr_fun (tateClassifyingHom_rescale L h4 (d : ZMod L) p₀) x
  change rescaleLocAut L (d : ZMod L) (tateClassifyingHom L h4 p₀ x) =
    tateClassifyingHom L h4 (zmodActExactOrder (d : ZMod L) p₀) x at h1
  rw [h1]
  have hstab : (d : ZMod L) +ᵥ c.out = c.out := cuspWidth_mem_stabilizer c
  have hq : (⟦zmodActExactOrder (d : ZMod L) p₀⟧ : SignedExactOrderPair L) = ⟦p₀⟧ := by
    have h2 : (d : ZMod L) +ᵥ (⟦p₀⟧ : SignedExactOrderPair L) = ⟦p₀⟧ := by
      simpa only [p₀, Quotient.out_eq] using hstab
    exact h2
  rcases Quotient.exact hq with hpos | hneg
  · have hp_eq : zmodActExactOrder (d : ZMod L) p₀ = p₀ := Subtype.ext hpos
    rw [hp_eq]
  · have hp_eq : zmodActExactOrder (d : ZMod L) p₀ = negExactOrderPair p₀ := Subtype.ext hneg
    rw [hp_eq, tateClassifyingHom_neg]

/-- The `v_c`-expansion homomorphism at cusp `c : CuspIndex L`:
`Y1CoordRing (Localization.Away (L : ℤ)) L →ₐ[Localization.Away (L : ℤ)] PowerSeriesLoc D`
satisfying `expandLoc (cuspStabCard c) (tateCuspHom L h4 c x) =
tateClassifyingHom L h4 c.out.out x`. -/
noncomputable def tateCuspHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    Y1CoordRing (Localization.Away (L : ℤ)) L →ₐ[Localization.Away (L : ℤ)]
      PowerSeriesLoc (CycloBase L) := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let A := PowerSeriesLoc D
  let s : ℕ := cuspStabCard c
  have : NeZero s := ⟨(cuspStabCard c).ne_zero⟩
  have hex : ∀ x : Y1CoordRing R L,
      ∃ y : A, expandLoc s y = tateClassifyingHom L h4 c.out.out x :=
    fun x ↦ exists_expandLoc_eq_of_rescaleLocAut_fixed L (cuspWidth_mul_cuspStabCard c)
      (rescaleLocAut_tateClassifyingHom_cuspWidth L h4 c x)
  choose f hf using hex
  have hinj : Function.Injective (expandLoc (A := D) s) := expandLoc_injective s
  exact {
    toFun := f
    map_one' := hinj (by rw [hf, map_one, map_one])
    map_mul' := fun x y ↦ hinj (by rw [hf, map_mul, map_mul, hf, hf])
    map_zero' := hinj (by rw [hf, map_zero, map_zero])
    map_add' := fun x y ↦ hinj (by rw [hf, map_add, map_add, hf, hf])
    commutes' := fun r ↦ hinj (by
      rw [hf, AlgHom.commutes]
      symm
      change expandLoc s (algebraMap D⟦X⟧ A (PowerSeries.C (awayIntToCycloBase L r))) =
        algebraMap D⟦X⟧ A (PowerSeries.C (awayIntToCycloBase L r))
      rw [expandLoc_algebraMap, PowerSeries.expand_C]) }

theorem expandLoc_tateCuspHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (x : Y1CoordRing (Localization.Away (L : ℤ)) L) :
    have : NeZero (cuspStabCard c : ℕ) := ⟨(cuspStabCard c).ne_zero⟩
    expandLoc (cuspStabCard c : ℕ) (tateCuspHom L h4 c x) =
      tateClassifyingHom L h4 c.out.out x := by
  let _ : NeZero (cuspStabCard c : ℕ) := ⟨(cuspStabCard c).ne_zero⟩
  exact (exists_expandLoc_eq_of_rescaleLocAut_fixed L (cuspWidth_mul_cuspStabCard c)
    (rescaleLocAut_tateClassifyingHom_cuspWidth L h4 c x)).choose_spec

/-- At cusp `c`, `tateCuspHom L h4 c` maps `y1JInvariant` to
`(tateCurveOverLoc D (cuspWidth c)).j`. -/
@[simp]
theorem tateCuspHom_y1JInvariant (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    have : NeZero (cuspWidth c : ℕ) := ⟨(cuspWidth c).ne_zero⟩
    tateCuspHom L h4 c (y1JInvariant (Localization.Away (L : ℤ)) L) =
      (tateCurveOverLoc (CycloBase L) (cuspWidth c : ℕ)).j := by
  let d : ℕ := cuspWidth c
  let s : ℕ := cuspStabCard c
  have : NeZero d := ⟨(cuspWidth c).ne_zero⟩
  have : NeZero s := ⟨(cuspStabCard c).ne_zero⟩
  apply expandLoc_injective s
  rw [expandLoc_tateCuspHom, tateClassifyingHom_y1JInvariant]
  have hcurve : (tateCurveOverLoc (CycloBase L) d).map (expandLoc s) =
      tateCurveOverLoc (CycloBase L) L := by
    rw [tateCurveOverLoc_eq, tateCurveOverLoc_eq, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map]
    congr 1
    refine RingHom.ext fun g ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expandLoc_algebraMap,
      ← PowerSeries.map_expand]
    congr 1
    rw [← PowerSeries.expand_mul (p := s) (q := d) (NeZero.ne s) (NeZero.ne d)]
    have hsd : s * d = L := (mul_comm s d).trans (cuspWidth_mul_cuspStabCard c)
    have hexp_eq : ∀ {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0), m = n →
        PowerSeries.expand m hm g = PowerSeries.expand n hn g := by
      rintro m n _ _ rfl; rfl
    exact congrArg (PowerSeries.map (Int.castRingHom (CycloBase L))) (hexp_eq _ _ hsd)
  rw [← WeierstrassCurve.map_j]
  have hgen : ∀ (V : WeierstrassCurve (PowerSeriesLoc (CycloBase L))) [V.IsElliptic],
      V = (tateCurveOverLoc (CycloBase L) d).map (expandLoc s) →
      V.j = ((tateCurveOverLoc (CycloBase L) d).map (expandLoc s)).j := by
    rintro _ _ rfl; rfl
  exact hgen _ hcurve.symm

end CuspsAndDegree

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
