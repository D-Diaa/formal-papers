module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveField
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateAlgDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateFieldPoints
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.VeluQuotientSpan

import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.BaseChange

/-!
# Algebraic Descent and Dual-Isogeny Lifting Lemmas Over `yOneHeckeField`

This module develops the modular Vélu–Tate descent and dual-isogeny lifting steps used by
`DualIsogenySpan` to construct the universal algebraic Hecke correspondence span `(E, ι₁, ι₂)` and
dual-isogeny automorphism `w_q : E ≃ₐ[k] E` over an arbitrary field `k` with `IsUnit (M : k)` and
`IsUnit (q : k)`.

## Main constructions and theorems

* `heckeUnivA`, `heckeUnivB`, `heckeUnivCurve`: the universal Tate normal form over the
  `(ZMod q)ˣ`-fixed field `E = yOneHeckeField k M q`.
* `HeckeVeluQuotient`, `buildHeckeVeluQuotient`: Galois descent of the normalized Vélu–Tate
  quotient `(E_univ / ⟨Q_q⟩, φ(P_M))` from `yOneSimFuncField k M q` down to `E`, together with the
  classifying `k`-algebra homomorphism `j₂ : Y1Ring k M →ₐ[k] E`.
* `q2_eq_diamond_of_dual_ker`: over any separably closed extension `L / E`, the double Vélu–Tate
  quotient by `ker(ψ̂)` coincides with the `(ZMod M)ˣ`-diamond twist of `(E_univ, P_M)` at `u_q`.
* `heckeVeluQuotient_j₂_injective`: injectivity of `j₂ : Y1Ring k M →ₐ[k] E`, deduced via
  transcendence degree from the double-quotient diamond identification.
* `heckeDualLift_galois_fixed`: Galois invariance of the dual-isogeny lift `αf|_E` under
  `Gal(L / E)`.
* `heckeDualLift_veluTate_eq_q2`: identification of the `αf`-pushforward of the Vélu–Tate isogeny
  `ψ` with the double-quotient isogeny `q2.isogeny` over `L`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 2–4 and Ch. 11.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 5–7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer (2009), Ch. III.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveField
open PaperLib.GaloisRepresentation.ModularNewform.TateAlgDescent
open PaperLib.GaloisRepresentation.ModularNewform.TateFieldPoints
open PaperLib.GaloisRepresentation.ModularNewform.VeluQuotientSpan
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped IntermediateField WeierstrassCurve

namespace PaperLib.GaloisRepresentation.ModularNewform.DualIsogenyLift

/-! ### 1. Universal Elliptic Curve Over `yOneHeckeField` and Vélu–Tate Descent -/

/-- `Point.mapAlong` transports `tateZeroPoint` to `tateZeroPoint` across `map_tateNormalForm`. -/
theorem tateZeroPoint_mapAlong_eq {F K : Type*} [Field F] [Field K] [DecidableEq K]
    {a b : F} [(tateNormalForm a b).IsElliptic]
    (f : F →+* K) {a' b' : K} [(tateNormalForm a' b').IsElliptic]
    (ha : f a = a') (hb : f b = b') :
    have hW : (tateNormalForm a b).map f = tateNormalForm a' b' := by
      rw [map_tateNormalForm, ha, hb]
    (tateZeroPoint (a := a) (b := b)).mapAlong f f.injective =
      pointCast hW.symm (tateZeroPoint (a := a') (b := b')) := by
  intro hW
  rw [tateZeroPoint_eq, tateZeroPoint_eq, Point.mapAlong_some, pointCast_some]
  simp only [map_zero]

/-- Cast of a `WeierstrassCurve` point equality equals `pointCast`. -/
theorem cast_point_eq_pointCast {K : Type*} [Field K] [DecidableEq K]
    {V₁ V₂ : WeierstrassCurve K} (e : V₁ = V₂) (T : V₁.toAffine.Point) :
    cast (congrArg (fun U : WeierstrassCurve K ↦ U.toAffine.Point) e) T = pointCast e T := by
  subst e; rfl

/-- Transport `Point.equivBaseChangeSelf` across `pointCast e.symm`. -/
theorem equivBaseChangeSelf_pointCast_symm {K : Type*} [Field K] [DecidableEq K]
    {V₁ V₂ : WeierstrassCurve K} (e : V₁ = V₂) (T : V₂.toAffine.Point) :
    Point.equivBaseChangeSelf V₁.toAffine (pointCast e.symm T) =
      AddEquiv.cast (M := fun U : WeierstrassCurve K ↦ (U⁄K).toAffine.Point) e.symm
        (Point.equivBaseChangeSelf V₂.toAffine T) := by
  subst e; rfl

private theorem pointMapAlong_congr {F K : Type*} [Field F] [Field K] [DecidableEq K]
    {W : WeierstrassCurve F} (f g : F →+* K) (hfg : f = g) (P : W.toAffine.Point) :
    P.mapAlong f f.injective = pointCast (by rw [hfg]) (P.mapAlong g g.injective) := by
  subst hfg; simp [pointCast_refl]

private theorem zmultiples_equiv_smul_mem {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (f : G →+ G) (Q : G) (m : ℕ) (hQ : f Q = m • Q)
    (R : G) (hR : e R ∈ AddSubgroup.zmultiples (e Q)) :
    e (f R) ∈ AddSubgroup.zmultiples (e Q) := by
  obtain ⟨n, hn⟩ := hR
  dsimp only at hn
  have hRn : R = n • Q := e.injective (by rw [map_zsmul, hn])
  rw [hRn, map_zsmul, hQ, ← natCast_zsmul, zsmul_comm, ← mul_zsmul, map_zsmul]
  exact ⟨(m : ℤ) * n, rfl⟩

private theorem galoisAction_yOneSimPoint_eq {k E K : Type} [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] [DecidableEq K]
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    (W_E : WeierstrassCurve E) (β : yOneSimCoordRing k M q →ₐ[k] K)
    (hW : yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q)) = W_E⁄K)
    (σ : K ≃ₐ[E] K) (c : (ZMod q)ˣ)
    (hσ_eq : (σ.restrictScalars k).toAlgHom.comp β =
      β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom) :
    Multiplicative.toAdd (W_E.pointGaloisAction σ) (pointCast hW (yOneSimPointOfAlgHom hMk β)) =
      c.val.val • pointCast hW (yOneSimPointOfAlgHom hMk β) := by
  have hcomp' := yOneSimPointOfAlgHom_mapAlong h4 hMk β (σ.restrictScalars k).toAlgHom
  have hdeck := yOneSimPointOfAlgHom_comp_deck h4 hMk hqk β c
  rw [pointGaloisAction_apply, Point.map_eq_cast_mapAlong,
    cast_point_eq_pointCast (W_E.map_baseChange σ.toAlgHom)]
  rw [pointCast_mapAlong, pointCast_trans,
    pointMapAlong_congr (σ.toAlgHom : K →+* K) (σ.restrictScalars k).toAlgHom.toRingHom rfl,
    pointCast_trans, hcomp', pointCast_trans]
  have hrew : ∀ (β₁ β₂ : yOneSimCoordRing k M q →ₐ[k] K) (_hβ : β₁ = β₂)
      (e₁ : yOneCurveOfAlgHom (β₁.comp (yOneSimForgetCoordHom k M q)) = W_E⁄K)
      (e₂ : yOneCurveOfAlgHom (β₂.comp (yOneSimForgetCoordHom k M q)) = W_E⁄K),
      pointCast e₁ (yOneSimPointOfAlgHom hMk β₁) =
        pointCast e₂ (yOneSimPointOfAlgHom hMk β₂) := by
    rintro β₁ _ rfl _ _; rfl
  have hdeck_fg : (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom.comp
      (yOneSimForgetCoordHom k M q) = yOneSimForgetCoordHom k M q :=
    AlgHom.ext fun a ↦ yOneSimDeckCoordAut_forget k M q h4 hqk c a
  have hWdeck : yOneCurveOfAlgHom
        ((β.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom).comp
          (yOneSimForgetCoordHom k M q)) =
      yOneCurveOfAlgHom (β.comp (yOneSimForgetCoordHom k M q)) := by
    rw [AlgHom.comp_assoc, hdeck_fg]
  rw [hrew _ _ hσ_eq _ (hWdeck.trans hW), ← pointCast_trans hWdeck hW, hdeck, map_nsmul]

private theorem pointCast_mapAlong_tateZeroPoint {E L : Type*} [Field E] [Field L] [DecidableEq L]
    {a b : E} [(tateNormalForm a b).IsElliptic] (f : E →+* L)
    {a' b' : L} [(tateNormalForm a' b').IsElliptic]
    (e : (tateNormalForm a b).map f = tateNormalForm a' b') :
    pointCast e ((tateZeroPoint (a := a) (b := b)).mapAlong f f.injective) =
      tateZeroPoint (a := a') (b := b') := by
  rw [tateZeroPoint_eq, tateZeroPoint_eq, Point.mapAlong_some, pointCast_some]
  simp only [map_zero]

private theorem tateZeroPoint_mapAlong_mapAlong {E K L : Type*} [Field E] [Field K] [Field L]
    [DecidableEq L] {a b : E} [(tateNormalForm a b).IsElliptic]
    (f : E →+* K) (g : K →+* L) {a' b' : L} [(tateNormalForm a' b').IsElliptic]
    (e : ((tateNormalForm a b).map f).map g = tateNormalForm a' b') :
    ((tateZeroPoint (a := a) (b := b)).mapAlong f f.injective).mapAlong g g.injective =
      pointCast e.symm (tateZeroPoint (a := a') (b := b')) := by
  classical
  rw [tateZeroPoint_eq, tateZeroPoint_eq, Point.mapAlong_some, Point.mapAlong_some, pointCast_some]
  simp only [map_zero]

private theorem pointMap_comp_isogeny {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (χ : Isogeny W₂.toAffine W₃.toAffine) (φ : Isogeny W₁.toAffine W₂.toAffine)
    (P : W₁.toAffine.Point) :
    (Hom.ofIsogeny (χ.comp φ)).pointMap P =
      (Hom.ofIsogeny χ).pointMap ((Hom.ofIsogeny φ).pointMap P) := by
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]

private theorem addSubgroup_map_zmultiples {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (g : G) :
    (AddSubgroup.zmultiples g).map f = AddSubgroup.zmultiples (f g) := by
  ext y
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_zsmul f n g).symm⟩
  · rintro ⟨n, rfl⟩; exact ⟨n • g, ⟨n, rfl⟩, map_zsmul f n g⟩

private theorem veluTateQuotient_eq {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} [W.IsElliptic] {P : W.toAffine.Point}
    {Φ : AddSubgroup (W⁄F).toAffine.Point} [Finite Φ]
    (q₁ q₂ : VeluTateQuotient W P Φ) : q₁ = q₂ := by
  obtain ⟨hC, ha, hb⟩ := veluTate_unique q₁ q₂
  rcases q₁ with ⟨a1, b1, e1, C1, hC1, i1, hi1, d1, k1, s1, p1⟩
  rcases q₂ with ⟨a2, b2, e2, C2, hC2, i2, hi2, d2, k2, s2, p2⟩
  dsimp only at hC ha hb
  subst hC ha hb
  have hi : i1 = i2 := hi1.trans hi2.symm
  subst hi
  rfl

private theorem addOrderOf_tateZeroPoint_map {E L : Type*} [Field E] [Field L]
    [DecidableEq E] [DecidableEq L] {a b : E} [(tateNormalForm a b).IsElliptic]
    (f : E →+* L) [(tateNormalForm (f a) (f b)).IsElliptic] {M : ℕ}
    (hord : addOrderOf (tateZeroPoint (a := a) (b := b)) = M) :
    addOrderOf (tateZeroPoint (a := f a) (b := f b)) = M := by
  have h1 := addOrderOf_injective (pointMapAlongAddHom (tateNormalForm a b) f)
    (pointMapAlongAddHom_injective (tateNormalForm a b) f) (tateZeroPoint (a := a) (b := b))
  rw [pointMapAlongAddHom_apply, tateZeroPoint_mapAlong_eq f rfl rfl, addOrderOf_pointCast] at h1
  exact h1.trans hord

/-- The universal Tate `a`-parameter in `yOneHeckeField k M q`. -/
noncomputable def heckeUnivA (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    yOneHeckeField k M q h4 hqk :=
  heckeFirstMap k M q h4 hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateA k M))

theorem heckeUnivA_eq (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    heckeUnivA k M q h4 hMk hqk =
      heckeFirstMap k M q h4 hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateA k M)) := by
  rfl

/-- The universal Tate `b`-parameter in `yOneHeckeField k M q`. -/
noncomputable def heckeUnivB (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    yOneHeckeField k M q h4 hqk :=
  heckeFirstMap k M q h4 hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateB k M))

theorem heckeUnivB_eq (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    heckeUnivB k M q h4 hMk hqk =
      heckeFirstMap k M q h4 hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateB k M)) := by
  rfl

/-- The universal Tate curve over `E = yOneHeckeField k M q`. -/
noncomputable abbrev heckeUnivCurve (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    WeierstrassCurve (yOneHeckeField k M q h4 hqk) :=
  tateNormalForm (heckeUnivA k M q h4 hMk hqk) (heckeUnivB k M q h4 hMk hqk)

theorem heckeUnivCurve_a₁ (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    (heckeUnivCurve k M q h4 hMk hqk).a₁ = heckeUnivA k M q h4 hMk hqk :=
  tateNormalForm_a₁ _ _

theorem heckeUnivCurve_a₃ (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    (heckeUnivCurve k M q h4 hMk hqk).a₃ = heckeUnivB k M q h4 hMk hqk :=
  tateNormalForm_a₃ _ _

/-- Base-changing `heckeUnivCurve` to `yOneSimFuncField k M q` recovers the curve classified by the
canonical coordinate inclusion. -/
theorem heckeUnivCurve_eq_yOneCurve (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    let β_univ : yOneSimCoordRing k M q →ₐ[k] yOneSimFuncField k M q :=
      IsScalarTower.toAlgHom k _ _
    yOneCurveOfAlgHom (β_univ.comp (yOneSimForgetCoordHom k M q)) =
      (heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q) := by
  intro β_univ
  have ha : β_univ (yOneSimForgetCoordHom k M q (yOneTateA k M)) =
      algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q)
        (heckeUnivA k M q h4 hMk hqk) := by
    change algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q)
        (yOneSimForgetCoordHom k M q (yOneTateA k M)) =
      (heckeFirstMap k M q h4 hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateA k M)) :
        yOneSimFuncField k M q)
    rw [coe_heckeFirstMap, yOneSimForgetFieldHom_algebraMap]
  have hb : β_univ (yOneSimForgetCoordHom k M q (yOneTateB k M)) =
      algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q)
        (heckeUnivB k M q h4 hMk hqk) := by
    change algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q)
        (yOneSimForgetCoordHom k M q (yOneTateB k M)) =
      (heckeFirstMap k M q h4 hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateB k M)) :
        yOneSimFuncField k M q)
    rw [coe_heckeFirstMap, yOneSimForgetFieldHom_algebraMap]
  change tateNormalForm (β_univ (yOneSimForgetCoordHom k M q (yOneTateA k M)))
      (β_univ (yOneSimForgetCoordHom k M q (yOneTateB k M))) =
    (tateNormalForm (heckeUnivA k M q h4 hMk hqk) (heckeUnivB k M q h4 hMk hqk)).map _
  rw [map_tateNormalForm, ha, hb]

/-- The universal Tate curve over `yOneHeckeField k M q` is elliptic. -/
instance isElliptic_heckeUnivCurve (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    (tateNormalForm (heckeUnivA k M q h4 hMk hqk) (heckeUnivB k M q h4 hMk hqk)).IsElliptic := by
  have hW := heckeUnivCurve_eq_yOneCurve k M q h4 hMk hqk
  have hΔ : IsUnit (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q)
      (heckeUnivCurve k M q h4 hMk hqk).Δ) := by
    rw [← map_Δ]
    change IsUnit ((heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q)).Δ
    rw [← hW]
    exact (yOneCurveOfAlgHom _).isUnit_Δ
  exact ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hΔ.ne_zero (by rw [h0, map_zero])⟩

/-- Bundled descended Vélu–Tate quotient data over `E = yOneHeckeField k M q`. -/
structure HeckeVeluQuotient (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)] where
  /-- Universal exact-order-`q` point on `heckeUnivCurve` over `yOneSimFuncField k M q`. -/
  simPoint : ((heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q)).toAffine.Point
  hordQ_sim : addOrderOf simPoint = q
  hQ_sim_eq : simPoint = pointCast (heckeUnivCurve_eq_yOneCurve k M q h4 hMk hqk)
    (yOneSimPointOfAlgHom hMk (IsScalarTower.toAlgHom k (yOneSimCoordRing k M q)
      (yOneSimFuncField k M q)))
  hordP_E : addOrderOf (tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk)
    (b := heckeUnivB k M q h4 hMk hqk)) = M
  /-- First Tate parameter `a'` of the descended quotient curve over `yOneHeckeField k M q`. -/
  a' : yOneHeckeField k M q h4 hqk
  /-- Second Tate parameter `b'` of the descended quotient curve over `yOneHeckeField k M q`. -/
  b' : yOneHeckeField k M q h4 hqk
  isElliptic : (tateNormalForm a' b').IsElliptic
  /-- Descended degree-`q` Vélu–Tate isogeny over `yOneHeckeField k M q`. -/
  ψ : Isogeny (heckeUnivCurve k M q h4 hMk hqk).toAffine (tateNormalForm a' b').toAffine
  ψ_deg : ψ.degree = q
  ψ_pt :
    (Hom.ofIsogeny ψ).pointMap (tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk)
      (b := heckeUnivB k M q h4 hMk hqk)) = @tateZeroPoint _ _ a' b' isElliptic
  hord' :
    addOrderOf (@tateZeroPoint _ _ a' b' isElliptic) = M
  /-- Variable change identifying the base-changed Vélu curve with `tateNormalForm a' b'` over
  `yOneSimFuncField k M q`. -/
  veluChange : VariableChange (yOneSimFuncField k M q)
  hCK :
    let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
        ((heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q)).toAffine simPoint)) :=
      Nat.finite_of_card_ne_zero (by
        rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
    veluChange • veluCurve ((heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q)).toAffine
      (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ simPoint)) =
    (tateNormalForm a' b')⁄(yOneSimFuncField k M q)
  ψ_mapK :
    let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
        ((heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q)).toAffine simPoint)) :=
      Nat.finite_of_card_ne_zero (by
        rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
    ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q)) =
    (variableChangeIsogeny veluChange hCK).comp
      (veluIsogeny ((heckeUnivCurve k M q h4 hMk hqk)⁄(yOneSimFuncField k M q)).toAffine
        (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ simPoint)))
  /-- Classifying `k`-algebra map `Y1Ring k M →ₐ[k] yOneHeckeField k M q` of `(a', b')`. -/
  j₂ : Y1Ring k M →ₐ[k] yOneHeckeField k M q h4 hqk
  j₂_a : j₂ (yOneTateA k M) = a'
  j₂_b : j₂ (yOneTateB k M) = b'

/-- The target Tate normal form curve in `HeckeVeluQuotient` is elliptic. -/
instance HeckeVeluQuotient.isElliptic_target {k : Type} [Field k] {M q : ℕ} [NeZero M] [NeZero q]
    {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M} {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk) :
    (tateNormalForm d.a' d.b').IsElliptic :=
  d.isElliptic

@[simp]
theorem HeckeVeluQuotient.degree_ψ {k : Type} [Field k] {M q : ℕ} [NeZero M] [NeZero q]
    {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M} {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk) :
    d.ψ.degree = q :=
  d.ψ_deg

@[simp]
theorem HeckeVeluQuotient.j₂_yOneTateA {k : Type} [Field k] {M q : ℕ} [NeZero M] [NeZero q]
    {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M} {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk) :
    d.j₂ (yOneTateA k M) = d.a' :=
  d.j₂_a

@[simp]
theorem HeckeVeluQuotient.j₂_yOneTateB {k : Type} [Field k] {M q : ℕ} [NeZero M] [NeZero q]
    {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M} {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk) :
    d.j₂ (yOneTateB k M) = d.b' :=
  d.j₂_b

@[simp]
theorem HeckeVeluQuotient.addOrderOf_simPoint {k : Type} [Field k] {M q : ℕ} [NeZero M] [NeZero q]
    {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M} {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk) :
    addOrderOf d.simPoint = q :=
  d.hordQ_sim

private structure VeluDescentBundle (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [DecidableEq E] [DecidableEq K]
    (M q : ℕ) [NeZero M] (hq : q.Prime) (a b : E) [(tateNormalForm a b).IsElliptic]
    (Q_sim : ((tateNormalForm a b)⁄K).toAffine.Point) (hordQ_sim : addOrderOf Q_sim = q) where
  a' : E
  b' : E
  isElliptic : (tateNormalForm a' b').IsElliptic
  ψ : Isogeny (tateNormalForm a b).toAffine (tateNormalForm a' b').toAffine
  ψ_deg : ψ.degree = q
  ψ_pt :
    (Hom.ofIsogeny ψ).pointMap (tateZeroPoint (a := a) (b := b)) =
      @tateZeroPoint _ _ a' b' isElliptic
  hord' : addOrderOf (@tateZeroPoint _ _ a' b' isElliptic) = M
  C_K : VariableChange K
  hCK :
    let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
        ((tateNormalForm a b)⁄K).toAffine Q_sim)) :=
      Nat.finite_of_card_ne_zero (by
        rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
    C_K • veluCurve ((tateNormalForm a b)⁄K).toAffine
      (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q_sim)) =
    (tateNormalForm a' b')⁄K
  ψ_mapK :
    let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
        ((tateNormalForm a b)⁄K).toAffine Q_sim)) :=
      Nat.finite_of_card_ne_zero (by
        rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
    ψ.map (algebraMap E K) =
    (variableChangeIsogeny C_K hCK).comp
      (veluIsogeny ((tateNormalForm a b)⁄K).toAffine
        (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q_sim)))
  j₂ : Y1Ring k M →ₐ[k] E
  j₂_a : j₂ (yOneTateA k M) = a'
  j₂_b : j₂ (yOneTateB k M) = b'

private noncomputable def buildVeluDescentBundle {k E K : Type} [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsGalois E K] [DecidableEq E] [DecidableEq K]
    {M q : ℕ} [NeZero M] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k))
    {a b : E} [(tateNormalForm a b).IsElliptic]
    (hordP_E : addOrderOf (tateZeroPoint (a := a) (b := b)) = M)
    (Q_sim : ((tateNormalForm a b)⁄K).toAffine.Point) (hordQ_sim : addOrderOf Q_sim = q)
    (hΦ_gal : ∀ σ : K ≃ₐ[E] K, ∀ R : ((tateNormalForm a b)⁄K).toAffine.Point,
      Point.equivBaseChangeSelf ((tateNormalForm a b)⁄K).toAffine R ∈
        AddSubgroup.zmultiples (Point.equivBaseChangeSelf ((tateNormalForm a b)⁄K).toAffine Q_sim) →
      Point.equivBaseChangeSelf ((tateNormalForm a b)⁄K).toAffine
        (Multiplicative.toAdd ((tateNormalForm a b).pointGaloisAction σ) R) ∈
        AddSubgroup.zmultiples
          (Point.equivBaseChangeSelf ((tateNormalForm a b)⁄K).toAffine Q_sim)) :
    VeluDescentBundle k E K M q hq a b Q_sim hordQ_sim := by
  have hnonempty : Nonempty (VeluDescentBundle k E K M q hq a b Q_sim hordQ_sim) := by
    let W_E := tateNormalForm a b
    have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
    let Φ_sim : AddSubgroup ((W_E⁄K)⁄K).toAffine.Point :=
      AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W_E⁄K).toAffine Q_sim)
    have hcard_Φ_sim : Nat.card Φ_sim = q := by
      rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]
    have : Finite Φ_sim := Nat.finite_of_card_ne_zero (by rw [hcard_Φ_sim]; exact hq.ne_zero)
    obtain ⟨a', b', hEll', ψ, hψ_deg, hψ_pt, hord', C_K, hCK, hψ_mapK⟩ :=
      veluTate_galoisDescent W_E h4 hordP_E Φ_sim (by rw [hcard_Φ_sim]; exact hcop) hΦ_gal
    obtain ⟨j₂, ⟨hj₂_a, hj₂_b⟩, -⟩ :=
      existsUnique_yOneAlgHom_of_tate (k := k) (K := E) h4 hMk hord'
    exact ⟨{
      a' := a'
      b' := b'
      isElliptic := hEll'
      ψ := ψ
      ψ_deg := hψ_deg.trans hcard_Φ_sim
      ψ_pt := hψ_pt
      hord' := hord'
      C_K := C_K
      hCK := hCK
      ψ_mapK := hψ_mapK
      j₂ := j₂
      j₂_a := hj₂_a
      j₂_b := hj₂_b }⟩
  exact Classical.choice hnonempty

/-- Construct `HeckeVeluQuotient` by Galois descent of the normalized Vélu–Tate quotient from
`yOneSimFuncField k M q` to `yOneHeckeField k M q`. -/
noncomputable def buildHeckeVeluQuotient (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)] :
    HeckeVeluQuotient k M q h4 hq hqM hMk hqk := by
  let B := yOneSimCoordRing k M q
  let K := yOneSimFuncField k M q
  let E := yOneHeckeField k M q h4 hqk
  let W_E := heckeUnivCurve k M q h4 hMk hqk
  let β_univ : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  let f_univ : Y1Ring k M →ₐ[k] K := β_univ.comp (yOneSimForgetCoordHom k M q)
  have hW_univ : yOneCurveOfAlgHom f_univ = W_E⁄K :=
    heckeUnivCurve_eq_yOneCurve k M q h4 hMk hqk
  have : IsGalois E K := isGalois_yOneHeckeField k M q h4 hqk
  have hordP_E : addOrderOf (tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk)
      (b := heckeUnivB k M q h4 hMk hqk)) = M := by
    have h1 := addOrderOf_injective (pointMapAlongAddHom W_E (algebraMap E K))
      (pointMapAlongAddHom_injective W_E (algebraMap E K))
      (tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk) (b := heckeUnivB k M q h4 hMk hqk))
    rw [pointMapAlongAddHom_apply] at h1
    have h2 : (tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk)
        (b := heckeUnivB k M q h4 hMk hqk)).mapAlong (algebraMap E K) (algebraMap E K).injective =
        pointCast hW_univ (tateZeroPoint (a := f_univ (yOneTateA k M))
          (b := f_univ (yOneTateB k M))) := by
      have ha : algebraMap E K (heckeUnivA k M q h4 hMk hqk) = f_univ (yOneTateA k M) := by
        simpa only [W_E, yOneCurveOfAlgHom_a₁, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
          heckeUnivCurve_a₁] using (congrArg WeierstrassCurve.a₁ hW_univ).symm
      have hb : algebraMap E K (heckeUnivB k M q h4 hMk hqk) = f_univ (yOneTateB k M) := by
        simpa only [W_E, yOneCurveOfAlgHom_a₃, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃,
          heckeUnivCurve_a₃] using (congrArg WeierstrassCurve.a₃ hW_univ).symm
      exact tateZeroPoint_mapAlong_eq (algebraMap E K) ha hb
    rw [← h1, h2]
    have hcast_ord : addOrderOf (pointCast hW_univ (tateZeroPoint (a := f_univ (yOneTateA k M))
        (b := f_univ (yOneTateB k M)))) =
        addOrderOf (tateZeroPoint (a := f_univ (yOneTateA k M))
          (b := f_univ (yOneTateB k M))) := addOrderOf_pointCast hW_univ _
    exact hcast_ord.trans (addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f_univ)
  let Q_sim : (W_E⁄K).toAffine.Point := pointCast hW_univ (yOneSimPointOfAlgHom hMk β_univ)
  have hordQ_sim : addOrderOf Q_sim = q := by
    rw [addOrderOf_pointCast]
    exact addOrderOf_yOneSimPointOfAlgHom hMk hqk β_univ
  have hΦ_gal : ∀ σ : K ≃ₐ[E] K, ∀ R : (W_E⁄K).toAffine.Point,
      Point.equivBaseChangeSelf (W_E⁄K).toAffine R ∈
        AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W_E⁄K).toAffine Q_sim) →
      Point.equivBaseChangeSelf (W_E⁄K).toAffine
        (Multiplicative.toAdd (W_E.pointGaloisAction σ) R) ∈
        AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W_E⁄K).toAffine Q_sim) := by
    intro σ R hR
    obtain ⟨c, hc⟩ := exists_yOneSimDeckFuncAut_eq_of_gal k M q h4 hqk σ
    have hσ_eq : (σ.restrictScalars k).toAlgHom.comp β_univ =
        β_univ.comp (yOneSimDeckCoordAut k M q h4 hqk c).toAlgHom := by
      apply AlgHom.ext; intro b
      change σ (algebraMap B K b) = algebraMap B K (yOneSimDeckCoordAut k M q h4 hqk c b)
      rw [hc, yOneSimDeckFuncAut_algebraMap]
    have hQσ : Multiplicative.toAdd (W_E.pointGaloisAction σ) Q_sim = c.val.val • Q_sim :=
      galoisAction_yOneSimPoint_eq h4 hMk hqk W_E β_univ hW_univ σ c hσ_eq
    exact zmultiples_equiv_smul_mem (Point.equivBaseChangeSelf (W_E⁄K).toAffine)
      (Multiplicative.toAdd (W_E.pointGaloisAction σ)).toAddMonoidHom Q_sim c.val.val hQσ R hR
  let b := buildVeluDescentBundle (E := E) (K := K) h4 hq hqM hMk hordP_E Q_sim hordQ_sim hΦ_gal
  exact
    { simPoint := Q_sim
      hordQ_sim := hordQ_sim
      hQ_sim_eq := rfl
      hordP_E := hordP_E
      a' := b.a'
      b' := b.b'
      isElliptic := b.isElliptic
      ψ := b.ψ
      ψ_deg := b.ψ_deg
      ψ_pt := b.ψ_pt
      hord' := b.hord'
      veluChange := b.C_K
      hCK := b.hCK
      ψ_mapK := b.ψ_mapK
      j₂ := b.j₂
      j₂_a := b.j₂_a
      j₂_b := b.j₂_b }

/-! ### 2. Abstract Elliptic-Curve Steps Over Field Extensions `L / E` and `K / E` -/

private theorem isogeny_map_degree_eq {E L : Type*} [Field E] [Field L] [Algebra E L]
    {W W' : WeierstrassCurve E}
    (ψ : Isogeny W.toAffine W'.toAffine) {q : ℕ} (hdeg : ψ.degree = q) :
    (ψ.map (algebraMap E L)).degree = q := by
  calc (ψ.map (algebraMap E L)).degree
      = (Hom.ofIsogeny (ψ.map (algebraMap E L))).degree := (Hom.degree_ofIsogeny _).symm
    _ = ((Hom.ofIsogeny ψ).map (algebraMap E L)).degree := by rw [Hom.ofIsogeny_map]
    _ = (Hom.ofIsogeny ψ).degree := Hom.degree_map _ _
    _ = ψ.degree := Hom.degree_ofIsogeny ψ
    _ = q := hdeg

private theorem ordP_map_eq {E L : Type*} [Field E] [Field L] [Algebra E L]
    [DecidableEq E] [DecidableEq L] {a b : E} [(tateNormalForm a b).IsElliptic] {M : ℕ}
    (hord : addOrderOf (tateZeroPoint (a := a) (b := b)) = M) :
    addOrderOf ((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L)
      (algebraMap E L).injective) = M := by
  rw [← pointMapAlongAddHom_apply]
  exact (addOrderOf_injective (pointMapAlongAddHom (tateNormalForm a b) (algebraMap E L))
    (pointMapAlongAddHom_injective _ (algebraMap E L)) _).trans hord

private theorem ordP'_map_eq {E L : Type*} [Field E] [Field L] [Algebra E L]
    [DecidableEq E] [DecidableEq L] {a b a' b' : E}
    [(tateNormalForm a b).IsElliptic] [(tateNormalForm a' b').IsElliptic]
    (ψ : Isogeny (tateNormalForm a b).toAffine (tateNormalForm a' b').toAffine)
    {M q : ℕ} (hcop : Nat.Coprime q M) (hdeg : ψ.degree = q)
    (hord : addOrderOf (tateZeroPoint (a := a) (b := b)) = M) :
    addOrderOf ((Hom.ofIsogeny (ψ.map (algebraMap E L))).pointMap
      ((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L)
        (algebraMap E L).injective)) = M := by
  have hdegL := isogeny_map_degree_eq (L := L) ψ hdeg
  have hordL := ordP_map_eq (L := L) hord
  rw [addOrderOf_pointMap_of_coprime (ψ.map (algebraMap E L))
    (by rw [hdegL, hordL]; exact hcop), hordL]

private theorem q2_eq_diamond_aux {k E L : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [DecidableEq E] [DecidableEq L] [IsSepClosed L]
    {M q : ℕ} [NeZero M] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    (f_E : Y1Ring k M →ₐ[k] E) {a b a' b' a_diam b_diam : E}
    (ha : f_E (yOneTateA k M) = a) (hb : f_E (yOneTateB k M) = b)
    (ha_diam : f_E (yOneDiamondCoordAlgAut k M h4
      (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)) (yOneTateA k M)) = a_diam)
    (hb_diam : f_E (yOneDiamondCoordAlgAut k M h4
      (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)) (yOneTateB k M)) = b_diam)
    [(tateNormalForm a b).IsElliptic] [(tateNormalForm a' b').IsElliptic]
    (ψ : Isogeny (tateNormalForm a b).toAffine (tateNormalForm a' b').toAffine)
    (hψ_deg : ψ.degree = q)
    (hordP_E : addOrderOf (tateZeroPoint (a := a) (b := b)) = M)
    {Q'_L : ((tateNormalForm a' b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine Q'_L))]
    (q2 : VeluTateQuotient ((tateNormalForm a' b')⁄L)
      ((Hom.ofIsogeny (ψ.map (algebraMap E L))).pointMap
        ((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective))
      (AddSubgroup.zmultiples
        (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine Q'_L)))
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (ψ.map (algebraMap E L)).dual.ker) :
    let _ := q2.isElliptic
    ∃ (C_diam : VariableChange L)
      (hCd : C_diam • ((tateNormalForm a b)⁄L) = tateNormalForm q2.a' q2.b'),
      (Point.addEquivVariableChange ((tateNormalForm a b)⁄L) C_diam).symm
        (q • (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L)
          (algebraMap E L).injective) =
        pointCast hCd.symm (tateZeroPoint (a := q2.a') (b := q2.b')) ∧
      q2.isogeny = (variableChangeIsogeny C_diam hCd).comp (ψ.map (algebraMap E L)).dual ∧
      q2.a' = algebraMap E L a_diam ∧
      q2.b' = algebraMap E L b_diam := by
  have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
  let W_E := tateNormalForm a b
  let ψ_L := ψ.map (algebraMap E L)
  let P_L : (W_E⁄L).toAffine.Point :=
    (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective
  let Φ'_L := AddSubgroup.zmultiples (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine
    Q'_L)
  let u_q := ZMod.unitOfCoprime q hcop
  have hqL : (q : L) ≠ 0 := (by simpa [map_natCast] using hqk.map (algebraMap k L) :
    IsUnit (q : L)).ne_zero
  let q2_mk : VeluTateQuotient ((tateNormalForm a' b')⁄L) ((Hom.ofIsogeny ψ_L).pointMap P_L) Φ'_L :=
    mkVeluTateQuotient ((tateNormalForm a' b')⁄L) h4 (ordP'_map_eq (L := L) ψ hcop hψ_deg hordP_E)
      Φ'_L (by rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ'_L]; exact hcop)
  have hq2_eq : q2 = q2_mk := veluTateQuotient_eq q2 q2_mk
  subst hq2_eq
  have : (tateNormalForm q2_mk.a' q2_mk.b').IsElliptic := q2_mk.isElliptic
  obtain ⟨C_diam, hCd, hqP_L, hq2_isog, -⟩ :=
    dual_veluTate_eq_diamond ψ_L hqL (isogeny_map_degree_eq (L := L) ψ hψ_deg) h4 hcop
      (ordP_map_eq (L := L) hordP_E) hgenQ'_L
  let f_L : Y1Ring k M →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp f_E
  have hW_E_L : W_E⁄L = tateNormalForm (algebraMap E L a) (algebraMap E L b) := by
    change (tateNormalForm a b).map (algebraMap E L) = _; rw [map_tateNormalForm]
  have hf_L_a : f_L (yOneTateA k M) = algebraMap E L a := by
    change algebraMap E L (f_E (yOneTateA k M)) = _; rw [ha]
  have hf_L_b : f_L (yOneTateB k M) = algebraMap E L b := by
    change algebraMap E L (f_E (yOneTateB k M)) = _; rw [hb]
  have hf_L_curve : yOneCurveOfAlgHom f_L = W_E⁄L := by
    change tateNormalForm (f_L (yOneTateA k M)) (f_L (yOneTateB k M)) = _
    rw [hf_L_a, hf_L_b, hW_E_L]
  have hCd' : C_diam • yOneCurveOfAlgHom f_L = tateNormalForm q2_mk.a' q2_mk.b' := by
    rw [hf_L_curve]; exact hCd
  have hmod_u : u_q.val.val ≡ q [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp [u_q]
  have hCu' : (Point.addEquivVariableChange (yOneCurveOfAlgHom f_L) C_diam).symm
      (u_q.val.val • tateZeroPoint) =
      pointCast hCd'.symm (tateZeroPoint (a := q2_mk.a') (b := q2_mk.b')) := by
    have hsm : u_q.val.val • tateZeroPoint (a := f_L (yOneTateA k M))
        (b := f_L (yOneTateB k M)) = q • tateZeroPoint :=
      nsmul_eq_of_modEq (addOrderOf_tateZeroPoint_yOneCurveOfAlgHom h4 hMk f_L) hmod_u
    rw [hsm]
    have haux : ∀ (V : WeierstrassCurve L) (e : V = W_E⁄L)
        (h1 : C_diam • V = tateNormalForm q2_mk.a' q2_mk.b'),
        (Point.addEquivVariableChange V C_diam).symm (q • pointCast e.symm P_L) =
          pointCast h1.symm (tateZeroPoint (a := q2_mk.a') (b := q2_mk.b')) := by
      rintro _ rfl _; exact hqP_L
    have hpt0 : pointCast hf_L_curve.symm P_L =
        tateZeroPoint (a := f_L (yOneTateA k M)) (b := f_L (yOneTateB k M)) :=
      pointCast_mapAlong_tateZeroPoint (algebraMap E L) hf_L_curve.symm
    simpa [hpt0] using haux (yOneCurveOfAlgHom f_L) hf_L_curve hCd'
  have hdt := yOneDiamond_tate h4 hMk f_L u_q C_diam hCd' hCu'
  refine ⟨C_diam, hCd, hqP_L, hq2_isog, ?_, ?_⟩
  · rw [← ha_diam]; exact hdt.1.symm
  · rw [← hb_diam]; exact hdt.2.symm

private theorem j₂_injective_aux {k E L : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [DecidableEq E] [DecidableEq L] [IsSepClosed L]
    {M q : ℕ} [NeZero M] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)]
    (hF : IsFunctionField k (Y1Field k M))
    (ι₁ : Y1Field k M →ₐ[k] E) (j₂ : Y1Ring k M →ₐ[k] E)
    {a b a' b' : E}
    (ha : ι₁ (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateA k M)) = a)
    (hb : ι₁ (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateB k M)) = b)
    (hj₂_a : j₂ (yOneTateA k M) = a') (hj₂_b : j₂ (yOneTateB k M) = b')
    [(tateNormalForm a b).IsElliptic] [(tateNormalForm a' b').IsElliptic]
    (ψ : Isogeny (tateNormalForm a b).toAffine (tateNormalForm a' b').toAffine)
    (hψ_deg : ψ.degree = q)
    (hψ_pt : (Hom.ofIsogeny ψ).pointMap (tateZeroPoint (a := a) (b := b)) =
      tateZeroPoint (a := a') (b := b'))
    (hordP_E : addOrderOf (tateZeroPoint (a := a) (b := b)) = M)
    {Q'_L : ((tateNormalForm a' b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (ψ.map (algebraMap E L)).dual.ker) :
    Function.Injective j₂ := by
  let A := Y1Ring k M
  let F := Y1Field k M
  let W_E := tateNormalForm a b
  let W'_E := tateNormalForm a' b'
  let ψ_L := ψ.map (algebraMap E L)
  let P_L : (W_E⁄L).toAffine.Point :=
    (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective
  have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
  let u_q := ZMod.unitOfCoprime q hcop
  have hordP'_L : addOrderOf ((Hom.ofIsogeny ψ_L).pointMap P_L) = M :=
    ordP'_map_eq (L := L) ψ hcop hψ_deg hordP_E
  let Φ'_L := AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W'_E⁄L).toAffine Q'_L)
  have hcard_Φ'_L : Nat.card Φ'_L = q := by
    rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ'_L]
  have : Finite Φ'_L := Nat.finite_of_card_ne_zero (by rw [hcard_Φ'_L]; exact hq.ne_zero)
  let f_E : A →ₐ[k] E := ι₁.comp (IsScalarTower.toAlgHom k A F)
  let q2 : VeluTateQuotient (W'_E⁄L) ((Hom.ofIsogeny ψ_L).pointMap P_L) Φ'_L :=
    mkVeluTateQuotient (W'_E⁄L) h4 hordP'_L Φ'_L (by rw [hcard_Φ'_L]; exact hcop)
  obtain ⟨-, -, -, -, hq2_a, hq2_b⟩ :=
    q2_eq_diamond_aux (L := L) h4 hq hqM hMk hqk f_E ha hb rfl rfl ψ hψ_deg hordP_E hordQ'_L q2
      hgenQ'_L
  have hW'_E_L : W'_E⁄L = tateNormalForm (algebraMap E L a') (algebraMap E L b') := by
    change (tateNormalForm a' b').map (algebraMap E L) = _; rw [map_tateNormalForm]
  have : (tateNormalForm (algebraMap E L a') (algebraMap E L b')).IsElliptic := by
    rw [← hW'_E_L]; infer_instance
  have hψ_L_pt : (Hom.ofIsogeny ψ_L).pointMap P_L =
      pointCast hW'_E_L.symm (tateZeroPoint (a := algebraMap E L a') (b := algebraMap E L b')) := by
    dsimp only [ψ_L, P_L]
    rw [← Hom.ofIsogeny_map, Hom.pointMap_map, hψ_pt]
    exact tateZeroPoint_mapAlong_eq (algebraMap E L) rfl rfl
  by_contra hninj
  have halg_all := isAlgebraic_of_not_injective_of_isFunctionField hF j₂ hninj
  have ha'_alg : IsAlgebraic k (algebraMap E L a') :=
    ((hj₂_a ▸ halg_all (yOneTateA k M)).isIntegral.map (IsScalarTower.toAlgHom k E L)).isAlgebraic
  have hb'_alg : IsAlgebraic k (algebraMap E L b') :=
    ((hj₂_b ▸ halg_all (yOneTateB k M)).isIntegral.map (IsScalarTower.toAlgHom k E L)).isAlgebraic
  let Q'_tate : (tateNormalForm (algebraMap E L a') (algebraMap E L b')).toAffine.Point :=
    pointCast hW'_E_L Q'_L
  have hord_Qt : addOrderOf Q'_tate = q := by rw [addOrderOf_pointCast, hordQ'_L]
  have hQt_ne : Q'_tate ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hord_Qt; exact hq.ne_one hord_Qt.symm
  obtain ⟨x', y', hns', hQ'_some⟩ : ∃ x' y' hns', Q'_tate = Point.some x' y' hns' := by
    cases h : Q'_tate with
    | zero => exact (hQt_ne h).elim
    | some x' y' hns' => exact ⟨x', y', hns', rfl⟩
  have htors_Q' : q • Point.some x' y' hns' = 0 := by
    have hq0 : q • Q'_tate = 0 :=
      (congrArg (· • Q'_tate) hord_Qt).symm.trans (addOrderOf_nsmul_eq_zero Q'_tate)
    rwa [hQ'_some] at hq0
  obtain ⟨hx'_alg, hy'_alg⟩ :=
    isAlgebraic_coords_of_torsion ha'_alg hb'_alg hq.ne_zero hns' htors_Q'
  let S₁ : Set L := {algebraMap E L a', algebraMap E L b', x', y'}
  let K₁ : IntermediateField k L := IntermediateField.adjoin k S₁
  have hK₁_alg : Algebra.IsAlgebraic k K₁ :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact ha'_alg.isIntegral
      · exact hb'_alg.isIntegral
      · exact hx'_alg.isIntegral
      · exact hy'_alg.isIntegral)
  let a₁ : K₁ := ⟨algebraMap E L a', IntermediateField.subset_adjoin k S₁ (Set.mem_insert _ _)⟩
  let b₁ : K₁ := ⟨algebraMap E L b', IntermediateField.subset_adjoin k S₁
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  let x₁ : K₁ := ⟨x', IntermediateField.subset_adjoin k S₁
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩
  let y₁ : K₁ := ⟨y', IntermediateField.subset_adjoin k S₁
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))⟩
  let W₁ : WeierstrassCurve K₁ := tateNormalForm a₁ b₁
  have hW₁_map : W₁.map (algebraMap K₁ L) = W'_E⁄L := by
    rw [map_tateNormalForm, hW'_E_L]; rfl
  have : W₁.IsElliptic := by
    have hΔ : IsUnit (algebraMap K₁ L W₁.Δ) := by
      rw [← map_Δ, hW₁_map]; exact (W'_E⁄L).isUnit_Δ
    exact ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hΔ.ne_zero (by rw [h0, map_zero])⟩
  have hns₁ : W₁.toAffine.Nonsingular x₁ y₁ := by
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    have heq := (Affine.equation_iff ..).mp hns'.1
    simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
      tateNormalForm_a₆] at heq
    apply (algebraMap K₁ L).injective
    simp only [W₁, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
      tateNormalForm_a₆, map_add, map_mul, map_pow, map_zero]
    exact heq
  let Q₁ : W₁.toAffine.Point := Point.some x₁ y₁ hns₁
  have hQ₁_map : Q₁.mapAlong (algebraMap K₁ L) (algebraMap K₁ L).injective =
      pointCast hW₁_map.symm Q'_L := by
    apply (pointCast (hW₁_map.trans hW'_E_L)).injective
    have hRHS : pointCast (hW₁_map.trans hW'_E_L) (pointCast hW₁_map.symm Q'_L) =
        Point.some x' y' hns' := by
      rw [pointCast_trans]
      exact hQ'_some
    rw [hRHS]
    dsimp only [Q₁]
    rw [Point.mapAlong_some, pointCast_some]
    rfl
  have hordQ₁ : addOrderOf Q₁ = q := by
    have h1 := addOrderOf_injective (pointMapAlongAddHom W₁ (algebraMap K₁ L))
      (pointMapAlongAddHom_injective W₁ (algebraMap K₁ L)) Q₁
    rw [pointMapAlongAddHom_apply] at h1
    rw [← h1, hQ₁_map, addOrderOf_pointCast, hordQ'_L]
  have hP₁_map : (tateZeroPoint (a := a₁) (b := b₁)).mapAlong (algebraMap K₁ L)
      (algebraMap K₁ L).injective = pointCast hW₁_map.symm ((Hom.ofIsogeny ψ_L).pointMap P_L) := by
    rw [hψ_L_pt, pointCast_trans]
    exact tateZeroPoint_mapAlong_eq (algebraMap K₁ L) (a' := algebraMap E L a')
      (b' := algebraMap E L b') rfl rfl
  have hordP₁ : addOrderOf (tateZeroPoint (a := a₁) (b := b₁)) = M := by
    have h1 := addOrderOf_injective (pointMapAlongAddHom W₁ (algebraMap K₁ L))
      (pointMapAlongAddHom_injective W₁ (algebraMap K₁ L)) (tateZeroPoint (a := a₁) (b := b₁))
    rw [pointMapAlongAddHom_apply] at h1
    exact h1.symm.trans ((congrArg addOrderOf hP₁_map).trans
      ((AddEquiv.addOrderOf_eq (pointCast hW₁_map.symm) _).trans hordP'_L))
  let Φ₁ : AddSubgroup (W₁⁄K₁).toAffine.Point :=
    AddSubgroup.zmultiples (Point.equivBaseChangeSelf W₁.toAffine Q₁)
  have hcard_Φ₁ : Nat.card Φ₁ = q := by
    rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ₁]
  have : Finite Φ₁ := Nat.finite_of_card_ne_zero (by rw [hcard_Φ₁]; exact hq.ne_zero)
  let q₁ : VeluTateQuotient W₁ (tateZeroPoint (a := a₁) (b := b₁)) Φ₁ :=
    mkVeluTateQuotient W₁ h4 hordP₁ Φ₁ (by rw [hcard_Φ₁]; exact hcop)
  have hq2_eq_q1 : q2.a' = algebraMap K₁ L q₁.a' ∧ q2.b' = algebraMap K₁ L q₁.b' := by
    have haux : ∀ (V : WeierstrassCurve L) [V.IsElliptic] (e : W₁.map (algebraMap K₁ L) = V)
        (PV : V.toAffine.Point)
        (_hPV : (tateZeroPoint (a := a₁) (b := b₁)).mapAlong (algebraMap K₁ L)
          (algebraMap K₁ L).injective = pointCast e.symm PV)
        (ΦV : AddSubgroup (V⁄L).toAffine.Point) [Finite ΦV]
        (_hΦV : mapSubgroup W₁ (algebraMap K₁ L) Φ₁ =
          ΦV.map (AddEquiv.cast (M := fun U : WeierstrassCurve L ↦ (U⁄L).toAffine.Point)
            e.symm).toAddMonoidHom)
        (qV : VeluTateQuotient V PV ΦV),
        qV.a' = algebraMap K₁ L q₁.a' ∧ qV.b' = algebraMap K₁ L q₁.b' := by
      rintro V _ rfl PV hPV ΦV _ hΦV qV
      have hPV' : (tateZeroPoint (a := a₁) (b := b₁)).mapAlong (algebraMap K₁ L)
          (algebraMap K₁ L).injective = PV := by simpa [pointCast_refl] using hPV
      have hΦV' : mapSubgroup W₁ (algebraMap K₁ L) Φ₁ = ΦV := by
        ext z; simpa using SetLike.ext_iff.mp hΦV z
      subst hPV' hΦV'
      have hu := veluTate_unique (q₁.map (algebraMap K₁ L)) qV
      rw [VeluTateQuotient.map_a', VeluTateQuotient.map_b'] at hu
      exact ⟨hu.2.1.symm, hu.2.2.symm⟩
    refine haux (W'_E⁄L) hW₁_map ((Hom.ofIsogeny ψ_L).pointMap P_L) hP₁_map Φ'_L ?_ q2
    rw [mapSubgroup_zmultiples, hQ₁_map, equivBaseChangeSelf_pointCast_symm hW₁_map Q'_L,
      addSubgroup_map_zmultiples]
    rfl
  have hq2a_alg : IsAlgebraic k q2.a' := by
    rw [hq2_eq_q1.1]; exact ((hK₁_alg.isAlgebraic q₁.a').isIntegral.map K₁.val).isAlgebraic
  have hq2b_alg : IsAlgebraic k q2.b' := by
    rw [hq2_eq_q1.2]; exact ((hK₁_alg.isAlgebraic q₁.b').isIntegral.map K₁.val).isAlgebraic
  let f_L : A →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp f_E
  let g_diam : A →ₐ[k] L := f_L.comp (yOneDiamondCoordAlgAut k M h4 u_q).toAlgHom
  have hg_all : ∀ a : A, IsAlgebraic k (g_diam a) :=
    y1Ring_isAlgebraic_of_tate hMk g_diam
      (by
        have h1 : g_diam (yOneTateA k M) = q2.a' := hq2_a.symm
        exact h1 ▸ hq2a_alg)
      (by
        have h1 : g_diam (yOneTateB k M) = q2.b' := hq2_b.symm
        exact h1 ▸ hq2b_alg)
  obtain ⟨t, ht_trans⟩ := hF.exists_transcendental
  obtain ⟨num, den, -, rfl⟩ := IsFractionRing.div_surjective (A := A) t
  have hmem_alg : ∀ x : A, IsAlgebraic k (algebraMap A F x) := fun x ↦ by
    have h1 := hg_all ((yOneDiamondCoordAlgAut k M h4 u_q).symm x)
    have h2 : g_diam ((yOneDiamondCoordAlgAut k M h4 u_q).symm x) =
        (IsScalarTower.toAlgHom k E L) (ι₁ (algebraMap A F x)) := by
      simp [g_diam, f_L, f_E]
    rw [h2] at h1
    exact (isAlgebraic_algHom_iff ((IsScalarTower.toAlgHom k E L).comp ι₁)
      ((algebraMap E L).injective.comp ι₁.injective)).mp h1
  let K₂ : IntermediateField k F :=
    IntermediateField.adjoin k ({algebraMap A F num, algebraMap A F den} : Set F)
  have hK₂ : Algebra.IsAlgebraic k K₂ := IntermediateField.isAlgebraic_adjoin (by
    rintro z (rfl | rfl)
    · exact (hmem_alg num).isIntegral
    · exact (hmem_alg den).isIntegral)
  have hmem_div : algebraMap A F num / algebraMap A F den ∈ K₂ :=
    div_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
      (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  exact ht_trans (((hK₂.isAlgebraic ⟨_, hmem_div⟩).isIntegral.map K₂.val).isAlgebraic)

private theorem dual_ker_galois_stable_aux {E L : Type*} [Field E] [Field L] [Algebra E L]
    [DecidableEq L] [IsSepClosed L]
    {W W' : WeierstrassCurve E} [W.IsElliptic] [W'.IsElliptic]
    (ψ : Isogeny W.toAffine W'.toAffine) {q : ℕ} (hqL : (q : L) ≠ 0) (hdeg : ψ.degree = q)
    {Q'_L : (W'⁄L).toAffine.Point}
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (ψ.map (algebraMap E L)).dual.ker)
    (τ : L ≃ₐ[E] L) :
    Multiplicative.toAdd (W'.pointGaloisAction τ) Q'_L ∈ AddSubgroup.zmultiples Q'_L := by
  classical
  let ψ_L := ψ.map (algebraMap E L)
  have hdeg_L : ψ_L.degree = q := isogeny_map_degree_eq (L := L) ψ hdeg
  have : Algebra.IsSeparable ψ_L.dual.fieldPullback.fieldRange
      (W'.toAffine.map (algebraMap E L)).FunctionField :=
    ψ_L.isSeparable_dual_of_degree_ne_zero (by rw [hdeg_L]; exact hqL)
  have hzero : (Hom.ofIsogeny ψ_L.dual).pointMap Q'_L = 0 :=
    (Hom.pointMap_ofIsogeny_eq_toPointHom ψ_L.dual Q'_L).trans
      ((mem_ker_iff_toPointHom_eq_zero ψ_L.dual _).mp
        (hgenQ'_L ▸ AddSubgroup.mem_zmultiples _))
  have hτ_comp : (τ : L →+* L).comp (algebraMap E L) = algebraMap E L := by
    ext e; exact τ.commutes e
  have htr := pointMap_map_comp_eq (Hom.ofIsogeny ψ.dual) hτ_comp Q'_L
  have hzero' : ((Hom.ofIsogeny ψ.dual).map (algebraMap E L)).pointMap Q'_L = 0 := by
    rw [Hom.ofIsogeny_map, Isogeny.dual_map]; exact hzero
  rw [hzero', Point.mapAlong_zero, map_zero] at htr
  have hpt_eq : pointCast (by rw [WeierstrassCurve.map_map, hτ_comp] :
        (W'.map (algebraMap E L)).map (τ : L →+* L) = W'.map (algebraMap E L))
      (Q'_L.mapAlong (τ : L →+* L) (τ : L →+* L).injective) =
      Multiplicative.toAdd (W'.pointGaloisAction τ) Q'_L := by
    rw [pointGaloisAction_apply, Point.map_eq_cast_mapAlong]; rfl
  rw [hpt_eq, Hom.ofIsogeny_map, Isogeny.dual_map] at htr
  have hmem_ker : Point.equivBaseChangeSelf (W'⁄L).toAffine
      (Multiplicative.toAdd (W'.pointGaloisAction τ) Q'_L) ∈ ψ_L.dual.ker :=
    (mem_ker_iff_toPointHom_eq_zero ψ_L.dual _).mpr
      ((Hom.pointMap_ofIsogeny_eq_toPointHom ψ_L.dual _).symm.trans htr.symm)
  rw [← hgenQ'_L] at hmem_ker
  obtain ⟨n, hn⟩ := hmem_ker
  dsimp only at hn
  refine ⟨n, ?_⟩
  apply (Point.equivBaseChangeSelf (W'⁄L).toAffine).injective
  rw [map_zsmul, hn]

private theorem dualLift_alpha_galois_aux {k E L : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [DecidableEq E] [DecidableEq L] [IsSepClosed L]
    {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hMk : IsUnit (M : k))
    (hqk : IsUnit (q : k))
    {W : WeierstrassCurve E} [W.IsElliptic] {a' b' : E} [(tateNormalForm a' b').IsElliptic]
    (ψ : Isogeny W.toAffine (tateNormalForm a' b').toAffine)
    (hψ_deg : ψ.degree = q)
    (hord' : addOrderOf (tateZeroPoint (a := a') (b := b')) = M)
    (j₂ : Y1Ring k M →ₐ[k] E) (hj₂_a : j₂ (yOneTateA k M) = a') (hj₂_b : j₂ (yOneTateB k M) = b')
    {Q'_L : ((tateNormalForm a' b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (ψ.map (algebraMap E L)).dual.ker)
    {α : yOneSimCoordRing k M q →ₐ[k] L}
    (hα_W : yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) =
      tateNormalForm (algebraMap E L a') (algebraMap E L b'))
    (hα_Q : pointCast hα_W (yOneSimPointOfAlgHom hMk α) =
      pointCast (by change (tateNormalForm a' b').map _ = _; rw [map_tateNormalForm]) Q'_L)
    (hα_forget : α.comp (yOneSimForgetCoordHom k M q) =
      (IsScalarTower.toAlgHom k E L).comp j₂)
    (τ : L ≃ₐ[E] L) :
    ∃ c_τ : (ZMod q)ˣ,
      (τ.restrictScalars k).toAlgHom.comp α =
        α.comp (yOneSimDeckCoordAut k M q h4 hqk c_τ).toAlgHom := by
  let W'_E := tateNormalForm a' b'
  have hW'_E_L : W'_E⁄L = tateNormalForm (algebraMap E L a') (algebraMap E L b') := by
    change (tateNormalForm a' b').map (algebraMap E L) = _; rw [map_tateNormalForm]
  have hqL : (q : L) ≠ 0 := (by simpa [map_natCast] using hqk.map (algebraMap k L) :
    IsUnit (q : L)).ne_zero
  have hτ_ker : Multiplicative.toAdd (W'_E.pointGaloisAction τ) Q'_L ∈
      AddSubgroup.zmultiples Q'_L :=
    dual_ker_galois_stable_aux (E := E) (L := L) ψ hqL hψ_deg hgenQ'_L τ
  have hτ_ord : addOrderOf (Multiplicative.toAdd (W'_E.pointGaloisAction τ) Q'_L) = q := by
    rw [AddEquiv.addOrderOf_eq, hordQ'_L]
  obtain ⟨c_τ, hc_τ⟩ := exists_unit_zmod_smul_eq hq hordQ'_L hτ_ord hτ_ker
  have : (tateNormalForm (algebraMap E L a') (algebraMap E L b')).IsElliptic := by
    rw [← hW'_E_L]; infer_instance
  let Q'_tate : (tateNormalForm (algebraMap E L a') (algebraMap E L b')).toAffine.Point :=
    pointCast hW'_E_L Q'_L
  have hord'_L : addOrderOf (tateZeroPoint (a := algebraMap E L a')
      (b := algebraMap E L b')) = M :=
    addOrderOf_tateZeroPoint_map (algebraMap E L) hord'
  have hord_cQt : addOrderOf (c_τ.val.val • Q'_tate) = q := by
    rw [← map_nsmul, hc_τ, addOrderOf_pointCast, hτ_ord]
  have huniq_c :=
    existsUnique_yOneSimAlgHom_of_tate (k := k) (K := L) h4 hMk hqk hord'_L hord_cQt
  refine ⟨c_τ, huniq_c.unique ?_ ?_⟩
  · have hW1 : yOneCurveOfAlgHom (((τ.restrictScalars k).toAlgHom.comp α).comp
        (yOneSimForgetCoordHom k M q)) =
        tateNormalForm (algebraMap E L a') (algebraMap E L b') := by
      rw [AlgHom.comp_assoc, hα_forget]
      change tateNormalForm (τ (algebraMap E L (j₂ (yOneTateA k M))))
        (τ (algebraMap E L (j₂ (yOneTateB k M)))) = _
      rw [τ.commutes, τ.commutes, hj₂_a, hj₂_b]
    refine ⟨hW1, ?_⟩
    have hcomp' := yOneSimPointOfAlgHom_mapAlong h4 hMk α (τ.restrictScalars k).toAlgHom
    have h1 : pointCast hW'_E_L (Multiplicative.toAdd (W'_E.pointGaloisAction τ) Q'_L) =
        c_τ.val.val • Q'_tate := by
      rw [← hc_τ, map_nsmul]
    rw [← h1, pointGaloisAction_apply, Point.map_eq_cast_mapAlong,
      cast_point_eq_pointCast (W'_E.map_baseChange τ.toAlgHom), pointCast_trans]
    have hQ_back : Q'_L = pointCast (hα_W.trans hW'_E_L.symm) (yOneSimPointOfAlgHom hMk α) := by
      rw [← pointCast_trans hα_W hW'_E_L.symm, hα_Q, pointCast_trans, pointCast_refl]
    rw [hQ_back, pointCast_mapAlong, pointCast_trans,
      pointMapAlong_congr (τ.toAlgHom : L →+* L) (τ.restrictScalars k).toAlgHom.toRingHom rfl,
      pointCast_trans, hcomp', pointCast_trans]
  · have hdeck_fg : (yOneSimDeckCoordAut k M q h4 hqk c_τ).toAlgHom.comp
        (yOneSimForgetCoordHom k M q) = yOneSimForgetCoordHom k M q :=
      AlgHom.ext fun a ↦ yOneSimDeckCoordAut_forget k M q h4 hqk c_τ a
    have hW2 : yOneCurveOfAlgHom
        ((α.comp (yOneSimDeckCoordAut k M q h4 hqk c_τ).toAlgHom).comp
          (yOneSimForgetCoordHom k M q)) =
        tateNormalForm (algebraMap E L a') (algebraMap E L b') := by
      rw [AlgHom.comp_assoc, hdeck_fg]; exact hα_W
    refine ⟨hW2, ?_⟩
    have hdeck := yOneSimPointOfAlgHom_comp_deck h4 hMk hqk α c_τ
    have hWdeck : yOneCurveOfAlgHom
          ((α.comp (yOneSimDeckCoordAut k M q h4 hqk c_τ).toAlgHom).comp
            (yOneSimForgetCoordHom k M q)) =
        yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) := by
      rw [AlgHom.comp_assoc, hdeck_fg]
    rw [← pointCast_trans hWdeck hα_W, hdeck, map_nsmul, hα_Q]

private theorem veluTate_pushforward_eq_q2_aux {E K L : Type*} [Field E] [Field K] [Field L]
    [Algebra E K] [Algebra E L] [DecidableEq E] [DecidableEq K] [DecidableEq L]
    {q : ℕ} (hq : q.Prime)
    {a b a' b' : E}
    [(tateNormalForm a b).IsElliptic] [(tateNormalForm a' b').IsElliptic]
    (ψ : Isogeny (tateNormalForm a b).toAffine (tateNormalForm a' b').toAffine)
    (hψ_pt : (Hom.ofIsogeny ψ).pointMap (tateZeroPoint (a := a) (b := b)) =
      tateZeroPoint (a := a') (b := b'))
    {Q_sim : ((tateNormalForm a b)⁄K).toAffine.Point}
    (hordQ_sim : addOrderOf Q_sim = q)
    (C_K : VariableChange K)
    (hCK :
      let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
          ((tateNormalForm a b)⁄K).toAffine Q_sim)) :=
        Nat.finite_of_card_ne_zero (by
          rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
      C_K • veluCurve ((tateNormalForm a b)⁄K).toAffine
        (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q_sim)) =
      (tateNormalForm a' b')⁄K)
    (hψ_mapK :
      let : Finite (AddSubgroup.zmultiples (Point.equivBaseChangeSelf
          ((tateNormalForm a b)⁄K).toAffine Q_sim)) :=
        Nat.finite_of_card_ne_zero (by
          rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]; exact hq.ne_zero)
      ψ.map (algebraMap E K) =
      (variableChangeIsogeny C_K hCK).comp
        (veluIsogeny ((tateNormalForm a b)⁄K).toAffine
          (AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q_sim))))
    {Q'_L : ((tateNormalForm a' b')⁄L).toAffine.Point}
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine Q'_L))]
    (q2 : VeluTateQuotient ((tateNormalForm a' b')⁄L)
      ((Hom.ofIsogeny (ψ.map (algebraMap E L))).pointMap
        ((tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective))
      (AddSubgroup.zmultiples
        (Point.equivBaseChangeSelf ((tateNormalForm a' b')⁄L).toAffine Q'_L)))
    (αf : K →+* L)
    (hW_map : ((tateNormalForm a b)⁄K).map αf = (tateNormalForm a' b')⁄L)
    (hQ_sim_αf : Q_sim.mapAlong αf αf.injective = pointCast hW_map.symm Q'_L) :
    let _ := q2.isElliptic
    ∃ (hW'_map : ((tateNormalForm a' b')⁄K).map αf = tateNormalForm q2.a' q2.b'),
      αf (algebraMap E K a') = q2.a' ∧
      αf (algebraMap E K b') = q2.b' ∧
      (variableChangeIsogeny 1 (by
          rw [one_smul]; exact (hW'_map :
            ((tateNormalForm a' b').toAffine.map (algebraMap E K)).map αf =
              (tateNormalForm q2.a' q2.b').toAffine))).comp
        ((ψ.map (algebraMap E K)).map αf) =
      q2.isogeny.comp (variableChangeIsogeny 1 (by
        rw [one_smul]; exact (hW_map :
          ((tateNormalForm a b).toAffine.map (algebraMap E K)).map αf =
            ((tateNormalForm a' b')⁄L).toAffine))) := by
  let W_E := tateNormalForm a b
  let W'_E := tateNormalForm a' b'
  let ψ_L := ψ.map (algebraMap E L)
  let P_L : (W_E⁄L).toAffine.Point :=
    (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E L) (algebraMap E L).injective
  let Φ'_L := AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W'_E⁄L).toAffine Q'_L)
  let Φ_sim : AddSubgroup ((W_E⁄K)⁄K).toAffine.Point :=
    AddSubgroup.zmultiples (Point.equivBaseChangeSelf (W_E⁄K).toAffine Q_sim)
  have hcard_Φ_sim : Nat.card Φ_sim = q := by
    rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ_sim]
  have : Finite Φ_sim := Nat.finite_of_card_ne_zero (by rw [hcard_Φ_sim]; exact hq.ne_zero)
  have hW_E_K : W_E⁄K = tateNormalForm (algebraMap E K a) (algebraMap E K b) := by
    change (tateNormalForm a b).map (algebraMap E K) = _; rw [map_tateNormalForm]
  have : (tateNormalForm (algebraMap E K a) (algebraMap E K b)).IsElliptic := by
    rw [← hW_E_K]; infer_instance
  have hW'_E_L : W'_E⁄L = tateNormalForm (algebraMap E L a') (algebraMap E L b') := by
    change (tateNormalForm a' b').map (algebraMap E L) = _; rw [map_tateNormalForm]
  have : (tateNormalForm (algebraMap E L a') (algebraMap E L b')).IsElliptic := by
    rw [← hW'_E_L]; infer_instance
  have hW'_E_K : W'_E⁄K = tateNormalForm (algebraMap E K a') (algebraMap E K b') := by
    change (tateNormalForm a' b').map (algebraMap E K) = _; rw [map_tateNormalForm]
  have hEll'_K : (tateNormalForm (algebraMap E K a') (algebraMap E K b')).IsElliptic := by
    rw [← hW'_E_K]; infer_instance
  let P_K : (W_E⁄K).toAffine.Point :=
    (tateZeroPoint (a := a) (b := b)).mapAlong (algebraMap E K) (algebraMap E K).injective
  have hCK_tate : C_K • veluCurve (W_E⁄K).toAffine Φ_sim =
      tateNormalForm (algebraMap E K a') (algebraMap E K b') := hCK.trans hW'_E_K
  let ψK_tate : Isogeny (W_E⁄K).toAffine
      (tateNormalForm (algebraMap E K a') (algebraMap E K b')).toAffine :=
    (variableChangeIsogeny C_K hCK_tate).comp (veluIsogeny (W_E⁄K).toAffine Φ_sim)
  have hψK_rel : ψK_tate =
      (variableChangeIsogeny 1 (by rw [one_smul]; exact hW'_E_K)).comp
        (ψ.map (algebraMap E K)) := by
    have hstep : ψK_tate =
        (variableChangeIsogeny 1 (by rw [one_smul]; exact hW'_E_K)).comp
          ((variableChangeIsogeny C_K hCK).comp (veluIsogeny (W_E⁄K).toAffine Φ_sim)) := by
      dsimp only [ψK_tate]
      rw [← Isogeny.comp_assoc, variableChangeIsogeny_comp]
      congr 1
      exact (variableChangeIsogeny_inj _ _ _ _).mpr (_root_.one_mul C_K).symm
    exact hstep.trans (congrArg _ hψ_mapK.symm)
  let qK : VeluTateQuotient (W_E⁄K) P_K Φ_sim :=
    { a' := algebraMap E K a'
      b' := algebraMap E K b'
      isElliptic := hEll'_K
      change := C_K
      change_smul := hCK_tate
      isogeny := ψK_tate
      isogeny_eq := rfl
      degree_eq := by
        rw [degree_comp, degree_variableChangeIsogeny, _root_.one_mul, degree_veluIsogeny]
      ker_eq := (isSeparable_and_ker_variableChangeIsogeny_comp_velu Φ_sim C_K hCK_tate).2
      isSeparable := (isSeparable_and_ker_variableChangeIsogeny_comp_velu Φ_sim C_K hCK_tate).1
      pointMap_eq := by
        have hvc1 : (1 : VariableChange K) • (W'_E⁄K) =
            tateNormalForm (algebraMap E K a') (algebraMap E K b') := by
          rw [one_smul]; exact hW'_E_K
        have hψK_rel' : ψK_tate =
            (variableChangeIsogeny 1 hvc1).comp (ψ.map (algebraMap E K)) := hψK_rel
        have hcomp_pt : (Hom.ofIsogeny ψK_tate).pointMap P_K =
            (Hom.ofIsogeny (variableChangeIsogeny 1 hvc1)).pointMap
              ((Hom.ofIsogeny (ψ.map (algebraMap E K))).pointMap P_K) := by
          rw [hψK_rel']
          exact pointMap_comp_isogeny (variableChangeIsogeny 1 hvc1) (ψ.map (algebraMap E K)) P_K
        have h1 := pointMap_variableChangeIsogeny 1 hvc1
          ((tateZeroPoint (a := a') (b := b')).mapAlong (algebraMap E K) (algebraMap E K).injective)
        rw [hcomp_pt, ← Hom.ofIsogeny_map, Hom.pointMap_map, hψ_pt]
        exact h1.trans (by
          rw [Point.coe_addEquivVariableChange_symm]
          have htz : (tateZeroPoint (a := a') (b := b')).mapAlong (algebraMap E K)
              (algebraMap E K).injective =
              pointCast hW'_E_K.symm (tateZeroPoint (a := algebraMap E K a')
                (b := algebraMap E K b')) :=
            tateZeroPoint_mapAlong_eq (a := a') (b := b') (algebraMap E K) rfl rfl
          rw [htz, tateZeroPoint_eq, pointCast_some, Point.equivVariableChange_symm_some,
            pointCast_some]
          simp only [Point.some.injEq]
          rw [inv_one]
          simp [VariableChange.one_def]) }
  have hψ_L_pt : (Hom.ofIsogeny ψ_L).pointMap P_L =
      pointCast hW'_E_L.symm (tateZeroPoint (a := algebraMap E L a')
        (b := algebraMap E L b')) := by
    dsimp only [ψ_L, P_L]
    rw [← Hom.ofIsogeny_map, Hom.pointMap_map, hψ_pt]
    exact tateZeroPoint_mapAlong_eq (algebraMap E L) rfl rfl
  have hΦ_eq : mapSubgroup (W_E⁄K) αf Φ_sim =
      Φ'_L.map (AddEquiv.cast (M := fun U : WeierstrassCurve L ↦ (U⁄L).toAffine.Point)
        hW_map.symm).toAddMonoidHom := by
    rw [mapSubgroup_zmultiples, hQ_sim_αf, equivBaseChangeSelf_pointCast_symm hW_map Q'_L,
      addSubgroup_map_zmultiples]
    rfl
  have hqK_eq_q2 :
      C_K.map αf = q2.change ∧ αf (algebraMap E K a') = q2.a' ∧ αf (algebraMap E K b') = q2.b' := by
    have haux : ∀ (V : WeierstrassCurve L) [V.IsElliptic] (e : (W_E⁄K).map αf = V)
        (PV : V.toAffine.Point)
        (_hPV : P_K.mapAlong αf αf.injective = pointCast e.symm PV)
        (ΦV : AddSubgroup (V⁄L).toAffine.Point) [Finite ΦV]
        (_hΦV : mapSubgroup (W_E⁄K) αf Φ_sim =
          ΦV.map (AddEquiv.cast (M := fun U : WeierstrassCurve L ↦ (U⁄L).toAffine.Point)
            e.symm).toAddMonoidHom)
        (qV : VeluTateQuotient V PV ΦV),
        C_K.map αf = qV.change ∧ αf (algebraMap E K a') = qV.a' ∧
          αf (algebraMap E K b') = qV.b' := by
      rintro V _ rfl PV hPV ΦV _ hΦV qV
      have hPV' : P_K.mapAlong αf αf.injective = PV := by simpa [pointCast_refl] using hPV
      have hΦV' : mapSubgroup (W_E⁄K) αf Φ_sim = ΦV := by
        ext z; simpa using SetLike.ext_iff.mp hΦV z
      subst hPV' hΦV'
      simpa only [VeluTateQuotient.map_change, VeluTateQuotient.map_a', VeluTateQuotient.map_b']
        using veluTate_unique (qK.map αf) qV
    refine haux (W'_E⁄L) hW_map ((Hom.ofIsogeny ψ_L).pointMap P_L) ?_ Φ'_L hΦ_eq q2
    rw [hψ_L_pt, pointCast_trans]
    exact tateZeroPoint_mapAlong_mapAlong (algebraMap E K) αf (hW_map.trans hW'_E_L)
  have hW'_E_K_map : (W'_E⁄K).map αf = tateNormalForm q2.a' q2.b' := by
    rw [hW'_E_K]
    change (tateNormalForm (algebraMap E K a') (algebraMap E K b')).map αf = _
    rw [map_tateNormalForm, hqK_eq_q2.2.1, hqK_eq_q2.2.2]
  have hqK_a : (qK.map αf).a' = q2.a' := by rw [VeluTateQuotient.map_a']; exact hqK_eq_q2.2.1
  have hqK_b : (qK.map αf).b' = q2.b' := by rw [VeluTateQuotient.map_b']; exact hqK_eq_q2.2.2
  have hqK_C : (qK.map αf).change = q2.change := by
    rw [VeluTateQuotient.map_change]; exact hqK_eq_q2.1
  refine ⟨hW'_E_K_map, hqK_eq_q2.2.1, hqK_eq_q2.2.2, ?_⟩
  have h1 : (variableChangeIsogeny 1 (by rw [one_smul, hqK_a, hqK_b])).comp (qK.map αf).isogeny =
      (variableChangeIsogeny 1 (by
          rw [one_smul]; exact (hW'_E_K_map :
            ((tateNormalForm a' b').toAffine.map (algebraMap E K)).map αf =
              (tateNormalForm q2.a' q2.b').toAffine))).comp
        ((ψ.map (algebraMap E K)).map αf) := by
    have hmap_t := (qK.map αf).isogeny_eq
    have hvel := veluIsogeny_map (W_E⁄K) αf Φ_sim
    have hvc := variableChangeIsogeny_map C_K hCK αf
    have hV1 : (1 : VariableChange L) • (veluCurve (W_E⁄K).toAffine Φ_sim).map αf =
        veluCurve ((W_E⁄K).map αf).toAffine (mapSubgroup (W_E⁄K) αf Φ_sim) := by
      rw [one_smul]; exact veluCurve_map (W_E⁄K) αf Φ_sim
    have hsm1 : (1 * C_K.map αf) • (veluCurve (W_E⁄K).toAffine Φ_sim).map αf =
        tateNormalForm q2.a' q2.b' := by
      rw [_root_.one_mul, WeierstrassCurve.map_variableChange, hCK]; exact hW'_E_K_map
    have h3 : ((variableChangeIsogeny 1 (by rw [one_smul, hqK_a, hqK_b])).comp
          (variableChangeIsogeny (qK.map αf).change (qK.map αf).change_smul)).comp
            (variableChangeIsogeny 1 hV1) =
        variableChangeIsogeny (1 * C_K.map αf) hsm1 := by
      rw [variableChangeIsogeny_comp, variableChangeIsogeny_comp]
      exact (variableChangeIsogeny_inj _ _ _ _).mpr (by
        rw [VeluTateQuotient.map_change, _root_.one_mul, _root_.mul_one])
    have hLHS : (variableChangeIsogeny 1 (by rw [one_smul, hqK_a, hqK_b])).comp
          (qK.map αf).isogeny =
        (variableChangeIsogeny (1 * C_K.map αf) hsm1).comp
          ((veluIsogeny (W_E⁄K).toAffine Φ_sim).map αf) := by
      rw [hmap_t, ← hvel, ← Isogeny.comp_assoc, ← Isogeny.comp_assoc, h3]
    have hRHS : (variableChangeIsogeny 1 (by
            rw [one_smul]; exact (hW'_E_K_map :
              ((tateNormalForm a' b').toAffine.map (algebraMap E K)).map αf =
                (tateNormalForm q2.a' q2.b').toAffine))).comp
          ((ψ.map (algebraMap E K)).map αf) =
        (variableChangeIsogeny (1 * C_K.map αf) hsm1).comp
          ((veluIsogeny (W_E⁄K).toAffine Φ_sim).map αf) := by
      have hmp : (ψ.map (algebraMap E K)).map αf =
          ((variableChangeIsogeny C_K hCK).comp (veluIsogeny (W_E⁄K).toAffine Φ_sim)).map αf :=
        congrArg (Isogeny.map · αf) hψ_mapK
      have hmid : (variableChangeIsogeny 1 (by rw [one_smul]; exact hW'_E_K_map)).comp
            (((variableChangeIsogeny C_K hCK).comp
              (veluIsogeny (W_E⁄K).toAffine Φ_sim)).map αf) =
          (variableChangeIsogeny (1 * C_K.map αf) hsm1).comp
            ((veluIsogeny (W_E⁄K).toAffine Φ_sim).map αf) := by
        rw [Isogeny.comp_map, hvc, ← Isogeny.comp_assoc, variableChangeIsogeny_comp]
      exact (congrArg _ hmp).trans hmid
    exact hLHS.trans hRHS.symm
  rw [← h1]
  have haux : ∀ (V : WeierstrassCurve L) [V.IsElliptic] (e : (W_E⁄K).map αf = V)
      (ΦV : AddSubgroup (V⁄L).toAffine.Point) [Finite ΦV]
      (_hΦV : mapSubgroup (W_E⁄K) αf Φ_sim =
        ΦV.map (AddEquiv.cast (M := fun U : WeierstrassCurve L ↦ (U⁄L).toAffine.Point)
          e.symm).toAddMonoidHom)
      (aV bV : L) (CV : VariableChange L)
      (hCV : CV • veluCurve V.toAffine ΦV = tateNormalForm aV bV)
      (_heC : (qK.map αf).change = CV)
      (hea : (qK.map αf).a' = aV) (heb : (qK.map αf).b' = bV),
      (variableChangeIsogeny 1 (by rw [one_smul, hea, heb])).comp (qK.map αf).isogeny =
      ((variableChangeIsogeny CV hCV).comp (veluIsogeny V.toAffine ΦV)).comp
        (variableChangeIsogeny 1 (by rw [one_smul]; exact e)) := by
    rintro V _ rfl ΦV _ hΦV aV bV CV hCV heC hea heb
    have hΦV' : mapSubgroup (W_E⁄K) αf Φ_sim = ΦV := by
      ext z; simpa using SetLike.ext_iff.mp hΦV z
    subst hΦV' heC hea heb
    rw [(qK.map αf).isogeny_eq, variableChangeIsogeny_one, variableChangeIsogeny_one,
      Isogeny.id_comp, Isogeny.comp_id]
  have hfin := haux (W'_E⁄L) hW_map Φ'_L hΦ_eq q2.a' q2.b' q2.change
    q2.change_smul hqK_C hqK_a hqK_b
  exact hfin.trans (congrArg (fun φ : Isogeny ((tateNormalForm a' b')⁄L).toAffine
    (tateNormalForm q2.a' q2.b').toAffine ↦
      φ.comp (variableChangeIsogeny 1 (by rw [one_smul]; exact hW_map))) q2.isogeny_eq.symm)

/-! ### 3. Specializations to `yOneHeckeField k M q` -/

/-- Double Vélu–Tate quotient of `((tateNormalForm d.a' d.b')⁄L, ψ_L(P_L))` by `⟨Q'_L⟩`. -/
noncomputable def heckeDoubleQuotient {k L : Type} [Field k] [Field L]
    [DecidableEq L] {M q : ℕ} [NeZero M] [NeZero q] {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M}
    {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneHeckeField k M q h4 hqk) L]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L))] :
    VeluTateQuotient ((tateNormalForm d.a' d.b')⁄L)
      ((Hom.ofIsogeny (d.ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) L))).pointMap
        ((tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk)
          (b := heckeUnivB k M q h4 hMk hqk)).mapAlong
          (algebraMap (yOneHeckeField k M q h4 hqk) L)
          (algebraMap (yOneHeckeField k M q h4 hqk) L).injective))
      (AddSubgroup.zmultiples
        (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L)) := by
  have hcop : Nat.Coprime q M := hq.coprime_iff_not_dvd.mpr hqM
  have hcard : Nat.card (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L)) = q := by
    rw [Nat.card_zmultiples, AddEquiv.addOrderOf_eq, hordQ'_L]
  exact mkVeluTateQuotient ((tateNormalForm d.a' d.b')⁄L) h4
    (ordP'_map_eq (L := L) d.ψ hcop d.ψ_deg d.hordP_E) _ (by rw [hcard]; exact hcop)

/-- The target Tate normal form curve in `heckeDoubleQuotient` is elliptic. -/
instance isElliptic_heckeDoubleQuotient {k L : Type} [Field k] [Field L]
    [DecidableEq L] {M q : ℕ} [NeZero M] [NeZero q] {h4 : 4 ≤ M} {hq : q.Prime} {hqM : ¬ q ∣ M}
    {hMk : IsUnit (M : k)} {hqk : IsUnit (q : k)}
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneHeckeField k M q h4 hqk) L]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L))] :
    (tateNormalForm (heckeDoubleQuotient (L := L) d hordQ'_L).a'
      (heckeDoubleQuotient (L := L) d hordQ'_L).b').IsElliptic :=
  (heckeDoubleQuotient (L := L) d hordQ'_L).isElliptic

/-- Identify the double-quotient Tate parameters `(q2.a', q2.b')` over a separably closed field `L`
with the `(ZMod M)ˣ`-diamond image of `(a_E, b_E)` at `u_q = ZMod.unitOfCoprime q hcop`. -/
theorem q2_eq_diamond_of_dual_ker {k L : Type} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneHeckeField k M q h4 hqk) L]
    [IsScalarTower k (yOneHeckeField k M q h4 hqk) L]
    [IsSepClosed L]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L))]
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (d.ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) L)).dual.ker) :
    let E := yOneHeckeField k M q h4 hqk
    let W_E := heckeUnivCurve k M q h4 hMk hqk
    let ψ_L := d.ψ.map (algebraMap E L)
    let P_L : (W_E⁄L).toAffine.Point :=
      (tateZeroPoint (a := heckeUnivA k M q h4 hMk hqk)
        (b := heckeUnivB k M q h4 hMk hqk)).mapAlong (algebraMap E L) (algebraMap E L).injective
    let q2 := heckeDoubleQuotient (L := L) d hordQ'_L
    let u_q := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)
    ∃ (C_diam : VariableChange L) (hCd : C_diam • (W_E⁄L) = tateNormalForm q2.a' q2.b'),
      (Point.addEquivVariableChange (W_E⁄L) C_diam).symm (q • P_L) =
        pointCast hCd.symm (tateZeroPoint (a := q2.a') (b := q2.b')) ∧
      q2.isogeny = (variableChangeIsogeny C_diam hCd).comp ψ_L.dual ∧
      q2.a' = algebraMap E L (heckeFirstMap k M q h4 hMk hqk
        (yOneDiamondAlgAut k M h4 u_q
          (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateA k M)))) ∧
      q2.b' = algebraMap E L (heckeFirstMap k M q h4 hMk hqk
        (yOneDiamondAlgAut k M h4 u_q
          (algebraMap (Y1Ring k M) (Y1Field k M) (yOneTateB k M)))) :=
  q2_eq_diamond_aux (E := yOneHeckeField k M q h4 hqk) (L := L)
    (a := heckeUnivA k M q h4 hMk hqk) (b := heckeUnivB k M q h4 hMk hqk) h4 hq hqM hMk hqk
    ((heckeFirstMap k M q h4 hMk hqk).comp (IsScalarTower.toAlgHom k (Y1Ring k M) (Y1Field k M)))
    (heckeUnivA_eq k M q h4 hMk hqk).symm (heckeUnivB_eq k M q h4 hMk hqk).symm
    (congrArg (heckeFirstMap k M q h4 hMk hqk)
      (yOneDiamondAlgAut_algebraMap k M h4 _ (yOneTateA k M)).symm)
    (congrArg (heckeFirstMap k M q h4 hMk hqk)
      (yOneDiamondAlgAut_algebraMap k M h4 _ (yOneTateB k M)).symm)
    d.ψ d.ψ_deg d.hordP_E hordQ'_L (heckeDoubleQuotient (L := L) d hordQ'_L) hgenQ'_L

/-- Injectivity of the classifying ring homomorphism `d.j₂ : Y1Ring k M →ₐ[k] yOneHeckeField`. -/
theorem heckeVeluQuotient_j₂_injective {k L : Type} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneHeckeField k M q h4 hqk) L]
    [IsScalarTower k (yOneHeckeField k M q h4 hqk) L]
    [IsSepClosed L]
    (hF : IsFunctionField k (Y1Field k M))
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (d.ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) L)).dual.ker) :
    Function.Injective d.j₂ :=
  j₂_injective_aux (E := yOneHeckeField k M q h4 hqk) (L := L)
    (a := heckeUnivA k M q h4 hMk hqk) (b := heckeUnivB k M q h4 hMk hqk) h4 hq hqM hMk hqk hF
    (heckeFirstMap k M q h4 hMk hqk) d.j₂
    (heckeUnivA_eq k M q h4 hMk hqk).symm (heckeUnivB_eq k M q h4 hMk hqk).symm
    d.j₂_a d.j₂_b d.ψ d.ψ_deg d.ψ_pt d.hordP_E hordQ'_L hgenQ'_L

/-- Galois invariance of `αf|_E` under `Gal(L / E)`. -/
theorem heckeDualLift_galois_fixed {k L : Type} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneHeckeField k M q h4 hqk) L]
    [IsScalarTower k (yOneHeckeField k M q h4 hqk) L]
    [IsSepClosed L]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    (hgenQ'_L : AddSubgroup.zmultiples (Point.equivBaseChangeSelf _ Q'_L) =
      (d.ψ.map (algebraMap (yOneHeckeField k M q h4 hqk) L)).dual.ker)
    {α : yOneSimCoordRing k M q →ₐ[k] L}
    (hα_W : yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) =
      tateNormalForm (algebraMap (yOneHeckeField k M q h4 hqk) L d.a')
        (algebraMap (yOneHeckeField k M q h4 hqk) L d.b'))
    (hα_Q : pointCast hα_W (yOneSimPointOfAlgHom hMk α) =
      pointCast (by change (tateNormalForm d.a' d.b').map _ = _; rw [map_tateNormalForm]) Q'_L)
    (hα_forget : α.comp (yOneSimForgetCoordHom k M q) =
      (IsScalarTower.toAlgHom k (yOneHeckeField k M q h4 hqk) L).comp d.j₂)
    (αf : yOneSimFuncField k M q →ₐ[k] L)
    (hαf_alg : ∀ b, αf (algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q) b) = α b) :
    ∀ (τ : L ≃ₐ[yOneHeckeField k M q h4 hqk] L) (x : yOneHeckeField k M q h4 hqk),
      τ (αf (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q) x)) =
        αf (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q) x) := by
  intro τ x
  let B := yOneSimCoordRing k M q
  let K := yOneSimFuncField k M q
  let E := yOneHeckeField k M q h4 hqk
  obtain ⟨c_τ, hα_τ⟩ := dualLift_alpha_galois_aux (E := E) (L := L) h4 hq hMk hqk d.ψ d.ψ_deg
    d.hord' d.j₂ d.j₂_a d.j₂_b hordQ'_L hgenQ'_L hα_W hα_Q hα_forget τ
  have hαf_τ : ∀ z : K, τ (αf z) = αf (yOneSimDeckFuncAut k M q h4 hqk c_τ z) := by
    have hring : τ.toRingHom.comp αf.toRingHom =
        αf.toRingHom.comp (yOneSimDeckFuncAut k M q h4 hqk c_τ).toRingHom := by
      refine IsFractionRing.ringHom_ext (A := B) fun b ↦ ?_
      change τ (αf (algebraMap B K b)) =
        αf (yOneSimDeckFuncAut k M q h4 hqk c_τ (algebraMap B K b))
      rw [hαf_alg, yOneSimDeckFuncAut_algebraMap, hαf_alg]
      exact AlgHom.congr_fun hα_τ b
    exact fun z ↦ RingHom.congr_fun hring z
  rw [hαf_τ (algebraMap E K x)]
  have hfix_x : yOneSimDeckFuncAut k M q h4 hqk c_τ (algebraMap E K x) = algebraMap E K x :=
    (mem_yOneHeckeField_iff k M q h4 hqk x.1).mp x.2 c_τ
  rw [hfix_x]

/-- Identify the `αf`-pushforward of `d.ψ.map (algebraMap E K)` with the double Vélu–Tate
quotient `q2` over `L`. -/
theorem heckeDualLift_veluTate_eq_q2 {k L : Type} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] {M q : ℕ} [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hq : q.Prime) (hqM : ¬ q ∣ M)
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    [DecidableEq (yOneHeckeField k M q h4 hqk)] [DecidableEq (yOneSimFuncField k M q)]
    [Algebra (yOneHeckeField k M q h4 hqk) L]
    (d : HeckeVeluQuotient k M q h4 hq hqM hMk hqk)
    {Q'_L : ((tateNormalForm d.a' d.b')⁄L).toAffine.Point}
    (hordQ'_L : addOrderOf Q'_L = q)
    [Finite (AddSubgroup.zmultiples
      (Point.equivBaseChangeSelf ((tateNormalForm d.a' d.b')⁄L).toAffine Q'_L))]
    {α : yOneSimCoordRing k M q →ₐ[k] L}
    (hα_W : yOneCurveOfAlgHom (α.comp (yOneSimForgetCoordHom k M q)) =
      tateNormalForm (algebraMap (yOneHeckeField k M q h4 hqk) L d.a')
        (algebraMap (yOneHeckeField k M q h4 hqk) L d.b'))
    (hα_Q : pointCast hα_W (yOneSimPointOfAlgHom hMk α) =
      pointCast (by change (tateNormalForm d.a' d.b').map _ = _; rw [map_tateNormalForm]) Q'_L)
    (αf : yOneSimFuncField k M q →ₐ[k] L)
    (hαf_alg : ∀ b, αf (algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q) b) = α b)
    (w_hom : yOneHeckeField k M q h4 hqk →ₐ[k] yOneHeckeField k M q h4 hqk)
    (hw_map : ∀ x, algebraMap (yOneHeckeField k M q h4 hqk) L (w_hom x) =
      αf (algebraMap (yOneHeckeField k M q h4 hqk) (yOneSimFuncField k M q) x))
    (hwa : w_hom (heckeUnivA k M q h4 hMk hqk) = d.a')
    (hwb : w_hom (heckeUnivB k M q h4 hMk hqk) = d.b') :
    let K := yOneSimFuncField k M q
    let E := yOneHeckeField k M q h4 hqk
    let W_E := heckeUnivCurve k M q h4 hMk hqk
    let W'_E := tateNormalForm d.a' d.b'
    let q2 := heckeDoubleQuotient (L := L) d hordQ'_L
    ∃ (hW_map : (W_E⁄K).map αf.toRingHom = W'_E⁄L)
      (hW'_map : (W'_E⁄K).map αf.toRingHom = tateNormalForm q2.a' q2.b'),
      αf (algebraMap E K d.a') = q2.a' ∧
      αf (algebraMap E K d.b') = q2.b' ∧
      (variableChangeIsogeny 1 (by
          rw [one_smul]; exact (hW'_map :
            ((tateNormalForm d.a' d.b').toAffine.map (algebraMap E K)).map αf.toRingHom =
              (tateNormalForm q2.a' q2.b').toAffine))).comp
        ((d.ψ.map (algebraMap E K)).map αf.toRingHom) =
      q2.isogeny.comp (variableChangeIsogeny 1 (by
        rw [one_smul]; exact (hW_map :
          ((heckeUnivCurve k M q h4 hMk hqk).toAffine.map (algebraMap E K)).map αf.toRingHom =
            (W'_E⁄L).toAffine))) := by
  intro K E W_E W'_E q2
  let B := yOneSimCoordRing k M q
  let β_univ : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hW'_E_L : W'_E⁄L = tateNormalForm (algebraMap E L d.a') (algebraMap E L d.b') := by
    change (tateNormalForm d.a' d.b').map (algebraMap E L) = _; rw [map_tateNormalForm]
  have hαa : αf.toRingHom (algebraMap E K (heckeUnivA k M q h4 hMk hqk)) = algebraMap E L d.a' := by
    change αf (algebraMap E K (heckeUnivA k M q h4 hMk hqk)) = _; rw [← hw_map, hwa]
  have hαb : αf.toRingHom (algebraMap E K (heckeUnivB k M q h4 hMk hqk)) = algebraMap E L d.b' := by
    change αf (algebraMap E K (heckeUnivB k M q h4 hMk hqk)) = _; rw [← hw_map, hwb]
  have hW_E_K_map : (W_E⁄K).map αf.toRingHom = W'_E⁄L := by
    change ((tateNormalForm (heckeUnivA k M q h4 hMk hqk)
      (heckeUnivB k M q h4 hMk hqk)).map (algebraMap E K)).map αf.toRingHom = _
    rw [map_tateNormalForm, map_tateNormalForm, hαa, hαb, hW'_E_L]
  have hQ_sim_αf : d.simPoint.mapAlong αf.toRingHom αf.toRingHom.injective =
      pointCast hW_E_K_map.symm Q'_L := by
    have hcomp' := yOneSimPointOfAlgHom_mapAlong h4 hMk β_univ αf
    have hαfβ : αf.comp β_univ = α := AlgHom.ext fun b ↦ hαf_alg b
    have hrew : ∀ (β₁ β₂ : B →ₐ[k] L) (_hβ : β₁ = β₂)
        (e₁ : yOneCurveOfAlgHom (β₁.comp (yOneSimForgetCoordHom k M q)) = (W_E⁄K).map αf.toRingHom)
        (e₂ : yOneCurveOfAlgHom (β₂.comp (yOneSimForgetCoordHom k M q)) = (W_E⁄K).map αf.toRingHom),
        pointCast e₁ (yOneSimPointOfAlgHom hMk β₁) =
          pointCast e₂ (yOneSimPointOfAlgHom hMk β₂) := by
      rintro β₁ _ rfl _ _; rfl
    rw [d.hQ_sim_eq, pointCast_mapAlong, hcomp', pointCast_trans]
    rw [hrew _ _ hαfβ _ (hα_W.trans (hW'_E_L.symm.trans hW_E_K_map.symm))]
    rw [← pointCast_trans (hα_W.trans hW'_E_L.symm) hW_E_K_map.symm]
    congr 1
    rw [← pointCast_trans hα_W hW'_E_L.symm, hα_Q, pointCast_trans, pointCast_refl]
  exact ⟨hW_E_K_map, veluTate_pushforward_eq_q2_aux (E := E) (K := K) (L := L) hq d.ψ
    d.ψ_pt d.hordQ_sim d.veluChange d.hCK d.ψ_mapK q2 αf.toRingHom hW_E_K_map hQ_sim_αf⟩

end PaperLib.GaloisRepresentation.ModularNewform.DualIsogenyLift
