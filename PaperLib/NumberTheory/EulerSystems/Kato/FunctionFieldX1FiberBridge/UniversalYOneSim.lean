/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.AnalyticNormFormula

import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.AnalyticNormFormula
import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.VeluQuotientMap
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveComparison
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke

/-!
# Universal `Y₁(L; Γ¹(ℓ))` Classifying Curve and Vélu Quotient Data

Building on `AnalyticNormFormula`, for every level `L ≥ 5` and prime `ℓ ∤ L`,
this module constructs the universal classifying arrow
`k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ` over `FractionRing (Y1SimCoordRing L ℓ)`,
identifies its universal `ℓ`-torsion point with `(xQFunc, yQFunc)`, and matches its
unconditional norm-product identity
Vélu quotient Tate normal form coefficients with `heckeComap₂ (tateA L)` and `tateB L`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Limits OnePoint Polynomial Set
open TensorProduct UpperHalfPlane WeierstrassCurve
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
  hiding isDomain_y1CoordRing_rat veluImageX veluImageY nonsingular_veluImage
open PaperLib.GaloisRepresentation.ModularNewform
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
  hiding Y1CoordRing isDomain_y1CoordRing
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
  hiding Y1CoordRing isDomain_y1CoordRing y1UniversalA y1UniversalB y1CoordRingToMeromorphicX1
    y1CoordRingToMeromorphicX1_injective y1FunctionFieldEquivMeromorphicX1
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveLevel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveNorm
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveQuotient
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open scoped IntermediateField Manifold MatrixGroups ModularForm MonoidalCategory TensorProduct
open scoped WeierstrassCurve

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

attribute [local instance high]
  PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel.instAlgebraY1RatCoordRing
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### Section 1: Generic `Y₁(L; Γ¹(ℓ))` Universal Curve and Vélu Quotient Helpers -/

section UniversalYOneSim

/-- Congruence of Vélu quotient Tate normal form coefficients across equal curves/subgroups. -/
lemma veluCoeffs_congr {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {Q₁ : W₁.toAffine.Point} {Q₂ : W₂.toAffine.Point}
    (_hQ : Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h) Q₁ = Q₂)
    {x₁ y₁ : F} (_hx : x₁ = 0) (_hy : y₁ = 0)
    (hns1 : W₁.toAffine.Nonsingular x₁ y₁) (hns2 : W₂.toAffine.Nonsingular 0 0)
    (Φ₁ : AddSubgroup (W₁.toAffine⁄F).toAffine.Point) [inst₁ : Fintype Φ₁]
    (Φ₂ : AddSubgroup (W₂.toAffine⁄F).toAffine.Point) [inst₂ : Fintype Φ₂]
    (_hΦ : Φ₁ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₁.toAffine Q₁))
    (_hΦ2 : Φ₂ = AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W₂.toAffine Q₂))
    (hn1 : Affine.Point.equivBaseChangeSelf W₁.toAffine (.some x₁ y₁ hns1) ∉ Φ₁)
    (hn2 : Affine.Point.equivBaseChangeSelf W₂.toAffine (.some 0 0 hns2) ∉ Φ₂) :
    PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Affine.veluCurve W₁.toAffine Φ₁,
        .some (veluImageX W₁.toAffine Φ₁ (.some x₁ y₁ hns1))
          (veluImageY W₁.toAffine Φ₁ (.some x₁ y₁ hns1))
          (nonsingular_veluImage W₁.toAffine Φ₁ hns1 hn1)⟩ =
    PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Affine.veluCurve W₂.toAffine Φ₂,
        .some (veluImageX W₂.toAffine Φ₂ (.some 0 0 hns2))
          (veluImageY W₂.toAffine Φ₂ (.some 0 0 hns2))
          (nonsingular_veluImage W₂.toAffine Φ₂ hns2 hn2)⟩ := by
  subst h; subst _hQ; subst _hx; subst _hy; subst _hΦ; subst _hΦ2
  have : inst₁ = inst₂ := Subsingleton.elim _ _
  subst this; rfl

/-- Casting an affine point `.some x₁ y₁` along an equality of Weierstrass curves. -/
lemma point_cast_some_eq {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂)
    {x₁ y₁ x₂ y₂ : F} (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h) (.some x₁ y₁ h1) =
      .some x₂ y₂ h2 := by
  subst h; subst hx; subst hy; rfl

/-- Congruence of `x`-coordinates of multiples of affine points across equal curves. -/
lemma nsmul_xCoord_congr {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (n : ℕ)
    {x₁ y₁ x₂ y₂ : F} (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (n • (Affine.Point.some x₁ y₁ h1 : W₁.toAffine.Point)).xCoord =
      (n • (Affine.Point.some x₂ y₂ h2 : W₂.toAffine.Point)).xCoord := by
  subst h; subst hx; subst hy; rfl

/-- Non-zero-divisors of `Y1EllCoordRing` map into non-zero-divisors of `Y1SimCoordRing`. -/
lemma y1Ell_nonZeroDivisors_le {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    [IsDomain (Y1SimCoordRing L ℓ)] :
    nonZeroDivisors (Y1EllCoordRing hL hℓ) ≤
      Submonoid.comap (Y1EllCoordRing hL hℓ).val.toRingHom
        (nonZeroDivisors (Y1SimCoordRing L ℓ)) :=
  fun _ hr ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
    nonZeroDivisors.ne_zero hr (Subtype.ext (by simpa using h0))

/-- Action of `algHeckeComap₁` on coordinate ring elements via `yOneSimForgetCoord`. -/
lemma algHeckeComap₁_algebraMap {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : ℓ.Prime) [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (r : ModularCurveAffine.Y1CoordRing L) :
    let _ : IsDomain (ModularCurveAffine.Y1CoordRing L) :=
      ModularCurveComparison.isDomain_y1CoordRing hL
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    algHeckeComap₁ hL hℓ hcop (algebraMap (ModularCurveAffine.Y1CoordRing L) _ r) =
      algebraMap (Y1EllCoordRing hL hℓ.two_le) _
        ⟨yOneSimForgetCoord L ℓ r, by
          rw [mem_Y1EllCoordRing]; exact fun c ↦ yOneSimDeckAut_forgetCoord hL hℓ.two_le c r⟩ := by
  intro _ _
  apply (y1EllFunctionFieldEquivMeromorphicX1Upper0 hL hℓ hcop).injective
  rw [y1EllFunctionFieldEquivMeromorphicX1Upper0_algHeckeComap₁,
    y1FunctionFieldEquivMeromorphicX1_algebraMap]
  apply comapUpper1ToUpper0_injective L ℓ
  change comapUpper1ToUpper0 L ℓ (heckeComap₁ L ℓ (y1CoordRingToMeromorphicX1 hL r)) =
    comapUpper1ToUpper0 L ℓ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop
      (algebraMap (Y1EllCoordRing hL hℓ.two_le) _ _))
  rw [y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap,
    comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0,
    yOneSimCoordToMeromorphicX1Upper1_forgetCoord]
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
  rw [comapUpper1ToUpper0_apply_ofQuotient_mk, heckeComap₁_apply_ofQuotient_mk,
    comapUpper1ToX1_apply_ofQuotient_mk]

private lemma comapUpper1ToUpper0_y1EllFunctionField_eq {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimCoordRing L ℓ) := isDomain_y1SimCoordRing hL hℓ hcop
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    let K_sim := FractionRing (Y1SimCoordRing L ℓ)
    let φ₁F : K_sim →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
      IsFractionRing.liftAlgHom (g := yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le)
        (yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop)
    ∀ w : FractionRing (Y1EllCoordRing hL hℓ.two_le),
      comapUpper1ToUpper0 L ℓ (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop w) =
        φ₁F (IsLocalization.map (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
          (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
          (Y1EllCoordRing hL hℓ.two_le).val.toRingHom
          (y1Ell_nonZeroDivisors_le hL hℓ.two_le) w) := by
  intro _ _ K_sim φ₁F w
  have hring : (comapUpper1ToUpper0 L ℓ).toRingHom.comp
        (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop).toRingHom =
      φ₁F.toRingHom.comp (IsLocalization.map
        (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
        (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
        (Y1EllCoordRing hL hℓ.two_le).val.toRingHom (y1Ell_nonZeroDivisors_le hL hℓ.two_le)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
    refine RingHom.ext fun r ↦ ?_
    change comapUpper1ToUpper0 L ℓ
        (y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop (algebraMap _ _ r)) =
      φ₁F (IsLocalization.map _ _ (y1Ell_nonZeroDivisors_le hL hℓ.two_le) (algebraMap _ _ r))
    rw [y1EllFunctionFieldToMeromorphicX1Upper0_algebraMap,
      comapUpper1ToUpper0_y1EllCoordRingToMeromorphicX1Upper0, IsLocalization.map_eq,
      IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  exact RingHom.congr_fun hring w

/-- A cyclic additive subgroup generated by a point of exact order `≥ 2` is finite. -/
lemma finite_zmultiples_of_order_ge_two {G : Type*} [AddCommGroup G] {x : G} {n : ℕ}
    (hn : 2 ≤ n) (hord : addOrderOf x = n) : Finite (AddSubgroup.zmultiples x) :=
  finite_zmultiples_of_addOrderOf hn hord

private lemma yOneSim_notMem_zmultiples {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) {K_sim : Type} [Field K_sim] [Algebra ℂ K_sim]
    [DecidableEq K_sim]
    (φ₁F : K_sim →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))
    {a_sim b_sim xQ0 yQ0 : K_sim} (hb_sim : b_sim ≠ 0)
    (hW_u1 : (tateNormalForm a_sim b_sim).map φ₁F.toRingHom = tateCurveUpper1 L ℓ)
    (hnsQ0 : (tateNormalForm a_sim b_sim).toAffine.Nonsingular xQ0 yQ0)
    (hxQ0 : φ₁F xQ0 = xQFunc (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) hℓ.two_le)
    (hyQ0 : φ₁F yQ0 = yQFunc (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) hℓ.two_le)
    (r : ℕ) (hr0 : 0 < r) (hrL : r < L) :
    Affine.Point.equivBaseChangeSelf (tateNormalForm a_sim b_sim).toAffine
      (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim) :
        (tateNormalForm a_sim b_sim).toAffine.Point)) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf (tateNormalForm a_sim b_sim).toAffine
        (.some xQ0 yQ0 hnsQ0)) := by
  classical
  have h4 : 4 ≤ L := Nat.le_of_succ_le hL
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 h4
  let W_sim : WeierstrassCurve K_sim := tateNormalForm a_sim b_sim
  have hW_ell : W_sim.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : (tateCurveUpper1 L ℓ).Δ = 0 := by rw [← hW_u1, map_Δ, h0, map_zero]
    exact (isElliptic_tateCurveUpper1 (L := L) (ℓ := ℓ) h4).isUnit.ne_zero h1
  rintro ⟨m, hm⟩
  dsimp only at hm
  apply nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop hr0 hrL
  rw [upper1KernelSubgroup_eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨m, ?_⟩
  have h1 : m • (Affine.Point.some xQ0 yQ0 hnsQ0 : W_sim.toAffine.Point) =
      r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim) :
        W_sim.toAffine.Point) :=
    (Affine.Point.equivBaseChangeSelf W_sim.toAffine).injective (by rw [map_zsmul]; exact hm)
  have h2 := congrArg (mapAlongHom φ₁F.toRingHom W_sim) h1
  rw [map_zsmul, map_nsmul] at h2
  have htr : ∀ {W₁ W₂ : WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))}
      [W₁.IsElliptic] [W₂.IsElliptic] (_h : W₁ = W₂)
      {x₁ y₁ x₂ y₂ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)}
      (h1 : W₁.toAffine.Nonsingular x₁ y₁) (h2 : W₂.toAffine.Nonsingular x₂ y₂)
      (_hx : x₁ = x₂) (_hy : y₁ = y₂)
      {p1 : W₁.toAffine.Nonsingular 0 0} {p2 : W₂.toAffine.Nonsingular 0 0},
      m • (Affine.Point.some x₁ y₁ h1 : W₁.toAffine.Point) =
        r • (Affine.Point.some 0 0 p1 : W₁.toAffine.Point) →
      m • Affine.Point.equivBaseChangeSelf W₂.toAffine (.some x₂ y₂ h2) =
        Affine.Point.equivBaseChangeSelf W₂.toAffine (r • .some 0 0 p2) := by
    rintro _ _ _ _ rfl _ _ _ _ _ _ rfl rfl _ _ heq
    rw [← map_zsmul, heq]
  have hns0_map : (W_sim.map φ₁F.toRingHom).toAffine.Nonsingular 0 0 := by
    have h := (W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
      (nonsingular_tateNormalForm_zero a_sim hb_sim)
    rwa [map_zero] at h
  have hbase' : m • (Affine.Point.some (φ₁F xQ0) (φ₁F yQ0)
        ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective xQ0 yQ0).mpr hnsQ0) :
          (W_sim.map φ₁F.toRingHom).toAffine.Point) =
      r • (Affine.Point.some 0 0 hns0_map : (W_sim.map φ₁F.toRingHom).toAffine.Point) := by
    have hq : mapAlongHom φ₁F.toRingHom W_sim (.some xQ0 yQ0 hnsQ0) =
        .some (φ₁F xQ0) (φ₁F yQ0)
          ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective xQ0 yQ0).mpr hnsQ0) :=
      Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective hnsQ0
    have hp : mapAlongHom φ₁F.toRingHom W_sim
        (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)) = .some 0 0 hns0_map := by
      rw [show mapAlongHom φ₁F.toRingHom W_sim
          (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)) =
        .some (φ₁F.toRingHom 0) (φ₁F.toRingHom 0) _ from
          Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective _]
      simp [map_zero]
    rw [hq, hp] at h2; exact h2
  rw [meromorphicPointP_eq, meromorphicPointQ_eq]
  exact htr hW_u1 _ (nonsingular_xQFunc_yQFunc h4 hℓ.two_le) hxQ0 hyQ0
    (p2 := nonsingular_zero_tateCurveUpper1 h4) hbase'

private theorem exists_yOneSim_k_sim {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimCoordRing L ℓ) := isDomain_y1SimCoordRing hL hℓ hcop
    let K_sim := FractionRing (Y1SimCoordRing L ℓ)
    let _ : DecidableEq K_sim := Classical.decEq K_sim
    let a_sim : K_sim :=
      algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalA L))
    let b_sim : K_sim :=
      algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalB L))
    let W_sim : WeierstrassCurve K_sim := tateNormalForm a_sim b_sim
    let φ₁F : K_sim →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
      IsFractionRing.liftAlgHom (g := yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le)
        (yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop)
    ∃ (_hW_ell : W_sim.IsElliptic) (hb_sim : b_sim ≠ 0)
      (k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ)
      (xQ0 yQ0 : K_sim) (hnsQ0 : W_sim.toAffine.Nonsingular xQ0 yQ0),
      addOrderOf (Affine.Point.some xQ0 yQ0 hnsQ0 : W_sim.toAffine.Point) = ℓ ∧
      (∀ r : ℕ, 0 < r → r < L →
        Affine.Point.equivBaseChangeSelf W_sim.toAffine
          (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim) :
            W_sim.toAffine.Point)) ∉
          AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_sim.toAffine
            (.some xQ0 yQ0 hnsQ0))) ∧
      W_sim.map φ₁F.toRingHom = tateCurveUpper1 L ℓ ∧
      k_sim.base = specOfAlgHom (IsScalarTower.toAlgHom ℂ (Y1SimCoordRing L ℓ) K_sim) ∧
      EllipticCurveGeom.pointsPullback k_sim.isPullback k_sim.zero_total
          (yOneSimUniversalQ L ℓ) = affineSection W_sim hnsQ0.1 ∧
      EllipticCurveGeom.pointsPullback
          (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
          (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
          (EllObj.universalTatePoint specC) =
        affineSection W_sim (equation_tateNormalForm_zero a_sim b_sim) ∧
      φ₁F xQ0 = xQFunc (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) hℓ.two_le ∧
      φ₁F yQ0 = yQFunc (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) hℓ.two_le := by
  classical
  intro _ K_sim _ a_sim b_sim W_sim φ₁F
  have h4 : 4 ≤ L := by omega
  have hφ₁F_alg (r : Y1SimCoordRing L ℓ) :
      φ₁F (algebraMap (Y1SimCoordRing L ℓ) K_sim r) =
        yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le r := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hW_u1 : W_sim.map φ₁F.toRingHom = tateCurveUpper1 L ℓ := by
    rw [map_tateNormalForm]
    change tateNormalForm (φ₁F a_sim) (φ₁F b_sim) = tateCurveUpper1 L ℓ
    rw [hφ₁F_alg, hφ₁F_alg, yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
      yOneSimCoordToMeromorphicX1Upper1_forgetCoord,
      y1CoordRingToMeromorphicX1_universalA, y1CoordRingToMeromorphicX1_universalB,
      tateCurveUpper1_eq]
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 h4
  have hW_ell : W_sim.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]; intro h0
    have h1 : (tateCurveUpper1 L ℓ).Δ = 0 := by rw [← hW_u1, map_Δ, h0, map_zero]
    exact (isElliptic_tateCurveUpper1 (L := L) (ℓ := ℓ) h4).isUnit.ne_zero h1
  have hb_sim : b_sim ≠ 0 := (isUnit_of_isUnit_tateNormalForm_Δ hW_ell.isUnit).ne_zero
  let ι_sim : Y1SimCoordRing L ℓ →ₐ[ℂ] K_sim := IsScalarTower.toAlgHom ℂ (Y1SimCoordRing L ℓ) K_sim
  let g_sim : Spec (.of K_sim) ⟶ (yOneSim L ℓ).base := specOfAlgHom ι_sim
  let ι₁ : ModularCurveAffine.Y1CoordRing L →ₐ[ℂ] K_sim := ι_sim.comp (yOneSimForgetCoord L ℓ)
  let φ_sim : ULift.{0} UniversalTate.Ring →+* K_sim :=
    ι₁.toRingHom.comp (((Scheme.ΓSpecIso (.of (ULift.{0} UniversalTate.Ring))).inv ≫
      ((EllObj.yOneι specC L).base ≫ prod.snd).appTop).hom)
  let k_sim_yOne : ellObjOfWeierstrass W_sim ⟶ EllObj.yOne specC L := by
    have htot : (toUniversalTateOfTate hW_ell).base =
        specOfAlgHom ι₁ ≫ (EllObj.yOneι specC L).base := by
      apply prod.hom_ext
      · rw [Category.assoc, ← EllObj.yOne_structureMap,
          specOfAlgHom_comp (y1CoordRing_algebraMap_eq L) ι₁]
        exact (toUniversalTateOfTate hW_ell).base_structureMap
      · rw [toUniversalTateOfTate_base_snd, Category.assoc, specOfAlgHom_comp_yOneι_snd ι₁]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro u
        have hlift := UniversalTate.eq_lift hW_ell.isUnit (f := φ_sim.comp
          (ULift.ringEquiv.symm : UniversalTate.Ring ≃+* ULift.{0} UniversalTate.Ring).toRingHom)
          (by rw [← WeierstrassCurve.map_map, ← UniversalTate.curveULift_eq]
              exact map_universalTate_curveULift_yOne ι₁)
        exact congrArg (fun ρ : UniversalTate.Ring →+* K_sim ↦ ρ u.down) hlift.symm
    exact EllObj.Hom.lift (EllObj.yOneι specC L) (toUniversalTateOfTate hW_ell)
      (specOfAlgHom ι₁) htot.symm
  let k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ :=
    EllObj.Hom.lift (yOneSimForget L ℓ) k_sim_yOne g_sim (by
      rw [EllObj.Hom.lift_base]; exact specOfAlgHom_comp_yOneSimForget ι_sim)
  have hk_base : k_sim.base = g_sim := EllObj.Hom.lift_base _ _ _ _
  have hk_P : EllipticCurveGeom.pointsPullback
        (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
        (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
        (EllObj.universalTatePoint specC) =
      affineSection W_sim (equation_tateNormalForm_zero a_sim b_sim) := by
    rw [pointsPullback_congr_hom (show k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L =
        toUniversalTateOfTate hW_ell by
        rw [← Category.assoc, EllObj.Hom.lift_comp, EllObj.Hom.lift_comp]),
      pointsPullback_toUniversalTateOfTate]
  let Q_sim : W_sim.toAffine.Point :=
    (W_sim.toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback k_sim.isPullback k_sim.zero_total
        (yOneSimUniversalQ L ℓ))).toAdd
  have hordQ : addOrderOf Q_sim = ℓ := by
    open MonObj in
    have hnaive := (isOfNaiveExactOrder_yOneSimUniversalQ L ℓ).pointsPullback
      k_sim.isPullback k_sim.zero_total
    open MonObj in
    rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq,
      ← orderOf_injective W_sim.toEllipticCurveGeomPointsMulEquiv.toMonoidHom
        W_sim.toEllipticCurveGeomPointsMulEquiv.injective] at hnaive
    open MonObj in
    rw [show W_sim.toEllipticCurveGeomPointsMulEquiv.toMonoidHom _ = .ofAdd Q_sim from rfl,
      orderOf_ofAdd_eq_addOrderOf] at hnaive
    exact hnaive
  have hQ_ne0 : Q_sim ≠ 0 := fun h0 ↦ by
    rw [h0, addOrderOf_zero] at hordQ; have := hℓ.two_le; omega
  obtain ⟨xQ0, yQ0, hnsQ0, hQ0_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ_ne0
  have hk_Q : EllipticCurveGeom.pointsPullback k_sim.isPullback k_sim.zero_total
      (yOneSimUniversalQ L ℓ) = affineSection W_sim hnsQ0.1 :=
    open MonObj in
    W_sim.toEllipticCurveGeomPointsMulEquiv.injective (Multiplicative.toAdd.injective (by
      rw [toAdd_toEllipticCurveGeomPointsMulEquiv_affineSection]; exact hQ0_eq))
  have hcomp_u1 : ellObjOfWeierstrassEq hW_u1 ≫ ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim =
      tateCurveUpper1ToYOneSim hL hℓ.two_le := by
    have hbase_eq : (ellObjOfWeierstrassEq hW_u1 ≫ ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim).base =
        (tateCurveUpper1ToYOneSim hL hℓ.two_le).base := by
      rw [EllObj.comp_base, EllObj.comp_base, ellObjOfWeierstrassEq_base, Category.id_comp,
        ellObjMapOfAlgHom_base, hk_base]
      have halg : algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ)
          (Spec.map (CommRingCat.ofHom φ₁F.toRingHom) ≫ g_sim)
          (by dsimp only [g_sim]
              rw [Category.assoc, specOfAlgHom_comp (y1SimCoordRing_algebraMap_eq L ℓ) ι_sim,
                ← Spec.map_comp]
              congr 1; exact CommRingCat.hom_ext (RingHom.ext fun c ↦ φ₁F.commutes c)) =
          yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le := by
        rw [algHomOfSpec_comp_specMap (y1SimCoordRing_algebraMap_eq L ℓ) g_sim
          (specOfAlgHom_comp (y1SimCoordRing_algebraMap_eq L ℓ) ι_sim) φ₁F,
          algHomOfSpec_specOfAlgHom]
        exact AlgHom.ext fun r ↦ hφ₁F_alg r
      rw [← specOfAlgHom_algHomOfSpec (y1SimCoordRing_algebraMap_eq L ℓ)
        (tateCurveUpper1ToYOneSim hL hℓ.two_le).base
        (tateCurveUpper1ToYOneSim hL hℓ.two_le).base_structureMap,
        ← yOneSimCoordToMeromorphicX1Upper1_eq hL hℓ.two_le, ← halg, specOfAlgHom_algHomOfSpec]
    refine EllObj.hom_ext_of_comp (yOneSimForget L ℓ) ?_ hbase_eq
    refine (EllObj.existsUnique_hom_yOne (B := specC) (N := L)
      (X := ellObjOfWeierstrass (tateCurveUpper1 L ℓ)) h4
      (tateCurveUpper1_isOfNaiveExactOrder_P h4)).unique ?_
      (by simpa [Category.assoc] using (tateCurveUpper1ToYOneSim_spec hL hℓ.two_le).2)
    rw [pointsPullback_congr_hom (show ((ellObjOfWeierstrassEq hW_u1 ≫
            ellObjMapOfAlgHom W_sim φ₁F ≫ k_sim) ≫ yOneSimForget L ℓ) ≫ EllObj.yOneι specC L =
          ellObjOfWeierstrassEq hW_u1 ≫ ellObjMapOfAlgHom W_sim φ₁F ≫
            (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) by
          rw [Category.assoc, Category.assoc, Category.assoc])]
    exact pointsPullback_comp_map_eq_affineSection W_sim φ₁F hW_u1
      (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L) (EllObj.universalTatePoint specC)
      (map_zero _) (map_zero _) (equation_tateNormalForm_zero a_sim b_sim) _ hk_P
  have hQ0_u1 : φ₁F xQ0 = xQFunc (L := L) (ℓ := ℓ) h4 hℓ.two_le ∧
      φ₁F yQ0 = yQFunc (L := L) (ℓ := ℓ) h4 hℓ.two_le := by
    have hpb := congrArg (fun k : ellObjOfWeierstrass (tateCurveUpper1 L ℓ) ⟶ yOneSim L ℓ ↦
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOneSimUniversalQ L ℓ)) hcomp_u1
    have hEq_m : (tateCurveUpper1 L ℓ).toAffine.Equation (φ₁F xQ0) (φ₁F yQ0) :=
      hW_u1 ▸ (W_sim.toAffine.map_equation φ₁F.toRingHom.injective xQ0 yQ0).mpr hnsQ0.1
    rw [pointsPullback_comp_map_eq_affineSection W_sim φ₁F hW_u1 k_sim (yOneSimUniversalQ L ℓ)
        rfl rfl hnsQ0.1 hEq_m hk_Q, (tateCurveUpper1ToYOneSim_spec hL hℓ.two_le).1] at hpb
    have hleft := congrArg Over.Hom.left hpb
    rw [affineSection_left, affineSection_left, cancel_mono] at hleft
    exact (projModelAffinePoint_inj _).mp hleft
  exact ⟨hW_ell, hb_sim, k_sim, xQ0, yQ0, hnsQ0, hQ0_eq ▸ hordQ,
    fun r hr0 hrL ↦ yOneSim_notMem_zmultiples hL hℓ hcop φ₁F hb_sim hW_u1 hnsQ0
      hQ0_u1.1 hQ0_u1.2 r hr0 hrL,
    hW_u1, hk_base, hk_Q, hk_P, hQ0_u1.1, hQ0_u1.2⟩

/-- Universal classifying arrow `k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ`, its universal
`ℓ`-torsion point `Q_sim = (xQ0, yQ0)`, and its Vélu-quotient identification with
`heckeComap₂ (tateA L)` and `heckeComap₂ (tateB L)` inside `FractionRing (Y1SimCoordRing L ℓ)`. -/
theorem exists_yOneSim_universal_data {L ℓ : ℕ} (hL : 5 ≤ L) [NeZero L] [NeZero ℓ]
    (hℓ : ℓ.Prime) (hcop : Nat.Coprime ℓ L) :
    let _ : IsDomain (Y1SimCoordRing L ℓ) := isDomain_y1SimCoordRing hL hℓ hcop
    let _ : IsDomain (Y1EllCoordRing hL hℓ.two_le) := isDomain_y1EllCoordRing hL hℓ hcop
    let K_sim := FractionRing (Y1SimCoordRing L ℓ)
    let _ : DecidableEq K_sim := Classical.decEq K_sim
    let a_sim : K_sim :=
      algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalA L))
    let b_sim : K_sim :=
      algebraMap (Y1SimCoordRing L ℓ) K_sim (yOneSimForgetCoord L ℓ (y1UniversalB L))
    let W_sim : WeierstrassCurve K_sim := tateNormalForm a_sim b_sim
    let φ₁F : K_sim →ₐ[ℂ] RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
      IsFractionRing.liftAlgHom (g := yOneSimCoordToMeromorphicX1Upper1 hL hℓ.two_le)
        (yOneSimCoordToMeromorphicX1Upper1_injective hL hℓ hcop)
    ∃ (_hW_ell : W_sim.IsElliptic) (hb_sim : b_sim ≠ 0)
      (k_sim : ellObjOfWeierstrass W_sim ⟶ yOneSim L ℓ)
      (xQ0 yQ0 : K_sim) (hnsQ0 : W_sim.toAffine.Nonsingular xQ0 yQ0)
      (hordQ : addOrderOf (Affine.Point.some xQ0 yQ0 hnsQ0 : W_sim.toAffine.Point) = ℓ)
      (hnot : ∀ r : ℕ, 0 < r → r < L →
        Affine.Point.equivBaseChangeSelf W_sim.toAffine
          (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim) :
            W_sim.toAffine.Point)) ∉
          AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_sim.toAffine
            (.some xQ0 yQ0 hnsQ0)))
      (a₀ b₀ : FractionRing (Y1EllCoordRing hL hℓ.two_le)),
      k_sim.base = specOfAlgHom (IsScalarTower.toAlgHom ℂ (Y1SimCoordRing L ℓ) K_sim) ∧
      EllipticCurveGeom.pointsPullback k_sim.isPullback k_sim.zero_total
          (yOneSimUniversalQ L ℓ) = affineSection W_sim hnsQ0.1 ∧
      EllipticCurveGeom.pointsPullback
          (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).isPullback
          (k_sim ≫ yOneSimForget L ℓ ≫ EllObj.yOneι specC L).zero_total
          (EllObj.universalTatePoint specC) =
        affineSection W_sim (equation_tateNormalForm_zero a_sim b_sim) ∧
      φ₁F xQ0 = xQFunc (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) hℓ.two_le ∧
      φ₁F yQ0 = yQFunc (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) hℓ.two_le ∧
      y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop a₀ = heckeComap₂ hcop (tateA L) ∧
      y1EllFunctionFieldToMeromorphicX1Upper0 hL hℓ hcop b₀ = heckeComap₂ hcop (tateB L) ∧
      (let Φ_sim : AddSubgroup (W_sim.toAffine⁄K_sim).toAffine.Point :=
         AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf W_sim.toAffine
           (.some xQ0 yQ0 hnsQ0))
       have _ : Finite Φ_sim :=
         finite_zmultiples_of_order_ge_two hℓ.two_le (by rw [AddEquiv.addOrderOf_eq]; exact hordQ)
       let _ : Fintype Φ_sim := Fintype.ofFinite Φ_sim
       let coeffs := PointedWeierstrassCurve.tateNormalFormCoeffs
         ⟨Affine.veluCurve W_sim.toAffine Φ_sim,
           .some (veluImageX W_sim.toAffine Φ_sim
               (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
             (veluImageY W_sim.toAffine Φ_sim
               (.some 0 0 (nonsingular_tateNormalForm_zero a_sim hb_sim)))
             (nonsingular_veluImage W_sim.toAffine Φ_sim
               (nonsingular_tateNormalForm_zero a_sim hb_sim)
               (by simpa only [one_nsmul] using hnot 1 (by omega) (by omega)))⟩
       IsLocalization.map (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
         (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
         (Y1EllCoordRing hL hℓ.two_le).val.toRingHom
         (y1Ell_nonZeroDivisors_le hL hℓ.two_le) a₀ = coeffs.1 ∧
       IsLocalization.map (M := nonZeroDivisors (Y1EllCoordRing hL hℓ.two_le))
         (T := nonZeroDivisors (Y1SimCoordRing L ℓ)) K_sim
         (Y1EllCoordRing hL hℓ.two_le).val.toRingHom
         (y1Ell_nonZeroDivisors_le hL hℓ.two_le) b₀ = coeffs.2) := by
  classical
  intro _ _ K_sim _ a_sim b_sim W_sim φ₁F
  have h4 : 4 ≤ L := Nat.le_of_succ_le hL
  let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 h4
  obtain ⟨hW_ell, hb_sim, k_sim, xQ0, yQ0, hnsQ0, hordQ0, hnot,
      hW_u1, hk_base, hk_Q, hk_P, hxQ0, hyQ0⟩ := exists_yOneSim_k_sim hL hℓ hcop
  obtain ⟨a₀, b₀, ha₀_eq, hb₀_eq⟩ := exists_veluQuotient_in_Y1EllFractionField hL hℓ hcop
  have hcomp_incl := comapUpper1ToUpper0_y1EllFunctionField_eq hL hℓ hcop
  have hvelu_u1 := veluCurve_tateNormalFormCoeffs_map φ₁F.toRingHom W_sim
    (nonsingular_tateNormalForm_zero a_sim hb_sim) (.some xQ0 yQ0 hnsQ0) hℓ.two_le hordQ0
    (by simpa only [one_nsmul] using hnot 1 (by omega) (by omega))
    (hnot 2 (by omega) (by omega)) (hnot 3 (by omega) (by omega))
  have hQeq_u1 : Equiv.cast (congrArg (fun E : WeierstrassCurve _ ↦ E.toAffine.Point) hW_u1)
      (mapAlongHom φ₁F.toRingHom W_sim (.some xQ0 yQ0 hnsQ0)) =
      meromorphicPointQ (L := L) (ℓ := ℓ) h4 hℓ.two_le := by
    change Equiv.cast _ (Affine.Point.mapAlong φ₁F.toRingHom φ₁F.toRingHom.injective
      (.some xQ0 yQ0 hnsQ0)) = _
    rw [Affine.Point.mapAlong_some φ₁F.toRingHom φ₁F.toRingHom.injective hnsQ0,
      meromorphicPointQ_eq]
    exact point_cast_some_eq hW_u1 _ (nonsingular_xQFunc_yQFunc h4 hℓ.two_le) hxQ0 hyQ0
  have hfinΦ_u1 : Finite (AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine
        (mapAlongHom φ₁F.toRingHom W_sim (.some xQ0 yQ0 hnsQ0)))) :=
    finite_zmultiples_of_addOrderOf hℓ.two_le (by
      rw [AddEquiv.addOrderOf_eq]
      exact (addOrderOf_injective (mapAlongHom φ₁F.toRingHom W_sim)
        (Affine.Point.mapAlong_injective _ _) _).trans hordQ0)
  let _ : Fintype (AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine
        (mapAlongHom φ₁F.toRingHom W_sim (.some xQ0 yQ0 hnsQ0)))) := Fintype.ofFinite _
  have hn1_u1 : Affine.Point.equivBaseChangeSelf (W_sim.map φ₁F.toRingHom).toAffine
      (.some (φ₁F.toRingHom 0) (φ₁F.toRingHom 0)
        ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
          (nonsingular_tateNormalForm_zero a_sim hb_sim))) ∉
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
        (W_sim.map φ₁F.toRingHom).toAffine
        (mapAlongHom φ₁F.toRingHom W_sim (.some xQ0 yQ0 hnsQ0))) := by
    simpa only [one_nsmul] using notMem_zmultiples_mapAlong φ₁F.toRingHom W_sim
      (.some xQ0 yQ0 hnsQ0) (nonsingular_tateNormalForm_zero a_sim hb_sim) 1
      (by simpa only [one_nsmul] using hnot 1 (by omega) (by omega))
  have hn2_u1 : Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
      (.some 0 0 (nonsingular_zero_tateCurveUpper1 h4)) ∉
      upper1KernelSubgroup h4 hℓ.two_le := by
    simpa [meromorphicPointP_eq] using
      nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop (r := 1) (by omega) (by omega)
  have hEq_u1 := veluCoeffs_congr hW_u1 hQeq_u1 (map_zero φ₁F.toRingHom) (map_zero φ₁F.toRingHom)
    ((W_sim.toAffine.map_nonsingular φ₁F.toRingHom.injective 0 0).mpr
      (nonsingular_tateNormalForm_zero a_sim hb_sim))
    (nonsingular_zero_tateCurveUpper1 h4) _ _ rfl (upper1KernelSubgroup_eq h4 hℓ.two_le)
    hn1_u1 hn2_u1
  have hcoeff1 := tateNormalFormCoeffs_veluQuotient_upper1 hL hℓ hcop
  refine ⟨hW_ell, hb_sim, k_sim, xQ0, yQ0, hnsQ0, hordQ0, hnot, a₀, b₀,
    hk_base, hk_Q, hk_P, hxQ0, hyQ0, ha₀_eq, hb₀_eq, ?_, ?_⟩
  · apply φ₁F.toRingHom.injective
    change φ₁F _ = φ₁F.toRingHom _
    rw [← hcomp_incl a₀, ha₀_eq, hvelu_u1.1, congrArg Prod.fst hEq_u1, congrArg Prod.fst hcoeff1]
  · apply φ₁F.toRingHom.injective
    change φ₁F _ = φ₁F.toRingHom _
    rw [← hcomp_incl b₀, hb₀_eq, hvelu_u1.2, congrArg Prod.snd hEq_u1, congrArg Prod.snd hcoeff1]

end UniversalYOneSim

end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
