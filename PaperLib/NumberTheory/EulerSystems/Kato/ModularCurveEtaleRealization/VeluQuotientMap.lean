module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Algebraic Vélu Quotients and Explicit Point Maps

This module develops the purely algebraic functoriality of Vélu quotients
`WeierstrassCurve.Affine.veluCurve` over arbitrary fields:

* `subgroupMapAlong`, `map_veluCurve_of_ringHom`, `veluCurve_j_map_of_ringHom`: pushing a finite
  subgroup `Φ ≤ W(F)` along any field homomorphism `f : F →+* K` commutes with `veluCurve` and
  its `j`-invariant.
* `veluImagePoint`: explicit Vélu point homomorphism `W(F) →+ (W / Φ)(F)` defined over any field
  `F` (without requiring `IsSepClosed F`), compatible with `Point.mapAlong f`, with kernel `Φ`,
  preserving exact `L`-torsion order when `Nat.Coprime L (Nat.card Φ)`.
* `veluCurve_j_eq_of_variableChange`: isomorphic elliptic curves with corresponding finite
  subgroups have Vélu quotients with identical `j`-invariants.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open IsDedekindDomain TauCeti WeierstrassCurve
open scoped WithZero

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Base Change, Point Maps, and Variable-Change Covariance of Vélu Quotients -/

section VeluAlgebra

variable {F K : Type*} [Field F] [Field K]

/-- Transport of points of `W⁄F` along a field homomorphism `f : F →+* K` into `(W.map f)⁄K`. -/
def baseChangeSelfMapAlong [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F) (f : F →+* K) :
    (W⁄F).toAffine.Point →+ ((W.map f)⁄K).toAffine.Point :=
  (Affine.Point.equivBaseChangeSelf (W.map f).toAffine).toAddMonoidHom.comp <|
    (AddMonoidHom.mk' (Affine.Point.mapAlong f f.injective (W := W))
      (Affine.Point.mapAlong_add f f.injective)).comp
      (Affine.Point.equivBaseChangeSelf W.toAffine).symm.toAddMonoidHom

theorem baseChangeSelfMapAlong_injective [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) :
    Function.Injective (baseChangeSelfMapAlong W f) :=
  (Affine.Point.equivBaseChangeSelf _).injective.comp
    ((Affine.Point.mapAlong_injective f f.injective).comp
      (Affine.Point.equivBaseChangeSelf _).symm.injective)

@[simp]
theorem baseChangeSelfMapAlong_equivBaseChangeSelf [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (P : W.toAffine.Point) :
    baseChangeSelfMapAlong W f (Affine.Point.equivBaseChangeSelf W.toAffine P) =
      Affine.Point.equivBaseChangeSelf (W.map f).toAffine (P.mapAlong f f.injective) := by
  simp [baseChangeSelfMapAlong]

@[simp]
theorem xCoord_baseChangeSelfMapAlong [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Q : (W⁄F).toAffine.Point) :
    Affine.Point.xCoord (baseChangeSelfMapAlong W f Q) = f (Affine.Point.xCoord Q) := by
  set P := (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q
  have hQ : Q = Affine.Point.equivBaseChangeSelf W.toAffine P :=
    ((Affine.Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q).symm
  rw [hQ, baseChangeSelfMapAlong_equivBaseChangeSelf, Affine.Point.xCoord_equivBaseChangeSelf,
    Affine.Point.xCoord_equivBaseChangeSelf, Affine.Point.xCoord_mapAlong]

@[simp]
theorem yCoord_baseChangeSelfMapAlong [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) (f : F →+* K) (Q : (W⁄F).toAffine.Point) :
    Affine.Point.yCoord (baseChangeSelfMapAlong W f Q) = f (Affine.Point.yCoord Q) := by
  set P := (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q
  have hQ : Q = Affine.Point.equivBaseChangeSelf W.toAffine P :=
    ((Affine.Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q).symm
  rw [hQ, baseChangeSelfMapAlong_equivBaseChangeSelf, Affine.Point.yCoord_equivBaseChangeSelf,
    Affine.Point.yCoord_equivBaseChangeSelf]
  cases P with
  | zero => simp [← Affine.Point.zero_def]
  | some x y h => simp [Affine.Point.mapAlong_some]

/-- Image of a subgroup `Φ ≤ (W⁄F).Point` along a field homomorphism `f : F →+* K`. -/
def subgroupMapAlong [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F) (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) : AddSubgroup ((W.map f)⁄K).toAffine.Point :=
  Φ.map (baseChangeSelfMapAlong W f)

/-- Bijection between `Φ` and `subgroupMapAlong W f Φ`. -/
def subgroupMapAlongEquiv [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F) (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) : Φ ≃+ subgroupMapAlong W f Φ :=
  AddEquiv.ofBijective
    ({ toFun := fun Q ↦ ⟨baseChangeSelfMapAlong W f Q.1, ⟨Q.1, Q.2, rfl⟩⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add _ _ _) } : Φ →+ subgroupMapAlong W f Φ)
    ⟨fun Q₁ Q₂ h ↦ Subtype.ext (baseChangeSelfMapAlong_injective W f (congrArg Subtype.val h)),
      by rintro ⟨_, ⟨Q, hQ, rfl⟩⟩; exact ⟨⟨Q, hQ⟩, rfl⟩⟩

theorem coe_subgroupMapAlongEquiv [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) (Q : Φ) :
    ((subgroupMapAlongEquiv W f Φ).toEquiv Q : ((W.map f)⁄K).toAffine.Point) =
      baseChangeSelfMapAlong W f Q.1 :=
  congrArg Subtype.val (AddEquiv.ofBijective_apply _ _ Q)

instance instFiniteSubgroupMapAlong [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    Finite (subgroupMapAlong W f Φ) :=
  Finite.of_equiv Φ (subgroupMapAlongEquiv W f Φ).toEquiv

theorem natCard_subgroupMapAlong [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) :
    Nat.card (subgroupMapAlong W f Φ) = Nat.card Φ :=
  (Nat.card_congr (subgroupMapAlongEquiv W f Φ).toEquiv).symm

theorem mem_subgroupMapAlong_iff [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) (P : W.toAffine.Point) :
    Affine.Point.equivBaseChangeSelf (W.map f).toAffine (P.mapAlong f f.injective) ∈
        subgroupMapAlong W f Φ ↔
      Affine.Point.equivBaseChangeSelf W.toAffine P ∈ Φ := by
  constructor
  · rintro ⟨Q, hQ, hEQ⟩
    rw [← baseChangeSelfMapAlong_equivBaseChangeSelf] at hEQ
    have := baseChangeSelfMapAlong_injective W f hEQ
    rwa [← this]
  · intro hP
    exact ⟨_, hP, baseChangeSelfMapAlong_equivBaseChangeSelf W f P⟩

theorem functionField_map_veluX [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    [W.IsElliptic] (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    Affine.FunctionField.map W.toAffine f (Affine.veluX W.toAffine Φ) =
      Affine.veluX (W.map f).toAffine (subgroupMapAlong W f Φ) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let _ : Fintype (subgroupMapAlong W f Φ) := Fintype.ofFinite _
  rw [Affine.veluX_def, Affine.veluX_def, map_sub, map_sum,
    Affine.FunctionField.map_algebraMap, map_sum]
  congr 1
  · refine Fintype.sum_equiv (subgroupMapAlongEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_
    set P := (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1
    have hQ : Q.1 = Affine.Point.equivBaseChangeSelf W.toAffine P :=
      ((Affine.Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q.1).symm
    simp only [coe_subgroupMapAlongEquiv]
    rw [hQ, baseChangeSelfMapAlong_equivBaseChangeSelf, Affine.FunctionField.map_translation,
      Affine.FunctionField.map_genericX]
  · congr 1
    refine Fintype.sum_equiv (subgroupMapAlongEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_
    simp only [coe_subgroupMapAlongEquiv]
    exact (xCoord_baseChangeSelfMapAlong W f Q.1).symm

theorem functionField_map_veluY [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    [W.IsElliptic] (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    Affine.FunctionField.map W.toAffine f (Affine.veluY W.toAffine Φ) =
      Affine.veluY (W.map f).toAffine (subgroupMapAlong W f Φ) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let _ : Fintype (subgroupMapAlong W f Φ) := Fintype.ofFinite _
  rw [Affine.veluY_def, Affine.veluY_def, map_sub, map_sum,
    Affine.FunctionField.map_algebraMap, map_sum]
  congr 1
  · refine Fintype.sum_equiv (subgroupMapAlongEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_
    set P := (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q.1
    have hQ : Q.1 = Affine.Point.equivBaseChangeSelf W.toAffine P :=
      ((Affine.Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q.1).symm
    simp only [coe_subgroupMapAlongEquiv]
    rw [hQ, baseChangeSelfMapAlong_equivBaseChangeSelf, Affine.FunctionField.map_translation,
      Affine.FunctionField.map_genericY]
  · congr 1
    refine Fintype.sum_equiv (subgroupMapAlongEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_
    simp only [coe_subgroupMapAlongEquiv]
    exact (yCoord_baseChangeSelfMapAlong W f Q.1).symm

/-- **Base change of Vélu's quotient curve along any field homomorphism.** -/
theorem map_veluCurve_of_ringHom [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    [W.IsElliptic] (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    (Affine.veluCurve W.toAffine Φ).map f =
      Affine.veluCurve (W.map f).toAffine (subgroupMapAlong W f Φ) := by
  apply Affine.eq_veluCurve_of_equation
  have heq := (Affine.equation_veluX_veluY W.toAffine Φ).map
    (Affine.FunctionField.map W.toAffine f)
  rw [functionField_map_veluX, functionField_map_veluY] at heq
  have hmap : ((Affine.veluCurve W.toAffine Φ).map f).baseChange (W.map f).toAffine.FunctionField =
      ((Affine.veluCurve W.toAffine Φ).baseChange W.toAffine.FunctionField).map
        (Affine.FunctionField.map W.toAffine f) :=
    (Affine.FunctionField.map_map_algebraMap W.toAffine f
      (Affine.veluCurve W.toAffine Φ).toAffine).symm
  rwa [hmap]

/-- Equality of `j`-invariants for equal elliptic Weierstrass curves (handling dependent
`IsElliptic` instances). -/
theorem j_congr {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    (h : E₁ = E₂) : E₁.j = E₂.j := by
  subst h; rfl

theorem veluCurve_j_map_of_ringHom [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    [W.IsElliptic] (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    f (Affine.veluCurve W.toAffine Φ).j =
      (Affine.veluCurve (W.map f).toAffine (subgroupMapAlong W f Φ)).j :=
  (WeierstrassCurve.map_j (W := Affine.veluCurve W.toAffine Φ) f).symm.trans
    (j_congr (map_veluCurve_of_ringHom W f Φ))

/-! #### Explicit Vélu Point Map Over an Arbitrary Field -/

private lemma valuation_finset_sum_lt_one {L Γ₀ : Type*} [Ring L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {ι : Type*}
    (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, v (f i) < 1) :
    v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add v _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma mul_lt_one_of_lt_of_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b : Γ₀} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_mul' le_rfl hb).trans_lt (by rwa [mul_one])

private lemma pointPlace_valuation_genericX_sub_lt_one (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y : F} (h : W.Nonsingular x y) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.genericX W - algebraMap F W.FunctionField x) < 1 := by
  rw [← Affine.algebraMap_XClass W x, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem, Affine.CoordinateRing.pointPlace_asIdeal,
    Affine.CoordinateRing.XYIdeal]
  exact Ideal.subset_span (by simp)

private lemma pointPlace_valuation_genericY_sub_lt_one (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y : F} (h : W.Nonsingular x y) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.genericY W - algebraMap F W.FunctionField y) < 1 := by
  rw [← Affine.algebraMap_YClass W y, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem, Affine.CoordinateRing.pointPlace_asIdeal,
    Affine.CoordinateRing.XYIdeal]
  exact Ideal.subset_span (by simp)

private lemma valuation_algebraMap_le_one_of_pointPlace {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] {x y : F} (h : W.Equation x y) (c : F) :
    (Affine.CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap F W.FunctionField c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_le_one _ _

private lemma valuation_algebraMap_eq_one_of_ne_zero {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] {x y : F} (h : W.Equation x y) {c : F} (hc : c ≠ 0) :
    (Affine.CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap F W.FunctionField c) = 1 := by
  have h1 := valuation_algebraMap_le_one_of_pointPlace h c
  have h2 := valuation_algebraMap_le_one_of_pointPlace h c⁻¹
  rw [map_inv₀, map_inv₀] at h2
  have hne : (Affine.CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap F W.FunctionField c) ≠ 0 := by
    rw [Valuation.ne_zero_iff, Ne, ← map_zero (algebraMap F W.FunctionField)]
    exact (algebraMap F W.FunctionField).injective.ne hc
  exact le_antisymm h1 (by simpa [hne] using (inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2)

/-- If `X, Y ∈ W.FunctionField` approximate `x', y' ∈ F` at the place of a nonsingular point
`(x, y)` of `W`, then the Weierstrass equation of any curve `W'` evaluated at `(X, Y)` approximates
its evaluation at `(x', y')` at that place. -/
theorem valuation_equation_diff_lt_one {W : WeierstrassCurve.Affine F} [W.IsElliptic]
    {x y : F} (h : W.Nonsingular x y) (W' : WeierstrassCurve F)
    {X Y : W.FunctionField} {x' y' : F}
    (hX : (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (X - algebraMap F W.FunctionField x') < 1)
    (hY : (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Y - algebraMap F W.FunctionField y') < 1) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      ((Y ^ 2 + algebraMap F _ W'.a₁ * X * Y + algebraMap F _ W'.a₃ * Y -
          (X ^ 3 + algebraMap F _ W'.a₂ * X ^ 2 + algebraMap F _ W'.a₄ * X +
            algebraMap F _ W'.a₆)) -
        algebraMap F W.FunctionField
          (y' ^ 2 + W'.a₁ * x' * y' + W'.a₃ * y' -
            (x' ^ 3 + W'.a₂ * x' ^ 2 + W'.a₄ * x' + W'.a₆))) < 1 := by
  set v := (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
  set ι := algebraMap F W.FunctionField
  have hleF (c : F) : v (ι c) ≤ 1 := valuation_algebraMap_le_one_of_pointPlace h.1 c
  have hXle : v X ≤ 1 := by
    have : X = (X - ι x') + ι x' := by ring
    rw [this]; exact (Valuation.map_add v _ _).trans (max_le hX.le (hleF x'))
  have hYle : v Y ≤ 1 := by
    have : Y = (Y - ι y') + ι y' := by ring
    rw [this]; exact (Valuation.map_add v _ _).trans (max_le hY.le (hleF y'))
  have hid : (Y ^ 2 + ι W'.a₁ * X * Y + ι W'.a₃ * Y -
        (X ^ 3 + ι W'.a₂ * X ^ 2 + ι W'.a₄ * X + ι W'.a₆)) -
      ι (y' ^ 2 + W'.a₁ * x' * y' + W'.a₃ * y' -
        (x' ^ 3 + W'.a₂ * x' ^ 2 + W'.a₄ * x' + W'.a₆)) =
      (Y - ι y') * (Y + ι y' + ι W'.a₁ * X + ι W'.a₃) +
      (X - ι x') * (ι W'.a₁ * ι y' - (X ^ 2 + X * ι x' + ι x' ^ 2) -
        ι W'.a₂ * (X + ι x') - ι W'.a₄) := by
    simp only [map_sub, map_add, map_mul, map_pow]; ring
  rw [hid]
  have hmul_le {a b : W.FunctionField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' ha hb
  have hadd_le {a b : W.FunctionField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a + b) ≤ 1 :=
    (Valuation.map_add v a b).trans (max_le ha hb)
  have hsub_le {a b : W.FunctionField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a - b) ≤ 1 :=
    (Valuation.map_sub v a b).trans (max_le ha hb)
  have h1 : v (Y + ι y' + ι W'.a₁ * X + ι W'.a₃) ≤ 1 :=
    hadd_le (hadd_le (hadd_le hYle (hleF y')) (hmul_le (hleF W'.a₁) hXle)) (hleF W'.a₃)
  have h2 : v (ι W'.a₁ * ι y' - (X ^ 2 + X * ι x' + ι x' ^ 2) -
      ι W'.a₂ * (X + ι x') - ι W'.a₄) ≤ 1 := by
    refine hsub_le (hsub_le (hsub_le (hmul_le (hleF W'.a₁) (hleF y')) ?_)
      (hmul_le (hleF W'.a₂) (hadd_le hXle (hleF x')))) (hleF W'.a₄)
    exact hadd_le (hadd_le (by rw [map_pow]; exact pow_le_one' hXle 2) (hmul_le hXle (hleF x')))
      (by rw [map_pow]; exact pow_le_one' (hleF x') 2)
  refine (Valuation.map_add v _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hY h1
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hX h2

/-- The affine `x`-coordinate predicted by Vélu's formula at `P : W.Point`. -/
def veluImageX [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) : F :=
  ∑ Q : Φ, (Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
    Affine.Point.xCoord Q.1)

theorem veluImageX_def [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) :
    veluImageX W Φ P =
      ∑ Q : Φ, (Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
        Affine.Point.xCoord Q.1) := by
  rfl

/-- The affine `y`-coordinate predicted by Vélu's formula at `P : W.Point`. -/
def veluImageY [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) : F :=
  ∑ Q : Φ, (Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
    Affine.Point.yCoord Q.1)

theorem veluImageY_def [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) :
    veluImageY W Φ P =
      ∑ Q : Φ, (Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
        Affine.Point.yCoord Q.1) := by
  rfl

/-- The function-field Vélu `x`-coordinate agrees with `veluImageX` at every nonsingular point
outside the kernel `Φ`. -/
theorem veluX_sub_veluImageX_lt_one [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F}
    (h : W.Nonsingular x y) (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.veluX W Φ - algebraMap F W.FunctionField (veluImageX W Φ (.some x y h))) < 1 := by
  have hsum : Affine.veluX W Φ - algebraMap F W.FunctionField (veluImageX W Φ (.some x y h)) =
      ∑ Q : Φ, (Affine.translation W Q.1 (Affine.genericX W) -
        algebraMap F W.FunctionField
          (Affine.Point.xCoord (.some x y h + (Affine.Point.equivBaseChangeSelf W).symm Q.1))) := by
    rw [Affine.veluX_def, veluImageX]
    have hft : Fintype.ofFinite Φ = ‹Fintype Φ› := Subsingleton.elim _ _
    simp only [Finset.sum_sub_distrib, map_sub, map_sum]
    have h1 : @Finset.univ Φ (Fintype.ofFinite Φ) = @Finset.univ Φ ‹Fintype Φ› :=
      congrArg (@Finset.univ Φ) hft
    rw [h1]; ring
  rw [hsum]
  refine valuation_finset_sum_lt_one _ Finset.univ _ fun Q _ ↦ ?_
  set Q₀ := (Affine.Point.equivBaseChangeSelf W).symm Q.1
  have hne : (Affine.Point.some x y h : W.Point) + Q₀ ≠ 0 := by
    intro h0
    have hneg : Affine.Point.some x y h = -Q₀ := eq_neg_of_add_eq_zero_left h0
    apply hnot; rw [hneg, map_neg, AddEquiv.apply_symm_apply]; exact Φ.neg_mem Q.2
  obtain ⟨xQ, yQ, hQ, hPQ⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  rw [hPQ, Affine.Point.xCoord_some]
  have hsmul : Affine.translation W Q.1 •
      (Affine.pointEquivDegreeOnePlace W (.some xQ yQ hQ)).1 =
      (Affine.pointEquivDegreeOnePlace W (.some x y h)).1 := by
    have hQeq : Q.1 = Affine.Point.equivBaseChangeSelf W Q₀ :=
      ((Affine.Point.equivBaseChangeSelf W).apply_symm_apply Q.1).symm
    rw [hQeq, Affine.translation_smul_pointEquivDegreeOnePlace, ← hPQ, add_sub_cancel_right]
  have hval : ((Affine.pointEquivDegreeOnePlace W (.some x y h)).1).valuation
      (Affine.translation W Q.1 (Affine.genericX W) - algebraMap F W.FunctionField xQ) < 1 := by
    rw [← (Affine.translation W Q.1).commutes xQ, ← map_sub, ← hsmul, Place.valuation_smul_apply,
      Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
    exact pointPlace_valuation_genericX_sub_lt_one W hQ
  simpa [Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime] using hval

/-- The function-field Vélu `y`-coordinate agrees with `veluImageY` at every nonsingular point
outside the kernel `Φ`. -/
theorem veluY_sub_veluImageY_lt_one [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F}
    (h : W.Nonsingular x y) (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.veluY W Φ - algebraMap F W.FunctionField (veluImageY W Φ (.some x y h))) < 1 := by
  have hsum : Affine.veluY W Φ - algebraMap F W.FunctionField (veluImageY W Φ (.some x y h)) =
      ∑ Q : Φ, (Affine.translation W Q.1 (Affine.genericY W) -
        algebraMap F W.FunctionField
          (Affine.Point.yCoord (.some x y h + (Affine.Point.equivBaseChangeSelf W).symm Q.1))) := by
    rw [Affine.veluY_def, veluImageY]
    have hft : Fintype.ofFinite Φ = ‹Fintype Φ› := Subsingleton.elim _ _
    simp only [Finset.sum_sub_distrib, map_sub, map_sum]
    have h1 : @Finset.univ Φ (Fintype.ofFinite Φ) = @Finset.univ Φ ‹Fintype Φ› :=
      congrArg (@Finset.univ Φ) hft
    rw [h1]; ring
  rw [hsum]
  refine valuation_finset_sum_lt_one _ Finset.univ _ fun Q _ ↦ ?_
  set Q₀ := (Affine.Point.equivBaseChangeSelf W).symm Q.1
  have hne : (Affine.Point.some x y h : W.Point) + Q₀ ≠ 0 := by
    intro h0
    have hneg : Affine.Point.some x y h = -Q₀ := eq_neg_of_add_eq_zero_left h0
    apply hnot; rw [hneg, map_neg, AddEquiv.apply_symm_apply]; exact Φ.neg_mem Q.2
  obtain ⟨xQ, yQ, hQ, hPQ⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  rw [hPQ, Affine.Point.yCoord_some]
  have hsmul : Affine.translation W Q.1 •
      (Affine.pointEquivDegreeOnePlace W (.some xQ yQ hQ)).1 =
      (Affine.pointEquivDegreeOnePlace W (.some x y h)).1 := by
    have hQeq : Q.1 = Affine.Point.equivBaseChangeSelf W Q₀ :=
      ((Affine.Point.equivBaseChangeSelf W).apply_symm_apply Q.1).symm
    rw [hQeq, Affine.translation_smul_pointEquivDegreeOnePlace, ← hPQ, add_sub_cancel_right]
  have hval : ((Affine.pointEquivDegreeOnePlace W (.some x y h)).1).valuation
      (Affine.translation W Q.1 (Affine.genericY W) - algebraMap F W.FunctionField yQ) < 1 := by
    rw [← (Affine.translation W Q.1).commutes yQ, ← map_sub, ← hsmul, Place.valuation_smul_apply,
      Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
    exact pointPlace_valuation_genericY_sub_lt_one W hQ
  simpa [Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime] using hval

/-- Off `Φ`, Vélu's coordinate sums define a nonsingular point of `veluCurve W Φ` over any field. -/
theorem nonsingular_veluImage [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F} (h : W.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.veluCurve W Φ).toAffine.Nonsingular
      (veluImageX W Φ (.some x y h)) (veluImageY W Φ (.some x y h)) := by
  have heq := Affine.equation_veluX_veluY W Φ
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have hsub : (Affine.veluY W Φ) ^ 2 +
      algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₁ * Affine.veluX W Φ * Affine.veluY W Φ +
      algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₃ * Affine.veluY W Φ -
      ((Affine.veluX W Φ) ^ 3 +
        algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₂ * (Affine.veluX W Φ) ^ 2 +
        algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₄ * Affine.veluX W Φ +
        algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₆) = 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using
      sub_eq_zero.mpr heq
  have hlt := valuation_equation_diff_lt_one h (Affine.veluCurve W Φ)
    (veluX_sub_veluImageX_lt_one W Φ h hnot) (veluY_sub_veluImageY_lt_one W Φ h hnot)
  rw [hsub, zero_sub, Valuation.map_neg] at hlt
  have hzero : veluImageY W Φ (.some x y h) ^ 2 +
      (Affine.veluCurve W Φ).a₁ * veluImageX W Φ (.some x y h) * veluImageY W Φ (.some x y h) +
      (Affine.veluCurve W Φ).a₃ * veluImageY W Φ (.some x y h) -
      (veluImageX W Φ (.some x y h) ^ 3 +
        (Affine.veluCurve W Φ).a₂ * veluImageX W Φ (.some x y h) ^ 2 +
        (Affine.veluCurve W Φ).a₄ * veluImageX W Φ (.some x y h) +
        (Affine.veluCurve W Φ).a₆) = 0 := by
    by_contra hc
    rw [valuation_algebraMap_eq_one_of_ne_zero h.1 hc] at hlt
    exact lt_irrefl 1 hlt
  refine ((Affine.veluCurve W Φ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (Affine.veluCurve W Φ).isUnit_Δ.ne_zero).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  exact sub_eq_zero.mp hzero

private theorem isEquiv_comap_veluIsogeny_some [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F}
    (h : W.Nonsingular x y) (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (((Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField).comap
      (Affine.veluIsogeny W Φ).fieldPullback.toRingHom).IsEquiv
        ((Affine.CoordinateRing.pointPlace
          (nonsingular_veluImage W Φ h hnot).1).valuation
            (Affine.veluCurve W Φ).toAffine.FunctionField) := by
  set x' := veluImageX W Φ (.some x y h)
  set y' := veluImageY W Φ (.some x y h)
  set h' := nonsingular_veluImage W Φ h hnot
  let v := (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
  set u := v.comap (Affine.veluIsogeny W Φ).fieldPullback.toRingHom with hudef
  have hXlt : v (Affine.veluX W Φ - algebraMap F W.FunctionField x') < 1 :=
    veluX_sub_veluImageX_lt_one W Φ h hnot
  have hYlt : v (Affine.veluY W Φ - algebraMap F W.FunctionField y') < 1 :=
    veluY_sub_veluImageY_lt_one W Φ h hnot
  have hle : ∀ r : (Affine.veluCurve W Φ).toAffine.CoordinateRing,
      u (algebraMap (Affine.veluCurve W Φ).toAffine.CoordinateRing
        (Affine.veluCurve W Φ).toAffine.FunctionField r) ≤ 1 := by
    refine Valuation.algebraMap_coordinateRing_le_one u ?_
    rw [hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← Affine.genericX_eq_algebraMap, Affine.fieldPullback_veluIsogeny_genericX]
    have : Affine.veluX W Φ = (Affine.veluX W Φ - algebraMap F _ x') + algebraMap F _ x' := by ring
    rw [this]
    exact (Valuation.map_add v _ _).trans
      (max_le hXlt.le (valuation_algebraMap_le_one_of_pointPlace h.1 x'))
  set z := algebraMap (Affine.veluCurve W Φ).toAffine.CoordinateRing
    (Affine.veluCurve W Φ).toAffine.FunctionField
    (Affine.CoordinateRing.XClass (Affine.veluCurve W Φ).toAffine x')
  have huz : u z = v (Affine.veluX W Φ - algebraMap F W.FunctionField x') := by
    rw [hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [z, Affine.algebraMap_XClass, map_sub, Affine.fieldPullback_veluIsogeny_genericX,
      AlgHom.commutes]
  have hz0 : u z ≠ 0 := by
    rw [huz, Valuation.ne_zero_iff]
    intro h0
    have htr := Affine.transcendental_veluX W Φ
    rw [sub_eq_zero.mp h0] at htr
    exact htr (isAlgebraic_algebraMap x')
  have : u.IsNontrivial := ⟨z, hz0, (huz ▸ hXlt).ne⟩
  obtain ⟨Q, hQu, hQmem⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one
    (Affine.veluCurve W Φ).toAffine.CoordinateRing u hle
  have hmemX : Affine.CoordinateRing.XClass (Affine.veluCurve W Φ).toAffine x' ∈ Q.asIdeal := by
    rw [hQmem]; exact huz ▸ hXlt
  have hmemY : Affine.CoordinateRing.YClass (Affine.veluCurve W Φ).toAffine (Polynomial.C y') ∈
      Q.asIdeal := by
    rw [hQmem, hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [Affine.algebraMap_YClass, map_sub, Affine.fieldPullback_veluIsogeny_genericY,
      AlgHom.commutes]
    exact hYlt
  have hQeq : Q = Affine.CoordinateRing.pointPlace h'.1 :=
    Affine.CoordinateRing.eq_pointPlace_of_mem_asIdeal h'.1 hmemX hmemY
  exact hQeq ▸ hQu.symm

/-- Over a separably closed field, `(veluIsogeny W Φ).toPointHom` agrees off `Φ` with Vélu's
coordinate sums. -/
theorem veluIsogeny_toPointHom_some [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F}
    (h : W.Nonsingular x y) (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.veluIsogeny W Φ).toPointHom (.some x y h) =
      .some (veluImageX W Φ (.some x y h)) (veluImageY W Φ (.some x y h))
        (nonsingular_veluImage W Φ h hnot) :=
  (Affine.veluIsogeny W Φ).toPointHom_some_eq_some_of_isEquiv_comap_pointPlace h
    (nonsingular_veluImage W Φ h hnot) (isEquiv_comap_veluIsogeny_some W Φ h hnot)

private def veluImagePointFun [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (P : W.toAffine.Point) :
    (Affine.veluCurve W.toAffine Φ).toAffine.Point := by
  classical
  letI : Fintype Φ := Fintype.ofFinite Φ
  exact match P with
  | .zero => 0
  | .some x y h =>
    if hmem : Affine.Point.equivBaseChangeSelf W.toAffine (.some x y h) ∈ Φ then 0
    else .some (veluImageX W.toAffine Φ (.some x y h)) (veluImageY W.toAffine Φ (.some x y h))
      (nonsingular_veluImage W.toAffine Φ h hmem)

private theorem veluImagePointFun_eq_toPointHom [DecidableEq F] [IsSepClosed F]
    (W : WeierstrassCurve F) [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (P : W.toAffine.Point) :
    veluImagePointFun W Φ P = (Affine.veluIsogeny W.toAffine Φ).toPointHom P := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero]; rfl
  | some x y h =>
    dsimp only [veluImagePointFun]
    split_ifs with hmem
    · symm
      rw [← Isogeny.mem_ker_iff_toPointHom_eq_zero, Affine.ker_veluIsogeny]
      exact hmem
    · exact (veluIsogeny_toPointHom_some W.toAffine Φ h hmem).symm

private lemma cast_point_zero {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) :
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) h) (0 : W₁.toAffine.Point) =
      0 := by
  subst h; rfl

private lemma cast_point_some {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) {x y : K}
    (hns : W₁.toAffine.Nonsingular x y) :
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) h)
        (Affine.Point.some x y hns) =
      Affine.Point.some x y (h ▸ hns) := by
  subst h; rfl

private theorem mapAlong_veluImagePointFun [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] (f : F →+* K)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (P : W.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point)
        (map_veluCurve_of_ringHom W f Φ))
      ((veluImagePointFun W Φ P).mapAlong f f.injective) =
      veluImagePointFun (W.map f) (subgroupMapAlong W f Φ) (P.mapAlong f f.injective) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let _ : Fintype (subgroupMapAlong W f Φ) := Fintype.ofFinite _
  cases P with
  | zero =>
    dsimp only [veluImagePointFun]
    rw [← Affine.Point.zero_def, Affine.Point.mapAlong_zero, Affine.Point.mapAlong_zero,
      cast_point_zero (map_veluCurve_of_ringHom W f Φ)]
  | some x y h =>
    dsimp only [veluImagePointFun]
    rw [Affine.Point.mapAlong_some f f.injective h]
    by_cases hmem : Affine.Point.equivBaseChangeSelf W.toAffine (.some x y h) ∈ Φ
    · have hmem' : Affine.Point.equivBaseChangeSelf (W.map f).toAffine
          (.some (f x) (f y) ((Affine.map_nonsingular W.toAffine f.injective x y).mpr h)) ∈
          subgroupMapAlong W f Φ := by
        rw [← Affine.Point.mapAlong_some f f.injective h]
        exact (mem_subgroupMapAlong_iff W f Φ _).mpr hmem
      simp only [hmem, hmem', ↓reduceDIte, Affine.Point.mapAlong_zero]
      exact cast_point_zero (map_veluCurve_of_ringHom W f Φ)
    · have hmem' : Affine.Point.equivBaseChangeSelf (W.map f).toAffine
          (.some (f x) (f y) ((Affine.map_nonsingular W.toAffine f.injective x y).mpr h)) ∉
          subgroupMapAlong W f Φ := by
        rw [← Affine.Point.mapAlong_some f f.injective h]
        exact mt (mem_subgroupMapAlong_iff W f Φ _).mp hmem
      simp only [hmem, hmem', ↓reduceDIte, Affine.Point.mapAlong_some]
      rw [cast_point_some (map_veluCurve_of_ringHom W f Φ), Affine.Point.some.injEq]
      have hx : f (veluImageX W.toAffine Φ (.some x y h)) =
          veluImageX (W.map f).toAffine (subgroupMapAlong W f Φ)
            ((Affine.Point.some x y h).mapAlong f f.injective) := by
        unfold veluImageX
        rw [map_sum]
        refine Fintype.sum_equiv (subgroupMapAlongEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_
        rw [map_sub, ← Affine.Point.xCoord_mapAlong f f.injective, Affine.Point.mapAlong_add]
        simp only [coe_subgroupMapAlongEquiv]
        congr 2
        · congr 1
          simp [baseChangeSelfMapAlong]
        · exact (xCoord_baseChangeSelfMapAlong W f Q.1).symm
      have hy : f (veluImageY W.toAffine Φ (.some x y h)) =
          veluImageY (W.map f).toAffine (subgroupMapAlong W f Φ)
            ((Affine.Point.some x y h).mapAlong f f.injective) := by
        unfold veluImageY
        rw [map_sum]
        refine Fintype.sum_equiv (subgroupMapAlongEquiv W f Φ).toEquiv _ _ fun Q ↦ ?_
        rw [map_sub]
        have hy_map (R : W.toAffine.Point) :
            f (Affine.Point.yCoord R) = Affine.Point.yCoord (R.mapAlong f f.injective) := by
          cases R with
          | zero => simp [← Affine.Point.zero_def]
          | some rx ry hr => simp [Affine.Point.mapAlong_some]
        rw [hy_map, Affine.Point.mapAlong_add]
        simp only [coe_subgroupMapAlongEquiv]
        congr 2
        · congr 1
          simp [baseChangeSelfMapAlong]
        · exact (yCoord_baseChangeSelfMapAlong W f Q.1).symm
      exact ⟨by simpa [Affine.Point.mapAlong_some f f.injective h] using hx,
        by simpa [Affine.Point.mapAlong_some f f.injective h] using hy⟩

/-- **Explicit Vélu quotient point homomorphism** `W(F) →+ (W / Φ)(F)` over an arbitrary field `F`,
requiring no separable closure hypothesis. -/
def veluImagePoint [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    W.toAffine.Point →+ (Affine.veluCurve W.toAffine Φ).toAffine.Point where
  toFun := veluImagePointFun W Φ
  map_zero' := rfl
  map_add' P₁ P₂ := by
    classical
    let Ω := AlgebraicClosure F
    let ι : F →+* Ω := algebraMap F Ω
    let hV := map_veluCurve_of_ringHom W ι Φ
    let eCast : ((Affine.veluCurve W.toAffine Φ).map ι).toAffine.Point ≃+
        (Affine.veluCurve (W.map ι).toAffine (subgroupMapAlong W ι Φ)).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV
    apply Affine.Point.mapAlong_injective ι ι.injective
    apply eCast.injective
    rw [Affine.Point.mapAlong_add, map_add]
    change cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) _ =
      cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) _ +
      cast (congrArg (fun V : WeierstrassCurve Ω ↦ V.toAffine.Point) hV) _
    rw [mapAlong_veluImagePointFun, mapAlong_veluImagePointFun, mapAlong_veluImagePointFun,
      veluImagePointFun_eq_toPointHom, veluImagePointFun_eq_toPointHom,
      veluImagePointFun_eq_toPointHom, Affine.Point.mapAlong_add, map_add]

/-- Over a separably closed field, `veluImagePoint` agrees with `Isogeny.toPointHom`. -/
theorem veluImagePoint_eq_toPointHom [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve F)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (P : W.toAffine.Point) :
    veluImagePoint W Φ P = (Affine.veluIsogeny W.toAffine Φ).toPointHom P :=
  veluImagePointFun_eq_toPointHom W Φ P

/-- Over ANY field `F`, `veluImagePoint` agrees with `Isogeny.Hom.pointMap` of `veluIsogeny`. -/
theorem veluImagePoint_eq_pointMap [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (P : W.toAffine.Point) :
    veluImagePoint W Φ P =
      (Isogeny.Hom.ofIsogeny (Affine.veluIsogeny W.toAffine Φ)).pointMap P := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let φ := Affine.veluIsogeny W.toAffine Φ
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero, Isogeny.Hom.pointMap_zero]
  | some x y h =>
    change veluImagePointFun W Φ (.some x y h) = (Isogeny.Hom.ofIsogeny φ).pointMap (.some x y h)
    dsimp only [veluImagePointFun]
    split_ifs with hmem
    · symm
      let _ := φ.fieldPullback.toRingHom.toAlgebra
      have := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
      have := φ.finiteDimensional_functionField fun _ ↦ rfl
      rw [Isogeny.Hom.pointMap_ofIsogeny_eq_iff_restrict]
      set σ := Affine.translation W.toAffine
        (Affine.Point.equivBaseChangeSelf W.toAffine (.some x y h))
      have hker : Affine.Point.equivBaseChangeSelf W.toAffine (.some x y h) ∈ φ.ker := by
        rwa [Affine.ker_veluIsogeny]
      have hfix : ∀ z : (Affine.veluCurve W.toAffine Φ).toAffine.FunctionField,
          σ.symm (algebraMap _ W.toAffine.FunctionField z) =
            algebraMap _ W.toAffine.FunctionField z := fun z ↦
        σ.symm_apply_eq.mpr (Isogeny.mem_ker_iff.mp hker _ ⟨z, rfl⟩).symm
      have hres : ∀ v : Place F W.toAffine.FunctionField,
          (σ • v).restrict F (Affine.veluCurve W.toAffine Φ).toAffine.FunctionField =
            v.restrict F (Affine.veluCurve W.toAffine Φ).toAffine.FunctionField := fun v ↦ by
        rw [Place.restrict_eq_iff_isEquiv_comap]
        have heq : (σ • v).valuation.comap
            (algebraMap (Affine.veluCurve W.toAffine Φ).toAffine.FunctionField
              W.toAffine.FunctionField) =
            v.valuation.comap
              (algebraMap (Affine.veluCurve W.toAffine Φ).toAffine.FunctionField
                W.toAffine.FunctionField) :=
          Valuation.ext fun z ↦ by
            rw [Valuation.comap_apply, Valuation.comap_apply, Place.valuation_smul, hfix]
        rw [heq]
        exact (Place.restrict_eq_iff_isEquiv_comap F _ v _).mp rfl
      rw [← hres (W.toAffine.pointEquivDegreeOnePlace (.some x y h)).1,
        Affine.translation_smul_pointEquivDegreeOnePlace, sub_self]
      exact (Isogeny.Hom.pointMap_ofIsogeny_eq_iff_restrict φ).mp (Isogeny.Hom.pointMap_zero _)
    · symm
      apply Isogeny.Hom.pointMap_ofIsogeny_of_isEquiv
      rw [Affine.coe_pointEquivDegreeOnePlace_some, Affine.coe_pointEquivDegreeOnePlace_some,
        Place.valuation_ofPrime, Place.valuation_ofPrime]
      exact isEquiv_comap_veluIsogeny_some W.toAffine Φ h hmem

theorem mapAlong_veluImagePoint [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
    [W.IsElliptic] (f : F →+* K) (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]
    (P : W.toAffine.Point) :
    cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point)
        (map_veluCurve_of_ringHom W f Φ))
      ((veluImagePoint W Φ P).mapAlong f f.injective) =
      veluImagePoint (W.map f) (subgroupMapAlong W f Φ) (P.mapAlong f f.injective) :=
  mapAlong_veluImagePointFun W f Φ P

theorem veluImagePoint_eq_zero_iff [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] (P : W.toAffine.Point) :
    veluImagePoint W Φ P = 0 ↔ Affine.Point.equivBaseChangeSelf W.toAffine P ∈ Φ := by
  classical
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero, map_zero]
    exact ⟨fun _ ↦ Φ.zero_mem, fun _ ↦ rfl⟩
  | some x y h =>
    change veluImagePointFun W Φ (.some x y h) = 0 ↔ _
    dsimp only [veluImagePointFun]
    split_ifs with hmem
    · exact ⟨fun _ ↦ hmem, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ absurd h0 (by simp), fun h0 ↦ absurd h0 hmem⟩

/-- A point of exact order `L` maps under `veluImagePoint W Φ` to a point of exact order `L`
whenever `Nat.Coprime L (Nat.card Φ)`. -/
theorem addOrderOf_veluImagePoint_of_coprime [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] {P : W.toAffine.Point}
    {L : ℕ} (hP : addOrderOf P = L) (hcop : Nat.Coprime L (Nat.card Φ)) :
    addOrderOf (veluImagePoint W Φ P) = L := by
  apply Nat.dvd_antisymm
  · rw [← hP]; exact addOrderOf_map_dvd (veluImagePoint W Φ) P
  · rw [← hP, addOrderOf_dvd_iff_nsmul_eq_zero]
    have h0 : addOrderOf (veluImagePoint W Φ P) • veluImagePoint W Φ P = 0 :=
      addOrderOf_nsmul_eq_zero _
    rw [← map_nsmul, veluImagePoint_eq_zero_iff] at h0
    have hcard : Nat.card Φ • (addOrderOf (veluImagePoint W Φ P) •
        Affine.Point.equivBaseChangeSelf W.toAffine P) = 0 := by
      have hsub := congrArg Subtype.val (card_nsmul_eq_zero' (G := Φ) (x := ⟨_, h0⟩))
      simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero, map_nsmul] using hsub
    rw [← mul_nsmul, mul_comm, ← map_nsmul,
      ← map_zero (Affine.Point.equivBaseChangeSelf W.toAffine)] at hcard
    have hdvd : L ∣ Nat.card Φ * addOrderOf (veluImagePoint W Φ P) := by
      rw [← hP, addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (Affine.Point.equivBaseChangeSelf W.toAffine).injective hcard
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hP.symm ▸ hcop.dvd_of_dvd_mul_left hdvd)

/-- `Isogeny.Hom.pointMap` of a variable-change isogeny is the inverse of `equivVariableChange`. -/
theorem pointMap_variableChangeIsogeny [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (C : VariableChange F) (hC : C • W₁ = W₂)
    (P : W₁.toAffine.Point) :
    (Isogeny.Hom.ofIsogeny (Isogeny.variableChangeIsogeny (W₁ := W₁.toAffine)
        (W₂ := W₂.toAffine) C (congrArg WeierstrassCurve.toAffine hC))).pointMap P =
      cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hC)
        ((Affine.Point.equivVariableChange W₁ C).symm P) := by
  subst hC
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, Isogeny.Hom.pointMap_zero,
      Affine.Point.equivVariableChange_symm_zero]
    rfl
  | some x y h =>
    rw [cast_eq, Isogeny.Hom.pointMap_eq_iff, Isogeny.Hom.tautologicalPoint_ofIsogeny,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.tautologicalPoint_variableChangePullback,
      Affine.genericPoint_eq_some, WeierstrassCurve.pointEquivVariableChange_symm_some,
      Affine.Point.equivVariableChange_symm_some, Affine.Point.equivBaseChangeSelf_some,
      Affine.some_sub_baseChange_mem_polePoints_iff, Affine.coe_pointEquivDegreeOnePlace_some]
    have hinv : (C.baseChange W₁.toAffine.FunctionField)⁻¹ =
        C⁻¹.baseChange W₁.toAffine.FunctionField :=
      (map_inv (VariableChange.mapHom (algebraMap F W₁.toAffine.FunctionField)) C).symm
    let v := (Place.ofPrime F W₁.toAffine.FunctionField
      (Affine.CoordinateRing.pointPlace h.1)).valuation
    have hvX : v (Affine.genericX W₁.toAffine - algebraMap F _ x) < 1 :=
      Affine.valuation_pointPlace_genericX_sub_lt_one W₁.toAffine h.1
    have hvY : v (Affine.genericY W₁.toAffine - algebraMap F _ y) < 1 :=
      Affine.valuation_pointPlace_genericY_sub_lt_one W₁.toAffine h.1
    have hvc (c : F) : v (algebraMap F W₁.toAffine.FunctionField c) ≤ 1 :=
      Valuation.IsTrivialOn.valuation_algebraMap_le_one v c
    rw [hinv]
    simp only [VariableChange.baseChange, VariableChange.map_u, VariableChange.map_r,
      VariableChange.map_s, VariableChange.map_t, Units.coe_map, MonoidHom.coe_ofClass,
      map_add, map_mul, map_pow]
    constructor
    · have hsub : (algebraMap F W₁.toAffine.FunctionField (C⁻¹.u : F)) ^ 2 *
            Affine.genericX W₁.toAffine + algebraMap F _ C⁻¹.r -
          ((algebraMap F _ (C⁻¹.u : F)) ^ 2 * algebraMap F _ x + algebraMap F _ C⁻¹.r) =
          algebraMap F _ ((C⁻¹.u : F) ^ 2) *
            (Affine.genericX W₁.toAffine - algebraMap F _ x) := by
        rw [map_pow]; ring
      rw [hsub, map_mul]
      exact (mul_le_of_le_one_left zero_le (hvc _)).trans_lt hvX
    · have hsub : (algebraMap F W₁.toAffine.FunctionField (C⁻¹.u : F)) ^ 3 *
            Affine.genericY W₁.toAffine +
          (algebraMap F _ (C⁻¹.u : F)) ^ 2 * algebraMap F _ C⁻¹.s *
            Affine.genericX W₁.toAffine + algebraMap F _ C⁻¹.t -
          ((algebraMap F _ (C⁻¹.u : F)) ^ 3 * algebraMap F _ y +
            (algebraMap F _ (C⁻¹.u : F)) ^ 2 * algebraMap F _ C⁻¹.s * algebraMap F _ x +
            algebraMap F _ C⁻¹.t) =
          algebraMap F _ ((C⁻¹.u : F) ^ 3) *
            (Affine.genericY W₁.toAffine - algebraMap F _ y) +
          algebraMap F _ ((C⁻¹.u : F) ^ 2 * C⁻¹.s) *
            (Affine.genericX W₁.toAffine - algebraMap F _ x) := by
        rw [map_mul, map_pow, map_pow]; ring
      rw [hsub]
      refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (hvc _)).trans_lt hvY
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (hvc _)).trans_lt hvX

/-- Variable-change covariance of Vélu quotients and `veluImagePoint`: if `V • W₁ = W₂` matches
finite subgroups `Φ₁ ↔ Φ₂`, then there is a variable change `D • (W₁/Φ₁) = W₂/Φ₂` intertwining
`veluImagePoint W₁ Φ₁` and `veluImagePoint W₂ Φ₂` on all `F`-rational points. -/
theorem exists_variableChange_veluCurve_and_imagePoint [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (V : VariableChange F) (hV : V • W₁ = W₂)
    (Φ₁ : AddSubgroup (W₁⁄F).toAffine.Point) [Finite Φ₁]
    (Φ₂ : AddSubgroup (W₂⁄F).toAffine.Point) [Finite Φ₂]
    (hΦ : ∀ P : (W₁⁄F).toAffine.Point,
      cast (congrArg (fun E : WeierstrassCurve F ↦ (E⁄F).toAffine.Point) hV)
        ((W₁.toAffine.pointEquivVariableChange F V).symm P) ∈ Φ₂ ↔ P ∈ Φ₁) :
    ∃ D : VariableChange F, ∃ hD : D • Affine.veluCurve W₁.toAffine Φ₁ =
      Affine.veluCurve W₂.toAffine Φ₂,
      ∀ P : W₁.toAffine.Point,
        cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hD)
          ((Affine.Point.equivVariableChange (Affine.veluCurve W₁.toAffine Φ₁) D).symm
            (veluImagePoint W₁ Φ₁ P)) =
          veluImagePoint W₂ Φ₂
            (cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hV)
              ((Affine.Point.equivVariableChange W₁ V).symm P)) := by
  subst hV
  let φ₁ := Affine.veluIsogeny W₁.toAffine Φ₁
  let ιV := Isogeny.variableChangeIsogeny (W₁ := W₁.toAffine) (W₂ := (V • W₁).toAffine) V rfl
  let φ₂ := (Affine.veluIsogeny (V • W₁).toAffine Φ₂).comp ιV
  have hker₂ : φ₂.ker = Φ₁ := by
    ext P
    rw [Isogeny.mem_ker_iff, Isogeny.comp_fieldPullback]
    have hconj :=
      Affine.translation_comp_fieldPullback_variableChangeIsogeny (W₁ := W₁.toAffine) V P
    have hiff : (∀ z ∈ (ιV.fieldPullback.comp
          (Affine.veluIsogeny (V • W₁).toAffine Φ₂).fieldPullback).fieldRange,
          Affine.translation W₁.toAffine P z = z) ↔
        ∀ y ∈ (Affine.veluIsogeny (V • W₁).toAffine Φ₂).fieldPullback.fieldRange,
          Affine.translation (V • W₁).toAffine
            ((W₁.toAffine.pointEquivVariableChange F V).symm P) y = y := by
      constructor
      · intro h y hy
        obtain ⟨w, rfl⟩ := hy
        have hz := h (ιV.fieldPullback ((Affine.veluIsogeny (V • W₁).toAffine Φ₂).fieldPullback w))
          ⟨w, rfl⟩
        have hcomp :=
          AlgHom.congr_fun hconj ((Affine.veluIsogeny (V • W₁).toAffine Φ₂).fieldPullback w)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
        exact ιV.fieldPullback.injective (hcomp.symm.trans hz)
      · rintro h _ ⟨w, rfl⟩
        have hy := h _ ⟨w, rfl⟩
        have hcomp :=
          AlgHom.congr_fun hconj ((Affine.veluIsogeny (V • W₁).toAffine Φ₂).fieldPullback w)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
        exact hcomp.trans (congrArg ιV.fieldPullback hy)
    rw [hiff, ← Isogeny.mem_ker_iff, Affine.ker_veluIsogeny]
    exact hΦ P
  have hcard_eq : Nat.card Φ₂ = Nat.card Φ₁ := by
    refine Nat.card_congr
      { toFun := fun Q ↦
          ⟨W₁.toAffine.pointEquivVariableChange F V Q.1, (hΦ _).mp (by simp)⟩
        invFun := fun P ↦ ⟨(W₁.toAffine.pointEquivVariableChange F V).symm P.1, (hΦ P.1).mpr P.2⟩
        left_inv := fun Q ↦ Subtype.ext (by simp)
        right_inv := fun P ↦ Subtype.ext (by simp) }
  obtain ⟨χ, hχ, -⟩ := (Affine.existsUnique_comp_veluIsogeny_eq_iff_le_ker W₁.toAffine Φ₁ φ₂).mpr
    hker₂.ge
  have hdeg : χ.degree * φ₁.degree = φ₁.degree := by
    rw [← Isogeny.degree_comp, hχ, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny,
      mul_one, Affine.degree_veluIsogeny, Affine.degree_veluIsogeny, hcard_eq]
  obtain ⟨D, hD, hχ_eq⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one χ
    ((mul_eq_right₀ φ₁.degree_ne_zero).mp hdeg)
  have hDcurve : D • Affine.veluCurve W₁.toAffine Φ₁ = Affine.veluCurve (V • W₁).toAffine Φ₂ := hD
  refine ⟨D, hDcurve, fun P ↦ ?_⟩
  have hcomp_iso : (Isogeny.variableChangeIsogeny
      (W₁ := (Affine.veluCurve W₁.toAffine Φ₁).toAffine)
      (W₂ := (Affine.veluCurve (V • W₁).toAffine Φ₂).toAffine) D hD).comp φ₁ = φ₂ := by
    rw [hχ_eq, hχ]
  have hpm := congrArg (fun ψ : Isogeny W₁.toAffine (Affine.veluCurve (V • W₁).toAffine Φ₂).toAffine
      ↦ (Isogeny.Hom.ofIsogeny ψ).pointMap P) hcomp_iso
  simp only [φ₂, ← Isogeny.Hom.ofIsogeny_comp_ofIsogeny, Isogeny.Hom.comp_pointMap] at hpm
  rw [← veluImagePoint_eq_pointMap W₁ Φ₁ P,
    pointMap_variableChangeIsogeny D hDcurve (veluImagePoint W₁ Φ₁ P),
    pointMap_variableChangeIsogeny V rfl P,
    ← veluImagePoint_eq_pointMap (V • W₁) Φ₂] at hpm
  exact hpm

/-- **Variable-change covariance of `veluCurve`'s `j`-invariant** over an arbitrary field `F`. -/
theorem veluCurve_j_eq_of_variableChange [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (V : VariableChange F) (hV : V • W₁ = W₂)
    (Φ₁ : AddSubgroup (W₁⁄F).toAffine.Point) [Finite Φ₁]
    (Φ₂ : AddSubgroup (W₂⁄F).toAffine.Point) [Finite Φ₂]
    (hΦ : ∀ P : (W₁⁄F).toAffine.Point,
      cast (congrArg (fun E : WeierstrassCurve F ↦ (E⁄F).toAffine.Point) hV)
        ((W₁.toAffine.pointEquivVariableChange F V).symm P) ∈ Φ₂ ↔ P ∈ Φ₁) :
    (Affine.veluCurve W₂.toAffine Φ₂).j = (Affine.veluCurve W₁.toAffine Φ₁).j := by
  obtain ⟨D, hDcurve, -⟩ := exists_variableChange_veluCurve_and_imagePoint V hV Φ₁ Φ₂ hΦ
  exact (j_congr hDcurve).symm.trans (WeierstrassCurve.variableChange_j _ D)

end VeluAlgebra

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
