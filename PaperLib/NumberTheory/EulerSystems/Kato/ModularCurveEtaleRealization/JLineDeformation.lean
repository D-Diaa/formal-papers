/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspFormalAlgebra

import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
import TauCeti.AlgebraicGeometry.ModularCurve.YOne

/-!
# Universal `j`-Curve and Dual-Number Deformation Rigidity on `Y₁(L)`

For every integer level `L ≥ 4`, this module establishes in all characteristics (including
characteristics `2` and `3`) the infinitesimal deformation theory of the fine affine modular curve
`Y₁(L)` away from `j * (j - 1728)`:

1. **Universal `j`-curve `stdJCurve`**: over any commutative ring `S` in which `j` and `j - 1728`
   are units, the elliptic Weierstrass curve `y² + x y = x³ - 36 (j - 1728)⁻¹ x - (j - 1728)⁻¹`
   has `c₄ = j (j - 1728)⁻¹`, `Δ = j² (j - 1728)⁻³`, and `j`-invariant `j`.
2. **All-characteristic dual-number deformation rigidity**
   (`exists_variableChange_stdJCurve_dualNumber`): over `DualNumber Ω` for any field `Ω`, any
   first-order deformation of `stdJCurve j₀` (`j₀ ∉ {0, 1728}`) with constant `j`-invariant `j₀`
   is isomorphic to the constant curve via an explicit admissible variable change with determinant
   `j₀ / (j₀ - 1728) ∈ Ωˣ`.
3. **Dual-number point lifting and constant-`j` rigidity on `Y₁(L)`**:
   - `exists_dualNumber_lift_j_add_eps`: deforming `j₀ ↦ j₀ + ε` and lifting an exact-order-`L`
     point along the étale naive level-`L` scheme produces a nonconstant dual-number point of
     `Y₁(L)_Ω`.
   - `dualNumber_eq_const_of_j_const`: every dual-number point of `Y₁(L)_Ω` with constant
     `j`-invariant `j₀ ∉ {0, 1728}` is constant.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), §§2.2, 4.7, 8.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics **349**, Springer (1973), II–IV.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM **106**, Springer (2009),
  Chapter III.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open TauCeti TauCeti.AlgebraicGeometry
open scoped DualNumber

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. Universal `j`-Curve and Dual-Number Deformation Rigidity -/

section StdJCurve

/-- Over any commutative ring `S` in which `j` and `j - 1728` are units, the explicit elliptic
Weierstrass curve `y² + x y = x³ - 36 (j - 1728)⁻¹ x - (j - 1728)⁻¹` of `j`-invariant `j`. -/
@[expose] noncomputable def stdJCurve {S : Type} [CommRing S] (j : S)
    (_hj : IsUnit j) (hj1728 : IsUnit (j - 1728)) : WeierstrassCurve S where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -36 * (↑hj1728.unit⁻¹ : S)
  a₆ := -(↑hj1728.unit⁻¹ : S)

theorem stdJCurve_c₄ {S : Type} [CommRing S] (j : S) (hj : IsUnit j)
    (hj1728 : IsUnit (j - 1728)) :
    (stdJCurve j hj hj1728).c₄ = j * (↑hj1728.unit⁻¹ : S) := by
  have hv : (j - 1728) * (↑hj1728.unit⁻¹ : S) = 1 := by
    change (hj1728.unit : S) * (↑hj1728.unit⁻¹ : S) = 1
    exact Units.mul_inv _
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, stdJCurve]
  linear_combination -hv

theorem stdJCurve_Δ {S : Type} [CommRing S] (j : S) (hj : IsUnit j)
    (hj1728 : IsUnit (j - 1728)) :
    (stdJCurve j hj hj1728).Δ = j ^ 2 * (↑hj1728.unit⁻¹ : S) ^ 3 := by
  have hv : (j - 1728) * (↑hj1728.unit⁻¹ : S) = 1 := by
    change (hj1728.unit : S) * (↑hj1728.unit⁻¹ : S) = 1
    exact Units.mul_inv _
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, stdJCurve]
  set v : S := (↑hj1728.unit⁻¹ : S)
  linear_combination -(v * (j * v + 1 + 1728 * v)) * hv

instance isElliptic_stdJCurve {S : Type} [CommRing S] (j : S) (hj : IsUnit j)
    (hj1728 : IsUnit (j - 1728)) : (stdJCurve j hj hj1728).IsElliptic := by
  refine ⟨?_⟩
  rw [stdJCurve_Δ]
  exact (hj.pow 2).mul ((hj1728.unit⁻¹).isUnit.pow 3)

theorem stdJCurve_j {S : Type} [CommRing S] (j : S) (hj : IsUnit j)
    (hj1728 : IsUnit (j - 1728)) : (stdJCurve j hj hj1728).j = j := by
  rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ',
    stdJCurve_c₄, stdJCurve_Δ]
  ring

theorem stdJCurve_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (j : S)
    (hj : IsUnit j) (hj1728 : IsUnit (j - 1728))
    (hfj : IsUnit (f j)) (hfj1728 : IsUnit (f j - 1728)) :
    (stdJCurve j hj hj1728).map f = stdJCurve (f j) hfj hfj1728 := by
  have hv : f (↑hj1728.unit⁻¹ : S) = (↑hfj1728.unit⁻¹ : T) := by
    have h1 : (f j - 1728) * f (↑hj1728.unit⁻¹ : S) = 1 := by
      have h0 := congrArg f (Units.mul_inv hj1728.unit)
      simpa only [IsUnit.unit_spec, map_mul, map_sub, map_ofNat, map_one] using h0
    have h2 : (f j - 1728) * (↑hfj1728.unit⁻¹ : T) = 1 := Units.mul_inv hfj1728.unit
    exact hfj1728.mul_left_cancel (h1.trans h2.symm)
  ext <;> simp [stdJCurve, hv, map_ofNat]

private theorem stdJCurve_congr {S : Type} [CommRing S] {j₁ j₂ : S} (h : j₁ = j₂)
    (hj₁ : IsUnit j₁) (hj₁' : IsUnit (j₁ - 1728))
    (hj₂ : IsUnit j₂) (hj₂' : IsUnit (j₂ - 1728)) :
    stdJCurve j₁ hj₁ hj₁' = stdJCurve j₂ hj₂ hj₂' := by
  subst h; rfl

private lemma dual_fst_ofNat {Ω : Type} [CommRing Ω] (n : ℕ) [n.AtLeastTwo] :
    TrivSqZeroExt.fst (ofNat(n) : DualNumber Ω) = ofNat(n) := rfl

private lemma dual_snd_ofNat {Ω : Type} [CommRing Ω] (n : ℕ) [n.AtLeastTwo] :
    TrivSqZeroExt.snd (ofNat(n) : DualNumber Ω) = 0 := rfl

/-- An element of `DualNumber Ω` (`Ω` a field) with nonzero constant part is a unit. -/
private theorem isUnit_dualNumber_of_fst {Ω : Type} [Field Ω] {x : DualNumber Ω}
    (hx : x.fst ≠ 0) : IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl x.fst⁻¹ +
    TrivSqZeroExt.inr (-(x.fst⁻¹ * x.fst⁻¹ * x.snd)), ?_⟩
  ext
  · simp [hx]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one]
    field_simp [hx]
    ring

/-- **All-characteristic dual-number rigidity**: any elliptic Weierstrass curve over `DualNumber Ω`
whose closed fiber is `stdJCurve j₀` (`j₀ ≠ 0, 1728`) and whose `j`-invariant is constant `j₀` is
related to the constant curve `(stdJCurve j₀).map inl` by an admissible variable change. -/
theorem exists_variableChange_stdJCurve_dualNumber {Ω : Type} [Field Ω] {j₀ : Ω}
    (hj₀ : j₀ ≠ 0) (hj₀' : j₀ - 1728 ≠ 0)
    (W : WeierstrassCurve (DualNumber Ω)) [W.IsElliptic]
    (hfst : W.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom =
      stdJCurve j₀ (isUnit_iff_ne_zero.mpr hj₀) (isUnit_iff_ne_zero.mpr hj₀'))
    (hjW : W.j = TrivSqZeroExt.inl j₀) :
    ∃ C : WeierstrassCurve.VariableChange (DualNumber Ω),
      C • W = (stdJCurve j₀ (isUnit_iff_ne_zero.mpr hj₀) (isUnit_iff_ne_zero.mpr hj₀')).map
        (TrivSqZeroExt.inlHom Ω Ω) := by
  let hjU : IsUnit j₀ := isUnit_iff_ne_zero.mpr hj₀
  let hjU' : IsUnit (j₀ - 1728) := isUnit_iff_ne_zero.mpr hj₀'
  let v : Ω := (↑hjU'.unit⁻¹ : Ω)
  have hv_eq : (j₀ - 1728) * v = 1 := Units.mul_inv hjU'.unit
  have hv_ne : v ≠ 0 := hjU'.unit⁻¹.ne_zero
  have h1728 : 1 + 1728 * v = j₀ * v := by linear_combination -hv_eq
  have hjv_ne : j₀ * v ≠ 0 := mul_ne_zero hj₀ hv_ne
  have ha₁ : W.a₁.fst = 1 := congrArg WeierstrassCurve.a₁ hfst
  have ha₂ : W.a₂.fst = 0 := congrArg WeierstrassCurve.a₂ hfst
  have ha₃ : W.a₃.fst = 0 := congrArg WeierstrassCurve.a₃ hfst
  have ha₄ : W.a₄.fst = -36 * v := congrArg WeierstrassCurve.a₄ hfst
  have ha₆ : W.a₆.fst = -v := congrArg WeierstrassCurve.a₆ hfst
  set α₁ : Ω := W.a₁.snd
  set α₂ : Ω := W.a₂.snd
  set α₃ : Ω := W.a₃.snd
  set α₄ : Ω := W.a₄.snd
  let δu : Ω := (j₀ * v)⁻¹ * (α₁ + 2 * α₂ - 6 * α₃ - 12 * α₄)
  let δt : Ω := α₄ + 144 * v * δu
  let δr : Ω := -α₃ - 2 * δt
  let δs : Ω := α₂ + 3 * δr
  let uVal : DualNumber Ω := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr δu
  let uInvVal : DualNumber Ω := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-δu)
  have hu_mul : uVal * uInvVal = 1 := by
    ext
    · simp [uVal, uInvVal]
    · simp [uVal, uInvVal]
  let uUnit : (DualNumber Ω)ˣ := ⟨uVal, uInvVal, hu_mul, by rw [mul_comm]; exact hu_mul⟩
  let C : WeierstrassCurve.VariableChange (DualNumber Ω) :=
    ⟨uUnit, TrivSqZeroExt.inr δr, TrivSqZeroExt.inr δs, TrivSqZeroExt.inr δt⟩
  have hu_inv_val : (↑C.u⁻¹ : DualNumber Ω) = uInvVal := rfl
  have hu_inv_fst : (↑C.u⁻¹ : DualNumber Ω).fst = 1 := by rw [hu_inv_val]; simp [uInvVal]
  have hu_inv_snd : (↑C.u⁻¹ : DualNumber Ω).snd = -δu := by rw [hu_inv_val]; simp [uInvVal]
  have hCa₁ : (C • W).a₁ = TrivSqZeroExt.inl 1 := by
    rw [WeierstrassCurve.variableChange_a₁]
    ext
    · simp [hu_inv_fst, ha₁, C, dual_fst_ofNat]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_mul, dual_fst_ofNat, dual_snd_ofNat,
        TrivSqZeroExt.snd_inl, hu_inv_fst, hu_inv_snd, ha₁, C]
      simp only [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
      have hkey : (j₀ * v) * δu = α₁ + 2 * α₂ - 6 * α₃ - 12 * α₄ :=
        mul_inv_cancel_left₀ hjv_ne _
      dsimp only [δs, δr, δt]
      linear_combination -hkey - δu * h1728
  have hCa₂ : (C • W).a₂ = 0 := by
    rw [WeierstrassCurve.variableChange_a₂]
    ext
    · simp [sq, hu_inv_fst, ha₂, C, dual_fst_ofNat]
    · simp only [sq, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        dual_fst_ofNat, dual_snd_ofNat, TrivSqZeroExt.snd_zero,
        hu_inv_fst, hu_inv_snd, ha₁, ha₂, C]
      simp only [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, δs]
      ring
  have hCa₃ : (C • W).a₃ = 0 := by
    rw [WeierstrassCurve.variableChange_a₃]
    ext
    · simp [pow_succ, hu_inv_fst, ha₃, C, dual_fst_ofNat]
    · simp only [pow_succ, pow_zero, one_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, dual_fst_ofNat,
        dual_snd_ofNat, TrivSqZeroExt.snd_zero, hu_inv_fst, hu_inv_snd, ha₁, ha₃, C]
      simp only [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, δr]
      ring
  have hCa₄ : (C • W).a₄ = TrivSqZeroExt.inl (-36 * v) := by
    rw [WeierstrassCurve.variableChange_a₄]
    ext
    · simp [pow_succ, hu_inv_fst, ha₄, C, dual_fst_ofNat]
    · simp only [pow_succ, pow_zero, one_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        dual_fst_ofNat, dual_snd_ofNat, TrivSqZeroExt.snd_inl,
        hu_inv_fst, hu_inv_snd, ha₁, ha₂, ha₃, ha₄, C]
      simp only [TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, δt]
      ring
  have hCa₆_fst : (C • W).a₆.fst = -v := by
    rw [WeierstrassCurve.variableChange_a₆]
    simp [pow_succ, hu_inv_fst, ha₆, C]
  set β₆ : Ω := (C • W).a₆.snd
  have hCa₆_eq : (C • W).a₆ = TrivSqZeroExt.inl (-v) + TrivSqZeroExt.inr β₆ := by
    ext <;> simp [hCa₆_fst, β₆]
  have hCW_j : (C • W).j = TrivSqZeroExt.inl j₀ := by
    rw [WeierstrassCurve.variableChange_j, hjW]
  have hc4_eq : (C • W).c₄ ^ 3 = TrivSqZeroExt.inl j₀ * (C • W).Δ := by
    have h1 := congrArg ((C • W).Δ * ·) hCW_j
    rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', ← mul_assoc, Units.mul_inv, one_mul,
      mul_comm (↑(C • W).Δ' : DualNumber Ω)] at h1
    exact h1
  have hc4_snd : ((C • W).c₄ ^ 3).snd = 0 := by
    have hc4_const : (C • W).c₄ = TrivSqZeroExt.inl (j₀ * v) := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        hCa₁, hCa₂, hCa₃, hCa₄]
      ext
      · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_mul, dual_fst_ofNat, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero]
        linear_combination -hv_eq
      · simp only [pow_succ, pow_zero, one_mul, TrivSqZeroExt.snd_sub, DualNumber.snd_mul,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
          dual_fst_ofNat, dual_snd_ofNat, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
        ring
    rw [hc4_const]
    change ((TrivSqZeroExt.inlHom Ω Ω (j₀ * v)) ^ 3).snd = 0
    rw [← map_pow (TrivSqZeroExt.inlHom Ω Ω)]
    simp [TrivSqZeroExt.inlHom]
  have hΔ_snd : (C • W).Δ.snd = -(j₀ * v) * β₆ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, hCa₁, hCa₂, hCa₃, hCa₄, hCa₆_eq]
    simp only [pow_succ, pow_zero, one_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_neg, dual_fst_ofNat,
      dual_snd_ofNat, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero]
    linear_combination -β₆ * h1728
  have hβ₆ : β₆ = 0 := by
    have hsnd := congrArg TrivSqZeroExt.snd hc4_eq
    rw [hc4_snd, DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul,
      add_zero, hΔ_snd] at hsnd
    have hne : j₀ * -(j₀ * v) ≠ 0 := mul_ne_zero hj₀ (neg_ne_zero.mpr hjv_ne)
    exact (mul_eq_zero.mp (by linear_combination -hsnd : j₀ * -(j₀ * v) * β₆ = 0)).resolve_left hne
  refine ⟨C, WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_⟩
  · change (C • W).a₁ = TrivSqZeroExt.inlHom Ω Ω 1; exact hCa₁
  · change (C • W).a₂ = TrivSqZeroExt.inlHom Ω Ω 0; simpa using hCa₂
  · change (C • W).a₃ = TrivSqZeroExt.inlHom Ω Ω 0; simpa using hCa₃
  · change (C • W).a₄ = TrivSqZeroExt.inlHom Ω Ω (-36 * v); exact hCa₄
  · change (C • W).a₆ = TrivSqZeroExt.inlHom Ω Ω (-v)
    rw [hCa₆_eq, hβ₆]; simp [TrivSqZeroExt.inlHom]

end StdJCurve

/-! ### 2. Dual-Number Point Lifting and Rigidity on `Y₁(L)` -/

section DualNumberModuli

open MonObj

/-- Base-change morphism on `projModel` between a Weierstrass curve and its image under `f`,
packaged with the pullback square and zero-section compatibility on `toEllipticCurveGeom`. -/
private theorem weierstrassMapEllHom {S T : Type} [CommRing S] [CommRing T]
    (f : S →+* T) (W : WeierstrassCurve S) [W.IsElliptic] :
    let W' := W.map f
    let g : W'.toEllipticCurveGeom.carrier ⟶ W.toEllipticCurveGeom.carrier :=
      W'.toEllipticCurveGeomIso.hom ≫ W.projModelBaseChange f ≫ W.toEllipticCurveGeomIso.inv
    IsPullback g W'.toEllipticCurveGeom.structureMap W.toEllipticCurveGeom.structureMap
      (Spec.map (CommRingCat.ofHom f)) ∧
    W'.toEllipticCurveGeom.zero ≫ g =
      Spec.map (CommRingCat.ofHom f) ≫ W.toEllipticCurveGeom.zero := by
  intro W' g
  constructor
  · refine (W.isPullback_projModelBaseChange f).of_iso W'.toEllipticCurveGeomIso.symm
      W.toEllipticCurveGeomIso.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
    · simp [g]
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  · simp only [g, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    rw [WeierstrassCurve.projModelZero_projModelBaseChange_assoc,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- Helper converting a `Spec S`-point of `Y₁(L)_R` (specified by a ring hom `φ : Y1CoordRing R L
→+* S` compatible with `f : R →+* S`) into an elliptic curve with exact-order-`L` point over
`Spec S` whose `j`-invariant equals `φ (y1JInvariant R L)`. -/
private theorem specMap_yOne_appTop {R S : Type} [CommRing R] [CommRing S] (L : ℕ) [NeZero L]
    (hLR : IsUnit (L : R)) (φ : Y1CoordRing R L →+* S) :
    let Y := EllObj.yOne (Spec (.of R)) L
    have : IsAffine Y.base := isAffine_yOne_of_isUnit R L hLR
    let fS : Spec (.of S) ⟶ Y.base := Spec.map (CommRingCat.ofHom φ) ≫ Y.base.isoSpec.inv
    fS.appTop.hom = (Scheme.ΓSpecIso (.of S)).inv.hom.comp φ := by
  intro Y _ fS
  have h1 : fS.appTop = Y.base.isoSpec.inv.appTop ≫ (Spec.map (CommRingCat.ofHom φ)).appTop := rfl
  have h2 : Y.base.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y.base, ⊤)).inv := by
    have h1' : Y.base.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y.base, ⊤)).hom :=
      Scheme.toSpecΓ_appTop _
    have h2' : Y.base.isoSpec.inv.appTop ≫ Y.base.isoSpec.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    rw [h1'] at h2'
    rw [← Category.comp_id Y.base.isoSpec.inv.appTop,
      ← (Scheme.ΓSpecIso Γ(Y.base, ⊤)).hom_inv_id, ← Category.assoc, h2', Category.id_comp]
  have h3 : (Scheme.ΓSpecIso Γ(Y.base, ⊤)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv :=
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
  exact congrArg CommRingCat.Hom.hom (by rw [h1, h2, h3]; rfl)

/-- Helper: extracting the underlying `Y1CoordRing Ω L →ₐ[Ω] S` from a classifying morphism into
`EllObj.yOne (Spec Ω) L`. -/
private theorem classify_appTop_j {Ω S : Type} [Field Ω] [CommRing S] [Algebra Ω S]
    (L : ℕ) [NeZero L] (_hLΩ : IsUnit (L : Ω))
    (W : WeierstrassCurve S) [W.IsElliptic]
    (k : (⟨Spec (.of S), Spec.map (CommRingCat.ofHom (algebraMap Ω S)),
      W.toEllipticCurveGeom⟩ : EllObj (Spec (.of Ω))) ⟶ EllObj.yOne (Spec (.of Ω)) L) :
    let φ : Y1CoordRing Ω L →+* S :=
      (Scheme.ΓSpecIso (.of S)).hom.hom.comp k.base.appTop.hom
    (∀ c : Ω, φ (algebraMap Ω (Y1CoordRing Ω L) c) = algebraMap Ω S c) ∧
      φ (y1JInvariant Ω L) = W.j := by
  intro φ
  constructor
  · intro c
    have hcomp : k.base ≫ (EllObj.yOne (Spec (.of Ω)) L).structureMap =
        Spec.map (CommRingCat.ofHom (algebraMap Ω S)) := k.base_structureMap
    have happ := congrArg (fun g ↦ (Scheme.ΓSpecIso (.of S)).hom.hom
      (g.appTop.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) hcomp
    have hnat : ((Spec.map (CommRingCat.ofHom (algebraMap Ω S))).appTop.hom)
        ((Scheme.ΓSpecIso (.of Ω)).inv.hom c) =
        (Scheme.ΓSpecIso (.of S)).inv.hom (algebraMap Ω S c) :=
      congrArg (fun g : CommRingCat.of Ω ⟶ _ ↦ g.hom c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap Ω S))).symm
    have hinv : (Scheme.ΓSpecIso (.of S)).hom.hom
        ((Scheme.ΓSpecIso (.of S)).inv.hom (algebraMap Ω S c)) = algebraMap Ω S c :=
      congrArg (fun g : CommRingCat.of S ⟶ _ ↦ g.hom (algebraMap Ω S c))
        (Scheme.ΓSpecIso (.of S)).inv_hom_id
    change (Scheme.ΓSpecIso (.of S)).hom.hom
      (k.base.appTop.hom (((EllObj.yOne (Spec (.of Ω)) L).structureMap.appTop.hom)
        ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) = algebraMap Ω S c
    rw [← hinv, ← hnat]
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using happ
  · have hj_pb : k.base.appTop.hom (EllObj.yOne (Spec (.of Ω)) L).curve.j =
        W.toEllipticCurveGeom.j :=
      EllipticCurveGeom.appTop_j_of_isPullback k.isPullback k.zero_total
    have hj_W : W.toEllipticCurveGeom.j = (Scheme.ΓSpecIso (.of S)).inv.hom W.j :=
      WeierstrassCurve.j_toEllipticCurveGeom W
    have hinv : (Scheme.ΓSpecIso (.of S)).hom.hom ((Scheme.ΓSpecIso (.of S)).inv.hom W.j) = W.j :=
      congrArg (fun g : CommRingCat.of S ⟶ _ ↦ g.hom W.j)
        (Scheme.ΓSpecIso (.of S)).inv_hom_id
    rw [y1JInvariant_eq_j]
    change (Scheme.ΓSpecIso (.of S)).hom.hom
      (k.base.appTop.hom (EllObj.yOne (Spec (.of Ω)) L).curve.j) = W.j
    rw [hj_pb, hj_W]
    exact hinv

private theorem gamSpecIso_hom_inv {R : Type} [CommRing R] (r : R) :
    (Scheme.ΓSpecIso (.of R)).hom.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) = r := by
  have h := congrArg (fun u : CommRingCat.of R ⟶ _ ↦ u.hom r) (Scheme.ΓSpecIso (.of R)).inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem gamSpecIso_inv_hom {R : Type} [CommRing R] (x : Γ(Spec (.of R), ⊤)) :
    (Scheme.ΓSpecIso (.of R)).inv.hom ((Scheme.ΓSpecIso (.of R)).hom.hom x) = x := by
  have h := congrArg (fun u : Γ(Spec (.of R), ⊤) ⟶ _ ↦ u.hom x) (Scheme.ΓSpecIso (.of R)).hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem specMap_appTop_gamSpecIso_inv {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) :
    (Spec.map (CommRingCat.ofHom f)).appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
      (Scheme.ΓSpecIso (.of S)).inv.hom (f r) := by
  have h := congrArg (fun u : CommRingCat.of R ⟶ _ ↦ u.hom r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using h

private theorem isNilpotent_ker_fst (Ω : Type) [Field Ω] :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, ← le_bot_iff, Ideal.mul_le]
  intro a ha b hb
  have ha0 : a.fst = 0 := ha
  have hb0 : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  ext
  · simp [ha0]
  · simp [ha0, hb0]

private noncomputable def gammaOneStructOfPoint {B : Scheme} {L : ℕ} [NeZero L]
    {X : EllObj B} {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hP : X.curve.IsOfNaiveExactOrder P L) :
    (ModuliProblem.gammaOneNaive B L).obj (op X) :=
  (ModuliProblem.naiveLevelEquiv X).symm
    ⟨(zmodMonoidHomEquiv L _).symm ⟨P, hP.pow_eq_one⟩,
      EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
        rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]
        exact hP)⟩

private noncomputable def pointOfGammaOneStruct {B : Scheme} {L : ℕ}
    {X : EllObj B} (α : (ModuliProblem.gammaOneNaive B L).obj (op X)) :
    𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap :=
  (ModuliProblem.naiveLevelEquiv X α).1 (.ofAdd 1)

private theorem isOfNaiveExactOrder_pointOfGammaOneStruct {B : Scheme} {L : ℕ}
    {X : EllObj B} (α : (ModuliProblem.gammaOneNaive B L).obj (op X)) :
    X.curve.IsOfNaiveExactOrder (pointOfGammaOneStruct α) L :=
  EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
    (ModuliProblem.naiveLevelEquiv X α).2

private theorem pointOfGammaOneStruct_gammaOneStructOfPoint {B : Scheme} {L : ℕ} [NeZero L]
    {X : EllObj B} {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hP : X.curve.IsOfNaiveExactOrder P L) :
    pointOfGammaOneStruct (gammaOneStructOfPoint hP) = P := by
  dsimp only [pointOfGammaOneStruct, gammaOneStructOfPoint]
  rw [Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

private theorem pointOfGammaOneStruct_map {B : Scheme} {L : ℕ}
    {X Y : EllObj B} (f : X ⟶ Y) (α : (ModuliProblem.gammaOneNaive B L).obj (op Y)) :
    pointOfGammaOneStruct ((ModuliProblem.gammaOneNaive B L).map f.op α) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (pointOfGammaOneStruct α) := by
  dsimp only [pointOfGammaOneStruct]
  rw [ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply]

private theorem yOnePoint_eq_pointsPullback {B : Scheme} {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    EllObj.yOnePoint (B := B) (N := L) =
      EllipticCurveGeom.pointsPullback (EllObj.yOneι B L).isPullback
        (EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B) := by
  have h1 := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv (B := B) h4
    (𝟙 (EllObj.yOne B L))
  have h2 := ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id (B := B) h4
  simpa only [Category.id_comp] using h2.symm.trans h1

/-- **Nonconstant deformation lift at `j₀ ∉ {0, 1728}`**: for any algebraically closed field `Ω`
with `IsUnit (L : Ω)` (`4 ≤ L`) and any `Ω`-point `φ₀` of `Y₁(L)_Ω` with `j₀ := φ₀(j) ∉ {0, 1728}`,
there exists a `DualNumber Ω`-point `φ` lifting `φ₀` with `φ(j) = j₀ + ε`. -/
theorem exists_dualNumber_lift_j_add_eps {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLΩ : IsUnit (L : Ω))
    (φ₀ : Y1CoordRing Ω L →ₐ[Ω] Ω)
    (hj₀ : φ₀ (y1JInvariant Ω L) ≠ 0) (hj₀' : φ₀ (y1JInvariant Ω L) - 1728 ≠ 0) :
    ∃ φ : Y1CoordRing Ω L →ₐ[Ω] DualNumber Ω,
      (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp φ.toRingHom = φ₀.toRingHom ∧
      φ (y1JInvariant Ω L) = TrivSqZeroExt.inl (φ₀ (y1JInvariant Ω L)) + DualNumber.eps := by
  let j₀ : Ω := φ₀ (y1JInvariant Ω L)
  let hjU : IsUnit j₀ := isUnit_iff_ne_zero.mpr hj₀
  let hjU' : IsUnit (j₀ - 1728) := isUnit_iff_ne_zero.mpr hj₀'
  let W₀ : WeierstrassCurve Ω := stdJCurve j₀ hjU hjU'
  let jε : DualNumber Ω := TrivSqZeroExt.inl j₀ + DualNumber.eps
  have hjεU : IsUnit jε := isUnit_dualNumber_of_fst (by simpa [jε] using hj₀)
  have hjεU' : IsUnit (jε - 1728) :=
    isUnit_dualNumber_of_fst (by simpa [jε, dual_fst_ofNat] using hj₀')
  let Wε : WeierstrassCurve (DualNumber Ω) := stdJCurve jε hjεU hjεU'
  have hWε_fst : Wε.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom = W₀ := by
    have hfj : (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom jε = j₀ := by simp [jε]
    have h1 := stdJCurve_map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom jε hjεU hjεU'
      (by rwa [hfj]) (by rwa [hfj])
    exact h1.trans (stdJCurve_congr hfj _ _ hjU hjU')
  -- Step 1: Pull back `(Y₁(L), (0,0))` along `φ₀` and identify the fiber curve with `W₀`.
  let Y := EllObj.yOne (Spec (.of Ω)) L
  have : IsAffine Y.base := isAffine_yOne_of_isUnit Ω L hLΩ
  let f₀ : Spec (.of Ω) ⟶ Y.base := Spec.map (CommRingCat.ofHom φ₀.toRingHom) ≫ Y.base.isoSpec.inv
  have hf₀_app : f₀.appTop.hom = (Scheme.ΓSpecIso (.of Ω)).inv.hom.comp φ₀.toRingHom :=
    specMap_yOne_appTop L hLΩ φ₀.toRingHom
  let E₀ := Y.curve.baseChange f₀
  let g₀ : E₀.carrier ⟶ Y.curve.carrier :=
    (Y.curve.baseChangeIso f₀).hom ≫ pullback.fst Y.curve.structureMap f₀
  have hg₀ : IsPullback g₀ E₀.structureMap Y.curve.structureMap f₀ :=
    Y.curve.isPullback_baseChange f₀
  have h0₀ : E₀.zero ≫ g₀ = f₀ ≫ Y.curve.zero := by simp [E₀, g₀]
  let P₀ := EllipticCurveGeom.pointsPullback hg₀ h0₀ (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L))
  have hP₀_ord : E₀.IsOfNaiveExactOrder P₀ L :=
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of Ω)) (N := L)).pointsPullback hg₀ h0₀
  obtain ⟨W', _, e', he', h0'⟩ := E₀.exists_iso_toEllipticCurveGeom
  have hW'_j : W'.j = W₀.j := by
    rw [stdJCurve_j]
    have hj1 : W'.toEllipticCurveGeom.j = E₀.j := by
      have hsq : IsPullback e'.hom W'.toEllipticCurveGeom.structureMap E₀.structureMap (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp [he']⟩
      simpa using (EllipticCurveGeom.appTop_j_of_isPullback hsq (by simp [h0'])).symm
    have hj2 : E₀.j = f₀.appTop Y.curve.j :=
      (EllipticCurveGeom.appTop_j_of_isPullback hg₀ h0₀).symm
    have hj3 : (Scheme.ΓSpecIso (.of Ω)).inv.hom W'.j = (Scheme.ΓSpecIso (.of Ω)).inv.hom j₀ := by
      rw [← WeierstrassCurve.j_toEllipticCurveGeom W', hj1, hj2]
      have hY_j : Y.curve.j = y1JInvariant Ω L := (y1JInvariant_eq_j Ω L).symm
      rw [hY_j]
      change f₀.appTop.hom (y1JInvariant Ω L) = (Scheme.ΓSpecIso (.of Ω)).inv.hom j₀
      rw [hf₀_app, RingHom.comp_apply]
      rfl
    have hinv := (Scheme.ΓSpecIso (.of Ω)).inv_hom_id
    have ha := congrArg (fun g : CommRingCat.of Ω ⟶ _ ↦ g.hom W'.j) hinv
    have hb := congrArg (fun g : CommRingCat.of Ω ⟶ _ ↦ g.hom j₀) hinv
    exact ha.symm.trans ((congrArg (Scheme.ΓSpecIso (.of Ω)).hom.hom hj3).trans hb)
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W' W₀ hW'_j
  let e₀ : W₀.toEllipticCurveGeom.carrier ≅ E₀.carrier :=
    W₀.toEllipticCurveGeomIso.trans
      ((eqToIso (congrArg WeierstrassCurve.projModel hC.symm)).trans
        ((W'.projModelVariableChangeIso C).trans (W'.toEllipticCurveGeomIso.symm.trans e')))
  have he₀_str : e₀.hom ≫ E₀.structureMap = W₀.toEllipticCurveGeom.structureMap := by
    simp only [e₀, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, he']
    rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc,
      WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver]
    have htr : eqToHom (congrArg WeierstrassCurve.projModel hC.symm) ≫ (C • W').projModelOver =
        W₀.projModelOver := WeierstrassCurve.eqToHom_projModelOver hC.symm
    rw [htr, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have he₀_zero : W₀.toEllipticCurveGeom.zero ≫ e₀.hom = E₀.zero := by
    simp only [e₀, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    have htr : W₀.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel hC.symm) =
        (C • W').projModelZero := by
      have h := eqToHom_naturality (fun W : WeierstrassCurve _ ↦ W.projModelZero) hC.symm
      simpa only [eqToHom_refl, Category.id_comp] using h
    rw [reassoc_of% htr, WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom_assoc,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc, h0']
  have hsq₀ : IsPullback e₀.hom W₀.toEllipticCurveGeom.structureMap E₀.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp [he₀_str]⟩
  have h0_sq₀ : W₀.toEllipticCurveGeom.zero ≫ e₀.hom = 𝟙 _ ≫ E₀.zero := by simp [he₀_zero]
  let Q₀ := EllipticCurveGeom.pointsPullback hsq₀ h0_sq₀ P₀
  have hQ₀_ord : W₀.toEllipticCurveGeom.IsOfNaiveExactOrder Q₀ L :=
    hP₀_ord.pointsPullback hsq₀ h0_sq₀
  -- Step 2: Build the étale naive-exact-order-`L` scheme `Mε` over `Spec (DualNumber Ω)` for `Wε`,
  -- and lift the `Ω`-point `Q₀` along `fst : DualNumber Ω → Ω` using `FormallySmooth`.
  let Bε := Spec (.of (DualNumber Ω))
  have hLBε : ∀ b : Bε, (L : Bε.residueField b) ≠ 0 := fun b ↦ by
    have hLε : IsUnit (L : DualNumber Ω) := by
      simpa only [map_natCast] using hLΩ.map (TrivSqZeroExt.inlHom Ω Ω)
    simpa only [map_natCast] using
      (hLε.map (algebraMap (DualNumber Ω) (Bε.residueField b))).ne_zero
  let Dε := ModuliProblem.gammaOneNaiveRelRepData (B := Bε) (N := L)
  let Xε : EllObj Bε := ⟨Bε, 𝟙 Bε, Wε.toEllipticCurveGeom⟩
  let Mε : Over Bε := Dε.rep Xε
  have : IsFinite Mε.hom := (Dε.hasProperty_iff.mp
    (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData hLBε)) Xε
  have : Etale Mε.hom := (Dε.hasProperty_iff.mp
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hLBε)) Xε
  have : IsAffine Mε.left := isAffine_of_isAffineHom Mε.hom
  let Aε := Γ(Mε.left, ⊤)
  let baseHom : DualNumber Ω →+* Aε :=
    Mε.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom
  let _ : Algebra (DualNumber Ω) Aε := baseHom.toAlgebra
  have hEt_Aε : Algebra.Etale (DualNumber Ω) Aε := by
    have hspec : Etale (Spec.map ((Scheme.ΓSpecIso (.of (DualNumber Ω))).inv ≫ Mε.hom.appTop)) := by
      have heq : Mε.left.isoSpec.inv ≫ Mε.hom =
          Spec.map ((Scheme.ΓSpecIso (.of (DualNumber Ω))).inv ≫ Mε.hom.appTop) := by
        rw [← cancel_mono Bε.isoSpec.hom, Category.assoc]
        have hnat := Scheme.toSpecΓ_naturality Mε.hom
        change Mε.left.isoSpec.inv ≫ Mε.hom ≫ Bε.toSpecΓ = _
        rw [hnat, ← Category.assoc]
        have hinv : Mε.left.isoSpec.inv ≫ Mε.left.toSpecΓ = 𝟙 _ := Mε.left.isoSpec.inv_hom_id
        rw [hinv, Category.id_comp, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.hom_inv_id_assoc]
      have h1 : Etale (Mε.left.isoSpec.inv ≫ Mε.hom) := inferInstance
      simpa [heq] using h1
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hspec)
  have _ : Algebra.FormallySmooth (DualNumber Ω) Aε := inferInstance
  -- Convert `Q₀` on `W₀ = Wε.map fst` into a `Spec Ω ⟶ Mε.left` morphism over `Bε`.
  let fFst : Spec (.of Ω) ⟶ Bε :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom)
  have hWmap := weierstrassMapEllHom (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom Wε
  let WεFst := Wε.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom
  let eW₀ : W₀.toEllipticCurveGeom.carrier ≅ WεFst.toEllipticCurveGeom.carrier :=
    W₀.toEllipticCurveGeomIso.trans
      ((eqToIso (congrArg WeierstrassCurve.projModel hWε_fst.symm)).trans
        WεFst.toEllipticCurveGeomIso.symm)
  have heW₀_str :
      eW₀.hom ≫ WεFst.toEllipticCurveGeom.structureMap = W₀.toEllipticCurveGeom.structureMap := by
    simp only [eW₀, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    have htr : eqToHom (congrArg WeierstrassCurve.projModel hWε_fst.symm) ≫
        WεFst.projModelOver = W₀.projModelOver :=
      WeierstrassCurve.eqToHom_projModelOver hWε_fst.symm
    rw [htr, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have heW₀_zero :
      W₀.toEllipticCurveGeom.zero ≫ eW₀.hom = WεFst.toEllipticCurveGeom.zero := by
    simp only [eW₀, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    have htr : W₀.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel hWε_fst.symm) =
        WεFst.projModelZero := by
      have h := eqToHom_naturality (fun W : WeierstrassCurve _ ↦ W.projModelZero) hWε_fst.symm
      simpa only [eqToHom_refl, Category.id_comp] using h
    rw [reassoc_of% htr, ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  let gW₀ : W₀.toEllipticCurveGeom.carrier ⟶ Wε.toEllipticCurveGeom.carrier :=
    eW₀.hom ≫ WεFst.toEllipticCurveGeomIso.hom ≫
      Wε.projModelBaseChange (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom ≫ Wε.toEllipticCurveGeomIso.inv
  have hgW₀ : IsPullback gW₀ W₀.toEllipticCurveGeom.structureMap
      Wε.toEllipticCurveGeom.structureMap fFst := by
    have hsq1 : IsPullback eW₀.hom W₀.toEllipticCurveGeom.structureMap
        WεFst.toEllipticCurveGeom.structureMap (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact heW₀_str⟩
    simpa only [gW₀, fFst, Category.id_comp] using hsq1.paste_horiz hWmap.1
  have h0W₀ : W₀.toEllipticCurveGeom.zero ≫ gW₀ = fFst ≫ Wε.toEllipticCurveGeom.zero := by
    dsimp only [gW₀]
    rw [← Category.assoc, heW₀_zero, hWmap.2]
  -- Pull back `Q₀` to `Xε.baseChangeFunctor.obj (Over.mk fFst)` via `EllObj.isoBaseChange`.
  let Y₀ : Over Bε := Over.mk fFst
  let W₀Obj_Bε : EllObj Bε := ⟨Spec (.of Ω), fFst, W₀.toEllipticCurveGeom⟩
  let gW₀Hom : W₀Obj_Bε ⟶ Xε :=
    { base := fFst
      base_structureMap := Category.comp_id _
      total := gW₀
      isPullback := hgW₀
      zero_total := h0W₀ }
  let e₀_bc : W₀Obj_Bε ≅ Xε.baseChangeFunctor.obj Y₀ := EllObj.isoBaseChange gW₀Hom
  let α₀ : (ModuliProblem.gammaOneNaive Bε L).obj (op W₀Obj_Bε) :=
    gammaOneStructOfPoint (X := W₀Obj_Bε) hQ₀_ord
  let s₀ : Y₀ ⟶ Mε := (Dε.representableBy Xε).homEquiv.symm
    ((ModuliProblem.gammaOneNaive Bε L).map e₀_bc.inv.op α₀)
  -- Lift `s₀` along `fst : DualNumber Ω → Ω` to a section `sε : Over.mk (𝟙 Bε) ⟶ Mε`.
  let _ : Algebra (DualNumber Ω) Ω := (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.toAlgebra
  let fstAlg : DualNumber Ω →ₐ[DualNumber Ω] Ω := Algebra.ofId (DualNumber Ω) Ω
  have hfst_surj : Function.Surjective fstAlg := fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩
  have hker_nilp : IsNilpotent (RingHom.ker (fstAlg : DualNumber Ω →+* Ω)) :=
    isNilpotent_ker_fst Ω
  let h₀_ring : Aε →+* Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom.comp s₀.left.appTop.hom
  let h₀ : Aε →ₐ[DualNumber Ω] Ω :=
    { toRingHom := h₀_ring
      commutes' := fun r ↦ by
        have hw : s₀.left ≫ Mε.hom = fFst := Over.w s₀
        have happ := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of Ω)).hom.hom
          (u.appTop.hom ((Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom r))) hw
        have hnat := specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom r
        change (Scheme.ΓSpecIso (.of Ω)).hom.hom
          (s₀.left.appTop.hom (Mε.hom.appTop.hom
            ((Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom r))) =
          (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom r
        rw [← gamSpecIso_hom_inv ((TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom r), ← hnat]
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using happ }
  let hε : Aε →ₐ[DualNumber Ω] DualNumber Ω :=
    Algebra.FormallySmooth.liftOfSurjective h₀ fstAlg hfst_surj hker_nilp
  have hhε_fst : fstAlg.comp hε = h₀ :=
    Algebra.FormallySmooth.comp_liftOfSurjective h₀ fstAlg hfst_surj hker_nilp
  let sε_left : Bε ⟶ Mε.left := Spec.map (CommRingCat.ofHom hε.toRingHom) ≫ Mε.left.isoSpec.inv
  have hsε_w : sε_left ≫ Mε.hom = 𝟙 Bε := by
    rw [← cancel_mono Bε.isoSpec.hom, Category.assoc, Category.id_comp]
    have hnat := Scheme.toSpecΓ_naturality Mε.hom
    change sε_left ≫ Mε.hom ≫ Bε.toSpecΓ = Bε.toSpecΓ
    rw [hnat, ← Category.assoc]
    change (Spec.map (CommRingCat.ofHom hε.toRingHom) ≫ Mε.left.isoSpec.inv) ≫
      Mε.left.isoSpec.hom ≫ Spec.map Mε.hom.appTop = Bε.isoSpec.hom
    rw [Category.assoc, Mε.left.isoSpec.inv_hom_id_assoc, ← Spec.map_comp,
      Scheme.isoSpec_Spec_hom]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    let r : DualNumber Ω := (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom x
    have hrx : (Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom r = x := gamSpecIso_inv_hom x
    have h1 := hε.commutes r
    change hε (Mε.hom.appTop.hom x) = r
    rw [← hrx]
    exact h1
  let sε : Over.mk (𝟙 Bε) ⟶ Mε := Over.homMk sε_left hsε_w
  have hfFst_sε : fFst ≫ sε_left = s₀.left := by
    rw [← cancel_mono Mε.left.isoSpec.hom, Category.assoc]
    have h1 : sε_left ≫ Mε.left.isoSpec.hom = Spec.map (CommRingCat.ofHom hε.toRingHom) := by
      dsimp only [sε_left]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h2 : s₀.left ≫ Mε.left.isoSpec.hom = Spec.map (CommRingCat.ofHom h₀.toRingHom) := by
      have hnat := Scheme.toSpecΓ_naturality s₀.left
      change s₀.left ≫ Mε.left.toSpecΓ = _
      rw [hnat]
      change (Spec (.of Ω)).isoSpec.hom ≫ Spec.map s₀.left.appTop = _
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
      rfl
    rw [h1, h2, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact AlgHom.congr_fun hhε_fst x
  -- Step 3: Extract the exact-order-`L` point `Qε` on `Wε` and classify `(Wε, Qε)` into `Y₁(L)_Ω`.
  let eId_bc : Xε ≅ Xε.baseChangeFunctor.obj (Over.mk (𝟙 Bε)) := EllObj.isoBaseChange (𝟙 Xε)
  let βε : (ModuliProblem.gammaOneNaive Bε L).obj
      (op (Xε.baseChangeFunctor.obj (Over.mk (𝟙 Bε)))) :=
    (Dε.representableBy Xε).homEquiv sε
  let αε : (ModuliProblem.gammaOneNaive Bε L).obj (op Xε) :=
    (ModuliProblem.gammaOneNaive Bε L).map eId_bc.hom.op βε
  let Qε := pointOfGammaOneStruct αε
  have hQε_ord : Wε.toEllipticCurveGeom.IsOfNaiveExactOrder Qε L :=
    isOfNaiveExactOrder_pointOfGammaOneStruct αε
  let WεObj : EllObj (Spec (.of Ω)) :=
    ⟨Bε, Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω Ω)), Wε.toEllipticCurveGeom⟩
  obtain ⟨kε, hkε, -⟩ := EllObj.existsUnique_hom_yOne (B := Spec (.of Ω)) (X := WεObj) h4 hQε_ord
  let φ_ring : Y1CoordRing Ω L →+* DualNumber Ω :=
    (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom.comp kε.base.appTop.hom
  have hφ_prop := classify_appTop_j L hLΩ Wε kε
  let φ : Y1CoordRing Ω L →ₐ[Ω] DualNumber Ω :=
    { toRingHom := φ_ring, commutes' := hφ_prop.1 }
  refine ⟨φ, ?_, by rw [show φ (y1JInvariant Ω L) = φ_ring (y1JInvariant Ω L) from rfl,
    hφ_prop.2, stdJCurve_j]⟩
  -- Step 4: Verify `fst ∘ φ = φ₀` by comparing classifying arrows `W₀Obj ⟶ Y₁(L)_Ω`.
  let W₀Obj : EllObj (Spec (.of Ω)) := ⟨Spec (.of Ω), 𝟙 _, W₀.toEllipticCurveGeom⟩
  let a₁ : W₀Obj ⟶ Y :=
    { base := fFst ≫ kε.base
      base_structureMap := by
        rw [Category.assoc, kε.base_structureMap]
        change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω Ω)) = 𝟙 _
        rw [← Spec.map_comp, ← Spec.map_id]
        rfl
      total := gW₀ ≫ kε.total
      isPullback := hgW₀.paste_horiz kε.isPullback
      zero_total := by rw [← Category.assoc, h0W₀, Category.assoc, kε.zero_total, Category.assoc] }
  let a₂ : W₀Obj ⟶ Y :=
    { base := f₀
      base_structureMap := by
        have h1 : f₀ ≫ Y.structureMap = Spec.map (CommRingCat.ofHom (RingHom.id Ω)) := by
          rw [← cancel_mono (Spec (.of Ω)).isoSpec.hom, Category.assoc]
          have hnat := Scheme.toSpecΓ_naturality Y.structureMap
          change f₀ ≫ Y.structureMap ≫ (Spec (.of Ω)).toSpecΓ = _
          rw [hnat, ← Category.assoc]
          have hinv : f₀ ≫ Y.base.isoSpec.hom = Spec.map (CommRingCat.ofHom φ₀.toRingHom) := by
            dsimp only [f₀]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          change (f₀ ≫ Y.base.isoSpec.hom) ≫ Spec.map Y.structureMap.appTop = _
          rw [hinv, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
          let r : Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom c
          have hrc : (Scheme.ΓSpecIso (.of Ω)).inv.hom r = c := gamSpecIso_inv_hom c
          change φ₀ (Y.structureMap.appTop.hom c) = r
          rw [← hrc]
          exact φ₀.commutes r
        simpa using h1
      total := e₀.hom ≫ g₀
      isPullback := by simpa [Category.id_comp] using hsq₀.paste_horiz hg₀
      zero_total := by rw [← Category.assoc, he₀_zero, h0₀] }
  have ha₁_P : EllipticCurveGeom.pointsPullback (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
      (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total (EllObj.universalTatePoint (Spec (.of Ω))) =
      Q₀ := by
    have hpull_Qε : EllipticCurveGeom.pointsPullback hgW₀ h0W₀ Qε = Q₀ := by
      let fOver : Y₀ ⟶ Over.mk (𝟙 Bε) := Over.homMk fFst (Category.comp_id _)
      have hfOver_sε : fOver ≫ sε = s₀ := Over.OverMorphism.ext hfFst_sε
      have hsq_comm : e₀_bc.hom ≫ Xε.baseChangeFunctor.map fOver = gW₀Hom ≫ eId_bc.hom := by
        refine EllObj.hom_ext_of_comp (Xε.baseChangeFunctorHom (Over.mk (𝟙 Bε))) ?_ ?_
        · have hId : eId_bc.hom ≫ Xε.baseChangeFunctorHom (Over.mk (𝟙 Bε)) = 𝟙 Xε :=
            EllObj.isoBaseChange_hom_comp (𝟙 Xε)
          rw [Category.assoc, Xε.baseChangeFunctor_map_baseChangeFunctorHom fOver,
            EllObj.isoBaseChange_hom_comp, Category.assoc, hId, Category.comp_id]
        · simp only [EllObj.comp_base, EllObj.baseChangeFunctor_map_base,
            EllObj.isoBaseChange_hom_base, e₀_bc, eId_bc, fOver, gW₀Hom, Over.homMk_left]
          change 𝟙 (Spec (.of Ω)) ≫ fFst = fFst ≫ 𝟙 Bε
          rw [Category.id_comp, Category.comp_id]
      have hmap_α : (ModuliProblem.gammaOneNaive Bε L).map gW₀Hom.op αε = α₀ := by
        dsimp only [αε]
        rw [← Functor.map_comp_apply, ← op_comp, ← hsq_comm, op_comp, Functor.map_comp_apply]
        have hnat : (ModuliProblem.gammaOneNaive Bε L).map (Xε.baseChangeFunctor.map fOver).op βε =
            (ModuliProblem.gammaOneNaive Bε L).map e₀_bc.inv.op α₀ := by
          have h1 : (ModuliProblem.gammaOneNaive Bε L).map (Xε.baseChangeFunctor.map fOver).op βε =
              (Dε.representableBy Xε).homEquiv (fOver ≫ sε) :=
            ((Dε.representableBy Xε).homEquiv_comp fOver sε).symm
          rw [h1, hfOver_sε]
          exact Equiv.apply_symm_apply _ _
        rw [hnat, ← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      have hpt := congrArg pointOfGammaOneStruct hmap_α
      rw [pointOfGammaOneStruct_map, pointOfGammaOneStruct_gammaOneStructOfPoint] at hpt
      exact hpt
    have hcomp_pb : EllipticCurveGeom.pointsPullback
        (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
        (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total
        (EllObj.universalTatePoint (Spec (.of Ω))) =
        EllipticCurveGeom.pointsPullback hgW₀ h0W₀
          (EllipticCurveGeom.pointsPullback (kε ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
            (kε ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total
            (EllObj.universalTatePoint (Spec (.of Ω)))) := by
      have h1 := EllipticCurveGeom.pointsPullback_comp
        (hg := (EllObj.yOneι (Spec (.of Ω)) L).isPullback)
        (h0 := (EllObj.yOneι (Spec (.of Ω)) L).zero_total)
        a₁.isPullback a₁.zero_total (EllObj.universalTatePoint (Spec (.of Ω)))
      have h2 := EllipticCurveGeom.pointsPullback_comp
        (hg := kε.isPullback) (h0 := kε.zero_total)
        hgW₀ h0W₀ (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L))
      have h3 := EllipticCurveGeom.pointsPullback_comp
        (hg := (EllObj.yOneι (Spec (.of Ω)) L).isPullback)
        (h0 := (EllObj.yOneι (Spec (.of Ω)) L).zero_total)
        kε.isPullback kε.zero_total (EllObj.universalTatePoint (Spec (.of Ω)))
      rw [← yOnePoint_eq_pointsPullback h4] at h1 h3
      exact h1.trans (h2.trans (congrArg _ h3.symm))
    rw [hcomp_pb, hkε, hpull_Qε]
  have ha₂_P : EllipticCurveGeom.pointsPullback (a₂ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
      (a₂ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total (EllObj.universalTatePoint (Spec (.of Ω))) =
      Q₀ := by
    have h1 := EllipticCurveGeom.pointsPullback_comp
      (hg := (EllObj.yOneι (Spec (.of Ω)) L).isPullback)
      (h0 := (EllObj.yOneι (Spec (.of Ω)) L).zero_total)
      a₂.isPullback a₂.zero_total (EllObj.universalTatePoint (Spec (.of Ω)))
    rw [← yOnePoint_eq_pointsPullback h4] at h1
    refine h1.trans ?_
    symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]
    have hQ : Q₀.left ≫ e₀.hom = P₀.left := by simp [Q₀, Category.id_comp]
    have hP : P₀.left ≫ g₀ = f₀ ≫ (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L)).left :=
      EllipticCurveGeom.pointsPullback_left_comp hg₀ h0₀ _
    change Q₀.left ≫ e₀.hom ≫ g₀ = f₀ ≫ (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L)).left
    rw [← Category.assoc, hQ, hP]
  have ha_eq : a₁ = a₂ := (EllObj.existsUnique_hom_yOne h4 hQ₀_ord).unique ha₁_P ha₂_P
  have hbase_eq : fFst ≫ kε.base = f₀ := congrArg EllObj.Hom.base ha_eq
  apply RingHom.ext
  intro x
  have happ := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of Ω)).hom.hom (u.appTop.hom x)) hbase_eq
  have hlhs : (Scheme.ΓSpecIso (.of Ω)).hom.hom ((fFst ≫ kε.base).appTop.hom x) =
      TrivSqZeroExt.fstHom Ω Ω Ω (φ x) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    have hinv_k : (Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom (φ_ring x) =
        kε.base.appTop.hom x := gamSpecIso_inv_hom (kε.base.appTop.hom x)
    rw [← hinv_k, specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom (φ_ring x),
      gamSpecIso_hom_inv]
    rfl
  have hrhs : (Scheme.ΓSpecIso (.of Ω)).hom.hom (f₀.appTop.hom x) = φ₀ x := by
    rw [hf₀_app, RingHom.comp_apply, gamSpecIso_hom_inv]
    rfl
  exact hlhs.symm.trans (happ.trans hrhs)

/-- **Dual-number rigidity at `j₀ ∉ {0, 1728}`**: for any algebraically closed field `Ω` with
`IsUnit (L : Ω)` (`4 ≤ L`), any `Ω`-algebra map `φ : Y1CoordRing Ω L →ₐ[Ω] DualNumber Ω` sending
`y1JInvariant Ω L` to a constant `inl j₀` (`j₀ ≠ 0, 1728`) is constant: it factors through
`TrivSqZeroExt.inlHom Ω Ω`. -/
theorem dualNumber_eq_const_of_j_const {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLΩ : IsUnit (L : Ω))
    (φ : Y1CoordRing Ω L →ₐ[Ω] DualNumber Ω) {j₀ : Ω}
    (hj₀ : j₀ ≠ 0) (hj₀' : j₀ - 1728 ≠ 0)
    (hφj : φ (y1JInvariant Ω L) = TrivSqZeroExt.inl j₀) :
    φ.toRingHom = (TrivSqZeroExt.inlHom Ω Ω).comp
      ((TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp φ.toRingHom) := by
  let hjU : IsUnit j₀ := isUnit_iff_ne_zero.mpr hj₀
  let hjU' : IsUnit (j₀ - 1728) := isUnit_iff_ne_zero.mpr hj₀'
  let W₀ : WeierstrassCurve Ω := stdJCurve j₀ hjU hjU'
  let W₀ε : WeierstrassCurve (DualNumber Ω) := W₀.map (TrivSqZeroExt.inlHom Ω Ω)
  let Bε := Spec (.of (DualNumber Ω))
  let Y := EllObj.yOne (Spec (.of Ω)) L
  have : IsAffine Y.base := isAffine_yOne_of_isUnit Ω L hLΩ
  let fε : Bε ⟶ Y.base := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Y.base.isoSpec.inv
  have hfε_app : fε.appTop.hom = (Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom.comp φ.toRingHom :=
    specMap_yOne_appTop L hLΩ φ.toRingHom
  let Eε := Y.curve.baseChange fε
  let gε : Eε.carrier ⟶ Y.curve.carrier :=
    (Y.curve.baseChangeIso fε).hom ≫ pullback.fst Y.curve.structureMap fε
  have hgε : IsPullback gε Eε.structureMap Y.curve.structureMap fε :=
    Y.curve.isPullback_baseChange fε
  have h0ε : Eε.zero ≫ gε = fε ≫ Y.curve.zero := by simp [Eε, gε]
  let Pε := EllipticCurveGeom.pointsPullback hgε h0ε (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L))
  have hPε_ord : Eε.IsOfNaiveExactOrder Pε L :=
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := Spec (.of Ω)) (N := L)).pointsPullback hgε h0ε
  -- Since `DualNumber Ω` is a local ring, `Eε` admits a global Weierstrass model `W'`.
  have : IsLocalRing (DualNumber Ω) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    by_cases hx : x.fst = 0
    · right; exact isUnit_dualNumber_of_fst (by simp [hx])
    · left; exact isUnit_dualNumber_of_fst hx
  obtain ⟨W', _, e', he', h0'⟩ := Eε.exists_iso_toEllipticCurveGeom
  have hW'_j : W'.j = TrivSqZeroExt.inl j₀ := by
    have hj1 : W'.toEllipticCurveGeom.j = Eε.j := by
      have hsq : IsPullback e'.hom W'.toEllipticCurveGeom.structureMap Eε.structureMap (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp [he']⟩
      have h := (EllipticCurveGeom.appTop_j_of_isPullback hsq (by simp [h0'])).symm
      rw [Scheme.Hom.id_appTop] at h
      exact h
    have hj2 : Eε.j = fε.appTop Y.curve.j :=
      (EllipticCurveGeom.appTop_j_of_isPullback hgε h0ε).symm
    have hj3 : (Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom W'.j =
        (Scheme.ΓSpecIso (.of (DualNumber Ω))).inv.hom (TrivSqZeroExt.inl j₀) := by
      rw [← WeierstrassCurve.j_toEllipticCurveGeom W', hj1, hj2]
      have hY_j : Y.curve.j = y1JInvariant Ω L := (y1JInvariant_eq_j Ω L).symm
      rw [hY_j]
      change fε.appTop.hom (y1JInvariant Ω L) = _
      rw [hfε_app, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφj]
    rw [← gamSpecIso_hom_inv W'.j, hj3, gamSpecIso_hom_inv]
  -- Identify the closed fiber `W'.map fst` with `W₀` via a variable change `C₀`, lifted to `Ω[ε]`.
  have hW'fst_j : (W'.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom).j = W₀.j := by
    rw [WeierstrassCurve.map_j, hW'_j, stdJCurve_j]; rfl
  obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
    (W'.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom) W₀ hW'fst_j
  let C₀_lift : WeierstrassCurve.VariableChange (DualNumber Ω) :=
    ⟨Units.map (TrivSqZeroExt.inlHom Ω Ω).toMonoidHom C₀.u,
      TrivSqZeroExt.inl C₀.r, TrivSqZeroExt.inl C₀.s, TrivSqZeroExt.inl C₀.t⟩
  let W'' := C₀_lift • W'
  have hW''_fst : W''.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom = W₀ := by
    have hC₀_map : C₀_lift.map (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom = C₀ := by
      ext <;> rfl
    have h := W'.map_variableChange C₀_lift (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom
    rw [hC₀_map] at h
    exact h.symm.trans hC₀
  have hW''_j : W''.j = TrivSqZeroExt.inl j₀ := by
    rw [WeierstrassCurve.variableChange_j, hW'_j]
  -- Apply all-characteristic dual-number rigidity to identify `W''` with `W₀ε`.
  obtain ⟨C₁, hC₁⟩ := exists_variableChange_stdJCurve_dualNumber hj₀ hj₀' W'' hW''_fst hW''_j
  let Ctot : WeierstrassCurve.VariableChange (DualNumber Ω) := C₁ * C₀_lift
  have hCtot : Ctot • W' = W₀ε := by rw [mul_smul]; exact hC₁
  let eε : W₀ε.toEllipticCurveGeom.carrier ≅ Eε.carrier :=
    W₀ε.toEllipticCurveGeomIso.trans
      ((eqToIso (congrArg WeierstrassCurve.projModel hCtot.symm)).trans
        ((W'.projModelVariableChangeIso Ctot).trans (W'.toEllipticCurveGeomIso.symm.trans e')))
  have heε_str : eε.hom ≫ Eε.structureMap = W₀ε.toEllipticCurveGeom.structureMap := by
    simp only [eε, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, he']
    rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc,
      WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver]
    have htr : eqToHom (congrArg WeierstrassCurve.projModel hCtot.symm) ≫
        (Ctot • W').projModelOver = W₀ε.projModelOver :=
      WeierstrassCurve.eqToHom_projModelOver hCtot.symm
    rw [htr, WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have heε_zero : W₀ε.toEllipticCurveGeom.zero ≫ eε.hom = Eε.zero := by
    simp only [eε, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
    have htr : W₀ε.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel hCtot.symm) =
        (Ctot • W').projModelZero := by
      have h := eqToHom_naturality (fun W : WeierstrassCurve _ ↦ W.projModelZero) hCtot.symm
      simpa only [eqToHom_refl, Category.id_comp] using h
    rw [reassoc_of% htr, WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom_assoc,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc, h0']
  have hsqε : IsPullback eε.hom W₀ε.toEllipticCurveGeom.structureMap Eε.structureMap (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp [heε_str]⟩
  have h0_sqε : W₀ε.toEllipticCurveGeom.zero ≫ eε.hom = 𝟙 _ ≫ Eε.zero := by simp [heε_zero]
  let Qε := EllipticCurveGeom.pointsPullback hsqε h0_sqε Pε
  have hQε_ord : W₀ε.toEllipticCurveGeom.IsOfNaiveExactOrder Qε L :=
    hPε_ord.pointsPullback hsqε h0_sqε
  -- Compare `Qε` with the constant pullback of its closed fiber via formal unramifiedness of `M₀`.
  let fInl : Bε ⟶ Spec (.of Ω) := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω Ω))
  let fFst : Spec (.of Ω) ⟶ Bε :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom)
  have hfFst_fInl : fFst ≫ fInl = 𝟙 (Spec (.of Ω)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  let hW₀_pb := weierstrassMapEllHom (TrivSqZeroExt.inlHom Ω Ω) W₀
  let gInl : W₀ε.toEllipticCurveGeom.carrier ⟶ W₀.toEllipticCurveGeom.carrier :=
    W₀ε.toEllipticCurveGeomIso.hom ≫ W₀.projModelBaseChange (TrivSqZeroExt.inlHom Ω Ω) ≫
      W₀.toEllipticCurveGeomIso.inv
  have hLΩB : ∀ b : Spec (.of Ω), (L : (Spec (.of Ω)).residueField b) ≠ 0 := fun b ↦ by
    simpa only [map_natCast] using
      (hLΩ.map (algebraMap Ω ((Spec (.of Ω)).residueField b))).ne_zero
  let D₀ := ModuliProblem.gammaOneNaiveRelRepData (B := Spec (.of Ω)) (N := L)
  let X₀ : EllObj (Spec (.of Ω)) := ⟨Spec (.of Ω), 𝟙 _, W₀.toEllipticCurveGeom⟩
  let M₀ : Over (Spec (.of Ω)) := D₀.rep X₀
  have : IsFinite M₀.hom := (D₀.hasProperty_iff.mp
    (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData hLΩB)) X₀
  have : Etale M₀.hom := (D₀.hasProperty_iff.mp
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hLΩB)) X₀
  have : IsAffine M₀.left := isAffine_of_isAffineHom M₀.hom
  let A₀ := Γ(M₀.left, ⊤)
  let _ : Algebra Ω A₀ := (M₀.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of Ω)).inv.hom).toAlgebra
  have hEt_A₀ : Algebra.Etale Ω A₀ := by
    have hspec : Etale (Spec.map ((Scheme.ΓSpecIso (.of Ω)).inv ≫ M₀.hom.appTop)) := by
      have heq : M₀.left.isoSpec.inv ≫ M₀.hom =
          Spec.map ((Scheme.ΓSpecIso (.of Ω)).inv ≫ M₀.hom.appTop) := by
        rw [← cancel_mono (Spec (.of Ω)).isoSpec.hom, Category.assoc]
        have hnat := Scheme.toSpecΓ_naturality M₀.hom
        change M₀.left.isoSpec.inv ≫ M₀.hom ≫ (Spec (.of Ω)).toSpecΓ = _
        rw [hnat, ← Category.assoc]
        have hinv : M₀.left.isoSpec.inv ≫ M₀.left.toSpecΓ = 𝟙 _ := M₀.left.isoSpec.inv_hom_id
        rw [hinv, Category.id_comp, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.hom_inv_id_assoc]
      have h1 : Etale (M₀.left.isoSpec.inv ≫ M₀.hom) := inferInstance
      simpa [heq] using h1
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hspec)
  have _ : Algebra.FormallyUnramified Ω A₀ := inferInstance
  -- Convert `Qε` into `s₁ : Over.mk fInl ⟶ M₀` via `EllObj.isoBaseChange`, vs `endOv ≫ s₁`.
  let W₀εObj : EllObj (Spec (.of Ω)) := ⟨Bε, fInl, W₀ε.toEllipticCurveGeom⟩
  let gInlHom : W₀εObj ⟶ X₀ :=
    { base := fInl
      base_structureMap := Category.comp_id _
      total := gInl
      isPullback := hW₀_pb.1
      zero_total := hW₀_pb.2 }
  let eBC : W₀εObj ≅ X₀.baseChangeFunctor.obj (Over.mk fInl) := EllObj.isoBaseChange gInlHom
  let αε : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).obj (op W₀εObj) :=
    gammaOneStructOfPoint (X := W₀εObj) hQε_ord
  let s₁ : Over.mk fInl ⟶ M₀ := (D₀.representableBy X₀).homEquiv.symm
    ((ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map eBC.inv.op αε)
  let endOv : Over.mk fInl ⟶ Over.mk fInl :=
    Over.homMk (fInl ≫ fFst) (by
      dsimp only [Over.mk_hom]
      rw [Category.assoc, hfFst_fInl, Category.comp_id])
  let s₂ : Over.mk fInl ⟶ M₀ := endOv ≫ s₁
  have hs₁_eq_s₂ : s₁ = s₂ := by
    have hring_eq : ((Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom.comp s₁.left.appTop.hom) =
        ((Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom.comp s₂.left.appTop.hom) := by
      let h₁ : A₀ →ₐ[Ω] DualNumber Ω :=
        { toRingHom := (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom.comp s₁.left.appTop.hom
          commutes' := fun c ↦ by
            have hw : s₁.left ≫ M₀.hom = fInl := Over.w s₁
            have happ := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom
              (u.appTop.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) hw
            have hnat := specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.inlHom Ω Ω) c
            change (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom
              (s₁.left.appTop.hom (M₀.hom.appTop.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) =
              TrivSqZeroExt.inlHom Ω Ω c
            rw [← gamSpecIso_hom_inv (TrivSqZeroExt.inlHom Ω Ω c), ← hnat]
            simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
              using happ }
      let h₂ : A₀ →ₐ[Ω] DualNumber Ω :=
        { toRingHom := (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom.comp s₂.left.appTop.hom
          commutes' := fun c ↦ by
            have hw : s₂.left ≫ M₀.hom = fInl := Over.w s₂
            have happ := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom
              (u.appTop.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) hw
            have hnat := specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.inlHom Ω Ω) c
            change (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom
              (s₂.left.appTop.hom (M₀.hom.appTop.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) =
              TrivSqZeroExt.inlHom Ω Ω c
            rw [← gamSpecIso_hom_inv (TrivSqZeroExt.inlHom Ω Ω c), ← hnat]
            simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
              using happ }
      have hfst_eq : (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp h₁.toRingHom =
          (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom.comp h₂.toRingHom := by
        apply RingHom.ext; intro x
        have hcomp_s : fFst ≫ s₂.left = fFst ≫ s₁.left := by
          change fFst ≫ (fInl ≫ fFst) ≫ s₁.left = fFst ≫ s₁.left
          rw [← Category.assoc, ← Category.assoc, hfFst_fInl, Category.id_comp]
        have happ := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of Ω)).hom.hom (u.appTop.hom x)) hcomp_s
        have hstep (s : Bε ⟶ M₀.left) :
            (Scheme.ΓSpecIso (.of Ω)).hom.hom ((fFst ≫ s).appTop.hom x) =
              TrivSqZeroExt.fstHom Ω Ω Ω
                ((Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom (s.appTop.hom x)) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
          have hinv_s := gamSpecIso_inv_hom (s.appTop.hom x)
          conv_lhs => rw [← hinv_s]
          rw [specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom _,
            gamSpecIso_hom_inv]
          rfl
        rw [hstep s₂.left, hstep s₁.left] at happ
        exact happ.symm
      exact congrArg AlgHom.toRingHom
        (Algebra.FormallyUnramified.lift_unique_of_ringHom
          (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom (isNilpotent_ker_fst Ω) h₁ h₂ hfst_eq)
    apply Over.OverMorphism.ext
    rw [← cancel_mono M₀.left.isoSpec.hom]
    have hnat (s : Bε ⟶ M₀.left) :
        s ≫ M₀.left.isoSpec.hom =
          Spec.map (CommRingCat.ofHom
            ((Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom.comp s.appTop.hom)) := by
      have h := Scheme.toSpecΓ_naturality s
      change s ≫ M₀.left.toSpecΓ = _
      rw [h]
      change (Spec (.of (DualNumber Ω))).isoSpec.hom ≫ Spec.map s.appTop = _
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp]
      rfl
    rw [hnat s₁.left, hnat s₂.left, hring_eq]
  -- Deduce `fε = (fInl ≫ fFst) ≫ fε` by uniqueness of classifying morphisms into `Y₁(L)_Ω`.
  let a₁ : W₀εObj ⟶ Y :=
    { base := fε
      base_structureMap := by
        rw [← cancel_mono (Spec (.of Ω)).isoSpec.hom, Category.assoc]
        have hnat := Scheme.toSpecΓ_naturality Y.structureMap
        change fε ≫ Y.structureMap ≫ (Spec (.of Ω)).toSpecΓ = _
        rw [hnat, ← Category.assoc]
        have hinv : fε ≫ Y.base.isoSpec.hom = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
          dsimp only [fε]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        change (fε ≫ Y.base.isoSpec.hom) ≫ Spec.map Y.structureMap.appTop = _
        rw [hinv, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
        let r : Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom c
        have hrc : (Scheme.ΓSpecIso (.of Ω)).inv.hom r = c := gamSpecIso_inv_hom c
        change φ (Y.structureMap.appTop.hom c) = TrivSqZeroExt.inl r
        rw [← hrc]
        exact φ.commutes r
      total := eε.hom ≫ gε
      isPullback := by simpa [Category.id_comp] using hsqε.paste_horiz hgε
      zero_total := by rw [← Category.assoc, heε_zero, h0ε] }
  let gConstHom : W₀εObj ⟶ W₀εObj := eBC.hom ≫ X₀.baseChangeFunctor.map endOv ≫ eBC.inv
  have hgConstHom_base : gConstHom.base = fInl ≫ fFst := by
    simp only [gConstHom, EllObj.comp_base, EllObj.baseChangeFunctor_map_base,
      EllObj.isoBaseChange_hom_base, EllObj.isoBaseChange_inv_base, eBC, endOv, Over.homMk_left]
    change 𝟙 Bε ≫ (fInl ≫ fFst) ≫ 𝟙 Bε = fInl ≫ fFst
    rw [Category.id_comp, Category.comp_id]
  let a₂ : W₀εObj ⟶ Y := gConstHom ≫ a₁
  have ha₁_P : EllipticCurveGeom.pointsPullback (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
      (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total (EllObj.universalTatePoint (Spec (.of Ω))) =
      Qε := by
    have h1 := EllipticCurveGeom.pointsPullback_comp
      (hg := (EllObj.yOneι (Spec (.of Ω)) L).isPullback)
      (h0 := (EllObj.yOneι (Spec (.of Ω)) L).zero_total)
      a₁.isPullback a₁.zero_total (EllObj.universalTatePoint (Spec (.of Ω)))
    rw [← yOnePoint_eq_pointsPullback h4] at h1
    refine h1.trans ?_
    symm; rw [EllipticCurveGeom.eq_pointsPullback_iff]
    have hQ : Qε.left ≫ eε.hom = Pε.left := by simp [Qε, Category.id_comp]
    have hP : Pε.left ≫ gε = fε ≫ (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L)).left :=
      EllipticCurveGeom.pointsPullback_left_comp hgε h0ε _
    change Qε.left ≫ eε.hom ≫ gε = fε ≫ (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L)).left
    rw [← Category.assoc, hQ, hP]
  have ha₂_P : EllipticCurveGeom.pointsPullback (a₂ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
      (a₂ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total (EllObj.universalTatePoint (Spec (.of Ω))) =
      Qε := by
    have hfix : EllipticCurveGeom.pointsPullback gConstHom.isPullback gConstHom.zero_total Qε =
        Qε := by
      have hmap_α : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map gConstHom.op αε = αε := by
        dsimp only [gConstHom]
        rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        have hs1_eq : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map eBC.inv.op αε =
            (D₀.representableBy X₀).homEquiv s₁ := (Equiv.apply_symm_apply _ _).symm
        let β₁ : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).obj
            (op (X₀.baseChangeFunctor.obj (Over.mk fInl))) :=
          (D₀.representableBy X₀).homEquiv s₁
        have hnat : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map
            (X₀.baseChangeFunctor.map endOv).op β₁ = β₁ := by
          have h1 : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map
              (X₀.baseChangeFunctor.map endOv).op β₁ =
              (D₀.representableBy X₀).homEquiv (endOv ≫ s₁) :=
            ((D₀.representableBy X₀).homEquiv_comp endOv s₁).symm
          rw [h1, show endOv ≫ s₁ = s₁ from hs₁_eq_s₂.symm]
        have hstep : (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map
            (X₀.baseChangeFunctor.map endOv).op
            ((ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map eBC.inv.op αε) =
            (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map eBC.inv.op αε := by
          rw [show (ModuliProblem.gammaOneNaive (Spec (.of Ω)) L).map eBC.inv.op αε = β₁ from
            hs1_eq, hnat]
        rw [hstep, ← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      have hpt := congrArg pointOfGammaOneStruct hmap_α
      rw [pointOfGammaOneStruct_map, pointOfGammaOneStruct_gammaOneStructOfPoint] at hpt
      exact hpt
    have hcomp_pb : EllipticCurveGeom.pointsPullback
        (a₂ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
        (a₂ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total
        (EllObj.universalTatePoint (Spec (.of Ω))) =
        EllipticCurveGeom.pointsPullback gConstHom.isPullback gConstHom.zero_total
          (EllipticCurveGeom.pointsPullback (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).isPullback
            (a₁ ≫ EllObj.yOneι (Spec (.of Ω)) L).zero_total
            (EllObj.universalTatePoint (Spec (.of Ω)))) := by
      have h1 := EllipticCurveGeom.pointsPullback_comp
        (hg := (EllObj.yOneι (Spec (.of Ω)) L).isPullback)
        (h0 := (EllObj.yOneι (Spec (.of Ω)) L).zero_total)
        a₂.isPullback a₂.zero_total (EllObj.universalTatePoint (Spec (.of Ω)))
      have h2 := EllipticCurveGeom.pointsPullback_comp
        (hg := a₁.isPullback) (h0 := a₁.zero_total)
        gConstHom.isPullback gConstHom.zero_total (EllObj.yOnePoint (B := Spec (.of Ω)) (N := L))
      have h3 := EllipticCurveGeom.pointsPullback_comp
        (hg := (EllObj.yOneι (Spec (.of Ω)) L).isPullback)
        (h0 := (EllObj.yOneι (Spec (.of Ω)) L).zero_total)
        a₁.isPullback a₁.zero_total (EllObj.universalTatePoint (Spec (.of Ω)))
      rw [← yOnePoint_eq_pointsPullback h4] at h1 h3
      exact h1.trans (h2.trans (congrArg _ h3.symm))
    rw [hcomp_pb, ha₁_P, hfix]
  have ha_eq : a₁ = a₂ := (EllObj.existsUnique_hom_yOne h4 hQε_ord).unique ha₁_P ha₂_P
  have hbase_eq : fε = (fInl ≫ fFst) ≫ fε := by
    have h := congrArg EllObj.Hom.base ha_eq
    simpa only [a₁, a₂, EllObj.comp_base, hgConstHom_base] using h
  apply RingHom.ext
  intro x
  have happ := congrArg (fun u ↦ (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom (u.appTop.hom x))
    hbase_eq
  have hlhs : (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom (fε.appTop.hom x) = φ x := by
    rw [hfε_app, RingHom.comp_apply, gamSpecIso_hom_inv]
    rfl
  have hrhs : (Scheme.ΓSpecIso (.of (DualNumber Ω))).hom.hom (((fInl ≫ fFst) ≫ fε).appTop.hom x) =
      TrivSqZeroExt.inl (TrivSqZeroExt.fstHom Ω Ω Ω (φ x)) := by
    rw [Scheme.Hom.comp_appTop (fInl ≫ fFst) fε, CommRingCat.hom_comp, RingHom.comp_apply,
      hfε_app, RingHom.comp_apply, Scheme.Hom.comp_appTop fInl fFst, CommRingCat.hom_comp,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom (φ x),
      specMap_appTop_gamSpecIso_inv (TrivSqZeroExt.inlHom Ω Ω),
      gamSpecIso_hom_inv]
    rfl
  exact hlhs.symm.trans (happ.trans hrhs)

end DualNumberModuli

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
