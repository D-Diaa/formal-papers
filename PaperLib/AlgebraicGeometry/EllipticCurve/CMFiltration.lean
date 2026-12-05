/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EllipticCurve.CMFormalSeries
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Filtration
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.KerReduction
public import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

import Mathlib.RingTheory.Localization.Integer
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Wronskian
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Formal-Group Filtration and Pointwise Evaluation of Integral Formal Series

For an integral Weierstrass curve `W : WeierstrassCurve 𝒪[K]` over a nonarchimedean local field `K`
whose generic fiber `W.baseChange K` is elliptic, this module constructs the local-field formal
parametrization `formalPointLocalField`, the filtration subgroups `localFieldFiltration n`
(`E_0(K)` of nonsingular reduction and `E_n(K)` parametrized by `𝓂[K] ^ n` for `n ≥ 1`), the graded
quotient equivalence `localFieldFiltrationGradedEquiv : E_n(K) / E_{n+1}(K) ≃+ 𝓀[K]`, and the
`𝔪`-adic filtration valuation `filtrationVal : (W.baseChange K).toAffine.Point → ℕ∞`.

When `K` has characteristic zero, we define `HasIntegralFormalSeries` for endomorphisms `φ` of
`W.baseChange K` whose formal power series `homFormalSeries φ` lifts to `𝒪[K]⟦X⟧`, prove closure
under ring operations and quadratic CM endomorphisms
(`hasIntegralFormalSeries_of_quadratic_le_zero`), and establish the pointwise bridge
`pointMap_formalPointLocalField_eq`: `φ.pointMap` on `E_1(K)` is computed by evaluating
`integralFormalSeries` on `𝓂[K]`.

## Main declarations

* `WeierstrassCurve.formalPointLocalField`, `WeierstrassCurve.formalParamLocalField`: formal-group
  parametrization and inverse parameter map on `E_1(K)`.
* `WeierstrassCurve.localFieldFiltration`, `WeierstrassCurve.localFieldFiltrationGradedEquiv`,
  `WeierstrassCurve.filtrationVal`: Streng's filtration subgroups `E_n(K)`, graded additive
  isomorphism `E_n(K) / E_{n+1}(K) ≃+ 𝓀[K]`, and extended additive valuation on `W(K)`.
* `WeierstrassCurve.HasIntegralFormalSeries`, `WeierstrassCurve.integralFormalSeries`,
  `WeierstrassCurve.hasIntegralFormalSeries_of_quadratic_le_zero`.
* `WeierstrassCurve.pointMap_formalPointLocalField_eq`: `φ.pointMap` agrees with power-series
  evaluation of `integralFormalSeries` on `𝓂[K]`.
-/

public section

noncomputable section

open Polynomial PowerSeries IsLocalRing ValuativeRel TauCeti TauCeti.Isogeny
open scoped LaurentSeries PowerSeries

namespace WeierstrassCurve

/-! ### Part 1: Local-field formal group parametrization and filtration subgroups -/

section LocalFieldParametrization

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Right topological-group uniform space on a local field `K`. -/
local instance instUniformSpaceLocalField : UniformSpace K :=
  IsTopologicalAddGroup.rightUniformSpace K

local instance instIsUniformAddGroupLocalField : IsUniformAddGroup K :=
  isUniformAddGroup_of_addCommGroup

/-- Right topological-group uniform space on the valuation ring `𝒪[K]`. -/
local instance instUniformSpaceValuationRing : UniformSpace 𝒪[K] :=
  IsTopologicalAddGroup.rightUniformSpace 𝒪[K]

local instance instIsUniformAddGroupValuationRing : IsUniformAddGroup 𝒪[K] :=
  isUniformAddGroup_of_addCommGroup

local instance instIsLinearTopologyValuationRing : IsLinearTopology 𝒪[K] 𝒪[K] :=
  (TauCeti.isAdic_maximalIdeal K).isLinearTopology

local instance instFactIsAdicMaximalIdeal : Fact (IsAdic 𝓂[K]) :=
  ⟨TauCeti.isAdic_maximalIdeal K⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem valuation_coe_isUnit_localField {a : 𝒪[K]} (ha : IsUnit a) :
    valuation K (a : K) = 1 :=
  (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp ha

private theorem valuation_formalInverseEval_localField (W : WeierstrassCurve 𝒪[K])
    {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    valuation K (W.formalInverseEval t : K) = valuation K (t : K) := by
  have hE : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  rw [W.formalInverseEval_eq hE]
  push_cast
  rw [Valuation.map_neg, map_mul,
    valuation_coe_isUnit_localField (W.isUnit_formalInverseDenomInvEval hE), mul_one]

private theorem valuation_formalWEval_localField (W : WeierstrassCurve 𝒪[K])
    {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    valuation K (W.formalWEval t : K) = valuation K (t : K) ^ 3 := by
  have hE : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  rw [W.formalWEval_eq_pow_mul_formalUEval hE]
  push_cast
  rw [map_mul, map_pow, valuation_coe_isUnit_localField (W.isUnit_formalUEval hE), mul_one]

private theorem eq_two_of_formalInverseEval_self_localField (W : WeierstrassCurve 𝒪[K])
    {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) (ht0 : t ≠ 0) (hfix : t = W.formalInverseEval t) :
    (2 : 𝒪[K]) = W.a₁ * t + W.a₃ * W.formalWEval t := by
  have hE : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  have h := W.formalInverseEval_mul_formalInverseDenomEval hE
  rw [← hfix, W.formalInverseDenomEval_eq hE] at h
  exact mul_left_cancel₀ ht0 (by linear_combination h)

private theorem exists_mem_maximalIdeal_valuation_lt_localField {a b : 𝒪[K]}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ s : 𝒪[K], s ∈ 𝓂[K] ∧ s ≠ 0 ∧ valuation K (s : K) < valuation K (a : K) ∧
      valuation K (s : K) < valuation K (b : K) ∧ valuation K (s : K) < 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have ha0 : valuation K (a : K) ≠ 0 := by simpa using ha
  have hb0 : valuation K (b : K) ≠ 0 := by simpa using hb
  obtain ⟨na, hna⟩ := hπ.exists_valuation_pow_lt (Units.mk0 _ ha0)
  obtain ⟨nb, hnb⟩ := hπ.exists_valuation_pow_lt (Units.mk0 _ hb0)
  let m := max 1 (max na nb)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hma : na ≤ m := (le_max_left na nb).trans (le_max_right _ _)
  have hmb : nb ≤ m := (le_max_right na nb).trans (le_max_right _ _)
  have hπm : π ∈ 𝓂[K] := (mem_maximalIdeal π).2 hπ.not_isUnit
  have hπ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hπ0 : 0 < valuation K (π : K) := zero_lt_iff.mpr (by simpa using hπ.ne_zero)
  refine ⟨π ^ m, Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hπm m),
    pow_ne_zero m hπ.ne_zero, ?_, ?_, ?_⟩
  · push_cast; rw [map_pow]; exact (pow_le_pow_of_le_one hπ0.le hπ1.le hma).trans_lt hna
  · push_cast; rw [map_pow]; exact (pow_le_pow_of_le_one hπ0.le hπ1.le hmb).trans_lt hnb
  · push_cast; rw [map_pow]
    exact (pow_le_pow_of_le_one hπ0.le hπ1.le hm1).trans_lt (by simpa using hπ1)

private theorem exists_aux_param_localField (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) (ht0 : t ≠ 0) :
    ∃ s : 𝒪[K], s ∈ 𝓂[K] ∧ s ≠ 0 ∧ s ≠ t ∧ s ≠ W.formalInverseEval t ∧
      s ≠ W.formalInverseEval s := by
  have hmk {b : 𝒪[K]} (hb : b ≠ 0)
      (hnot : ∀ {s : 𝒪[K]}, s ∈ 𝓂[K] → s ≠ 0 → valuation K (s : K) < valuation K (b : K) →
        valuation K (s : K) < 1 → ((2 : 𝒪[K]) : K) = (W.a₁ * s + W.a₃ * W.formalWEval s : K) →
        False) :
      ∃ s : 𝒪[K], s ∈ 𝓂[K] ∧ s ≠ 0 ∧ s ≠ t ∧ s ≠ W.formalInverseEval t ∧
        s ≠ W.formalInverseEval s := by
    obtain ⟨s, hsm, hs0, hst, hsb, hsone⟩ := exists_mem_maximalIdeal_valuation_lt_localField ht0 hb
    refine ⟨s, hsm, hs0, fun h ↦ hst.ne (by rw [h]),
      fun h ↦ (valuation_formalInverseEval_localField W ht ▸ hst).ne (by rw [h]), fun hfix ↦ ?_⟩
    have hcoe := congrArg (fun a : 𝒪[K] ↦ (a : K))
      (eq_two_of_formalInverseEval_self_localField W hsm hs0 hfix)
    push_cast at hcoe
    exact hnot hsm hs0 hsb hsone hcoe
  have h2coe : ((2 : 𝒪[K]) : K) = (2 : K) := rfl
  by_cases htwo : (2 : K) = 0
  · have htwo' : ((2 : 𝒪[K]) : K) = 0 := h2coe.trans htwo
    have ha₁a₃ : (W.a₁ : K) ≠ 0 ∨ (W.a₃ : K) ≠ 0 := by
      simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        Algebra.algebraMap_ofSubsemiring_apply] using
        (W.baseChange K).a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero
          (W.baseChange K).isUnit_Δ.ne_zero htwo
    by_cases ha₁ : (W.a₁ : K) = 0
    · refine hmk (b := W.a₃) (fun h ↦ ha₁a₃.resolve_left (· ha₁) (by simp [h]))
        fun {s} hsm hs0 _ _ hcoe ↦ ?_
      rw [htwo', ha₁, zero_mul, zero_add] at hcoe
      exact mul_ne_zero (ha₁a₃.resolve_left (· ha₁)) (W.algebraMap_formalWEval_ne_zero
        ((TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem hsm)
        ((FaithfulSMul.algebraMap_injective 𝒪[K] K).ne hs0)) hcoe.symm
    · refine hmk (b := W.a₁) (fun h ↦ ha₁ (by simp [h])) fun {s} hsm hs0 hsa₁ hsone hcoe ↦ ?_
      rw [htwo'] at hcoe
      have hsval0 : 0 < valuation K (s : K) := pos_iff_ne_zero.mpr (by simpa using hs0)
      have hsq : valuation K (s : K) ^ 2 < valuation K (W.a₁ : K) :=
        (pow_lt_self_of_lt_one₀ hsval0 hsone one_lt_two).trans hsa₁
      have hw_le : valuation K (W.a₃ * W.formalWEval s : K) ≤ valuation K (s : K) ^ 3 := by
        rw [map_mul, valuation_formalWEval_localField W hsm]
        exact (mul_le_mul' W.a₃.property le_rfl).trans_eq (one_mul _)
      have hval : valuation K (W.a₃ * W.formalWEval s : K) < valuation K (W.a₁ * s : K) :=
        hw_le.trans_lt (by rw [map_mul, pow_succ]; exact mul_lt_mul_of_pos_right hsq hsval0)
      exact hval.ne (by rw [eq_neg_of_add_eq_zero_left hcoe.symm, Valuation.map_neg])
  · refine hmk (b := 2) (fun h ↦ htwo (h2coe.symm.trans (congrArg Subtype.val h)))
      fun {s} hsm _ hs2 _ hcoe ↦ hs2.not_ge ?_
    have hw_le : valuation K (W.formalWEval s : K) ≤ valuation K (s : K) := by
      rw [valuation_formalWEval_localField W hsm, pow_succ' _ 2]
      exact (mul_le_mul' le_rfl (pow_le_one' s.property 2)).trans_eq (mul_one _)
    rw [hcoe]
    refine ((valuation K).map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' W.a₁.property le_rfl).trans_eq (one_mul _)
    · rw [map_mul]; exact (mul_le_mul' W.a₃.property hw_le).trans_eq (one_mul _)

section WithoutDecidableEq

variable (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]

/-- The point of `W(K)` attached to a formal-group parameter `t ∈ 𝓂[K]`. -/
def formalPointLocalField {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) : (W.baseChange K).toAffine.Point :=
  W.formalPoint (K := K) (TauCeti.isAdic_maximalIdeal K) ht

@[simp]
theorem formalPointLocalField_zero : W.formalPointLocalField 𝓂[K].zero_mem = 0 :=
  W.formalPoint_of_param_eq_zero (TauCeti.isAdic_maximalIdeal K) 𝓂[K].zero_mem rfl

theorem formalPointLocalField_eq_zero_iff {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    W.formalPointLocalField ht = 0 ↔ t = 0 :=
  W.formalPoint_eq_zero_iff (TauCeti.isAdic_maximalIdeal K) ht

/-- The formal-group parametrization `t ↦ W.formalPointLocalField ht` is injective on `𝓂[K]`. -/
theorem formalPointLocalField_injective {t₁ t₂ : 𝒪[K]} (ht₁ : t₁ ∈ 𝓂[K]) (ht₂ : t₂ ∈ 𝓂[K])
    (h : W.formalPointLocalField ht₁ = W.formalPointLocalField ht₂) : t₁ = t₂ :=
  congrArg Subtype.val (W.formalPoint_injective (K := K) (TauCeti.isAdic_maximalIdeal K)
    (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h)

/-- A nonzero parameter `t ∈ 𝓂[K]` gives a point whose `x`-coordinate has valuation `> 1`. -/
theorem one_lt_valuation_xCoord_formalPointLocalField {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) (ht0 : t ≠ 0) :
    1 < valuation K (W.formalPointLocalField ht).xCoord := by
  have hE : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  have hkey := congrArg (valuation K)
    (W.xCoord_formalPoint_mul_eq_one (K := K) (TauCeti.isAdic_maximalIdeal K) ht ht0)
  rw [map_mul, map_one] at hkey
  have hsmall : valuation K (algebraMap 𝒪[K] K (t ^ 2 * W.formalUEval t)) < 1 := by
    change valuation K ((t ^ 2 * W.formalUEval t : 𝒪[K]) : K) < 1
    push_cast
    rw [map_mul, map_pow, valuation_coe_isUnit_localField (W.isUnit_formalUEval hE), mul_one, sq]
    calc valuation K (t : K) * valuation K (t : K)
        ≤ 1 * valuation K (t : K) := mul_le_mul' t.property le_rfl
      _ = valuation K (t : K) := one_mul _
      _ < 1 := (Valuation.mem_maximalIdeal_iff _ (valuation K)).mp ht
  by_contra hle
  push Not at hle
  exact ((mul_le_mul' hle le_rfl).trans_eq (one_mul _)).trans_lt hsmall |>.ne hkey

/-- The `x`-coordinate of `W.formalPointLocalField ht` (`t ≠ 0`) satisfies
`x * (t ^ 2 * W.formalUEval t) = 1`. -/
theorem xCoord_formalPointLocalField_mul_eq_one {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) (ht0 : t ≠ 0) :
    (W.formalPointLocalField ht).xCoord * algebraMap 𝒪[K] K (t ^ 2 * W.formalUEval t) = 1 :=
  W.xCoord_formalPoint_mul_eq_one (K := K) (TauCeti.isAdic_maximalIdeal K) ht ht0

/-- Every point of `W(K)` whose `x`-coordinate has valuation strictly greater than `1` lies in the
image of `W.formalPointLocalField`. -/
theorem exists_formalPointLocalField_eq_of_one_lt {P : (W.baseChange K).toAffine.Point}
    (hP : 1 < valuation K P.xCoord) :
    ∃ (t : 𝒪[K]) (ht : t ∈ 𝓂[K]), W.formalPointLocalField ht = P := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [Affine.Point.xCoord_some] at hP
  have _ : WeierstrassCurve.IsIntegral (valuation K).valuationSubring (W.baseChange K) := ⟨W, rfl⟩
  have hlt : valuation K x < valuation K y := Affine.valuation_x_lt_valuation_y (valuation K)
    hns.left hP
  have hy1 : (1 : ValueGroupWithZero K) < valuation K y := hP.trans hlt
  have hyv0 : (0 : ValueGroupWithZero K) < valuation K y := zero_lt_one.trans hy1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have htv : valuation K (-(x / y)) < 1 := by
    rw [Valuation.map_neg, map_div₀]; exact (div_lt_one₀ hyv0).mpr hlt
  have hsv : valuation K (-y⁻¹) < 1 := by
    rw [Valuation.map_neg, map_inv₀]; exact (inv_lt_one₀ hyv0).mpr hy1
  let t : 𝒪[K] := ⟨-(x / y), htv.le⟩
  let s : 𝒪[K] := ⟨-y⁻¹, hsv.le⟩
  have htm : t ∈ 𝓂[K] := (Valuation.mem_maximalIdeal_iff _ (valuation K)).mpr htv
  have hsm : s ∈ 𝓂[K] := (Valuation.mem_maximalIdeal_iff _ (valuation K)).mpr hsv
  refine ⟨t, htm, W.formalPoint_eq_some (K := K) (TauCeti.isAdic_maximalIdeal K) htm hsm hns ?_ ?_⟩
  · change -(x / y) * y = -x; field_simp
  · change -y⁻¹ * y = -1; field_simp

end WithoutDecidableEq

section WithDecidableEq

variable [DecidableEq K] (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]

/-- The generic fiber `W.baseChange K` is integral over `(valuation K).valuationSubring = 𝒪[K]`. -/
instance isIntegral_baseChange_valuationSubring :
    WeierstrassCurve.IsIntegral (valuation K).valuationSubring (W.baseChange K) :=
  ⟨W, rfl⟩

/-- Formal-group addition `formalAddEval` on `𝓂[K]` maps to chord-tangent addition on `W(K)`. -/
theorem formalPointLocalField_add {t₁ t₂ : 𝒪[K]} (ht₁ : t₁ ∈ 𝓂[K]) (ht₂ : t₂ ∈ 𝓂[K]) :
    W.formalPointLocalField (K := K)
        (show W.formalAddEval t₁ t₂ ∈ 𝓂[K] by
          simpa using W.formalAddEval_mem (I := 𝓂[K]) (TauCeti.isAdic_maximalIdeal K) (k := 1)
            (by simpa using ht₁) (by simpa using ht₂)) =
      W.formalPointLocalField (K := K) ht₁ + W.formalPointLocalField (K := K) ht₂ := by
  have haux : ∀ P : FormalGroupPoint W 𝓂[K], P ≠ -P →
      ∃ U : FormalGroupPoint W 𝓂[K], U ≠ P ∧ U ≠ -P ∧ U ≠ -U := fun P hP ↦ by
    have hP0 : P.val ≠ 0 := fun h ↦ hP (by have h' : P = 0 := FormalGroupPoint.ext h; simp [h'])
    obtain ⟨u, hu, _, huP, huInvP, huInv⟩ := exists_aux_param_localField W P.property hP0
    exact ⟨⟨u, hu⟩, fun h ↦ huP (congrArg FormalGroupPoint.val h),
      fun h ↦ huInvP (by simpa using congrArg FormalGroupPoint.val h),
      fun h ↦ huInv (by simpa using congrArg FormalGroupPoint.val h)⟩
  convert W.formalPoint_add (S := K) 𝓂[K] haux ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ using 2
  · rfl
  · congr 1; congr 1; exact Subsingleton.elim _ _
  · rfl
  · rfl

/-- **Streng's filtration subgroups `E_n(K)`** on `(W.baseChange K).toAffine.Point`:
- `E_0(K) = nonsingularReduction (valuation K)`, the points with nonsingular reduction on `W`;
- for `n ≥ 1`, `E_n(K)` is the subgroup of points parametrized by `t ∈ 𝓂[K] ^ n` under
  `W.formalPointLocalField`. -/
def localFieldFiltration : ℕ → AddSubgroup (W.baseChange K).toAffine.Point
  | 0 => (W.baseChange K).toAffine.nonsingularReduction (valuation K)
  | n + 1 =>
    { carrier := {P | ∃ (t : 𝒪[K]) (ht : t ∈ 𝓂[K] ^ (n + 1)),
        W.formalPointLocalField (K := K) (Ideal.pow_le_self (Nat.succ_ne_zero n) ht) = P}
      zero_mem' := ⟨0, Ideal.zero_mem _, W.formalPointLocalField_zero (K := K)⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
        exact ⟨W.formalAddEval t₁ t₂,
          W.formalAddEval_mem (TauCeti.isAdic_maximalIdeal K) ht₁ ht₂,
          formalPointLocalField_add (K := K) W _ _⟩
      neg_mem' := by
        rintro _ ⟨t, ht, rfl⟩
        have htm : t ∈ 𝓂[K] := Ideal.pow_le_self (Nat.succ_ne_zero n) ht
        have hE : PowerSeries.HasEval t :=
          (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem htm
        exact ⟨W.formalInverseEval t, W.formalInverseEval_mem hE ht,
          W.formalPoint_formalInverseEval (K := K) (TauCeti.isAdic_maximalIdeal K) htm⟩ }

@[simp]
theorem localFieldFiltration_zero :
    W.localFieldFiltration (K := K) 0 =
      (W.baseChange K).toAffine.nonsingularReduction (valuation K) := by
  simp [localFieldFiltration]

theorem mem_localFieldFiltration_succ_iff {n : ℕ} {P : (W.baseChange K).toAffine.Point} :
    P ∈ W.localFieldFiltration (K := K) (n + 1) ↔
      ∃ (t : 𝒪[K]) (ht : t ∈ 𝓂[K] ^ (n + 1)),
        W.formalPointLocalField (K := K) (Ideal.pow_le_self (Nat.succ_ne_zero n) ht) = P := by
  simp [localFieldFiltration]

theorem mem_localFieldFiltration_pos_iff {n : ℕ} (hn : n ≠ 0)
    {P : (W.baseChange K).toAffine.Point} :
    P ∈ W.localFieldFiltration (K := K) n ↔
      ∃ (t : 𝒪[K]) (ht : t ∈ 𝓂[K] ^ n),
        W.formalPointLocalField (K := K) (Ideal.pow_le_self hn ht) = P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact W.mem_localFieldFiltration_succ_iff

theorem mem_localFieldFiltration_one_iff {P : (W.baseChange K).toAffine.Point} :
    P ∈ W.localFieldFiltration (K := K) 1 ↔ P = 0 ∨ 1 < valuation K P.xCoord := by
  rw [mem_localFieldFiltration_succ_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · exact Or.inl ((W.formalPointLocalField_eq_zero_iff (K := K) _).mpr ht0)
    · exact Or.inr (W.one_lt_valuation_xCoord_formalPointLocalField (K := K) _ ht0)
  · rintro (rfl | hP)
    · exact ⟨0, Ideal.zero_mem _, W.formalPointLocalField_zero (K := K)⟩
    · obtain ⟨t, ht, rfl⟩ := W.exists_formalPointLocalField_eq_of_one_lt (K := K) hP
      exact ⟨t, by simpa using ht, rfl⟩

/-- The filtration `n ↦ W.localFieldFiltration n` is descending (`m ≤ k → E_k(K) ≤ E_m(K)`). -/
theorem localFieldFiltration_antitone : Antitone W.localFieldFiltration := by
  intro m k hmk P hP
  rcases m with _ | m
  · rcases k with _ | k
    · exact hP
    · have hP1 : P ∈ W.localFieldFiltration 1 := by
        rw [mem_localFieldFiltration_succ_iff] at hP ⊢
        obtain ⟨t, ht, rfl⟩ := hP
        exact ⟨t, Ideal.pow_le_pow_right (by omega) ht, rfl⟩
      rcases (W.mem_localFieldFiltration_one_iff).mp hP1 with rfl | hx
      · rw [localFieldFiltration_zero]; exact zero_mem _
      · rw [localFieldFiltration_zero]
        exact Affine.mem_nonsingularReduction_of_one_lt (valuation K) hx
  · rcases k with _ | k
    · exact absurd hmk (Nat.not_succ_le_zero m)
    · rw [mem_localFieldFiltration_succ_iff] at hP ⊢
      obtain ⟨t, ht, rfl⟩ := hP
      exact ⟨t, Ideal.pow_le_pow_right hmk ht, rfl⟩

/-- The formal-group parameter `t ∈ 𝓂[K]` of a point `P ∈ W.localFieldFiltration 1`, equal to `0`
at `P = 0` and `-P.xCoord / P.yCoord` when `P ≠ 0`. -/
def formalParamLocalField (P : (W.baseChange K).toAffine.Point)
    (hP : P ∈ W.localFieldFiltration (K := K) 1) : 𝒪[K] := by
  classical exact if h0 : P = 0 then 0 else
    (W.exists_formalPointLocalField_eq_of_one_lt
      ((W.mem_localFieldFiltration_one_iff.mp hP).resolve_left h0)).choose

/-- The formal parameter of a point in `E_1(K)` belongs to `𝓂[K]`. -/
theorem formalParamLocalField_mem (P : (W.baseChange K).toAffine.Point)
    (hP : P ∈ W.localFieldFiltration (K := K) 1) :
    W.formalParamLocalField P hP ∈ 𝓂[K] := by
  classical
  dsimp only [formalParamLocalField]
  split_ifs with h0
  · exact 𝓂[K].zero_mem
  · exact (W.exists_formalPointLocalField_eq_of_one_lt
      ((W.mem_localFieldFiltration_one_iff.mp hP).resolve_left h0)).choose_spec.choose

@[simp]
theorem formalPointLocalField_formalParamLocalField (P : (W.baseChange K).toAffine.Point)
    (hP : P ∈ W.localFieldFiltration (K := K) 1) :
    W.formalPointLocalField (W.formalParamLocalField_mem P hP) = P := by
  classical
  by_cases h0 : P = 0
  · subst h0
    refine (W.formalPointLocalField_eq_zero_iff _).mpr ?_
    simp [formalParamLocalField]
  · have h1 : 1 < valuation K P.xCoord := (W.mem_localFieldFiltration_one_iff.mp hP).resolve_left h0
    have heq : W.formalParamLocalField P hP =
        (W.exists_formalPointLocalField_eq_of_one_lt h1).choose := dite_eq_right h0
    exact (W.exists_formalPointLocalField_eq_of_one_lt h1).choose_spec.choose_spec.symm.trans
      (by congr 1; exact heq.symm) |>.symm

@[simp]
theorem formalParamLocalField_formalPointLocalField {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    W.formalParamLocalField (W.formalPointLocalField ht)
      ((W.mem_localFieldFiltration_succ_iff).mpr ⟨t, by simpa using ht, rfl⟩) = t :=
  W.formalPointLocalField_injective (W.formalParamLocalField_mem _ _) ht
    (W.formalPointLocalField_formalParamLocalField _ _)

@[simp]
theorem formalParamLocalField_zero :
    W.formalParamLocalField 0 (W.localFieldFiltration 1).zero_mem = 0 := by
  simpa using W.formalParamLocalField_formalPointLocalField (K := K) 𝓂[K].zero_mem

/-- For `n ≥ 1` and `P ∈ E_1(K)`, `P ∈ E_n(K)` iff its formal parameter lies in `𝓂[K] ^ n`. -/
theorem mem_localFieldFiltration_pos_iff_formalParamLocalField_mem {n : ℕ} (hn : n ≠ 0)
    {P : (W.baseChange K).toAffine.Point} (hP : P ∈ W.localFieldFiltration (K := K) 1) :
    P ∈ W.localFieldFiltration (K := K) n ↔ W.formalParamLocalField P hP ∈ 𝓂[K] ^ n := by
  rw [W.mem_localFieldFiltration_pos_iff hn]
  refine ⟨?_, fun ht ↦ ⟨W.formalParamLocalField P hP, ht,
    W.formalPointLocalField_formalParamLocalField P hP⟩⟩
  rintro ⟨t, ht, rfl⟩
  rwa [W.formalParamLocalField_formalPointLocalField]

private def filtrationToResidueHom (π : 𝒪[K]) (hπ : Irreducible π) {n : ℕ} (hn : n ≠ 0) :
    W.localFieldFiltration (K := K) n →+ 𝓀[K] where
  toFun P :=
    (TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer π hπ n).symm
      (Submodule.Quotient.mk ⟨W.formalParamLocalField P.1
          (W.localFieldFiltration_antitone (Nat.one_le_iff_ne_zero.mpr hn) P.2),
        (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem hn _).mp P.2⟩)
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, formalParamLocalField_zero]
    exact map_zero _
  map_add' P Q := by
    have hle1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hP1 : P.1 ∈ W.localFieldFiltration 1 := W.localFieldFiltration_antitone hle1 P.2
    have hQ1 : Q.1 ∈ W.localFieldFiltration 1 := W.localFieldFiltration_antitone hle1 Q.2
    let tP := W.formalParamLocalField P.1 hP1
    let tQ := W.formalParamLocalField Q.1 hQ1
    have htP : tP ∈ 𝓂[K] ^ n :=
      (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem hn hP1).mp P.2
    have htQ : tQ ∈ 𝓂[K] ^ n :=
      (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem hn hQ1).mp Q.2
    have hPQ_eq : W.formalParamLocalField (P + Q).1
        (W.localFieldFiltration_antitone hle1 (P + Q).2) = W.formalAddEval tP tQ := by
      have hadd := W.formalPointLocalField_add (Ideal.pow_le_self hn htP) (Ideal.pow_le_self hn htQ)
      rw [W.formalPointLocalField_formalParamLocalField P.1 hP1,
        W.formalPointLocalField_formalParamLocalField Q.1 hQ1] at hadd
      exact W.formalPointLocalField_injective (W.formalParamLocalField_mem _ _) _
        ((W.formalPointLocalField_formalParamLocalField (P + Q).1 _).trans hadd.symm)
    rw [← map_add]
    congr 1
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_smul_top_iff,
      smul_eq_mul, ← pow_succ']
    change W.formalParamLocalField (P + Q).1 (W.localFieldFiltration_antitone hle1 (P + Q).2) -
      (tP + tQ) ∈ 𝓂[K] ^ (n + 1)
    rw [hPQ_eq]
    exact Ideal.pow_le_pow_right (by omega)
      (W.formalAddEval_sub_add_mem (TauCeti.isAdic_maximalIdeal K) htP htQ)

private theorem filtrationToResidueHom_mk_mul_pow (π : 𝒪[K]) (hπ : Irreducible π)
    {n : ℕ} (hn : n ≠ 0) (x : 𝒪[K]) :
    W.filtrationToResidueHom π hπ hn
      ⟨W.formalPointLocalField
        (Ideal.pow_le_self hn (Ideal.mul_pow_mem_pow ((mem_maximalIdeal π).2 hπ.not_isUnit) n x)),
       (W.mem_localFieldFiltration_pos_iff hn).mpr
        ⟨x * π ^ n, Ideal.mul_pow_mem_pow ((mem_maximalIdeal π).2 hπ.not_isUnit) n x, rfl⟩⟩ =
      residue 𝒪[K] x := by
  dsimp only [filtrationToResidueHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine (TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer π hπ n).symm_apply_eq.mpr ?_
  rw [TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer_mk]
  congr 1
  exact Subtype.ext (W.formalParamLocalField_formalPointLocalField _)

private theorem filtrationToResidueHom_surjective (π : 𝒪[K]) (hπ : Irreducible π)
    {n : ℕ} (hn : n ≠ 0) : Function.Surjective (W.filtrationToResidueHom π hπ hn) := by
  intro r
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨_, W.filtrationToResidueHom_mk_mul_pow π hπ hn x⟩

private theorem ker_filtrationToResidueHom (π : 𝒪[K]) (hπ : Irreducible π) {n : ℕ} (hn : n ≠ 0) :
    (W.filtrationToResidueHom π hπ hn).ker =
      (W.localFieldFiltration (K := K) (n + 1)).addSubgroupOf
        (W.localFieldFiltration (K := K) n) := by
  ext P
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  dsimp only [filtrationToResidueHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff,
    smul_eq_mul, ← pow_succ']
  exact (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem (Nat.succ_ne_zero n)
    (W.localFieldFiltration_antitone (Nat.one_le_iff_ne_zero.mpr hn) P.2)).symm

/-- **Graded quotient equivalence `E_n(K) / E_{n+1}(K) ≃+ 𝓀[K]`** (`n ≥ 1`) induced by a uniformizer
`π` of `𝒪[K]`, sending the class of `formalPointLocalField (x * π ^ n)` to `residue 𝒪[K] x`. -/
def localFieldFiltrationGradedEquiv (π : 𝒪[K]) (hπ : Irreducible π) {n : ℕ} (hn : n ≠ 0) :
    W.localFieldFiltration (K := K) n ⧸
      (W.localFieldFiltration (K := K) (n + 1)).addSubgroupOf
        (W.localFieldFiltration (K := K) n) ≃+ 𝓀[K] :=
  (QuotientAddGroup.quotientAddEquivOfEq (W.ker_filtrationToResidueHom π hπ hn).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (W.filtrationToResidueHom π hπ hn)
      (W.filtrationToResidueHom_surjective π hπ hn))

@[simp]
theorem localFieldFiltrationGradedEquiv_mk_mul_pow (π : 𝒪[K]) (hπ : Irreducible π)
    {n : ℕ} (hn : n ≠ 0) (x : 𝒪[K]) :
    W.localFieldFiltrationGradedEquiv π hπ hn
      (QuotientAddGroup.mk
        ⟨W.formalPointLocalField
          (Ideal.pow_le_self hn (Ideal.mul_pow_mem_pow ((mem_maximalIdeal π).2 hπ.not_isUnit) n x)),
         (W.mem_localFieldFiltration_pos_iff hn).mpr
          ⟨x * π ^ n, Ideal.mul_pow_mem_pow ((mem_maximalIdeal π).2 hπ.not_isUnit) n x, rfl⟩⟩) =
      residue 𝒪[K] x :=
  W.filtrationToResidueHom_mk_mul_pow π hπ hn x

/-- **The `𝔪`-adic filtration valuation `ν(P) ∈ ℕ∞`** on `(W.baseChange K).toAffine.Point`:
`0` outside `E_1(K)`, and the discrete additive valuation `addVal 𝒪[K] t` of the formal parameter
`t ∈ 𝓂[K]` for `P ∈ E_1(K)` (with `ν(0) = ⊤`). -/
def filtrationVal (P : (W.baseChange K).toAffine.Point) : ℕ∞ := by
  classical exact if hP : P ∈ W.localFieldFiltration (K := K) 1 then
    IsDiscreteValuationRing.addVal 𝒪[K] (W.formalParamLocalField P hP) else 0

/-- On `E_1(K)`, `filtrationVal` equals the discrete additive valuation of the formal parameter. -/
theorem filtrationVal_of_mem {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration (K := K) 1) :
    W.filtrationVal P = IsDiscreteValuationRing.addVal 𝒪[K] (W.formalParamLocalField P hP) := by
  classical exact dite_eq_left hP

/-- Outside `E_1(K)`, `filtrationVal` vanishes. -/
theorem filtrationVal_of_notMem {P : (W.baseChange K).toAffine.Point}
    (hP : P ∉ W.localFieldFiltration (K := K) 1) : W.filtrationVal P = 0 := by
  classical exact dite_eq_right hP

@[simp]
theorem filtrationVal_zero : W.filtrationVal (K := K) 0 = ⊤ := by
  rw [W.filtrationVal_of_mem (W.localFieldFiltration 1).zero_mem, W.formalParamLocalField_zero,
    IsDiscreteValuationRing.addVal_zero]

@[simp]
theorem filtrationVal_formalPointLocalField {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    W.filtrationVal (W.formalPointLocalField ht) = IsDiscreteValuationRing.addVal 𝒪[K] t := by
  have hmem : W.formalPointLocalField ht ∈ W.localFieldFiltration 1 :=
    (W.mem_localFieldFiltration_succ_iff).mpr ⟨t, by simpa using ht, rfl⟩
  rw [W.filtrationVal_of_mem hmem, W.formalParamLocalField_formalPointLocalField]

@[simp]
theorem filtrationVal_eq_top_iff {P : (W.baseChange K).toAffine.Point} :
    W.filtrationVal P = ⊤ ↔ P = 0 := by
  by_cases hP : P ∈ W.localFieldFiltration 1
  · rw [W.filtrationVal_of_mem hP, IsDiscreteValuationRing.addVal_eq_top_iff]
    refine ⟨fun ht ↦ ?_, fun h0 ↦ by subst h0; exact W.formalParamLocalField_zero⟩
    rw [← W.formalPointLocalField_formalParamLocalField P hP]
    exact (W.formalPointLocalField_eq_zero_iff _).mpr ht
  · refine ⟨fun h ↦ by simp [W.filtrationVal_of_notMem hP] at h,
      fun h0 ↦ (hP (h0 ▸ (W.localFieldFiltration 1).zero_mem)).elim⟩

theorem one_le_filtrationVal_iff {P : (W.baseChange K).toAffine.Point} :
    1 ≤ W.filtrationVal P ↔ P ∈ W.localFieldFiltration (K := K) 1 := by
  by_cases hP : P ∈ W.localFieldFiltration 1
  · simp only [hP, iff_true, W.filtrationVal_of_mem hP]
    simpa using (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal (n := 1)).mp
      (by simpa using W.formalParamLocalField_mem P hP)
  · simp [W.filtrationVal_of_notMem hP, hP]

@[simp]
theorem filtrationVal_eq_zero_iff {P : (W.baseChange K).toAffine.Point} :
    W.filtrationVal P = 0 ↔ P ∉ W.localFieldFiltration (K := K) 1 := by
  rw [← W.one_le_filtrationVal_iff]
  cases h : W.filtrationVal P with
  | top => simp
  | coe n => cases n <;> simp

/-- For `n ≥ 1`, `(n : ℕ∞) ≤ W.filtrationVal P` iff `P ∈ W.localFieldFiltration n`. -/
theorem le_filtrationVal_iff_mem_localFieldFiltration {n : ℕ} (hn : n ≠ 0)
    {P : (W.baseChange K).toAffine.Point} :
    (n : ℕ∞) ≤ W.filtrationVal P ↔ P ∈ W.localFieldFiltration (K := K) n := by
  by_cases hP : P ∈ W.localFieldFiltration 1
  · rw [W.filtrationVal_of_mem hP,
      W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem hn hP,
      TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal]
  · refine ⟨fun hle ↦ ?_, fun hPn ↦ (hP (W.localFieldFiltration_antitone
        (Nat.one_le_iff_ne_zero.mpr hn) hPn)).elim⟩
    rw [W.filtrationVal_of_notMem hP] at hle
    exact absurd (ENat.natCast_le_natCast.mp hle |> Nat.eq_zero_of_le_zero) hn

@[simp]
theorem filtrationVal_neg (P : (W.baseChange K).toAffine.Point) :
    W.filtrationVal (-P) = W.filtrationVal P := by
  have hle (Q : (W.baseChange K).toAffine.Point) : W.filtrationVal Q ≤ W.filtrationVal (-Q) := by
    cases h : W.filtrationVal Q with
    | top =>
      have hQ0 : Q = 0 := W.filtrationVal_eq_top_iff.mp h
      simp [hQ0]
    | coe n =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hmem := (W.le_filtrationVal_iff_mem_localFieldFiltration hn).mp h.ge
        exact (W.le_filtrationVal_iff_mem_localFieldFiltration hn).mpr
          ((W.localFieldFiltration n).neg_mem hmem)
  exact le_antisymm (by simpa using hle (-P)) (hle P)

/-- Ultrametric inequality for `filtrationVal` on `W(K)`. -/
theorem min_le_filtrationVal_add (P Q : (W.baseChange K).toAffine.Point) :
    min (W.filtrationVal P) (W.filtrationVal Q) ≤ W.filtrationVal (P + Q) := by
  cases h : min (W.filtrationVal P) (W.filtrationVal Q) with
  | top =>
    have hP : P = 0 := W.filtrationVal_eq_top_iff.mp (top_unique ((h ▸ le_min_iff.mp le_rfl).1))
    have hQ : Q = 0 := W.filtrationVal_eq_top_iff.mp (top_unique ((h ▸ le_min_iff.mp le_rfl).2))
    simp [hP, hQ]
  | coe n =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hle : (n : ℕ∞) ≤ min (W.filtrationVal P) (W.filtrationVal Q) := h.ge
      have hP := (W.le_filtrationVal_iff_mem_localFieldFiltration hn).mp
        (hle.trans (min_le_left _ _))
      have hQ := (W.le_filtrationVal_iff_mem_localFieldFiltration hn).mp
        (hle.trans (min_le_right _ _))
      exact (W.le_filtrationVal_iff_mem_localFieldFiltration hn).mpr
        ((W.localFieldFiltration n).add_mem hP hQ)

end WithDecidableEq

end LocalFieldParametrization

/-! ### Part 2: Integral formal series and pointwise evaluation on `E_1(K)` -/

section IntegralSeriesBridge

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

/-- Right topological-group uniform space on a characteristic-zero local field `K`. -/
local instance instUniformSpaceLocalFieldBridge : UniformSpace K :=
  IsTopologicalAddGroup.rightUniformSpace K

local instance instIsUniformAddGroupLocalFieldBridge : IsUniformAddGroup K :=
  isUniformAddGroup_of_addCommGroup

/-- Right topological-group uniform space on `𝒪[K]` in Part 2. -/
local instance instUniformSpaceValuationRingBridge : UniformSpace 𝒪[K] :=
  IsTopologicalAddGroup.rightUniformSpace 𝒪[K]

local instance instIsUniformAddGroupValuationRingBridge : IsUniformAddGroup 𝒪[K] :=
  isUniformAddGroup_of_addCommGroup

local instance instIsLinearTopologyValuationRingBridge : IsLinearTopology 𝒪[K] 𝒪[K] :=
  (TauCeti.isAdic_maximalIdeal K).isLinearTopology

local instance instFactIsAdicMaximalIdealBridge : Fact (IsAdic 𝓂[K]) :=
  ⟨TauCeti.isAdic_maximalIdeal K⟩

/-- A morphism `φ : W_K → W_K` has an **integral formal series** over `𝒪[K]` if
`homFormalSeries φ` lies in the image of `𝒪[K]⟦X⟧ → K⟦X⟧`. -/
def HasIntegralFormalSeries (W : WeierstrassCurve 𝒪[K])
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) : Prop :=
  ∃ f : 𝒪[K]⟦X⟧, PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- The zero endomorphism has integral formal series `0`. -/
theorem hasIntegralFormalSeries_zero (W : WeierstrassCurve 𝒪[K]) :
    W.HasIntegralFormalSeries (K := K) 0 :=
  ⟨0, by simp⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- The identity morphism has integral formal series `X`. -/
theorem hasIntegralFormalSeries_id (W : WeierstrassCurve 𝒪[K]) :
    W.HasIntegralFormalSeries (K := K) (Hom.id (W.baseChange K).toAffine) :=
  ⟨PowerSeries.X, by simp⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- The multiplicative identity endomorphism `1` has integral formal series `X`. -/
theorem hasIntegralFormalSeries_one (W : WeierstrassCurve 𝒪[K]) :
    W.HasIntegralFormalSeries (K := K) 1 :=
  ⟨PowerSeries.X, by simp⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Sums of endomorphisms with integral formal series have integral formal series. -/
theorem hasIntegralFormalSeries_add {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    {φ ψ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) (hψ : W.HasIntegralFormalSeries ψ) :
    W.HasIntegralFormalSeries (φ + ψ) :=
  exists_integral_formalSeries_add hφ hψ

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- Composites of endomorphisms with integral formal series have integral formal series. -/
theorem hasIntegralFormalSeries_comp {W : WeierstrassCurve 𝒪[K]}
    {φ ψ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) (hψ : W.HasIntegralFormalSeries ψ) :
    W.HasIntegralFormalSeries (φ.comp ψ) := by
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨g, hg⟩ := hψ
  have hg0 : PowerSeries.constantCoeff g = 0 :=
    constantCoeff_eq_zero_of_map_eq_homFormalSeries hg
  refine ⟨PowerSeries.subst g f, ?_⟩
  rw [homFormalSeries_comp, ← hf, ← hg]
  exact PowerSeries.map_subst (h := algebraMap 𝒪[K] K)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hg0) f

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- Products in `Hom W_K W_K` preserve `HasIntegralFormalSeries`. -/
theorem hasIntegralFormalSeries_mul {W : WeierstrassCurve 𝒪[K]}
    {φ ψ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) (hψ : W.HasIntegralFormalSeries ψ) :
    W.HasIntegralFormalSeries (φ * ψ) :=
  hasIntegralFormalSeries_comp hφ hψ

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Every integer multiple `m • id` has an integral formal series over `𝒪[K]`. -/
theorem hasIntegralFormalSeries_zsmul_id (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    (m : ℤ) :
    W.HasIntegralFormalSeries (K := K) (m • Hom.id (W.baseChange K).toAffine) :=
  exists_integral_formalSeries_zsmul_id W m

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Negation preserves `HasIntegralFormalSeries`. -/
theorem hasIntegralFormalSeries_neg {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) :
    W.HasIntegralFormalSeries (-φ) := by
  have h : (-φ) = ((-1 : ℤ) • Hom.id (W.baseChange K).toAffine).comp φ := by
    rw [Hom.zsmul_comp, Hom.id_comp, neg_one_zsmul]
  rw [h]
  exact hasIntegralFormalSeries_comp (hasIntegralFormalSeries_zsmul_id W (-1)) hφ

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Subtraction preserves `HasIntegralFormalSeries`. -/
theorem hasIntegralFormalSeries_sub {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    {φ ψ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) (hψ : W.HasIntegralFormalSeries ψ) :
    W.HasIntegralFormalSeries (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hasIntegralFormalSeries_add hφ (hasIntegralFormalSeries_neg hψ)

/-- Every endomorphism satisfying a quadratic equation `φ² - b φ + c = 0` (`b, c ∈ ℤ`) with
nonpositive discriminant `b² - 4 c ≤ 0` has an integral formal series over `𝒪[K]`. -/
theorem hasIntegralFormalSeries_of_quadratic_le_zero {W : WeierstrassCurve 𝒪[K]}
    [(W.baseChange K).IsElliptic] {b c : ℤ} (hdisc : b ^ 2 - 4 * c ≤ 0)
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) : W.HasIntegralFormalSeries φ := by
  rcases lt_or_eq_of_le hdisc with hlt | heq
  · exact exists_integral_formalSeries_of_quadratic W hlt φ hφ
  · have h2 : (2 : ℤ) ∣ b ^ 2 := ⟨2 * c, by omega⟩
    obtain ⟨m, rfl⟩ : 2 ∣ b := Int.prime_two.dvd_or_dvd (by simpa [sq] using h2) |>.elim id id
    have hc : c = m ^ 2 := by nlinarith
    subst hc
    have hsq : (φ - m • 1) ^ 2 = 0 := by
      have h1 : (φ - m • 1) ^ 2 = φ ^ 2 - (2 * m) • φ + (m ^ 2) • 1 := by
        calc (φ - m • 1) ^ 2 = φ * φ - m • (φ * 1) - (m • 1) * φ + (m • 1) * (m • 1) := by
              rw [sq, sub_mul, mul_sub, mul_sub, mul_smul_comm]; abel
          _ = φ ^ 2 - (2 * m) • φ + (m ^ 2) • 1 := by
              rw [← sq, mul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_smul,
                sub_sub, ← add_smul, ← two_mul, ← sq]
      rw [h1, hφ]
    have hzero : φ - m • 1 = 0 := by
      by_contra hne
      obtain ⟨ψ, hψ⟩ := (Hom.eq_zero_or_exists_ofIsogeny _).resolve_left hne
      exact Hom.ofIsogeny_ne_zero (ψ.comp ψ)
        (by rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def, ← hψ, ← sq, hsq])
    rw [sub_eq_zero.mp hzero, Hom.one_def]
    exact hasIntegralFormalSeries_zsmul_id W m

/-- The unique integral formal power series in `𝒪[K]⟦X⟧` lifting `homFormalSeries φ`. -/
def integralFormalSeries {W : WeierstrassCurve 𝒪[K]}
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) : 𝒪[K]⟦X⟧ :=
  hφ.choose

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- Mapping `integralFormalSeries hφ` to `K⟦X⟧` recovers `homFormalSeries φ`. -/
theorem map_integralFormalSeries {W : WeierstrassCurve 𝒪[K]}
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) :
    PowerSeries.map (algebraMap 𝒪[K] K) (W.integralFormalSeries hφ) = homFormalSeries φ :=
  hφ.choose_spec

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem powerSeries_eq_of_map_algebraMap_eq {f g : 𝒪[K]⟦X⟧}
    (h : PowerSeries.map (algebraMap 𝒪[K] K) f = PowerSeries.map (algebraMap 𝒪[K] K) g) :
    f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at hn

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- Uniqueness of the integral formal power series lifting `homFormalSeries φ`. -/
theorem integralFormalSeries_unique {W : WeierstrassCurve 𝒪[K]}
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {f : 𝒪[K]⟦X⟧}
    (hf : PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ) :
    f = W.integralFormalSeries hφ :=
  powerSeries_eq_of_map_algebraMap_eq (hf.trans (W.map_integralFormalSeries hφ).symm)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
/-- The constant coefficient of `integralFormalSeries hφ` vanishes. -/
@[simp]
theorem constantCoeff_integralFormalSeries {W : WeierstrassCurve 𝒪[K]}
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) :
    PowerSeries.constantCoeff (W.integralFormalSeries hφ) = 0 :=
  constantCoeff_eq_zero_of_map_eq_homFormalSeries (W.map_integralFormalSeries hφ)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The differential scale of an endomorphism with integral formal series lies in `𝒪[K]`. -/
theorem valuation_homDifferentialScale_le_one {W : WeierstrassCurve 𝒪[K]}
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) :
    valuation K (homDifferentialScale φ) ≤ 1 := by
  rw [← coeff_one_map_eq_homDifferentialScale (W.map_integralFormalSeries hφ)]
  exact (PowerSeries.coeff 1 (W.integralFormalSeries hφ)).property

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The linear coefficient of `integralFormalSeries hφ` coerces to `homDifferentialScale φ`. -/
@[simp]
theorem coe_coeff_one_integralFormalSeries {W : WeierstrassCurve 𝒪[K]}
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) :
    ((PowerSeries.coeff 1 (W.integralFormalSeries hφ) : 𝒪[K]) : K) = homDifferentialScale φ :=
  coeff_one_map_eq_homDifferentialScale (W.map_integralFormalSeries hφ)

/-- Homogenize a polynomial `P : R[X]` of degree `≤ M` at `x = V⁻¹` as `∑_{i≤M} P_i V^{M - i}`. -/
private def homogSeries {R : Type*} [CommRing R] (V : R⟦X⟧) (M : ℕ) (P : Polynomial R) : R⟦X⟧ :=
  ∑ i ∈ Finset.range (M + 1), PowerSeries.C (P.coeff i) * V ^ (M - i)

private theorem map_homogSeries {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (V : R⟦X⟧) (M : ℕ) (P : Polynomial R) :
    PowerSeries.map g (homogSeries V M P) = homogSeries (PowerSeries.map g V) M (P.map g) := by
  simp only [homogSeries, map_sum, map_mul, map_pow, PowerSeries.map_C, Polynomial.coeff_map]

private theorem ofPowerSeries_homogSeries {F : Type*} [Field F] (V : F⟦X⟧)
    (hV : (V : F⸨X⸩) ≠ 0) {M : ℕ} {P : Polynomial F} (hdeg : P.natDegree ≤ M) :
    (homogSeries V M P : F⸨X⸩) = (V : F⸨X⸩) ^ M * Polynomial.aeval ((V : F⸨X⸩)⁻¹) P := by
  rw [homogSeries, map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_C, ← LaurentSeries.algebraMap_apply,
    Algebra.smul_def, inv_pow, pow_sub₀ _ hV (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

private theorem eval₂_homogSeries {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [CompleteSpace R] [T2Space R] [IsTopologicalRing R] [IsLinearTopology R R]
    {V : R⟦X⟧} {t : R} (ht : PowerSeries.HasEval t) (M : ℕ) (P : Polynomial R) :
    PowerSeries.eval₂ (RingHom.id R) t (homogSeries V M P) =
      ∑ i ∈ Finset.range (M + 1), P.coeff i * (PowerSeries.eval₂ (RingHom.id R) t V) ^ (M - i) := by
  have h : PowerSeries.aeval (R := R) ht (homogSeries V M P) =
      ∑ i ∈ Finset.range (M + 1), P.coeff i * (PowerSeries.aeval (R := R) ht V) ^ (M - i) := by
    simp only [homogSeries, map_sum, map_mul, map_pow, PowerSeries.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
  simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using h

private theorem coe_eval₂_homogSeries_eq {P : Polynomial 𝒪[K]} {M : ℕ} (hdeg : P.natDegree ≤ M)
    {V : 𝒪[K]⟦X⟧} {t : 𝒪[K]} (ht : PowerSeries.HasEval t) {x : K}
    (hv : x * ((PowerSeries.eval₂ (RingHom.id 𝒪[K]) t V : 𝒪[K]) : K) = 1) :
    ((PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (homogSeries V M P) : 𝒪[K]) : K) =
      ((PowerSeries.eval₂ (RingHom.id 𝒪[K]) t V : 𝒪[K]) : K) ^ M *
        (P.map (algebraMap 𝒪[K] K)).eval x := by
  set v : K := ((PowerSeries.eval₂ (RingHom.id 𝒪[K]) t V : 𝒪[K]) : K)
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hx : x = v⁻¹ := mul_right_cancel₀ hv0 (hv.trans (inv_mul_cancel₀ hv0).symm)
  rw [eval₂_homogSeries ht, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
    (Polynomial.natDegree_map_le.trans hdeg)), Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.coeff_map, Algebra.algebraMap_ofSubsemiring_apply, hx, inv_pow,
    pow_sub₀ _ hv0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem clear_denom_poly (P : Polynomial K) :
    ∃ (d : 𝒪[K]) (_ : d ≠ 0) (P₀ : Polynomial 𝒪[K]),
      P₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) * P ∧ P₀.natDegree ≤ P.natDegree := by
  classical
  obtain ⟨⟨d, hd⟩, hmult⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors 𝒪[K]) ((Finset.range (P.natDegree + 1)).image P.coeff)
  have hcoeff : ∀ i, ∃ c : 𝒪[K], (c : K) = (d : K) * P.coeff i := fun i ↦ by
    by_cases hi : i < P.natDegree + 1
    · exact hmult (P.coeff i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    · exact ⟨0, by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
        ZeroMemClass.coe_zero]⟩
  have hPoly : ∀ n : ℕ, ∃ Q : Polynomial 𝒪[K],
      (∀ i < n, Q.coeff i = (hcoeff i).choose) ∧ (∀ i ≥ n, Q.coeff i = 0) := fun n ↦ by
    induction n with
    | zero => exact ⟨0, fun i hi ↦ (Nat.not_lt_zero i hi).elim, fun _ _ ↦ Polynomial.coeff_zero _⟩
    | succ n ih =>
      obtain ⟨Q, hQlt, hQge⟩ := ih
      refine ⟨Q + Polynomial.monomial n (hcoeff n).choose, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
        rcases eq_or_ne n i with rfl | hni
        · simp [hQge n le_rfl]
        · rw [ite_eq_right_iff.mpr (hni · |>.elim), add_zero]; exact hQlt i (by omega)
      · rw [Polynomial.coeff_add, Polynomial.coeff_monomial_apply,
          ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
        exact hQge i (by omega)
  obtain ⟨P₀, hP₀lt, hP₀ge⟩ := hPoly (P.natDegree + 1)
  refine ⟨d, nonZeroDivisors.ne_zero hd, P₀, ?_,
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ hP₀ge i (by omega)⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hi : i < P.natDegree + 1
  · rw [hP₀lt i hi]; exact (hcoeff i).choose_spec
  · rw [hP₀ge i (by omega), map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem clear_denom_pair (P Q : Polynomial K) :
    ∃ (d : 𝒪[K]) (_ : d ≠ 0) (P₀ Q₀ : Polynomial 𝒪[K]),
      P₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) * P ∧
      Q₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) * Q ∧
      P₀.natDegree ≤ max P.natDegree Q.natDegree ∧
      Q₀.natDegree ≤ max P.natDegree Q.natDegree := by
  obtain ⟨dP, hdP0, P₁, hP₁, hP₁deg⟩ := clear_denom_poly (K := K) P
  obtain ⟨dQ, hdQ0, Q₁, hQ₁, hQ₁deg⟩ := clear_denom_poly (K := K) Q
  refine ⟨dP * dQ, mul_ne_zero hdP0 hdQ0, Polynomial.C dQ * P₁, Polynomial.C dP * Q₁, ?_, ?_,
    (Polynomial.natDegree_C_mul_le _ _).trans (hP₁deg.trans (le_max_left _ _)),
    (Polynomial.natDegree_C_mul_le _ _).trans (hQ₁deg.trans (le_max_right _ _))⟩
  · simp only [Polynomial.map_mul, Polynomial.map_C, hP₁, Subring.coe_mul,
      Algebra.algebraMap_ofSubsemiring_apply, Polynomial.C_mul]; ring
  · simp only [Polynomial.map_mul, Polynomial.map_C, hQ₁, Subring.coe_mul,
      Algebra.algebraMap_ofSubsemiring_apply, Polynomial.C_mul]; ring

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem map_formalU_baseChange (W : WeierstrassCurve 𝒪[K]) :
    PowerSeries.map (algebraMap 𝒪[K] K) W.formalU = (W.baseChange K).formalU := by
  have h1 : PowerSeries.X ^ 3 * PowerSeries.map (algebraMap 𝒪[K] K) W.formalU =
      PowerSeries.X ^ 3 * (W.baseChange K).formalU := by
    rw [← (W.baseChange K).formalW_eq_X_pow_mul_formalU, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_formalW, W.formalW_eq_X_pow_mul_formalU, map_mul, map_pow,
      PowerSeries.map_X]
  ext n
  simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (n + 3)) h1

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem genericX_ne_zero_baseChange (W : WeierstrassCurve 𝒪[K]) :
    (W.baseChange K).toAffine.genericX ≠ 0 := fun h0 ↦
  Polynomial.X_ne_zero <| (transcendental_iff_injective.mp
    (Affine.transcendental_genericX (W.baseChange K).toAffine))
    (show Polynomial.aeval (W.baseChange K).toAffine.genericX (Polynomial.X : K[X]) =
      Polynomial.aeval (W.baseChange K).toAffine.genericX 0 by simp [h0])

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem ofPowerSeries_map_X_sq_mul_formalU (W : WeierstrassCurve 𝒪[K]) :
    ((PowerSeries.map (algebraMap 𝒪[K] K) (PowerSeries.X ^ 2 * W.formalU) : K⟦X⟧) : K⸨X⸩) =
      ((W.baseChange K).functionFieldLaurentExpansion (W.baseChange K).toAffine.genericX)⁻¹ := by
  let ι := (W.baseChange K).functionFieldLaurentExpansion
  have hX := (W.baseChange K).functionFieldLaurentExpansion_neg_genericX_div_genericY
  have hY := (W.baseChange K).functionFieldLaurentExpansion_neg_inv_genericY
  have hy0 : ι (W.baseChange K).toAffine.genericY ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr (W.baseChange K).toAffine.genericY_ne_zero
  have hX0 : ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (R := K)
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))
  have hx_eq : ι (W.baseChange K).toAffine.genericX =
      ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) / ((W.baseChange K).formalW : K⸨X⸩) := by
    rw [← hX, ← hY, map_div₀, map_neg, map_neg, map_inv₀]
    change ι (W.baseChange K).toAffine.genericX =
      -ι (W.baseChange K).toAffine.genericX / ι (W.baseChange K).toAffine.genericY /
        -(ι (W.baseChange K).toAffine.genericY)⁻¹
    field_simp [hy0]
  rw [show PowerSeries.map (algebraMap 𝒪[K] K) (PowerSeries.X ^ 2 * W.formalU) =
      PowerSeries.X ^ 2 * (W.baseChange K).formalU by simp [map_formalU_baseChange W],
    hx_eq, (W.baseChange K).formalW_eq_X_pow_mul_formalU]
  simp only [map_mul, map_pow]; field_simp [hX0]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem x_powerSeries_identity_of_isogeny (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] (ψ : Isogeny (W.baseChange K).toAffine (W.baseChange K).toAffine)
    {f : 𝒪[K]⟦X⟧} (hf : PowerSeries.map (algebraMap 𝒪[K] K) f = ψ.formalSeries)
    {d : 𝒪[K]} {N₀ D₀ : Polynomial 𝒪[K]} {M : ℕ}
    (hN : N₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) * ψ.xRatFunc.num)
    (hD : D₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) * ψ.xRatFunc.denom)
    (hNdeg : ψ.xRatFunc.num.natDegree ≤ M) (hDdeg : ψ.xRatFunc.denom.natDegree ≤ M) :
    homogSeries (PowerSeries.X ^ 2 * W.formalU) M N₀ *
        (f ^ 2 * PowerSeries.subst f W.formalU) =
      homogSeries (PowerSeries.X ^ 2 * W.formalU) M D₀ := by
  let V : 𝒪[K]⟦X⟧ := PowerSeries.X ^ 2 * W.formalU
  let VK : K⟦X⟧ := PowerSeries.map (algebraMap 𝒪[K] K) V
  let ι := (W.baseChange K).functionFieldLaurentExpansion
  have hgx0 : (W.baseChange K).toAffine.genericX ≠ 0 := genericX_ne_zero_baseChange W
  have hVK : (VK : K⸨X⸩) = (ι (W.baseChange K).toAffine.genericX)⁻¹ :=
    ofPowerSeries_map_X_sq_mul_formalU W
  have hVK0 : (VK : K⸨X⸩) ≠ 0 := by
    rw [hVK]; exact inv_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hgx0)
  have hf0 : PowerSeries.constantCoeff f = 0 :=
    constantCoeff_eq_zero_of_map_eq_homFormalSeries
      (hf.trans (homFormalSeries_ofIsogeny ψ).symm)
  have hsubU : PowerSeries.map (algebraMap 𝒪[K] K) (f ^ 2 * PowerSeries.subst f W.formalU) =
      ψ.formalSeries ^ 2 * PowerSeries.subst ψ.formalSeries (W.baseChange K).formalU := by
    rw [map_mul, map_pow, ← hf, ← map_formalU_baseChange W]
    congr 1
    exact PowerSeries.map_subst (h := algebraMap 𝒪[K] K)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hf0) W.formalU
  have hψX_inv : (ι (ψ.fieldPullback (W.baseChange K).toAffine.genericX))⁻¹ =
      ((ψ.formalSeries ^ 2 * PowerSeries.subst ψ.formalSeries (W.baseChange K).formalU : K⟦X⟧) :
        K⸨X⸩) := by
    have h1 : (ψ.formalSeries : K⸨X⸩) =
        ι (ψ.fieldPullback (-(W.baseChange K).toAffine.genericX /
          (W.baseChange K).toAffine.genericY)) := ψ.coe_formalSeries
    have h2 : ((PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW : K⟦X⟧) : K⸨X⸩) =
        ι (ψ.fieldPullback (-(W.baseChange K).toAffine.genericY⁻¹)) :=
      ψ.coe_subst_formalW_formalSeries
    have hsubW : PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW =
        ψ.formalSeries ^ 3 * PowerSeries.subst ψ.formalSeries (W.baseChange K).formalU := by
      rw [(W.baseChange K).formalW_eq_X_pow_mul_formalU,
        PowerSeries.subst_mul (.of_constantCoeff_zero' ψ.constantCoeff_formalSeries),
        PowerSeries.subst_pow (.of_constantCoeff_zero' ψ.constantCoeff_formalSeries),
        PowerSeries.subst_X (.of_constantCoeff_zero' ψ.constantCoeff_formalSeries)]
    have hfs0 : (ψ.formalSeries : K⸨X⸩) ≠ 0 := fun h ↦ ψ.formalSeries_ne_zero
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h.trans (map_zero _).symm))
    have hy0 : ι (ψ.fieldPullback (W.baseChange K).toAffine.genericY) ≠ 0 :=
      (map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff ψ.fieldPullback
        ψ.fieldPullback.injective).mpr (W.baseChange K).toAffine.genericY_ne_zero)
    simp only [map_div₀, map_neg, map_inv₀] at h1 h2
    rw [hsubW, map_mul, map_pow] at h2
    have hx_eq : ι (ψ.fieldPullback (W.baseChange K).toAffine.genericX) =
        -(ψ.formalSeries : K⸨X⸩) * ι (ψ.fieldPullback (W.baseChange K).toAffine.genericY) := by
      rw [h1]; field_simp [hy0]
    rw [map_mul, map_pow, hx_eq, mul_inv]
    calc (-(ψ.formalSeries : K⸨X⸩))⁻¹ * (ι (ψ.fieldPullback (W.baseChange K).toAffine.genericY))⁻¹
        = ((ψ.formalSeries : K⸨X⸩))⁻¹ *
            (-(ι (ψ.fieldPullback (W.baseChange K).toAffine.genericY))⁻¹) := by
          field_simp [hfs0, hy0]
      _ = ((ψ.formalSeries : K⸨X⸩))⁻¹ * ((ψ.formalSeries : K⸨X⸩) ^ 3 *
            (PowerSeries.subst ψ.formalSeries (W.baseChange K).formalU : K⸨X⸩)) := by rw [← h2]
      _ = (ψ.formalSeries : K⸨X⸩) ^ 2 *
            (PowerSeries.subst ψ.formalSeries (W.baseChange K).formalU : K⸨X⸩) := by
          field_simp [hfs0]
  have hrel := congrArg ι ψ.fieldPullback_genericX_eq_aeval_div
  have hDne : ι (Polynomial.aeval (W.baseChange K).toAffine.genericX ψ.xRatFunc.denom) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr fun h ↦ ψ.xRatFunc.denom_ne_zero <|
      (transcendental_iff_injective.mp (Affine.transcendental_genericX _))
        (h.trans (map_zero _).symm)
  have hψX0 : ι (ψ.fieldPullback (W.baseChange K).toAffine.genericX) ≠ 0 :=
    (map_ne_zero_iff ι ι.injective).mpr
      ((map_ne_zero_iff ψ.fieldPullback ψ.fieldPullback.injective).mpr hgx0)
  rw [map_div₀, eq_div_iff hDne, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply] at hrel
  have hN0deg : (N₀.map (algebraMap 𝒪[K] K)).natDegree ≤ M := by
    rw [hN]; exact (Polynomial.natDegree_C_mul_le _ _).trans hNdeg
  have hD0deg : (D₀.map (algebraMap 𝒪[K] K)).natDegree ≤ M := by
    rw [hD]; exact (Polynomial.natDegree_C_mul_le _ _).trans hDdeg
  refine powerSeries_eq_of_map_algebraMap_eq ?_
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hmapL : PowerSeries.map (algebraMap 𝒪[K] K)
      (homogSeries V M N₀ * (f ^ 2 * PowerSeries.subst f W.formalU)) =
      homogSeries VK M (N₀.map (algebraMap 𝒪[K] K)) *
        (ψ.formalSeries ^ 2 * PowerSeries.subst ψ.formalSeries (W.baseChange K).formalU) := by
    rw [map_mul, map_homogSeries, hsubU]
  rw [hmapL, map_homogSeries, map_mul (HahnSeries.ofPowerSeries ℤ K),
    ofPowerSeries_homogSeries VK hVK0 hN0deg, ofPowerSeries_homogSeries VK hVK0 hD0deg,
    ← hψX_inv, hVK, inv_inv, hN, hD, map_mul, map_mul, Polynomial.aeval_C, ← hrel]
  field_simp [hψX0]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem wronskian_powerSeries_identity_of_isogeny (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] (ψ : Isogeny (W.baseChange K).toAffine (W.baseChange K).toAffine)
    {f : 𝒪[K]⟦X⟧} (hf : PowerSeries.map (algebraMap 𝒪[K] K) f = ψ.formalSeries)
    {d : 𝒪[K]} {W₀ D₀ : Polynomial 𝒪[K]} {M : ℕ}
    (hW : W₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) *
      Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num)
    (hD : D₀.map (algebraMap 𝒪[K] K) = Polynomial.C (d : K) * (ψ.xRatFunc.denom ^ 2))
    (hWdeg : (Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num).natDegree ≤ M)
    (hDdeg : (ψ.xRatFunc.denom ^ 2).natDegree ≤ M) :
    homogSeries (PowerSeries.X ^ 2 * W.formalU) M W₀ *
        (PowerSeries.C (-2 : 𝒪[K]) + PowerSeries.C W.a₁ * PowerSeries.X +
          PowerSeries.C W.a₃ * W.formalW) * PowerSeries.subst f W.formalW =
      PowerSeries.C (PowerSeries.coeff 1 f) *
        homogSeries (PowerSeries.X ^ 2 * W.formalU) M D₀ *
        (PowerSeries.C (-2 : 𝒪[K]) + PowerSeries.C W.a₁ * f +
          PowerSeries.C W.a₃ * PowerSeries.subst f W.formalW) * W.formalW := by
  let V : 𝒪[K]⟦X⟧ := PowerSeries.X ^ 2 * W.formalU
  let VK : K⟦X⟧ := PowerSeries.map (algebraMap 𝒪[K] K) V
  let ι := (W.baseChange K).functionFieldLaurentExpansion
  have hgx0 : (W.baseChange K).toAffine.genericX ≠ 0 := genericX_ne_zero_baseChange W
  have hVK : (VK : K⸨X⸩) = (ι (W.baseChange K).toAffine.genericX)⁻¹ :=
    ofPowerSeries_map_X_sq_mul_formalU W
  have hVK0 : (VK : K⸨X⸩) ≠ 0 := by
    rw [hVK]; exact inv_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hgx0)
  have hf0 : PowerSeries.constantCoeff f = 0 :=
    constantCoeff_eq_zero_of_map_eq_homFormalSeries
      (hf.trans (homFormalSeries_ofIsogeny ψ).symm)
  have hmapW : PowerSeries.map (algebraMap 𝒪[K] K) W.formalW = (W.baseChange K).formalW :=
    (WeierstrassCurve.map_formalW W (algebraMap 𝒪[K] K)).symm
  have hsubW : PowerSeries.map (algebraMap 𝒪[K] K) (PowerSeries.subst f W.formalW) =
      PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW := by
    rw [← hf, ← hmapW]
    exact PowerSeries.map_subst (h := algebraMap 𝒪[K] K)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hf0) W.formalW
  have hη_helper (φF : (W.baseChange K).toAffine.FunctionField →ₐ[K] K⸨X⸩) (T WK : K⟦X⟧)
      (hT : (T : K⸨X⸩) =
        φF (-(W.baseChange K).toAffine.genericX / (W.baseChange K).toAffine.genericY))
      (hWK : (WK : K⸨X⸩) = φF (-(W.baseChange K).toAffine.genericY⁻¹))
      (hy0 : φF (W.baseChange K).toAffine.genericY ≠ 0) :
      φF (Affine.invariantDifferentialDenom (W.baseChange K).toAffine) * (WK : K⸨X⸩) =
        ((PowerSeries.C (-2 : K) + PowerSeries.C (W.a₁ : K) * T +
          PowerSeries.C (W.a₃ : K) * WK : K⟦X⟧) : K⸨X⸩) := by
    have ha₁ : (W.baseChange K).toAffine.a₁ = (W.a₁ : K) := rfl
    have ha₃ : (W.baseChange K).toAffine.a₃ = (W.a₃ : K) := rfl
    simp only [map_div₀, map_neg, map_inv₀] at hT hWK
    rw [Affine.invariantDifferentialDenom_def, ha₁, ha₃]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, HahnSeries.ofPowerSeries_C,
      ← LaurentSeries.algebraMap_apply, map_neg, hT, hWK]
    change (2 * φF (W.baseChange K).toAffine.genericY +
        algebraMap K K⸨X⸩ (W.a₁ : K) * φF (W.baseChange K).toAffine.genericX +
        algebraMap K K⸨X⸩ (W.a₃ : K)) * -(φF (W.baseChange K).toAffine.genericY)⁻¹ =
      -2 + algebraMap K K⸨X⸩ (W.a₁ : K) *
        (-φF (W.baseChange K).toAffine.genericX / φF (W.baseChange K).toAffine.genericY) +
        algebraMap K K⸨X⸩ (W.a₃ : K) * -(φF (W.baseChange K).toAffine.genericY)⁻¹
    field_simp [hy0]; ring
  have hη₁ := hη_helper ι PowerSeries.X (W.baseChange K).formalW
    (W.baseChange K).functionFieldLaurentExpansion_neg_genericX_div_genericY.symm
    (W.baseChange K).functionFieldLaurentExpansion_neg_inv_genericY.symm
    ((map_ne_zero_iff ι ι.injective).mpr (W.baseChange K).toAffine.genericY_ne_zero)
  have hη₂ := hη_helper (ι.comp ψ.fieldPullback) ψ.formalSeries
    (PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW)
    ψ.coe_formalSeries ψ.coe_subst_formalW_formalSeries
    ((map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff ψ.fieldPullback
      ψ.fieldPullback.injective).mpr (W.baseChange K).toAffine.genericY_ne_zero))
  have hwron := congrArg ι (Isogeny.aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom
    (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale ψ))
  simp only [map_mul, map_pow, AlgHom.commutes] at hwron
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hwron
  have hc1 : algebraMap 𝒪[K] K (PowerSeries.coeff 1 f) = isogenyDifferentialScale ψ := by
    rw [← PowerSeries.coeff_map, hf, ← homFormalSeries_ofIsogeny ψ, coeff_one_homFormalSeries,
      homDifferentialScale_ofIsogeny]
  have hW0deg : (W₀.map (algebraMap 𝒪[K] K)).natDegree ≤ M := by
    rw [hW]; exact (Polynomial.natDegree_C_mul_le _ _).trans hWdeg
  have hD0deg : (D₀.map (algebraMap 𝒪[K] K)).natDegree ≤ M := by
    rw [hD]; exact (Polynomial.natDegree_C_mul_le _ _).trans hDdeg
  refine powerSeries_eq_of_map_algebraMap_eq ?_
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  let L₀ : 𝒪[K]⟦X⟧ := PowerSeries.C (-2 : 𝒪[K]) + PowerSeries.C W.a₁ * PowerSeries.X +
    PowerSeries.C W.a₃ * W.formalW
  let R₀ : 𝒪[K]⟦X⟧ := PowerSeries.C (-2 : 𝒪[K]) + PowerSeries.C W.a₁ * f +
    PowerSeries.C W.a₃ * PowerSeries.subst f W.formalW
  let LK : K⟦X⟧ := PowerSeries.C (-2 : K) + PowerSeries.C (W.a₁ : K) * PowerSeries.X +
    PowerSeries.C (W.a₃ : K) * (W.baseChange K).formalW
  let RK : K⟦X⟧ := PowerSeries.C (-2 : K) + PowerSeries.C (W.a₁ : K) * ψ.formalSeries +
    PowerSeries.C (W.a₃ : K) * PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW
  have hmapL : PowerSeries.map (algebraMap 𝒪[K] K) L₀ = LK := by
    simp only [L₀, LK, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, hmapW,
      map_neg, map_ofNat]; rfl
  have hmapR : PowerSeries.map (algebraMap 𝒪[K] K) R₀ = RK := by
    simp only [R₀, RK, map_add, map_mul, PowerSeries.map_C, hf, hsubW, map_neg, map_ofNat]; rfl
  have hLHS : PowerSeries.map (algebraMap 𝒪[K] K)
      (homogSeries V M W₀ * L₀ * PowerSeries.subst f W.formalW) =
      homogSeries VK M (W₀.map (algebraMap 𝒪[K] K)) * LK *
        PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW := by
    rw [map_mul, map_mul, map_homogSeries, hmapL, hsubW]
  have hRHS : PowerSeries.map (algebraMap 𝒪[K] K)
      (PowerSeries.C (PowerSeries.coeff 1 f) * homogSeries V M D₀ * R₀ * W.formalW) =
      PowerSeries.C (isogenyDifferentialScale ψ) *
        homogSeries VK M (D₀.map (algebraMap 𝒪[K] K)) * RK * (W.baseChange K).formalW := by
    rw [map_mul, map_mul, map_mul, PowerSeries.map_C, hc1, map_homogSeries, hmapR, hmapW]
  have hhomW := ofPowerSeries_homogSeries VK hVK0 hW0deg
  have hhomD := ofPowerSeries_homogSeries VK hVK0 hD0deg
  have hη₁_eq : (LK : K⸨X⸩) =
      ι (Affine.invariantDifferentialDenom (W.baseChange K).toAffine) *
        ((W.baseChange K).formalW : K⸨X⸩) := hη₁.symm
  have hη₂_eq : (RK : K⸨X⸩) =
      ι (ψ.fieldPullback (Affine.invariantDifferentialDenom (W.baseChange K).toAffine)) *
        ((PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW : K⟦X⟧) : K⸨X⸩) := hη₂.symm
  rw [hLHS, hRHS, map_mul, map_mul, map_mul, map_mul, map_mul, HahnSeries.ofPowerSeries_C,
    ← LaurentSeries.algebraMap_apply, hhomW, hhomD, hVK, inv_inv, hW, hD, map_mul, map_mul,
    Polynomial.aeval_C, map_pow, hη₁_eq, hη₂_eq]
  linear_combination ((ι (W.baseChange K).toAffine.genericX)⁻¹) ^ M * algebraMap K K⸨X⸩ (d : K) *
    ((W.baseChange K).formalW : K⸨X⸩) *
    ((PowerSeries.subst ψ.formalSeries (W.baseChange K).formalW : K⟦X⟧) : K⸨X⸩) * hwron

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] in
private theorem wronskian_eval_pointMap_ofIsogeny_some [DecidableEq K] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] (ψ : Isogeny (W.baseChange K).toAffine (W.baseChange K).toAffine)
    {x₁ y₁ xR yR : K} {hns₁ : (W.baseChange K).toAffine.Nonsingular x₁ y₁}
    {hnsR : (W.baseChange K).toAffine.Nonsingular xR yR}
    (hR_eq : (Hom.ofIsogeny ψ).pointMap (.some x₁ y₁ hns₁) = .some xR yR hnsR) :
    (Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num).eval x₁ *
        (2 * y₁ + (W.a₁ : K) * x₁ + (W.a₃ : K)) =
      isogenyDifferentialScale ψ * (ψ.xRatFunc.denom.eval x₁) ^ 2 *
        (2 * yR + (W.a₁ : K) * xR + (W.a₃ : K)) := by
  have hwron := Isogeny.aeval_wronskian_xRatFunc_mul_invariantDifferentialDenom
    (pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale ψ)
  let P₁ := ((W.baseChange K).toAffine.pointEquivDegreeOnePlace (.some x₁ y₁ hns₁)).1
  have hP₁_eq : P₁ = Place.ofPrime K (W.baseChange K).toAffine.FunctionField
      (Affine.CoordinateRing.pointPlace hns₁.1) :=
    Affine.coe_pointEquivDegreeOnePlace_some _ hns₁
  have hP₁_val_X : P₁.valuation ((W.baseChange K).toAffine.genericX - algebraMap K _ x₁) < 1 :=
    hP₁_eq ▸ Affine.valuation_pointPlace_genericX_sub_lt_one _ hns₁.1
  have hP₁_val_Y : P₁.valuation ((W.baseChange K).toAffine.genericY - algebraMap K _ y₁) < 1 :=
    hP₁_eq ▸ Affine.valuation_pointPlace_genericY_sub_lt_one _ hns₁.1
  have hval_sub_poly (Q : Polynomial K) :
      P₁.valuation (Polynomial.aeval (W.baseChange K).toAffine.genericX Q -
        algebraMap K _ (Q.eval x₁)) < 1 := by
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show (Q - Polynomial.C (Q.eval x₁)).IsRoot x₁ by simp [Polynomial.IsRoot])
    have hsub : Polynomial.aeval (W.baseChange K).toAffine.genericX Q -
        algebraMap K _ (Q.eval x₁) =
        ((W.baseChange K).toAffine.genericX - algebraMap K _ x₁) *
          Polynomial.aeval (W.baseChange K).toAffine.genericX R := by
      simpa only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using
        congrArg (Polynomial.aeval (W.baseChange K).toAffine.genericX) hR
    rw [hsub, map_mul]
    have hP₁_ne : P₁ ≠ Place.infinity (W.baseChange K).toAffine := by
      rw [← Affine.coe_pointEquivDegreeOnePlace_zero]
      exact fun h ↦ Affine.Point.some_ne_zero _
        ((W.baseChange K).toAffine.pointEquivDegreeOnePlace.injective (Subtype.ext h))
    have hRle : P₁.valuation (Polynomial.aeval (W.baseChange K).toAffine.genericX R) ≤ 1 := by
      rw [← Affine.algebraMap_eq_aeval_genericX,
        IsScalarTower.algebraMap_apply (Polynomial K) (W.baseChange K).toAffine.CoordinateRing]
      exact Place.valuation_algebraMap_le_one_of_ne_infinity hP₁_ne _
    exact (mul_le_mul' le_rfl hRle).trans_lt (by simpa only [mul_one] using hP₁_val_X)
  have hval_sub_mul {u v : (W.baseChange K).toAffine.FunctionField} {a b : K}
      (hu : P₁.valuation (u - algebraMap K _ a) < 1)
      (hv : P₁.valuation (v - algebraMap K _ b) < 1) :
      P₁.valuation (u * v - algebraMap K _ (a * b)) < 1 := by
    have hle_a := Valuation.IsTrivialOn.valuation_algebraMap_le_one P₁.valuation a
    have hle_b := Valuation.IsTrivialOn.valuation_algebraMap_le_one P₁.valuation b
    have hu_le : P₁.valuation u ≤ 1 := by
      simpa [sub_add_cancel] using P₁.valuation.map_add_le hu.le hle_a
    rw [show u * v - algebraMap K _ (a * b) =
      u * (v - algebraMap K _ b) + (u - algebraMap K _ a) * algebraMap K _ b by rw [map_mul]; ring]
    refine P₁.valuation.map_add_lt ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' hu_le le_rfl).trans_lt (by simpa only [one_mul] using hv)
    · rw [map_mul]; exact (mul_le_mul' le_rfl hle_b).trans_lt (by simpa only [mul_one] using hu)
  have hval_sub_add {u v : (W.baseChange K).toAffine.FunctionField} {a b : K}
      (hu : P₁.valuation (u - algebraMap K _ a) < 1)
      (hv : P₁.valuation (v - algebraMap K _ b) < 1) :
      P₁.valuation ((u + v) - algebraMap K _ (a + b)) < 1 := by
    rw [map_add, show u + v - (algebraMap K _ a + algebraMap K _ b) =
      (u - algebraMap K _ a) + (v - algebraMap K _ b) by ring]
    exact P₁.valuation.map_add_lt hu hv
  have hval_const (a : K) : P₁.valuation (algebraMap K _ a - algebraMap K _ a) < 1 := by simp
  have hval_2 : P₁.valuation ((2 : (W.baseChange K).toAffine.FunctionField) -
      algebraMap K _ (2 : K)) < 1 := by rw [map_ofNat]; simp
  have hη₁_val : P₁.valuation (Affine.invariantDifferentialDenom (W.baseChange K).toAffine -
      algebraMap K _ (2 * y₁ + (W.a₁ : K) * x₁ + (W.a₃ : K))) < 1 := by
    rw [Affine.invariantDifferentialDenom_def]
    exact hval_sub_add (hval_sub_add (hval_sub_mul hval_2 hP₁_val_Y)
      (hval_sub_mul (hval_const _) hP₁_val_X)) (hval_const _)
  have hR_equiv := (Hom.pointMap_ofIsogeny_eq_iff ψ).mp hR_eq
  have hP₁_val_ψX : P₁.valuation (ψ.fieldPullback (W.baseChange K).toAffine.genericX -
      algebraMap K _ xR) < 1 := by
    have h := Affine.valuation_pointPlace_genericX_sub_lt_one (W.baseChange K).toAffine hnsR.1
    rwa [← Affine.coe_pointEquivDegreeOnePlace_some _ hnsR,
      ← Valuation.isEquiv_iff_val_lt_one.mp hR_equiv, Valuation.comap_apply,
      RingHom.coe_coe, map_sub, AlgHom.commutes] at h
  have hP₁_val_ψY : P₁.valuation (ψ.fieldPullback (W.baseChange K).toAffine.genericY -
      algebraMap K _ yR) < 1 := by
    have h := Affine.valuation_pointPlace_genericY_sub_lt_one (W.baseChange K).toAffine hnsR.1
    rwa [← Affine.coe_pointEquivDegreeOnePlace_some _ hnsR,
      ← Valuation.isEquiv_iff_val_lt_one.mp hR_equiv, Valuation.comap_apply,
      RingHom.coe_coe, map_sub, AlgHom.commutes] at h
  have hηR_val : P₁.valuation
      (ψ.fieldPullback (Affine.invariantDifferentialDenom (W.baseChange K).toAffine) -
        algebraMap K _ (2 * yR + (W.a₁ : K) * xR + (W.a₃ : K))) < 1 := by
    rw [Affine.invariantDifferentialDenom_def, map_add, map_add, map_mul, map_mul, map_ofNat,
      AlgHom.commutes, AlgHom.commutes]
    exact hval_sub_add (hval_sub_add (hval_sub_mul hval_2 hP₁_val_ψY)
      (hval_sub_mul (hval_const _) hP₁_val_ψX)) (hval_const _)
  have hsq_denom : P₁.valuation
      (Polynomial.aeval (W.baseChange K).toAffine.genericX ψ.xRatFunc.denom ^ 2 -
        algebraMap K _ (ψ.xRatFunc.denom.eval x₁ ^ 2)) < 1 := by
    simpa only [sq] using hval_sub_mul (hval_sub_poly ψ.xRatFunc.denom)
      (hval_sub_poly ψ.xRatFunc.denom)
  have hLHS := hval_sub_mul
    (hval_sub_poly (Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num)) hη₁_val
  have hRHS := hval_sub_mul
    (hval_sub_mul (hval_const (isogenyDifferentialScale ψ)) hsq_denom) hηR_val
  rw [hwron] at hLHS
  exact Place.eq_of_valuation_sub_lt_one P₁ hLHS hRHS

omit [CharZero K] in
private theorem coords_of_formalPointLocalField_eq_some (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) (ht0 : t ≠ 0)
    {x y : K} {hns : (W.baseChange K).toAffine.Nonsingular x y}
    (hP : W.formalPointLocalField ht = .some x y hns) :
    x * ((t ^ 2 * W.formalUEval t : 𝒪[K]) : K) = 1 ∧
      y * (W.formalWEval t : K) = -1 ∧
      -2 + (W.a₁ : K) * (t : K) + (W.a₃ : K) * (W.formalWEval t : K) =
        (2 * y + (W.a₁ : K) * x + (W.a₃ : K)) * (W.formalWEval t : K) := by
  have hEt : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  have hx : (W.formalPoint (K := K) (TauCeti.isAdic_maximalIdeal K) ht).xCoord = x := by
    change (W.formalPointLocalField (K := K) ht).xCoord = x; rw [hP, Affine.Point.xCoord_some]
  have hy : (W.formalPoint (K := K) (TauCeti.isAdic_maximalIdeal K) ht).yCoord = y := by
    change (W.formalPointLocalField (K := K) ht).yCoord = y; rw [hP, Affine.Point.yCoord_some]
  have hxv : x * ((t ^ 2 * W.formalUEval t : 𝒪[K]) : K) = 1 := by
    have h := W.xCoord_formalPoint_mul_eq_one (K := K) (TauCeti.isAdic_maximalIdeal K) ht ht0
    rwa [hx] at h
  have hyw : y * (W.formalWEval t : K) = -1 := by
    have h := W.yCoord_formalPoint_mul_eq_neg_one (K := K) (TauCeti.isAdic_maximalIdeal K) ht ht0
    rwa [hy, ← W.formalWEval_eq_pow_mul_formalUEval hEt] at h
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hyw
  have ht_w : (t : K) = x * (W.formalWEval t : K) := by
    have h := W.neg_xCoord_div_yCoord_formalPoint (K := K) (TauCeti.isAdic_maximalIdeal K) ht
    rw [hx, hy] at h
    have h1 : (t : K) * y = -x := by
      change algebraMap 𝒪[K] K t * y = -x; rw [← h]; field_simp [hy0]
    exact mul_right_cancel₀ hy0 (by rw [h1, mul_assoc, mul_comm (W.formalWEval t : K) y, hyw]; ring)
  exact ⟨hxv, hyw, by rw [ht_w]; linear_combination -2 * hyw⟩

/-- **Evaluation of an integral formal series agrees with `φ.pointMap` on `E_1(K)`.**
In characteristic zero, if `homFormalSeries φ` lifts to `f ∈ 𝒪[K]⟦X⟧`, then for every formal
parameter `t ∈ 𝓂[K]`, the point `φ.pointMap (W.formalPointLocalField ht)` is parametrized by
`f(t) = PowerSeries.eval₂ (RingHom.id 𝒪[K]) t f ∈ 𝓂[K]`. -/
theorem pointMap_formalPointLocalField_eq [DecidableEq K] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : W.HasIntegralFormalSeries φ) {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    φ.pointMap (W.formalPointLocalField ht) =
      W.formalPointLocalField
        (show PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (W.integralFormalSeries hφ) ∈ 𝓂[K] by
          simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using
            PowerSeries.aeval_mem_of_constantCoeff_eq_zero
              ((TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht)
              (W.constantCoeff_integralFormalSeries hφ) ht) := by
  let f := W.integralFormalSeries hφ
  have hf_map : PowerSeries.map (algebraMap 𝒪[K] K) f = homFormalSeries φ :=
    W.map_integralFormalSeries hφ
  have hf0 : PowerSeries.constantCoeff f = 0 := W.constantCoeff_integralFormalSeries hφ
  have hEt : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  let s : 𝒪[K] := PowerSeries.eval₂ (RingHom.id 𝒪[K]) t f
  have hs : s ∈ 𝓂[K] := by
    simpa only [s, PowerSeries.coe_aeval, Algebra.algebraMap_self] using
      PowerSeries.aeval_mem_of_constantCoeff_eq_zero hEt hf0 ht
  change φ.pointMap (W.formalPointLocalField ht) = W.formalPointLocalField hs
  rcases Hom.eq_zero_or_exists_ofIsogeny φ with rfl | ⟨ψ, rfl⟩
  · have hfzero : f = 0 := powerSeries_eq_of_map_algebraMap_eq
      (hf_map.trans (homFormalSeries_zero.trans (map_zero _).symm))
    have hs0 : s = 0 := by
      simpa only [s, hfzero, PowerSeries.coe_aeval, Algebra.algebraMap_self] using
        map_zero (PowerSeries.aeval (R := 𝒪[K]) hEt)
    rw [Hom.zero_pointMap, (W.formalPointLocalField_eq_zero_iff hs).mpr hs0]
  rcases eq_or_ne t 0 with rfl | ht0
  · obtain ⟨c, hc⟩ := PowerSeries.exists_aeval_eq_mul_of_constantCoeff_eq_zero hEt hf0
    have hs0 : s = 0 := by simpa only [s, PowerSeries.coe_aeval, Algebra.algebraMap_self,
      zero_mul] using hc
    rw [W.formalPointLocalField_zero, Hom.pointMap_zero,
      (W.formalPointLocalField_eq_zero_iff hs).mpr hs0]
  rw [homFormalSeries_ofIsogeny] at hf_map
  obtain ⟨x₁, y₁, hns₁, hP_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero
    ((W.formalPointLocalField_eq_zero_iff ht).not.mpr ht0)
  obtain ⟨hxv, hyw, hη₁_w⟩ := W.coords_of_formalPointLocalField_eq_some ht ht0 hP_eq
  have hVeval : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (PowerSeries.X ^ 2 * W.formalU) =
      t ^ 2 * W.formalUEval t := by
    have h := map_mul (PowerSeries.aeval (R := 𝒪[K]) hEt) (PowerSeries.X ^ 2) W.formalU
    rw [W.formalUEval_def]
    simpa only [map_pow, PowerSeries.aeval_X, PowerSeries.coe_aeval, Algebra.algebraMap_self]
      using h
  have hv_ne : ((t ^ 2 * W.formalUEval t : 𝒪[K]) : K) ≠ 0 := fun h0 ↦ by simp [h0] at hxv
  have hsubstU : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (f ^ 2 * PowerSeries.subst f W.formalU) =
      s ^ 2 * W.formalUEval s := by
    have h1 := map_mul (PowerSeries.aeval (R := 𝒪[K]) hEt) (f ^ 2) (PowerSeries.subst f W.formalU)
    rw [map_pow, PowerSeries.aeval_subst (.of_constantCoeff_zero hf0)
      (PowerSeries.continuous_aeval hEt)
      (PowerSeries.isTopologicallyNilpotent_aeval_of_constantCoeff_eq_zero hEt hf0)] at h1
    rw [W.formalUEval_def]
    simpa only [s, PowerSeries.coe_aeval, Algebra.algebraMap_self] using h1
  obtain ⟨d, hd0, N₀, D₀, hN₀, hD₀, hN₀deg, hD₀deg⟩ :=
    clear_denom_pair (K := K) ψ.xRatFunc.num ψ.xRatFunc.denom
  let M := max ψ.xRatFunc.num.natDegree ψ.xRatFunc.denom.natDegree
  have hxid := x_powerSeries_identity_of_isogeny W ψ hf_map hN₀ hD₀ (le_max_left _ _)
    (le_max_right _ _)
  have hxev := congrArg (fun p ↦ ((PowerSeries.eval₂ (RingHom.id 𝒪[K]) t p : 𝒪[K]) : K)) hxid
  have hmul_eval (p q : 𝒪[K]⟦X⟧) : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (p * q) =
      PowerSeries.eval₂ (RingHom.id 𝒪[K]) t p * PowerSeries.eval₂ (RingHom.id 𝒪[K]) t q := by
    simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using
      map_mul (PowerSeries.aeval (R := 𝒪[K]) hEt) p q
  rw [hmul_eval, Subring.coe_mul, hsubstU,
    coe_eval₂_homogSeries_eq hN₀deg hEt (by rwa [hVeval]),
    coe_eval₂_homogSeries_eq hD₀deg hEt (by rwa [hVeval]), hVeval, hN₀, hD₀,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C] at hxev
  have hdK0 : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hxrel : ψ.xRatFunc.num.eval x₁ * ((s ^ 2 * W.formalUEval s : 𝒪[K]) : K) =
      ψ.xRatFunc.denom.eval x₁ :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero M hv_ne) hdK0) (by linear_combination hxev)
  rw [hP_eq]
  rcases eq_or_ne s 0 with hs0 | hs0
  · rw [(Isogeny.pointMap_ofIsogeny_some_eq_zero_iff hns₁).mpr (by rw [← hxrel, hs0]; simp),
      (W.formalPointLocalField_eq_zero_iff hs).mpr hs0]
  obtain ⟨x₂, y₂, hns₂, hQ_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero
    ((W.formalPointLocalField_eq_zero_iff hs).not.mpr hs0)
  obtain ⟨hxv₂, hyw₂, hη₂_w⟩ := W.coords_of_formalPointLocalField_eq_some hs hs0 hQ_eq
  have hs_ne : ((s ^ 2 * W.formalUEval s : 𝒪[K]) : K) ≠ 0 := fun h0 ↦ by simp [h0] at hxv₂
  have hDne : ψ.xRatFunc.denom.eval x₁ ≠ 0 := fun hDz ↦ by
    have hNz : ψ.xRatFunc.num.eval x₁ = 0 := (mul_eq_zero.mp (hxrel.trans hDz)).resolve_right hs_ne
    obtain ⟨A, B, hAB⟩ := RatFunc.isCoprime_num_denom ψ.xRatFunc
    simpa [hNz, hDz] using congrArg (Polynomial.eval x₁) hAB
  obtain ⟨xR, yR, hnsR, hR_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero
    ((Isogeny.pointMap_ofIsogeny_some_eq_zero_iff hns₁).not.mpr hDne)
  have hxR_eq : xR = x₂ := by
    have h1 := Isogeny.xCoord_pointMap_ofIsogeny_some hns₁ hDne
    rw [hR_eq, Affine.Point.xCoord_some] at h1
    exact mul_right_cancel₀ hs_ne (by rw [hxv₂, h1, div_mul_eq_mul_div, hxrel, div_self hDne])
  rw [hR_eq, hQ_eq]
  suffices hyR_eq : yR = y₂ by subst hxR_eq; subst hyR_eq; rfl
  have hη_eq : 2 * yR + (W.a₁ : K) * xR + (W.a₃ : K) =
      2 * y₂ + (W.a₁ : K) * x₂ + (W.a₃ : K) := by
    have hwron_eval := wronskian_eval_pointMap_ofIsogeny_some W ψ hR_eq
    obtain ⟨d', hd'0, W₀, D₂, hW₀, hD₂, hW₀deg, hD₂deg⟩ := clear_denom_pair (K := K)
      (Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num) (ψ.xRatFunc.denom ^ 2)
    let M' := max (Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num).natDegree
      (ψ.xRatFunc.denom ^ 2).natDegree
    have hwid := wronskian_powerSeries_identity_of_isogeny W ψ hf_map hW₀ hD₂
      (le_max_left _ _) (le_max_right _ _)
    have hwev := congrArg (fun p ↦ ((PowerSeries.eval₂ (RingHom.id 𝒪[K]) t p : 𝒪[K]) : K)) hwid
    have heval_C (r : 𝒪[K]) : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (PowerSeries.C r) = r := by
      simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self, RingHom.id_apply] using
        PowerSeries.aeval_C (R := 𝒪[K]) hEt r
    have heval_X : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t PowerSeries.X = t := by
      simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using
        PowerSeries.aeval_X (R := 𝒪[K]) hEt
    have heval_add (p q : 𝒪[K]⟦X⟧) : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (p + q) =
        PowerSeries.eval₂ (RingHom.id 𝒪[K]) t p + PowerSeries.eval₂ (RingHom.id 𝒪[K]) t q := by
      simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using
        map_add (PowerSeries.aeval (R := 𝒪[K]) hEt) p q
    have hsubstW : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (PowerSeries.subst f W.formalW) =
        W.formalWEval s := by
      have h1 := PowerSeries.aeval_subst (R := 𝒪[K]) (.of_constantCoeff_zero hf0)
        (PowerSeries.continuous_aeval hEt)
        (PowerSeries.isTopologicallyNilpotent_aeval_of_constantCoeff_eq_zero hEt hf0) W.formalW
      rw [W.formalWEval_def]
      simpa only [s, PowerSeries.coe_aeval, Algebra.algebraMap_self] using h1
    have hformalW_t : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t W.formalW = W.formalWEval t :=
      (W.formalWEval_def t).symm
    have hcoe_neg2 : ((-2 : 𝒪[K]) : K) = -2 := by push_cast; rfl
    simp only [hmul_eval, heval_add, heval_C, heval_X, hsubstW, hformalW_t, Subring.coe_mul,
      Subring.coe_add, hcoe_neg2] at hwev
    rw [coe_eval₂_homogSeries_eq hW₀deg hEt (by rwa [hVeval]),
      coe_eval₂_homogSeries_eq hD₂deg hEt (by rwa [hVeval]), hVeval, hW₀, hD₂,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow] at hwev
    have hc1 : ((PowerSeries.coeff 1 f : 𝒪[K]) : K) = isogenyDifferentialScale ψ :=
      (W.coe_coeff_one_integralFormalSeries hφ).trans (homDifferentialScale_ofIsogeny ψ)
    have hs_def : (PowerSeries.eval₂ (RingHom.id 𝒪[K]) t f : 𝒪[K]) = s := rfl
    rw [hc1, hs_def, hη₁_w, hη₂_w] at hwev
    have hfac2 : ((t ^ 2 * W.formalUEval t : 𝒪[K]) : K) ^ M' * (d' : K) *
        (W.formalWEval t : K) * (W.formalWEval s : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero M' hv_ne) (by exact_mod_cast hd'0))
        (fun h0 ↦ by simp [h0] at hyw)) (fun h0 ↦ by simp [h0] at hyw₂)
    have hwron_eval₂ : (Polynomial.wronskian ψ.xRatFunc.denom ψ.xRatFunc.num).eval x₁ *
        (2 * y₁ + (W.a₁ : K) * x₁ + (W.a₃ : K)) =
        isogenyDifferentialScale ψ * (ψ.xRatFunc.denom.eval x₁) ^ 2 *
          (2 * y₂ + (W.a₁ : K) * x₂ + (W.a₃ : K)) :=
      mul_left_cancel₀ hfac2 (by linear_combination hwev)
    have hscale0 : isogenyDifferentialScale ψ ≠ 0 := fun h0 ↦ by
      have hlog := subst_formalSeries_log_formalGroup ψ
      rw [h0, zero_smul] at hlog
      have h := congrArg (PowerSeries.subst · (formalGroup (W.baseChange K)).exp) hlog
      rw [← PowerSeries.subst_comp_subst_apply
          (.of_constantCoeff_zero' (formalGroup (W.baseChange K)).constantCoeff_log)
          (.of_constantCoeff_zero' ψ.constantCoeff_formalSeries),
        FormalGroup.subst_log_exp,
        PowerSeries.subst_X (.of_constantCoeff_zero' ψ.constantCoeff_formalSeries),
        PowerSeries.subst_zero_of_constantCoeff_zero
          (formalGroup (W.baseChange K)).constantCoeff_exp] at h
      exact ψ.formalSeries_ne_zero h
    exact mul_left_cancel₀ (mul_ne_zero hscale0 (pow_ne_zero 2 hDne))
      (hwron_eval.symm.trans hwron_eval₂)
  rw [hxR_eq] at hη_eq
  exact mul_left_cancel₀ (two_ne_zero (α := K)) (by linear_combination hη_eq)

end IntegralSeriesBridge

end WeierstrassCurve

end
