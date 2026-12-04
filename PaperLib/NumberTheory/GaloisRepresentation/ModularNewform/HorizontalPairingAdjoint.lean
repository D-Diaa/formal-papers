/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.FieldTheory.FunctionField.WeilReciprocity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialTrace
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateDifferentialPullback
public import TauCeti.FieldTheory.FunctionField.Differential.Pullback
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative

import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent

/-!
# Horizontal Pairing Adjointness Under Characteristic-Zero Correspondences

This module establishes the uniformizer invariance and correspondence-span adjointness of the
horizontal divisor pairing `TateDifferentialPullback.horizontalDivisorPairing` under
characteristic-zero algebraic correspondences, under standard Lean axioms:

1. **Uniformizer invariance of `horizontalDivisorPairing`** (Section 1): proves that at any
   degree-one place `Q` of `FractionRing (K ⊗[L] F₀)`, the horizontal pairing weight
   `weilDiffLeadingCoeff ... ω * derK a_Q` is independent of the choice of `L`-rational uniformizer
   `1 ⊗ x_Q - a_Q` (`weilDiffLeadingCoeff_mul_derK_eq_of_ord_eq_one`,
   `horizontalDivisorPairing_congr_unif`), and records `K`-linearity in `ω`.
2. **Norm–cotrace, conorm–trace, and correspondence-span adjointness** (Section 2): for any finite
   `L`-defined morphism `F₀ →ₐ[L] E₀` base-changed to `K`, proves both
   `horizontalDivisorPairing (Cotr ω) D' = horizontalDivisorPairing ω (Divisor.norm D')`
   (`horizontalDivisorPairing_cotrace_eq_norm`) and
   `horizontalDivisorPairing (Tr ω') D = horizontalDivisorPairing ω' (Divisor.conorm D)`
   (`horizontalDivisorPairing_trace_eq_conorm`) at all places (including ramified places), and
   deduces full correspondence-span adjointness
   `horizontalDivisorPairing ω (spanDivisor D) = horizontalDivisorPairing (spanDiffPullback ω) D`
   (`horizontalDivisorPairing_spanDivisor_eq_spanDiffPullback`) together with closure under
   `ℤ`-algebra combinations (`HorizontalPairingAdjoint`).

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Chs. 3 and 4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Chs. 5 and 6.
-/

public section

open PowerSeries TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField LaurentSeries TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

universe u v

/-! ### 1. Uniformizer Invariance of `weilDiffLeadingCoeff` and `horizontalDivisorPairing` -/

section UniformizerInvariance

/-- If `z - a` has valuation `< 1` at a degree-one place `Q`, then `z ∈ Q.integers` and the
constant term of its Laurent expansion in any uniformizer `t` is `a`. -/
theorem coeff_zero_laurentSeriesExpansion_of_valuation_sub_lt_one {K E : Type*} [Field K] [Field E]
    [Algebra K E] {Q : Place K E} (hQ : Q.degree = 1) {t : E} (ht : Q.ord t = 1) {z : E} {a : K}
    (hsub : Q.valuation (z - algebraMap K E a) < 1) :
    (Q.laurentSeriesExpansion hQ ht z).coeff 0 = a := by
  have hsub_ne_zero_coeff :
      (Q.laurentSeriesExpansion hQ ht (z - algebraMap K E a)).coeff 0 = 0 := by
    by_cases h0 : z - algebraMap K E a = 0
    · rw [h0, map_zero, HahnSeries.coeff_zero]
    · have hpos : 0 < Q.ord (z - algebraMap K E a) :=
        (Q.valuation_lt_one_iff_ord_pos h0).mp hsub
      rw [← Q.laurentCoeff_apply hQ ht 0]
      exact Q.laurentCoeff_eq_zero_of_lt_ord hQ ht (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, sub_eq_zero] at hsub_ne_zero_coeff
  have ha0 : (algebraMap K (LaurentSeries K) a).coeff 0 = a := by
    rw [← mul_one (algebraMap K (LaurentSeries K) a),
      TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_one]
    simp
  rwa [ha0] at hsub_ne_zero_coeff

/-- If `Q.ord (z - algebraMap K E a) = 1`, then `(Q.laurentSeriesExpansion hQ ht z).coeff 0 = a`. -/
theorem coeff_zero_laurentSeriesExpansion_of_ord_sub_eq_one {K E : Type*} [Field K] [Field E]
    [Algebra K E] {Q : Place K E} (hQ : Q.degree = 1) {t : E} (ht : Q.ord t = 1) {z : E} {a : K}
    (hord : Q.ord (z - algebraMap K E a) = 1) :
    (Q.laurentSeriesExpansion hQ ht z).coeff 0 = a := by
  have hne : z - algebraMap K E a ≠ 0 := by
    intro h0; rw [h0, Place.ord_zero] at hord; exact zero_ne_one hord
  exact coeff_zero_laurentSeriesExpansion_of_valuation_sub_lt_one hQ ht
    ((Q.valuation_lt_one_iff_ord_pos hne).mpr (by omega))

/-- For `x, y ∈ Q.integers`, the constant term of the Laurent expansion of `x * y` is the product
of their constant terms. -/
theorem coeff_zero_laurentSeriesExpansion_mul {K E : Type*} [Field K] [Field E] [Algebra K E]
    {Q : Place K E} (hQ : Q.degree = 1) {t : E} (ht : Q.ord t = 1) {x y : E}
    (hx : x ∈ Q.integers) (hy : y ∈ Q.integers) :
    (Q.laurentSeriesExpansion hQ ht (x * y)).coeff 0 =
      (Q.laurentSeriesExpansion hQ ht x).coeff 0 *
        (Q.laurentSeriesExpansion hQ ht y).coeff 0 := by
  have hx' := Q.laurentSeriesExpansion_coe hQ ht ⟨x, hx⟩
  have hy' := Q.laurentSeriesExpansion_coe hQ ht ⟨y, hy⟩
  have h0 : ∀ P : K⟦X⟧,
      (HahnSeries.ofPowerSeries ℤ K P).coeff 0 = PowerSeries.constantCoeff P := fun P ↦ by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
      HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) P 0
  rw [map_mul, hx', hy', ← map_mul, h0, h0, h0, map_mul]

/-- The coordinate function `g_Q` of an everywhere-regular Weil differential `ω = g_Q dt_Q` at a
degree-one place `Q` lies in `Q.integers`. -/
theorem coord_mem_integers_of_regular {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    (hFE : IsFunctionField K E) (hex : IsIntegrallyClosedIn K E) {Q : Place K E}
    (hQ : Q.degree = 1) {t : E} (ht : Q.ord t = 1) (ω : ↥(weilDifferentialSpace K E))
    (hω_reg : (ω : Module.Dual K _) ∈ weilDifferentialFiltration (0 : Divisor K E)) :
    let _ : PerfectField K := PerfectField.ofCharZero
    let _ := weilDifferentialSpaceModule hFE
    let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht).2
    let htr := Q.transcendental_of_ord_ne_zero (f := t) (by rw [ht]; exact one_ne_zero)
    (weilDifferentialBasisOfSeparating hFE hex htr).coord () ω ∈ Q.integers := by
  have _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE
  have _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht).2
  have _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  let htr := Q.transcendental_of_ord_ne_zero (f := t) (by rw [ht]; exact one_ne_zero)
  dsimp only
  set g : E := (weilDifferentialBasisOfSeparating hFE hex htr).coord () ω
  have ht_ne : t ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at ht; norm_num at ht
  rw [Place.mem_integers_iff_ord_nonneg]
  by_contra hneg
  push Not at hneg
  have hg_ne : g ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at hneg; omega
  set k : ℤ := -1 - Q.ord g
  have htk_int : t ^ k ∈ Q.integers := by
    rw [Place.mem_integers_iff_ord_nonneg, Q.ord_zpow, ht, mul_one]; omega
  have hkill : repartitionDualComponent (ω : Module.Dual K _) Q (t ^ k) = 0 :=
    repartitionDualComponent_apply_eq_zero_of_le hω_reg Q
      (by simpa using Q.mem_integers_iff.mp htk_int)
  rw [repartitionDualComponent_eq_traceResidue_coord hFE hex ht ω (t ^ k),
    Q.traceResidue_eq_residue ht hQ, Q.residue_apply hQ ht, ← Q.laurentCoeff_apply] at hkill
  have hord_m1 : Q.ord (g * t ^ k) = -1 := by
    rw [Q.ord_mul hg_ne (zpow_ne_zero k ht_ne), Q.ord_zpow, ht, mul_one]; omega
  exact Q.laurentCoeff_ord_ne_zero hQ ht (mul_ne_zero hg_ne (zpow_ne_zero k ht_ne))
    (hord_m1 ▸ hkill)

/-- **Horizontal Derivative Chain Rule at a Degree-One Place**: if `z = 1 ⊗ x` (`x ∈ F₀`) is
integral at `Q` with value `b ∈ K` (`Q.valuation (1 ⊗ x - b) < 1`), then at any `L`-rational
uniformizer `t_Q = 1 ⊗ x_Q - a_Q`, the leading term of `derivativeOfSeparating htr (1 ⊗ x)` times
`derK a_Q` equals `derK b`. -/
theorem coeff_zero_derivativeOfSeparating_mul_derK {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀) (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K) {Q : Place K (FractionRing (K ⊗[L] F₀))} (hQ : Q.degree = 1)
    {x_Q : F₀} {a_Q : K}
    (ht_Q : Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) -
      algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q) = 1)
    {x : F₀} {b : K}
    (hsub : Q.valuation (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x) -
      algebraMap K (FractionRing (K ⊗[L] F₀)) b) < 1) :
    let _ : PerfectField K := PerfectField.ofCharZero
    let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE₀ ht_Q).2
    let htr := Q.transcendental_of_ord_ne_zero (f := algebraMap (K ⊗[L] F₀)
      (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) - algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q)
      (by rw [ht_Q]; exact one_ne_zero)
    (Q.laurentSeriesExpansion hQ ht_Q
        (derivativeOfSeparating htr
          (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x)))).coeff 0 *
      derK a_Q = derK b := by
  have _ : PerfectField K := PerfectField.ofCharZero
  have _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE₀ ht_Q).2
  let htr := Q.transcendental_of_ord_ne_zero (f := algebraMap (K ⊗[L] F₀)
    (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) - algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q)
    (by rw [ht_Q]; exact one_ne_zero)
  dsimp only
  set z : FractionRing (K ⊗[L] F₀) :=
    algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x)
  have hhor := laurentSeriesExpansion_horizontalDerivation hF₀ derK hQ ht_Q z
  have hhor0 : horizontalDerivation derK z = 0 := by
    dsimp only [z]
    rw [horizontalDerivation_algebraMap, derK.map_one_eq_zero, TensorProduct.zero_tmul, map_zero]
  rw [hhor0, map_zero] at hhor
  have hc0 := congrArg (fun f : LaurentSeries K ↦ f.coeff 0) hhor
  rw [HahnSeries.coeff_zero, HahnSeries.coeff_sub, coeff_laurentSeriesMapDerivation,
    TauCeti.LaurentSeries.coeff_algebraMap_mul,
    coeff_zero_laurentSeriesExpansion_of_valuation_sub_lt_one hQ ht_Q hsub,
    ← Q.laurentSeriesExpansion_derivativeOfSeparating hQ ht_Q htr z] at hc0
  rw [mul_comm]
  exact (sub_eq_zero.mp hc0.symm).symm

/-- **Opaque-Safe Characterization of `weilDiffLeadingCoeff * derK a_Q`**: via the local horizontal
`dlog` residue formula `repartitionDualComponent_horizontal_dlog_eq` applied to the uniformizer
`t_Q = 1 ⊗ x_Q - a_Q`, the product `weilDiffLeadingCoeff ... ω * derK a_Q` equals both
`- repartitionDualComponent ω Q (horizontalDerivation derK t_Q * t_Q⁻¹)` and the constant term of
the Laurent expansion of the separating-basis coordinate of `ω` times `derK a_Q`. -/
theorem weilDiffLeadingCoeff_mul_derK_eq_neg_repartition {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀) (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hex : IsIntegrallyClosedIn K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    {Q : Place K (FractionRing (K ⊗[L] F₀))} (hQ : Q.degree = 1) {x_Q : F₀} {a_Q : K}
    (ht_Q : Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) -
      algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀)))) :
    let E := FractionRing (K ⊗[L] F₀)
    let t_Q : E := algebraMap (K ⊗[L] F₀) E (1 ⊗ₜ[L] x_Q) - algebraMap K E a_Q
    weilDiffLeadingCoeff hFE₀ hex hQ ht_Q ω * derK a_Q =
      - repartitionDualComponent (ω : Module.Dual K _) Q
          (horizontalDerivation derK t_Q * t_Q⁻¹) := by
  let E := FractionRing (K ⊗[L] F₀)
  set t_Q : E := algebraMap (K ⊗[L] F₀) E (1 ⊗ₜ[L] x_Q) - algebraMap K E a_Q
  have ht_ne : t_Q ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at ht_Q; exact zero_ne_one ht_Q
  let u : Eˣ := Units.mk0 t_Q ht_ne
  have h := repartitionDualComponent_horizontal_dlog_eq hF₀ hFE₀ hex derK hQ ht_Q ω hω_reg u
  rw [Divisor.coeff_principal, show (u : E) = t_Q from rfl, ht_Q, Int.cast_one, neg_mul,
    one_mul, neg_mul] at h
  have huinv : (↑u⁻¹ : E) = t_Q⁻¹ := by rw [Units.val_inv_eq_inv_val]; rfl
  rw [huinv] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private theorem neg_repartition_neg_const_mul_inv_uniformizer {K E : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] (hFE : IsFunctionField K E) (hex : IsIntegrallyClosedIn K E)
    {Q : Place K E} (hQ : Q.degree = 1) {t_Q : E} (ht_Q : Q.ord t_Q = 1)
    (ω : ↥(weilDifferentialSpace K E)) (c : K) :
    let _ : PerfectField K := PerfectField.ofCharZero
    let _ := weilDifferentialSpaceModule hFE
    let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht_Q).2
    let htr := Q.transcendental_of_ord_ne_zero (f := t_Q) (by rw [ht_Q]; exact one_ne_zero);
    - repartitionDualComponent (ω : Module.Dual K _) Q (-(algebraMap K E c) * t_Q⁻¹) =
      (Q.laurentSeriesExpansion hQ ht_Q
        ((weilDifferentialBasisOfSeparating hFE hex htr).coord () ω)).coeff 0 * c := by
  have _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hFE
  have _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE ht_Q).2
  have _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  dsimp only
  rw [neg_mul, repartitionDualComponent_eq_traceResidue_coord hFE hex ht_Q ω,
    Q.traceResidue_eq_residue ht_Q hQ, Q.residue_apply hQ ht_Q, mul_neg, map_neg,
    HahnSeries.coeff_neg, neg_neg, mul_comm (algebraMap K E c), ← mul_assoc,
    map_mul, map_mul, map_inv₀, Q.laurentSeriesExpansion_uniformizer hQ ht_Q, AlgHom.commutes,
    mul_comm _ (algebraMap K (LaurentSeries K) c), TauCeti.LaurentSeries.coeff_algebraMap_mul]
  have hinv_single :
      (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : K) := by
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  rw [hinv_single, mul_comm _ (HahnSeries.single (-1 : ℤ) (1 : K)), HahnSeries.coeff_single_mul,
    show (-1 : ℤ) - (-1) = 0 by ring, one_mul, mul_comm]

/-- **Laurent Coordinate Formula for `weilDiffLeadingCoeff * derK a_Q`**: for any everywhere-regular
Weil differential `ω`, `weilDiffLeadingCoeff ... ω * derK a_Q` equals the constant term of the
Laurent expansion of its coordinate `g_Q` with respect to `t_Q = 1 ⊗ x_Q - a_Q` times `derK a_Q`. -/
theorem weilDiffLeadingCoeff_mul_derK_eq_laurentCoeff_zero {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀) (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hex : IsIntegrallyClosedIn K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    {Q : Place K (FractionRing (K ⊗[L] F₀))} (hQ : Q.degree = 1) {x_Q : F₀} {a_Q : K}
    (ht_Q : Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) -
      algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀)))) :
    let _ : PerfectField K := PerfectField.ofCharZero
    let _ := weilDifferentialSpaceModule hFE₀
    let _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hFE₀ ht_Q).2
    let htr := Q.transcendental_of_ord_ne_zero
      (f := algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) -
        algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q) (by rw [ht_Q]; exact one_ne_zero)
    weilDiffLeadingCoeff hFE₀ hex hQ ht_Q ω * derK a_Q =
      (Q.laurentSeriesExpansion hQ ht_Q
        ((weilDifferentialBasisOfSeparating hFE₀ hex htr).coord () ω)).coeff 0 * derK a_Q := by
  dsimp only
  rw [weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀ hex derK hQ ht_Q ω hω_reg]
  have hhor_t :
      horizontalDerivation derK (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x_Q) -
          algebraMap K (FractionRing (K ⊗[L] F₀)) a_Q) =
        - algebraMap K (FractionRing (K ⊗[L] F₀)) (derK a_Q) := by
    rw [map_sub, horizontalDerivation_algebraMap, derK.map_one_eq_zero,
      TensorProduct.zero_tmul, map_zero, zero_sub, horizontalDerivation_algebraMap_left]
  rw [hhor_t]
  exact neg_repartition_neg_const_mul_inv_uniformizer hFE₀ hex hQ ht_Q ω (derK a_Q)

/-- **Uniformizer Invariance of `weilDiffLeadingCoeff * derK a_Q`**: for any regular Weil
differential `ω` on `FractionRing (K ⊗[L] F₀)` and any two `L`-rational uniformizers
`t₁ = 1 ⊗ x₁ - a₁` and `t₂ = 1 ⊗ x₂ - a₂` at a degree-one place `Q`,
`weilDiffLeadingCoeff ... ht₁ ω * derK a₁ = weilDiffLeadingCoeff ... ht₂ ω * derK a₂`. -/
theorem weilDiffLeadingCoeff_mul_derK_eq_of_ord_eq_one {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀) (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hex : IsIntegrallyClosedIn K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    {Q : Place K (FractionRing (K ⊗[L] F₀))} (hQ : Q.degree = 1)
    {x₁ x₂ : F₀} {a₁ a₂ : K}
    (ht₁ : Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x₁) -
      algebraMap K (FractionRing (K ⊗[L] F₀)) a₁) = 1)
    (ht₂ : Q.ord (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (1 ⊗ₜ[L] x₂) -
      algebraMap K (FractionRing (K ⊗[L] F₀)) a₂) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀)))) :
    weilDiffLeadingCoeff hFE₀ hex hQ ht₁ ω * derK a₁ =
      weilDiffLeadingCoeff hFE₀ hex hQ ht₂ ω * derK a₂ := by
  let E := FractionRing (K ⊗[L] F₀)
  set t₁ : E := algebraMap (K ⊗[L] F₀) E (1 ⊗ₜ[L] x₁) - algebraMap K E a₁
  set t₂ : E := algebraMap (K ⊗[L] F₀) E (1 ⊗ₜ[L] x₂) - algebraMap K E a₂
  have ht₁_ne : t₁ ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at ht₁; exact zero_ne_one ht₁
  have ht₂_ne : t₂ ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at ht₂; exact zero_ne_one ht₂
  set u : E := t₂ * t₁⁻¹
  have hu_ne : u ≠ 0 := mul_ne_zero ht₂_ne (inv_ne_zero ht₁_ne)
  have hu_ord : Q.ord u = 0 := by
    rw [Q.ord_mul ht₂_ne (inv_ne_zero ht₁_ne), Q.ord_inv, ht₂, ht₁, add_neg_cancel]
  have hu_int : u ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hu_inv_int : u⁻¹ ∈ Q.integers := by
    rw [Place.mem_integers_iff_ord_nonneg, Q.ord_inv, hu_ord]; simp
  have hhor_u_int : horizontalDerivation derK u ∈ Q.integers := by
    rw [Place.mem_integers_iff, ← Q.valuation_laurentSeriesExpansion hQ ht₁,
      laurentSeriesExpansion_horizontalDerivation hF₀ derK hQ ht₁ u,
      Q.laurentSeriesExpansion_coe hQ ht₁ ⟨u, hu_int⟩]
    set P : K⟦X⟧ := Q.powerSeriesExpansion hQ ht₁ ⟨u, hu_int⟩
    have hps (S : K⟦X⟧) : (S : LaurentSeries K) ∈ Set.range (HahnSeries.ofPowerSeries ℤ K) :=
      ⟨S, rfl⟩
    have h1 : laurentSeriesMapDerivation derK (P : LaurentSeries K) ∈
        Set.range (HahnSeries.ofPowerSeries ℤ K) := by
      rw [TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff]; intro n hn
      rw [coeff_laurentSeriesMapDerivation,
        (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp (hps P)) n hn, map_zero]
    have h2 : _root_.LaurentSeries.derivative K (P : LaurentSeries K) ∈
        Set.range (HahnSeries.ofPowerSeries ℤ K) := by
      rw [← PowerSeries.coe_derivative]; exact hps _
    obtain ⟨P₁, hP₁⟩ := h1
    obtain ⟨P₂, hP₂⟩ := h2
    have hmem :
        laurentSeriesMapDerivation derK (P : LaurentSeries K) -
          algebraMap K (LaurentSeries K) (derK a₁) *
            _root_.LaurentSeries.derivative K (P : LaurentSeries K) ∈
        Set.range (HahnSeries.ofPowerSeries ℤ K) := by
      refine ⟨P₁ - PowerSeries.C (derK a₁) * P₂, ?_⟩
      rw [map_sub, map_mul, hP₁, hP₂, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [_root_.LaurentSeries.valuation_le_one_iff]
    exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp hmem
  have hdlog_diff :
      horizontalDerivation derK t₂ * t₂⁻¹ - horizontalDerivation derK t₁ * t₁⁻¹ =
        horizontalDerivation derK u * u⁻¹ := by
    have ht₂_eq : t₂ = u * t₁ := by
      dsimp only [u]; rw [mul_assoc, inv_mul_cancel₀ ht₁_ne, mul_one]
    have hleib := (horizontalDerivation derK).leibniz u t₁
    rw [← ht₂_eq, smul_eq_mul, smul_eq_mul] at hleib
    rw [hleib, ht₂_eq]
    field_simp [hu_ne, ht₁_ne]
    ring
  have hprod_int : horizontalDerivation derK u * u⁻¹ ∈ Q.integers :=
    mul_mem hhor_u_int hu_inv_int
  have hkill : repartitionDualComponent (ω : Module.Dual K _) Q
      (horizontalDerivation derK u * u⁻¹) = 0 :=
    repartitionDualComponent_apply_eq_zero_of_le hω_reg Q
      (by simpa using Q.mem_integers_iff.mp hprod_int)
  rw [weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀ hex derK hQ ht₁ ω hω_reg,
    weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀ hex derK hQ ht₂ ω hω_reg]
  have hsub0 :
      repartitionDualComponent (ω : Module.Dual K _) Q (horizontalDerivation derK t₂ * t₂⁻¹) -
        repartitionDualComponent (ω : Module.Dual K _) Q (horizontalDerivation derK t₁ * t₁⁻¹) =
        0 := by
    rw [← map_sub, hdlog_diff, hkill]
  exact congrArg Neg.neg (sub_eq_zero.mp hsub0).symm

/-- `horizontalDivisorPairing` on a regular Weil differential is independent of the choice of
`L`-rational uniformizers `(x_unif, a_unif)`. -/
theorem horizontalDivisorPairing_congr_unif {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀]
    [IsDomain (K ⊗[L] F₀)] (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    (x₁ x₂ : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a₁ a₂ : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht₁ : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x₁ Q) - algebraMap K _ (a₁ Q)) = 1)
    (ht₂ : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x₂ Q) - algebraMap K _ (a₂ Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hFE₀ derK x₁ a₁ ht₁ ω D =
      horizontalDivisorPairing hFE₀ derK x₂ a₂ ht₂ ω D := by
  rw [horizontalDivisorPairing_apply, horizontalDivisorPairing_apply]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [mul_assoc, mul_assoc,
    weilDiffLeadingCoeff_mul_derK_eq_of_ord_eq_one hF₀ hFE₀ isIntegrallyClosedIn_of_isAlgClosed
      derK (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht₁ Q) (ht₂ Q) ω hω_reg]

@[simp]
theorem horizontalDivisorPairing_ofPoint {L K F₀ : Type*} [Field L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀]
    [IsDomain (K ⊗[L] F₀)] (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) - algebraMap K _ (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (Q : Place K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω (WeilDivisor.ofPoint Q) =
      weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
        (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
        derK (a_unif Q) := by
  rw [horizontalDivisorPairing_apply, WeilDivisor.support_ofPoint, Finset.sum_singleton,
    WeilDivisor.coeff_ofPoint_self, Int.cast_one, one_mul]

/-- `horizontalDivisorPairing` is additive in regular Weil differentials `ω₁, ω₂`. -/
theorem horizontalDivisorPairing_add_diff {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀]
    [IsDomain (K ⊗[L] F₀)] (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) - algebraMap K _ (a_unif Q)) = 1)
    {ω₁ ω₂ : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))}
    (hω₁ : (ω₁ : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (hω₂ : (ω₂ : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif (ω₁ + ω₂) D =
      horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω₁ D +
        horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω₂ D := by
  rw [horizontalDivisorPairing_apply, horizontalDivisorPairing_apply,
    horizontalDivisorPairing_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hQ := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀
  have h1 := weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed derK hQ (ht_unif Q) ω₁ hω₁
  have h2 := weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed derK hQ (ht_unif Q) ω₂ hω₂
  have h12 := weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed derK hQ (ht_unif Q) (ω₁ + ω₂) (Submodule.add_mem _ hω₁ hω₂)
  rw [mul_assoc, mul_assoc, mul_assoc, h1, h2, h12]
  simp only [repartitionDualComponent_apply, Submodule.coe_add, LinearMap.add_apply]
  ring

/-- `horizontalDivisorPairing` is `K`-homogeneous on regular Weil differentials. -/
theorem horizontalDivisorPairing_smul_diff {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀]
    [IsDomain (K ⊗[L] F₀)] (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) - algebraMap K _ (a_unif Q)) = 1)
    (c : K) {ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))}
    (hω : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif (c • ω) D =
      c * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D := by
  rw [horizontalDivisorPairing_apply, horizontalDivisorPairing_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  have hQ := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀
  have h1 := weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed derK hQ (ht_unif Q) ω hω
  have h2 := weilDiffLeadingCoeff_mul_derK_eq_neg_repartition hF₀ hFE₀
    isIntegrallyClosedIn_of_isAlgClosed derK hQ (ht_unif Q) (c • ω) (Submodule.smul_mem _ c hω)
  rw [mul_assoc, mul_assoc, h1, h2]
  simp only [repartitionDualComponent_apply, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem horizontalDivisorPairing_zero_diff {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀]
    [IsDomain (K ⊗[L] F₀)] (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) - algebraMap K _ (a_unif Q)) = 1)
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif 0 D = 0 := by
  have h := horizontalDivisorPairing_smul_diff hF₀ hFE₀ derK x_unif a_unif ht_unif 0
    (ω := 0) (Submodule.zero_mem _) D
  simpa using h

theorem horizontalDivisorPairing_neg_diff {L K F₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀]
    [IsDomain (K ⊗[L] F₀)] (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) - algebraMap K _ (a_unif Q)) = 1)
    {ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))}
    (hω : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif (-ω) D =
      -horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D := by
  have h := horizontalDivisorPairing_smul_diff hF₀ hFE₀ derK x_unif a_unif ht_unif (-1 : K) hω D
  have hneg : (-1 : K) • ω = -ω := neg_one_smul K ω
  rw [hneg, neg_one_mul] at h
  exact h

end UniformizerInvariance

/-! ### 2. Adjointness Under `L`-Defined Morphisms and Correspondence Spans -/

section SpanAdjointness

/-- Constant-field left base change `FractionRing (K ⊗[L] F₀) →ₐ[K] FractionRing (K ⊗[L] E₀)`
of an `L`-algebra homomorphism `ι : F₀ →ₐ[L] E₀` (`c ⊗ f ↦ c ⊗ ι f`). -/
noncomputable def constExtLeftAlgHom {L F₀ E₀ : Type*} (K : Type*) [Field L] [Field K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] E₀)] (ι : F₀ →ₐ[L] E₀) :
    FractionRing (K ⊗[L] F₀) →ₐ[K] FractionRing (K ⊗[L] E₀) := by
  let φT : (K ⊗[L] F₀) →+* (K ⊗[L] E₀) := (Algebra.TensorProduct.map (AlgHom.id L K) ι).toRingHom
  have hφT_inj : Function.Injective φT := by
    have hlin : (Algebra.TensorProduct.map (AlgHom.id L K) ι).toLinearMap =
        LinearMap.lTensor K ι.toLinearMap := by
      ext c f; rfl
    change Function.Injective (Algebra.TensorProduct.map (AlgHom.id L K) ι).toLinearMap
    rw [hlin]
    exact Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap ι.injective
  have hmaps : nonZeroDivisors (K ⊗[L] F₀) ≤ Submonoid.comap φT (nonZeroDivisors (K ⊗[L] E₀)) :=
    fun _ hy ↦ mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
      nonZeroDivisors.ne_zero hy (hφT_inj (h0.trans (map_zero φT).symm))
  refine { IsLocalization.map (FractionRing (K ⊗[L] E₀)) φT hmaps with commutes' := fun c ↦ ?_ }
  rw [IsScalarTower.algebraMap_apply K (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)),
    IsScalarTower.algebraMap_apply K (K ⊗[L] E₀) (FractionRing (K ⊗[L] E₀))]
  change IsLocalization.map _ φT hmaps (algebraMap (K ⊗[L] F₀) _ (c ⊗ₜ[L] (1 : F₀))) =
    algebraMap (K ⊗[L] E₀) _ (c ⊗ₜ[L] (1 : E₀))
  rw [IsLocalization.map_eq]
  change algebraMap (K ⊗[L] E₀) _ (c ⊗ₜ[L] ι 1) = _
  rw [map_one]

@[simp]
theorem constExtLeftAlgHom_algebraMap {L F₀ E₀ : Type*} (K : Type*) [Field L] [Field K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] E₀)] (ι : F₀ →ₐ[L] E₀) (c : K) (f : F₀) :
    constExtLeftAlgHom K ι (algebraMap (K ⊗[L] F₀) (FractionRing (K ⊗[L] F₀)) (c ⊗ₜ[L] f)) =
      algebraMap (K ⊗[L] E₀) (FractionRing (K ⊗[L] E₀)) (c ⊗ₜ[L] ι f) := by
  dsimp only [constExtLeftAlgHom, AlgHom.coe_mk, RingHom.coe_mk]
  exact IsLocalization.map_eq _ (c ⊗ₜ[L] f)

/-- `constExtLeftAlgHom K ι` is finite-dimensional whenever `E₀ / ι(F₀)` is finite-dimensional. -/
theorem finiteDimensional_constExtLeftAlgHom {L F₀ E₀ : Type*} (K : Type*) [Field L] [Field K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)] (ι : F₀ →ₐ[L] E₀)
    [FiniteDimensional ι.fieldRange E₀] :
    let _ : Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      (constExtLeftAlgHom K ι).toRingHom.toAlgebra
    FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) := by
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  let ι_K := constExtLeftAlgHom K ι
  let _ : Algebra F_K E_K := ι_K.toRingHom.toAlgebra
  let b := Module.finBasis ι.fieldRange E₀
  let eι : F₀ ≃ₐ[L] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  let v : Fin (Module.finrank ι.fieldRange E₀) → E_K :=
    fun i ↦ algebraMap (K ⊗[L] E₀) E_K ((1 : K) ⊗ₜ[L] b i)
  have hmem_E₀ : ∀ e : E₀,
      algebraMap (K ⊗[L] E₀) E_K ((1 : K) ⊗ₜ[L] e) ∈ Submodule.span F_K (Set.range v) := fun e ↦ by
    have heq : algebraMap (K ⊗[L] E₀) E_K ((1 : K) ⊗ₜ[L] e) =
        ∑ m, (algebraMap (K ⊗[L] F₀) F_K ((1 : K) ⊗ₜ[L] eι.symm (b.repr e m))) • v m := by
      conv_lhs => rw [← b.sum_repr e]
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Algebra.smul_def (A := E_K), RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, constExtLeftAlgHom_algebraMap]
      dsimp only [v]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 2
      have hsym : ι (eι.symm (b.repr e m)) = (b.repr e m : E₀) :=
        congrArg Subtype.val (eι.apply_symm_apply (b.repr e m))
      rw [hsym]; rfl
    rw [heq]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  let S : Subalgebra F_K E_K :=
    { carrier := (Submodule.span F_K (Set.range v) : Set E_K)
      mul_mem' := fun {x y} hx hy ↦ Submodule.span_induction (p := fun z _ ↦ z * y ∈
          Submodule.span F_K (Set.range v))
        (by
          rintro _ ⟨i, rfl⟩
          exact Submodule.span_induction (p := fun z _ ↦ v i * z ∈
              Submodule.span F_K (Set.range v))
            (by
              rintro _ ⟨j, rfl⟩
              dsimp only [v]
              rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              exact hmem_E₀ (b i * b j))
            (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
            (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hy)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hx
      one_mem' := by
        have h1 : (1 : E_K) = algebraMap (K ⊗[L] E₀) E_K ((1 : K) ⊗ₜ[L] (1 : E₀)) := by
          rw [← Algebra.TensorProduct.one_def, map_one]
        rw [h1]; exact hmem_E₀ 1
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun a ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        have h1 : (1 : E_K) = algebraMap (K ⊗[L] E₀) E_K ((1 : K) ⊗ₜ[L] (1 : E₀)) := by
          rw [← Algebra.TensorProduct.one_def, map_one]
        rw [h1]; exact Submodule.smul_mem _ a (hmem_E₀ 1) }
  let _ : FiniteDimensional F_K S :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range v))
  have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]; exact S.zero_mem
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective (f := Algebra.lmul F_K S
      ⟨x, hx⟩)).mp (fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))) 1
    exact (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)).symm ▸ y.2
  have hT_mem : ∀ t : K ⊗[L] E₀, algebraMap (K ⊗[L] E₀) E_K t ∈ S := fun t ↦
    TensorProduct.inductionOn t (fun c e ↦ by
      have hsplit : algebraMap (K ⊗[L] E₀) E_K (c ⊗ₜ[L] e) =
          (algebraMap K F_K c) • algebraMap (K ⊗[L] E₀) E_K ((1 : K) ⊗ₜ[L] e) := by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, ι_K.commutes,
          IsScalarTower.algebraMap_apply K (K ⊗[L] E₀) E_K, ← map_mul]
        change _ = algebraMap (K ⊗[L] E₀) E_K ((c ⊗ₜ[L] (1 : E₀)) * ((1 : K) ⊗ₜ[L] e))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit]
      exact Submodule.smul_mem _ _ (hmem_E₀ e))
      (fun _ _ hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
  have hStop : Submodule.span F_K (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (K ⊗[L] E₀)) z
    have hs0 : algebraMap (K ⊗[L] E₀) E_K s.1 ≠ 0 :=
      (IsFractionRing.injective (K ⊗[L] E₀) E_K |>.ne_iff' (map_zero _)).mpr
        (nonZeroDivisors.ne_zero s.2)
    rw [(eq_mul_inv_iff_mul_eq₀ hs0).mpr hs]
    exact S.mul_mem (hT_mem r) (hS_inv _ (hT_mem s.1))
  exact Module.finite_def.mpr (hStop ▸ Submodule.fg_span (Set.finite_range v))

/-- `constExtLeftAlgHom K ι` intertwines `horizontalDerivation derK` on `F_K` and `E_K`. -/
theorem horizontalDerivation_constExtLeftAlgHom {L K F₀ E₀ : Type*} [Field L] [Field K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] E₀)] (derK : Derivation L K K) (ι : F₀ →ₐ[L] E₀)
    (z : FractionRing (K ⊗[L] F₀)) :
    horizontalDerivation derK (constExtLeftAlgHom K ι z) =
      constExtLeftAlgHom K ι (horizontalDerivation derK z) := by
  let A := K ⊗[L] F₀
  let F_K := FractionRing A
  let E_K := FractionRing (K ⊗[L] E₀)
  let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι).toRingHom.toAlgebra
  let D₁ : F_K → E_K := fun w ↦ horizontalDerivation derK (constExtLeftAlgHom K ι w)
  let D₂ : F_K → E_K := fun w ↦ constExtLeftAlgHom K ι (horizontalDerivation derK w)
  have hL₁ : ∀ x y : F_K, D₁ (x * y) = x • D₁ y + y • D₁ x := fun x y ↦ by
    dsimp only [D₁]
    rw [map_mul, (horizontalDerivation derK).leibniz, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def]
    rfl
  have hL₂ : ∀ x y : F_K, D₂ (x * y) = x • D₂ y + y • D₂ x := fun x y ↦ by
    dsimp only [D₂]
    rw [(horizontalDerivation derK).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      Algebra.smul_def, Algebra.smul_def]
    rfl
  refine congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors A) hL₁ hL₂ fun u ↦ ?_) z
  induction u using TensorProduct.inductionOn with
  | tmul c f =>
    dsimp only [D₁, D₂]
    rw [constExtLeftAlgHom_algebraMap, horizontalDerivation_algebraMap,
      horizontalDerivation_algebraMap, constExtLeftAlgHom_algebraMap]
  | add u₁ u₂ ih₁ ih₂ =>
    dsimp only [D₁, D₂] at ih₁ ih₂ ⊢
    rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]

private theorem addMonoidHom_eq_of_ofPoint {k F G : Type*} [Field k] [Field F] [Algebra k F]
    [AddCommGroup G] {f g : Divisor k F →+ G}
    (h : ∀ Q : Place k F, f (WeilDivisor.ofPoint Q) = g (WeilDivisor.ofPoint Q))
    (D : Divisor k F) : f D = g D := by
  induction D using Finsupp.induction_linear with
  | zero => rw [f.map_zero, g.map_zero]
  | add D₁ D₂ ih₁ ih₂ => rw [f.map_add, g.map_add, ih₁, ih₂]
  | single Q n => rw [WeilDivisor.single_eq_zsmul_ofPoint, f.map_zsmul, g.map_zsmul, h Q]

private theorem coord_weilDifferentialCotrace_eq {K F E : Type*} [Field K] [CharZero K]
    [Field F] [Field E] [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (hF : IsFunctionField K F) (hE : IsFunctionField K E)
    (hexF : IsIntegrallyClosedIn K F) (hexE : IsIntegrallyClosedIn K E)
    {tF : F} {tE : E} (htrF : Transcendental K tF) (htrE : Transcendental K tE)
    [Algebra.IsSeparable K⟮tF⟯ F] [Algebra.IsSeparable K⟮tE⟯ E]
    (ω : ↥(weilDifferentialSpace K F)) :
    let _ : PerfectField K := PerfectField.ofCharZero
    let _ := weilDifferentialSpaceModule hF
    let _ := weilDifferentialSpaceModule hE
    (weilDifferentialBasisOfSeparating hE hexE htrE).coord ()
        (weilDifferentialCotrace K E hF hE ω) =
      algebraMap F E ((weilDifferentialBasisOfSeparating hF hexF htrF).coord () ω) *
        derivativeOfSeparating htrE (algebraMap F E tF) := by
  have _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hF
  let _ := weilDifferentialSpaceModule hE
  dsimp only
  set gF : F := (weilDifferentialBasisOfSeparating hF hexF htrF).coord () ω
  have hω_rep : gF • weilDifferentialOfSeparating hF htrF = ω := by
    have h := (weilDifferentialBasisOfSeparating hF hexF htrF).sum_repr ω
    rw [Fintype.sum_unique, weilDifferentialBasisOfSeparating_apply] at h
    exact h
  have htrF_E : Transcendental K (algebraMap F E tF) :=
    (transcendental_algebraMap_iff (algebraMap F E).injective).mpr htrF
  have _ : Algebra.IsSeparable K⟮algebraMap F E tF⟯ E := by
    have _ : CharZero K⟮algebraMap F E tF⟯ :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    have _ : FiniteDimensional K⟮algebraMap F E tF⟯ E := hE.finiteDimensional_adjoin htrF_E
    exact Algebra.IsSeparable.of_integral _ _
  have hcotr_eq :
      weilDifferentialCotrace K E hF hE ω =
        (algebraMap F E gF * derivativeOfSeparating htrE (algebraMap F E tF)) •
          weilDifferentialOfSeparating hE htrE := by
    rw [← hω_rep, weilDifferentialCotrace_smul,
      weilDifferentialCotrace_weilDifferentialOfSeparating_algebraMap hF hE htrF,
      weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hE hexE htrE htrF_E, smul_smul]
  rw [hcotr_eq, map_smul, smul_eq_mul]
  have hb1 : (weilDifferentialBasisOfSeparating hE hexE htrE).coord ()
      (weilDifferentialOfSeparating hE htrE) = 1 := by
    rw [← weilDifferentialBasisOfSeparating_apply hE hexE htrE (), Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [hb1, mul_one]

private theorem coeff_zero_laurentSeriesExpansion_algebraMap {K F E : Type*} [Field K]
    [Field F] [Field E] [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [FiniteDimensional F E] {Q' : Place K E} (hQ' : Q'.degree = 1)
    {tF : F} {tE : E} (hQ : (Q'.restrict K F).degree = 1)
    (htF : (Q'.restrict K F).ord tF = 1) (htE : Q'.ord tE = 1)
    {g : F} (hg : g ∈ (Q'.restrict K F).integers) :
    (Q'.laurentSeriesExpansion hQ' htE (algebraMap F E g)).coeff 0 =
      ((Q'.restrict K F).laurentSeriesExpansion hQ htF g).coeff 0 := by
  set Q := Q'.restrict K F
  set c : K := (Q.laurentSeriesExpansion hQ htF g).coeff 0
  have hg_sub : Q.valuation (g - algebraMap K F c) < 1 := by
    have hg_exp := Q.laurentSeriesExpansion_coe hQ htF ⟨g, hg⟩
    rw [← Q.valuation_laurentSeriesExpansion hQ htF, map_sub, AlgHom.commutes, hg_exp]
    have hlt_ord : ∀ m : ℤ, m < 1 →
        (HahnSeries.ofPowerSeries ℤ K (Q.powerSeriesExpansion hQ htF ⟨g, hg⟩) -
          algebraMap K (LaurentSeries K) c).coeff m = 0 := fun m hm ↦ by
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with hneg | rfl
      · rw [HahnSeries.coeff_sub,
          (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) m hneg,
          ← mul_one (algebraMap K (LaurentSeries K) c),
          TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_one]
        simp [hneg.ne]
      · rw [HahnSeries.coeff_sub, ← hg_exp, ← mul_one (algebraMap K (LaurentSeries K) c),
          TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_one]
        simp [c]
    by_cases hdiff0 :
        HahnSeries.ofPowerSeries ℤ K (Q.powerSeriesExpansion hQ htF ⟨g, hg⟩) -
          algebraMap K (LaurentSeries K) c = 0
    · rw [hdiff0, map_zero]; exact zero_lt_one
    · rw [LaurentSeries.valuation_eq_exp_neg_order hdiff0]
      have hord_ge : (1 : ℤ) ≤
          (HahnSeries.ofPowerSeries ℤ K (Q.powerSeriesExpansion hQ htF ⟨g, hg⟩) -
            algebraMap K (LaurentSeries K) c).order := by
        by_contra hlt; push Not at hlt
        exact HahnSeries.coeff_order_eq_zero.not.mpr hdiff0 (hlt_ord _ hlt)
      rw [show (1 : ℤᵐ⁰) = WithZero.exp 0 from rfl, WithZero.exp_lt_exp]
      omega
  have hg_sub' : Q'.valuation (algebraMap F E g - algebraMap K E c) < 1 := by
    rw [IsScalarTower.algebraMap_apply K F E, ← map_sub,
      Place.valuation_algebraMap_restrict K F Q']
    exact pow_lt_one₀ zero_le hg_sub (Place.ramificationIdx_pos F Q').ne'
  exact coeff_zero_laurentSeriesExpansion_of_valuation_sub_lt_one hQ' htE hg_sub'

private theorem horizontalDivisorPairing_cotrace_ofPoint {L K F₀ E₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Field E₀]
    [Algebra L K] [Algebra L F₀] [Algebra L E₀] [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    [Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [Algebra.IsSeparable (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    (hF₀ : IsFunctionField L F₀) (hE₀ : IsFunctionField L E₀)
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (derK : Derivation L K K) (ι : F₀ →ₐ[L] E₀)
    (hι_map : ∀ f : F₀,
      algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))
          (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] f)) =
        algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] ι f))
    (xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (aF : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1)
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (Q' : Place K (FractionRing (K ⊗[L] E₀))) :
    horizontalDivisorPairing hE_K derK xE aE htE
        (weilDifferentialCotrace K (FractionRing (K ⊗[L] E₀)) hF_K hE_K ω)
        (WeilDivisor.ofPoint Q') =
      horizontalDivisorPairing hF_K derK xF aF htF ω
        (Divisor.norm (FractionRing (K ⊗[L] F₀)) (WeilDivisor.ofPoint Q')) := by
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  let Q : Place K F_K := Q'.restrict K F_K
  have hrel1 : Place.relativeDegree K F_K Q' = 1 := by
    have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict K F_K Q'
    rw [Module.finrank_self, one_mul,
      Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hE_K,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF_K, mul_one] at h
    exact h.symm
  have hLHS :
      horizontalDivisorPairing hE_K derK xE aE htE
          (weilDifferentialCotrace K E_K hF_K hE_K ω) (WeilDivisor.ofPoint Q') =
        weilDiffLeadingCoeff hE_K isIntegrallyClosedIn_of_isAlgClosed
          (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hE_K) (htE Q')
          (weilDifferentialCotrace K E_K hF_K hE_K ω) * derK (aE Q') :=
    horizontalDivisorPairing_ofPoint hE_K derK xE aE htE
      (weilDifferentialCotrace K E_K hF_K hE_K ω) Q'
  have hRHS :
      horizontalDivisorPairing hF_K derK xF aF htF ω
          (Divisor.norm F_K (WeilDivisor.ofPoint Q')) =
        weilDiffLeadingCoeff hF_K isIntegrallyClosedIn_of_isAlgClosed
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF_K) (htF Q) ω * derK (aF Q) := by
    rw [Divisor.norm_ofPoint, hrel1, Nat.cast_one, one_zsmul]
    exact horizontalDivisorPairing_ofPoint hF_K derK xF aF htF ω Q
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  have _ : PerfectField K := PerfectField.ofCharZero
  let _ := weilDifferentialSpaceModule hF_K
  let _ := weilDifferentialSpaceModule hE_K
  have hQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF_K
  have hQ' : Q'.degree = 1 := Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hE_K
  have _ := (Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF_K (htF Q)).2
  have _ := (Q'.transcendental_and_isSeparable_adjoin_of_ord_eq_one hE_K (htE Q')).2
  have _ := Q'.isSeparable_residueField_of_degree_eq_one hQ'
  let tF : F_K := algebraMap (K ⊗[L] F₀) F_K (1 ⊗ₜ[L] xF Q) - algebraMap K F_K (aF Q)
  let tE : E_K := algebraMap (K ⊗[L] E₀) E_K (1 ⊗ₜ[L] xE Q') - algebraMap K E_K (aE Q')
  let htrF := Q.transcendental_of_ord_ne_zero (f := tF) (by rw [htF Q]; exact one_ne_zero)
  let htrE := Q'.transcendental_of_ord_ne_zero (f := tE) (by rw [htE Q']; exact one_ne_zero)
  let gF : F_K := (weilDifferentialBasisOfSeparating hF_K isIntegrallyClosedIn_of_isAlgClosed
    htrF).coord () ω
  have hcoord_cotr :
      (weilDifferentialBasisOfSeparating hE_K isIntegrallyClosedIn_of_isAlgClosed htrE).coord ()
          (weilDifferentialCotrace K E_K hF_K hE_K ω) =
        algebraMap F_K E_K gF * derivativeOfSeparating htrE (algebraMap F_K E_K tF) :=
    coord_weilDifferentialCotrace_eq hF_K hE_K isIntegrallyClosedIn_of_isAlgClosed
      isIntegrallyClosedIn_of_isAlgClosed htrF htrE ω
  have hgF_int : gF ∈ Q.integers :=
    coord_mem_integers_of_regular hF_K isIntegrallyClosedIn_of_isAlgClosed hQ (htF Q) ω hω_reg
  have hgF_int' : algebraMap F_K E_K gF ∈ Q'.integers := by
    rw [Place.mem_integers_iff, Place.valuation_algebraMap_restrict K F_K Q']
    exact pow_le_one₀ zero_le (Q.mem_integers_iff.mp hgF_int)
  have htF_alg : algebraMap F_K E_K tF =
      algebraMap (K ⊗[L] E₀) E_K (1 ⊗ₜ[L] ι (xF Q)) - algebraMap K E_K (aF Q) := by
    dsimp only [tF]
    rw [map_sub, ← IsScalarTower.algebraMap_apply K F_K E_K, hι_map]
  have htF_lt' : Q'.valuation (algebraMap F_K E_K tF) < 1 := by
    rw [Place.valuation_algebraMap_restrict K F_K Q']
    have htF_ne : tF ≠ 0 := by
      intro h0; have h1 := htF Q; change Q.ord tF = 1 at h1; rw [h0, Place.ord_zero] at h1
      exact zero_ne_one h1
    exact pow_lt_one₀ zero_le
      ((Q.valuation_lt_one_iff_ord_pos htF_ne).mpr (by rw [htF Q]; exact zero_lt_one))
      (Place.ramificationIdx_pos F_K Q').ne'
  have htF_int' : algebraMap F_K E_K tF ∈ Q'.integers := Q'.mem_integers_iff.mpr htF_lt'.le
  have hdtF_int' : derivativeOfSeparating htrE (algebraMap F_K E_K tF) ∈ Q'.integers :=
    Q'.derivativeOfSeparating_mem_integers (htE Q') htrE htF_int'
  have hdtF_der :
      (Q'.laurentSeriesExpansion hQ' (htE Q')
          (derivativeOfSeparating htrE (algebraMap F_K E_K tF))).coeff 0 * derK (aE Q') =
        derK (aF Q) := by
    rw [htF_alg, map_sub, Derivation.map_algebraMap, sub_zero]
    exact coeff_zero_derivativeOfSeparating_mul_derK hE₀ hE_K derK hQ' (htE Q')
      (htF_alg ▸ htF_lt')
  have hgF_val :
      (Q'.laurentSeriesExpansion hQ' (htE Q') (algebraMap F_K E_K gF)).coeff 0 =
        (Q.laurentSeriesExpansion hQ (htF Q) gF).coeff 0 :=
    coeff_zero_laurentSeriesExpansion_algebraMap hQ' hQ (htF Q) (htE Q') hgF_int
  have hcotr_reg := weilDifferentialCotrace_mem_weilDifferentialFiltration_zero hF_K hE_K hω_reg
  rw [weilDiffLeadingCoeff_mul_derK_eq_laurentCoeff_zero hE₀ hE_K
      isIntegrallyClosedIn_of_isAlgClosed
      derK hQ' (htE Q') (weilDifferentialCotrace K E_K hF_K hE_K ω) hcotr_reg,
    weilDiffLeadingCoeff_mul_derK_eq_laurentCoeff_zero hF₀ hF_K
      isIntegrallyClosedIn_of_isAlgClosed
      derK hQ (htF Q) ω hω_reg]
  change (Q'.laurentSeriesExpansion hQ' (htE Q')
      ((weilDifferentialBasisOfSeparating hE_K isIntegrallyClosedIn_of_isAlgClosed htrE).coord ()
        (weilDifferentialCotrace K E_K hF_K hE_K ω))).coeff 0 * derK (aE Q') =
    (Q.laurentSeriesExpansion hQ (htF Q) gF).coeff 0 * derK (aF Q)
  rw [hcoord_cotr, coeff_zero_laurentSeriesExpansion_mul hQ' (htE Q') hgF_int' hdtF_int',
    mul_assoc, hdtF_der, hgF_val]

/-- **Norm–Cotrace Adjointness of `horizontalDivisorPairing`**: along any finite `L`-defined
morphism `ι : F₀ →ₐ[L] E₀` base-changed to an algebraically closed char-`0` field `K`,
`⟨Cotr ω, D'⟩ = ⟨ω, Norm D'⟩` for every regular Weil differential `ω` on `F_K` and every divisor
`D'` on `E_K` (valid at both unramified and ramified places). -/
theorem horizontalDivisorPairing_cotrace_eq_norm {L K F₀ E₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Field E₀]
    [Algebra L K] [Algebra L F₀] [Algebra L E₀] [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    (hF₀ : IsFunctionField L F₀) (hE₀ : IsFunctionField L E₀)
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (derK : Derivation L K K) (ι : F₀ →ₐ[L] E₀) [FiniteDimensional ι.fieldRange E₀]
    (xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (aF : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1)
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (D' : Divisor K (FractionRing (K ⊗[L] E₀))) :
    let _ : Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      (constExtLeftAlgHom K ι).toRingHom.toAlgebra
    have _ : IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι).comp_algebraMap.symm
    have _ : FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      finiteDimensional_constExtLeftAlgHom K ι
    have _ : Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      Algebra.IsIntegral.of_finite _ _
    have _ : Algebra.IsSeparable (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      have _ : CharZero (FractionRing (K ⊗[L] F₀)) :=
        charZero_of_injective_algebraMap (algebraMap K _).injective
      Algebra.IsSeparable.of_integral _ _
    horizontalDivisorPairing hE_K derK xE aE htE
        (weilDifferentialCotrace K (FractionRing (K ⊗[L] E₀)) hF_K hE_K ω) D' =
      horizontalDivisorPairing hF_K derK xF aF htF ω
        (Divisor.norm (FractionRing (K ⊗[L] F₀)) D') := by
  let _ : Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    (constExtLeftAlgHom K ι).toRingHom.toAlgebra
  have _ : IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι).comp_algebraMap.symm
  have _ : FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    finiteDimensional_constExtLeftAlgHom K ι
  have _ : Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsSeparable (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    have _ : CharZero (FractionRing (K ⊗[L] F₀)) :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    Algebra.IsSeparable.of_integral _ _
  exact addMonoidHom_eq_of_ofPoint
    (f := horizontalDivisorPairing hE_K derK xE aE htE
      (weilDifferentialCotrace K (FractionRing (K ⊗[L] E₀)) hF_K hE_K ω))
    (g := (horizontalDivisorPairing hF_K derK xF aF htF ω).comp
      (Divisor.norm (FractionRing (K ⊗[L] F₀))))
    (fun Q' ↦ horizontalDivisorPairing_cotrace_ofPoint hF₀ hE₀ hF_K hE_K derK ι
      (fun f ↦ constExtLeftAlgHom_algebraMap K ι 1 f) xF aF htF xE aE htE ω hω_reg Q') D'

/-- **Local Component Fiber-Sum Formula for `weilDifferentialTrace`**: for any finite extension
`F' / F` of function fields over `k`, `(Tr_{F'/F} ω')_Q(u) = ∑_{Q' ∣ Q} ω'_{Q'}(algebraMap u)`. -/
theorem repartitionDualComponent_weilDifferentialTrace {k F F' : Type*} [Field k] [Field F]
    [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] (ω' : ↥(weilDifferentialSpace k F')) (Q : Place k F) (u : F) :
    repartitionDualComponent
        (weilDifferentialTrace (k := k) (F := F) (F' := F') ω' : Module.Dual k _) Q u =
      ∑ Q' ∈ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F Q).toFinset,
        repartitionDualComponent (ω' : Module.Dual k _) Q' (algebraMap F F' u) := by
  classical
  set s := (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F Q).toFinset
  have hpull :
      repartitionPullback (k := k) (F := F) (F' := F') (singleRepartition Q u) =
        ∑ Q' ∈ s, singleRepartition Q' (algebraMap F F' u) := by
    apply Subtype.ext; funext P'
    rw [repartitionPullback_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rcases eq_or_ne (P'.restrict k F) Q with h | h
    · have hmem : P' ∈ s := (Set.Finite.mem_toFinset _).mpr h
      rw [h, singleRepartition_self,
        Finset.sum_eq_single_of_mem P' hmem fun Q' _ hne ↦ singleRepartition_of_ne hne.symm _,
        singleRepartition_self]
    · rw [singleRepartition_of_ne h, map_zero]
      symm
      refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
      have hQ'eq : Q'.restrict k F = Q := (Set.Finite.mem_toFinset _).mp hQ'
      exact singleRepartition_of_ne (fun heq ↦ h (by rw [heq, hQ'eq])) _
  rw [repartitionDualComponent_apply, coe_weilDifferentialTrace_apply, hpull, map_sum]
  simp only [repartitionDualComponent_apply]

private theorem trace_ofPoint_fiber_sum {L K F₀ E₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Field E₀]
    [Algebra L K] [Algebra L F₀] [Algebra L E₀] [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    [Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    (hE₀ : IsFunctionField L E₀) (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (derK : Derivation L K K)
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1)
    (ω' : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] E₀))))
    (hω'_reg : (ω' : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] E₀))))
    (Q : Place K (FractionRing (K ⊗[L] F₀)))
    (uQ : (FractionRing (K ⊗[L] F₀))ˣ) (huQ : Q.ord (uQ : FractionRing (K ⊗[L] F₀)) = 1) :
    ∑ Q' ∈ (Place.finite_setOf_restrict_eq (k' := K) (F' := FractionRing (K ⊗[L] E₀))
        K (FractionRing (K ⊗[L] F₀)) Q).toFinset,
        repartitionDualComponent (ω' : Module.Dual K _) Q'
          (horizontalDerivation derK
              ((Units.map (algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :
                FractionRing (K ⊗[L] F₀) →* FractionRing (K ⊗[L] E₀)) uQ :
                FractionRing (K ⊗[L] E₀))) *
            (↑(Units.map (algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :
              FractionRing (K ⊗[L] F₀) →* FractionRing (K ⊗[L] E₀)) uQ)⁻¹ :
              FractionRing (K ⊗[L] E₀))) =
      - horizontalDivisorPairing hE_K derK xE aE htE ω'
          (Divisor.conorm K (FractionRing (K ⊗[L] E₀)) (WeilDivisor.ofPoint Q)) := by
  classical
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  let uQ' : E_Kˣ := Units.map (algebraMap F_K E_K : F_K →* E_K) uQ
  rw [Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (by ext Q'; simp) fun Q' hQ' ↦ ?_
  have hQ'eq : Q'.restrict K F_K = Q := (Set.Finite.mem_toFinset _).mp hQ'
  have hloc := repartitionDualComponent_horizontal_dlog_eq hE₀ hE_K
    isIntegrallyClosedIn_of_isAlgClosed derK
    (Q'.degree_eq_one_of_isAlgClosed_of_isFunctionField hE_K) (htE Q') ω' hω'_reg uQ'
  have hord' : Q'.ord (uQ' : E_K) = (Place.ramificationIdx F_K Q' : ℤ) := by
    change Q'.ord (algebraMap F_K E_K (uQ : F_K)) = _
    rw [Place.ord_algebraMap_restrict K F_K Q' (uQ : F_K), hQ'eq, huQ, mul_one]
  rw [Divisor.coeff_principal, hord', Int.cast_natCast] at hloc
  rw [hloc, map_zsmul, horizontalDivisorPairing_ofPoint hE_K derK xE aE htE ω' Q',
    zsmul_eq_mul, Int.cast_natCast]
  ring

private theorem horizontalDivisorPairing_trace_ofPoint_aux {L K F₀ E₀ : Type*} [Field L]
    [CharZero L] [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Field E₀]
    [Algebra L K] [Algebra L F₀] [Algebra L E₀] [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    [Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    [Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))]
    (hF₀ : IsFunctionField L F₀) (hE₀ : IsFunctionField L E₀)
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (derK : Derivation L K K)
    (hι_der : ∀ z : FractionRing (K ⊗[L] F₀),
      horizontalDerivation derK
          (algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) z) =
        algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))
          (horizontalDerivation derK z))
    (xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (aF : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1)
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1)
    (ω' : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] E₀))))
    (hω'_reg : (ω' : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] E₀))))
    (ω_tr : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (htr_reg : (ω_tr : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (Q : Place K (FractionRing (K ⊗[L] F₀)))
    (hfib_all : ∀ u : FractionRing (K ⊗[L] F₀),
      repartitionDualComponent (ω_tr : Module.Dual K _) Q u =
        ∑ Q' ∈ (Place.finite_setOf_restrict_eq (k' := K) (F' := FractionRing (K ⊗[L] E₀))
            K (FractionRing (K ⊗[L] F₀)) Q).toFinset,
          repartitionDualComponent (ω' : Module.Dual K _) Q'
            (algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) u)) :
    horizontalDivisorPairing hF_K derK xF aF htF ω_tr (WeilDivisor.ofPoint Q) =
      horizontalDivisorPairing hE_K derK xE aE htE ω'
        (Divisor.conorm K (FractionRing (K ⊗[L] E₀)) (WeilDivisor.ofPoint Q)) := by
  let tQ : FractionRing (K ⊗[L] F₀) :=
    algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)
  have htQ_ne : tQ ≠ 0 := by
    intro h0; have h1 := htF Q; change Q.ord tQ = 1 at h1; rw [h0, Place.ord_zero] at h1
    exact zero_ne_one h1
  let uQ : (FractionRing (K ⊗[L] F₀))ˣ := Units.mk0 tQ htQ_ne
  let uQ' : (FractionRing (K ⊗[L] E₀))ˣ :=
    Units.map (algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :
      FractionRing (K ⊗[L] F₀) →* FractionRing (K ⊗[L] E₀)) uQ
  have huQ_ord : Q.ord (uQ : FractionRing (K ⊗[L] F₀)) = 1 := by
    rw [Units.val_mk0]; exact htF Q
  have hL := repartitionDualComponent_horizontal_dlog_eq hF₀ hF_K
    isIntegrallyClosedIn_of_isAlgClosed derK
    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF_K) (htF Q) ω_tr htr_reg uQ
  rw [Divisor.coeff_principal, huQ_ord, Int.cast_one, neg_mul, one_mul, neg_mul] at hL
  have hfib := hfib_all (horizontalDerivation derK (uQ : FractionRing (K ⊗[L] F₀)) * (↑uQ⁻¹ : _))
  have hmap_dlog :
      algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀))
          (horizontalDerivation derK (uQ : FractionRing (K ⊗[L] F₀)) * (↑uQ⁻¹ : _)) =
        horizontalDerivation derK (uQ' : FractionRing (K ⊗[L] E₀)) * (↑uQ'⁻¹ : _) := by
    rw [map_mul, ← hι_der (uQ : FractionRing (K ⊗[L] F₀)), Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, map_inv₀]
    have hval : (uQ' : FractionRing (K ⊗[L] E₀)) =
        algebraMap (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) (uQ : _) :=
      Units.coe_map _ uQ
    rw [hval]
  have hR := trace_ofPoint_fiber_sum hE₀ hE_K derK xE aE htE ω' hω'_reg Q uQ huQ_ord
  have heq : -(weilDiffLeadingCoeff hF_K isIntegrallyClosedIn_of_isAlgClosed
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF_K) (htF Q) ω_tr * derK (aF Q)) =
    - horizontalDivisorPairing hE_K derK xE aE htE ω'
        (Divisor.conorm K (FractionRing (K ⊗[L] E₀)) (WeilDivisor.ofPoint Q)) := by
    rw [← hL, hfib]
    refine (Finset.sum_congr rfl fun Q' _ ↦ ?_).trans hR
    rw [hmap_dlog]
  exact (horizontalDivisorPairing_ofPoint hF_K derK xF aF htF ω_tr Q).trans (neg_injective heq)

/-- **Conorm–Trace Adjointness of `horizontalDivisorPairing`**: along any finite `L`-defined
morphism `ι : F₀ →ₐ[L] E₀` base-changed to an algebraically closed char-`0` field `K`,
`⟨Tr ω', D⟩ = ⟨ω', Conorm D⟩` for every regular Weil differential `ω'` on `E_K` and every divisor
`D` on `F_K` (valid at both unramified and ramified places). -/
theorem horizontalDivisorPairing_trace_eq_conorm {L K F₀ E₀ : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Field E₀]
    [Algebra L K] [Algebra L F₀] [Algebra L E₀] [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    (hF₀ : IsFunctionField L F₀) (hE₀ : IsFunctionField L E₀)
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (derK : Derivation L K K) (ι : F₀ →ₐ[L] E₀) [FiniteDimensional ι.fieldRange E₀]
    (xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (aF : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1)
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1)
    (ω' : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] E₀))))
    (hω'_reg : (ω' : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] E₀))))
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    let _ : Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      (constExtLeftAlgHom K ι).toRingHom.toAlgebra
    have _ : IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι).comp_algebraMap.symm
    have _ : FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      finiteDimensional_constExtLeftAlgHom K ι
    have _ : Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
      Algebra.IsIntegral.of_finite _ _
    horizontalDivisorPairing hF_K derK xF aF htF
        (weilDifferentialTrace (k := K) (F := FractionRing (K ⊗[L] F₀))
          (F' := FractionRing (K ⊗[L] E₀)) ω') D =
      horizontalDivisorPairing hE_K derK xE aE htE ω'
        (Divisor.conorm K (FractionRing (K ⊗[L] E₀)) D) := by
  let _ : Algebra (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    (constExtLeftAlgHom K ι).toRingHom.toAlgebra
  have _ : IsScalarTower K (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι).comp_algebraMap.symm
  have _ : FiniteDimensional (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    finiteDimensional_constExtLeftAlgHom K ι
  have _ : Algebra.IsIntegral (FractionRing (K ⊗[L] F₀)) (FractionRing (K ⊗[L] E₀)) :=
    Algebra.IsIntegral.of_finite _ _
  exact addMonoidHom_eq_of_ofPoint
    (f := horizontalDivisorPairing hF_K derK xF aF htF
      (weilDifferentialTrace (k := K) (F := FractionRing (K ⊗[L] F₀))
        (F' := FractionRing (K ⊗[L] E₀)) ω'))
    (g := (horizontalDivisorPairing hE_K derK xE aE htE ω').comp
      (Divisor.conorm K (FractionRing (K ⊗[L] E₀))))
    (fun Q ↦ horizontalDivisorPairing_trace_ofPoint_aux hF₀ hE₀ hF_K hE_K derK
      (fun z ↦ horizontalDerivation_constExtLeftAlgHom derK ι z) xF aF htF xE aE htE ω' hω'_reg
      (weilDifferentialTrace (k := K) (F := FractionRing (K ⊗[L] F₀))
        (F' := FractionRing (K ⊗[L] E₀)) ω')
      (weilDifferentialTrace_mem_weilDifferentialFiltration_zero hω'_reg) Q
      (fun u ↦ repartitionDualComponent_weilDifferentialTrace ω' Q u)) D

/-- Divisor action `Norm_{ι₂} ∘ Conorm_{ι₁}` of a finite `L`-defined algebraic correspondence
span `(E₀, ι₁, ι₂)` on `Divisor K (FractionRing (K ⊗[L] F₀))`. -/
noncomputable def spanDivisor {L F₀ E₀ : Type*} (K : Type*) [Field L] [Field K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    (ι₁ ι₂ : F₀ →ₐ[L] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀] :
    Divisor K (FractionRing (K ⊗[L] F₀)) →+ Divisor K (FractionRing (K ⊗[L] F₀)) :=
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  let c₁ : Divisor K F_K →+ Divisor K E_K :=
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₁).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₁).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₁
    let _ : Algebra.IsIntegral F_K E_K := Algebra.IsIntegral.of_finite F_K E_K
    Divisor.conorm K E_K
  let n₂ : Divisor K E_K →+ Divisor K F_K :=
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₂).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₂).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₂
    let _ : Algebra.IsIntegral F_K E_K := Algebra.IsIntegral.of_finite F_K E_K
    Divisor.norm F_K
  n₂.comp c₁

/-- Differential pullback `Tr_{ι₁} ∘ Cotr_{ι₂}` of a finite `L`-defined algebraic correspondence
span `(E₀, ι₁, ι₂)` on `weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))`. -/
noncomputable def spanDiffPullback {L F₀ E₀ : Type*} (K : Type*) [Field L] [Field K] [CharZero K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (ι₁ ι₂ : F₀ →ₐ[L] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀] :
    Module.End K ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))) :=
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  let tr₁ : ↥(weilDifferentialSpace K E_K) →ₗ[K] ↥(weilDifferentialSpace K F_K) :=
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₁).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₁).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₁
    weilDifferentialTrace (k := K) (F := F_K) (F' := E_K)
  let cotr₂ : ↥(weilDifferentialSpace K F_K) →ₗ[K] ↥(weilDifferentialSpace K E_K) :=
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₂).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₂).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₂
    let _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
    let _ : Algebra.IsSeparable F_K E_K := Algebra.IsSeparable.of_integral F_K E_K
    weilDifferentialCotrace K E_K hF_K hE_K
  tr₁.comp cotr₂

/-- `spanDiffPullback` preserves everywhere-regular Weil differentials. -/
theorem spanDiffPullback_mem_regular {L F₀ E₀ : Type*} (K : Type*) [Field L] [Field K] [CharZero K]
    [Field F₀] [Field E₀] [Algebra L K] [Algebra L F₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (ι₁ ι₂ : F₀ →ₐ[L] E₀) [FiniteDimensional ι₁.fieldRange E₀]
    [FiniteDimensional ι₂.fieldRange E₀]
    {ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))}
    (hω : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀)))) :
    (spanDiffPullback K hF_K hE_K ι₁ ι₂ ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))) := by
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  have hcotr :
      (let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₂).toRingHom.toAlgebra
       let _ : IsScalarTower K F_K E_K :=
         IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₂).comp_algebraMap.symm
       let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₂
       let _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
       let _ : Algebra.IsSeparable F_K E_K := Algebra.IsSeparable.of_integral F_K E_K
       (weilDifferentialCotrace K E_K hF_K hE_K ω : Module.Dual K _)) ∈
        weilDifferentialFiltration (0 : Divisor K E_K) := by
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₂).toRingHom.toAlgebra
    have _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₂).comp_algebraMap.symm
    have _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₂
    have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
    have _ : Algebra.IsSeparable F_K E_K := Algebra.IsSeparable.of_integral F_K E_K
    exact weilDifferentialCotrace_mem_weilDifferentialFiltration_zero hF_K hE_K hω
  let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₁).toRingHom.toAlgebra
  have _ : IsScalarTower K F_K E_K :=
    IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₁).comp_algebraMap.symm
  have _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₁
  exact weilDifferentialTrace_mem_weilDifferentialFiltration_zero (k := K) (F := F_K) (F' := E_K)
    hcotr

/-- **Correspondence-Span Adjointness of `horizontalDivisorPairing`**: for every regular Weil
differential `ω` and every finite `L`-defined algebraic correspondence span `(E₀, ι₁, ι₂)`,
`⟨ω, spanDivisor D⟩ = ⟨spanDiffPullback ω, D⟩`. -/
theorem horizontalDivisorPairing_spanDivisor_eq_spanDiffPullback {L K F₀ E₀ : Type*} [Field L]
    [CharZero L] [Field K] [CharZero K] [IsAlgClosed K] [Field F₀] [Field E₀]
    [Algebra L K] [Algebra L F₀] [Algebra L E₀] [IsDomain (K ⊗[L] F₀)] [IsDomain (K ⊗[L] E₀)]
    (hF₀ : IsFunctionField L F₀) (hE₀ : IsFunctionField L E₀)
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (derK : Derivation L K K) (ι₁ ι₂ : F₀ →ₐ[L] E₀)
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    (xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (aF : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1)
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hF_K derK xF aF htF ω (spanDivisor K ι₁ ι₂ D) =
      horizontalDivisorPairing hF_K derK xF aF htF (spanDiffPullback K hF_K hE_K ι₁ ι₂ ω) D := by
  let F_K := FractionRing (K ⊗[L] F₀)
  let E_K := FractionRing (K ⊗[L] E₀)
  let ω' : ↥(weilDifferentialSpace K E_K) :=
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₂).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₂).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₂
    let _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
    let _ : Algebra.IsSeparable F_K E_K := Algebra.IsSeparable.of_integral F_K E_K
    weilDifferentialCotrace K E_K hF_K hE_K ω
  have hω'_reg : (ω' : Module.Dual K _) ∈ weilDifferentialFiltration (0 : Divisor K E_K) := by
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₂).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₂).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₂
    let _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
    let _ : Algebra.IsSeparable F_K E_K := Algebra.IsSeparable.of_integral F_K E_K
    exact weilDifferentialCotrace_mem_weilDifferentialFiltration_zero hF_K hE_K hω_reg
  let D' : Divisor K E_K :=
    let _ : Algebra F_K E_K := (constExtLeftAlgHom K ι₁).toRingHom.toAlgebra
    let _ : IsScalarTower K F_K E_K :=
      IsScalarTower.of_algebraMap_eq' (constExtLeftAlgHom K ι₁).comp_algebraMap.symm
    let _ : FiniteDimensional F_K E_K := finiteDimensional_constExtLeftAlgHom K ι₁
    let _ : Algebra.IsIntegral F_K E_K := Algebra.IsIntegral.of_finite F_K E_K
    Divisor.conorm K E_K D
  have h1 := horizontalDivisorPairing_cotrace_eq_norm hF₀ hE₀ hF_K hE_K derK ι₂ xF aF htF
    xE aE htE ω hω_reg D'
  have h2 := horizontalDivisorPairing_trace_eq_conorm hF₀ hE₀ hF_K hE_K derK ι₁ xF aF htF
    xE aE htE ω' hω'_reg D
  exact h1.symm.trans h2.symm

/-- Predicate asserting that a divisor endomorphism `T_div` and a regular-preserving Weil
differential endomorphism `T_diff` form an adjoint pair for `horizontalDivisorPairing`. -/
structure HorizontalPairingAdjoint {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K]
    [IsAlgClosed K] [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀))) (derK : Derivation L K K)
    (xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (aF : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1) where
  /-- Action on divisors `Divisor K F_K →+ Divisor K F_K`. -/
  divEnd : AddMonoid.End (Divisor K (FractionRing (K ⊗[L] F₀)))
  /-- Action on Weil differentials `Ω_{F_K} →ₗ[K] Ω_{F_K}`. -/
  diffEnd : Module.End K ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))
  /-- Regularity preservation on everywhere-regular Weil differentials. -/
  diffEnd_regular : ∀ ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))),
    (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))) →
    (diffEnd ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀)))
  /-- Adjointness for `horizontalDivisorPairing` on regular differentials. -/
  adjoint : ∀ (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))),
    (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))) →
    ∀ D : Divisor K (FractionRing (K ⊗[L] F₀)),
      horizontalDivisorPairing hF_K derK xF aF htF ω (divEnd D) =
        horizontalDivisorPairing hF_K derK xF aF htF (diffEnd ω) D

namespace HorizontalPairingAdjoint

variable {L K F₀ : Type*} [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
  [Field F₀] [Algebra L K] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
  {hF₀ : IsFunctionField L F₀}
  {hF_K : IsFunctionField K (FractionRing (K ⊗[L] F₀))} {derK : Derivation L K K}
  {xF : Place K (FractionRing (K ⊗[L] F₀)) → F₀}
  {aF : Place K (FractionRing (K ⊗[L] F₀)) → K}
  {htF : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
    Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] xF Q) - algebraMap K _ (aF Q)) = 1}

/-- Zero adjoint pair. -/
noncomputable def zero : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := 0; diffEnd := 0; diffEnd_regular _ _ := Submodule.zero_mem _
  adjoint _ _ D := by simp [horizontalDivisorPairing_zero_diff hF₀]

/-- Identity adjoint pair. -/
noncomputable def one : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := 1; diffEnd := 1; diffEnd_regular _ hω := hω; adjoint _ _ _ := rfl

/-- Sum of two adjoint pairs. -/
noncomputable def add (T₁ T₂ : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF) :
    HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := T₁.divEnd + T₂.divEnd; diffEnd := T₁.diffEnd + T₂.diffEnd
  diffEnd_regular ω hω := Submodule.add_mem _ (T₁.diffEnd_regular ω hω) (T₂.diffEnd_regular ω hω)
  adjoint ω hω D := by
    change horizontalDivisorPairing hF_K derK xF aF htF ω (T₁.divEnd D + T₂.divEnd D) =
      horizontalDivisorPairing hF_K derK xF aF htF (T₁.diffEnd ω + T₂.diffEnd ω) D
    rw [map_add, horizontalDivisorPairing_add_diff hF₀ _ _ _ _ _ (T₁.diffEnd_regular ω hω)
      (T₂.diffEnd_regular ω hω), T₁.adjoint ω hω D, T₂.adjoint ω hω D]

/-- Negation of an adjoint pair. -/
noncomputable def neg (T : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF) :
    HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := -T.divEnd; diffEnd := (-1 : K) • T.diffEnd
  diffEnd_regular ω hω := by
    have hmem := Submodule.smul_mem _ (-1 : K) (T.diffEnd_regular ω hω)
    exact hmem
  adjoint ω hω D := by
    change horizontalDivisorPairing hF_K derK xF aF htF ω (-T.divEnd D) =
      horizontalDivisorPairing hF_K derK xF aF htF ((-1 : K) • T.diffEnd ω) D
    rw [map_neg, horizontalDivisorPairing_smul_diff hF₀ hF_K derK xF aF htF (-1 : K)
      (T.diffEnd_regular ω hω), neg_one_mul, T.adjoint ω hω D]

/-- Composition of two adjoint pairs (note opposite order on differential pullbacks). -/
noncomputable def comp (T₁ T₂ : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF) :
    HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := T₁.divEnd.comp T₂.divEnd; diffEnd := T₂.diffEnd.comp T₁.diffEnd
  diffEnd_regular ω hω := T₂.diffEnd_regular _ (T₁.diffEnd_regular ω hω)
  adjoint ω hω D := by
    change horizontalDivisorPairing hF_K derK xF aF htF ω (T₁.divEnd (T₂.divEnd D)) =
      horizontalDivisorPairing hF_K derK xF aF htF (T₂.diffEnd (T₁.diffEnd ω)) D
    rw [T₁.adjoint ω hω (T₂.divEnd D), T₂.adjoint (T₁.diffEnd ω) (T₁.diffEnd_regular ω hω) D]

/-- Integer scaling of an adjoint pair. -/
noncomputable def zsmul (n : ℤ) (T : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF) :
    HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := n • T.divEnd; diffEnd := (n : K) • T.diffEnd
  diffEnd_regular ω hω := by
    have hmem := Submodule.smul_mem _ (n : K) (T.diffEnd_regular ω hω)
    exact hmem
  adjoint ω hω D := by
    change horizontalDivisorPairing hF_K derK xF aF htF ω (n • T.divEnd D) =
      horizontalDivisorPairing hF_K derK xF aF htF ((n : K) • T.diffEnd ω) D
    rw [map_zsmul, zsmul_eq_mul,
      horizontalDivisorPairing_smul_diff hF₀ hF_K derK xF aF htF (n : K)
        (T.diffEnd_regular ω hω) D,
      T.adjoint ω hω D]

/-- Every `L`-defined algebraic correspondence span `(E₀, ι₁, ι₂)` yields a
`HorizontalPairingAdjoint`. -/
noncomputable def ofSpan {E₀ : Type*} [Field E₀] [Algebra L E₀]
    [IsDomain (K ⊗[L] E₀)] (hE₀ : IsFunctionField L E₀)
    (hE_K : IsFunctionField K (FractionRing (K ⊗[L] E₀)))
    (ι₁ ι₂ : F₀ →ₐ[L] E₀) [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    (xE : Place K (FractionRing (K ⊗[L] E₀)) → E₀)
    (aE : Place K (FractionRing (K ⊗[L] E₀)) → K)
    (htE : ∀ Q' : Place K (FractionRing (K ⊗[L] E₀)),
      Q'.ord (algebraMap (K ⊗[L] E₀) _ (1 ⊗ₜ[L] xE Q') - algebraMap K _ (aE Q')) = 1) :
    HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF where
  divEnd := spanDivisor K ι₁ ι₂
  diffEnd := spanDiffPullback K hF_K hE_K ι₁ ι₂
  diffEnd_regular _ hω := spanDiffPullback_mem_regular K hF_K hE_K ι₁ ι₂ hω
  adjoint ω hω D :=
    horizontalDivisorPairing_spanDivisor_eq_spanDiffPullback hF₀ hE₀ hF_K hE_K derK ι₁ ι₂
      xF aF htF xE aE htE ω hω D

/-- If an adjoint correspondence `T` acts on a regular Weil differential `ω` with integer
eigenvalue `N₁`, then `⟨ω, T(D)⟩ = N₁ · ⟨ω, D⟩` for every divisor `D`. -/
theorem pairing_eigen (T : HorizontalPairingAdjoint hF₀ hF_K derK xF aF htF)
    {ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀)))}
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    {N₁ : ℕ} (heig : T.diffEnd ω = (N₁ : K) • ω)
    (D : Divisor K (FractionRing (K ⊗[L] F₀))) :
    horizontalDivisorPairing hF_K derK xF aF htF ω (T.divEnd D) =
      (N₁ : K) * horizontalDivisorPairing hF_K derK xF aF htF ω D := by
  rw [T.adjoint ω hω_reg D, heig,
    horizontalDivisorPairing_smul_diff hF₀ _ _ _ _ _ (N₁ : K) hω_reg]

end HorizontalPairingAdjoint

end SpanAdjointness

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
