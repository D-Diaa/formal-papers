/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.NumberTheory.HilbertSymbol.TameSymbol
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.BeilinsonRegulatorPairing
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CuspLogRegulator
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.IntegralSiegelUnit
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
public import TauCeti.RingTheory.HahnSeries.Map

import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceFieldDescent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Asymptotics
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-!
# Kato Steinberg Cup Elements on Modular Curves `X(M, N)`

This module constructs Kato's modular-curve Steinberg cup elements
`PaperLib.NumberTheory.ModularForms.katoSiegelCup` in `K₂(ℂ(X(M, N)))` from the horizontal and
vertical smoothed Siegel units on `X(M, N)`, defines the canonical arbitrary-cusp leading
coefficient norm formulas `siegelCuspLeadingNorm` and `smoothedSiegelCuspLeadingNorm`, and
establishes periodicity, level-change pullback functoriality, arbitrary-cusp Laurent leading
coefficient norms, tame-symbol and cusp log-regulator formulas, and Beilinson regulator pairing
linearity and pullback properties.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.katoSiegelCup`: Kato's Steinberg cup element
  `{ {}_c g_{(a₀/M, 0)}, {}_d g_{(0, a₁/N)} } ∈ K₂(ℂ(X(M, N)))`.
* `PaperLib.NumberTheory.ModularForms.siegelCuspLeadingNorm`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelCuspLeadingNorm`: canonical leading-coefficient
  norm formulas at arbitrary cusps `γ • ∞`.

## Main results

* `PaperLib.NumberTheory.ModularForms.katoSiegelCup_add_mul_left`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_add_mul_right`: periodicity modulo `M` and `N`.
* `PaperLib.NumberTheory.ModularForms.katoSiegelCup_comap`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_comap_of_eq_left`,
  `PaperLib.NumberTheory.ModularForms.katoSiegelCup_comap_of_eq_right`: pullback functoriality
  under level inclusions `M₁ ∣ M₂`, `N₁ ∣ N₂`.
* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_katoSiegelCup`: exact evaluation of
  `cuspLogRegulator` on `katoSiegelCup` via `smoothedSiegelLaurentSeries`.
* `PaperLib.NumberTheory.ModularForms.siegelCuspLeadingNorm_pos`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelCuspLeadingNorm_pos`,
  `PaperLib.NumberTheory.ModularForms.tendsto_norm_smoothedSiegelFunction_div_rpow`,
  `PaperLib.NumberTheory.ModularForms.norm_leadingCoeff_laurentQExpansion_smoothedSiegelUnit`:
  positivity, cusp asymptotics, and arbitrary-cusp Laurent leading-coefficient norm formulas.
* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_smoothedSiegelUnit_of_scaling`,
  `PaperLib.NumberTheory.ModularForms.log_norm_tameSymbol_smoothedSiegelUnit_of_scaling`,
  `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_smoothedSiegelUnit_of_scaling_explicit`,
  `PaperLib.NumberTheory.ModularForms.log_norm_tameSymbol_smoothedSiegelUnit_of_scaling_explicit`:
  arbitrary-cusp log-regulator and `TauCeti.tameSymbol` formulas for smoothed Siegel units.
* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_katoSiegelCup_of_scaling`,
  `PaperLib.NumberTheory.ModularForms.log_norm_tameSymbol_katoSiegelCup_of_scaling`,
  `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_katoSiegelCup_infty_eval`:
  arbitrary-cusp and `∞`-cusp closed-form evaluations on `katoSiegelCup`.
* `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_katoSiegelCup_add_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_katoSiegelCup_smul_right`,
  `PaperLib.NumberTheory.ModularForms.beilinsonRegulatorPairing_katoSiegelCup_comap`:
  `ℂ`-linearity and pullback scaling of the Beilinson regulator pairing on Kato's Siegel units.

## References

* [A. A. Beilinson, *Higher regulators and values of L-functions*][beilinson1985] (1985),
  J. Soviet Math. 30, 2036--2070.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public section

noncomputable section

open Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.CongruenceSubgroup
open scoped MatrixGroups ModularForm Real Manifold Pointwise

namespace PaperLib.NumberTheory.ModularForms

/-! ### Kato Steinberg Cup Elements on `X(M, N)` -/

/-- Kato's Steinberg cup element
`{ {}_c g_{(a₀/M, 0)}, {}_d g_{(0, a₁/N)} } ∈ K₂(ℂ(X(M, N)))`
on the compactified modular curve `X(M, N)`. -/
def katoSiegelCup (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    MilnorKTheory.MilnorKGroup
      (MeromorphicFunction ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient) 2 :=
  MilnorKTheory.symbol₂
    (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
    (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁)

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.katoSiegelCup`. -/
theorem katoSiegelCup_def (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁ =
      MilnorKTheory.symbol₂
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁) := by
  rw [katoSiegelCup]

/-- Adding a multiple of `M` preserves non-divisibility by `M`. -/
theorem not_dvd_add_mul_self {M : ℕ} {a k : ℤ} (ha : ¬ (M : ℤ) ∣ a) :
    ¬ (M : ℤ) ∣ a + k * M := fun ⟨t, ht⟩ ↦ ha ⟨t - k, by linear_combination ht⟩

/-- Left periodicity modulo `M` for `katoSiegelCup`. -/
theorem katoSiegelCup_add_mul_left (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ k : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    katoSiegelCup M N hc6 hd6 (a₀ + k * M) a₁
        (not_dvd_add_mul_self ha₀)
        (fun h ↦ not_dvd_add_mul_self (M := M) (k := c * k) hca₀ (by convert h using 1; ring))
        ha₁ hca₁ =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁ := by
  rw [katoSiegelCup_def, katoSiegelCup_def, gammaMNUnitLeft_add_mul M N hc6 a₀ k ha₀ hca₀]

/-- Right periodicity modulo `N` for `katoSiegelCup`. -/
theorem katoSiegelCup_add_mul_right (M N : ℕ) [NeZero M] [NeZero N] {c d : ℤ}
    (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ k : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    katoSiegelCup M N hc6 hd6 a₀ (a₁ + k * N) ha₀ hca₀
        (not_dvd_add_mul_self ha₁)
        (fun h ↦ not_dvd_add_mul_self (M := N) (k := d * k) hca₁ (by convert h using 1; ring)) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁ := by
  rw [katoSiegelCup_def, katoSiegelCup_def, gammaMNUnitRight_add_mul M N hd6 a₁ k ha₁ hca₁]

/-- Scaling a non-multiple of `M₁` by `M₂ / M₁` yields a non-multiple of `M₂` whenever
`M₁ ∣ M₂`. -/
theorem not_dvd_mul_div_of_dvd {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hM : M₁ ∣ M₂)
    {a : ℤ} (ha : ¬ (M₁ : ℤ) ∣ a) :
    ¬ (M₂ : ℤ) ∣ a * ((M₂ / M₁ : ℕ) : ℤ) := by
  intro ⟨t, ht⟩
  have hM2 : (M₂ : ℤ) = (M₁ : ℤ) * ((M₂ / M₁ : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hM).symm
  have hkpos : (0 : ℤ) < ((M₂ / M₁ : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M₂)) hM)
      (Nat.pos_of_ne_zero (NeZero.ne M₁))
  rw [hM2] at ht
  exact ha ⟨t, mul_right_cancel₀ hkpos.ne' (by linear_combination ht)⟩

/-- Pullback of `katoSiegelCup` along `gammaMNComap hM hN` (`M₁ ∣ M₂`, `N₁ ∣ N₂`) scales the
integral representatives by `M₂ / M₁` and `N₂ / N₁`. -/
theorem katoSiegelCup_comap {M₁ M₂ N₁ N₂ : ℕ} [NeZero M₁] [NeZero N₁] [NeZero M₂] [NeZero N₂]
    (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M₁ : ℤ) ∣ a₀) (hca₀ : ¬ (M₁ : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N₁ : ℤ) ∣ a₁) (hca₁ : ¬ (N₁ : ℤ) ∣ d * a₁) :
    MilnorKTheory.MilnorKGroup.map 2 (gammaMNComap hM hN).toRingHom
        (katoSiegelCup M₁ N₁ hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁) =
      katoSiegelCup M₂ N₂ hc6 hd6 (a₀ * ((M₂ / M₁ : ℕ) : ℤ)) (a₁ * ((N₂ / N₁ : ℕ) : ℤ))
        (not_dvd_mul_div_of_dvd hM ha₀)
        (fun h ↦ not_dvd_mul_div_of_dvd hM hca₀ (by convert h using 1; ring))
        (not_dvd_mul_div_of_dvd hN ha₁)
        (fun h ↦ not_dvd_mul_div_of_dvd hN hca₁ (by convert h using 1; ring)) := by
  have hM1R : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  have hM2R : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  have hN1R : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
  have hN2R : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
  have hM2ℤ : (M₂ : ℤ) = (M₁ : ℤ) * ((M₂ / M₁ : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hM).symm
  have hN2ℤ : (N₂ : ℤ) = (N₁ : ℤ) * ((N₂ / N₁ : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hN).symm
  rw [katoSiegelCup_def, katoSiegelCup_def, MilnorKTheory.MilnorKGroup.map_symbol₂]
  simp only [AlgHom.toRingHom_eq_coe]
  congr 1
  · apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    change (gammaMNComap hM hN (gammaMNUnitLeft M₁ N₁ hc6 a₀ ha₀ hca₀).val)
        (ofQuotient (Quotient.mk _ τ)) =
      (gammaMNUnitLeft M₂ N₂ hc6 (a₀ * ((M₂ / M₁ : ℕ) : ℤ))
        (not_dvd_mul_div_of_dvd hM ha₀)
        (fun h ↦ not_dvd_mul_div_of_dvd hM hca₀ (by convert h using 1; ring))).val
        (ofQuotient (Quotient.mk _ τ))
    rw [gammaMNComap_apply_ofQuotient, coe_gammaMNUnitLeft, coe_gammaMNUnitLeft]
    have hvec : ![(a₀ : ℝ) / M₁, 0] = ![((a₀ * ((M₂ / M₁ : ℕ) : ℤ) : ℤ) : ℝ) / M₂, 0] := by
      ext i
      fin_cases i
      · have hR : (a₀ : ℝ) * M₂ = ((a₀ * ((M₂ / M₁ : ℕ) : ℤ) : ℤ) : ℝ) * M₁ := by
          exact_mod_cast (by rw [hM2ℤ]; ring : a₀ * (M₂ : ℤ) = a₀ * ((M₂ / M₁ : ℕ) : ℤ) * M₁)
        exact (div_eq_div_iff hM1R hM2R).mpr hR
      · simp
    rw [hvec]
  · apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    change (gammaMNComap hM hN (gammaMNUnitRight M₁ N₁ hd6 a₁ ha₁ hca₁).val)
        (ofQuotient (Quotient.mk _ τ)) =
      (gammaMNUnitRight M₂ N₂ hd6 (a₁ * ((N₂ / N₁ : ℕ) : ℤ))
        (not_dvd_mul_div_of_dvd hN ha₁)
        (fun h ↦ not_dvd_mul_div_of_dvd hN hca₁ (by convert h using 1; ring))).val
        (ofQuotient (Quotient.mk _ τ))
    rw [gammaMNComap_apply_ofQuotient, coe_gammaMNUnitRight, coe_gammaMNUnitRight]
    have hvec : ![0, (a₁ : ℝ) / N₁] = ![0, ((a₁ * ((N₂ / N₁ : ℕ) : ℤ) : ℤ) : ℝ) / N₂] := by
      ext i
      fin_cases i
      · simp
      · have hR : (a₁ : ℝ) * N₂ = ((a₁ * ((N₂ / N₁ : ℕ) : ℤ) : ℤ) : ℝ) * N₁ := by
          exact_mod_cast (by rw [hN2ℤ]; ring : a₁ * (N₂ : ℤ) = a₁ * ((N₂ / N₁ : ℕ) : ℤ) * N₁)
        exact (div_eq_div_iff hN1R hN2R).mpr hR
    rw [hvec]

/-- Pullback of `katoSiegelCup` when `M₁ = M₂ = M` and `N₁ ∣ N₂`, preserving `a₀` and scaling
`a₁` by `N₂ / N₁`. -/
theorem katoSiegelCup_comap_of_eq_left {M N₁ N₂ : ℕ} [NeZero M] [NeZero N₁] [NeZero N₂]
    (hN : N₁ ∣ N₂) {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N₁ : ℤ) ∣ a₁) (hca₁ : ¬ (N₁ : ℤ) ∣ d * a₁) :
    MilnorKTheory.MilnorKGroup.map 2 (gammaMNComap (dvd_refl M) hN).toRingHom
        (katoSiegelCup M N₁ hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁) =
      katoSiegelCup M N₂ hc6 hd6 a₀ (a₁ * ((N₂ / N₁ : ℕ) : ℤ))
        ha₀ hca₀
        (not_dvd_mul_div_of_dvd hN ha₁)
        (fun h ↦ not_dvd_mul_div_of_dvd hN hca₁ (by convert h using 1; ring)) := by
  have h := katoSiegelCup_comap (dvd_refl M) hN hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁
  have hdiv : M / M = 1 := Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne M))
  simpa [hdiv] using h

/-- Pullback of `katoSiegelCup` when `N₁ = N₂ = N` and `M₁ ∣ M₂`, scaling `a₀` by `M₂ / M₁` and
preserving `a₁`. -/
theorem katoSiegelCup_comap_of_eq_right {M₁ M₂ N : ℕ} [NeZero M₁] [NeZero M₂] [NeZero N]
    (hM : M₁ ∣ M₂) {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M₁ : ℤ) ∣ a₀) (hca₀ : ¬ (M₁ : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    MilnorKTheory.MilnorKGroup.map 2 (gammaMNComap hM (dvd_refl N)).toRingHom
        (katoSiegelCup M₁ N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁) =
      katoSiegelCup M₂ N hc6 hd6 (a₀ * ((M₂ / M₁ : ℕ) : ℤ)) a₁
        (not_dvd_mul_div_of_dvd hM ha₀)
        (fun h ↦ not_dvd_mul_div_of_dvd hM hca₀ (by convert h using 1; ring))
        ha₁ hca₁ := by
  have h := katoSiegelCup_comap hM (dvd_refl N) hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁
  have hdiv : N / N = 1 := Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne N))
  simpa [hdiv] using h

/-- Exact evaluation of `cuspLogRegulator` on `katoSiegelCup M N` at a cusp datum `D` of
`X(M, N)` with `D.scaling = 1` and `D.width = K` (`M ∣ K`, `N ∣ K`), via
`smoothedSiegelLaurentSeries` at level `K`. -/
theorem cuspLogRegulator_katoSiegelCup {M N K : ℕ} [NeZero M] [NeZero N] [NeZero K]
    (hMK : M ∣ K) (hNK : N ∣ K)
    (D : ((GammaMN M N).map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = 1) (hw : D.width = K)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    {a₀ a₁ : ℤ} (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < M)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    let A₀ := a₀ * ((K / M : ℕ) : ℤ)
    let A₁ := a₁ * ((K / N : ℕ) : ℤ)
    let L₁ := HahnSeries.mapRingHom (cyclotomicAwayToComplex K)
      (smoothedSiegelLaurentSeries K c A₀ 0)
    let L₂ := HahnSeries.mapRingHom (cyclotomicAwayToComplex K)
      (smoothedSiegelLaurentSeries K d 0 A₁)
    cuspLogRegulator D (katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁) =
      (L₂.order : ℝ) * Real.log ‖L₁.coeff L₁.order‖ -
        (L₁.order : ℝ) * Real.log ‖L₂.coeff L₂.order‖ := by
  intro A₀ A₁ L₁ L₂
  have hMKpos : 0 < K / M :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne K)) hMK)
      (Nat.pos_of_ne_zero (NeZero.ne M))
  have hKMeqℤ : (K : ℤ) = (M : ℤ) * ((K / M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hMK).symm
  have hKNeqℤ : (K : ℤ) = (N : ℤ) * ((K / N : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hNK).symm
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hA₀_lo : 0 ≤ A₀ := mul_nonneg ha₀_lo (Int.natCast_nonneg _)
  have hA₀_hi : A₀ < K := by
    rw [hKMeqℤ]
    exact mul_lt_mul_of_pos_right ha₀_hi (by exact_mod_cast hMKpos)
  have hvec₁ : ![(A₀ : ℝ) / K, ((0 : ℤ) : ℝ) / K] = ![(a₀ : ℝ) / M, 0] := by
    ext i; fin_cases i
    · have hRℤ : A₀ * (M : ℤ) = a₀ * K := by
        calc A₀ * (M : ℤ) = a₀ * ((M : ℤ) * ((K / M : ℕ) : ℤ)) := by dsimp [A₀]; ring
          _ = a₀ * K := by rw [← hKMeqℤ]
      exact (div_eq_div_iff hKR hMR).mpr (by exact_mod_cast hRℤ)
    · simp
  have hvec₂ : ![((0 : ℤ) : ℝ) / K, (A₁ : ℝ) / K] = ![0, (a₁ : ℝ) / N] := by
    ext i; fin_cases i
    · simp
    · have hRℤ : A₁ * (N : ℤ) = a₁ * K := by
        calc A₁ * (N : ℤ) = a₁ * ((N : ℤ) * ((K / N : ℕ) : ℤ)) := by dsimp [A₁]; ring
          _ = a₁ * K := by rw [← hKNeqℤ]
      exact (div_eq_div_iff hKR hNR).mpr (by exact_mod_cast hRℤ)
  have hr₁ : ∀ s : Fin 2 → ℤ, ![(A₀ : ℝ) / K, ((0 : ℤ) : ℝ) / K] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs; rw [hvec₁] at hs
    have h0 : (a₀ : ℝ) / M = (s 0 : ℝ) := by simpa using congrFun hs 0
    exact ha₀ ⟨s 0, by exact_mod_cast ((div_eq_iff hMR).mp h0).trans (mul_comm _ _)⟩
  have hcr₁ : ∀ s : Fin 2 → ℤ,
      c • ![(A₀ : ℝ) / K, ((0 : ℤ) : ℝ) / K] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs; rw [hvec₁] at hs
    have h0 : (c : ℝ) * ((a₀ : ℝ) / M) = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 0
    have hdiv : (c : ℝ) * a₀ = M * (s 0 : ℝ) := by
      calc (c : ℝ) * a₀ = (c : ℝ) * ((a₀ : ℝ) / M) * M := by field_simp [hMR]
        _ = M * (s 0 : ℝ) := by rw [h0, mul_comm]
    exact hca₀ ⟨s 0, by exact_mod_cast hdiv⟩
  have hr₂ : ∀ s : Fin 2 → ℤ, ![((0 : ℤ) : ℝ) / K, (A₁ : ℝ) / K] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs; rw [hvec₂] at hs
    have h1 : (a₁ : ℝ) / N = (s 1 : ℝ) := by simpa using congrFun hs 1
    exact ha₁ ⟨s 1, by exact_mod_cast ((div_eq_iff hNR).mp h1).trans (mul_comm _ _)⟩
  have hcr₂ : ∀ s : Fin 2 → ℤ,
      d • ![((0 : ℤ) : ℝ) / K, (A₁ : ℝ) / K] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs; rw [hvec₂] at hs
    have h1 : (d : ℝ) * ((a₁ : ℝ) / N) = (s 1 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1
    have hdiv : (d : ℝ) * a₁ = N * (s 1 : ℝ) := by
      calc (d : ℝ) * a₁ = (d : ℝ) * ((a₁ : ℝ) / N) * N := by field_simp [hNR]
        _ = N * (s 1 : ℝ) := by rw [h1, mul_comm]
    exact hca₁ ⟨s 1, by exact_mod_cast hdiv⟩
  have hinv₁ : ∀ γ ∈ GammaMN M N, ∀ τ : ℍ,
      smoothedSiegelFunction c ![(A₀ : ℝ) / K, ((0 : ℤ) : ℝ) / K] ↑(γ • τ) =
        smoothedSiegelFunction c ![(A₀ : ℝ) / K, ((0 : ℤ) : ℝ) / K] τ := by
    intro γ hγ τ
    rw [hvec₁]
    exact smoothedSiegelFunction_smul_of_mem_GammaMN_left hc6 a₀ hca₀ hγ τ
  have hinv₂ : ∀ γ ∈ GammaMN M N, ∀ τ : ℍ,
      smoothedSiegelFunction d ![((0 : ℤ) : ℝ) / K, (A₁ : ℝ) / K] ↑(γ • τ) =
        smoothedSiegelFunction d ![((0 : ℤ) : ℝ) / K, (A₁ : ℝ) / K] τ := by
    intro γ hγ τ
    rw [hvec₂]
    exact smoothedSiegelFunction_smul_of_mem_GammaMN_right hd6 a₁ hca₁ hγ τ
  have hmain := cuspLogRegulator_smoothedSiegelUnit D K hσ hw hc6 hd6 hA₀_lo hA₀_hi
    (le_refl 0) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K)))
    hr₁ hcr₁ hinv₁ hr₂ hcr₂ hinv₂
  have hu₁ : smoothedSiegelUnit hr₁ hcr₁ hinv₁ = gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀ := by
    apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    rw [coe_smoothedSiegelUnit, coe_gammaMNUnitLeft, hvec₁]
  have hu₂ : smoothedSiegelUnit hr₂ hcr₂ hinv₂ = gammaMNUnitRight M N hd6 a₁ ha₁ hca₁ := by
    apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    rw [coe_smoothedSiegelUnit, coe_gammaMNUnitRight, hvec₂]
  rw [katoSiegelCup_def, ← hu₁, ← hu₂]
  exact hmain

/-! ### Arbitrary-Cusp Leading Norms, Tame Symbols, and Log-Regulator Formulas -/

/-- Canonical leading-coefficient norm of a Siegel function `g_r` at the cusp `γ • ∞`, namely
`2 * |sin(π w₁)|` when `w₀ ∈ ℤ` (where `w = r ᵥ* γ`) and `1` otherwise. -/
def siegelCuspLeadingNorm (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) : ℝ :=
  let w := r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  if Int.fract (w 0) = 0 then 2 * |Real.sin (Real.pi * w 1)| else 1

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.siegelCuspLeadingNorm`. -/
theorem siegelCuspLeadingNorm_def (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) :
    siegelCuspLeadingNorm r γ =
      let w := r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
      if Int.fract (w 0) = 0 then 2 * |Real.sin (Real.pi * w 1)| else 1 := by
  rw [siegelCuspLeadingNorm]

/-- Canonical leading-coefficient norm of a smoothed Siegel function `{}_c g_r` at `γ • ∞`:
`siegelCuspLeadingNorm r γ ^ (c.natAbs ^ 2) / siegelCuspLeadingNorm (c • r) γ`. -/
def smoothedSiegelCuspLeadingNorm (c : ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) : ℝ :=
  siegelCuspLeadingNorm r γ ^ (c.natAbs ^ 2) / siegelCuspLeadingNorm (c • r) γ

/-- Unfolding lemma for `PaperLib.NumberTheory.ModularForms.smoothedSiegelCuspLeadingNorm`. -/
theorem smoothedSiegelCuspLeadingNorm_def (c : ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) :
    smoothedSiegelCuspLeadingNorm c r γ =
      siegelCuspLeadingNorm r γ ^ (c.natAbs ^ 2) / siegelCuspLeadingNorm (c • r) γ := by
  rw [smoothedSiegelCuspLeadingNorm]

/-- `ℤ²`-periodicity of `siegelCuspLeadingNorm`. -/
@[simp]
theorem siegelCuspLeadingNorm_add_intCast (r : Fin 2 → ℝ) (s : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    siegelCuspLeadingNorm (r + fun i ↦ (s i : ℝ)) γ = siegelCuspLeadingNorm r γ := by
  rw [siegelCuspLeadingNorm_def, siegelCuspLeadingNorm_def]
  set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have hvec : (r + fun i ↦ (s i : ℝ)) ᵥ* M =
      r ᵥ* M + fun j ↦ ((∑ i : Fin 2, s i * γ i j : ℤ) : ℝ) := by
    rw [Matrix.add_vecMul]
    congr 1
    ext j
    rw [Matrix.vecMul_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast, M]
    push_cast
    rfl
  dsimp only
  rw [hvec]
  simp only [Pi.add_apply, Int.fract_add_intCast]
  split_ifs with h0
  · congr 1
    have hsin : Real.sin (Real.pi * ((r ᵥ* M) 1 + ((∑ i : Fin 2, s i * γ i 1 : ℤ) : ℝ))) =
        (-1) ^ (∑ i : Fin 2, s i * γ i 1) * Real.sin (Real.pi * (r ᵥ* M) 1) := by
      rw [show Real.pi * ((r ᵥ* M) 1 + ((∑ i : Fin 2, s i * γ i 1 : ℤ) : ℝ)) =
            Real.pi * (r ᵥ* M) 1 + ((∑ i : Fin 2, s i * γ i 1 : ℤ) : ℝ) * Real.pi by ring,
        Real.sin_add_int_mul_pi]
    rw [hsin, abs_mul, abs_neg_one_zpow, one_mul]
  · rfl

/-- Sign invariance of `siegelCuspLeadingNorm` in the parameter vector `r`. -/
@[simp]
theorem siegelCuspLeadingNorm_neg (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) :
    siegelCuspLeadingNorm (-r) γ = siegelCuspLeadingNorm r γ := by
  rw [siegelCuspLeadingNorm_def, siegelCuspLeadingNorm_def]
  set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  dsimp only
  rw [Matrix.neg_vecMul]
  have hf : Int.fract ((-(r ᵥ* M)) 0) = 0 ↔ Int.fract ((r ᵥ* M) 0) = 0 := by
    simp only [Pi.neg_apply, Int.fract_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
  by_cases h0 : Int.fract ((r ᵥ* M) 0) = 0
  · have h0' : Int.fract ((-(r ᵥ* M)) 0) = 0 := hf.mpr h0
    rw [h0', h0]
    simp only [ite_true, Pi.neg_apply, mul_neg, Real.sin_neg, abs_neg]
  · have h0' : Int.fract ((-(r ᵥ* M)) 0) ≠ 0 := mt hf.mp h0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]

/-- `ℤ²`-periodicity of `smoothedSiegelCuspLeadingNorm`. -/
@[simp]
theorem smoothedSiegelCuspLeadingNorm_add_intCast (c : ℤ) (r : Fin 2 → ℝ) (s : Fin 2 → ℤ)
    (γ : SL(2, ℤ)) :
    smoothedSiegelCuspLeadingNorm c (r + fun i ↦ (s i : ℝ)) γ =
      smoothedSiegelCuspLeadingNorm c r γ := by
  have hcr : c • (r + fun i ↦ (s i : ℝ)) = c • r + fun i ↦ ((c * s i : ℤ) : ℝ) := by
    ext i
    simp [Pi.smul_apply, zsmul_eq_mul]
  rw [smoothedSiegelCuspLeadingNorm_def, smoothedSiegelCuspLeadingNorm_def, hcr,
    siegelCuspLeadingNorm_add_intCast, siegelCuspLeadingNorm_add_intCast]

/-- Sign invariance of `smoothedSiegelCuspLeadingNorm` in the parameter vector `r`. -/
@[simp]
theorem smoothedSiegelCuspLeadingNorm_neg (c : ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) :
    smoothedSiegelCuspLeadingNorm c (-r) γ = smoothedSiegelCuspLeadingNorm c r γ := by
  rw [smoothedSiegelCuspLeadingNorm_def, smoothedSiegelCuspLeadingNorm_def, smul_neg,
    siegelCuspLeadingNorm_neg, siegelCuspLeadingNorm_neg]

/-- Sign invariance of `smoothedSiegelCuspLeadingNorm` in the smoothing factor `c`. -/
@[simp]
theorem smoothedSiegelCuspLeadingNorm_neg_left (c : ℤ) (r : Fin 2 → ℝ) (γ : SL(2, ℤ)) :
    smoothedSiegelCuspLeadingNorm (-c) r γ = smoothedSiegelCuspLeadingNorm c r γ := by
  rw [smoothedSiegelCuspLeadingNorm_def, smoothedSiegelCuspLeadingNorm_def, Int.natAbs_neg,
    neg_zsmul, siegelCuspLeadingNorm_neg]

private lemma vecMul_ne_intCast {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) (k : Fin 2 → ℤ) :
    r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) ≠ fun i ↦ (k i : ℝ) := by
  intro h
  set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let γ_inv := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  have hM_mul : M * γ_inv.map (Int.castRingHom ℝ) = 1 := by
    have hmul : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * γ_inv) = 1 := by
      change ((γ * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1
      rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hmap := congrArg (Matrix.map · (Int.castRingHom ℝ)) hmul
    rw [Matrix.map_mul (f := Int.castRingHom ℝ),
      Matrix.map_one _ (map_zero _) (map_one _)] at hmap
    exact hmap
  refine hr (fun j ↦ ∑ i, k i * γ_inv i j) ?_
  calc r = r ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) := (Matrix.vecMul_one r).symm
    _ = r ᵥ* (M * γ_inv.map (Int.castRingHom ℝ)) := by rw [hM_mul]
    _ = (r ᵥ* M) ᵥ* γ_inv.map (Int.castRingHom ℝ) := (Matrix.vecMul_vecMul r M _).symm
    _ = fun j ↦ ∑ i, (k i : ℝ) * ((γ_inv i j : ℤ) : ℝ) := by
      ext j
      rw [Matrix.vecMul_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, eq_intCast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h]
    _ = fun j ↦ ((∑ i, k i * γ_inv i j : ℤ) : ℝ) := by
      ext j; push_cast; rfl

/-- Positivity of `siegelCuspLeadingNorm r γ` whenever `r ∉ ℤ²`. -/
theorem siegelCuspLeadingNorm_pos {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) :
    0 < siegelCuspLeadingNorm r γ := by
  rw [siegelCuspLeadingNorm_def]
  dsimp only
  split_ifs with h0
  · refine mul_pos (by norm_num) (abs_pos.mpr fun hsin ↦ ?_)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    set M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
    have hw0 : (r ᵥ* M) 0 = (⌊(r ᵥ* M) 0⌋ : ℝ) := by
      linarith [Int.fract_add_floor ((r ᵥ* M) 0)]
    have hw1 : (r ᵥ* M) 1 = (k : ℝ) :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith [hk])
    exact vecMul_ne_intCast hr γ ![⌊(r ᵥ* M) 0⌋, k] <| by
      ext i
      fin_cases i <;> [exact hw0; exact hw1]
  · exact one_pos

/-- Positivity of `smoothedSiegelCuspLeadingNorm c r γ` whenever `r ∉ ℤ²` and `c • r ∉ ℤ²`. -/
theorem smoothedSiegelCuspLeadingNorm_pos (c : ℤ) {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) :
    0 < smoothedSiegelCuspLeadingNorm c r γ :=
  div_pos (pow_pos (siegelCuspLeadingNorm_pos hr γ) _) (siegelCuspLeadingNorm_pos hcr γ)

/-- At every cusp `γ • ∞`, the normalized modulus of `{}_c g_r (γ • τ)` converges to
`smoothedSiegelCuspLeadingNorm c r γ` as `Im τ → ∞`. -/
theorem tendsto_norm_smoothedSiegelFunction_div_rpow (c : ℤ) {r : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ)) (γ : SL(2, ℤ)) :
    Tendsto (fun τ : ℍ ↦
        ‖smoothedSiegelFunction c r ↑(γ • τ)‖ /
          ‖cexp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^
            ((1 / 2 : ℝ) * ((c.natAbs ^ 2 : ℝ) *
              bernoulliFun 2 (Int.fract
                ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
              bernoulliFun 2 (Int.fract
                (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)))))
      atImInfty (𝓝 (smoothedSiegelCuspLeadingNorm c r γ)) := by
  let M := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let r' : Fin 2 → ℝ := ![Int.fract ((r ᵥ* M) 0), (r ᵥ* M) 1]
  let cr' : Fin 2 → ℝ := ![Int.fract (((c • r) ᵥ* M) 0), ((c • r) ᵥ* M) 1]
  obtain ⟨ε, hε12, hε⟩ := TauCeti.ModularForm.exists_siegelFunction_smul_eq_mul γ
  have hε_norm : ‖ε‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ε) (n := 12) (by norm_num)).mp
      (by rw [← norm_pow, hε12, norm_one])
  have hnorm (w w' : Fin 2 → ℝ) (hw' : w' = ![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1])
      (τ : ℍ) :
      ‖TauCeti.ModularForm.siegelFunction w ↑(γ • τ)‖ =
        ‖TauCeti.ModularForm.siegelFunction w' τ‖ := by
    have hshift : w ᵥ* M = w' + fun j ↦ ((![⌊(w ᵥ* M) 0⌋, 0] : Fin 2 → ℤ) j : ℝ) := by
      ext j; fin_cases j <;> simp [hw', Int.fract_add_floor]
    rw [hε w τ, norm_mul, hε_norm, one_mul, hshift,
      TauCeti.ModularForm.siegelFunction_add_intCast _ _ τ.im_pos, norm_mul, norm_mul,
      norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul, Complex.norm_exp]
    simp [Complex.I_re, Complex.I_im]
  have hlim (w : Fin 2 → ℝ) :
      Tendsto (fun τ : ℍ ↦
          ‖TauCeti.ModularForm.siegelFunction ![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1] τ‖ /
            ‖cexp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^
              (bernoulliFun 2 (Int.fract ((w ᵥ* M) 0)) / 2))
        atImInfty (𝓝 (siegelCuspLeadingNorm w γ)) := by
    have ht := TauCeti.ModularForm.tendsto_norm_siegelFunction_div_rpow
      (r := ![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1]) (Int.fract_nonneg _) (Int.fract_lt_one _)
    have hlim_eq : (if (![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1] : Fin 2 → ℝ) 0 = 0 then
        ‖1 - cexp (2 * Real.pi * Complex.I *
          ((![Int.fract ((w ᵥ* M) 0), (w ᵥ* M) 1] : Fin 2 → ℝ) 1 : ℂ))‖ else 1) =
        siegelCuspLeadingNorm w γ := by
      rw [siegelCuspLeadingNorm_def]
      dsimp only
      by_cases h0 : Int.fract ((w ᵥ* M) 0) = 0
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0,
          ite_true]
        rw [TauCeti.UpperHalfPlane.norm_one_sub_exp_two_pi_I_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne).symm
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0,
          ite_false]
        exact (ite_eq_right_iff.mpr fun heq ↦ absurd heq h0).symm
    rw [hlim_eq] at ht
    exact ht.congr fun τ ↦ rfl
  have hL2 : siegelCuspLeadingNorm (c • r) γ ≠ 0 := (siegelCuspLeadingNorm_pos hcr γ).ne'
  have ht := ((hlim r).pow (c.natAbs ^ 2)).div (hlim (c • r)) hL2
  rw [← smoothedSiegelCuspLeadingNorm_def] at ht
  refine ht.congr fun τ ↦ ?_
  simp only [Pi.div_apply]
  let qnorm := ‖cexp (2 * Real.pi * Complex.I * (τ : ℂ))‖
  have hqpos : 0 < qnorm := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hn1 : ‖TauCeti.ModularForm.siegelFunction r ↑(γ • τ)‖ =
      ‖TauCeti.ModularForm.siegelFunction r' τ‖ := hnorm r r' rfl τ
  have hn2 : ‖TauCeti.ModularForm.siegelFunction (c • r) ↑(γ • τ)‖ =
      ‖TauCeti.ModularForm.siegelFunction cr' τ‖ := hnorm (c • r) cr' rfl τ
  rw [smoothedSiegelFunction_def, norm_div, norm_pow, hn1, hn2]
  have hpow1 : (qnorm ^ (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) ^ (c.natAbs ^ 2) =
      qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    congr 1; push_cast; ring
  have hpow2 : qnorm ^ ((1 / 2 : ℝ) * (((c.natAbs : ℝ) ^ 2) *
      bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) -
      bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)))) =
      qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) /
        qnorm ^ (bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)) / 2) := by
    rw [← Real.rpow_sub hqpos]
    congr 1; ring
  have hqden : qnorm ^ (bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hqpos _).ne'
  have hqnum : qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2)) ≠
      0 :=
    (Real.rpow_pos_of_pos hqpos _).ne'
  rw [div_pow, hpow1]
  change (‖TauCeti.ModularForm.siegelFunction r' ↑τ‖ ^ (c.natAbs ^ 2) /
      qnorm ^ (((c.natAbs : ℝ) ^ 2) * (bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) / 2))) /
      (‖TauCeti.ModularForm.siegelFunction cr' ↑τ‖ /
        qnorm ^ (bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0)) / 2)) =
    (‖TauCeti.ModularForm.siegelFunction r' ↑τ‖ ^ (c.natAbs ^ 2) /
        ‖TauCeti.ModularForm.siegelFunction cr' ↑τ‖) /
      qnorm ^ ((1 / 2 : ℝ) * (((c.natAbs : ℝ) ^ 2) *
        bernoulliFun 2 (Int.fract ((r ᵥ* M) 0)) -
        bernoulliFun 2 (Int.fract (((c • r) ᵥ* M) 0))))
  rw [hpow2]
  field_simp [hqden, hqnum]

private lemma hasSum_laurent_shift {L : LaurentSeries ℂ} {z s : ℂ} (hz : z ≠ 0)
    (hsum : HasSum (fun n : ℤ ↦ L.coeff n * z ^ n) s) :
    HasSum (fun n : ℕ ↦ L.coeff (L.order + n) * z ^ n) (s / z ^ L.order) := by
  have hnat : HasSum (fun n : ℕ ↦ L.coeff ((n : ℤ) - -L.order) * z ^ ((n : ℤ) - -L.order)) s :=
    (TauCeti.hasSum_int_iff_natCast_sub (k := -L.order) fun j hj ↦ by
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]).mp hsum
  have hshift := (TauCeti.hasSum_mul_zpow_natCast_sub_iff hz (-L.order)).mp hnat
  rw [_root_.zpow_neg, inv_mul_eq_div] at hshift
  exact hshift.congr_fun fun n ↦ by rw [sub_neg_eq_add, add_comm]

private lemma norm_qParam_eq_rpow (w : ℝ) (τ : ℍ) :
    ‖Function.Periodic.qParam w (τ : ℂ)‖ =
      ‖cexp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^ (1 / w) := by
  unfold Function.Periodic.qParam
  rw [mul_div_assoc (2 * ↑Real.pi * Complex.I),
    TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, Complex.div_ofReal_im,
    TauCeti.UpperHalfPlane.norm_exp_two_pi_I_mul, ← Real.exp_mul]
  exact congrArg Real.exp (by ring)

/-- **Arbitrary-cusp order and leading-coefficient norm** of the Laurent `q`-expansion of a
smoothed Siegel unit `smoothedSiegelUnit hr hcr hinv` at any cusp datum `D` with scaling
`(sl2zToPSL2R γ)⁻¹`. -/
theorem norm_leadingCoeff_laurentQExpansion_smoothedSiegelUnit {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] {c : ℤ} {r : Fin 2 → ℝ}
    (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    (hcr : ∀ s : Fin 2 → ℤ, c • r ≠ fun i ↦ (s i : ℝ))
    (hinv : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r ↑(γ • τ) = smoothedSiegelFunction c r τ)
    (γ : SL(2, ℤ)) (D : (H.map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹) :
    let L := laurentQExpansion D
      (smoothedSiegelUnit hr hcr hinv :
        TauCeti.RiemannSurface.MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
    (L.order : ℝ) = (D.width / 2) * ((c.natAbs ^ 2 : ℝ) *
        bernoulliFun 2 (Int.fract
          ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
        bernoulliFun 2 (Int.fract
          (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) ∧
      ‖L.coeff L.order‖ = smoothedSiegelCuspLeadingNorm c r γ := by
  intro L
  have hu0 : (smoothedSiegelUnit hr hcr hinv : TauCeti.RiemannSurface.MeromorphicFunction
      (H.map sl2zToPSL2R).CompactifiedQuotient) ≠ 0 := Units.ne_zero _
  have hL0 : L ≠ 0 := fun h ↦ hu0 (laurentQExpansion_injective D (by
    change L = _
    rw [h, map_zero]))
  obtain ⟨k, hk_ord, hk_real⟩ := order_ofCusp_smoothedSiegelUnit hr hcr hinv γ D hσ
  have hL_ord_top : (L.order : WithTop ℤ) = (k : WithTop ℤ) := by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hL0, orderTop_laurentQExpansion, hk_ord]
  have hL_ord : L.order = k := WithTop.coe_inj.mp hL_ord_top
  refine ⟨by rw [hL_ord, hk_real], ?_⟩
  let q : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam D.width (τ : ℂ)
  have hD_smul (τ : ℍ) : D.scaling⁻¹ • τ = γ • τ := by
    rw [hσ, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  have hev_sum : ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ L.coeff n * q τ ^ n) (smoothedSiegelFunction c r ↑(γ • τ)) := by
    filter_upwards [hasSum_laurentQExpansion D
      (smoothedSiegelUnit hr hcr hinv : TauCeti.RiemannSurface.MeromorphicFunction
        (H.map sl2zToPSL2R).CompactifiedQuotient)] with τ hτ
    change HasSum (fun n : ℤ ↦ L.coeff n * q τ ^ n) ((smoothedSiegelUnit hr hcr hinv :
      TauCeti.RiemannSurface.MeromorphicFunction
        (H.map sl2zToPSL2R).CompactifiedQuotient).finitePart
        (ofQuotient ⟦D.scaling⁻¹ • τ⟧)) at hτ
    rw [hD_smul, finitePart_smoothedSiegelUnit] at hτ
    exact hτ
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev_sum
  let y₀ : ℝ := max A 1
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  let τ₀ : ℍ := ⟨Complex.I * y₀, by simp [hy₀_pos]⟩
  have hτ₀_im : A ≤ τ₀.im := by
    rw [show τ₀.im = y₀ by simp [τ₀]]
    exact le_max_left A 1
  have hsum₀ : HasSum (fun n : ℤ ↦ L.coeff n * q τ₀ ^ n)
      (smoothedSiegelFunction c r ↑(γ • τ₀)) := hA τ₀ hτ₀_im
  have hq₀_ne : q τ₀ ≠ 0 := Function.Periodic.qParam_ne_zero _
  let r₀ : ℝ := ‖q τ₀‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hq₀_ne
  have hsum₀_shift := hasSum_laurent_shift hq₀_ne hsum₀
  have ht0 : Tendsto (fun n : ℕ ↦ ‖L.coeff (L.order + n) * q τ₀ ^ n‖) atTop (𝓝 0) :=
    (hsum₀_shift.summable.tendsto_atTop_zero.norm).trans_eq (by simp)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 1 zero_lt_one
  let C : ℝ := 1 + ∑ m ∈ Finset.range N, ‖L.coeff (L.order + m) * q τ₀ ^ m‖
  have hcoeff_bd (n : ℕ) : ‖L.coeff (L.order + n)‖ * r₀ ^ n ≤ C := by
    have hterm : ‖L.coeff (L.order + n) * q τ₀ ^ n‖ ≤ C := by
      by_cases hn : n < N
      · have hle := Finset.single_le_sum (s := Finset.range N)
          (f := fun m : ℕ ↦ ‖L.coeff (L.order + m) * q τ₀ ^ m‖)
          (fun m _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
        linarith
      · have hlt := hN n (Nat.le_of_not_lt hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range N, ‖L.coeff (L.order + m) * q τ₀ ^ m‖ :=
          Finset.sum_nonneg fun m _ ↦ norm_nonneg _
        linarith
    simpa only [norm_mul, norm_pow, r₀] using hterm
  let S : ℍ → ℂ := fun τ ↦ smoothedSiegelFunction c r ↑(γ • τ) / q τ ^ L.order
  have hq_tend : Tendsto (fun τ : ℍ ↦ ‖q τ‖) atImInfty (𝓝 0) :=
    (UpperHalfPlane.qParam_tendsto_atImInfty D.width_pos).norm.trans_eq (by simp)
  have hq_small : ∀ᶠ τ : ℍ in atImInfty, ‖q τ‖ ≤ r₀ / 2 :=
    hq_tend.eventually (Iic_mem_nhds (by linarith))
  have hS_bound : ∀ᶠ τ : ℍ in atImInfty, ‖S τ - L.coeff L.order‖ ≤ 2 * C * ‖q τ‖ / r₀ := by
    filter_upwards [hev_sum, hq_small] with τ hsum_τ hq_le
    have hq_ne : q τ ≠ 0 := Function.Periodic.qParam_ne_zero _
    have hsum_shift := hasSum_laurent_shift hq_ne hsum_τ
    have hsum_tail : HasSum (fun m : ℕ ↦ L.coeff (L.order + (m + 1)) * q τ ^ (m + 1))
        (S τ - L.coeff L.order) := by
      have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ L.coeff (L.order + n) * q τ ^ n) 1).mpr
        hsum_shift
      simpa only [Finset.sum_range_one, Nat.cast_zero, add_zero, pow_zero, mul_one,
        Nat.cast_add, Nat.cast_one, S] using h1
    have hterm_le (m : ℕ) : ‖L.coeff (L.order + (m + 1)) * q τ ^ (m + 1)‖ ≤
        (C * ‖q τ‖ / r₀) * (1 / 2 : ℝ) ^ m := by
      have hc_le : ‖L.coeff (L.order + (m + 1))‖ ≤ C / r₀ ^ (m + 1) :=
        (le_div_iff₀ (pow_pos hr₀_pos _)).mpr (hcoeff_bd (m + 1))
      have hrat_nonneg : 0 ≤ ‖q τ‖ / r₀ := div_nonneg (norm_nonneg _) hr₀_pos.le
      have hrat_le : ‖q τ‖ / r₀ ≤ 1 / 2 := (div_le_iff₀ hr₀_pos).mpr (by linarith)
      calc ‖L.coeff (L.order + (m + 1)) * q τ ^ (m + 1)‖
          = ‖L.coeff (L.order + (m + 1))‖ * ‖q τ‖ ^ (m + 1) := by rw [norm_mul, norm_pow]
        _ ≤ (C / r₀ ^ (m + 1)) * ‖q τ‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hc_le (pow_nonneg (norm_nonneg _) _)
        _ = (C * ‖q τ‖ / r₀) * (‖q τ‖ / r₀) ^ m := by rw [pow_succ, pow_succ]; ring
        _ ≤ (C * ‖q τ‖ / r₀) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrat_nonneg hrat_le m) (by positivity)
    have hgeom : HasSum (fun m : ℕ ↦ (C * ‖q τ‖ / r₀) * (1 / 2 : ℝ) ^ m)
        ((C * ‖q τ‖ / r₀) * (1 - 1 / 2 : ℝ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * ‖q τ‖ / r₀)
    have hsumm : Summable (fun m : ℕ ↦ ‖L.coeff (L.order + (m + 1)) * q τ ^ (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
    calc ‖S τ - L.coeff L.order‖
        = ‖∑' m : ℕ, L.coeff (L.order + (m + 1)) * q τ ^ (m + 1)‖ := by rw [hsum_tail.tsum_eq]
      _ ≤ ∑' m : ℕ, ‖L.coeff (L.order + (m + 1)) * q τ ^ (m + 1)‖ :=
          norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' m : ℕ, (C * ‖q τ‖ / r₀) * (1 / 2 : ℝ) ^ m :=
          hsumm.tsum_le_tsum hterm_le hgeom.summable
      _ = (C * ‖q τ‖ / r₀) * (1 - 1 / 2 : ℝ)⁻¹ := hgeom.tsum_eq
      _ = 2 * C * ‖q τ‖ / r₀ := by ring
  have hbd_tend : Tendsto (fun τ : ℍ ↦ 2 * C * ‖q τ‖ / r₀) atImInfty (𝓝 0) := by
    have h := (hq_tend.const_mul (2 * C)).div_const r₀
    simpa only [mul_zero, zero_div] using h
  have hS_norm_sub : Tendsto (fun τ : ℍ ↦ ‖S τ - L.coeff L.order‖) atImInfty (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tend
      (.of_forall fun _ ↦ norm_nonneg _) hS_bound
  have hS_lim : Tendsto (fun τ : ℍ ↦ ‖S τ‖) atImInfty (𝓝 ‖L.coeff L.order‖) :=
    (tendsto_iff_norm_sub_tendsto_zero.mpr hS_norm_sub).norm
  have hS_eq : (fun τ : ℍ ↦ ‖S τ‖) = fun τ : ℍ ↦
      ‖smoothedSiegelFunction c r ↑(γ • τ)‖ /
        ‖cexp (2 * Real.pi * Complex.I * (τ : ℂ))‖ ^
          ((1 / 2 : ℝ) * ((c.natAbs ^ 2 : ℝ) *
            bernoulliFun 2 (Int.fract
              ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
            bernoulliFun 2 (Int.fract
              (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)))) := by
    ext τ
    have hqpos : 0 < ‖cexp (2 * Real.pi * Complex.I * (τ : ℂ))‖ :=
      norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hexp : (L.order : ℝ) / D.width =
        (1 / 2 : ℝ) * ((c.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract
            ((r ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0)) -
          bernoulliFun 2 (Int.fract
            (((c • r) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0))) := by
      rw [hL_ord, hk_real]
      have hw0 : D.width ≠ 0 := D.width_pos.ne'
      field_simp [hw0]
    dsimp only [S]
    rw [norm_div, norm_zpow, norm_qParam_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hqpos.le,
      one_div_mul_eq_div, hexp]
  rw [hS_eq] at hS_lim
  exact tendsto_nhds_unique hS_lim (tendsto_norm_smoothedSiegelFunction_div_rpow c hcr γ)

/-- Arbitrary-cusp `cuspLogRegulator` formula for any pair of smoothed Siegel units at a cusp
datum `D` with `D.scaling = (sl2zToPSL2R γ)⁻¹`. -/
theorem cuspLogRegulator_smoothedSiegelUnit_of_scaling {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (D : (H.map sl2zToPSL2R).CuspDatum) (γ : SL(2, ℤ))
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    {c₁ c₂ : ℤ} {r₁ r₂ : Fin 2 → ℝ}
    (hr₁ : ∀ s : Fin 2 → ℤ, r₁ ≠ fun i ↦ (s i : ℝ))
    (hcr₁ : ∀ s : Fin 2 → ℤ, c₁ • r₁ ≠ fun i ↦ (s i : ℝ))
    (hinv₁ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₁ r₁ ↑(g • τ) = smoothedSiegelFunction c₁ r₁ τ)
    (hr₂ : ∀ s : Fin 2 → ℤ, r₂ ≠ fun i ↦ (s i : ℝ))
    (hcr₂ : ∀ s : Fin 2 → ℤ, c₂ • r₂ ≠ fun i ↦ (s i : ℝ))
    (hinv₂ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₂ r₂ ↑(g • τ) = smoothedSiegelFunction c₂ r₂ τ) :
    let u₁ := smoothedSiegelUnit hr₁ hcr₁ hinv₁
    let u₂ := smoothedSiegelUnit hr₂ hcr₂ hinv₂
    let A := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
    cuspLogRegulator D (MilnorKTheory.symbol₂ u₁ u₂) =
      ((D.width / 2) * ((c₂.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((r₂ ᵥ* A) 0)) -
          bernoulliFun 2 (Int.fract (((c₂ • r₂) ᵥ* A) 0)))) *
        Real.log (smoothedSiegelCuspLeadingNorm c₁ r₁ γ) -
      ((D.width / 2) * ((c₁.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((r₁ ᵥ* A) 0)) -
          bernoulliFun 2 (Int.fract (((c₁ • r₁) ᵥ* A) 0)))) *
        Real.log (smoothedSiegelCuspLeadingNorm c₂ r₂ γ) := by
  intro u₁ u₂ A
  obtain ⟨hord₁, hnorm₁⟩ := norm_leadingCoeff_laurentQExpansion_smoothedSiegelUnit
    hr₁ hcr₁ hinv₁ γ D hσ
  obtain ⟨hord₂, hnorm₂⟩ := norm_leadingCoeff_laurentQExpansion_smoothedSiegelUnit
    hr₂ hcr₂ hinv₂ γ D hσ
  rw [cuspLogRegulator_symbol₂ D u₁ u₂, hord₁, hord₂, hnorm₁, hnorm₂]

/-- Arbitrary-cusp `TauCeti.tameSymbol` log-norm formula for any pair of smoothed Siegel units at
a cusp datum `D` with `D.scaling = (sl2zToPSL2R γ)⁻¹`. -/
theorem log_norm_tameSymbol_smoothedSiegelUnit_of_scaling {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (D : (H.map sl2zToPSL2R).CuspDatum) (γ : SL(2, ℤ))
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    {c₁ c₂ : ℤ} {r₁ r₂ : Fin 2 → ℝ}
    (hr₁ : ∀ s : Fin 2 → ℤ, r₁ ≠ fun i ↦ (s i : ℝ))
    (hcr₁ : ∀ s : Fin 2 → ℤ, c₁ • r₁ ≠ fun i ↦ (s i : ℝ))
    (hinv₁ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₁ r₁ ↑(g • τ) = smoothedSiegelFunction c₁ r₁ τ)
    (hr₂ : ∀ s : Fin 2 → ℤ, r₂ ≠ fun i ↦ (s i : ℝ))
    (hcr₂ : ∀ s : Fin 2 → ℤ, c₂ • r₂ ≠ fun i ↦ (s i : ℝ))
    (hinv₂ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₂ r₂ ↑(g • τ) = smoothedSiegelFunction c₂ r₂ τ) :
    let u₁ := smoothedSiegelUnit hr₁ hcr₁ hinv₁
    let u₂ := smoothedSiegelUnit hr₂ hcr₂ hinv₂
    let A := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
    Real.log ‖(PowerSeries.residueFieldOfPowerSeries
      ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
        (Units.map (laurentQExpansion D).toMonoidHom u₁)
        (Units.map (laurentQExpansion D).toMonoidHom u₂) :
          (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
        IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ =
      ((D.width / 2) * ((c₂.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((r₂ ᵥ* A) 0)) -
          bernoulliFun 2 (Int.fract (((c₂ • r₂) ᵥ* A) 0)))) *
        Real.log (smoothedSiegelCuspLeadingNorm c₁ r₁ γ) -
      ((D.width / 2) * ((c₁.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((r₁ ᵥ* A) 0)) -
          bernoulliFun 2 (Int.fract (((c₁ • r₁) ᵥ* A) 0)))) *
        Real.log (smoothedSiegelCuspLeadingNorm c₂ r₂ γ) := by
  intro u₁ u₂ A
  rw [← cuspLogRegulator_symbol₂_eq_tameSymbol]
  exact cuspLogRegulator_smoothedSiegelUnit_of_scaling D γ hσ hr₁ hcr₁ hinv₁ hr₂ hcr₂ hinv₂

/-- Explicit quadratic-Bernoulli form of `cuspLogRegulator_smoothedSiegelUnit_of_scaling`
expanding `bernoulliFun 2 x = x ^ 2 - x + 6⁻¹`. -/
theorem cuspLogRegulator_smoothedSiegelUnit_of_scaling_explicit {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] (D : (H.map sl2zToPSL2R).CuspDatum) (γ : SL(2, ℤ))
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    {c₁ c₂ : ℤ} {r₁ r₂ : Fin 2 → ℝ}
    (hr₁ : ∀ s : Fin 2 → ℤ, r₁ ≠ fun i ↦ (s i : ℝ))
    (hcr₁ : ∀ s : Fin 2 → ℤ, c₁ • r₁ ≠ fun i ↦ (s i : ℝ))
    (hinv₁ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₁ r₁ ↑(g • τ) = smoothedSiegelFunction c₁ r₁ τ)
    (hr₂ : ∀ s : Fin 2 → ℤ, r₂ ≠ fun i ↦ (s i : ℝ))
    (hcr₂ : ∀ s : Fin 2 → ℤ, c₂ • r₂ ≠ fun i ↦ (s i : ℝ))
    (hinv₂ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₂ r₂ ↑(g • τ) = smoothedSiegelFunction c₂ r₂ τ) :
    let u₁ := smoothedSiegelUnit hr₁ hcr₁ hinv₁
    let u₂ := smoothedSiegelUnit hr₂ hcr₂ hinv₂
    let A := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
    let x₁ := Int.fract ((r₁ ᵥ* A) 0)
    let y₁ := Int.fract (((c₁ • r₁) ᵥ* A) 0)
    let x₂ := Int.fract ((r₂ ᵥ* A) 0)
    let y₂ := Int.fract (((c₂ • r₂) ᵥ* A) 0)
    cuspLogRegulator D (MilnorKTheory.symbol₂ u₁ u₂) =
      ((D.width / 2) * ((c₂.natAbs ^ 2 : ℝ) * (x₂ ^ 2 - x₂ + 6⁻¹) -
          (y₂ ^ 2 - y₂ + 6⁻¹))) * Real.log (smoothedSiegelCuspLeadingNorm c₁ r₁ γ) -
      ((D.width / 2) * ((c₁.natAbs ^ 2 : ℝ) * (x₁ ^ 2 - x₁ + 6⁻¹) -
          (y₁ ^ 2 - y₁ + 6⁻¹))) * Real.log (smoothedSiegelCuspLeadingNorm c₂ r₂ γ) := by
  intro _u₁ _u₂ _A _x₁ _y₁ _x₂ _y₂
  simpa only [bernoulliFun_two] using
    cuspLogRegulator_smoothedSiegelUnit_of_scaling D γ hσ hr₁ hcr₁ hinv₁ hr₂ hcr₂ hinv₂

/-- Explicit quadratic-Bernoulli form of `log_norm_tameSymbol_smoothedSiegelUnit_of_scaling`
expanding `bernoulliFun 2 x = x ^ 2 - x + 6⁻¹`. -/
theorem log_norm_tameSymbol_smoothedSiegelUnit_of_scaling_explicit {H : Subgroup SL(2, ℤ)}
    [H.FiniteIndex] (D : (H.map sl2zToPSL2R).CuspDatum) (γ : SL(2, ℤ))
    (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    {c₁ c₂ : ℤ} {r₁ r₂ : Fin 2 → ℝ}
    (hr₁ : ∀ s : Fin 2 → ℤ, r₁ ≠ fun i ↦ (s i : ℝ))
    (hcr₁ : ∀ s : Fin 2 → ℤ, c₁ • r₁ ≠ fun i ↦ (s i : ℝ))
    (hinv₁ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₁ r₁ ↑(g • τ) = smoothedSiegelFunction c₁ r₁ τ)
    (hr₂ : ∀ s : Fin 2 → ℤ, r₂ ≠ fun i ↦ (s i : ℝ))
    (hcr₂ : ∀ s : Fin 2 → ℤ, c₂ • r₂ ≠ fun i ↦ (s i : ℝ))
    (hinv₂ : ∀ g ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₂ r₂ ↑(g • τ) = smoothedSiegelFunction c₂ r₂ τ) :
    let u₁ := smoothedSiegelUnit hr₁ hcr₁ hinv₁
    let u₂ := smoothedSiegelUnit hr₂ hcr₂ hinv₂
    let A := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
    let x₁ := Int.fract ((r₁ ᵥ* A) 0)
    let y₁ := Int.fract (((c₁ • r₁) ᵥ* A) 0)
    let x₂ := Int.fract ((r₂ ᵥ* A) 0)
    let y₂ := Int.fract (((c₂ • r₂) ᵥ* A) 0)
    Real.log ‖(PowerSeries.residueFieldOfPowerSeries
      ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
        (Units.map (laurentQExpansion D).toMonoidHom u₁)
        (Units.map (laurentQExpansion D).toMonoidHom u₂) :
          (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
        IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ =
      ((D.width / 2) * ((c₂.natAbs ^ 2 : ℝ) * (x₂ ^ 2 - x₂ + 6⁻¹) -
          (y₂ ^ 2 - y₂ + 6⁻¹))) * Real.log (smoothedSiegelCuspLeadingNorm c₁ r₁ γ) -
      ((D.width / 2) * ((c₁.natAbs ^ 2 : ℝ) * (x₁ ^ 2 - x₁ + 6⁻¹) -
          (y₁ ^ 2 - y₁ + 6⁻¹))) * Real.log (smoothedSiegelCuspLeadingNorm c₂ r₂ γ) := by
  intro _u₁ _u₂ _A _x₁ _y₁ _x₂ _y₂
  simpa only [bernoulliFun_two] using
    log_norm_tameSymbol_smoothedSiegelUnit_of_scaling D γ hσ hr₁ hcr₁ hinv₁ hr₂ hcr₂ hinv₂

private lemma vecMul_left_zero_entry {M : ℕ} (a₀ : ℤ) (γ : SL(2, ℤ)) :
    (![(a₀ : ℝ) / M, 0] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
      (a₀ : ℝ) / M * (γ 0 0 : ℝ) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma vecMul_smul_left_zero_entry {M : ℕ} (c a₀ : ℤ) (γ : SL(2, ℤ)) :
    ((c • ![(a₀ : ℝ) / M, 0]) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
      ((c * a₀ : ℤ) : ℝ) / M * (γ 0 0 : ℝ) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul, mul_div_assoc]

private lemma vecMul_right_zero_entry {N : ℕ} (a₁ : ℤ) (γ : SL(2, ℤ)) :
    (![0, (a₁ : ℝ) / N] ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
      (a₁ : ℝ) / N * (γ 1 0 : ℝ) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma vecMul_smul_right_zero_entry {N : ℕ} (d a₁ : ℤ) (γ : SL(2, ℤ)) :
    ((d • ![0, (a₁ : ℝ) / N]) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
      ((d * a₁ : ℤ) : ℝ) / N * (γ 1 0 : ℝ) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul, mul_div_assoc]

private lemma gammaMN_left_nonint {M : ℕ} [NeZero M] {c : ℤ} (a₀ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀) :
    (∀ s : Fin 2 → ℤ, ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ)) ∧
      (∀ s : Fin 2 → ℤ, c • ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ)) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine ⟨fun s hs ↦ ha₀ ⟨s 0, ?_⟩, fun s hs ↦ hca₀ ⟨s 0, ?_⟩⟩
  · have h0 : (a₀ : ℝ) / M = (s 0 : ℝ) := by simpa using congrFun hs 0
    exact_mod_cast ((div_eq_iff hMR).mp h0).trans (mul_comm _ _)
  · have h0 : (c : ℝ) * ((a₀ : ℝ) / M) = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 0
    have hdiv : (c : ℝ) * a₀ = M * (s 0 : ℝ) := by
      calc (c : ℝ) * a₀ = (c : ℝ) * ((a₀ : ℝ) / M) * M := by field_simp [hMR]
        _ = M * (s 0 : ℝ) := by rw [h0, mul_comm]
    exact_mod_cast hdiv

private lemma gammaMN_right_nonint {N : ℕ} [NeZero N] {d : ℤ} (a₁ : ℤ)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    (∀ s : Fin 2 → ℤ, ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) ∧
      (∀ s : Fin 2 → ℤ, d • ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨fun s hs ↦ ha₁ ⟨s 1, ?_⟩, fun s hs ↦ hca₁ ⟨s 1, ?_⟩⟩
  · have h1 : (a₁ : ℝ) / N = (s 1 : ℝ) := by simpa using congrFun hs 1
    exact_mod_cast ((div_eq_iff hNR).mp h1).trans (mul_comm _ _)
  · have h1 : (d : ℝ) * ((a₁ : ℝ) / N) = (s 1 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs 1
    have hdiv : (d : ℝ) * a₁ = N * (s 1 : ℝ) := by
      calc (d : ℝ) * a₁ = (d : ℝ) * ((a₁ : ℝ) / N) * N := by field_simp [hNR]
        _ = N * (s 1 : ℝ) := by rw [h1, mul_comm]
    exact_mod_cast hdiv

/-- Arbitrary-cusp `cuspLogRegulator` formula for `katoSiegelCup M N` at any cusp datum `D` of
`X(M, N)` with `D.scaling = (sl2zToPSL2R γ)⁻¹`. -/
theorem cuspLogRegulator_katoSiegelCup_of_scaling {M N : ℕ} [NeZero M] [NeZero N]
    (D : ((GammaMN M N).map sl2zToPSL2R).CuspDatum)
    (γ : SL(2, ℤ)) (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    cuspLogRegulator D (katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁) =
      ((D.width / 2) * ((d.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((a₁ : ℝ) / N * (γ 1 0 : ℝ))) -
          bernoulliFun 2 (Int.fract (((d * a₁ : ℤ) : ℝ) / N * (γ 1 0 : ℝ))))) *
        Real.log (smoothedSiegelCuspLeadingNorm c ![(a₀ : ℝ) / M, 0] γ) -
      ((D.width / 2) * ((c.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((a₀ : ℝ) / M * (γ 0 0 : ℝ))) -
          bernoulliFun 2 (Int.fract (((c * a₀ : ℤ) : ℝ) / M * (γ 0 0 : ℝ))))) *
        Real.log (smoothedSiegelCuspLeadingNorm d ![0, (a₁ : ℝ) / N] γ) := by
  obtain ⟨hr₁, hcr₁⟩ := gammaMN_left_nonint a₀ ha₀ hca₀
  obtain ⟨hr₂, hcr₂⟩ := gammaMN_right_nonint a₁ ha₁ hca₁
  have hinv₁ : ∀ g ∈ GammaMN M N, ∀ τ : ℍ,
      smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ↑(g • τ) =
        smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ :=
    fun _ hg τ ↦ smoothedSiegelFunction_smul_of_mem_GammaMN_left hc6 a₀ hca₀ hg τ
  have hinv₂ : ∀ g ∈ GammaMN M N, ∀ τ : ℍ,
      smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] ↑(g • τ) =
        smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ :=
    fun _ hg τ ↦ smoothedSiegelFunction_smul_of_mem_GammaMN_right hd6 a₁ hca₁ hg τ
  have hu₁ : smoothedSiegelUnit hr₁ hcr₁ hinv₁ = gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀ := by
    apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    rw [coe_smoothedSiegelUnit, coe_gammaMNUnitLeft]
  have hu₂ : smoothedSiegelUnit hr₂ hcr₂ hinv₂ = gammaMNUnitRight M N hd6 a₁ ha₁ hca₁ := by
    apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    rw [coe_smoothedSiegelUnit, coe_gammaMNUnitRight]
  have hmain := cuspLogRegulator_smoothedSiegelUnit_of_scaling D γ hσ
    hr₁ hcr₁ hinv₁ hr₂ hcr₂ hinv₂
  dsimp only at hmain
  rw [katoSiegelCup_def, ← hu₁, ← hu₂, hmain, vecMul_left_zero_entry, vecMul_smul_left_zero_entry,
    vecMul_right_zero_entry, vecMul_smul_right_zero_entry]

/-- Arbitrary-cusp `TauCeti.tameSymbol` log-norm formula for `katoSiegelCup M N` at any cusp datum
`D` of `X(M, N)` with `D.scaling = (sl2zToPSL2R γ)⁻¹`. -/
theorem log_norm_tameSymbol_katoSiegelCup_of_scaling {M N : ℕ} [NeZero M] [NeZero N]
    (D : ((GammaMN M N).map sl2zToPSL2R).CuspDatum)
    (γ : SL(2, ℤ)) (hσ : D.scaling = (sl2zToPSL2R γ)⁻¹)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    Real.log ‖(PowerSeries.residueFieldOfPowerSeries
      ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
        (Units.map (laurentQExpansion D).toMonoidHom
          (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀))
        (Units.map (laurentQExpansion D).toMonoidHom
          (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁)) :
          (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
        IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ =
      ((D.width / 2) * ((d.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((a₁ : ℝ) / N * (γ 1 0 : ℝ))) -
          bernoulliFun 2 (Int.fract (((d * a₁ : ℤ) : ℝ) / N * (γ 1 0 : ℝ))))) *
        Real.log (smoothedSiegelCuspLeadingNorm c ![(a₀ : ℝ) / M, 0] γ) -
      ((D.width / 2) * ((c.natAbs ^ 2 : ℝ) *
          bernoulliFun 2 (Int.fract ((a₀ : ℝ) / M * (γ 0 0 : ℝ))) -
          bernoulliFun 2 (Int.fract (((c * a₀ : ℤ) : ℝ) / M * (γ 0 0 : ℝ))))) *
        Real.log (smoothedSiegelCuspLeadingNorm d ![0, (a₁ : ℝ) / N] γ) := by
  rw [← cuspLogRegulator_symbol₂_eq_tameSymbol, ← katoSiegelCup_def]
  exact cuspLogRegulator_katoSiegelCup_of_scaling D γ hσ hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁

/-- Clean closed-form evaluation of `cuspLogRegulator` on `katoSiegelCup M N` at any unramified
cusp datum `D` with `D.scaling = 1` and `0 ≤ a₀ < M`. -/
theorem cuspLogRegulator_katoSiegelCup_infty_eval {M N : ℕ} [NeZero M] [NeZero N]
    (D : ((GammaMN M N).map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = 1)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    {a₀ a₁ : ℤ} (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < M)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁) :
    cuspLogRegulator D (katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁) =
      -((D.width / 2) * ((c.natAbs ^ 2 : ℝ) * bernoulliFun 2 ((a₀ : ℝ) / M) -
          bernoulliFun 2 (Int.fract (((c * a₀ : ℤ) : ℝ) / M)))) *
        Real.log ((2 * |Real.sin (Real.pi * (a₁ : ℝ) / N)|) ^ (d.natAbs ^ 2) /
          (2 * |Real.sin (Real.pi * ((d * a₁ : ℤ) : ℝ) / N)|)) := by
  have hσ1 : D.scaling = (sl2zToPSL2R (1 : SL(2, ℤ)))⁻¹ := by simp [hσ]
  have hmain := cuspLogRegulator_katoSiegelCup_of_scaling D 1 hσ1 hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hca₁
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hf_left : Int.fract ((a₀ : ℝ) / M) ≠ 0 := by
    intro hf
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hf
    have hk' : (a₀ : ℝ) / M = (k : ℝ) := hk.symm
    exact ha₀ ⟨k, by exact_mod_cast ((div_eq_iff hMR.ne').mp hk').trans (mul_comm _ _)⟩
  have hf_left_c : Int.fract (((c * a₀ : ℤ) : ℝ) / M) ≠ 0 := by
    intro hf
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.mp hf
    have hk' : ((c * a₀ : ℤ) : ℝ) / M = (k : ℝ) := hk.symm
    exact hca₀ ⟨k, by exact_mod_cast ((div_eq_iff hMR.ne').mp hk').trans (mul_comm _ _)⟩
  have hnorm₁ : smoothedSiegelCuspLeadingNorm c ![(a₀ : ℝ) / M, 0] 1 = 1 := by
    rw [smoothedSiegelCuspLeadingNorm_def, siegelCuspLeadingNorm_def, siegelCuspLeadingNorm_def]
    have h1 : (![(a₀ : ℝ) / M, 0] ᵥ*
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 = (a₀ : ℝ) / M := by
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.vecMul_one]
      simp
    have h2 : ((c • ![(a₀ : ℝ) / M, 0]) ᵥ*
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) 0 =
        ((c * a₀ : ℤ) : ℝ) / M := by
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.vecMul_one]
      simp [zsmul_eq_mul, mul_div_assoc]
    dsimp only
    rw [h1, h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hf_left),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hf_left_c), one_pow, div_one]
  have hnorm₂ : smoothedSiegelCuspLeadingNorm d ![0, (a₁ : ℝ) / N] 1 =
      (2 * |Real.sin (Real.pi * (a₁ : ℝ) / N)|) ^ (d.natAbs ^ 2) /
        (2 * |Real.sin (Real.pi * ((d * a₁ : ℤ) : ℝ) / N)|) := by
    rw [smoothedSiegelCuspLeadingNorm_def, siegelCuspLeadingNorm_def, siegelCuspLeadingNorm_def]
    have h1 : ![0, (a₁ : ℝ) / N] ᵥ*
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        ![0, (a₁ : ℝ) / N] := by
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.vecMul_one]
    have h2 : (d • ![0, (a₁ : ℝ) / N]) ᵥ*
        ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        ![0, ((d * a₁ : ℤ) : ℝ) / N] := by
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.vecMul_one]
      ext i; fin_cases i <;> simp [zsmul_eq_mul, mul_div_assoc]
    dsimp only
    rw [h1, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.fract_zero,
      ite_true]
    rw [mul_div_assoc, mul_div_assoc]
  have hf_self : Int.fract ((a₀ : ℝ) / M) = (a₀ : ℝ) / M :=
    Int.fract_eq_self.mpr ⟨div_nonneg (by exact_mod_cast ha₀_lo) hMR.le,
      (div_lt_one hMR).mpr (by exact_mod_cast ha₀_hi)⟩
  have h00 : ((1 : SL(2, ℤ)) 0 0 : ℝ) = 1 := by simp
  rw [hmain, hnorm₁, hnorm₂, Real.log_one, mul_zero, zero_sub, h00, mul_one, mul_one, hf_self,
    neg_mul]

/-! ### Beilinson Regulator Pairing on Kato Units -/

/-- Additivity of the Beilinson regulator pairing of Kato's Siegel units in the weight-2 cusp
form `f`. -/
theorem beilinsonRegulatorPairing_katoSiegelCup_add_right (M N : ℕ) [NeZero M] [NeZero N]
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁)
    (f₁ f₂ : CuspForm ((GammaMN M N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁) (f₁ + f₂) =
      beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁) f₁ +
      beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁) f₂ :=
  beilinsonRegulatorPairing_add_right
    (gammaMNUnitLeft_ne_zero_ne_infty M N hc6 a₀ ha₀ hca₀)
    (gammaMNUnitRight_ne_zero_ne_infty M N hd6 a₁ ha₁ hca₁) f₁ f₂

/-- `ℂ`-linearity of the Beilinson regulator pairing of Kato's Siegel units in the weight-2 cusp
form `f`. -/
theorem beilinsonRegulatorPairing_katoSiegelCup_smul_right (M N : ℕ) [NeZero M] [NeZero N]
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (a₀ a₁ : ℤ)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hca₁ : ¬ (N : ℤ) ∣ d * a₁)
    (z : ℂ) (f : CuspForm ((GammaMN M N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁) (z • f) =
      z * beilinsonRegulatorPairing
        (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
        (gammaMNUnitRight M N hd6 a₁ ha₁ hca₁) f :=
  beilinsonRegulatorPairing_smul_right _ _ z f

/-- Pullback compatibility of the Beilinson regulator pairing of Kato's Siegel units under a level
inclusion `M₁ ∣ M₂`, `N₁ ∣ N₂`. -/
theorem beilinsonRegulatorPairing_katoSiegelCup_comap {M₁ M₂ N₁ N₂ : ℕ}
    [NeZero M₁] [NeZero N₁] [NeZero M₂] [NeZero N₂]
    (hM : M₁ ∣ M₂) (hN : N₁ ∣ N₂) {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6)
    (a₀ a₁ : ℤ) (ha₀ : ¬ (M₁ : ℤ) ∣ a₀) (hca₀ : ¬ (M₁ : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N₁ : ℤ) ∣ a₁) (hca₁ : ¬ (N₁ : ℤ) ∣ d * a₁)
    (f : CuspForm ((GammaMN M₁ N₁).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    beilinsonRegulatorPairing
        (Units.map (gammaMNComap hM hN).toMonoidHom (gammaMNUnitLeft M₁ N₁ hc6 a₀ ha₀ hca₀))
        (Units.map (gammaMNComap hM hN).toMonoidHom (gammaMNUnitRight M₁ N₁ hd6 a₁ ha₁ hca₁))
        (CuspForm.restrict (Subgroup.map_mono (f := Matrix.SpecialLinearGroup.mapGL ℝ)
          (GammaMN_le_GammaMN_of_dvd hM hN)) f) =
      ((GammaMN M₂ N₂).withCenter.relIndex (GammaMN M₁ N₁).withCenter : ℂ) *
        beilinsonRegulatorPairing
          (gammaMNUnitLeft M₁ N₁ hc6 a₀ ha₀ hca₀)
          (gammaMNUnitRight M₁ N₁ hd6 a₁ ha₁ hca₁) f := by
  rw [gammaMNComap_def]
  exact beilinsonRegulatorPairing_comap
    (GammaMN_map_sl2zToPSL2R_le_of_dvd hM hN)
    (Subgroup.map_mono (f := Matrix.SpecialLinearGroup.mapGL ℝ) (GammaMN_le_GammaMN_of_dvd hM hN))
    _ _ f

private theorem katoSiegelCup_levelThree_witness :
    let hc : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    let ha : ¬ (3 : ℤ) ∣ 1 := by decide
    let hca : ¬ (3 : ℤ) ∣ 5 * 1 := by decide
    let D := TauCeti.cuspDatumInftyGamma 3
    let E : ((GammaMN 3 3).map sl2zToPSL2R).CuspDatum :=
      { cusp := D.cusp
        scaling := D.scaling
        generator := ⟨D.generator.1, Subgroup.map_mono (f := sl2zToPSL2R)
          (GammaMN_self 3).ge D.generator.2⟩
        width := D.width
        width_pos := D.width_pos
        zpowers_generator := by
          have heq : (GammaMN 3 3).map sl2zToPSL2R =
              (_root_.CongruenceSubgroup.Gamma 3).map sl2zToPSL2R :=
            congrArg _ (GammaMN_self 3)
          ext ⟨x, hx⟩
          simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
          have hstab := D.zpowers_generator
          have hx' : x ∈ (_root_.CongruenceSubgroup.Gamma 3).map sl2zToPSL2R := heq ▸ hx
          have h := SetLike.ext_iff.mp hstab ⟨x, hx'⟩
          simpa [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff] using h
        scaling_mul_generator_mul_inv := D.scaling_mul_generator_mul_inv }
    cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) = 24 * Real.log 3 ∧
      cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) ≠ 0 ∧
      (let _instAlg : Algebra
          (MeromorphicFunction ((GammaMN 1 3).map sl2zToPSL2R).CompactifiedQuotient)
          (MeromorphicFunction ((GammaMN 3 3).map sl2zToPSL2R).CompactifiedQuotient) :=
        (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono (f := sl2zToPSL2R) (GammaMN_le_GammaMN_of_dvd
            (one_dvd 3) (dvd_refl 3)))).toRingHom.toAlgebra
      Module.finrank
        (MeromorphicFunction ((GammaMN 1 3).map sl2zToPSL2R).CompactifiedQuotient)
        (MeromorphicFunction ((GammaMN 3 3).map sl2zToPSL2R).CompactifiedQuotient) = 3) := by
  intro hc ha hca D E
  have hle3 : _root_.CongruenceSubgroup.Gamma 3 ≤ GammaMN 3 3 := (GammaMN_self 3).ge
  have hσ : E.scaling = 1 := TauCeti.cuspDatumInftyGamma_scaling 3
  have hw : E.width = 3 := TauCeti.cuspDatumInftyGamma_width 3
  have hcalc := cuspLogRegulator_katoSiegelCup_infty_eval (M := 3) (N := 3) E hσ hc hc
    (by decide) (by decide) ha hca ha hca
  have hfract53 : Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 / 3 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  have hord_eval : -((E.width / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
      bernoulliFun 2 (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) -
      bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))))) = 2 := by
    rw [hw, hfract53, bernoulliFun_two, bernoulliFun_two]
    norm_num
  have hsin1 : Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    simp [Real.sin_pi_div_three]
  have hsin5 : Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) =
      -(Real.sqrt 3 / 2) := by
    have h53 : Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) =
        2 * Real.pi - Real.pi / 3 := by push_cast; ring
    rw [h53, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hlog_eval : Real.log ((2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|) ^
        ((5 : ℤ).natAbs ^ 2) /
      (2 * |Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|)) =
      12 * Real.log 3 := by
    rw [hsin1, hsin5, abs_neg, abs_of_nonneg (by positivity)]
    have hval : 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 := by ring
    rw [hval]
    have hpos : Real.sqrt 3 ≠ 0 := by positivity
    have h25 : (5 : ℤ).natAbs ^ 2 = 25 := by decide
    rw [h25, pow_succ, mul_div_cancel_right₀ _ hpos, Real.log_pow, Real.log_sqrt (by norm_num)]
    push_cast
    ring
  have hreg : cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) =
      24 * Real.log 3 := by
    rw [hcalc, hord_eval, hlog_eval]
    ring
  have hne : cuspLogRegulator E (katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca) ≠ 0 := by
    rw [hreg]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  refine ⟨hreg, hne, ?_⟩
  dsimp only
  rw [finrank_meromorphicFunction_of_le (K := 3) hle3
    (GammaMN_le_GammaMN_of_dvd (one_dvd 3) (dvd_refl 3)),
    GammaMN_self, GammaMN_one_left]
  have hnot1 : (-1 : SL(2, ℤ)) ∉ Gamma1 3 := by
    rw [neg_one_mem_Gamma1_iff]; decide
  have hnot3 : (-1 : SL(2, ℤ)) ∉ _root_.CongruenceSubgroup.Gamma 3 := by
    rw [neg_one_mem_Gamma_iff]; decide
  have hi3 : (_root_.CongruenceSubgroup.Gamma 3).withCenter.index = 12 := by
    have h := Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem hnot3
    rw [index_Gamma_three] at h; omega
  have hi1 : (Gamma1 3).withCenter.index = 4 := by
    have h := Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem hnot1
    have hG1 : (Gamma1 3).index = 8 := by
      rw [Gamma1_index, Gamma0_prime_index (p := 3)]
      · have hphi : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
        rw [hphi]
      · exact Nat.prime_three
    rw [hG1] at h; omega
  have hwc_le : (_root_.CongruenceSubgroup.Gamma 3).withCenter ≤ (Gamma1 3).withCenter :=
    Subgroup.withCenter_le_iff.mpr
      ⟨(Gamma_le_Gamma1 3).trans (Gamma1 3).le_withCenter, (Gamma1 3).center_le_withCenter⟩
  have hmul := Subgroup.relIndex_mul_index hwc_le
  rw [hi1, hi3] at hmul; omega

end PaperLib.NumberTheory.ModularForms

end
