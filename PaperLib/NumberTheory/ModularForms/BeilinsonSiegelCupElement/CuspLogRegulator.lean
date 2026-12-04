/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SiegelLaurentSeries
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Cusp Log-Regulator on Modular Curves

This module constructs the non-archimedean cusp log-regulator
`PaperLib.NumberTheory.ModularForms.cuspLogRegulator` from Milnor `K₂` of the function field of a
modular curve `X_H` to `ℝ` via Laurent `q`-expansion and the discrete-valuation tame symbol, proves
the valuation-and-leading-coefficient formula
`PaperLib.NumberTheory.ModularForms.cuspLogRegulator_symbol₂`, establishes pullback functoriality
`PaperLib.NumberTheory.ModularForms.cuspLogRegulator_comap`, evaluates the regulator on smoothed
Siegel units via `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_smoothedSiegelUnit`, and
computes the explicit cyclotomic leading-coefficient norms
`PaperLib.NumberTheory.ModularForms.norm_cyclotomicAway_one_sub_zeta_zpow` and
`PaperLib.NumberTheory.ModularForms.smoothedSiegelLaurentSeries_coeff_order_zero_norm`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator`: the cusp log-regulator
  `MilnorKGroup (MeromorphicFunction X_H) 2 →+ ℝ` at a cusp datum `D`.

## Main results

* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_symbol₂_eq_tameSymbol`: evaluation of
  `cuspLogRegulator` on a Steinberg symbol `{u₁, u₂}` via `TauCeti.tameSymbol`.
* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_symbol₂`: explicit
  valuation-and-leading-coefficient formula
  `ord_D(u₂) · log ‖lc_D(u₁)‖ - ord_D(u₁) · log ‖lc_D(u₂)‖`.
* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_comap`: pullback functoriality along
  finite-index subgroup inclusions `Δ ≤ H`.
* `PaperLib.NumberTheory.ModularForms.cuspLogRegulator_smoothedSiegelUnit`:
  evaluation on a pair of smoothed Siegel units via explicit cyclotomic Laurent series.
* `PaperLib.NumberTheory.ModularForms.norm_cyclotomicAway_one_sub_zeta_zpow`,
  `PaperLib.NumberTheory.ModularForms.smoothedSiegelLaurentSeries_coeff_order_zero_norm`:
  exact trigonometric norms of leading cyclotomic terms for smoothed Siegel units.

## References

* [A. A. Beilinson, *Higher regulators and values of L-functions*][beilinson1985] (1985),
  J. Soviet Math. 30, 2036--2070.
* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

public section

open scoped Complex MatrixGroups ModularForm UpperHalfPlane
open Complex
open TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient

namespace PaperLib.NumberTheory.ModularForms

private noncomputable def residueLogHom :
    (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ →* Multiplicative ℝ where
  toFun z := Multiplicative.ofAdd
    (Real.log ‖(PowerSeries.residueFieldOfPowerSeries (z : IsLocalRing.ResidueField _) : ℂ)‖)
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, Complex.norm_mul]
    have hx : ‖(PowerSeries.residueFieldOfPowerSeries (x : IsLocalRing.ResidueField _) : ℂ)‖ ≠
        0 := by
      rw [norm_ne_zero_iff]
      intro h0
      exact x.ne_zero (PowerSeries.residueFieldOfPowerSeries.injective (h0.trans (map_zero _).symm))
    have hy : ‖(PowerSeries.residueFieldOfPowerSeries (y : IsLocalRing.ResidueField _) : ℂ)‖ ≠
        0 := by
      rw [norm_ne_zero_iff]
      intro h0
      exact y.ne_zero (PowerSeries.residueFieldOfPowerSeries.injective (h0.trans (map_zero _).symm))
    rw [Real.log_mul hx hy, ofAdd_add]

/-- The cusp log-regulator `MilnorKGroup (MeromorphicFunction X_H) 2 →+ ℝ` at a cusp datum `D`
of `H.map sl2zToPSL2R`, defined by composing Laurent `q`-expansion at `D`, the tame symbol on
`ℂ⸨X⸩` relative to `ℂ⟦X⟧`, and `log ‖·‖` on the residue field `ℂ`. -/
noncomputable def cuspLogRegulator {H : Subgroup SL(2, ℤ)}
    (D : (H.map sl2zToPSL2R).CuspDatum) :
    MilnorKTheory.MilnorKGroup (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) 2 →+
      ℝ :=
  let φ :
      Multiplicative (MilnorKTheory.MilnorKGroup (LaurentSeries ℂ) 2) →* Multiplicative ℝ :=
    residueLogHom.comp (MilnorKTheory.tameHom (PowerSeries ℂ) (LaurentSeries ℂ))
  AddMonoidHom.comp
    { toFun := fun x ↦ Multiplicative.toAdd (φ (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
    (MilnorKTheory.MilnorKGroup.map 2 (laurentQExpansion D).toRingHom)

/-- Unfolding lemma for `cuspLogRegulator`. -/
theorem cuspLogRegulator_def {H : Subgroup SL(2, ℤ)}
    (D : (H.map sl2zToPSL2R).CuspDatum)
    (x : MilnorKTheory.MilnorKGroup
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) 2) :
    cuspLogRegulator D x =
      Real.log ‖(PowerSeries.residueFieldOfPowerSeries
        ((MilnorKTheory.tameHom (PowerSeries ℂ) (LaurentSeries ℂ)
          (Multiplicative.ofAdd (MilnorKTheory.MilnorKGroup.map 2
            (laurentQExpansion D).toRingHom x)) :
            (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
          IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ := by
  rfl

/-- Evaluation of `cuspLogRegulator` on a Steinberg symbol `{u₁, u₂}` via `TauCeti.tameSymbol`. -/
theorem cuspLogRegulator_symbol₂_eq_tameSymbol {H : Subgroup SL(2, ℤ)}
    (D : (H.map sl2zToPSL2R).CuspDatum)
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    cuspLogRegulator D (MilnorKTheory.symbol₂ u₁ u₂) =
      Real.log ‖(PowerSeries.residueFieldOfPowerSeries
        ((TauCeti.tameSymbol (PowerSeries ℂ) (LaurentSeries ℂ)
          (Units.map (laurentQExpansion D).toMonoidHom u₁)
          (Units.map (laurentQExpansion D).toMonoidHom u₂) :
            (IsLocalRing.ResidueField (PowerSeries ℂ))ˣ) :
          IsLocalRing.ResidueField (PowerSeries ℂ)) : ℂ)‖ := by
  rw [cuspLogRegulator_def, MilnorKTheory.MilnorKGroup.map_symbol₂]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [MilnorKTheory.tameHom_ofAdd_symbol₂]
  rfl

private theorem laurentSeries_unit_decomp (f : (LaurentSeries ℂ)ˣ) :
    ∃ (p : (PowerSeries ℂ)ˣ) (hX : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
        PowerSeries.X ≠ 0),
      (p : PowerSeries ℂ) = (f : LaurentSeries ℂ).powerSeriesPart ∧
      f = Units.map (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) :
            PowerSeries ℂ →* LaurentSeries ℂ) p *
          Units.mk0 (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X) hX ^
            (f : LaurentSeries ℂ).order := by
  have hf0 : (f : LaurentSeries ℂ) ≠ 0 := f.ne_zero
  have hc0 : PowerSeries.constantCoeff (f : LaurentSeries ℂ).powerSeriesPart ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf0
  have hp_unit : IsUnit (f : LaurentSeries ℂ).powerSeriesPart :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hX : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X ≠ 0 := by
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  refine ⟨hp_unit.unit, hX, rfl, ?_⟩
  ext1
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_map, Units.val_mk0,
    IsUnit.unit_spec, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X,
    ← RatFunc.single_zpow, mul_comm]
  change _ = HahnSeries.single _ (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ _
  rw [LaurentSeries.single_order_mul_powerSeriesPart]

private theorem residueFieldOfPowerSeries_residue (p : PowerSeries ℂ) :
    PowerSeries.residueFieldOfPowerSeries (IsLocalRing.residue (PowerSeries ℂ) p) =
      PowerSeries.constantCoeff p := by
  rfl

/-- Explicit valuation-and-leading-coefficient formula for `cuspLogRegulator D (symbol₂ u₁ u₂)`:
`ord_D(u₂) · log ‖lc_D(u₁)‖ - ord_D(u₁) · log ‖lc_D(u₂)‖`. -/
theorem cuspLogRegulator_symbol₂ {H : Subgroup SL(2, ℤ)}
    (D : (H.map sl2zToPSL2R).CuspDatum)
    (u₁ u₂ : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
    let f₁ := laurentQExpansion D (u₁ : MeromorphicFunction _)
    let f₂ := laurentQExpansion D (u₂ : MeromorphicFunction _)
    cuspLogRegulator D (MilnorKTheory.symbol₂ u₁ u₂) =
      (f₂.order : ℝ) * Real.log ‖f₁.coeff f₁.order‖ -
        (f₁.order : ℝ) * Real.log ‖f₂.coeff f₂.order‖ := by
  intro f₁ f₂
  let a₁ : (LaurentSeries ℂ)ˣ := Units.map (laurentQExpansion D).toMonoidHom u₁
  let a₂ : (LaurentSeries ℂ)ˣ := Units.map (laurentQExpansion D).toMonoidHom u₂
  obtain ⟨p₁, hX, hp₁, ha₁⟩ := laurentSeries_unit_decomp a₁
  obtain ⟨p₂, _, hp₂, ha₂⟩ := laurentSeries_unit_decomp a₂
  have htame := TauCeti.tameSymbol_of_irreducible (R := PowerSeries ℂ) (K := LaurentSeries ℂ)
    PowerSeries.irreducible_X hX (u := p₁) (w := p₂) (α := f₁.order) (β := f₂.order) ha₁ ha₂
  rw [cuspLogRegulator_symbol₂_eq_tameSymbol, htame]
  have h1 : (a₁ : LaurentSeries ℂ) = f₁ := rfl
  have h2 : (a₂ : LaurentSeries ℂ) = f₂ := rfl
  have hc₁ : PowerSeries.constantCoeff (p₁ : PowerSeries ℂ) = f₁.coeff f₁.order := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp₁, h1,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
  have hc₂ : PowerSeries.constantCoeff (p₂ : PowerSeries ℂ) = f₂.coeff f₂.order := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp₂, h2,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
  have hf₁0 : f₁ ≠ 0 := by rw [← h1]; exact a₁.ne_zero
  have hf₂0 : f₂ ≠ 0 := by rw [← h2]; exact a₂.ne_zero
  have hc₁0 : f₁.coeff f₁.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf₁0
  have hc₂0 : f₂.coeff f₂.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf₂0
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_neg, Units.val_one, Units.coe_map, MonoidHom.coe_ofClass, map_mul,
    map_zpow₀, map_neg, map_one, residueFieldOfPowerSeries_residue]
  rw [hc₁, hc₂]
  simp only [Complex.norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hn₁ : 0 < ‖f₁.coeff f₁.order‖ := norm_pos_iff.mpr hc₁0
  have hn₂ : 0 < ‖f₂.coeff f₂.order‖ := norm_pos_iff.mpr hc₂0
  rw [Real.log_mul (zpow_ne_zero _ hn₁.ne') (zpow_ne_zero _ hn₂.ne'), Real.log_zpow,
    Real.log_zpow]
  push_cast
  ring

/-- Functoriality of `cuspLogRegulator` under finite-index inclusion `Δ ≤ H`: pulling back
along `Subgroup.compactifiedQuotientComap` multiplies the cusp regulator by the ramification index
`d = D.width / E.width`. -/
theorem cuspLogRegulator_comap {Δ H : Subgroup SL(2, ℤ)}
    (h : Δ.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)
    (D : (Δ.map sl2zToPSL2R).CuspDatum) (E : (H.map sl2zToPSL2R).CuspDatum)
    (hσ : D.scaling = E.scaling) {d : ℕ+} (hw : D.width = d * E.width)
    (x : MilnorKTheory.MilnorKGroup
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) 2) :
    cuspLogRegulator D
        (MilnorKTheory.MilnorKGroup.map 2 (Subgroup.compactifiedQuotientComap h).toRingHom x) =
      (d : ℝ) * cuspLogRegulator E x := by
  let L :
      MilnorKTheory.MilnorKGroup (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) 2
        →+ ℝ :=
    (cuspLogRegulator D).comp
      (MilnorKTheory.MilnorKGroup.map 2 (Subgroup.compactifiedQuotientComap h).toRingHom)
  let R :
      MilnorKTheory.MilnorKGroup (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) 2
        →+ ℝ :=
    (AddMonoidHom.mulLeft (d : ℝ)).comp (cuspLogRegulator E)
  suffices hLR : L = R from DFunLike.congr_fun hLR x
  refine MilnorKTheory.hom_ext_symbol₂ fun u₁ u₂ ↦ ?_
  dsimp only [L, R, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [MilnorKTheory.MilnorKGroup.map_symbol₂, cuspLogRegulator_symbol₂ D,
    cuspLogRegulator_symbol₂ E]
  have hmap (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
      laurentQExpansion D (Subgroup.compactifiedQuotientComap h (u : MeromorphicFunction _)) =
        LaurentSeries.expand ℂ d (laurentQExpansion E (u : MeromorphicFunction _)) :=
    laurentQExpansion_compactifiedQuotientComap h (D := D) (E := E) hσ hw _
  simp only [Units.coe_map]
  change
    ((laurentQExpansion D
        (Subgroup.compactifiedQuotientComap h (u₂ : MeromorphicFunction _))).order : ℝ) *
      Real.log ‖(laurentQExpansion D
        (Subgroup.compactifiedQuotientComap h (u₁ : MeromorphicFunction _))).coeff
        (laurentQExpansion D
          (Subgroup.compactifiedQuotientComap h (u₁ : MeromorphicFunction _))).order‖ -
    ((laurentQExpansion D
        (Subgroup.compactifiedQuotientComap h (u₁ : MeromorphicFunction _))).order : ℝ) *
      Real.log ‖(laurentQExpansion D
        (Subgroup.compactifiedQuotientComap h (u₂ : MeromorphicFunction _))).coeff
        (laurentQExpansion D
          (Subgroup.compactifiedQuotientComap h (u₂ : MeromorphicFunction _))).order‖ =
      (d : ℝ) * _
  rw [hmap u₁, hmap u₂,
    ← HahnSeries.leadingCoeff_eq, ← HahnSeries.leadingCoeff_eq,
    LaurentSeries.order_expand, LaurentSeries.order_expand,
    LaurentSeries.leadingCoeff_expand, LaurentSeries.leadingCoeff_expand,
    HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq]
  push_cast
  ring

/-- Evaluation of `cuspLogRegulator` on a pair of smoothed Siegel units at a cusp datum `D` with
`D.scaling = 1` and `D.width = N`. -/
theorem cuspLogRegulator_smoothedSiegelUnit {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    (D : (H.map sl2zToPSL2R).CuspDatum) (N : ℕ) [NeZero N]
    (hσ : D.scaling = 1) (hw : D.width = N)
    {c₁ c₂ : ℤ} (hc₁ : IsCoprime c₁ 6) (hc₂ : IsCoprime c₂ 6)
    {a₀ a₁ b₀ b₁ : ℤ} (ha₀_lo : 0 ≤ a₀) (ha₀_hi : a₀ < N)
    (hb₀_lo : 0 ≤ b₀) (hb₀_hi : b₀ < N)
    (hr₁ : ∀ s : Fin 2 → ℤ, ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ))
    (hcr₁ : ∀ s : Fin 2 → ℤ, c₁ • ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ))
    (hinv₁ : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₁ ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] ↑(γ • τ) =
        smoothedSiegelFunction c₁ ![(a₀ : ℝ) / N, (a₁ : ℝ) / N] τ)
    (hr₂ : ∀ s : Fin 2 → ℤ, ![(b₀ : ℝ) / N, (b₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ))
    (hcr₂ : ∀ s : Fin 2 → ℤ, c₂ • ![(b₀ : ℝ) / N, (b₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ))
    (hinv₂ : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c₂ ![(b₀ : ℝ) / N, (b₁ : ℝ) / N] ↑(γ • τ) =
        smoothedSiegelFunction c₂ ![(b₀ : ℝ) / N, (b₁ : ℝ) / N] τ) :
    let u₁ := smoothedSiegelUnit hr₁ hcr₁ hinv₁
    let u₂ := smoothedSiegelUnit hr₂ hcr₂ hinv₂
    let L₁ := HahnSeries.mapRingHom (cyclotomicAwayToComplex N)
      (smoothedSiegelLaurentSeries N c₁ a₀ a₁)
    let L₂ := HahnSeries.mapRingHom (cyclotomicAwayToComplex N)
      (smoothedSiegelLaurentSeries N c₂ b₀ b₁)
    cuspLogRegulator D (MilnorKTheory.symbol₂ u₁ u₂) =
      (L₂.order : ℝ) * Real.log ‖L₁.coeff L₁.order‖ -
        (L₁.order : ℝ) * Real.log ‖L₂.coeff L₂.order‖ := by
  intro u₁ u₂ L₁ L₂
  rw [cuspLogRegulator_symbol₂ D u₁ u₂]
  have hq₁ : laurentQExpansion D (u₁ : MeromorphicFunction _) = L₁ :=
    (map_smoothedSiegelLaurentSeries_eq_cuspDatum_laurentQExpansion D N hσ hw hc₁
      ha₀_lo ha₀_hi hr₁ hcr₁ hinv₁).symm
  have hq₂ : laurentQExpansion D (u₂ : MeromorphicFunction _) = L₂ :=
    (map_smoothedSiegelLaurentSeries_eq_cuspDatum_laurentQExpansion D N hσ hw hc₂
      hb₀_lo hb₀_hi hr₂ hcr₂ hinv₂).symm
  rw [hq₁, hq₂]

private theorem complexEmbedding_zetaUnit_zpow (N : ℕ) [NeZero N] (a : ℤ) :
    TauCeti.Cyclotomic.complexEmbedding
        ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N) =
      cexp (2 * Real.pi * Complex.I / N) ^ a := by
  change ((Units.map TauCeti.Cyclotomic.complexEmbedding.toMonoidHom
      (zetaUnit N ^ a) : ℂˣ) : ℂ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]
  change TauCeti.Cyclotomic.complexEmbedding (zetaUnit N : TauCeti.Cyclotomic N) ^ a = _
  rw [coe_zetaUnit, TauCeti.Cyclotomic.complexEmbedding_zeta, TauCeti.Cyclotomic.complexRoot_def]

/-- Exact trigonometric norm of `1 - ζ_N^a` in `ℂ` via `cyclotomicAwayToComplex N`. -/
theorem norm_cyclotomicAway_one_sub_zeta_zpow (N : ℕ) [NeZero N] (a : ℤ) :
    ‖cyclotomicAwayToComplex N
        (algebraMap (TauCeti.Cyclotomic N) (Localization.Away (N : TauCeti.Cyclotomic N))
          (1 - ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)))‖ =
      2 * |Real.sin (Real.pi * (a : ℝ) / N)| := by
  rw [cyclotomicAwayToComplex_algebraMap, map_sub, map_one, complexEmbedding_zetaUnit_zpow]
  have harg : (cexp (2 * Real.pi * Complex.I / N)) ^ a =
      cexp (2 * ((Real.pi * (a : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [harg]
  have hexp : 1 - cexp (2 * ((Real.pi * (a : ℝ) / N : ℝ) : ℂ) * Complex.I) =
      cexp (((Real.pi * (a : ℝ) / N : ℝ) : ℂ) * Complex.I) *
        (-2 * Complex.I * Complex.sin ((Real.pi * (a : ℝ) / N : ℝ) : ℂ)) := by
    rw [Complex.sin]
    have hsimp (z : ℂ) : -2 * Complex.I * (z * Complex.I / 2) = z := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -z * hI
    rw [hsimp, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    simp only [neg_mul, add_neg_cancel, Complex.exp_zero]
    congr 2
    ring
  rw [hexp, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_mul,
    Complex.norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_cyclotomicAway_zeta_zpow (N : ℕ) [NeZero N] (a : ℤ) :
    ‖cyclotomicAwayToComplex N
        (algebraMap (TauCeti.Cyclotomic N) (Localization.Away (N : TauCeti.Cyclotomic N))
          ((zetaUnit N ^ a : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N))‖ = 1 := by
  rw [cyclotomicAwayToComplex_algebraMap, complexEmbedding_zetaUnit_zpow, norm_zpow]
  have h1 : ‖cexp (2 * Real.pi * Complex.I / N)‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I / N = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_zpow]

private theorem constantCoeff_invOfUnit_eq {R : Type*} [CommRing R] (f : PowerSeries R)
    (u : Rˣ) (hf : PowerSeries.constantCoeff f = (u : R)) :
    PowerSeries.constantCoeff (by
      classical
      exact if h : IsUnit (PowerSeries.constantCoeff f) then
        PowerSeries.invOfUnit f h.unit else 0) = ((u⁻¹ : Rˣ) : R) := by
  have hu : IsUnit (PowerSeries.constantCoeff f) := hf ▸ u.isUnit
  rw [dite_eq_left_of_eq_true (eq_true hu), PowerSeries.constantCoeff_invOfUnit]
  have heq' : (IsUnit.unit (of_eq_true (eq_true hu))) = u :=
    Units.ext ((IsUnit.unit_spec _).trans hf)
  rw [heq']

/-- Exact order and trigonometric leading-coefficient norm of the complexified smoothed Siegel
Laurent series `smoothedSiegelLaurentSeries N c 0 a₁`. -/
theorem smoothedSiegelLaurentSeries_coeff_order_zero_norm (N : ℕ) [NeZero N]
    {c a₁ : ℤ} (hc : ¬ (N : ℤ) ∣ a₁) (hca : ¬ (N : ℤ) ∣ c * a₁) :
    let L := HahnSeries.mapRingHom (cyclotomicAwayToComplex N)
      (smoothedSiegelLaurentSeries N c 0 a₁)
    L.order = smoothedSiegelOrder N c 0 ∧
      ‖L.coeff L.order‖ =
        (2 * |Real.sin (Real.pi * (a₁ : ℝ) / N)|) ^ (c.natAbs ^ 2) /
          (2 * |Real.sin (Real.pi * ((c * a₁ : ℤ) : ℝ) / N)|) := by
  intro L
  let R := Localization.Away (N : TauCeti.Cyclotomic N)
  let ι := algebraMap (TauCeti.Cyclotomic N) R
  have hord0 : (smoothedSiegelLaurentSeries N c 0 a₁).coeff (smoothedSiegelOrder N c 0) =
      PowerSeries.constantCoeff (smoothedSiegelPowerSeries N c 0 a₁) := by
    rw [smoothedSiegelLaurentSeries_def, HahnSeries.coeff_single_mul, sub_self, one_mul,
      PowerSeries.coeff_coe, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (lt_irrefl _)),
      Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hc0_ps : PowerSeries.constantCoeff (smoothedSiegelPowerSeries N c 0 a₁) =
      let p₀ : ℤ := (c * 0).ediv N
      let e : ℤ := p₀ * c * a₁ - (c * (c - 1) / 2) * a₁
      let u₁ : Rˣ := Units.map ι.toMonoidHom (zetaUnit N ^ a₁)
      let pref : R := (((-1 : Rˣ) ^ p₀ : Rˣ) : R) *
        ι ((zetaUnit N ^ e : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N)
      pref * (1 - (u₁ : R)) ^ (c.natAbs ^ 2) *
        ((((isUnit_one_sub_zeta_zpow_away N (a := c * a₁) hca).unit)⁻¹ : Rˣ) : R) := by
    rw [smoothedSiegelPowerSeries_def]
    dsimp only
    have hem : (c * 0).emod N = 0 := show (c * 0) % (N : ℤ) = 0 by simp
    have hden : PowerSeries.constantCoeff
        ((1 - PowerSeries.C (Units.map ι.toMonoidHom (zetaUnit N ^ (c * a₁)) : R) *
            PowerSeries.X ^ ((c * 0).emod N).toNat) *
          qProdSeries N ((c * 0).emod N).toNat
            (Units.map ι.toMonoidHom (zetaUnit N ^ (c * a₁)))) =
        ((isUnit_one_sub_zeta_zpow_away N (a := c * a₁) hca).unit : R) := by
      rw [hem, Int.toNat_zero, pow_zero, mul_one, map_mul, constantCoeff_qProdSeries (NeZero.pos N),
        mul_one, map_sub, map_one, PowerSeries.constantCoeff_C, IsUnit.unit_spec, Units.coe_map]
      change 1 - ι ((zetaUnit N ^ (c * a₁) : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N) = _
      rw [← map_one ι, ← map_sub]
    have hinv := constantCoeff_invOfUnit_eq _ _ hden
    dsimp only [R, ι] at hinv
    conv_lhs =>
      rw [map_mul, hinv]
      simp only [mul_zero, hem, Int.toNat_zero, pow_zero, mul_one,
        map_mul, map_pow, map_sub, map_one, PowerSeries.constantCoeff_C,
        constantCoeff_qProdSeries (NeZero.pos N)]
    simp only [mul_zero]
    dsimp only [R, ι]
    congr 3
    exact Units.ext (by simp only [IsUnit.unit_spec, map_sub, map_one])
  have hlc_ne : cyclotomicAwayToComplex N
      (PowerSeries.constantCoeff (smoothedSiegelPowerSeries N c 0 a₁)) ≠ 0 := by
    have hlu : IsUnit (PowerSeries.constantCoeff (smoothedSiegelPowerSeries N c 0 a₁)) := by
      rw [hc0_ps]
      refine IsUnit.mul (IsUnit.mul ((Units.isUnit _).mul ((Units.isUnit _).map ι))
        (IsUnit.pow _ ?_)) (Units.isUnit _)
      rw [Units.coe_map]
      change IsUnit (1 - ι ((zetaUnit N ^ a₁ : (TauCeti.Cyclotomic N)ˣ) :
        TauCeti.Cyclotomic N))
      rw [← map_one ι, ← map_sub]
      exact isUnit_one_sub_zeta_zpow_away N hc
    exact (hlu.map (cyclotomicAwayToComplex N)).ne_zero
  have hL_ord_ge : smoothedSiegelOrder N c 0 ≤ L.order := by
    by_contra hlt
    push Not at hlt
    have hnz : L.coeff L.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr (by
      intro h0
      have hL0 : L.coeff (smoothedSiegelOrder N c 0) = 0 := by simp [h0]
      simp only [L, HahnSeries.coeff_mapRingHom, hord0] at hL0
      exact hlc_ne hL0)
    have hcoeff0 : (smoothedSiegelLaurentSeries N c 0 a₁).coeff L.order = 0 := by
      rw [smoothedSiegelLaurentSeries_def, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe,
        ite_eq_left_iff.mpr (fun hge ↦ absurd hge (by omega)), mul_zero]
    have hLcoeff0 : L.coeff L.order = 0 := by
      simp [L, hcoeff0]
    exact hnz hLcoeff0
  have hL_ord_le : L.order ≤ smoothedSiegelOrder N c 0 := by
    refine HahnSeries.order_le_of_coeff_ne_zero ?_
    simp only [L, HahnSeries.coeff_mapRingHom, hord0]
    exact hlc_ne
  have hL_ord : L.order = smoothedSiegelOrder N c 0 := le_antisymm hL_ord_le hL_ord_ge
  refine ⟨hL_ord, ?_⟩
  rw [hL_ord]
  simp only [L, HahnSeries.coeff_mapRingHom, hord0, hc0_ps]
  have hp₀ : (c * 0).ediv N = 0 := show (c * 0) / (N : ℤ) = 0 by simp
  simp only [hp₀, zero_mul, zero_sub, zpow_zero, Units.val_one, one_mul, map_mul, map_pow]
  have hnorm_pref : ‖cyclotomicAwayToComplex N
      (ι ((zetaUnit N ^ (-(c * (c - 1) / 2 * a₁)) : (TauCeti.Cyclotomic N)ˣ) :
        TauCeti.Cyclotomic N))‖ = 1 := norm_cyclotomicAway_zeta_zpow N _
  have hnorm_num : ‖cyclotomicAwayToComplex N
      (1 - (Units.map ι.toMonoidHom (zetaUnit N ^ a₁) : R))‖ =
      2 * |Real.sin (Real.pi * (a₁ : ℝ) / N)| := by
    rw [Units.coe_map]
    change ‖cyclotomicAwayToComplex N
      (1 - ι ((zetaUnit N ^ a₁ : (TauCeti.Cyclotomic N)ˣ) : TauCeti.Cyclotomic N))‖ = _
    rw [← map_one ι, ← map_sub]
    exact norm_cyclotomicAway_one_sub_zeta_zpow N a₁
  have hnorm_den : ‖cyclotomicAwayToComplex N
      ((((isUnit_one_sub_zeta_zpow_away N hca).unit)⁻¹ : Rˣ) : R)‖ =
      (2 * |Real.sin (Real.pi * ((c * a₁ : ℤ) : ℝ) / N)|)⁻¹ := by
    have hinv : cyclotomicAwayToComplex N
        ((((isUnit_one_sub_zeta_zpow_away N hca).unit)⁻¹ : Rˣ) : R) =
        (cyclotomicAwayToComplex N
          ((isUnit_one_sub_zeta_zpow_away N hca).unit : R))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    rw [hinv, norm_inv, IsUnit.unit_spec, norm_cyclotomicAway_one_sub_zeta_zpow N (c * a₁)]
  rw [Complex.norm_mul, Complex.norm_mul, hnorm_pref, one_mul, Complex.norm_pow, hnorm_num,
    hnorm_den, ← div_eq_mul_inv]

/-- Identifying the order of `smoothedSiegelLaurentSeries` with `smoothedSiegelOrder` whenever the
leading coefficient at `smoothedSiegelOrder N c a₀` is nonzero. -/
theorem order_smoothedSiegelLaurentSeries_eq {N : ℕ} [NeZero N] {c a₀ a₁ : ℤ}
    (hne : (smoothedSiegelLaurentSeries N c a₀ a₁).coeff (smoothedSiegelOrder N c a₀) ≠ 0) :
    (smoothedSiegelLaurentSeries N c a₀ a₁).order = smoothedSiegelOrder N c a₀ := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne) ?_
  by_contra hlt
  push Not at hlt
  have h0 : (smoothedSiegelLaurentSeries N c a₀ a₁).coeff
      (smoothedSiegelLaurentSeries N c a₀ a₁).order = 0 := by
    conv_lhs => arg 1; rw [smoothedSiegelLaurentSeries_def]
    rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
      ite_eq_left_iff.mpr (fun hge ↦ absurd hge (by omega))]
  exact (HahnSeries.coeff_order_eq_zero.not.mpr fun hz ↦ hne (by simp [hz])) h0

/-- Mapping a Hahn series along a ring homomorphism preserves order when the leading coefficient
maps to a nonzero element. -/
theorem order_mapRingHom_eq {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {s : HahnSeries ℤ A} (hs : φ (s.coeff s.order) ≠ 0) :
    (HahnSeries.mapRingHom φ s).order = s.order := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by
    rw [HahnSeries.coeff_mapRingHom]; exact hs)) ?_
  by_contra hlt
  push Not at hlt
  have hne : (HahnSeries.mapRingHom φ s).coeff (HahnSeries.mapRingHom φ s).order ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr fun h0 ↦
      hs (by
        have hc := congrArg (fun x : HahnSeries ℤ B ↦ x.coeff s.order) h0
        simpa [HahnSeries.coeff_mapRingHom] using hc)
  have hz := HahnSeries.coeff_eq_zero_of_lt_order hlt
  rw [HahnSeries.coeff_mapRingHom, hz, map_zero] at hne
  exact hne rfl

private theorem levelThree_regulator_eval :
    let L₁ := HahnSeries.mapRingHom (cyclotomicAwayToComplex 3)
      (smoothedSiegelLaurentSeries 3 5 1 0)
    let L₂ := HahnSeries.mapRingHom (cyclotomicAwayToComplex 3)
      (smoothedSiegelLaurentSeries 3 5 0 1)
    (L₂.order : ℝ) * Real.log ‖L₁.coeff L₁.order‖ -
        (L₁.order : ℝ) * Real.log ‖L₂.coeff L₂.order‖ =
      24 * Real.log 3 := by
  intro L₁ L₂
  have hL1_ord_val : smoothedSiegelOrder 3 5 1 = -2 := by norm_num [smoothedSiegelOrder_def]
  have hL1_lc : cyclotomicAwayToComplex 3
      (PowerSeries.constantCoeff (smoothedSiegelPowerSeries 3 5 1 0)) = -1 := by
    rw [smoothedSiegelPowerSeries_def]
    dsimp only
    have hp₀ : ((5 : ℤ) * 1).ediv (3 : ℕ) = 1 := by decide
    have hb₀ : ((5 : ℤ) * 1).emod (3 : ℕ) = 2 := by decide
    have he₀ : (1 : ℤ) * 5 * 0 - 5 * (5 - 1) / 2 * 0 = 0 := by decide
    have h1 : (1 : ℤ).toNat = 1 := by decide
    have h2 : (2 : ℤ).toNat = 2 := by decide
    rw [hp₀, hb₀, he₀, h1, h2]
    have hnum : PowerSeries.constantCoeff
        ((1 - PowerSeries.C (Units.map (algebraMap (TauCeti.Cyclotomic 3)
            (Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3))).toMonoidHom
            (zetaUnit 3 ^ (0 : ℤ)) :
            Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3)) * PowerSeries.X ^ 1) *
          qProdSeries 3 1 (Units.map (algebraMap (TauCeti.Cyclotomic 3)
            (Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3))).toMonoidHom
            (zetaUnit 3 ^ (0 : ℤ)))) = 1 := by
      rw [map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
        map_pow, PowerSeries.constantCoeff_X, pow_one, mul_zero, sub_zero, one_mul,
        constantCoeff_qProdSeries (by decide)]
    have hden : PowerSeries.constantCoeff
        ((1 - PowerSeries.C (Units.map (algebraMap (TauCeti.Cyclotomic 3)
            (Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3))).toMonoidHom
            (zetaUnit 3 ^ ((5 : ℤ) * 0)) :
            Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3)) * PowerSeries.X ^ 2) *
          qProdSeries 3 2 (Units.map (algebraMap (TauCeti.Cyclotomic 3)
            (Localization.Away ((3 : ℕ) : TauCeti.Cyclotomic 3))).toMonoidHom
            (zetaUnit 3 ^ ((5 : ℤ) * 0)))) = 1 := by
      rw [map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
        map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide), mul_zero, sub_zero, one_mul,
        constantCoeff_qProdSeries (by decide)]
    have hinv := constantCoeff_invOfUnit_eq _ 1 hden
    simp only [Units.val_one, inv_one] at hinv
    rw [map_mul, map_mul, hinv, map_one, mul_one, map_mul, map_mul,
      PowerSeries.constantCoeff_C, map_pow, hnum, one_pow, map_one, mul_one,
      map_mul, zpow_one, zpow_zero, Units.val_one, map_one, map_one, mul_one, Units.val_neg,
      Units.val_one, map_neg, map_one]
  have hL1_coeff_m2 : L₁.coeff (-2) = -1 := by
    dsimp only [L₁]
    rw [HahnSeries.coeff_mapRingHom, smoothedSiegelLaurentSeries_def, hL1_ord_val,
      HahnSeries.coeff_single_mul, sub_self, one_mul, PowerSeries.coeff_coe,
      ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (lt_irrefl _)), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hL1_lc
  have hL1_coeff_lt : ∀ k : ℤ, k < -2 → L₁.coeff k = 0 := by
    intro k hk
    dsimp only [L₁]
    rw [HahnSeries.coeff_mapRingHom, smoothedSiegelLaurentSeries_def, hL1_ord_val,
      HahnSeries.coeff_single_mul, PowerSeries.coeff_coe,
      ite_eq_left_iff.mpr (fun hge ↦ absurd hge (by omega)), mul_zero, map_zero]
  have hL1_ne : L₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : HahnSeries ℤ ℂ ↦ x.coeff (-2)) h0
    rw [HahnSeries.coeff_zero, hL1_coeff_m2] at this
    norm_num at this
  have hL1_ord : L₁.order = -2 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hL1_coeff_m2]; norm_num)) ?_
    by_contra hlt
    push Not at hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hL1_ne) (hL1_coeff_lt L₁.order hlt)
  obtain ⟨_hL2_ord, hL2_norm⟩ := smoothedSiegelLaurentSeries_coeff_order_zero_norm 3
    (c := 5) (a₁ := 1) (by decide) (by decide)
  have hsin1 : Real.sin (Real.pi * ((1 : ℤ) : ℝ) / 3) = Real.sqrt 3 / 2 := by
    simp [Real.sin_pi_div_three]
  have hsin5 : Real.sin (Real.pi * ((5 * 1 : ℤ) : ℝ) / 3) = -(Real.sqrt 3 / 2) := by
    have h53 : Real.pi * ((5 * 1 : ℤ) : ℝ) / 3 = 2 * Real.pi - Real.pi / 3 := by push_cast; ring
    rw [h53, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  rw [hL1_ord, hL1_coeff_m2, norm_neg, norm_one, Real.log_one, mul_zero, zero_sub]
  rw [show ‖L₂.coeff L₂.order‖ =
      (2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|) ^ ((5 : ℤ).natAbs ^ 2) /
        (2 * |Real.sin (Real.pi * ((5 * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|) from hL2_norm]
  simp only [Nat.cast_ofNat]
  rw [hsin1, hsin5, abs_neg, abs_of_nonneg (by positivity)]
  have hval : 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 := by ring
  rw [hval]
  have hpow : Real.sqrt 3 ^ ((5 : ℤ).natAbs ^ 2) / Real.sqrt 3 = (Real.sqrt 3) ^ 24 := by
    have hpos : Real.sqrt 3 ≠ 0 := by positivity
    have h25 : (5 : ℤ).natAbs ^ 2 = 25 := by decide
    rw [h25, pow_succ, mul_div_cancel_right₀ _ hpos]
  rw [hpow, Real.log_pow, Real.log_sqrt (by norm_num)]
  push_cast
  ring

private theorem smoothedSiegelUnit_congr {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]
    {c : ℤ} {r₁ r₂ : Fin 2 → ℝ} (hr : r₁ = r₂)
    (h1 : ∀ s : Fin 2 → ℤ, r₁ ≠ fun i ↦ (s i : ℝ))
    (hc1 : ∀ s : Fin 2 → ℤ, c • r₁ ≠ fun i ↦ (s i : ℝ))
    (hi1 : ∀ γ ∈ H, ∀ τ : ℍ, smoothedSiegelFunction c r₁ ↑(γ • τ) = smoothedSiegelFunction c r₁ τ)
    (h2 : ∀ s : Fin 2 → ℤ, r₂ ≠ fun i ↦ (s i : ℝ))
    (hc2 : ∀ s : Fin 2 → ℤ, c • r₂ ≠ fun i ↦ (s i : ℝ))
    (hi2 : ∀ γ ∈ H, ∀ τ : ℍ,
      smoothedSiegelFunction c r₂ ↑(γ • τ) = smoothedSiegelFunction c r₂ τ) :
    smoothedSiegelUnit h1 hc1 hi1 = smoothedSiegelUnit h2 hc2 hi2 := by
  subst hr
  rfl

private theorem cuspLogRegulator_levelThree_witness :
    let H := CongruenceSubgroup.Gamma 3
    let D := TauCeti.cuspDatumInftyGamma 3
    ∃ (hr₁ : ∀ s : Fin 2 → ℤ, ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ))
      (hcr₁ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ))
      (hinv₁ : ∀ γ ∈ H, ∀ τ : ℍ,
        smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] ↑(γ • τ) =
          smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] τ)
      (hr₂ : ∀ s : Fin 2 → ℤ, ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ))
      (hcr₂ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ))
      (hinv₂ : ∀ γ ∈ H, ∀ τ : ℍ,
        smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] ↑(γ • τ) =
          smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] τ),
      cuspLogRegulator D
          (MilnorKTheory.symbol₂
            (smoothedSiegelUnit hr₁ hcr₁ hinv₁)
            (smoothedSiegelUnit hr₂ hcr₂ hinv₂)) =
        24 * Real.log 3 ∧
      cuspLogRegulator D
          (MilnorKTheory.symbol₂
            (smoothedSiegelUnit hr₁ hcr₁ hinv₁)
            (smoothedSiegelUnit hr₂ hcr₂ hinv₂)) ≠ 0 := by
  have hc5 : IsCoprime (5 : ℤ) 6 := by decide
  have hvec1 : ![(1 : ℝ) / 3, 0] =
      ![((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] := by
    ext i; fin_cases i <;> norm_num
  have hvec2 : ![0, (1 : ℝ) / 3] =
      ![((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] := by
    ext i; fin_cases i <;> norm_num
  have hr₁' : ∀ s : Fin 2 → ℤ,
      ![((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (1 : ℝ) / 3 = (s 0 : ℝ) := by simpa using congrFun hs 0
    have h1 : (1 : ℤ) = 3 * s 0 := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * s 0)
    omega
  have hcr₁' : ∀ s : Fin 2 → ℤ,
      (5 : ℤ) • ![((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] ≠
        fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (5 : ℝ) / 3 = (s 0 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, div_eq_mul_inv, mul_assoc] using congrFun hs 0
    have h1 : (5 : ℤ) = 3 * s 0 := by exact_mod_cast (by linarith : (5 : ℝ) = 3 * s 0)
    omega
  have hinv₁' : ∀ γ ∈ CongruenceSubgroup.Gamma 3, ∀ τ : ℍ,
      smoothedSiegelFunction 5
          ![((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] ↑(γ • τ) =
        smoothedSiegelFunction 5
          ![((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] τ := by
    intro γ hγ τ
    have hvec : (fun i : Fin 2 ↦ ((![1, 0] i : ℤ) : ℝ) / (3 : ℕ)) =
        ![((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] := by
      ext i; fin_cases i <;> norm_num
    rw [← hvec]
    exact smoothedSiegelFunction_smul_of_mem_Gamma (N := 3) hc5 ![1, 0]
      (by rintro ⟨⟨k, hk⟩, -⟩; norm_num at hk; omega) hγ τ
  have hr₂' : ∀ s : Fin 2 → ℤ,
      ![((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] ≠ fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (1 : ℝ) / 3 = (s 1 : ℝ) := by simpa using congrFun hs 1
    have h1 : (1 : ℤ) = 3 * s 1 := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * s 1)
    omega
  have hcr₂' : ∀ s : Fin 2 → ℤ,
      (5 : ℤ) • ![((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] ≠
        fun i ↦ (s i : ℝ) := by
    intro s hs
    have h0 : (5 : ℝ) / 3 = (s 1 : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul, div_eq_mul_inv, mul_assoc] using congrFun hs 1
    have h1 : (5 : ℤ) = 3 * s 1 := by exact_mod_cast (by linarith : (5 : ℝ) = 3 * s 1)
    omega
  have hinv₂' : ∀ γ ∈ CongruenceSubgroup.Gamma 3, ∀ τ : ℍ,
      smoothedSiegelFunction 5
          ![((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] ↑(γ • τ) =
        smoothedSiegelFunction 5
          ![((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] τ := by
    intro γ hγ τ
    have hvec : (fun i : Fin 2 ↦ ((![0, 1] i : ℤ) : ℝ) / (3 : ℕ)) =
        ![((0 : ℤ) : ℝ) / ((3 : ℕ) : ℝ), ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)] := by
      ext i; fin_cases i <;> norm_num
    rw [← hvec]
    exact smoothedSiegelFunction_smul_of_mem_Gamma (N := 3) hc5 ![0, 1]
      (by rintro ⟨-, ⟨k, hk⟩⟩; norm_num at hk; omega) hγ τ
  have hr₁ : ∀ s : Fin 2 → ℤ, ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ) := by rwa [hvec1]
  have hcr₁ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![(1 : ℝ) / 3, 0] ≠ fun i ↦ (s i : ℝ) := by
    rwa [hvec1]
  have hinv₁ : ∀ γ ∈ CongruenceSubgroup.Gamma 3, ∀ τ : ℍ,
      smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] ↑(γ • τ) =
        smoothedSiegelFunction 5 ![(1 : ℝ) / 3, 0] τ := by rwa [hvec1]
  have hr₂ : ∀ s : Fin 2 → ℤ, ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ) := by rwa [hvec2]
  have hcr₂ : ∀ s : Fin 2 → ℤ, (5 : ℤ) • ![0, (1 : ℝ) / 3] ≠ fun i ↦ (s i : ℝ) := by
    rwa [hvec2]
  have hinv₂ : ∀ γ ∈ CongruenceSubgroup.Gamma 3, ∀ τ : ℍ,
      smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] ↑(γ • τ) =
        smoothedSiegelFunction 5 ![0, (1 : ℝ) / 3] τ := by rwa [hvec2]
  refine ⟨hr₁, hcr₁, hinv₁, hr₂, hcr₂, hinv₂, ?_⟩
  rw [smoothedSiegelUnit_congr hvec1 hr₁ hcr₁ hinv₁ hr₁' hcr₁' hinv₁',
    smoothedSiegelUnit_congr hvec2 hr₂ hcr₂ hinv₂ hr₂' hcr₂' hinv₂']
  have hσ : (TauCeti.cuspDatumInftyGamma 3).scaling = 1 :=
    TauCeti.cuspDatumInftyGamma_scaling 3
  have hw : (TauCeti.cuspDatumInftyGamma 3).width = 3 :=
    TauCeti.cuspDatumInftyGamma_width 3
  have hcalc := cuspLogRegulator_smoothedSiegelUnit (TauCeti.cuspDatumInftyGamma 3) 3 hσ hw hc5 hc5
    (by decide) (by decide) (by decide) (by decide) hr₁' hcr₁' hinv₁' hr₂' hcr₂' hinv₂'
  have hres := hcalc.trans levelThree_regulator_eval
  refine ⟨hres, ?_⟩
  rw [hres]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

end PaperLib.NumberTheory.ModularForms
