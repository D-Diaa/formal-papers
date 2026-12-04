module

public import PaperLib.NumberTheory.LocalField.WeilConstant
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.HilbertSymbol.Basic

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Formula
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Symbol
import TauCeti.NumberTheory.LocalField.Squares

/-!
# Weil's Hilbert-Symbol Cocycle and Non-Dyadic Local Gauss–Weil Evaluations

This module establishes Weil's Hilbert-symbol cocycle theorem, explicit order-zero local quadratic
Gauss integral and Weil constant evaluations on non-dyadic nonarchimedean local fields, and the
canonical unramified additive character and prime Weil constant on $\mathbb{Q}_p$ under standard
Lean axioms, following A. Weil (*Acta Math.* **111** (1964), 143–211; *Basic Number Theory*,
Springer-Verlag, 1967) and J.-P. Serre (*A Course in Arithmetic*, Springer-Verlag, 1973).

## Main declarations

* `IsNonarchimedeanLocalField.weilConstant_unit_of_conductor_zero`,
  `IsNonarchimedeanLocalField.weilConstant_unit_mul_odd_pow`,
  `IsNonarchimedeanLocalField.weilConstant_sq_uniformizer`,
  `IsNonarchimedeanLocalField.weilConstant_cocycle_eq_hilbertSymbol`: order-zero unit and
  uniformizer Weil constants and Weil's Hilbert-symbol cocycle theorem.
* `IsNonarchimedeanLocalField.localQuadGaussIntegral_of_nonneg`,
  `IsNonarchimedeanLocalField.localQuadGaussIntegral_of_neg`,
  `IsNonarchimedeanLocalField.unitQuadGaussIntegral_of_eq_neg_one`,
  `IsNonarchimedeanLocalField.unitQuadGaussIntegral_of_le_neg_two`: order-zero integral and unit
  local quadratic Gauss integral evaluations across all valuation shells.
* `IsNonarchimedeanLocalField.weilConstant_nonsquare_unit_mul`,
  `IsNonarchimedeanLocalField.weilConstant_mul_of_odd_valuation`,
  `IsNonarchimedeanLocalField.padicNegStdAddChar`,
  `IsNonarchimedeanLocalField.weilConstant_padicNegStdAddChar_prime`: non-square unit twist,
  odd-valuation product formula, canonical unramified $\mathbb{Q}_p$ additive character, and
  explicit odd-prime Weil constant $\alpha_\psi(p) \in \{1, -i\}$.

* A. Weil, *Acta Math.* **111** (1964), 143–211; J.-P. Serre, *A Course in Arithmetic*,
  Springer-Verlag, 1973;
  (`\label{sec:lf_whc_weil_hilbert_cocycle}`):
  - `\label{thm:lf_whc_weil_hilbert_cocycle}`:
    `IsNonarchimedeanLocalField.odd_card_residueField_of_isUnit_two`,
    `IsNonarchimedeanLocalField.hilbertSymbol_mul_left`,
    `IsNonarchimedeanLocalField.hilbertSymbol_mul_right`,
    `IsNonarchimedeanLocalField.weilConstant_unit_of_conductor_zero`,
    `IsNonarchimedeanLocalField.weilConstant_one_of_conductor_zero`,
    `IsNonarchimedeanLocalField.weilConstant_of_even_valuation`,
    `IsNonarchimedeanLocalField.weilConstant_unit_mul_odd_pow`,
    `IsNonarchimedeanLocalField.weilConstant_sq_uniformizer`,
    `IsNonarchimedeanLocalField.weilConstant_cocycle_eq_hilbertSymbol`.
  - `\label{prop:lf_whc_nondyadic_gauss_weil}`:
    `IsNonarchimedeanLocalField.localQuadGaussIntegral_zero`,
    `IsNonarchimedeanLocalField.localQuadGaussIntegral_of_nonneg`,
    `IsNonarchimedeanLocalField.localQuadGaussIntegral_of_neg`,
    `IsNonarchimedeanLocalField.localQuadGaussIntegral_of_neg_cpow`,
    `IsNonarchimedeanLocalField.unitQuadGaussIntegral_zero`,
    `IsNonarchimedeanLocalField.unitQuadGaussIntegral_of_nonneg`,
    `IsNonarchimedeanLocalField.unitQuadGaussIntegral_of_eq_neg_one`,
    `IsNonarchimedeanLocalField.unitQuadGaussIntegral_of_le_neg_two`,
    `IsNonarchimedeanLocalField.exists_nonsquare_unit`,
    `IsNonarchimedeanLocalField.hilbertSymbol_nonsquare_unit_uniformizer`,
    `IsNonarchimedeanLocalField.weilConstant_nonsquare_unit_mul`,
    `IsNonarchimedeanLocalField.weilConstant_mul_of_odd_valuation`,
    `IsNonarchimedeanLocalField.weilConstant_mul_even_valuation_sharpness_padic_three`,
    `IsNonarchimedeanLocalField.padicNegStdAddChar`,
    `IsNonarchimedeanLocalField.eq_padicNegStdAddChar_of_apply_intCast_div_pow`,
    `IsNonarchimedeanLocalField.isSmoothUnitaryAddChar_padicNegStdAddChar`,
    `IsNonarchimedeanLocalField.isOrderZeroAddChar_padicNegStdAddChar`,
    `IsNonarchimedeanLocalField.addCharConductor_padicNegStdAddChar`,
    `IsNonarchimedeanLocalField.weilConstant_padicNegStdAddChar_prime`.

## Formalization notes

None.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel

namespace IsNonarchimedeanLocalField

open TauCeti
open scoped ENNReal NNReal Pointwise

/-! ### Weil's Hilbert-Symbol Cocycle and Non-Dyadic Order-Zero Evaluations -/

section CocycleAndNonDyadic

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma valuationBall_antitone {m n : ℤ} (hmn : m ≤ n) :
    valuationBall F n ⊆ valuationBall F m :=
  fun _ hx ↦ (mem_valuationBall_iff.mp hx).imp id (WithZero.exp_le_exp.mpr hmn).trans

private lemma unit_mem_valuationBall_toAdd (w : Fˣ) :
    (w : F) ∈ valuationBall F (normalizedValuation F w).toAdd :=
  mem_valuationBall_iff.mpr <| Or.inr <| by
    rw [normalizedValuationWithZero_coe, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma isOpen_valuationBall (n : ℤ) : IsOpen (valuationBall F n) := by
  have heq : valuationBall F n =
      (fun x : F ↦ fun _ : Fin 1 ↦ x) ⁻¹' (localLatticeBox F 1 n : Set (Fin 1 → F)) := by
    ext x; simp [mem_localLatticeBox_iff]
  rw [heq]; exact (isOpen_localLatticeBox 1 n).preimage (continuous_pi fun _ ↦ continuous_id)

private lemma isCompact_valuationBall (n : ℤ) : IsCompact (valuationBall F n) := by
  have heq : valuationBall F n =
      (fun f : Fin 1 → F ↦ f 0) '' (localLatticeBox F 1 n : Set (Fin 1 → F)) := by
    ext x; simp only [mem_image, SetLike.mem_coe, mem_localLatticeBox_iff]
    exact ⟨fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩, fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf 0⟩
  rw [heq]; exact (isCompact_localLatticeBox 1 n).image (continuous_apply 0)

private lemma addChar_mul_sq_eq_one {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {a : Fˣ} {k : ℤ} {z : F} (hz : z ∈ valuationBall F k)
    (hck : addCharConductor hψ ≤ (normalizedValuation F a).toAdd + 2 * k) :
    ψ ((a : F) * z ^ 2) = 1 :=
  (addCharConductor_spec hψ).1 _ (valuationBall_antitone (by omega)
    (mul_mem_valuationBall (unit_mem_valuationBall_toAdd a) (sq z ▸ mul_mem_valuationBall hz hz)))

/-- In a non-dyadic local field ($2 \in \mathcal{O}_F^\times$), $k_F$ has odd cardinality. -/
theorem odd_card_residueField_of_isUnit_two (h2u : IsUnit (2 : 𝒪[F])) : Odd (Nat.card 𝓀[F]) := by
  let _ : Fintype 𝓀[F] := instFintypeResidueField
  have h2res : (2 : 𝓀[F]) ≠ 0 := by exact_mod_cast (h2u.map (residue 𝒪[F])).ne_zero
  have hchar : ringChar 𝓀[F] ≠ 2 :=
    fun hc ↦ h2res (by exact_mod_cast hc ▸ ringChar.Nat.cast_ringChar)
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact FiniteField.odd_card_of_char_ne_two hchar

/-- Left multiplicativity of the quadratic Hilbert symbol on a non-dyadic local field. -/
theorem hilbertSymbol_mul_left (h2u : IsUnit (2 : 𝒪[F])) (a₁ a₂ b : Fˣ) :
    hilbertSymbol (a₁ * a₂) b = hilbertSymbol a₁ b * hilbertSymbol a₂ b :=
  TauCeti.hilbertSymbol_mul_left (two_ne_zero_of_isUnit_two h2u) b a₁ a₂

/-- Right multiplicativity of the quadratic Hilbert symbol on a non-dyadic local field. -/
theorem hilbertSymbol_mul_right (h2u : IsUnit (2 : 𝒪[F])) (a b₁ b₂ : Fˣ) :
    hilbertSymbol a (b₁ * b₂) = hilbertSymbol a b₁ * hilbertSymbol a b₂ :=
  TauCeti.hilbertSymbol_mul_right (two_ne_zero_of_isUnit_two h2u) a b₁ b₂

private lemma toAdd_normalizedValuation_integerUnits (u₀ : 𝒪[F]ˣ) :
    (normalizedValuation F (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀)).toAdd = 0 := by
  rw [normalizedValuation_integerUnits, toAdd_one]

private lemma hilbertSymbol_integerUnits_eq_one (h2u : IsUnit (2 : 𝒪[F])) (u₀ v₀ : 𝒪[F]ˣ) :
    hilbertSymbol (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀)
      (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀) = 1 :=
  TauCeti.hilbertSymbol_units_map_eq_one h2u u₀ v₀

private lemma toAdd_normalizedValuation_two_of_isUnit (h2u : IsUnit (2 : 𝒪[F])) :
    (normalizedValuation F (Units.mk0 2 (two_ne_zero_of_isUnit_two h2u))).toAdd = 0 := by
  rw [show Units.mk0 (2 : F) (two_ne_zero_of_isUnit_two h2u) =
    Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) h2u.unit from Units.ext rfl,
    toAdd_normalizedValuation_integerUnits]

private lemma normalizedAbsoluteValue_two_mul_of_isUnit (h2u : IsUnit (2 : 𝒪[F])) (x : F) :
    normalizedAbsoluteValue F (2 * x) = normalizedAbsoluteValue F x := by
  rw [map_mul, show (2 : F) = ((h2u.unit : 𝒪[F]) : F) from rfl,
    normalizedAbsoluteValue_coe_unit (K := F) h2u.unit, one_mul]

private lemma liftToIntegerUnit {u : Fˣ} (hu : (normalizedValuation F u).toAdd = 0) :
    ∃ u₀ : 𝒪[F]ˣ, Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀ = u := by
  have hu0 : u ∈ unitFiltration F 0 :=
    (mem_unitFiltration_zero u).mpr ((normalizedValuation_eq_one_iff u).mp (toAdd.injective hu))
  exact ⟨unitFiltrationZeroEquivIntegerUnits ⟨u, hu0⟩,
    Units.ext (coe_unitFiltrationZeroEquivIntegerUnits ⟨u, hu0⟩)⟩

private lemma intUnits_cast_sq (s : ℤˣ) : ((s : ℤ) : ℂ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma intUnits_cast_ne_zero (s : ℤˣ) : ((s : ℤ) : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

/-- On a non-dyadic local field with $c(\psi) = 0$, $\alpha_\psi(u) = 1$ for every unit $u$. -/
theorem weilConstant_unit_of_conductor_zero {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {u : Fˣ}
    (hu : (normalizedValuation F u).toAdd = 0) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) u = 1 := by
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  have hstab : 2 * (0 : ℤ) ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) *
        Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) * u)).toAdd := by
    simp only [hc, map_mul, toAdd_mul, toAdd_normalizedValuation_two_of_isUnit h2u, hu]; omega
  rw [weilConstant_eq_truncatedWeilIntegral hψ _ u hstab, truncatedWeilIntegral_def,
    normalizedAbsoluteValue_two_mul_of_isUnit h2u, normalizedAbsoluteValue_coe, hu, neg_zero,
    zpow_zero, selfDualAddHaar_eq_localAddHaar_of_conductor_zero hψ hc,
    setIntegral_congr_fun (isOpen_valuationBall 0).measurableSet fun x hx ↦
      addChar_mul_sq_eq_one hψ hx (by omega), setIntegral_const, Complex.real_smul,
    Measure.real, localAddHaar_valuationBall, neg_zero, zpow_zero]
  norm_num

/-- When $c(\psi) = 0$ and $2 \in \mathcal{O}_F^\times$, $\alpha_\psi(1) = 1$. -/
theorem weilConstant_one_of_conductor_zero {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1 = 1 :=
  weilConstant_unit_of_conductor_zero hψ hc h2u (by rw [map_one, toAdd_one])

/-- When $c(\psi) = 0$ and $2 \in \mathcal{O}_F^\times$, $\alpha_\psi(a) = 1$ whenever $v_F(a)$ is
even. -/
theorem weilConstant_of_even_valuation {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {a : Fˣ}
    (ha : Even (normalizedValuation F a).toAdd) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a = 1 := by
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  rcases ha with ⟨r, hr⟩
  let u : Fˣ := a * (ϖ ^ (-r)) ^ 2
  have hu : (normalizedValuation F u).toAdd = 0 := by
    simp only [u, map_mul, map_pow, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_mul,
      toAdd_pow, toAdd_ofAdd, hr]; ring
  rw [show a = u * (ϖ ^ r) ^ 2 by
      dsimp [u]; rw [mul_assoc, ← mul_pow, ← zpow_add, neg_add_cancel, zpow_zero, one_pow, mul_one],
    weilConstant_mul_sq, weilConstant_unit_of_conductor_zero hψ hc h2u hu]

private lemma mem_valuationBall_one_iff_residue_eq_zero (y : 𝒪[F]) :
    (y : F) ∈ valuationBall F 1 ↔ residue 𝒪[F] y = 0 := by
  have hy0 : (y : F) ∈ valuationBall F 0 := valuationBall_zero (K := F) ▸ y.2
  rw [← not_iff_not]; change (y : F) ∉ valuationBall F 1 ↔ residue 𝒪[F] y ≠ 0
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_iff_normalizedValuationWithZero_eq_one]
  by_cases hyz : (y : F) = 0
  · simp [hyz]
  · let yu : Fˣ := Units.mk0 (y : F) hyz
    have hge0 := (mem_valuationBall_iff.mp hy0).resolve_left hyz
    change WithZero.exp 0 ≤ normalizedValuationWithZero F (yu : F) at hge0
    rw [mem_valuationBall_iff]
    change ¬ ((y : F) = 0 ∨ WithZero.exp 1 ≤ normalizedValuationWithZero F (yu : F)) ↔
      normalizedValuationWithZero F (yu : F) = 1
    rw [normalizedValuationWithZero_coe, ← ofAdd_toAdd (normalizedValuation F yu),
      ← WithZero.exp_eq_coe_ofAdd] at hge0 ⊢
    have hk0 : 0 ≤ (normalizedValuation F yu).toAdd := WithZero.exp_le_exp.mp hge0
    simp only [hyz, false_or, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_inj]
    omega

private lemma setIntegral_integer_inv_uniformizer_mul_sq [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1) (u₀ : 𝒪[F]ˣ) :
    let _ : Fintype 𝓀[F] := instFintypeResidueField
    let _ : DecidableEq 𝓀[F] := Classical.decEq 𝓀[F]
    ∫ x in (𝒪[F] : Set F),
      ψ ((((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀) * ϖ⁻¹ : Fˣ) : F) * x ^ 2)
        ∂(localAddHaar F) =
      (quadraticChar 𝓀[F] ((Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) u₀ : 𝓀[F]ˣ) : 𝓀[F]) : ℂ) *
        ∫ x in (𝒪[F] : Set F), ψ (((ϖ⁻¹ : Fˣ) : F) * x ^ 2) ∂(localAddHaar F) := by
  classical
  dsimp only
  let _ : Fintype 𝓀[F] := instFintypeResidueField
  let sec : 𝓀[F] → 𝒪[F] := Function.surjInv IsLocalRing.residue_surjective
  have hsec (r : 𝓀[F]) : residue 𝒪[F] (sec r) = r :=
    Function.surjInv_eq IsLocalRing.residue_surjective r
  have hv_inv : (normalizedValuation F ϖ⁻¹).toAdd = -1 := by
    rw [map_inv, hϖ, toAdd_inv, toAdd_ofAdd]
  have hψ_sec (y : 𝒪[F]) :
      ψ (((ϖ⁻¹ : Fˣ) : F) * (y : F)) = ψ (((ϖ⁻¹ : Fˣ) : F) * (sec (residue 𝒪[F] y) : F)) := by
    have hdiff : ((y - sec (residue 𝒪[F] y) : 𝒪[F]) : F) ∈ valuationBall F 1 := by
      rw [mem_valuationBall_one_iff_residue_eq_zero, map_sub, hsec, sub_self]
    have hprod : ((ϖ⁻¹ : Fˣ) : F) * ((y : F) - (sec (residue 𝒪[F] y) : F)) ∈
        valuationBall F (addCharConductor hψ) := by
      change (y : F) - (sec (residue 𝒪[F] y) : F) ∈ valuationBall F 1 at hdiff
      have hm := mul_mem_valuationBall (unit_mem_valuationBall_toAdd ϖ⁻¹) hdiff
      rw [show (normalizedValuation F ϖ⁻¹).toAdd + 1 = 0 by omega] at hm
      rwa [hc]
    have h1 := (addCharConductor_spec hψ).1 _ hprod
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, hψ.apply_neg] at h1
    have hnorm : ψ (((ϖ⁻¹ : Fˣ) : F) * (sec (residue 𝒪[F] y) : F)) *
        star (ψ (((ϖ⁻¹ : Fˣ) : F) * (sec (residue 𝒪[F] y) : F))) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', hψ.2.1]; norm_num
    linear_combination (ψ (((ϖ⁻¹ : Fˣ) : F) * (sec (residue 𝒪[F] y) : F))) * h1 -
      (ψ (((ϖ⁻¹ : Fˣ) : F) * (y : F))) * hnorm
  let ψ_res : AddChar 𝓀[F] ℂ :=
    { toFun r := ψ (((ϖ⁻¹ : Fˣ) : F) * (sec r : F))
      map_zero_eq_one' := by have h0 := hψ_sec 0; rw [map_zero] at h0; simpa using h0.symm
      map_add_eq_mul' r₁ r₂ := by
        have h12 := hψ_sec (sec r₁ + sec r₂)
        rw [map_add, hsec, hsec, Subring.coe_add, mul_add, AddChar.map_add_eq_mul] at h12
        exact h12.symm }
  have hψ_res_prim : ψ_res.IsPrimitive := AddChar.IsPrimitive.of_ne_one fun htriv ↦ by
    rcases (addCharConductor_spec hψ).2 with ⟨x₀, hx₀_mem, hx₀_ne⟩
    rw [hc, zero_sub] at hx₀_mem
    have hϖx₀ : (ϖ : F) * x₀ ∈ (𝒪[F] : Set F) := by
      rw [← valuationBall_zero]
      simpa [hϖ] using mul_mem_valuationBall (unit_mem_valuationBall_toAdd ϖ) hx₀_mem
    let y₀ : 𝒪[F] := ⟨(ϖ : F) * x₀, hϖx₀⟩
    have heq : ψ_res (residue 𝒪[F] y₀) = ψ x₀ := by
      change ψ (((ϖ⁻¹ : Fˣ) : F) * (sec (residue 𝒪[F] y₀) : F)) = ψ x₀
      rw [← hψ_sec y₀]
      change ψ (((ϖ⁻¹ : Fˣ) : F) * ((ϖ : F) * x₀)) = ψ x₀
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    exact hx₀_ne (heq ▸ DFunLike.congr_fun htriv (residue 𝒪[F] y₀))
  let C (r : 𝓀[F]) : Set F := (sec r : F) +ᵥ valuationBall F 1
  have hC_meas (r : 𝓀[F]) : MeasurableSet (C r) := ((isOpen_valuationBall 1).vadd _).measurableSet
  have hC_sub (r : 𝓀[F]) : C r ⊆ (𝒪[F] : Set F) := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [← valuationBall_zero, vadd_eq_add]
    exact add_mem_valuationBall (valuationBall_zero (K := F) ▸ (sec r).2)
      (valuationBall_antitone zero_le_one hz)
  have hC_res {r : 𝓀[F]} {x : F} (hx : x ∈ C r) : residue 𝒪[F] ⟨x, hC_sub r hx⟩ = r := by
    rcases hx with ⟨z, hz, rfl⟩
    have hz0 : z ∈ (𝒪[F] : Set F) :=
      valuationBall_zero (K := F) ▸ valuationBall_antitone zero_le_one hz
    have hadd : (⟨(sec r : F) +ᵥ z, hC_sub r ⟨z, hz, rfl⟩⟩ : 𝒪[F]) = sec r + ⟨z, hz0⟩ :=
      Subtype.ext rfl
    rw [hadd, map_add, hsec, (mem_valuationBall_one_iff_residue_eq_zero ⟨z, hz0⟩).mp hz, add_zero]
  have hC_disj : Pairwise (Function.onFun Disjoint C) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ((hC_res hx1).symm.trans (hC_res hx2))
  have hC_union : (⋃ r : 𝓀[F], C r) = (𝒪[F] : Set F) := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨r, hx⟩ ↦ hC_sub r hx, fun hx ↦
      ⟨residue 𝒪[F] ⟨x, hx⟩, x - (sec (residue 𝒪[F] ⟨x, hx⟩) : F),
        (mem_valuationBall_one_iff_residue_eq_zero (⟨x, hx⟩ - sec (residue 𝒪[F] ⟨x, hx⟩))).mpr
          (by rw [map_sub, hsec, sub_self]), by simp [vadd_eq_add]⟩⟩
  have heval (v₀ : 𝒪[F]ˣ) :
      ∫ x in (𝒪[F] : Set F),
        ψ ((((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀) * ϖ⁻¹ : Fˣ) : F) * x ^ 2)
          ∂(localAddHaar F) =
        (Nat.card 𝓀[F] : ℂ)⁻¹ * ∑ r : 𝓀[F], ψ_res (residue 𝒪[F] (v₀ : 𝒪[F]) * r ^ 2) := by
    have hf_cont : Continuous (fun x : F ↦
        ψ ((((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀) * ϖ⁻¹ : Fˣ) : F) * x ^ 2)) :=
      hψ.1.comp (continuous_const.mul (continuous_pow 2))
    rw [← hC_union, integral_iUnion_fintype hC_meas hC_disj fun r ↦
      hf_cont.continuousOn.integrableOn_compact ((isCompact_valuationBall 1).vadd _)]
    have hterm (r : 𝓀[F]) :
        ∫ x in C r,
          ψ ((((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀) * ϖ⁻¹ : Fˣ) : F) * x ^ 2)
            ∂(localAddHaar F) =
          (Nat.card 𝓀[F] : ℂ)⁻¹ * ψ_res (residue 𝒪[F] (v₀ : 𝒪[F]) * r ^ 2) := by
      rw [setIntegral_congr_fun (hC_meas r) fun x hx ↦ by
          let y : 𝒪[F] := (v₀ : 𝒪[F]) * ⟨x, hC_sub r hx⟩ ^ 2
          change ψ
            ((((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀) * ϖ⁻¹ : Fˣ) : F) * x ^ 2) = _
          rw [show (((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀) * ϖ⁻¹ : Fˣ) : F) * x ^ 2 =
              ((ϖ⁻¹ : Fˣ) : F) * (y : F) by dsimp [y]; push_cast; ring, hψ_sec y,
            show residue 𝒪[F] y = residue 𝒪[F] (v₀ : 𝒪[F]) * r ^ 2 by
              change residue 𝒪[F] ((v₀ : 𝒪[F]) * ⟨x, hC_sub r hx⟩ ^ 2) = _
              rw [map_mul, map_pow, hC_res hx]],
        setIntegral_const, Complex.real_smul]; congr 1
      dsimp [C, Measure.real]
      rw [measure_vadd, localAddHaar_valuationBall, zpow_neg_one, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp_rw [hterm, ← Finset.mul_sum]
  have hchar : ringChar 𝓀[F] ≠ 2 := by
    have h2res : (2 : 𝓀[F]) ≠ 0 := by exact_mod_cast (h2u.map (residue 𝒪[F])).ne_zero
    exact fun hc2 ↦ h2res (by exact_mod_cast hc2 ▸ ringChar.Nat.cast_ringChar)
  have heval1 := heval 1
  simp only [map_one, one_mul, Units.val_one] at heval1
  rw [heval u₀, heval1]
  change (Nat.card 𝓀[F] : ℂ)⁻¹ *
      ∑ r : 𝓀[F], ψ_res (((Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) u₀ : 𝓀[F]ˣ) : 𝓀[F]) * r ^ 2) =
    _
  rw [sum_addChar_mul_sq hchar hψ_res_prim (Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) u₀).ne_zero]
  ring

/-- Odd-valuation twist formula when $c(\psi) = 0$ and $2 \in \mathcal{O}_F^\times$:
$\alpha_\psi(u \varpi^k) = \langle \varpi, u \rangle_F\,\alpha_\psi(\varpi)$. -/
theorem weilConstant_unit_mul_odd_pow {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {u ϖ : Fˣ}
    (hu : (normalizedValuation F u).toAdd = 0) (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {k : ℤ} (hk : Odd k) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (u * ϖ ^ k) =
      (hilbertSymbol ϖ u : ℤ) * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ := by
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  let _ : Fintype 𝓀[F] := instFintypeResidueField
  let _ : DecidableEq 𝓀[F] := Classical.decEq 𝓀[F]
  obtain ⟨u₀, rfl⟩ := liftToIntegerUnit hu; rcases hk with ⟨m, rfl⟩
  have heq_sq : Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀ * ϖ ^ (2 * m + 1) =
      (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀ * ϖ⁻¹) * (ϖ ^ (m + 1)) ^ 2 := by
    rw [mul_assoc, ← zpow_natCast (ϖ ^ (m + 1)) 2, ← zpow_mul, ← zpow_neg_one, ← zpow_add]
    congr 2; push_cast; ring
  rw [heq_sq, weilConstant_mul_sq, show weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ⁻¹ by
    conv_lhs => rw [show ϖ = ϖ⁻¹ * ϖ ^ 2 by group]; exact weilConstant_mul_sq hψ _ ϖ⁻¹ ϖ]
  have hstab (v₀ : 𝒪[F]ˣ) : 2 * (0 : ℤ) ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) *
        Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) *
        (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀ * ϖ⁻¹))).toAdd := by
    simp only [hc, map_mul, map_inv, hϖ, toAdd_mul, toAdd_inv, toAdd_ofAdd,
      toAdd_normalizedValuation_integerUnits, toAdd_normalizedValuation_two_of_isUnit h2u]; omega
  have hstab1 : 2 * (0 : ℤ) ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) *
        Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) * ϖ⁻¹)).toAdd := by
    have h := hstab 1; rwa [map_one, one_mul] at h
  rw [weilConstant_eq_truncatedWeilIntegral hψ _ _ (hstab u₀),
    weilConstant_eq_truncatedWeilIntegral hψ _ ϖ⁻¹ hstab1,
    truncatedWeilIntegral_def, truncatedWeilIntegral_def,
    selfDualAddHaar_eq_localAddHaar_of_conductor_zero hψ hc, valuationBall_zero,
    normalizedAbsoluteValue_two_mul_of_isUnit h2u, normalizedAbsoluteValue_two_mul_of_isUnit h2u,
    setIntegral_integer_inv_uniformizer_mul_sq hψ hc h2u hϖ u₀,
    Units.val_mul, map_mul,
    show normalizedAbsoluteValue F ((Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀ : Fˣ) : F) = 1
      from normalizedAbsoluteValue_coe_unit u₀, one_mul]
  have : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2u)
  rw [hilbertSymbol_comm,
    hilbertSymbol_unit_uniformizer_eq_quadraticChar h2u u₀ ((isUniformizer_def ϖ).mpr hϖ)]
  ring

/-- Uniformizer square formula when $c(\psi) = 0$ and $2 \in \mathcal{O}_F^\times$:
$\alpha_\psi(\varpi)^2 = \langle \varpi, -1 \rangle_F$. -/
theorem weilConstant_sq_uniformizer {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2 = (hilbertSymbol ϖ (-1) : ℤ) := by
  have hneg1 : (normalizedValuation F (-1 : Fˣ)).toAdd = 0 := by
    rw [normalizedValuation_neg, map_one, toAdd_one]
  have hodd := weilConstant_unit_mul_odd_pow hψ hc h2u hneg1 hϖ (k := 1) odd_one
  rw [zpow_one, neg_one_mul, weilConstant_neg] at hodd
  set α := weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ
  have hunit : starRingEnd ℂ α * α = 1 := by rw [Complex.conj_mul', norm_weilConstant]; norm_num
  have hsq : ((hilbertSymbol ϖ (-1) : ℤ) : ℂ) ^ 2 = 1 := intUnits_cast_sq _
  linear_combination -((hilbertSymbol ϖ (-1) : ℤ) : ℂ) * α * hodd +
    ((hilbertSymbol ϖ (-1) : ℤ) : ℂ) * hunit - α ^ 2 * hsq

private lemma weilConstant_cocycle_conductor_zero {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F]))
    (a b : Fˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      (hilbertSymbol a b : ℤ) := by
  have : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2u)
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  have hdecomp (x : Fˣ) : ∃ (u₀ : 𝒪[F]ˣ) (c : Fˣ),
      x = Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀ * c ^ 2 ∨
      x = (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀ * ϖ) * c ^ 2 := by
    set r := (normalizedValuation F x).toAdd; let u : Fˣ := x * ϖ ^ (-r)
    have hu : (normalizedValuation F u).toAdd = 0 := by
      simp only [u, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_mul, toAdd_ofAdd]
      ring
    obtain ⟨u₀, hu₀⟩ := liftToIntegerUnit hu
    rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨u₀, ϖ ^ k, Or.inl ?_⟩
      rw [hu₀]; dsimp [u]; rw [hk]; group
    · refine ⟨u₀, ϖ ^ k, Or.inr ?_⟩
      rw [hu₀]; dsimp [u]; rw [hk]; group
  have hsq_red (x y c d : Fˣ) :
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (x * c ^ 2) *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (y * d ^ 2) /
        (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ((x * c ^ 2) * (y * d ^ 2)) *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) x *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) y /
        (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (x * y) *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) := by
    rw [weilConstant_mul_sq, weilConstant_mul_sq,
      show (x * c ^ 2) * (y * d ^ 2) = (x * y) * (c * d) ^ 2 by ext; push_cast; ring,
      weilConstant_mul_sq]
  obtain ⟨u₀, c, ha⟩ := hdecomp a; obtain ⟨v₀, d, hb⟩ := hdecomp b
  let u := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u₀
  let v := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀
  have hu : (normalizedValuation F u).toAdd = 0 := toAdd_normalizedValuation_integerUnits u₀
  have hv : (normalizedValuation F v).toAdd = 0 := toAdd_normalizedValuation_integerUnits v₀
  have huv : (normalizedValuation F (u * v)).toAdd = 0 := by
    rw [map_mul, toAdd_mul, hu, hv, add_zero]
  have hα_ne := weilConstant_ne_zero hψ (two_ne_zero_of_isUnit_two h2u) ϖ
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rw [hsq_red, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_sq_right]
  · change weilConstant hψ _ u * weilConstant hψ _ v /
        (weilConstant hψ _ (u * v) * weilConstant hψ _ 1) = (hilbertSymbol u v : ℤ)
    rw [weilConstant_unit_of_conductor_zero hψ hc h2u hu,
      weilConstant_unit_of_conductor_zero hψ hc h2u hv,
      weilConstant_unit_of_conductor_zero hψ hc h2u huv,
      weilConstant_one_of_conductor_zero hψ hc h2u,
      hilbertSymbol_integerUnits_eq_one h2u u₀ v₀]; norm_num
  · have h1 := weilConstant_unit_mul_odd_pow hψ hc h2u hv hϖ (k := 1) odd_one
    have h2' := weilConstant_unit_mul_odd_pow hψ hc h2u huv hϖ (k := 1) odd_one
    rw [zpow_one] at h1 h2'
    change weilConstant hψ _ u * weilConstant hψ _ (v * ϖ) /
        (weilConstant hψ _ (u * (v * ϖ)) * weilConstant hψ _ 1) = (hilbertSymbol u (v * ϖ) : ℤ)
    rw [weilConstant_unit_of_conductor_zero hψ hc h2u hu,
      weilConstant_one_of_conductor_zero hψ hc h2u, ← mul_assoc u v ϖ, h1, h2',
      hilbertSymbol_mul_right h2u ϖ u v, Units.val_mul, Int.cast_mul,
      hilbertSymbol_mul_right h2u u v ϖ, hilbertSymbol_integerUnits_eq_one h2u u₀ v₀,
      hilbertSymbol_comm ϖ u]
    simp only [one_mul]
    have hsu_ne := intUnits_cast_ne_zero (hilbertSymbol u ϖ)
    have hsv_ne := intUnits_cast_ne_zero (hilbertSymbol ϖ v)
    have hsu_sq := intUnits_cast_sq (hilbertSymbol u ϖ)
    field_simp [hα_ne, hsu_ne, hsv_ne]; linear_combination -hsu_sq
  · have h1 := weilConstant_unit_mul_odd_pow hψ hc h2u hu hϖ (k := 1) odd_one
    have h2' := weilConstant_unit_mul_odd_pow hψ hc h2u huv hϖ (k := 1) odd_one
    rw [zpow_one] at h1 h2'
    change weilConstant hψ _ (u * ϖ) * weilConstant hψ _ v /
        (weilConstant hψ _ (u * ϖ * v) * weilConstant hψ _ 1) = (hilbertSymbol (u * ϖ) v : ℤ)
    rw [weilConstant_unit_of_conductor_zero hψ hc h2u hv,
      weilConstant_one_of_conductor_zero hψ hc h2u,
      show u * ϖ * v = u * v * ϖ by ext; push_cast; ring, h1, h2',
      hilbertSymbol_mul_right h2u ϖ u v, Units.val_mul, Int.cast_mul,
      hilbertSymbol_mul_left h2u u ϖ v, hilbertSymbol_integerUnits_eq_one h2u u₀ v₀]
    simp only [one_mul]
    have hsu_ne := intUnits_cast_ne_zero (hilbertSymbol ϖ u)
    have hsv_ne := intUnits_cast_ne_zero (hilbertSymbol ϖ v)
    have hsv_sq := intUnits_cast_sq (hilbertSymbol ϖ v)
    field_simp [hα_ne, hsu_ne, hsv_ne]; linear_combination -hsv_sq
  · have h1 := weilConstant_unit_mul_odd_pow hψ hc h2u hu hϖ (k := 1) odd_one
    have h2' := weilConstant_unit_mul_odd_pow hψ hc h2u hv hϖ (k := 1) odd_one
    rw [zpow_one] at h1 h2'
    change weilConstant hψ _ (u * ϖ) * weilConstant hψ _ (v * ϖ) /
        (weilConstant hψ _ (u * ϖ * (v * ϖ)) * weilConstant hψ _ 1) =
      (hilbertSymbol (u * ϖ) (v * ϖ) : ℤ)
    rw [show u * ϖ * (v * ϖ) = (u * v) * ϖ ^ 2 by ext; push_cast; ring, weilConstant_mul_sq,
      weilConstant_unit_of_conductor_zero hψ hc h2u huv,
      weilConstant_one_of_conductor_zero hψ hc h2u, h1, h2', mul_one, div_one,
      show (((hilbertSymbol ϖ u : ℤ) : ℂ) * weilConstant hψ _ ϖ) *
        (((hilbertSymbol ϖ v : ℤ) : ℂ) * weilConstant hψ _ ϖ) =
        ((hilbertSymbol ϖ u : ℤ) : ℂ) * ((hilbertSymbol ϖ v : ℤ) : ℂ) *
          weilConstant hψ _ ϖ ^ 2 by ring,
      weilConstant_sq_uniformizer hψ hc h2u hϖ]
    have hbil : hilbertSymbol (u * ϖ) (v * ϖ) =
        hilbertSymbol u v * hilbertSymbol u ϖ * hilbertSymbol ϖ v * hilbertSymbol ϖ ϖ := by
      rw [hilbertSymbol_mul_left h2u, hilbertSymbol_mul_right h2u, hilbertSymbol_mul_right h2u]
      group
    rw [hbil, hilbertSymbol_integerUnits_eq_one h2u u₀ v₀, one_mul, hilbertSymbol_comm u ϖ,
      hilbertSymbol_self ϖ]; push_cast; ring

/-- **Weil's Hilbert-symbol cocycle theorem:** on any non-dyadic nonarchimedean local field $F$
($2 \in \mathcal{O}_F^\times$), for every smooth nontrivial unitary additive character $\psi$ and
all $a, b \in F^\times$,
$\alpha_\psi(a)\,\alpha_\psi(b) / (\alpha_\psi(a b)\,\alpha_\psi(1)) = \langle a, b \rangle_F$. -/
theorem weilConstant_cocycle_eq_hilbertSymbol {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (h2u : IsUnit (2 : 𝒪[F])) (a b : Fˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      (hilbertSymbol a b : ℤ) := by
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  let w₀ : Fˣ := ϖ ^ addCharConductor hψ; let w : Fˣ := w₀⁻¹
  let hψ₀ := hψ.dilate w₀
  have hc₀ : addCharConductor hψ₀ = 0 := by
    rw [addCharConductor_dilate hψ w₀, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
      sub_self]
  have hdil (x : Fˣ) : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) x =
      weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * x) := by
    have h := weilConstant_dilate hψ₀ (two_ne_zero_of_isUnit_two h2u) w x
    have heq : dilateAddChar (dilateAddChar ψ (w₀ : F)) (w : F) = ψ := by
      rw [dilateAddChar_dilateAddChar, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        dilateAddChar_one]
    have hcongr : ∀ {ψ₁ ψ₂ : AddChar F ℂ} (h1 : IsSmoothUnitaryAddChar ψ₁)
        (h2' : IsSmoothUnitaryAddChar ψ₂), ψ₁ = ψ₂ →
        weilConstant h1 (two_ne_zero_of_isUnit_two h2u) x =
          weilConstant h2' (two_ne_zero_of_isUnit_two h2u) x := by
      rintro ψ₁ _ h1 h2' rfl; rfl
    exact (hcongr (hψ₀.dilate w) hψ heq).symm.trans h
  rw [hdil a, hdil b, hdil (a * b), hdil 1, mul_one]
  have hc1 := weilConstant_cocycle_conductor_zero hψ₀ hc₀ h2u (w * a) b
  have hc2 := weilConstant_cocycle_conductor_zero hψ₀ hc₀ h2u w b
  rw [mul_assoc w a b] at hc1
  have hratio : weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * a) *
        weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * b) /
      (weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * (a * b)) *
        weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) w) =
      (weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * a) *
          weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) b /
        (weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * (a * b)) *
          weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) 1)) /
      (weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) w *
          weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) b /
        (weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) (w * b) *
          weilConstant hψ₀ (two_ne_zero_of_isUnit_two h2u) 1)) := by
    field_simp [weilConstant_ne_zero hψ₀ _ b, weilConstant_ne_zero hψ₀ _ 1,
      weilConstant_ne_zero hψ₀ _ (w * (a * b)), weilConstant_ne_zero hψ₀ _ (w * b),
      weilConstant_ne_zero hψ₀ _ w]
  rw [hratio, hc1, hc2, hilbertSymbol_mul_left h2u w a b, Units.val_mul, Int.cast_mul]
  field_simp [intUnits_cast_ne_zero (hilbertSymbol w b)]

/-- At $a = 0$, the local quadratic Gauss integral $I_\psi(0) = 1$. -/
theorem localQuadGaussIntegral_zero [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ) :
    localQuadGaussIntegral ψ 0 = 1 := by
  rw [localQuadGaussIntegral_def, ← valuationBall_zero,
    setIntegral_congr_fun (isOpen_valuationBall 0).measurableSet (g := fun _ ↦ (1 : ℂ)) fun _ _ ↦ by
      simp, setIntegral_const, Complex.real_smul, Measure.real, localAddHaar_valuationBall]
  norm_num

/-- When $c(\psi) = 0$ and $v_F(a) \ge 0$, $I_\psi(a) = 1$. -/
theorem localQuadGaussIntegral_of_nonneg [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {a : Fˣ} (ha : 0 ≤ (normalizedValuation F a).toAdd) :
    localQuadGaussIntegral ψ (a : F) = 1 := by
  rw [localQuadGaussIntegral_def, ← valuationBall_zero,
    setIntegral_congr_fun (isOpen_valuationBall 0).measurableSet (g := fun _ ↦ (1 : ℂ)) fun x hx ↦
      addChar_mul_sq_eq_one hψ hx (by omega),
    setIntegral_const, Complex.real_smul, Measure.real, localAddHaar_valuationBall]
  norm_num

/-- When $c(\psi) = 0$, $2 \in \mathcal{O}_F^\times$, and $v_F(a) < 0$,
$I_\psi(a) = \alpha_\psi(a)\,|a|_F^{-1/2}$. -/
theorem localQuadGaussIntegral_of_neg [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (h2u : IsUnit (2 : 𝒪[F])) {a : Fˣ} (ha : (normalizedValuation F a).toAdd < 0) :
    localQuadGaussIntegral ψ (a : F) =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        (((normalizedAbsoluteValue F (a : F) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hstab : 2 * (0 : ℤ) ≤ addCharConductor hψ -
      (normalizedValuation F (Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) *
        Units.mk0 2 (two_ne_zero_of_isUnit_two h2u) * a)).toAdd := by
    simp only [hc, map_mul, toAdd_mul, toAdd_normalizedValuation_two_of_isUnit h2u]; omega
  have hwc := weilConstant_eq_truncatedWeilIntegral hψ (two_ne_zero_of_isUnit_two h2u) a hstab
  rw [truncatedWeilIntegral_def, selfDualAddHaar_eq_localAddHaar_of_conductor_zero hψ hc,
    valuationBall_zero, ← localQuadGaussIntegral_def,
    normalizedAbsoluteValue_two_mul_of_isUnit h2u] at hwc
  set r : ℝ := (normalizedAbsoluteValue F (a : F) : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; exact_mod_cast (normalizedAbsoluteValue F).pos a.ne_zero
  rw [hwc, mul_assoc, mul_comm (localQuadGaussIntegral ψ (a : F)) _, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add hr_pos]; norm_num

/-- Complex-power form of `localQuadGaussIntegral_of_neg`:
$I_\psi(a) = \alpha_\psi(a)\,q^{v_F(a)/2}$ for $v_F(a) < 0$. -/
theorem localQuadGaussIntegral_of_neg_cpow [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (h2u : IsUnit (2 : 𝒪[F])) {a : Fˣ} (ha : (normalizedValuation F a).toAdd < 0) :
    localQuadGaussIntegral ψ (a : F) =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        (Nat.card 𝓀[F] : ℂ) ^ (((normalizedValuation F a).toAdd : ℂ) / 2) := by
  rw [localQuadGaussIntegral_of_neg hψ hc h2u ha]; congr 1
  have hq : 0 < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have habs : (normalizedAbsoluteValue F (a : F) : ℝ) ^ (-(1 / 2 : ℝ)) =
      (Nat.card 𝓀[F] : ℝ) ^ (((normalizedValuation F a).toAdd : ℝ) / 2) := by
    rw [normalizedAbsoluteValue_coe]; push_cast
    rw [← Real.rpow_intCast, ← Real.rpow_mul hq.le]; congr 1; push_cast; ring
  rw [habs, Complex.ofReal_cpow hq.le]; push_cast; rfl

/-- At $a = 0$, the unit quadratic Gauss integral $I_\psi^*(0) = 1 - q^{-1}$. -/
theorem unitQuadGaussIntegral_zero [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : Continuous ψ) :
    unitQuadGaussIntegral ψ 0 = 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F)
  rw [unitQuadGaussIntegral_eq_sub hψ 0 ((isUniformizer_def ϖ).mp hπ), zero_mul,
    localQuadGaussIntegral_zero, mul_one]

/-- When $c(\psi) = 0$ and $v_F(a) \ge 0$, $I_\psi^*(a) = 1 - q^{-1}$. -/
theorem unitQuadGaussIntegral_of_nonneg [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {a : Fˣ} (ha : 0 ≤ (normalizedValuation F a).toAdd) :
    unitQuadGaussIntegral ψ (a : F) = 1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  have ha2 : 0 ≤ (normalizedValuation F (a * ϖ ^ 2)).toAdd := by
    simp only [map_mul, map_pow, hϖ, toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; omega
  rw [unitQuadGaussIntegral_eq_sub hψ.1 (a : F) hϖ,
    show (a : F) * (ϖ : F) ^ 2 = ((a * ϖ ^ 2 : Fˣ) : F) by push_cast; rfl,
    localQuadGaussIntegral_of_nonneg hψ hc ha, localQuadGaussIntegral_of_nonneg hψ hc ha2, mul_one]

/-- When $c(\psi) = 0$, $2 \in \mathcal{O}_F^\times$, and $v_F(a) = -1$,
$I_\psi^*(a) = \alpha_\psi(a)\,q^{-1/2} - q^{-1}$. -/
theorem unitQuadGaussIntegral_of_eq_neg_one [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (h2u : IsUnit (2 : 𝒪[F])) {a : Fˣ} (ha : (normalizedValuation F a).toAdd = -1) :
    unitQuadGaussIntegral ψ (a : F) =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        (Nat.card 𝓀[F] : ℂ) ^ (-(1 / 2 : ℂ)) - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  have ha2 : 0 ≤ (normalizedValuation F (a * ϖ ^ 2)).toAdd := by
    simp only [map_mul, map_pow, hϖ, toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ha]; omega
  rw [unitQuadGaussIntegral_eq_sub hψ.1 (a : F) hϖ,
    show (a : F) * (ϖ : F) ^ 2 = ((a * ϖ ^ 2 : Fˣ) : F) by push_cast; rfl,
    localQuadGaussIntegral_of_neg_cpow hψ hc h2u (by omega),
    localQuadGaussIntegral_of_nonneg hψ hc ha2, ha]
  push_cast; rw [neg_div, mul_one]

/-- Stationary-phase cancellation on $\mathcal{O}_F^\times$: when $c(\psi) = 0$,
$2 \in \mathcal{O}_F^\times$, and $v_F(a) \le -2$, $I_\psi^*(a) = 0$. -/
theorem unitQuadGaussIntegral_of_le_neg_two [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (h2u : IsUnit (2 : 𝒪[F])) {a : Fˣ} (ha : (normalizedValuation F a).toAdd ≤ -2) :
    unitQuadGaussIntegral ψ (a : F) = 0 := by
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [unitQuadGaussIntegral_eq_sub hψ.1 (a : F) hϖ,
    show (a : F) * (ϖ : F) ^ 2 = ((a * ϖ ^ 2 : Fˣ) : F) by push_cast; rfl]
  have hv_a2 : (normalizedValuation F (a * ϖ ^ 2)).toAdd = (normalizedValuation F a).toAdd + 2 := by
    simp only [map_mul, map_pow, hϖ, toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]; ring
  by_cases heq2 : (normalizedValuation F a).toAdd = -2
  · rw [localQuadGaussIntegral_of_neg_cpow hψ hc h2u (by omega),
      localQuadGaussIntegral_of_nonneg hψ hc (by omega),
      weilConstant_of_even_valuation hψ hc h2u ⟨-1, by omega⟩, heq2]; push_cast
    rw [show (-2 : ℂ) / 2 = -1 by ring, Complex.cpow_neg_one, one_mul, mul_one, sub_self]
  · rw [localQuadGaussIntegral_of_neg_cpow hψ hc h2u (by omega),
      localQuadGaussIntegral_of_neg_cpow hψ hc h2u (by omega), weilConstant_mul_sq, hv_a2]
    push_cast
    rw [show ((normalizedValuation F a).toAdd + 2 : ℂ) / 2 =
        ((normalizedValuation F a).toAdd : ℂ) / 2 + 1 by ring,
      Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
    field_simp [hq_ne]; ring

/-- Every non-dyadic local field admits a non-square integral unit
$\delta \in \mathcal{O}_F^\times \setminus (\mathcal{O}_F^\times)^2$. -/
theorem exists_nonsquare_unit (h2u : IsUnit (2 : 𝒪[F])) : ∃ δ : 𝒪[F]ˣ, ¬ IsSquare δ := by
  obtain ⟨δ, hδ⟩ := exists_integerUnit_residue_not_isSquare h2u
  exact ⟨δ, fun ⟨x, hx⟩ ↦ hδ ⟨Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) x, by rw [hx, map_mul]⟩⟩

/-- For any non-square unit $\delta \in \mathcal{O}_F^\times$ and uniformizer $\varpi$,
$\langle \delta, \varpi \rangle_F = -1$. -/
theorem hilbertSymbol_nonsquare_unit_uniformizer (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ}
    (hδ : ¬ IsSquare δ) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1) :
    hilbertSymbol (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) δ) ϖ = -1 := by
  let u : Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) δ
  have hu : (normalizedValuation F u).toAdd = 0 := toAdd_normalizedValuation_integerUnits δ
  rcases Int.units_eq_one_or (hilbertSymbol u ϖ) with h1 | hneg1
  · rcases (hilbertSymbol_eq_one_iff_isSquare_of_valuation_zero_of_isUniformizer h2u hu
      ((isUniformizer_def ϖ).mpr hϖ)).mp h1 with ⟨y, hy⟩
    have hy0 : (normalizedValuation F y).toAdd = 0 := by
      have hsq : (normalizedValuation F (y * y)).toAdd = 0 := hy ▸ hu
      rw [map_mul, toAdd_mul] at hsq; omega
    obtain ⟨y₀, rfl⟩ := liftToIntegerUnit hy0
    exact (hδ ⟨y₀, Units.ext (Subtype.ext (congrArg Units.val hy))⟩).elim
  · exact hneg1

/-- Non-square unit twist of the order-zero Weil constant:
$\alpha_\psi(\delta a) = (-1)^{v_F(a)}\,\alpha_\psi(a)$. -/
theorem weilConstant_nonsquare_unit_mul {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    (a : Fˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) δ * a) =
      (-1 : ℂ) ^ (normalizedValuation F a).toAdd *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a := by
  let uδ : Fˣ := Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) δ
  have huδ : (normalizedValuation F uδ).toAdd = 0 := toAdd_normalizedValuation_integerUnits δ
  have hcoc := weilConstant_cocycle_eq_hilbertSymbol hψ h2u uδ a
  rw [weilConstant_unit_of_conductor_zero hψ hc h2u huδ,
    weilConstant_one_of_conductor_zero hψ hc h2u, one_mul, mul_one] at hcoc
  obtain ⟨ϖ, hπ⟩ := exists_isUniformizer (K := F); have hϖ := (isUniformizer_def ϖ).mp hπ
  set r := (normalizedValuation F a).toAdd; let v : Fˣ := a * ϖ ^ (-r)
  have hv : (normalizedValuation F v).toAdd = 0 := by
    simp only [v, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_mul, toAdd_ofAdd]
    ring
  obtain ⟨v₀, hv₀⟩ := liftToIntegerUnit hv
  have ha_eq : a = Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) v₀ * ϖ ^ r := by
    rw [hv₀]; dsimp [v]; rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hsym : ((hilbertSymbol uδ a : ℤ) : ℂ) = (-1 : ℂ) ^ r := by
    dsimp only [uδ]
    rw [ha_eq, hilbertSymbol_mul_right h2u, hilbertSymbol_integerUnits_eq_one h2u δ v₀, one_mul,
      TauCeti.hilbertSymbol_zpow_right (two_ne_zero_of_isUnit_two h2u),
      hilbertSymbol_nonsquare_unit_uniformizer h2u hδ hϖ]
    rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_zpow,
        zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]; norm_num
    · rw [hk, zpow_add_one, zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide,
        one_zpow, one_mul, zpow_add_one₀ (by norm_num), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]; norm_num
  have hpm_sq : ((-1 : ℂ) ^ r) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm r, zpow_mul]; norm_num
  rw [hsym, div_eq_iff (weilConstant_ne_zero hψ (two_ne_zero_of_isUnit_two h2u) (uδ * a))] at hcoc
  linear_combination -((-1 : ℂ) ^ r) * hcoc -
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (uδ * a) * hpm_sq

/-- Odd-valuation product formula: when $c(\psi) = 0$, $2 \in \mathcal{O}_F^\times$, and
$v_F(a), v_F(b)$ are both odd, $\alpha_\psi(a)\,\alpha_\psi(b) = \langle \varpi, -a b \rangle_F$. -/
theorem weilConstant_mul_of_odd_valuation {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) {a b : Fˣ}
    (ha : Odd (normalizedValuation F a).toAdd) (hb : Odd (normalizedValuation F b).toAdd) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b =
      (hilbertSymbol ϖ (-(a * b)) : ℤ) := by
  set r := (normalizedValuation F a).toAdd; set s := (normalizedValuation F b).toAdd
  let u : Fˣ := a * ϖ ^ (-r); let v : Fˣ := b * ϖ ^ (-s)
  have hu : (normalizedValuation F u).toAdd = 0 := by
    simp only [u, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_mul, toAdd_ofAdd]
    ring
  have hv : (normalizedValuation F v).toAdd = 0 := by
    simp only [v, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_mul, toAdd_ofAdd]
    ring
  rw [show a = u * ϖ ^ r by dsimp [u]; group, show b = v * ϖ ^ s by dsimp [v]; group,
    weilConstant_unit_mul_odd_pow hψ hc h2u hu hϖ ha,
    weilConstant_unit_mul_odd_pow hψ hc h2u hv hϖ hb,
    show (((hilbertSymbol ϖ u : ℤ) : ℂ) * weilConstant hψ _ ϖ) *
      (((hilbertSymbol ϖ v : ℤ) : ℂ) * weilConstant hψ _ ϖ) =
      ((hilbertSymbol ϖ u : ℤ) : ℂ) * ((hilbertSymbol ϖ v : ℤ) : ℂ) *
        weilConstant hψ _ ϖ ^ 2 by ring,
    weilConstant_sq_uniformizer hψ hc h2u hϖ]
  rcases ha.add_odd hb with ⟨m, hm⟩
  have hab_sq : -(u * ϖ ^ r * (v * ϖ ^ s)) = (-1 * u * v) * (ϖ ^ m) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, show m * (2 : ℕ) = r + s by push_cast; omega, zpow_add]
    ext; push_cast; ring
  rw [hab_sq, hilbertSymbol_mul_sq_right, hilbertSymbol_mul_right h2u ϖ (-1 * u) v,
    hilbertSymbol_mul_right h2u ϖ (-1) u]
  simp only [Units.val_mul, Int.cast_mul]; ring

end CocycleAndNonDyadic

/-! ### Standard Order-Zero Additive Character and Explicit Weil Constant on $\mathbb{Q}_p$ -/

section PadicWeilConstant

private lemma padic_norm_eq_normalizedAbsoluteValue (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) :
    ‖z‖ = (normalizedAbsoluteValue ℚ_[p] z : ℝ) := by
  have h : (normalizedAbsoluteValue ℚ_[p] z : ℝ≥0) = ‖z‖₊ :=
    Padic.normalizedAbsoluteValue_eq_nnnorm p z
  exact (congrArg NNReal.toReal h).symm

private lemma exists_padic_rat_approx (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ rk : ℤ × ℕ, x - (rk.1 : ℚ_[p]) / (p : ℚ_[p]) ^ rk.2 ∈ 𝒪[ℚ_[p]] := by
  obtain ⟨m, hm⟩ := exists_mem_localLatticeBox (F := ℚ_[p]) (d := 1) (fun _ ↦ x)
  let k : ℕ := (-m).toNat
  have hxk : x ∈ valuationBall ℚ_[p] (-(k : ℤ)) :=
    valuationBall_antitone (by omega) (mem_localLatticeBox_iff.mp hm 0)
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hpkx : (p : ℚ_[p]) ^ k * x ∈ (𝒪[ℚ_[p]] : Set ℚ_[p]) := by
    rw [← valuationBall_zero]
    have hmul := mul_mem_valuationBall
      (unit_mem_valuationBall_toAdd (Units.mk0 ((p : ℚ_[p]) ^ k) hp0)) hxk
    rwa [Padic.toAdd_normalizedValuation_mk0_natCast_pow (p := p) k hp0, add_neg_cancel] at hmul
  let y : ℤ_[p] := Padic.integerRingEquiv p ⟨(p : ℚ_[p]) ^ k * x, hpkx⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k y)
  refine ⟨((y.appr k : ℤ), k), ?_⟩
  have hsub : x - ((y.appr k : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ k =
      (((Padic.integerRingEquiv p).symm z : 𝒪[ℚ_[p]]) : ℚ_[p]) := by
    have hy_coe : (y : ℚ_[p]) = (p : ℚ_[p]) ^ k * x :=
      Padic.coe_integerRingEquiv_apply (p := p) ⟨(p : ℚ_[p]) ^ k * x, hpkx⟩
    have hz_coe : (y : ℚ_[p]) - ((y.appr k : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ k * (z : ℚ_[p]) := by
      exact_mod_cast congrArg (fun w : ℤ_[p] ↦ (w : ℚ_[p])) hz
    rw [Padic.coe_integerRingEquiv_symm_apply, Int.cast_natCast]
    field_simp [hp0]; linear_combination hz_coe - hy_coe
  rw [hsub]; exact ((Padic.integerRingEquiv p).symm z).2

private lemma padic_exp_eq_of_sub_mem_integer (p : ℕ) [Fact p.Prime] {x : ℚ_[p]}
    {r₁ r₂ : ℤ} {k₁ k₂ : ℕ}
    (h₁ : x - (r₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ ∈ 𝒪[ℚ_[p]])
    (h₂ : x - (r₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ ∈ 𝒪[ℚ_[p]]) :
    Complex.exp (-2 * Real.pi * Complex.I * (r₁ : ℂ) / (p : ℂ) ^ k₁) =
      Complex.exp (-2 * Real.pi * Complex.I * (r₂ : ℂ) / (p : ℂ) ^ k₂) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdiff : (r₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ - (r₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ ∈ 𝒪[ℚ_[p]] := by
    convert 𝒪[ℚ_[p]].sub_mem h₁ h₂ using 1; ring
  have hnorm_diff : ‖(r₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ - (r₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁‖ ≤ 1 := by
    rw [padic_norm_eq_normalizedAbsoluteValue]
    exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one _).mp hdiff
  have hnorm_pk : ‖(p : ℚ_[p]) ^ (k₁ + k₂)‖ = (p : ℝ) ^ (-((k₁ + k₂ : ℕ) : ℤ)) := by
    have hp_pow : (p : ℚ_[p]) ^ (k₁ + k₂) ≠ 0 := pow_ne_zero _ hp_ne
    have habs := normalizedAbsoluteValue_coe (K := ℚ_[p]) (Units.mk0 _ hp_pow)
    rw [Padic.natCard_residueField,
      Padic.toAdd_normalizedValuation_mk0_natCast_pow (p := p) (k₁ + k₂) hp_pow] at habs
    rw [padic_norm_eq_normalizedAbsoluteValue, show (p : ℚ_[p]) ^ (k₁ + k₂) =
      ((Units.mk0 _ hp_pow : ℚ_[p]ˣ) : ℚ_[p]) from rfl, habs]; push_cast; rfl
  have hint_eq : ((r₂ * (p : ℤ) ^ k₁ - r₁ * (p : ℤ) ^ k₂ : ℤ) : ℚ_[p]) =
      ((r₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ - (r₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁) *
        (p : ℚ_[p]) ^ (k₁ + k₂) := by
    push_cast; rw [pow_add]; field_simp [hp_ne]
  have hdvd : ((p : ℤ) ^ (k₁ + k₂)) ∣ (r₂ * (p : ℤ) ^ k₁ - r₁ * (p : ℤ) ^ k₂) :=
    (Padic.norm_int_le_pow_iff_dvd _ (k₁ + k₂)).mp <| by
      rw [hint_eq, norm_mul, hnorm_pk]; exact mul_le_of_le_one_left (by positivity) hnorm_diff
  rcases hdvd with ⟨m, hm⟩
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, ?_⟩
  have hm_c : (r₂ : ℂ) * (p : ℂ) ^ k₁ - (r₁ : ℂ) * (p : ℂ) ^ k₂ =
      (p : ℂ) ^ k₁ * (p : ℂ) ^ k₂ * (m : ℂ) := by rw [← pow_add]; exact_mod_cast hm
  have heq_sub : -2 * Real.pi * Complex.I * (r₁ : ℂ) / (p : ℂ) ^ k₁ -
      -2 * Real.pi * Complex.I * (r₂ : ℂ) / (p : ℂ) ^ k₂ = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hp_c]; linear_combination hm_c
  linear_combination heq_sub

/-- The standard unramified additive character $\psi(x) = \exp(-2\pi i \{x\}_p)$ on $\mathbb{Q}_p$,
trivial on $\mathbb{Z}_p$ and sending $r / p^k$ to $\exp(-2\pi i r / p^k)$. -/
noncomputable def padicNegStdAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ where
  toFun x :=
    let rk := (exists_padic_rat_approx p x).choose
    Complex.exp (-2 * Real.pi * Complex.I * (rk.1 : ℂ) / (p : ℂ) ^ rk.2)
  map_zero_eq_one' := by
    have h := padic_exp_eq_of_sub_mem_integer p (exists_padic_rat_approx p 0).choose_spec
      (r₂ := 0) (k₂ := 0) (by rw [Int.cast_zero, zero_div, sub_self]; exact zero_mem _)
    rw [h]; simp
  map_add_eq_mul' x y := by
    set rx := (exists_padic_rat_approx p x).choose; set ry := (exists_padic_rat_approx p y).choose
    have hx : x - (rx.1 : ℚ_[p]) / (p : ℚ_[p]) ^ rx.2 ∈ 𝒪[ℚ_[p]] :=
      (exists_padic_rat_approx p x).choose_spec
    have hy : y - (ry.1 : ℚ_[p]) / (p : ℚ_[p]) ^ ry.2 ∈ 𝒪[ℚ_[p]] :=
      (exists_padic_rat_approx p y).choose_spec
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hxy : (x + y) - ((rx.1 * (p : ℤ) ^ ry.2 + ry.1 * (p : ℤ) ^ rx.2 : ℤ) : ℚ_[p]) /
        (p : ℚ_[p]) ^ (rx.2 + ry.2) ∈ 𝒪[ℚ_[p]] := by
      convert 𝒪[ℚ_[p]].add_mem hx hy using 1; push_cast; rw [pow_add]; field_simp [hp_ne]; ring
    change Complex.exp (-2 * Real.pi * Complex.I *
        ((exists_padic_rat_approx p (x + y)).choose.1 : ℂ) /
        (p : ℂ) ^ (exists_padic_rat_approx p (x + y)).choose.2) =
      Complex.exp (-2 * Real.pi * Complex.I * (rx.1 : ℂ) / (p : ℂ) ^ rx.2) *
        Complex.exp (-2 * Real.pi * Complex.I * (ry.1 : ℂ) / (p : ℂ) ^ ry.2)
    rw [padic_exp_eq_of_sub_mem_integer p (exists_padic_rat_approx p (x + y)).choose_spec hxy,
      ← Complex.exp_add]
    congr 1; push_cast; rw [pow_add]; field_simp [hp_c]; ring

private lemma padicNegStdAddChar_apply_of_sub_mem_integer (p : ℕ) [Fact p.Prime] {x : ℚ_[p]}
    {r : ℤ} {k : ℕ} (h : x - (r : ℚ_[p]) / (p : ℚ_[p]) ^ k ∈ 𝒪[ℚ_[p]]) :
    padicNegStdAddChar p x = Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ) ^ k) :=
  padic_exp_eq_of_sub_mem_integer p (exists_padic_rat_approx p x).choose_spec h

/-- Evaluation of `padicNegStdAddChar p` at $r / p^k$ ($r \in \mathbb{Z}, k \in \mathbb{N}$). -/
@[simp, grind =]
theorem padicNegStdAddChar_apply_intCast_div_pow (p : ℕ) [Fact p.Prime] (r : ℤ) (k : ℕ) :
    padicNegStdAddChar p ((r : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ) ^ k) :=
  padicNegStdAddChar_apply_of_sub_mem_integer p (by rw [sub_self]; exact zero_mem _)

/-- Evaluation of `padicNegStdAddChar p` at $r / p$ ($r \in \mathbb{Z}$). -/
@[simp, grind =]
theorem padicNegStdAddChar_apply_intCast_div_natCast (p : ℕ) [Fact p.Prime] (r : ℤ) :
    padicNegStdAddChar p ((r : ℚ_[p]) / (p : ℚ_[p])) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ)) := by
  simpa using padicNegStdAddChar_apply_intCast_div_pow p r 1

/-- `padicNegStdAddChar p` is identically $1$ on $\mathcal{O}_{\mathbb{Q}_p} = \mathbb{Z}_p$. -/
theorem padicNegStdAddChar_eq_one_of_mem_integer (p : ℕ) [Fact p.Prime] {x : ℚ_[p]}
    (hx : x ∈ 𝒪[ℚ_[p]]) : padicNegStdAddChar p x = 1 := by
  simpa using padicNegStdAddChar_apply_of_sub_mem_integer p (r := 0) (k := 0) (by simpa using hx)

/-- Uniqueness of `padicNegStdAddChar p`. -/
theorem eq_padicNegStdAddChar_of_apply_intCast_div_pow (p : ℕ) [Fact p.Prime]
    {ψ : AddChar ℚ_[p] ℂ} (h_int : ∀ x ∈ (𝒪[ℚ_[p]] : Set ℚ_[p]), ψ x = 1)
    (h_div : ∀ (r : ℤ) (k : ℕ), ψ ((r : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ) ^ k)) :
    ψ = padicNegStdAddChar p := by
  ext x; let rk := (exists_padic_rat_approx p x).choose
  have hspec := (exists_padic_rat_approx p x).choose_spec
  rw [padicNegStdAddChar_apply_of_sub_mem_integer p hspec]
  conv_lhs => rw [show x = (x - (rk.1 : ℚ_[p]) / (p : ℚ_[p]) ^ rk.2) +
    (rk.1 : ℚ_[p]) / (p : ℚ_[p]) ^ rk.2 by ring]
  rw [AddChar.map_add_eq_mul, h_int _ hspec, one_mul, h_div]

private lemma padicNegStdAddChar_inv_prime_ne_one (p : ℕ) [Fact p.Prime] :
    padicNegStdAddChar p (((1 : ℤ) : ℚ_[p]) / (p : ℚ_[p])) ≠ 1 := by
  rw [padicNegStdAddChar_apply_intCast_div_natCast]; intro h1
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hnp_z : (-1 : ℤ) = n * (p : ℤ) := by
    exact_mod_cast mul_left_cancel₀ hpi_ne (show (2 * Real.pi * Complex.I : ℂ) * (-1 : ℂ) =
      (2 * Real.pi * Complex.I : ℂ) * ((n : ℂ) * (p : ℂ)) by
        have hmul := congrArg (· * (p : ℂ)) hn; simp [div_mul_cancel₀ _ hp_c] at hmul
        linear_combination hmul)
  have hdvd : (p : ℤ) ∣ 1 := ⟨-n, by linarith⟩
  have hp1 : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  exact absurd (by exact_mod_cast hp1 : p ≤ 1) (not_le.mpr (Fact.out : p.Prime).one_lt)

/-- `padicNegStdAddChar p` is a smooth nontrivial unitary additive character on $\mathbb{Q}_p$. -/
theorem isSmoothUnitaryAddChar_padicNegStdAddChar (p : ℕ) [Fact p.Prime] :
    IsSmoothUnitaryAddChar (padicNegStdAddChar p) := by
  rw [isSmoothUnitaryAddChar_iff]
  have hlc : IsLocallyConstant (padicNegStdAddChar p) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
    have hopen : IsOpen (x +ᵥ (𝒪[ℚ_[p]] : Set ℚ_[p])) :=
      (valuationBall_zero (K := ℚ_[p]) ▸ isOpen_valuationBall (F := ℚ_[p]) 0).vadd x
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨0, zero_mem _, add_zero x⟩) ?_
    rintro y ⟨u, hu, rfl⟩
    change padicNegStdAddChar p (x + u) = padicNegStdAddChar p x
    rw [AddChar.map_add_eq_mul, padicNegStdAddChar_eq_one_of_mem_integer p hu, mul_one]
  refine ⟨hlc.continuous, fun x ↦ ?_, ((1 : ℤ) : ℚ_[p]) / (p : ℚ_[p]),
    padicNegStdAddChar_inv_prime_ne_one p⟩
  let rk := (exists_padic_rat_approx p x).choose
  rw [padicNegStdAddChar_apply_of_sub_mem_integer p (exists_padic_rat_approx p x).choose_spec,
    show -2 * Real.pi * Complex.I * (rk.1 : ℂ) / (p : ℂ) ^ rk.2 =
      ((-2 * Real.pi * (rk.1 : ℝ) / (p : ℝ) ^ rk.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `padicNegStdAddChar p` has order zero (conductor $0$). -/
theorem isOrderZeroAddChar_padicNegStdAddChar (p : ℕ) [Fact p.Prime] :
    IsOrderZeroAddChar (padicNegStdAddChar p) := by
  rw [isOrderZeroAddChar_iff]
  refine ⟨isSmoothUnitaryAddChar_padicNegStdAddChar p,
    fun x hx ↦ padicNegStdAddChar_eq_one_of_mem_integer p hx,
    ((1 : ℤ) : ℚ_[p]) / (p : ℚ_[p]), ?_, padicNegStdAddChar_inv_prime_ne_one p⟩
  let up : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmem := unit_mem_valuationBall_toAdd up⁻¹
  rw [map_inv, (isUniformizer_def up).mp (TauCeti.Padic.isUniformizer_natCast_self p),
    toAdd_inv, toAdd_ofAdd] at hmem
  simpa [up, one_div] using hmem

/-- The conductor of `padicNegStdAddChar p` is $0$. -/
@[simp, grind =]
theorem addCharConductor_padicNegStdAddChar (p : ℕ) [Fact p.Prime] :
    addCharConductor (isSmoothUnitaryAddChar_padicNegStdAddChar p) = 0 := by
  rcases isOrderZeroAddChar_iff.mp (isOrderZeroAddChar_padicNegStdAddChar p) with
    ⟨_, htriv, hnontriv⟩
  exact (addCharConductor_eq_iff _ 0).mpr ⟨by rwa [valuationBall_zero], by rwa [zero_sub]⟩

/-- **Sharpness of odd valuations on $\mathbb{Q}_3$:** for the even-valuation elements
$a = b = 9 = 3^2 \in 3\mathbb{Z}_3$ and uniformizer $\varpi = 3$,
$\alpha_\psi(9)\,\alpha_\psi(9) = 1 \neq -1 = \langle 3, -81 \rangle_{\mathbb{Q}_3}$. -/
theorem weilConstant_mul_even_valuation_sharpness_padic_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let a : ℚ_[3]ˣ := ϖ ^ (2 : ℕ)
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a = 1 ∧
      ((hilbertSymbol ϖ (-(a * a)) : ℤ) : ℂ) = -1 ∧
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a ≠
          (hilbertSymbol ϖ (-(a * a)) : ℤ) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; dsimp only
  set hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
  have h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  set ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num); set a : ℚ_[3]ˣ := ϖ ^ (2 : ℕ)
  have hϖ := (isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self 3)
  have hwc1 : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a = 1 := by
    rw [weilConstant_of_even_valuation hψ (addCharConductor_padicNegStdAddChar 3) h2u
      (by dsimp [a]; rw [map_pow, hϖ]; exact ⟨1, rfl⟩), mul_one]
  have hsym : hilbertSymbol ϖ (-(a * a)) = -1 := by
    have : Invertible (2 : ℚ_[3]) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2u)
    rw [show -(a * a) = (-1 : ℚ_[3]ˣ) * (ϖ ^ (2 : ℕ)) ^ 2 by ext; dsimp [a]; ring,
      hilbertSymbol_mul_sq_right, hilbertSymbol_comm]
    exact Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 rfl
  refine ⟨hwc1, by rw [hsym]; norm_num, by rw [hwc1, hsym]; norm_num⟩

/-- **Explicit $p$-adic Weil constant at $p$:** for an odd prime $p$ and `padicNegStdAddChar p`,
$\alpha_\psi(p) = 1$ if $p \equiv 1 \pmod{4}$ and $\alpha_\psi(p) = -i$ if $p \equiv 3 \pmod{4}$. -/
theorem weilConstant_padicNegStdAddChar_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    weilConstant (isSmoothUnitaryAddChar_padicNegStdAddChar p)
      (two_ne_zero_of_isUnit_two (Padic.isUnit_two_integerRing hp))
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) =
      if p % 4 = 1 then 1 else -Complex.I := by
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]; let _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar p
  let h2u := Padic.isUnit_two_integerRing (p := p) hp
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let ϖ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  have hϖ := (isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self p)
  have hinv_eq : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ⁻¹ := by
    conv_lhs => rw [show ϖ = ϖ⁻¹ * ϖ ^ 2 by group]; exact weilConstant_mul_sq hψ _ ϖ⁻¹ ϖ
  have hv_inv : (normalizedValuation ℚ_[p] ϖ⁻¹).toAdd = -1 := by
    rw [map_inv, hϖ, toAdd_inv, toAdd_ofAdd]
  have hgauss := localQuadGaussIntegral_of_neg hψ (addCharConductor_padicNegStdAddChar p) h2u
    (a := ϖ⁻¹) (by omega)
  have habs_inv : (normalizedAbsoluteValue ℚ_[p] ((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) : ℝ) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt p : ℝ)⁻¹ := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [normalizedAbsoluteValue_coe, Padic.natCard_residueField, hv_inv, neg_neg, zpow_one]
    push_cast; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le]
  let C (r : ℕ) : Set ℚ_[p] := (r : ℚ_[p]) +ᵥ valuationBall ℚ_[p] 1
  have hC_meas (r : ℕ) : MeasurableSet (C r) := ((isOpen_valuationBall 1).vadd _).measurableSet
  have hC_sub (r : ℕ) : C r ⊆ (𝒪[ℚ_[p]] : Set ℚ_[p]) := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [← valuationBall_zero, vadd_eq_add]
    exact add_mem_valuationBall (valuationBall_zero (K := ℚ_[p]) ▸ natCast_mem 𝒪[ℚ_[p]] r)
      (valuationBall_antitone zero_le_one hz)
  have hball1_norm (z : ℚ_[p]) : z ∈ valuationBall ℚ_[p] 1 ↔ ‖z‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, Padic.natCard_residueField,
      padic_norm_eq_normalizedAbsoluteValue,
      show (p : ℝ) ^ (-1 : ℤ) = (((p : ℚ≥0) ^ (-1 : ℤ) : ℚ≥0) : ℝ) by push_cast; rfl,
      NNRat.cast_le]
  have hC_disj : Set.Pairwise (↑(Finset.range p)) (Function.onFun Disjoint C) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    refine Set.disjoint_left.mpr fun x ⟨z₁, hz₁, hx₁⟩ ⟨z₂, hz₂, hx₂⟩ ↦ hne ?_
    have hdiff : (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ℚ_[p]) ∈ valuationBall ℚ_[p] 1 := by
      convert add_mem_valuationBall hz₂ (neg_mem_valuationBall hz₁) using 1
      dsimp only at hx₁ hx₂; rw [vadd_eq_add] at hx₁ hx₂; push_cast; linear_combination hx₁ - hx₂
    rcases (Padic.norm_int_le_pow_iff_dvd _ 1).mp ((hball1_norm _).mp hdiff) with ⟨m, hm⟩
    rw [pow_one] at hm
    have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < p := by rw [abs_lt]; omega
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hge : (p : ℤ) ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := by
        rw [hm, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg p) (Int.one_le_abs hm_ne)
      omega
    rw [hm0, mul_zero] at hm; omega
  have hC_union : (⋃ r ∈ Finset.range p, C r) = (𝒪[ℚ_[p]] : Set ℚ_[p]) := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨r, _, hx⟩ ↦ hC_sub r hx, fun hx ↦ ?_⟩
    let y : ℤ_[p] := Padic.integerRingEquiv p ⟨x, hx⟩
    refine ⟨y.appr 1, Finset.mem_range.mpr (by simpa using PadicInt.appr_lt y 1),
      x - (y.appr 1 : ℚ_[p]), ?_, by simp [vadd_eq_add]⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 y)
    have hxz : x - (y.appr 1 : ℚ_[p]) = (p : ℚ_[p]) * (z : ℚ_[p]) := by
      have hy := Padic.coe_integerRingEquiv_apply (p := p) ⟨x, hx⟩
      have hz_c : (y : ℚ_[p]) - (y.appr 1 : ℚ_[p]) = (p : ℚ_[p]) ^ 1 * (z : ℚ_[p]) := by
        exact_mod_cast congrArg (fun w : ℤ_[p] ↦ (w : ℚ_[p])) hz
      rw [pow_one] at hz_c; linear_combination hz_c - hy
    have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) := by
      have habs := normalizedAbsoluteValue_coe (K := ℚ_[p]) ϖ
      rw [Padic.natCard_residueField, hϖ, toAdd_ofAdd] at habs
      rw [padic_norm_eq_normalizedAbsoluteValue, show (p : ℚ_[p]) = (ϖ : ℚ_[p]) from rfl, habs]
      push_cast; rfl
    rw [hxz, hball1_norm, norm_mul, hnorm_p]; exact mul_le_of_le_one_right (by positivity) z.2
  have hint_sum : localQuadGaussIntegral (padicNegStdAddChar p) ((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) =
      (p : ℂ)⁻¹ * ZMod.quadGaussSum (-1) p := by
    have hf_cont : Continuous (fun x : ℚ_[p] ↦
        padicNegStdAddChar p (((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x ^ 2)) :=
      hψ.1.comp (((continuous_id (X := ℚ_[p])).pow 2).const_mul (((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p])))
    rw [localQuadGaussIntegral_def, ← hC_union,
      integral_biUnion_finset (Finset.range p) (fun r _ ↦ hC_meas r) hC_disj fun r _ ↦
        hf_cont.continuousOn.integrableOn_compact ((isCompact_valuationBall 1).vadd _)]
    have hterm (r : ℕ) :
        ∫ x in C r, padicNegStdAddChar p (((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x ^ 2)
          ∂(localAddHaar ℚ_[p]) =
          (p : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * (r : ℂ) ^ 2 / p) := by
      rw [setIntegral_congr_fun (hC_meas r)
          (g := fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * (r : ℂ) ^ 2 / p))
          fun x ⟨z, hz, hzx⟩ ↦ by
          dsimp only at hzx; rw [vadd_eq_add] at hzx; subst hzx
          obtain ⟨w, hw⟩ : ∃ w : 𝒪[ℚ_[p]], z = (p : ℚ_[p]) * (w : ℚ_[p]) := by
            have hball1 := valuationBall_eq_smul_integer hϖ 1; rw [zpow_one] at hball1
            rw [hball1] at hz; rcases hz with ⟨w0, hw0, rfl⟩; exact ⟨⟨w0, hw0⟩, rfl⟩
          have hsub : ((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * ((r : ℚ_[p]) + z) ^ 2 -
              (((r : ℤ) ^ 2 : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ 1 ∈ 𝒪[ℚ_[p]] := by
            have heq : ((ϖ⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * ((r : ℚ_[p]) + z) ^ 2 -
                (((r : ℤ) ^ 2 : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ 1 =
                (((r : 𝒪[ℚ_[p]]) * w + (r : 𝒪[ℚ_[p]]) * w +
                  (p : 𝒪[ℚ_[p]]) * w ^ 2 : 𝒪[ℚ_[p]]) : ℚ_[p]) := by
              rw [hw]; change (p : ℚ_[p])⁻¹ * ((r : ℚ_[p]) + (p : ℚ_[p]) * (w : ℚ_[p])) ^ 2 -
                ((r : ℚ_[p]) ^ 2) / (p : ℚ_[p]) ^ 1 = _
              push_cast; field_simp [hp0]; ring
            rw [heq]; exact Subtype.prop _
          rw [padicNegStdAddChar_apply_of_sub_mem_integer p hsub, pow_one]
          congr 1; push_cast; ring,
        setIntegral_const, Complex.real_smul]; congr 1
      dsimp [C, Measure.real]
      rw [measure_vadd, localAddHaar_valuationBall, Padic.natCard_residueField, zpow_neg_one,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp_rw [hterm, ← Finset.mul_sum, ZMod.quadGaussSum_def]
  have ha_ne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩; simp
  rw [hint_sum, habs_inv, ZMod.quadGaussSum_prime hp ha_ne, legendreSym.at_neg_one hp,
    Complex.ofReal_inv] at hgauss
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos))
  have hp_sqrt : (p : ℂ)⁻¹ * (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ)⁻¹ := by
    have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg p)
    field_simp [hp_c, hsqrt_ne]; linear_combination hsq
  have hwc_inv : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ⁻¹ =
      (ZMod.χ₄ p : ℂ) * Complex.I ^ ((p - 1) / 2 % 2) := by
    apply mul_right_cancel₀ (inv_ne_zero hsqrt_ne)
    calc weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ⁻¹ * (Real.sqrt p : ℂ)⁻¹
        = (p : ℂ)⁻¹ * ((ZMod.χ₄ p : ℂ) * Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ)) :=
          hgauss.symm
      _ = ((ZMod.χ₄ p : ℂ) * Complex.I ^ ((p - 1) / 2 % 2)) *
            ((p : ℂ)⁻¹ * (Real.sqrt p : ℂ)) := by ring
      _ = ((ZMod.χ₄ p : ℂ) * Complex.I ^ ((p - 1) / 2 % 2)) * (Real.sqrt p : ℂ)⁻¹ := by
          rw [hp_sqrt]
  rw [hinv_eq, hwc_inv, ZMod.χ₄_nat_mod_four]
  have hmod2 : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · rw [h1, show (p - 1) / 2 % 2 = 0 by omega]; simp
  · have hχ3 : ZMod.χ₄ 3 = -1 := by decide
    rw [h3, show (p - 1) / 2 % 2 = 1 by omega]; simp [hχ3]

end PadicWeilConstant

end IsNonarchimedeanLocalField
