module

public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Criterion
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.SerreSigns

/-!
# Quadratic Unramifiedness Criteria over `ℚ_[p]`

This module characterizes unramifiedness of irreducible quadratic root fields
`L = AdjoinRoot (X ^ 2 + C c₁ * X + C c₀)` over `ℚ_[p]` in terms of the discriminant
`Δ = c₁ ^ 2 - 4 * c₀`:

- For `p = 2`: `TauCeti.IsUnramified ℚ_[2] L ↔ ∃ y : ℚ_[2], y ≠ 0 ∧ Δ = 5 * y ^ 2`, which
  is equivalent via `NumberField.padicTwo_five_mul_sq_iff` to
  `∃ u : ℤ_[2]ˣ, ∃ k : ℤ, Δ = (2 : ℚ_[2]) ^ (2 * k) * (u : ℚ_[2]) ∧
  (PadicInt.toZModPow 3 (u : ℤ_[2]) : ZMod 8) = 5`.
- For `p ≠ 2`: `TauCeti.IsUnramified ℚ_[p] L ↔ ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, Δ = p ^ (2 * k) * u ∧
  ¬ IsSquare (IsLocalRing.residue ℤ_[p] (u : ℤ_[p]))`.

## Main declarations

- `NumberField.adjoinRoot_quadratic_data`: structural data for the completed-square generator
  of an irreducible quadratic root field over `ℚ_[p]`.
- `NumberField.isUnramified_adjoinRoot_quadratic_two_iff`: dyadic (`p = 2`) unramifiedness
  criterion in terms of `Δ = 5 * y ^ 2`.
- `NumberField.padicTwo_five_mul_sq_iff`: characterization of `5 * (ℚ_[2]ˣ)^2` modulo `8`.
- `NumberField.isUnramified_adjoinRoot_quadratic_odd_iff`: odd-prime (`p ≠ 2`) unramifiedness
  criterion in terms of even valuation and nonsquare residue modulo `p`.
-/

public section

noncomputable section

open Polynomial ValuativeRel
open scoped WithZero

namespace NumberField

private theorem natDegree_X_sq_add_C_mul_X_add_C {R : Type*} [CommRing R] [Nontrivial R]
    (c₁ c₀ : R) : (X ^ 2 + C c₁ * X + C c₀).natDegree = 2 := by compute_degree!

private theorem zpow_two_mul_eq_sq {K : Type*} [Field K] (a : K) (k : ℤ) :
    a ^ (2 * k) = (a ^ k) ^ 2 := by
  rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm]

private theorem adjoin_eq_top_of_finrank_eq_two {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hfin : Module.finrank F L = 2) {x : L} (hx : x ∉ Set.range (algebraMap F L)) :
    IntermediateField.adjoin F {x} = ⊤ := by
  have _ : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hmul := Module.finrank_mul_finrank F (IntermediateField.adjoin F {x}) L
  have hgt : 1 < Module.finrank F (IntermediateField.adjoin F {x}) := by
    by_contra hle
    have h1 : Module.finrank F (IntermediateField.adjoin F {x}) = 1 :=
      le_antisymm (not_lt.mp hle) Module.finrank_pos
    exact hx (IntermediateField.mem_bot.mp ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
      IntermediateField.mem_adjoin_simple_self F x))
  have hpos : 0 < Module.finrank (IntermediateField.adjoin F {x}) L := Module.finrank_pos
  rw [hfin] at hmul
  have heq : Module.finrank F (IntermediateField.adjoin F {x}) = 2 := by nlinarith
  exact IntermediateField.eq_of_le_of_finrank_eq le_top
    (by rw [heq, IntermediateField.finrank_top', hfin])

/-- Structural data for the quadratic root field `AdjoinRoot (X ^ 2 + C c₁ * X + C c₀)` over
`ℚ_[p]`: its degree is `2`, the completed-square element `η = 2 * root + c₁` satisfies
`η ^ 2 = c₁ ^ 2 - 4 * c₀`, lies outside `ℚ_[p]`, generates the extension, and `c₁ ^ 2 - 4 * c₀`
is nonzero and nonsquare in `ℚ_[p]`. -/
theorem adjoinRoot_quadratic_data {p : ℕ} [Fact p.Prime] (c₁ c₀ : ℚ_[p])
    (hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))
    [Fact (Irreducible (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))] :
    let L := AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X])
    let η : L := 2 * AdjoinRoot.root _ + algebraMap ℚ_[p] L c₁
    Module.finrank ℚ_[p] L = 2 ∧ η ^ 2 = algebraMap ℚ_[p] L (c₁ ^ 2 - 4 * c₀) ∧
      η ∉ Set.range (algebraMap ℚ_[p] L) ∧ IntermediateField.adjoin ℚ_[p] {η} = ⊤ ∧
      c₁ ^ 2 - 4 * c₀ ≠ 0 ∧ ¬ IsSquare (c₁ ^ 2 - 4 * c₀) := by
  let q : ℚ_[p][X] := X ^ 2 + C c₁ * X + C c₀
  let θ : AdjoinRoot q := AdjoinRoot.root q
  let η : AdjoinRoot q := 2 * θ + algebraMap ℚ_[p] (AdjoinRoot q) c₁
  have _ : CharZero (AdjoinRoot q) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (AdjoinRoot q)).injective
  have hfin : Module.finrank ℚ_[p] (AdjoinRoot q) = 2 := by
    rw [(AdjoinRoot.powerBasis hq_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_X_sq_add_C_mul_X_add_C]
  have hθ : θ ^ 2 + algebraMap ℚ_[p] (AdjoinRoot q) c₁ * θ +
      algebraMap ℚ_[p] (AdjoinRoot q) c₀ = 0 := by
    have h := AdjoinRoot.eval₂_root q
    simp only [q, eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X] at h
    simpa [θ, AdjoinRoot.algebraMap_eq] using h
  have hη_sq : η ^ 2 = algebraMap ℚ_[p] (AdjoinRoot q) (c₁ ^ 2 - 4 * c₀) := by
    rw [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hθ
  have hθ_notMem : θ ∉ Set.range (algebraMap ℚ_[p] (AdjoinRoot q)) := by
    rintro ⟨a, ha⟩
    have hadj : IntermediateField.adjoin ℚ_[p] {θ} = ⊤ := IntermediateField.adjoin_root_eq_top q
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨a, ha⟩] at hadj
    have h1 := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hadj
    omega
  have hη_notMem : η ∉ Set.range (algebraMap ℚ_[p] (AdjoinRoot q)) := by
    rintro ⟨a, ha⟩
    apply hθ_notMem
    refine ⟨(a - c₁) / 2, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (2 : AdjoinRoot q) ≠ 0)
    have hmul : (2 : AdjoinRoot q) * algebraMap ℚ_[p] (AdjoinRoot q) ((a - c₁) / 2) =
        algebraMap ℚ_[p] (AdjoinRoot q) (a - c₁) := by
      rw [← map_ofNat (algebraMap ℚ_[p] (AdjoinRoot q)) 2, ← map_mul,
        mul_div_cancel₀ _ two_ne_zero]
    rw [hmul, map_sub, ha]
    simp only [η]
    ring
  have hΔ_notSq : ¬ IsSquare (c₁ ^ 2 - 4 * c₀) := by
    rintro ⟨b, hb⟩
    have hsub : (η - algebraMap ℚ_[p] (AdjoinRoot q) b) *
        (η + algebraMap ℚ_[p] (AdjoinRoot q) b) = 0 := by
      have h := hη_sq
      rw [hb, ← sq, map_pow] at h
      linear_combination h
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact hη_notMem ⟨b, (sub_eq_zero.mp h1).symm⟩
    · exact hη_notMem ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h2).symm⟩
  exact ⟨hfin, hη_sq, hη_notMem, adjoin_eq_top_of_finrank_eq_two hfin hη_notMem,
    fun h0 ↦ hΔ_notSq (h0 ▸ IsSquare.zero), hΔ_notSq⟩

private theorem exists_even_valuation_of_isUnramified_sq {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L]
    (hunram : TauCeti.IsUnramified ℚ_[p] L) {η : L} (hη0 : η ≠ 0) {Δ : ℚ_[p]} (hΔ0 : Δ ≠ 0)
    (hη_sq : η ^ 2 = algebraMap ℚ_[p] L Δ) :
    ∃ (k : ℤ) (u : ℤ_[p]ˣ), Δ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) := by
  obtain ⟨u, hΔu⟩ := Padic.exists_eq_zpow_valuation_mul hΔ0
  have hmul : Units.mk0 η hη0 ^ 2 =
      Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) (Units.mk0 Δ hΔ0) :=
    Units.ext (by simpa using hη_sq)
  have hval := congrArg (fun x ↦ (TauCeti.normalizedValuation L x).toAdd) hmul
  rw [map_pow, toAdd_pow, nsmul_eq_mul, TauCeti.toAdd_normalizedValuation_algebraMap,
    hunram.ramificationIndex_eq_one] at hval
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat,
    Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0] at hval
  exact ⟨(TauCeti.normalizedValuation L (Units.mk0 η hη0)).toAdd, u, hval ▸ hΔu⟩

private theorem not_isUnramified_sq_eq_neg_one_sub_two_mul {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[2] L] [ValuativeExtension ℚ_[2] L] (he1 : TauCeti.ramificationIndex ℚ_[2] L = 1)
    {z : L} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {m : ℚ_[2]} (hm : m = 0 ∨ m = 2)
    (hzsq : z ^ 2 = -(1 + 2 * algebraMap ℚ_[2] L m)) : False := by
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[2] L).injective
  have h2L0 : (2 : L) ≠ 0 := by norm_num
  have h2L : (TauCeti.normalizedValuation L (Units.mk0 (2 : L) h2L0)).toAdd = 1 := by
    have h2m : Units.mk0 (2 : L) h2L0 =
        Units.map (algebraMap ℚ_[2] L : ℚ_[2] →* L) (Units.mk0 2 two_ne_zero) :=
      Units.ext (by simp [map_ofNat])
    rw [h2m, TauCeti.toAdd_normalizedValuation_algebraMap, he1]
    simp only [Nat.cast_one, one_mul, Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0]
    exact Padic.valuation_p
  have hv_z : valuation L z = 1 := by
    have hvsq : TauCeti.normalizedValuation L (Units.mk0 z hz0) ^ 2 = 1 := by
      rcases hm with rfl | rfl
      · rw [← map_pow, show Units.mk0 z hz0 ^ 2 = -1 from Units.ext (by simpa using hzsq),
          TauCeti.normalizedValuation_neg, map_one]
      · have hz5 : z ^ 2 = -(algebraMap ℚ_[2] L 5) := by
          rw [hzsq, ← map_ofNat (algebraMap ℚ_[2] L) 2, ← map_mul,
            ← map_one (algebraMap ℚ_[2] L), ← map_add]
          congr 2
          norm_num
        have h5u : Units.mk0 z hz0 ^ 2 =
            -(Units.map (algebraMap ℚ_[2] L : ℚ_[2] →* L) (Units.mk0 5 (by norm_num))) :=
          Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.coe_map,
            MonoidHom.coe_ofClass, Units.val_mk0, Units.val_mk0, hz5])
        rw [← map_pow, h5u, TauCeti.normalizedValuation_neg,
          TauCeti.normalizedValuation_algebraMap, he1, pow_one]
        apply Multiplicative.toAdd.injective
        rw [Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, toAdd_one,
          show (5 : ℚ_[2]) = ((5 : ℕ) : ℚ_[2]) from rfl, Padic.valuation_natCast]
        norm_num
    have hto : (TauCeti.normalizedValuation L (Units.mk0 z hz0)).toAdd = 0 := by
      have h' := congrArg Multiplicative.toAdd hvsq
      rw [toAdd_pow, nsmul_eq_mul, toAdd_one] at h'
      omega
    exact (TauCeti.normalizedValuation_eq_one_iff (Units.mk0 z hz0)).mp
      (Multiplicative.toAdd.injective (by simpa using hto))
  have hzm_ne : -(z + algebraMap ℚ_[2] L m) ≠ 0 := fun h0 ↦ by
    have hz_eq : z = -algebraMap ℚ_[2] L m := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h0)
    rw [hz_eq] at hzsq
    rcases hm with rfl | rfl
    · simp at hzsq
    · have h2' : (2 : ℚ_[2]) ^ 2 = -(1 + 2 * 2) := (algebraMap ℚ_[2] L).injective (by
        simpa [map_ofNat] using hzsq)
      norm_num at h2'
  have hv_zm : (TauCeti.normalizedValuation L (Units.mk0 (-(z + algebraMap ℚ_[2] L m))
      hzm_ne)).toAdd = 0 := by
    have hv1 : valuation L (-(z + algebraMap ℚ_[2] L m)) = 1 := by
      rw [Valuation.map_neg]
      rcases hm with rfl | rfl
      · simpa using hv_z
      · have h2mem : (2 : 𝒪[ℚ_[2]]) ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[2]] :=
          (IsLocalRing.mem_maximalIdeal _).mpr (TauCeti.Padic.irreducible_natCast_self 2).not_isUnit
        have h2v : (2 : ℚ_[2]) <ᵥ (1 : ℚ_[2]) := (Valuation.vlt_one_iff (valuation ℚ_[2])).mpr
          ((Valuation.mem_maximalIdeal_iff (v := valuation ℚ_[2])).mp h2mem)
        have h2Lv : valuation L (algebraMap ℚ_[2] L 2) < 1 := (valuation L).vlt_iff_lt.mp (by
          simpa using (ValuativeExtension.vlt_iff_vlt (A := ℚ_[2]) (B := L)).mpr h2v)
        rw [Valuation.map_add_eq_of_lt_left (valuation L) (h2Lv.trans_eq hv_z.symm), hv_z]
    exact toAdd_eq_zero.mpr ((TauCeti.normalizedValuation_eq_one_iff _).mpr hv1)
  have hmul : Units.mk0 (z - 1) (sub_ne_zero.mpr hz1) ^ 2 =
      Units.mk0 (2 : L) h2L0 * Units.mk0 (-(z + algebraMap ℚ_[2] L m)) hzm_ne := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0]
    linear_combination hzsq
  have hval := congrArg (fun x ↦ (TauCeti.normalizedValuation L x).toAdd) hmul
  rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, toAdd_mul, h2L, hv_zm, add_zero] at hval
  omega

/-- **Dyadic unramifiedness criterion**: an irreducible quadratic root field
`AdjoinRoot (X ^ 2 + C c₁ * X + C c₀)` over `ℚ_[2]` is unramified iff
`c₁ ^ 2 - 4 * c₀ = 5 * y ^ 2` for some nonzero `y : ℚ_[2]`. -/
theorem isUnramified_adjoinRoot_quadratic_two_iff (c₁ c₀ : ℚ_[2])
    (hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X]))
    [Fact (Irreducible (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X]))]
    [ValuativeRel (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X]))]
    [TopologicalSpace (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X]))]
    [IsNonarchimedeanLocalField (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X]))]
    [ValuativeExtension ℚ_[2] (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X]))] :
    TauCeti.IsUnramified ℚ_[2] (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[2][X])) ↔
      ∃ y : ℚ_[2], y ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ = 5 * y ^ 2 := by
  let q : ℚ_[2][X] := X ^ 2 + C c₁ * X + C c₀
  let L := AdjoinRoot q
  have _ : Module.Finite ℚ_[2] L := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[2] L).injective
  obtain ⟨hfin, hη_sq, hη_notMem, _, hΔ0, hΔ_notSq⟩ := adjoinRoot_quadratic_data c₁ c₀ hq_irr
  let η : L := 2 * AdjoinRoot.root q + algebraMap ℚ_[2] L c₁
  have hη0 : η ≠ 0 := fun h0 ↦ hη_notMem ⟨0, by rw [map_zero]; exact h0.symm⟩
  constructor
  · intro hunram
    have he1 := hunram.ramificationIndex_eq_one
    obtain ⟨k, u, hΔu⟩ := exists_even_valuation_of_isUnramified_sq hunram hη0 hΔ0 hη_sq
    have hΔu' : c₁ ^ 2 - 4 * c₀ = (2 : ℚ_[2]) ^ (2 * k) * (u : ℚ_[2]) := by simpa using hΔu
    obtain ⟨w, hw⟩ := TauCeti.exists_eq_neg_one_pow_mul_five_pow_mul_sq u
    let y : ℚ_[2] := (2 : ℚ_[2]) ^ k * (w : ℚ_[2])
    have hy0 : y ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ two_ne_zero) (PadicInt.coe_ne_zero.mpr w.ne_zero)
    have hyL : algebraMap ℚ_[2] L y ≠ 0 := (_root_.map_ne_zero _).mpr hy0
    let z : L := η / algebraMap ℚ_[2] L y
    have hz_notMem : z ∉ Set.range (algebraMap ℚ_[2] L) := fun ⟨a, ha⟩ ↦
      hη_notMem ⟨a * y, by rw [map_mul, ha, div_mul_cancel₀ _ hyL]⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hz_notMem ⟨0, by rw [map_zero]; exact h0.symm⟩
    have hz1 : z ≠ 1 := fun h1 ↦ hz_notMem ⟨1, by rw [map_one]; exact h1.symm⟩
    have huc : (u : ℚ_[2]) = (-1 : ℚ_[2]) ^ (TauCeti.serreEps u).val *
        (5 : ℚ_[2]) ^ (TauCeti.serreOmega u).val * (w : ℚ_[2]) ^ 2 := by
      have h5 : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
      simpa [h5] using congrArg ((↑) : ℤ_[2] → ℚ_[2]) hw
    have hy_sq : y ^ 2 = (2 : ℚ_[2]) ^ (2 * k) * (w : ℚ_[2]) ^ 2 := by
      simp only [y, mul_pow, zpow_two_mul_eq_sq]
    have hz_sq_eq : z ^ 2 = algebraMap ℚ_[2] L
        ((-1) ^ (TauCeti.serreEps u).val * (5 : ℚ_[2]) ^ (TauCeti.serreOmega u).val) := by
      rw [div_pow, hη_sq, div_eq_iff (pow_ne_zero 2 hyL), ← map_pow, ← map_mul, hΔu', huc, hy_sq]
      congr 1
      ring
    have heps := (TauCeti.serreEps u).val_lt
    have homega := (TauCeti.serreOmega u).val_lt
    interval_cases hε : (TauCeti.serreEps u).val <;>
        interval_cases hω : (TauCeti.serreOmega u).val
    · exfalso
      apply hΔ_notSq
      refine ⟨y, ?_⟩
      simp only [pow_zero, mul_one, one_mul] at huc
      rw [← sq, hΔu', huc, hy_sq]
    · refine ⟨y, hy0, ?_⟩
      simp only [pow_zero, pow_one, one_mul] at huc
      rw [hΔu', huc, hy_sq]
      ring
    · exact False.elim (not_isUnramified_sq_eq_neg_one_sub_two_mul he1 hz0 hz1 (m := 0)
        (Or.inl rfl) (by simpa [hε, hω] using hz_sq_eq))
    · refine False.elim (not_isUnramified_sq_eq_neg_one_sub_two_mul he1 hz0 hz1 (m := 2)
        (Or.inr rfl) ?_)
      rw [hz_sq_eq]
      simp only [pow_one, neg_mul, one_mul, map_neg, map_ofNat]
      norm_num
  · rintro ⟨y, hy0, hy⟩
    have hyL : algebraMap ℚ_[2] L y ≠ 0 := (_root_.map_ne_zero _).mpr hy0
    let z : L := η / algebraMap ℚ_[2] L y
    have hzsq : z ^ 2 = 5 := by
      rw [div_pow, hη_sq, hy, map_mul, map_ofNat, map_pow,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hyL)]
    have hz_notMem : z ∉ Set.range (algebraMap ℚ_[2] L) := fun ⟨a, ha⟩ ↦
      hη_notMem ⟨a * y, by rw [map_mul, ha, div_mul_cancel₀ _ hyL]⟩
    let ω : L := (z - 1) / 2
    have hω_sq : ω ^ 2 + ω - 1 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (by norm_num : (2 : L) ≠ 0))
      have hmul : (2 : L) ^ 2 * (ω ^ 2 + ω - 1) = z ^ 2 - 5 := by
        simp only [ω]
        field_simp
        ring
      rw [hmul, hzsq, sub_self, mul_zero]
    have hω_int : IsIntegral 𝒪[ℚ_[2]] ω := ⟨X ^ 2 + X - 1, by monicity!, by simpa using hω_sq⟩
    let ωO : 𝒪[L] := ⟨ω, (Valuation.Integers.isIntegral_iff_valuation_le_one
      (Valuation.integer.integers (valuation ℚ_[2])) _).mp hω_int⟩
    have hωO_top : IntermediateField.adjoin ℚ_[2] {algebraMap 𝒪[L] L ωO} = ⊤ := by
      refine adjoin_eq_top_of_finrank_eq_two hfin fun ⟨a, ha⟩ ↦ hz_notMem ⟨2 * a + 1, ?_⟩
      rw [map_add, map_mul, map_ofNat, map_one, ha]
      change 2 * ω + 1 = z
      simp only [ω]
      ring
    have hz_unit : IsUnit (aeval ωO (derivative (X ^ 2 + X - 1 : 𝒪[ℚ_[2]][X]))) := by
      have hderO : aeval ωO (derivative (X ^ 2 + X - 1 : 𝒪[ℚ_[2]][X])) = 2 * ωO + 1 := by
        rw [derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_one,
          sub_zero, map_add, map_mul, aeval_one, aeval_C, aeval_X_pow, pow_one, map_natCast,
          Nat.cast_ofNat]
      have hder : (aeval ωO (derivative (X ^ 2 + X - 1 : 𝒪[ℚ_[2]][X])) : L) = z := by
        rw [hderO]
        push_cast
        change 2 * ω + 1 = z
        simp only [ω]
        ring
      have hsq5 : (aeval ωO (derivative (X ^ 2 + X - 1 : 𝒪[ℚ_[2]][X]))) ^ 2 =
          algebraMap 𝒪[ℚ_[2]] 𝒪[L] ((Padic.integerRingEquiv 2).symm 5) := by
        apply Subtype.ext
        have h5 : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
        have hcoe : (((algebraMap 𝒪[ℚ_[2]] 𝒪[L]) ((Padic.integerRingEquiv 2).symm 5)) : L) =
            algebraMap ℚ_[2] L (((Padic.integerRingEquiv 2).symm 5 : 𝒪[ℚ_[2]]) : ℚ_[2]) :=
          Valuation.HasExtension.coe_algebraMap_valuationSubring_eq
            (ValuativeRel.valuation ℚ_[2]) (ValuativeRel.valuation L) _
        rw [SubmonoidClass.coe_pow, hder, hzsq, hcoe,
          Padic.coe_integerRingEquiv_symm_apply, h5, map_ofNat]
      exact (isUnit_pow_iff two_ne_zero).mp
        (hsq5 ▸ (TauCeti.isUnit_five_padicInt.map (Padic.integerRingEquiv 2).symm).map _)
    exact TauCeti.isUnramified_of_adjoin_eq_top_of_isUnit_aeval_derivative hωO_top
      (Subtype.ext (by simpa [ωO] using hω_sq)) hz_unit

/-- Characterization of `5 * (ℚ_[2]ˣ)^2` in `ℚ_[2]`: `d = 5 * y ^ 2` with `y ≠ 0` iff
`d = 2 ^ (2 * k) * u` for some `k : ℤ` and `u : ℤ_[2]ˣ` with `u ≡ 5 (mod 8)`. -/
theorem padicTwo_five_mul_sq_iff (d : ℚ_[2]) :
    (∃ y : ℚ_[2], y ≠ 0 ∧ d = 5 * y ^ 2) ↔
      ∃ u : ℤ_[2]ˣ, ∃ k : ℤ, d = (2 : ℚ_[2]) ^ (2 * k) * (u : ℚ_[2]) ∧
        (PadicInt.toZModPow 3 (u : ℤ_[2]) : ZMod 8) = 5 := by
  have h5 : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
  have hpow (k : ℤ) : (2 : ℚ_[2]) ^ (2 * k) = ((2 : ℚ_[2]) ^ k) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm]
  constructor
  · rintro ⟨y, hy0, rfl⟩
    obtain ⟨v, hv⟩ := Padic.exists_eq_zpow_valuation_mul hy0
    have hv' : y = (2 : ℚ_[2]) ^ y.valuation * (v : ℚ_[2]) := by simpa using hv
    refine ⟨TauCeti.isUnit_five_padicInt.unit * v ^ 2, y.valuation, ?_, ?_⟩
    · conv_lhs => rw [hv']
      rw [Units.val_mul, Units.val_pow_eq_pow_val, PadicInt.coe_mul, PadicInt.coe_pow,
        IsUnit.unit_spec, h5, mul_pow, hpow]; ring
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, IsUnit.unit_spec]
      have hsq : PadicInt.toZModPow 3 (v : ℤ_[2]) ^ 2 = 1 := by
        rw [sq]; exact PadicInt.isUnit_iff_toZModPow_three_mul_self.mp v.isUnit
      rw [hsq, mul_one, map_ofNat]
  · rintro ⟨u, k, rfl, hu⟩
    have hres : PadicInt.toZModPow 3 (5 : ℤ_[2]) = PadicInt.toZModPow 3 (u : ℤ_[2]) := by
      rw [map_ofNat]; exact hu.symm
    obtain ⟨s, hs_unit, hs⟩ := PadicInt.exists_eq_sq_mul_of_toZModPow_three_eq u.isUnit hres
    refine ⟨(2 : ℚ_[2]) ^ k * (s : ℚ_[2]),
      mul_ne_zero (zpow_ne_zero _ two_ne_zero) (PadicInt.coe_ne_zero.mpr hs_unit.ne_zero), ?_⟩
    have hsc : (u : ℚ_[2]) = (s : ℚ_[2]) ^ 2 * 5 := by
      simpa [h5] using congrArg ((↑) : ℤ_[2] → ℚ_[2]) hs
    rw [hsc, mul_pow, hpow]; ring

/-- **Odd-prime unramifiedness criterion**: for `p ≠ 2`, an irreducible quadratic root field
`AdjoinRoot (X ^ 2 + C c₁ * X + C c₀)` over `ℚ_[p]` is unramified iff `c₁ ^ 2 - 4 * c₀` has
the form `p ^ (2 * k) * u` for `k : ℤ` and `u : ℤ_[p]ˣ` with nonsquare residue modulo `p`. -/
theorem isUnramified_adjoinRoot_quadratic_odd_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c₁ c₀ : ℚ_[p]) (hq_irr : Irreducible (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))
    [Fact (Irreducible (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))]
    [ValuativeRel (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))]
    [TopologicalSpace (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))]
    [IsNonarchimedeanLocalField (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))]
    [ValuativeExtension ℚ_[p] (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X]))] :
    TauCeti.IsUnramified ℚ_[p] (AdjoinRoot (X ^ 2 + C c₁ * X + C c₀ : ℚ_[p][X])) ↔
      ∃ u : ℤ_[p]ˣ, ∃ k : ℤ, c₁ ^ 2 - 4 * c₀ = (p : ℚ_[p]) ^ (2 * k) * (u : ℚ_[p]) ∧
        ¬ IsSquare (IsLocalRing.residue ℤ_[p] (u : ℤ_[p])) := by
  let q : ℚ_[p][X] := X ^ 2 + C c₁ * X + C c₀
  let L := AdjoinRoot q
  have _ : Module.Finite ℚ_[p] L := (AdjoinRoot.powerBasis hq_irr.ne_zero).finite
  obtain ⟨_, hη_sq, hη_notMem, hη_top, hΔ0, hΔ_notSq⟩ := adjoinRoot_quadratic_data c₁ c₀ hq_irr
  let η : L := 2 * AdjoinRoot.root q + algebraMap ℚ_[p] L c₁
  have hη0 : η ≠ 0 := fun h0 ↦ hη_notMem ⟨0, by rw [map_zero]; exact h0.symm⟩
  constructor
  · intro hunram
    obtain ⟨k, u, hΔu⟩ := exists_even_valuation_of_isUnramified_sq hunram hη0 hΔ0 hη_sq
    refine ⟨u, k, hΔu, fun hsq_res ↦ hΔ_notSq ?_⟩
    let uO : 𝒪[ℚ_[p]]ˣ := Units.mapEquiv (Padic.integerRingEquiv p).symm.toMulEquiv u
    have h2u : IsUnit (2 : 𝒪[ℚ_[p]]) := Padic.isUnit_two_integerRing hp
    have huO_res :
        IsSquare (Units.map (IsLocalRing.residue 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] →* 𝓀[ℚ_[p]]) uO) := by
      let eRes := IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p).symm
      have hres_u : IsSquare (Units.map (IsLocalRing.residue ℤ_[p]).toMonoidHom u) :=
        Units.isSquare_coe_iff.mp hsq_res
      have hmap : Units.map (IsLocalRing.residue 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] →* 𝓀[ℚ_[p]]) uO =
          Units.map eRes.toMonoidHom (Units.map (IsLocalRing.residue ℤ_[p]).toMonoidHom u) := by
        apply Units.ext
        simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe, uO,
          Units.coe_mapEquiv]; rfl
      rw [hmap]; exact hres_u.map _
    have huQ : IsSquare (u : ℚ_[p]) := by
      have hu_unit :=
        Units.isSquare_coe_iff.mpr ((TauCeti.isSquare_unitsMap_subtype_iff h2u uO).mpr huO_res)
      simpa [uO] using hu_unit
    rw [hΔu, show (p : ℚ_[p]) ^ (2 * k) = ((p : ℚ_[p]) ^ k) ^ 2 by
      rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm]]
    exact (IsSquare.sq ((p : ℚ_[p]) ^ k)).mul huQ
  · rintro ⟨u, k, hΔu, _⟩
    have h2 : ¬ ringChar 𝓀[ℚ_[p]] ∣ 2 := IsLocalRing.isUnit_natCast_iff_not_dvd.mp
      (by exact_mod_cast Padic.isUnit_two_integerRing hp)
    have hval_even : (2 : ℤ) ∣ (TauCeti.normalizedValuation ℚ_[p]
        (Units.mk0 (c₁ ^ 2 - 4 * c₀) hΔ0)).toAdd := by
      rw [Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, hΔu,
        Padic.valuation_p_zpow_mul _ (PadicInt.coe_ne_zero.mpr u.ne_zero),
        PadicInt.valuation_coe, PadicInt.valuation_eq_zero_of_isUnit u.isUnit, Nat.cast_zero,
        add_zero]
      exact dvd_mul_right 2 k
    exact TauCeti.isUnramified_of_adjoin_eq_top_of_pow_eq h2 hη_top hη_sq hval_even

end NumberField
