/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# Real Algebraic Units, Pisot Units, and Salem Units

This module defines real algebraic units (`Real.IsAlgebraicUnit`), Pisot units
(`Real.IsPisotUnit`), and Salem units (`Real.IsSalemUnit`) on top of `TauCeti.IsPisot` and
`Real.IsSalem`, establishes their unit-group characterization in `integralClosure ℤ ℝ`, their
integer minimal-polynomial constant-term criterion `IsUnit ((minpoly ℤ x).coeff 0)`, membership of
inverses and integer powers in `Algebra.adjoin ℤ {x}`, and explicit quadratic/quartic witnesses
(`1 + Real.sqrt 2`, `2`, `0`, and `salemBeta1`).

## Main declarations

* `Real.IsAlgebraicUnit`, `Real.isAlgebraicUnit_def`, `Real.isAlgebraicUnit_iff`,
  `Real.IsAlgebraicUnit.inv`, `Real.isAlgebraicUnit_iff_mem_units_integralClosure`,
  `Real.isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero`.
* `Real.mem_adjoin_int_inv_of_isAlgebraicUnit`, `Real.mem_adjoin_int_zpow_of_isAlgebraicUnit`.
* `Real.IsPisotUnit`, `Real.isPisotUnit_def`, `Real.isPisotUnit_iff`,
  `Real.isPisotUnit_one_add_sqrt_two`, `Real.not_isPisotUnit_two`.
* `Real.IsSalemUnit`, `Real.isSalemUnit_def`, `Real.isSalemUnit_iff`,
  `Real.isSalemUnit_salemBeta1`, `Real.IsPisotUnit.not_isSalemUnit`.
-/

@[expose] public section

open Polynomial

namespace Real

private lemma aeval_mem_adjoin_int (x : ℝ) (P : ℤ[X]) :
    aeval x P ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨P, rfl⟩

/-- A real number `x` is an *algebraic unit* if `x ≠ 0` and both `x` and `x⁻¹` are integral over
`ℤ`. -/
def IsAlgebraicUnit (x : ℝ) : Prop :=
  x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹

/-- Definitional expansion of `Real.IsAlgebraicUnit`. -/
theorem isAlgebraicUnit_def {x : ℝ} :
    x.IsAlgebraicUnit ↔ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := Iff.rfl

@[simp, grind =] theorem isAlgebraicUnit_iff {x : ℝ} :
    x.IsAlgebraicUnit ↔ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := Iff.rfl

/-- Every real algebraic unit is nonzero. -/
theorem IsAlgebraicUnit.ne_zero {x : ℝ} (h : x.IsAlgebraicUnit) : x ≠ 0 := h.1

/-- Every real algebraic unit is integral over `ℤ`. -/
theorem IsAlgebraicUnit.isIntegral {x : ℝ} (h : x.IsAlgebraicUnit) : IsIntegral ℤ x := h.2.1

/-- The multiplicative inverse of a real algebraic unit is integral over `ℤ`. -/
theorem IsAlgebraicUnit.isIntegral_inv {x : ℝ} (h : x.IsAlgebraicUnit) : IsIntegral ℤ x⁻¹ := h.2.2

/-- The multiplicative inverse of a real algebraic unit is a real algebraic unit. -/
theorem IsAlgebraicUnit.inv {x : ℝ} (h : x.IsAlgebraicUnit) : x⁻¹.IsAlgebraicUnit :=
  ⟨inv_ne_zero h.ne_zero, h.isIntegral_inv, (inv_inv x).symm ▸ h.isIntegral⟩

/-- A real number `x` is an algebraic unit if and only if it is the coercion of a unit in the ring
of real algebraic integers `integralClosure ℤ ℝ`. -/
theorem isAlgebraicUnit_iff_mem_units_integralClosure {x : ℝ} :
    x.IsAlgebraicUnit ↔ ∃ u : (integralClosure ℤ ℝ)ˣ, (u : ℝ) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨⟨⟨x, hx.isIntegral⟩, ⟨x⁻¹, hx.isIntegral_inv⟩,
      Subtype.ext (mul_inv_cancel₀ hx.ne_zero), Subtype.ext (inv_mul_cancel₀ hx.ne_zero)⟩, rfl⟩
  · subst hu
    have hmul : (u : ℝ) * ((↑u⁻¹ : integralClosure ℤ ℝ) : ℝ) = 1 :=
      congr_arg Subtype.val u.val_inv
    have hne : (u : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hinv : (u : ℝ)⁻¹ = ((↑u⁻¹ : integralClosure ℤ ℝ) : ℝ) :=
      inv_eq_of_mul_eq_one_right hmul
    exact ⟨hne, (u : integralClosure ℤ ℝ).2, hinv ▸ (↑u⁻¹ : integralClosure ℤ ℝ).2⟩

private lemma exists_poly_mul_eq_one_of_isUnit_minpoly_coeff_zero {x : ℝ}
    (hu : IsUnit ((minpoly ℤ x).coeff 0)) :
    ∃ Q : ℤ[X], x * aeval x Q = 1 := by
  obtain ⟨v, hv⟩ := hu
  let p := minpoly ℤ x
  refine ⟨-C (↑v⁻¹ : ℤ) * p.divX, ?_⟩
  have hp : aeval x (X * p.divX + C (p.coeff 0)) = 0 := by
    rw [X_mul_divX_add]
    exact minpoly.aeval ℤ x
  simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at hp
  have hxdiv : x * aeval x p.divX = -((p.coeff 0 : ℤ) : ℝ) := eq_neg_of_add_eq_zero_left hp
  have hv_inv : ((↑v⁻¹ : ℤ) : ℝ) * ((v : ℤ) : ℝ) = 1 := by
    exact_mod_cast v.inv_val
  calc x * aeval x (-C (↑v⁻¹ : ℤ) * p.divX)
      = -((↑v⁻¹ : ℤ) : ℝ) * (x * aeval x p.divX) := by
          simp only [map_mul, map_neg, eq_intCast, map_intCast]; ring
    _ = ((↑v⁻¹ : ℤ) : ℝ) * ((v : ℤ) : ℝ) := by rw [hxdiv, ← hv]; ring
    _ = 1 := hv_inv

/-- A real number `x` is an algebraic unit if and only if `x` is integral over `ℤ` and the constant
coefficient `(minpoly ℤ x).coeff 0` of its integer minimal polynomial is a unit in `ℤ` (i.e.,
`± 1`). -/
theorem isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero {x : ℝ} :
    x.IsAlgebraicUnit ↔ IsIntegral ℤ x ∧ IsUnit ((minpoly ℤ x).coeff 0) := by
  refine ⟨fun hx ↦ ⟨hx.isIntegral, ?_⟩, fun ⟨hx, hu⟩ ↦ ?_⟩
  · let q := minpoly ℤ x⁻¹
    have hq_monic : q.Monic := minpoly.monic hx.isIntegral_inv
    have hrev_eval : aeval x q.reverse = 0 := by
      have : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx.ne_zero)
      rw [aeval_def, ← inv_inv x, ← invOf_eq_inv x⁻¹, eval₂_reverse_eq_zero_iff]
      simpa [aeval_def] using minpoly.aeval ℤ x⁻¹
    obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hx.isIntegral hrev_eval
    refine isUnit_of_dvd_one ⟨r.coeff 0, ?_⟩
    have hc0 := congr_arg (fun f : ℤ[X] ↦ f.coeff 0) hr
    rwa [coeff_zero_reverse, hq_monic.leadingCoeff, mul_coeff_zero] at hc0
  · obtain ⟨Q, hQ⟩ := exists_poly_mul_eq_one_of_isUnit_minpoly_coeff_zero hu
    have hne : x ≠ 0 := left_ne_zero_of_mul_eq_one hQ
    have hinv : x⁻¹ = aeval x Q := inv_eq_of_mul_eq_one_right hQ
    have hQ_int : IsIntegral ℤ (aeval x Q) :=
      Algebra.adjoin_le (S := integralClosure ℤ ℝ) (Set.singleton_subset_iff.mpr hx)
        (aeval_mem_adjoin_int x Q)
    exact ⟨hne, hx, hinv ▸ hQ_int⟩

/-- If `x : ℝ` is an algebraic unit, then `x⁻¹` belongs to the subalgebra `Algebra.adjoin ℤ {x}`
generated by `x` over `ℤ`. -/
theorem mem_adjoin_int_inv_of_isAlgebraicUnit {x : ℝ} (hx : x.IsAlgebraicUnit) :
    x⁻¹ ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  obtain ⟨_, hu⟩ := isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero.mp hx
  obtain ⟨Q, hQ⟩ := exists_poly_mul_eq_one_of_isUnit_minpoly_coeff_zero hu
  rw [inv_eq_of_mul_eq_one_right hQ]
  exact aeval_mem_adjoin_int x Q

/-- If `x : ℝ` is an algebraic unit, then every integer power `x ^ n` (`n : ℤ`) belongs to
`Algebra.adjoin ℤ {x}`. -/
theorem mem_adjoin_int_zpow_of_isAlgebraicUnit {x : ℝ} (hx : x.IsAlgebraicUnit) (n : ℤ) :
    x ^ n ∈ Algebra.adjoin ℤ ({x} : Set ℝ) := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ x) k
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem (mem_adjoin_int_inv_of_isAlgebraicUnit hx) (k + 1)

/-- Zero is not a real algebraic unit. -/
theorem not_isAlgebraicUnit_zero : ¬ (0 : ℝ).IsAlgebraicUnit :=
  fun h ↦ h.ne_zero rfl

/-- The integer `2` is not a real algebraic unit. -/
theorem not_isAlgebraicUnit_two : ¬ (2 : ℝ).IsAlgebraicUnit := by
  intro h
  have hq : IsIntegral ℤ (1 / 2 : ℚ) := by
    rw [← isIntegral_algebraMap_iff (B := ℝ)]
    simpa using h.isIntegral_inv
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have h2n : (2 * n : ℚ) = 1 := by
    rw [eq_intCast] at hn
    linarith
  have : 2 * n = 1 := by exact_mod_cast h2n
  omega

/-- The quadratic algebraic integer `1 + Real.sqrt 2` is a real algebraic unit. -/
theorem isAlgebraicUnit_one_add_sqrt_two : (1 + Real.sqrt 2).IsAlgebraicUnit := by
  rw [isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero]
  refine ⟨TauCeti.isPisot_one_add_sqrt_two.isIntegral, ?_⟩
  rw [minpoly_int_one_add_sqrt_two]
  simp

/-- A real number `x` is a *Pisot unit* if it is both a Pisot number (`TauCeti.IsPisot x`) and an
algebraic unit (`x.IsAlgebraicUnit`). -/
def IsPisotUnit (x : ℝ) : Prop :=
  TauCeti.IsPisot x ∧ x.IsAlgebraicUnit

/-- Definitional expansion of `Real.IsPisotUnit`. -/
theorem isPisotUnit_def {x : ℝ} : x.IsPisotUnit ↔ TauCeti.IsPisot x ∧ x.IsAlgebraicUnit := Iff.rfl

@[simp, grind =] theorem isPisotUnit_iff {x : ℝ} :
    x.IsPisotUnit ↔ TauCeti.IsPisot x ∧ x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  simp [IsPisotUnit]

/-- Every Pisot unit is a Pisot number. -/
theorem IsPisotUnit.isPisot {x : ℝ} (h : x.IsPisotUnit) : TauCeti.IsPisot x := h.1

/-- Every Pisot unit is an algebraic unit. -/
theorem IsPisotUnit.isAlgebraicUnit {x : ℝ} (h : x.IsPisotUnit) : x.IsAlgebraicUnit := h.2

/-- Every Pisot unit is strictly greater than `1`. -/
theorem IsPisotUnit.one_lt {x : ℝ} (h : x.IsPisotUnit) : 1 < x := h.isPisot.one_lt

/-- Every Pisot unit is integral over `ℤ`. -/
theorem IsPisotUnit.isIntegral {x : ℝ} (h : x.IsPisotUnit) : IsIntegral ℤ x :=
  h.isPisot.isIntegral

/-- The quadratic unit `1 + Real.sqrt 2` is a Pisot unit. -/
theorem isPisotUnit_one_add_sqrt_two : (1 + Real.sqrt 2).IsPisotUnit :=
  ⟨TauCeti.isPisot_one_add_sqrt_two, isAlgebraicUnit_one_add_sqrt_two⟩

/-- The Pisot number `2` is not a Pisot unit. -/
theorem not_isPisotUnit_two : ¬ (2 : ℝ).IsPisotUnit :=
  fun h ↦ not_isAlgebraicUnit_two h.isAlgebraicUnit

/-- A real number `x` is a *Salem unit* if it is both a Salem number (`x.IsSalem`) and an algebraic
unit (`x.IsAlgebraicUnit`). -/
def IsSalemUnit (x : ℝ) : Prop :=
  x.IsSalem ∧ x.IsAlgebraicUnit

/-- Definitional expansion of `Real.IsSalemUnit`. -/
theorem isSalemUnit_def {x : ℝ} : x.IsSalemUnit ↔ x.IsSalem ∧ x.IsAlgebraicUnit := Iff.rfl

@[simp, grind =] theorem isSalemUnit_iff {x : ℝ} :
    x.IsSalemUnit ↔
      (1 < x ∧ (IsIntegral ℤ x ∧ ∀ γ ∈ (minpoly ℚ x).rootSet ℂ, γ ≠ (x : ℂ) → ‖γ‖ ≤ 1) ∧
          ∃ γ ∈ (minpoly ℚ x).rootSet ℂ, ‖γ‖ = 1) ∧
        x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ := by
  simp [IsSalemUnit]

/-- Every Salem unit is a Salem number. -/
theorem IsSalemUnit.isSalem {x : ℝ} (h : x.IsSalemUnit) : x.IsSalem := h.1

/-- Every Salem unit is an algebraic unit. -/
theorem IsSalemUnit.isAlgebraicUnit {x : ℝ} (h : x.IsSalemUnit) : x.IsAlgebraicUnit := h.2

/-- Every Salem unit is strictly greater than `1`. -/
theorem IsSalemUnit.one_lt {x : ℝ} (h : x.IsSalemUnit) : 1 < x := h.isSalem.one_lt

/-- Every Salem unit is integral over `ℤ`. -/
theorem IsSalemUnit.isIntegral {x : ℝ} (h : x.IsSalemUnit) : IsIntegral ℤ x :=
  h.isSalem.isIntegral

/-- No Pisot unit is a Salem unit. -/
theorem IsPisotUnit.not_isSalemUnit {x : ℝ} (h : x.IsPisotUnit) : ¬ x.IsSalemUnit :=
  fun hs ↦ h.isPisot.not_isSalem hs.isSalem

/-- The degree-`4` Salem number `salemBeta1` (dominant real root of
`X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1`) is a Salem unit. -/
theorem isSalemUnit_salemBeta1 : salemBeta1.IsSalemUnit := by
  refine ⟨isSalem_salemBeta1, isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero.mpr
    ⟨isSalem_salemBeta1.isIntegral, ?_⟩⟩
  rw [minpoly_int_salemBeta1, salemQuarticPoly_def]
  simp

end Real
