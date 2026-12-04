module

public import PaperLib.NumberTheory.FunctionField.HasseMinkowski.Local
public import PaperLib.NumberTheory.LocalField.Classification
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import PaperLib.NumberTheory.HilbertSymbol.DyadicInert
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.LocalSymbol
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation

/-!
# Dyadic Local Degree, Hilbert Symbol Parity of `(-1, -1)`, and the Level of `2`-Adic Extensions

Over `ℚ_[2]`, the congruence `-7 ≡ 1 (mod 8)` makes `-7` a `2`-adic square while `(-1, -1)_2 = -1`,
forcing both the level `Ring.stufe ℚ_[2]` and the sum-of-squares length
`Ring.sumSqLength (7 : ℚ_[2])` to equal `4`. Passing to an arbitrary characteristic-zero
nonarchimedean local field `L` of residue characteristic `2`, `-7` remains a square via the
canonical `2`-adic embedding `TauCeti.padicToLocalField L 2 : ℚ_[2] →+* L`, so `7` and `-1` lie in
the same nonzero square class and satisfy `Ring.sumSqLength (7 : L) = Ring.stufe L ≤ 4`.

Using the local Brauer invariant `Br L ≃+ ℚ/ℤ` and restriction of the Kummer-cup quaternion class
`(-1, -1)` from `ℚ_[2]` to `L`, multiplication of invariants by `[L : ℚ_[2]]` yields the exact
dyadic parity law
`TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = (-1 : ℤˣ) ^ [L : ℚ_[2]]`,
lifted from `Type 0` to arbitrary universes `Type u` via finite-dimensionality over `ℚ_[2]`.
Consequently `(-1, -1)_L = 1` (equivalently `Ring.stufe L ≤ 2` and `Ring.sumSqLength (7 : L) ≤ 2`)
holds if and only if the `2`-adic degree `[L : ℚ_[2]] = e(L / ℚ_[2]) * f(L / ℚ_[2])` is even,
whereas `(-1, -1)_L = -1` (equivalently `Ring.stufe L = 4` and `Ring.sumSqLength (7 : L) = 4`)
holds if and only if `[L : ℚ_[2]]` is odd. Specializing to completions `v.adicCompletion K` at
dyadic places `v` of a number field `K` expresses `(-1, -1)_v`, `Ring.stufe (v.adicCompletion K)`,
and `Ring.sumSqLength (7 : v.adicCompletion K)` in terms of `NumberField.localDegreeAtTwo K v`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Padic.isSquare_neg_seven_padicTwo`, `Padic.stufe_padicTwo`, `Padic.sumSqLength_seven_padicTwo`,
  `Padic.pythagorasNumber_padicTwo`: `-7` is a square in `ℚ_[2]`, and the level, sum-of-squares
  length of `7`, and Pythagoras number of `ℚ_[2]` all equal `4`.
- `IsNonarchimedeanLocalField.isSquare_neg_seven_of_residueChar_two`,
  `IsNonarchimedeanLocalField.sumSqLength_seven_eq_stufe_of_residueChar_two`,
  `IsNonarchimedeanLocalField.stufe_le_four_of_residueChar_two`,
  `IsNonarchimedeanLocalField.stufe_eq_one_or_two_or_four_of_residueChar_two`: squareness of `-7`
  and equality `Ring.sumSqLength (7 : L) = Ring.stufe L ∈ {1, 2, 4}` in mixed characteristic
  `(0, 2)`.
- `IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_of_residueChar_two`,
  `IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_of_finitePadicExtension`,
  `IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_eq_pow_natCastValuation`,
  `IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_eq_one_iff_even`,
  `IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_eq_neg_one_iff_odd`,
  `IsNonarchimedeanLocalField.stufe_eq_four_iff_odd`,
  `IsNonarchimedeanLocalField.stufe_le_two_iff_even`,
  `IsNonarchimedeanLocalField.sumSqLength_seven_eq_four_iff_odd`,
  `IsNonarchimedeanLocalField.sumSqLength_seven_le_two_iff_even`: universe-polymorphic dyadic
  degree parity formula for `(-1, -1)_L`, `Ring.stufe L`, and `Ring.sumSqLength (7 : L)`, together
  with explicit even-degree unramified quadratic witnesses on `TauCeti.UnramifiedQuadratic`.
- `NumberField.localDegreeAtTwo`, `NumberField.localDegreeAtTwo_eq_finrank_padicTwo`,
  `NumberField.hilbertSymbol_neg_one_self_adicCompletion_of_dyadic`,
  `NumberField.hilbertSymbol_neg_one_self_adicCompletion_eq_one_iff_even`,
  `NumberField.hilbertSymbol_neg_one_self_adicCompletion_eq_neg_one_iff_odd`,
  `NumberField.isSquare_neg_seven_adicCompletion_of_dyadic`,
  `NumberField.stufe_adicCompletion_eq_four_iff_odd`,
  `NumberField.sumSqLength_seven_adicCompletion_eq_four_iff_odd`,
  `NumberField.sumSqLength_seven_adicCompletion_eq_four_of_odd`,
  `NumberField.exists_even_dyadic_adicCompletion_witness`: global-to-local dyadic degree parity API
  and concrete witnesses over `ℚ` and `ℚ(√5)`.
-/

public section

open Polynomial ValuativeRel
open scoped NumberField

/-! ### 1. Squareness of `-7`, Level, and Sum-of-Squares Length of `7` over `ℚ_[2]` -/

namespace Padic

private lemma seven_mem_sumSqBounded_four {R : Type*} [CommSemiring R] :
    (7 : R) ∈ Ring.sumSqBounded R 4 := by
  have h5 : (5 : R) ∈ Ring.sumSqBounded R 2 :=
    Ring.mem_sumSqBounded_two_iff.mpr ⟨2, 1, by ring⟩
  have h2 : (2 : R) ∈ Ring.sumSqBounded R 2 :=
    Ring.mem_sumSqBounded_two_iff.mpr ⟨1, 1, by ring⟩
  have h7 : (5 : R) + 2 ∈ Ring.sumSqBounded R (2 + 2) := Ring.sumSqBounded_add h5 h2
  simpa [(by norm_num : (5 : R) + 2 = 7)] using h7

private lemma sumSqLength_seven_eq_stufe_of_isSquare {F : Type*} [Field F] [CharZero F]
    (hsq : IsSquare (-7 : F)) :
    Ring.sumSqLength (7 : F) = Ring.stufe F := by
  obtain ⟨r, hr⟩ := hsq
  have hr2 : r ^ 2 = (-7 : F) := by rw [sq, ← hr]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr2
    norm_num at hr2
  have h7 : (7 : F) = (-1 : F) * r ^ 2 := by rw [hr2]; ring
  rw [h7, Ring.sumSqLength_mul_sq_eq (-1 : F) hr0, Ring.sumSqLength_neg_one_eq_stufe]

private lemma stufe_eq_one_or_two_or_four_of_le_four {F : Type*} [Field F]
    (hle : Ring.stufe F ≤ 4) :
    Ring.stufe F = 1 ∨ Ring.stufe F = 2 ∨ Ring.stufe F = 4 := by
  rcases Field.stufe_eq_top_or_exists_two_pow F with htop | ⟨k, hk⟩
  · rw [htop] at hle
    exact absurd hle (by simp)
  · rw [hk] at hle ⊢
    have hk_le : 2 ^ k ≤ 4 := by exact_mod_cast hle
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
      by_contra! hc
      have hk3 : 3 ≤ k := by omega
      have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
      norm_num at h8
      omega
    rcases hk_cases with rfl | rfl | rfl <;> norm_num

/-- Over `ℚ_[2]`, `-7` is a square because `-7 - 1 = -8` has `2`-adic valuation `v_2(8)`. -/
theorem isSquare_neg_seven_padicTwo : IsSquare (-7 : ℚ_[2]) := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have he : TauCeti.natCastValuation ℚ_[2] 2 h2 = 1 := by
    rw [← TauCeti.absoluteRamificationIndex_eq_natCastValuation (K := ℚ_[2]) (p := 2)]
    exact TauCeti.absoluteRamificationIndex_padic 2
  let a : ℚ_[2]ˣ := Units.mk0 (-7 : ℚ_[2]) (by norm_num)
  have ha' : ValuativeRel.valuation ℚ_[2] ((1 : ℚ_[2]ˣ) : ℚ_[2]) = 1 := by simp
  have haa' :
      ValuativeRel.valuation ℚ_[2] ((a : ℚ_[2]) - (1 : ℚ_[2]ˣ)) ≤
        ValuativeRel.valuation ℚ_[2] (8 : ℚ_[2]) := by
    have hsub : (a : ℚ_[2]) - (1 : ℚ_[2]ˣ) = -(8 : ℚ_[2]) := by
      simp [a]
      norm_num
    rw [hsub, Valuation.map_neg]
  have hsq : IsSquare (a * 1⁻¹) :=
    TauCeti.isSquare_mul_inv_of_valuation_sub_le_eight h2 he ha' haa'
  rw [inv_one, mul_one] at hsq
  exact hsq.map (Units.coeHom ℚ_[2])

/-- The level (Stufe) of the `2`-adic field `ℚ_[2]` equals `4`. -/
theorem stufe_padicTwo : Ring.stufe ℚ_[2] = 4 := by
  have hle : Ring.stufe ℚ_[2] ≤ 4 := by
    rw [← sumSqLength_seven_eq_stufe_of_isSquare isSquare_neg_seven_padicTwo]
    exact (Ring.sumSqLength_le_nat_iff (m := 4) (by omega)).mpr seven_mem_sumSqBounded_four
  have hneg : ((-1 : ℚ_[2]ˣ) : ℚ_[2]) = (-1 : ℚ_[2]) := by simp
  have hnot2 : ¬ Ring.stufe ℚ_[2] ≤ 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega), ← hneg,
      ← TauCeti.hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two (-1 : ℚ_[2]ˣ),
      TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo]
    decide
  rcases stufe_eq_one_or_two_or_four_of_le_four hle with h1 | h2 | h4
  · exact absurd (h1 ▸ (by norm_num : (1 : ℕ∞) ≤ 2)) hnot2
  · exact absurd (h2 ▸ le_rfl) hnot2
  · exact h4

/-- Over `ℚ_[2]`, `7 = 2^2 + 1^2 + 1^2 + 1^2` has exact sum-of-squares length `4`. -/
theorem sumSqLength_seven_padicTwo : Ring.sumSqLength (7 : ℚ_[2]) = 4 := by
  rw [sumSqLength_seven_eq_stufe_of_isSquare isSquare_neg_seven_padicTwo, stufe_padicTwo]

/-- The Pythagoras number of `ℚ_[2]` equals `4`: every nonzero `2`-adic element is represented by
the `4`-fold sum of squares because every `5`-ary quadratic form over `ℚ_[2]` is isotropic. -/
theorem pythagorasNumber_padicTwo : Ring.pythagorasNumber ℚ_[2] = 4 := by
  apply le_antisymm
  · rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, Ring.pythagorasNumber_le_nat_iff (by omega)]
    intro c _
    by_cases hc : c = 0
    · subst hc
      exact Ring.zero_mem_sumSqBounded 4
    · let u : ℚ_[2]ˣ := Units.mk0 c hc
      let w : Fin (4 + 1) → ℚ_[2]ˣ := Fin.cons (-u) (fun _ ↦ 1)
      have hiso : ¬ (TauCeti.presentedForm ⟨4 + 1, w⟩).Anisotropic :=
        TauCeti.not_anisotropic_presentedForm_five w
      rw [TauCeti.not_anisotropic_presentedForm_succ_iff w] at hiso
      have hw0 : -w 0 = u := by simp [w]
      have htail : (fun i : Fin 4 ↦ w i.succ) = fun _ ↦ (1 : ℚ_[2]ˣ) := by
        ext i
        simp [w]
      rw [hw0, htail, TauCeti.presentedForm_eq_weightedSumSquares_coe] at hiso
      have hcoe : (u : ℚ_[2]) ∈ Ring.sumSqBounded ℚ_[2] 4 := by
        rw [Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet]
        simpa using hiso
      simpa [u] using hcoe
  · exact (Field.stufe_le_pythagorasNumber_and_le_succ (K := ℚ_[2]) stufe_padicTwo).1

end Padic

/-! ### 2. Dyadic Local Fields: Brauer Invariant Restriction and Hilbert Symbol Parity -/

namespace IsNonarchimedeanLocalField

section MixedCharTwo

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L] [CharP 𝓀[L] 2]

/-- In any characteristic-zero nonarchimedean local field `L` of residue characteristic `2`, `-7`
is a square, obtained by mapping `Padic.isSquare_neg_seven_padicTwo` along the canonical embedding
`TauCeti.padicToLocalField L 2 : ℚ_[2] →+* L`. -/
theorem isSquare_neg_seven_of_residueChar_two : IsSquare (-7 : L) := by
  have h := Padic.isSquare_neg_seven_padicTwo.map (TauCeti.padicToLocalField L 2)
  have h7 : TauCeti.padicToLocalField L 2 (-7 : ℚ_[2]) = (-7 : L) := by rw [map_neg, map_ofNat]
  rwa [h7] at h

/-- Over any characteristic-zero nonarchimedean local field `L` of residue characteristic `2`,
`7` and `-1` have the same sum-of-squares length: `Ring.sumSqLength (7 : L) = Ring.stufe L`. -/
theorem sumSqLength_seven_eq_stufe_of_residueChar_two :
    Ring.sumSqLength (7 : L) = Ring.stufe L := by
  obtain ⟨r, hr⟩ := isSquare_neg_seven_of_residueChar_two (L := L)
  have hr2 : r ^ 2 = (-7 : L) := by rw [sq, ← hr]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr2
    norm_num at hr2
  have h7 : (7 : L) = (-1 : L) * r ^ 2 := by rw [hr2]; ring
  rw [h7, Ring.sumSqLength_mul_sq_eq (-1 : L) hr0, Ring.sumSqLength_neg_one_eq_stufe]

/-- Every characteristic-zero nonarchimedean local field `L` of residue characteristic `2` has
level `Ring.stufe L ≤ 4`. -/
theorem stufe_le_four_of_residueChar_two : Ring.stufe L ≤ 4 :=
  (Ring.stufe_le_of_ringHom (TauCeti.padicToLocalField L 2)).trans
    (le_of_eq Padic.stufe_padicTwo)

/-- In any characteristic-zero nonarchimedean local field `L` of residue characteristic `2`,
`Ring.stufe L` belongs to `{1, 2, 4}`. -/
theorem stufe_eq_one_or_two_or_four_of_residueChar_two :
    Ring.stufe L = 1 ∨ Ring.stufe L = 2 ∨ Ring.stufe L = 4 := by
  have hle : Ring.stufe L ≤ 4 := stufe_le_four_of_residueChar_two
  rcases Field.stufe_eq_top_or_exists_two_pow L with htop | ⟨k, hk⟩
  · rw [htop] at hle
    exact absurd hle (by simp)
  · rw [hk] at hle ⊢
    have hk_le : 2 ^ k ≤ 4 := by exact_mod_cast hle
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
      by_contra! hc
      have hk3 : 3 ≤ k := by omega
      have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
      norm_num at h8
      omega
    rcases hk_cases with rfl | rfl | rfl <;> norm_num

end MixedCharTwo

private lemma nsmul_eq_zero_iff_even_of_order_two {A : Type*} [AddCommMonoid A] {u : A}
    (hu0 : u ≠ 0) (hu2 : 2 • u = 0) (d : ℕ) :
    d • u = 0 ↔ Even d := by
  constructor
  · intro hd
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    have hk : 2 * k + 1 = k * 2 + 1 := by omega
    rw [hk, add_nsmul, mul_nsmul', hu2, nsmul_zero, zero_add, one_nsmul] at hd
    exact hu0 hd
  · rintro ⟨k, rfl⟩
    have hk : k + k = k * 2 := by omega
    rw [hk, mul_nsmul', hu2, nsmul_zero]

private lemma intUnits_eq_neg_one_pow_of_eq_one_iff_even {s : ℤˣ} {d : ℕ}
    (h : s = 1 ↔ Even d) :
    s = (-1 : ℤˣ) ^ d := by
  by_cases hd : Even d
  · rw [h.mpr hd]
    obtain ⟨k, rfl⟩ := hd
    rw [← two_mul, pow_mul]
    simp
  · have hs : s = -1 := (Int.units_eq_one_or s).resolve_left (mt h.mp hd)
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hd
    rw [hs, pow_add, pow_mul]
    simp

/-- `Type 0` step via Brauer-group restriction: over `L₀ : Type`, restricting the Kummer-cup
quaternion class `(-1, -1)` from `ℚ_[2]` to `L₀` multiplies its nonzero `2`-torsion invariant in
`ℚ/ℤ` by `[L₀ : ℚ_[2]]`. -/
private theorem hilbertSymbol_neg_one_self_type_zero (L₀ : Type) [Field L₀] [ValuativeRel L₀]
    [TopologicalSpace L₀] [IsNonarchimedeanLocalField L₀] [CharZero L₀] [CharP 𝓀[L₀] 2] :
    let _ : Algebra ℚ_[2] L₀ := (TauCeti.padicToLocalField L₀ 2).toAlgebra
    TauCeti.hilbertSymbol (-1 : L₀ˣ) (-1) = (-1 : ℤˣ) ^ Module.finrank ℚ_[2] L₀ := by
  let ext : TauCeti.FinitePadicExtension L₀ 2 := TauCeti.finitePadicExtensionOfCharZero L₀ 2
  change @TauCeti.hilbertSymbol L₀ _ (-1) (-1) =
    (-1 : ℤˣ) ^ @Module.finrank ℚ_[2] L₀ _ _ ext.algebra.toModule
  let _ : TauCeti.FinitePadicExtension L₀ 2 := ext
  have h2_inv_padic : Invertible (2 : ℚ_[2]) := invertibleOfNonzero two_ne_zero
  have h2_inv_L : Invertible (2 : L₀) := invertibleOfNonzero two_ne_zero
  have hζ2 : IsPrimitiveRoot (-1 : ℚ_[2]) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  let x₀ : TauCeti.ClassFieldTheory.Br ℚ_[2] :=
    TauCeti.ClassFieldTheory.kummerBrauerClass (-1 : ℚ_[2]) hζ2 (-1) (-1)
  have hx₀_ne : x₀ ≠ 0 := by
    rw [ne_eq, TauCeti.kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one hζ2 (-1) (-1),
      TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo]
    decide
  have hx₀_two : 2 • x₀ = 0 :=
    TauCeti.ClassFieldTheory.nsmul_kummerBrauerClass_eq_zero (-1 : ℚ_[2]) hζ2 (-1) (-1)
  let u : AddCircle (1 : ℚ) := TauCeti.ClassFieldTheory.invMap ℚ_[2] x₀
  have hu_ne : u ≠ 0 := (TauCeti.ClassFieldTheory.invMap ℚ_[2]).map_ne_zero_iff.mpr hx₀_ne
  have hu_two : 2 • u = 0 := by
    change 2 • TauCeti.ClassFieldTheory.invMap ℚ_[2] x₀ = 0
    rw [← map_nsmul, hx₀_two, map_zero]
  let σ : L₀ →ₐ[ℚ_[2]] SeparableClosure ℚ_[2] := IsSepClosed.lift
  let hζL : IsPrimitiveRoot (algebraMap ℚ_[2] L₀ (-1 : ℚ_[2])) 2 :=
    hζ2.map_of_injective (algebraMap ℚ_[2] L₀).injective
  have hbase :
      TauCeti.ClassFieldTheory.brBaseChange ℚ_[2] L₀ x₀ =
        TauCeti.ClassFieldTheory.kummerBrauerClass (algebraMap ℚ_[2] L₀ (-1 : ℚ_[2])) hζL
          (-1 : L₀ˣ) (-1 : L₀ˣ) := by
    have hb := TauCeti.ClassFieldTheory.brBaseChange_kummerBrauerClass (K := ℚ_[2]) (L := L₀)
      (-1 : ℚ_[2]) hζ2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)
    have hu_neg : Units.map (algebraMap ℚ_[2] L₀ : ℚ_[2] →* L₀) (-1 : ℚ_[2]ˣ) = (-1 : L₀ˣ) := by
      ext
      simp
    simpa [x₀, hu_neg] using hb
  have hinv :
      TauCeti.ClassFieldTheory.invMap L₀
          (TauCeti.ClassFieldTheory.kummerBrauerClass (algebraMap ℚ_[2] L₀ (-1 : ℚ_[2])) hζL
            (-1 : L₀ˣ) (-1 : L₀ˣ)) =
        Module.finrank ℚ_[2] L₀ • u := by
    rw [← hbase, TauCeti.ClassFieldTheory.brBaseChange_eq_brRes ℚ_[2] L₀ σ,
      TauCeti.ClassFieldTheory.invMap_brRes ℚ_[2] L₀ σ x₀]
  refine intUnits_eq_neg_one_pow_of_eq_one_iff_even ?_
  rw [← TauCeti.kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one hζL (-1 : L₀ˣ) (-1 : L₀ˣ),
    ← (TauCeti.ClassFieldTheory.invMap L₀).map_eq_zero_iff, hinv]
  exact nsmul_eq_zero_iff_even_of_order_two hu_ne hu_two (Module.finrank ℚ_[2] L₀)

/-- **Dyadic Hilbert symbol parity of `(-1, -1)` (universe-polymorphic `finrank` form).**
For any characteristic-zero nonarchimedean local field `L` of residue characteristic `2`,
equipping `L` with its canonical `ℚ_[2]`-algebra structure `TauCeti.padicToLocalField L 2` gives
`(-1, -1)_L = (-1) ^ [L : ℚ_[2]]`. -/
theorem hilbertSymbol_neg_one_self_of_residueChar_two {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] [CharP 𝓀[L] 2] :
    let _ : Algebra ℚ_[2] L := (TauCeti.padicToLocalField L 2).toAlgebra
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = (-1 : ℤˣ) ^ Module.finrank ℚ_[2] L := by
  let ext : TauCeti.FinitePadicExtension L 2 := TauCeti.finitePadicExtensionOfCharZero L 2
  change @TauCeti.hilbertSymbol L _ (-1) (-1) =
    (-1 : ℤˣ) ^ @Module.finrank ℚ_[2] L _ _ ext.algebra.toModule
  let _ : TauCeti.FinitePadicExtension L 2 := ext
  have hsmall : Small.{0} L := by
    let b := Module.Basis.ofVectorSpace ℚ_[2] L
    let eIdx : Module.Basis.ofVectorSpaceIndex ℚ_[2] L ≃
        Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex ℚ_[2] L)) :=
      Fintype.equivFin _
    let eFun : L ≃ (Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex ℚ_[2] L)) → ℚ_[2]) :=
      b.equivFun.toEquiv.trans (Equiv.arrowCongr eIdx (Equiv.refl ℚ_[2]))
    exact ⟨_, ⟨eFun⟩⟩
  let eAlg : Shrink.{0} L ≃ₐ[ℚ_[2]] L := Shrink.algEquiv ℚ_[2] L
  have hfin₀ : Module.Finite ℚ_[2] (Shrink.{0} L) := eAlg.symm.toLinearEquiv.finiteDimensional
  have halg_alg₀ : Algebra.IsAlgebraic ℚ_[2] (Shrink.{0} L) :=
    Algebra.IsAlgebraic.of_finite ℚ_[2] (Shrink.{0} L)
  let _ : ValuativeRel (Shrink.{0} L) :=
    TauCeti.algebraicExtensionValuativeRel ℚ_[2] (Shrink.{0} L)
  let _ : TopologicalSpace (Shrink.{0} L) :=
    TauCeti.algebraicExtensionNormedFieldTopology ℚ_[2] (Shrink.{0} L)
  let _ : IsNonarchimedeanLocalField (Shrink.{0} L) :=
    TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[2] (Shrink.{0} L)
  let _ : ValuativeExtension ℚ_[2] (Shrink.{0} L) :=
    TauCeti.algebraicExtension_valuativeExtension ℚ_[2] (Shrink.{0} L)
  let _ : CharZero (Shrink.{0} L) := TauCeti.FinitePadicExtension.charZero (Shrink.{0} L) 2
  let _ : CharP 𝓀[Shrink.{0} L] 2 := TauCeti.charP_residueField (Shrink.{0} L) 2
  have halg_eq :
      (TauCeti.padicToLocalField (Shrink.{0} L) 2).toAlgebra =
        (inferInstance : Algebra ℚ_[2] (Shrink.{0} L)) := by
    apply Algebra.algebra_ext
    intro q
    exact (DFunLike.congr_fun (TauCeti.algebraMap_eq_padicToLocalField (Shrink.{0} L) 2) q).symm
  have hfinrank_eq :
      @Module.finrank ℚ_[2] (Shrink.{0} L) _ _
          (TauCeti.padicToLocalField (Shrink.{0} L) 2).toAlgebra.toModule =
        Module.finrank ℚ_[2] L := by
    have h1 :
        @Module.finrank ℚ_[2] (Shrink.{0} L) _ _
            (TauCeti.padicToLocalField (Shrink.{0} L) 2).toAlgebra.toModule =
          Module.finrank ℚ_[2] (Shrink.{0} L) :=
      congrArg (fun a : Algebra ℚ_[2] (Shrink.{0} L) ↦
        @Module.finrank ℚ_[2] (Shrink.{0} L) _ _ a.toModule) halg_eq
    exact h1.trans eAlg.toLinearEquiv.finrank_eq
  have hsym := TauCeti.hilbertSymbol_units_map_ringEquiv (Shrink.ringEquiv L)
    (-1 : (Shrink.{0} L)ˣ) (-1 : (Shrink.{0} L)ˣ)
  have hmap_neg : Units.map (Shrink.ringEquiv L : Shrink.{0} L →* L) (-1 : (Shrink.{0} L)ˣ) =
      (-1 : Lˣ) := by
    ext
    simp
  rw [hmap_neg] at hsym
  rw [hsym, hilbertSymbol_neg_one_self_type_zero (Shrink.{0} L), hfinrank_eq]

/-- **Dyadic Hilbert symbol parity of `(-1, -1)` (`FinitePadicExtension` form).**
On any nonarchimedean local field `L` carrying `[TauCeti.FinitePadicExtension L 2]`,
`(-1, -1)_L = (-1) ^ (e(L / ℚ_[2]) * f(L / ℚ_[2]))`. -/
theorem hilbertSymbol_neg_one_self_of_finitePadicExtension {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [TauCeti.FinitePadicExtension L 2] :
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) =
      (-1 : ℤˣ) ^ (TauCeti.absoluteRamificationIndex L 2 * TauCeti.absoluteInertiaDegree L) := by
  let _ : CharP 𝓀[L] 2 := TauCeti.charP_residueField L 2
  let _ : CharZero L := TauCeti.FinitePadicExtension.charZero L 2
  have hdeg :
      Module.finrank ℚ_[2] L =
        TauCeti.absoluteRamificationIndex L 2 * TauCeti.absoluteInertiaDegree L := by
    rw [TauCeti.finrank_over_padic_eq_ramification_mul_inertia L 2,
      TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree L 2]
  have halg :
      TauCeti.FinitePadicExtension.toAlgebra L 2 = (TauCeti.padicToLocalField L 2).toAlgebra := by
    apply Algebra.algebra_ext
    intro q
    exact DFunLike.congr_fun (TauCeti.algebraMap_eq_padicToLocalField L 2) q
  have hfin :
      @Module.finrank ℚ_[2] L _ _ (TauCeti.padicToLocalField L 2).toAlgebra.toModule =
        Module.finrank ℚ_[2] L :=
    congrArg (fun a : Algebra ℚ_[2] L ↦ @Module.finrank ℚ_[2] L _ _ a.toModule) halg.symm
  have h := hilbertSymbol_neg_one_self_of_residueChar_two (L := L)
  change TauCeti.hilbertSymbol (-1 : Lˣ) (-1) =
    (-1 : ℤˣ) ^ @Module.finrank ℚ_[2] L _ _ (TauCeti.padicToLocalField L 2).toAlgebra.toModule at h
  rw [h, hfin, hdeg]

section ParityCorollaries

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L] [CharP 𝓀[L] 2]

/-- **Algebra-free dyadic Hilbert symbol parity formula**: for any characteristic-zero
nonarchimedean local field `L` of residue characteristic `2`,
`(-1, -1)_L = (-1) ^ (v_L(2) * f_L)` without choosing any `Algebra ℚ_[2] L` instance. -/
theorem hilbertSymbol_neg_one_self_eq_pow_natCastValuation :
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) =
      (-1 : ℤˣ) ^ (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  have h := hilbertSymbol_neg_one_self_of_residueChar_two (L := L)
  have hdeg := TauCeti.finrank_over_padic_eq L 2
  simpa only [TauCeti.finitePadicExtensionOfCharZero_algebra, hdeg] using h

/-- In mixed characteristic `(0, 2)`, `(-1, -1)_L = 1` holds if and only if `v_L(2) * f_L` is
even. -/
theorem hilbertSymbol_neg_one_self_eq_one_iff_even :
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = 1 ↔
      Even (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  rw [hilbertSymbol_neg_one_self_eq_pow_natCastValuation]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot
    rw [hk, pow_add, pow_mul] at h
    simp at h
  · rintro ⟨k, hk⟩
    rw [hk, ← two_mul, pow_mul]
    simp

/-- Degree-`finrank` form of `hilbertSymbol_neg_one_self_eq_one_iff_even`: `(-1, -1)_L = 1` holds
if and only if `[L : ℚ_[2]]` is even. -/
theorem hilbertSymbol_neg_one_self_eq_one_iff_even_finrank :
    let _ : Algebra ℚ_[2] L := (TauCeti.padicToLocalField L 2).toAlgebra
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = 1 ↔ Even (Module.finrank ℚ_[2] L) := by
  intro _
  have hdeg :
      Module.finrank ℚ_[2] L =
        TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L :=
    TauCeti.finrank_over_padic_eq L 2
  rw [hdeg]
  exact hilbertSymbol_neg_one_self_eq_one_iff_even

/-- In mixed characteristic `(0, 2)`, `(-1, -1)_L = -1` holds if and only if `v_L(2) * f_L` is
odd. -/
theorem hilbertSymbol_neg_one_self_eq_neg_one_iff_odd :
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = -1 ↔
      Odd (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  rw [← Nat.not_even_iff_odd, ← hilbertSymbol_neg_one_self_eq_one_iff_even]
  rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : Lˣ) (-1)) with h | h <;> simp [h]

/-- Degree-`finrank` form of `hilbertSymbol_neg_one_self_eq_neg_one_iff_odd`: `(-1, -1)_L = -1`
holds if and only if `[L : ℚ_[2]]` is odd. -/
theorem hilbertSymbol_neg_one_self_eq_neg_one_iff_odd_finrank :
    let _ : Algebra ℚ_[2] L := (TauCeti.padicToLocalField L 2).toAlgebra
    TauCeti.hilbertSymbol (-1 : Lˣ) (-1) = -1 ↔ Odd (Module.finrank ℚ_[2] L) := by
  intro _
  have hdeg :
      Module.finrank ℚ_[2] L =
        TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L :=
    TauCeti.finrank_over_padic_eq L 2
  rw [hdeg]
  exact hilbertSymbol_neg_one_self_eq_neg_one_iff_odd

/-- In mixed characteristic `(0, 2)`, `Ring.stufe L ≤ 2` holds if and only if `v_L(2) * f_L` is
even. -/
theorem stufe_le_two_iff_even :
    Ring.stufe L ≤ 2 ↔
      Even (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  have hneg : ((-1 : Lˣ) : L) = (-1 : L) := by simp
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega), ← hneg,
    ← TauCeti.hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two (-1 : Lˣ),
    hilbertSymbol_neg_one_self_eq_one_iff_even]

/-- **Characterization of level `4` for dyadic local fields**: `Ring.stufe L = 4` holds if and only
if `v_L(2) * f_L` is odd. -/
theorem stufe_eq_four_iff_odd :
    Ring.stufe L = 4 ↔
      Odd (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  rw [← Nat.not_even_iff_odd, ← stufe_le_two_iff_even]
  rcases stufe_eq_one_or_two_or_four_of_residueChar_two (L := L) with h | h | h <;>
    norm_num [h]

/-- Degree-`finrank` form of `stufe_eq_four_iff_odd`: `Ring.stufe L = 4` holds if and only if
`[L : ℚ_[2]]` is odd. -/
theorem stufe_eq_four_iff_odd_finrank :
    let _ : Algebra ℚ_[2] L := (TauCeti.padicToLocalField L 2).toAlgebra
    Ring.stufe L = 4 ↔ Odd (Module.finrank ℚ_[2] L) := by
  intro _
  have hdeg :
      Module.finrank ℚ_[2] L =
        TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L :=
    TauCeti.finrank_over_padic_eq L 2
  rw [hdeg]
  exact stufe_eq_four_iff_odd

/-- In mixed characteristic `(0, 2)`, `Ring.sumSqLength (7 : L) = 4` holds if and only if
`v_L(2) * f_L` is odd. -/
theorem sumSqLength_seven_eq_four_iff_odd :
    Ring.sumSqLength (7 : L) = 4 ↔
      Odd (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  rw [sumSqLength_seven_eq_stufe_of_residueChar_two, stufe_eq_four_iff_odd]

/-- Degree-`finrank` form of `sumSqLength_seven_eq_four_iff_odd`: `Ring.sumSqLength (7 : L) = 4`
holds if and only if `[L : ℚ_[2]]` is odd. -/
theorem sumSqLength_seven_eq_four_iff_odd_finrank :
    let _ : Algebra ℚ_[2] L := (TauCeti.padicToLocalField L 2).toAlgebra
    Ring.sumSqLength (7 : L) = 4 ↔ Odd (Module.finrank ℚ_[2] L) := by
  rw [sumSqLength_seven_eq_stufe_of_residueChar_two]
  exact stufe_eq_four_iff_odd_finrank

/-- In mixed characteristic `(0, 2)`, `Ring.sumSqLength (7 : L) ≤ 2` holds if and only if
`v_L(2) * f_L` is even (in particular `Ring.sumSqLength (7 : L) ≤ 3` and `≠ 4` whenever the dyadic
degree is even). -/
theorem sumSqLength_seven_le_two_iff_even :
    Ring.sumSqLength (7 : L) ≤ 2 ↔
      Even (TauCeti.natCastValuation L 2 two_ne_zero * TauCeti.absoluteInertiaDegree L) := by
  rw [sumSqLength_seven_eq_stufe_of_residueChar_two, stufe_le_two_iff_even]

end ParityCorollaries

/-- Over any unramified dyadic local field (`v_L(2) = 1`), `-1` is not a square: if `x^2 = -1`,
then `(x + 1)^2 = 2 x` would have odd normalized valuation `1`. -/
private lemma not_isSquare_neg_one_of_natCastValuation_two_eq_one {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
    (he : TauCeti.natCastValuation L 2 two_ne_zero = 1) :
    ¬ IsSquare (-1 : L) := by
  rintro ⟨x, hx⟩
  have hx2 : x ^ 2 = -1 := by rw [sq, ← hx]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hx2
    norm_num at hx2
  let ux : Lˣ := Units.mk0 x hx0
  have hux4 : ux ^ 4 = 1 := by
    ext
    calc
      (ux : L) ^ 4 = (x ^ 2) ^ 2 := by simp [ux]; ring
      _ = 1 := by rw [hx2]; norm_num
  have hux_val : (TauCeti.normalizedValuation L ux).toAdd = 0 := by
    have h4 : (4 : ℤ) * (TauCeti.normalizedValuation L ux).toAdd = 0 := by
      have h := congrArg Multiplicative.toAdd (congrArg (TauCeti.normalizedValuation L) hux4)
      rw [map_pow, map_one, toAdd_pow, toAdd_one] at h
      simpa using h
    omega
  have hxp1_sq : (x + 1) ^ 2 = 2 * x := by linear_combination hx2
  have hxp1_ne : x + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hxp1_sq
    exact mul_ne_zero two_ne_zero hx0 hxp1_sq.symm
  let ux1 : Lˣ := Units.mk0 (x + 1) hxp1_ne
  have h2nat : ((2 : ℕ) : L) ≠ 0 := by norm_num
  let u2 : Lˣ := Units.mk0 ((2 : ℕ) : L) h2nat
  have hu_eq : ux1 ^ 2 = u2 * ux := by
    ext
    simpa [ux1, u2, ux] using hxp1_sq
  have hval := congrArg Multiplicative.toAdd (congrArg (TauCeti.normalizedValuation L) hu_eq)
  rw [map_pow, map_mul, toAdd_pow, toAdd_mul,
    TauCeti.toAdd_normalizedValuation_natCast L 2 h2nat, he, hux_val] at hval
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, add_zero] at hval
  omega

/-- Over the unramified quadratic extension `ℚ₂(ζ₃)` (`TauCeti.UnramifiedQuadratic`), the Hilbert
symbol `(-1, -1)` equals `1`. -/
theorem hilbertSymbol_neg_one_self_unramifiedQuadratic :
    TauCeti.hilbertSymbol (-1 : TauCeti.UnramifiedQuadraticˣ) (-1) = 1 := by
  let _ : TauCeti.FinitePadicExtension TauCeti.UnramifiedQuadratic 2 :=
    TauCeti.FinitePadicExtension.ofInstances TauCeti.UnramifiedQuadratic 2
  rw [hilbertSymbol_neg_one_self_of_finitePadicExtension,
    ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree TauCeti.UnramifiedQuadratic 2,
    ← TauCeti.finrank_over_padic_eq_ramification_mul_inertia TauCeti.UnramifiedQuadratic 2,
    TauCeti.UnramifiedQuadratic.finrank_eq_two]
  norm_num

/-- The unramified quadratic extension `ℚ₂(ζ₃)` (`TauCeti.UnramifiedQuadratic`) has level `2`
(`ζ₃² + (ζ₃ + 1)² = -1`, while `-1` is not a square). -/
theorem stufe_unramifiedQuadratic : Ring.stufe TauCeti.UnramifiedQuadratic = 2 := by
  let _ : TauCeti.FinitePadicExtension TauCeti.UnramifiedQuadratic 2 :=
    TauCeti.FinitePadicExtension.ofInstances TauCeti.UnramifiedQuadratic 2
  let _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 :=
    TauCeti.charP_residueField TauCeti.UnramifiedQuadratic 2
  have hneg : ((-1 : TauCeti.UnramifiedQuadraticˣ) : TauCeti.UnramifiedQuadratic) = -1 := by simp
  have hle2 : Ring.stufe TauCeti.UnramifiedQuadratic ≤ 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega), ← hneg,
      ← TauCeti.hilbertSymbol_neg_one_left_eq_one_iff_mem_sumSqBounded_two]
    exact hilbertSymbol_neg_one_self_unramifiedQuadratic
  have he : TauCeti.natCastValuation TauCeti.UnramifiedQuadratic 2 two_ne_zero = 1 := by
    rw [← TauCeti.absoluteRamificationIndex_eq_natCastValuation
        (K := TauCeti.UnramifiedQuadratic) (p := 2),
      TauCeti.absoluteRamificationIndex_eq_ramificationIndex TauCeti.UnramifiedQuadratic 2,
      TauCeti.IsUnramified.ramificationIndex_eq_one (K := ℚ_[2]) (L := TauCeti.UnramifiedQuadratic)]
  have hne1 : Ring.stufe TauCeti.UnramifiedQuadratic ≠ 1 := by
    rw [ne_eq, Ring.stufe_eq_one_iff_isSquare_neg_one]
    exact not_isSquare_neg_one_of_natCastValuation_two_eq_one he
  rcases stufe_eq_one_or_two_or_four_of_residueChar_two
      (L := TauCeti.UnramifiedQuadratic) with h1 | h2 | h4
  · exact absurd h1 hne1
  · exact h2
  · rw [h4] at hle2
    exact absurd hle2 (by norm_num)

/-- Over `TauCeti.UnramifiedQuadratic`, `7` has exact sum-of-squares length `2` (hence `≤ 3` and
`≠ 4`). -/
theorem sumSqLength_seven_unramifiedQuadratic :
    Ring.sumSqLength (7 : TauCeti.UnramifiedQuadratic) = 2 := by
  let _ : TauCeti.FinitePadicExtension TauCeti.UnramifiedQuadratic 2 :=
    TauCeti.FinitePadicExtension.ofInstances TauCeti.UnramifiedQuadratic 2
  let _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 :=
    TauCeti.charP_residueField TauCeti.UnramifiedQuadratic 2
  rw [sumSqLength_seven_eq_stufe_of_residueChar_two, stufe_unramifiedQuadratic]

end IsNonarchimedeanLocalField

/-! ### 3. Number-Field Dyadic Places and Local-to-Global Degree Parity -/

namespace NumberField

/-- The `2`-adic local degree `v_v(2) * [𝓀[K_v] : 𝔽_p]` attached to a height-one prime `v` of `𝓞 K`:
at every dyadic place (`v.valuation K 2 < 1`), this equals `[K_v : ℚ_[2]] = e(v | 2) * f(v | 2)`,
while at every odd finite place (`v.valuation K 2 = 1`) it vanishes. -/
noncomputable def localDegreeAtTwo (K : Type*) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℕ :=
  TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero *
    TauCeti.absoluteInertiaDegree (v.adicCompletion K)

/-- Definitional expansion of `NumberField.localDegreeAtTwo`. -/
theorem localDegreeAtTwo_def (K : Type*) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    localDegreeAtTwo K v =
      TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero *
        TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
  unfold localDegreeAtTwo
  rfl

section DyadicPlace

variable {K : Type*} [Field K] [NumberField K]

private lemma two_mem_asIdeal_of_valuation_lt_one {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v.valuation K 2 < 1) :
    (2 : 𝓞 K) ∈ v.asIdeal := by
  by_contra hnot
  have heq : v.valuation K 2 = 1 := by
    rw [← map_ofNat (algebraMap (𝓞 K) K) 2, v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hnot
  exact lt_irrefl _ (heq ▸ hv)

/-- At any dyadic finite place `v` (`v.valuation K 2 < 1`), the completion residue field
`𝓀[v.adicCompletion K]` has characteristic `2`. -/
theorem charP_residueField_adicCompletion_two {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v.valuation K 2 < 1) :
    CharP 𝓀[v.adicCompletion K] 2 := by
  have hmem : (2 : 𝓞 K) ∈ v.asIdeal := two_mem_asIdeal_of_valuation_lt_one hv
  have hdvd : ringChar 𝓀[v.adicCompletion K] ∣ 2 :=
    (v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := 2)).mpr (by norm_num [hmem])
  have hprime : (ringChar 𝓀[v.adicCompletion K]).Prime := by
    rw [← TauCeti.residueChar_def (v.adicCompletion K)]
    exact TauCeti.prime_residueChar (v.adicCompletion K)
  have heq : ringChar 𝓀[v.adicCompletion K] = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hprime.ne_one
  exact ringChar.of_eq heq

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `localDegreeAtTwo K v` equals the product of
`TauCeti.absoluteRamificationIndex (v.adicCompletion K) 2` and
`TauCeti.absoluteInertiaDegree (v.adicCompletion K)`. -/
theorem localDegreeAtTwo_eq_ramification_mul_inertia {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v.valuation K 2 < 1) :
    let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
    let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 :=
      TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) 2
    localDegreeAtTwo K v =
      TauCeti.absoluteRamificationIndex (v.adicCompletion K) 2 *
        TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
  intro _ _
  rw [localDegreeAtTwo_def, TauCeti.absoluteRamificationIndex_eq_natCastValuation]

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `localDegreeAtTwo K v` equals the `2`-adic
extension degree `[K_v : ℚ_[2]]`. -/
theorem localDegreeAtTwo_eq_finrank_padicTwo {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v.valuation K 2 < 1) :
    let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
    let _ : Algebra ℚ_[2] (v.adicCompletion K) :=
      (TauCeti.padicToLocalField (v.adicCompletion K) 2).toAlgebra
    localDegreeAtTwo K v = Module.finrank ℚ_[2] (v.adicCompletion K) := by
  intro _ _
  rw [localDegreeAtTwo_def]
  exact (TauCeti.finrank_over_padic_eq (v.adicCompletion K) 2).symm

/-- At any dyadic place `v` (`v.valuation K 2 < 1`), `localDegreeAtTwo K v` is strictly positive. -/
theorem localDegreeAtTwo_pos {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : v.valuation K 2 < 1) :
    0 < localDegreeAtTwo K v := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  let _ : TauCeti.FinitePadicExtension (v.adicCompletion K) 2 :=
    TauCeti.finitePadicExtensionOfCharZero (v.adicCompletion K) 2
  rw [localDegreeAtTwo_eq_ramification_mul_inertia hv]
  exact Nat.mul_pos (TauCeti.absoluteRamificationIndex_pos (K := v.adicCompletion K) (p := 2))
    (TauCeti.absoluteInertiaDegree_pos (v.adicCompletion K))

/-- At any odd finite place `v` (`v.valuation K 2 = 1`), `localDegreeAtTwo K v = 0`. -/
theorem localDegreeAtTwo_eq_zero_of_valuation_two_eq_one
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 = 1) :
    localDegreeAtTwo K v = 0 := by
  have hnot : (2 : 𝓞 K) ∉ v.asIdeal := by
    rw [← map_ofNat (algebraMap (𝓞 K) K) 2, v.valuation_of_algebraMap,
      v.intValuation_eq_one_iff] at hv
    exact hv
  have hu : IsUnit ((2 : ℕ) : 𝒪[v.adicCompletion K]) :=
    (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr (by norm_num [hnot])
  have h0 : TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero = 0 :=
    TauCeti.natCastValuation_eq_zero_of_isUnit (v.adicCompletion K) (n := 2) two_ne_zero hu
  rw [localDegreeAtTwo_def, h0, zero_mul]

/-- **Dyadic Hilbert symbol parity at a finite place of a number field**: for every dyadic place
`v` (`v.valuation K 2 < 1`), `(-1, -1)_{K_v} = (-1) ^ localDegreeAtTwo K v`. -/
theorem hilbertSymbol_neg_one_self_adicCompletion_of_dyadic
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) =
      (-1 : ℤˣ) ^ localDegreeAtTwo K v := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  rw [localDegreeAtTwo_def]
  exact IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_eq_pow_natCastValuation
    (L := v.adicCompletion K)

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `(-1, -1)_{K_v} = 1` if and only if
`localDegreeAtTwo K v` is even. -/
theorem hilbertSymbol_neg_one_self_adicCompletion_eq_one_iff_even
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) = 1 ↔
      Even (localDegreeAtTwo K v) := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  rw [localDegreeAtTwo_def]
  exact IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_eq_one_iff_even
    (L := v.adicCompletion K)

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `(-1, -1)_{K_v} = -1` if and only if
`localDegreeAtTwo K v` is odd. -/
theorem hilbertSymbol_neg_one_self_adicCompletion_eq_neg_one_iff_odd
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) = -1 ↔
      Odd (localDegreeAtTwo K v) := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  rw [localDegreeAtTwo_def]
  exact IsNonarchimedeanLocalField.hilbertSymbol_neg_one_self_eq_neg_one_iff_odd
    (L := v.adicCompletion K)

/-- At any dyadic place `v` (`v.valuation K 2 < 1`), `-7` is a square in `v.adicCompletion K`. -/
theorem isSquare_neg_seven_adicCompletion_of_dyadic
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    IsSquare (-7 : v.adicCompletion K) := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  exact IsNonarchimedeanLocalField.isSquare_neg_seven_of_residueChar_two (L := v.adicCompletion K)

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `Ring.stufe (v.adicCompletion K) = 4` holds if
and only if `localDegreeAtTwo K v` is odd. -/
theorem stufe_adicCompletion_eq_four_iff_odd
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    Ring.stufe (v.adicCompletion K) = 4 ↔ Odd (localDegreeAtTwo K v) := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  rw [localDegreeAtTwo_def]
  exact IsNonarchimedeanLocalField.stufe_eq_four_iff_odd (L := v.adicCompletion K)

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `Ring.sumSqLength (7 : v.adicCompletion K) = 4`
holds if and only if `localDegreeAtTwo K v` is odd. -/
theorem sumSqLength_seven_adicCompletion_eq_four_iff_odd
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    Ring.sumSqLength (7 : v.adicCompletion K) = 4 ↔ Odd (localDegreeAtTwo K v) := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  rw [localDegreeAtTwo_def]
  exact IsNonarchimedeanLocalField.sumSqLength_seven_eq_four_iff_odd (L := v.adicCompletion K)

/-- At a dyadic place `v` (`v.valuation K 2 < 1`) of odd `2`-adic degree `localDegreeAtTwo K v`,
`7` has sum-of-squares length `4` in `v.adicCompletion K`. -/
theorem sumSqLength_seven_adicCompletion_eq_four_of_odd
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1)
    (hodd : Odd (localDegreeAtTwo K v)) :
    Ring.sumSqLength (7 : v.adicCompletion K) = 4 :=
  (sumSqLength_seven_adicCompletion_eq_four_iff_odd hv).mpr hodd

/-- At a dyadic place `v` (`v.valuation K 2 < 1`), `Ring.sumSqLength (7 : v.adicCompletion K) ≤ 2`
holds if and only if `localDegreeAtTwo K v` is even. -/
theorem sumSqLength_seven_adicCompletion_le_two_iff_even
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.valuation K 2 < 1) :
    Ring.sumSqLength (7 : v.adicCompletion K) ≤ 2 ↔ Even (localDegreeAtTwo K v) := by
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv
  rw [localDegreeAtTwo_def]
  exact IsNonarchimedeanLocalField.sumSqLength_seven_le_two_iff_even (L := v.adicCompletion K)

private lemma natCastValuation_two_eq_one_of_asIdeal_eq_span_two
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)}) :
    TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero = 1 := by
  rw [v.natCastValuation_completion_eq_multiplicity_span (K := K) 2 two_ne_zero]
  have h2 : ((2 : ℕ) : 𝓞 K) = (2 : 𝓞 K) := by norm_num
  rw [h2, ← hv]
  have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_singleton_self]

/-- When `2` is inert in `K / ℚ` (`v.asIdeal = Ideal.span {2}`), `v` is dyadic and its local degree
`localDegreeAtTwo K v` equals the global degree `Module.finrank ℚ K`. -/
theorem localDegreeAtTwo_of_asIdeal_eq_span_two
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = Ideal.span {(2 : 𝓞 K)}) :
    v.valuation K 2 < 1 ∧ localDegreeAtTwo K v = Module.finrank ℚ K := by
  have hv_lt : v.valuation K 2 < 1 := by
    rw [← map_ofNat (algebraMap (𝓞 K) K) 2, v.valuation_of_algebraMap,
      v.intValuation_lt_one_iff_dvd]
    exact hv ▸ dvd_rfl
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv_lt
  have he : TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero = 1 :=
    natCastValuation_two_eq_one_of_asIdeal_eq_span_two hv
  have hres : TauCeti.residueChar (v.adicCompletion K) = 2 :=
    (TauCeti.eq_residueChar_of_charP_residueField (v.adicCompletion K) 2).symm
  have hcard1 : Nat.card 𝓀[v.adicCompletion K] =
      2 ^ TauCeti.absoluteInertiaDegree (v.adicCompletion K) := by
    have h := TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree (v.adicCompletion K)
    rwa [hres] at h
  have hcard2 : Nat.card 𝓀[v.adicCompletion K] = 2 ^ Module.finrank ℚ K := by
    rw [v.natCard_residueField_adicCompletion_eq_absNorm (K := K), hv]
    have h2 : (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) := by norm_num
    rw [h2, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hf : TauCeti.absoluteInertiaDegree (v.adicCompletion K) = Module.finrank ℚ K :=
    Nat.pow_right_injective (by omega) (hcard1.symm.trans hcard2)
  exact ⟨hv_lt, by rw [localDegreeAtTwo_def, he, one_mul, hf]⟩

end DyadicPlace

/-- Over `ℚ`, the unique dyadic place `(2)` has `localDegreeAtTwo ℚ v = 1`, `(-1, -1)_v = -1`,
`Ring.stufe = 4`, and `Ring.sumSqLength 7 = 4`. -/
theorem localDegreeAtTwo_rat_two :
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
    v.valuation ℚ 2 < 1 ∧
      localDegreeAtTwo ℚ v = 1 ∧
      TauCeti.hilbertSymbol (-1 : (v.adicCompletion ℚ)ˣ) (-1) = -1 ∧
      Ring.stufe (v.adicCompletion ℚ) = 4 ∧
      Ring.sumSqLength (7 : v.adicCompletion ℚ) = 4 := by
  obtain ⟨v, hv_eq⟩ :
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩ :=
    ⟨_, rfl⟩
  rw [← hv_eq]
  have hgen : Rat.HeightOneSpectrum.natGenerator v = 2 := by
    rw [hv_eq]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
  have hv_span : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have hmap : v.asIdeal.map e = (Ideal.span {(2 : 𝓞 ℚ)}).map e := by
      rw [← Rat.HeightOneSpectrum.span_natGenerator v, hgen, Ideal.map_span, Set.image_singleton,
        map_ofNat]
      norm_cast
    have hcomap := congrArg (Ideal.comap e) hmap
    simpa only [Ideal.comap_map_of_bijective _ e.bijective] using hcomap
  obtain ⟨hv_lt, hdeg⟩ := localDegreeAtTwo_of_asIdeal_eq_span_two hv_span
  rw [Module.finrank_self ℚ] at hdeg
  have hodd : Odd (localDegreeAtTwo ℚ v) := by rw [hdeg]; exact odd_one
  refine ⟨hv_lt, hdeg, ?_, ?_, ?_⟩
  · exact (hilbertSymbol_neg_one_self_adicCompletion_eq_neg_one_iff_odd hv_lt).mpr hodd
  · exact (stufe_adicCompletion_eq_four_iff_odd hv_lt).mpr hodd
  · exact sumSqLength_seven_adicCompletion_eq_four_of_odd hv_lt hodd

/-- In `ℚ(√5)` (`minpoly ℤ θ = X ^ 2 - X - 1`, `Algebra.adjoin ℚ {θ} = ⊤`), `2` is inert of
`localDegreeAtTwo K v = 2`, so at its unique dyadic place `v` we have `(-1, -1)_v = 1`,
`Ring.stufe (v.adicCompletion K) = 2`, and `Ring.sumSqLength (7 : v.adicCompletion K) = 2`. -/
theorem localDegreeAtTwo_sqrtFive_two {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.asIdeal = Ideal.span {(2 : 𝓞 K)} ∧
        v.valuation K 2 < 1 ∧
        localDegreeAtTwo K v = 2 ∧
        TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) = 1 ∧
        Ring.stufe (v.adicCompletion K) = 2 ∧
        Ring.sumSqLength (7 : v.adicCompletion K) = 2 := by
  have hmap : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(2 : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hprime : (Ideal.span {(2 : 𝓞 K)}).IsPrime := by
    rw [← hmap]
    exact TauCeti.NumberField.Sqrt5.isPrime_map_span_two hmin hgen
  have hne_bot : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  obtain ⟨v, hv_span⟩ :
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.asIdeal = Ideal.span {(2 : 𝓞 K)} :=
    ⟨⟨Ideal.span {(2 : 𝓞 K)}, hprime, hne_bot⟩, rfl⟩
  obtain ⟨hv_lt, hdeg⟩ := localDegreeAtTwo_of_asIdeal_eq_span_two hv_span
  rw [TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen] at hdeg
  have heven : Even (localDegreeAtTwo K v) := by rw [hdeg]; exact even_two
  let _ : CharP 𝓀[v.adicCompletion K] 2 := charP_residueField_adicCompletion_two hv_lt
  have he : TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero = 1 :=
    natCastValuation_two_eq_one_of_asIdeal_eq_span_two hv_span
  have hst_le : Ring.stufe (v.adicCompletion K) ≤ 2 :=
    (IsNonarchimedeanLocalField.stufe_le_two_iff_even (L := v.adicCompletion K)).mpr
      (by rwa [← localDegreeAtTwo_def])
  have hst_ne1 : Ring.stufe (v.adicCompletion K) ≠ 1 := by
    rw [ne_eq, Ring.stufe_eq_one_iff_isSquare_neg_one]
    exact IsNonarchimedeanLocalField.not_isSquare_neg_one_of_natCastValuation_two_eq_one he
  have hst2 : Ring.stufe (v.adicCompletion K) = 2 := by
    rcases IsNonarchimedeanLocalField.stufe_eq_one_or_two_or_four_of_residueChar_two
        (L := v.adicCompletion K) with h1 | h2 | h4
    · exact absurd h1 hst_ne1
    · exact h2
    · rw [h4] at hst_le
      exact absurd hst_le (by norm_num)
  refine ⟨v, hv_span, hv_lt, hdeg,
    (hilbertSymbol_neg_one_self_adicCompletion_eq_one_iff_even hv_lt).mpr heven, hst2, ?_⟩
  rw [IsNonarchimedeanLocalField.sumSqLength_seven_eq_stufe_of_residueChar_two, hst2]

private lemma not_isSquare_five_int : ¬ IsSquare (5 : ℤ) := by
  rintro ⟨r, hr⟩
  rcases (by omega : r ≤ -3 ∨ r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with
    h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith

/-- Unconditional global witness: there exists a number field `K` (explicitly `ℚ(√5)`) and a dyadic
place `v` with `localDegreeAtTwo K v = 2`, `(-1, -1)_v = 1`, `Ring.stufe (v.adicCompletion K) = 2`,
and `Ring.sumSqLength (7 : v.adicCompletion K) = 2`. -/
theorem exists_even_dyadic_adicCompletion_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      v.valuation K 2 < 1 ∧
        localDegreeAtTwo K v = 2 ∧
        TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1) = 1 ∧
        Ring.stufe (v.adicCompletion K) = 2 ∧
        Ring.sumSqLength (7 : v.adicCompletion K) = 2 := by
  let _ : Fact (¬ IsSquare (5 : ℤ)) := ⟨not_isSquare_five_int⟩
  have hnsq_rat : ¬ IsSquare ((5 : ℤ) : ℚ) := by
    rintro ⟨q, hq⟩
    have hq_int : IsIntegral ℤ q := by
      refine ⟨X ^ 2 - C 5, by monicity!, ?_⟩
      apply FaithfulSMul.algebraMap_injective ℚ ℚ
      simp [sq, ← hq]
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have h5q : ((5 : ℤ) : ℚ) = ((n * n : ℤ) : ℚ) := by simpa using hq
    exact not_isSquare_five_int ⟨n, Int.cast_injective h5q⟩
  let _ : Fact (∀ r : ℚ, r ^ 2 ≠ (5 : ℚ) + 0 * r) :=
    ⟨fun r hr ↦ hnsq_rat ⟨r, by norm_num at hr ⊢; linear_combination -hr⟩⟩
  let K : Type := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
  have hmin_omega := QuadraticAlgebra.minpoly_integralSqrt_omega (d := 5)
  have hadj_omega := QuadraticAlgebra.adjoin_integralSqrt_omega (d := 5)
  have hd4 : (5 : ℤ) % 4 = 1 := by decide
  let θ : 𝓞 K := NumberField.halfGen hmin_omega hd4
  have hmin : minpoly ℤ θ = X ^ 2 - X - 1 := by
    rw [NumberField.minpoly_halfGen hmin_omega hd4]
    norm_num [sub_eq_add_neg]
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    NumberField.adjoin_rat_halfGen_eq_top hmin_omega hadj_omega hd4
  obtain ⟨v, _, hv_lt, hdeg, hsym, hst, hlen⟩ := localDegreeAtTwo_sqrtFive_two hmin hgen
  exact ⟨K, inferInstance, inferInstance, v, hv_lt, hdeg, hsym, hst, hlen⟩

end NumberField
