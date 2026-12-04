/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.UnitaryShimura.VolumeFactor
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Splitting Trichotomy and Kronecker Reciprocity for Quadratic Characters

Develops the order-`2` unit value dichotomy, prime ramified/split/inert trichotomy, dyadic mod-`8`
splitting law, odd-prime Kronecker quadratic reciprocity, local logarithmic derivative weight
bounds, and ground sharpness witnesses for the primitive imaginary-quadratic Dirichlet character
`_root_.UnitaryShimura.quadChar D hD` modulo `D` attached to a negative fundamental discriminant `-D
  < 0`
(Henryk Iwaniec and Emmanuel Kowalski, *Analytic Number Theory*, American Mathematical Society
Colloquium Publications **53**, 2004, §3.3–3.5, and Jan Hendrik Bruinier, Benjamin Howard,
Stephen S. Kudla, Michael Rapoport, and Tonghai Yang, *Modularity of Generating Series of Divisors
on Unitary Shimura Varieties*, *Astérisque* **421**, 2020, §4.2–4.3):

1. **Odd negative fundamental discriminants**: proves `D % 4 = 3` (`mod_four_eq_three_of_odd`),
   `3 ≤ D` (`three_le_of_odd`), squarefreeness of `D` (`squarefree_of_odd`), the mod-`8` dichotomy
   `D % 8 = 3 ∨ D % 8 = 7` (`mod_eight_eq_three_or_seven_of_odd`), refutes `-1` as a fundamental
   discriminant (`not_isFundamentalDiscr_neg_one`), and constructs odd negative fundamental
   discriminants `-q` for every prime `q ≡ 3 (mod 4)` (`isFundamentalDiscr_neg_of_prime_mod_four`).
2. **Order-`2` unit value dichotomy on `ZMod D`**: proves exact vanishing on non-units
   (`quadChar_eq_zero_iff_not_isUnit`), `{1, -1}` dichotomy on `(ZMod D)ˣ`
   (`quadChar_unit_eq_one_or_neg_one`, `quadChar_eq_one_or_neg_one_of_isUnit`), indicator square
   law (`quadChar_sq_eq_ite`), real-valuedness (`quadChar_im_eq_zero`, `quadChar_eq_ofReal_re`),
   and coprimality criteria on natural casts (`quadChar_natCast_eq_zero_iff`,
   `quadChar_natCast_eq_one_or_neg_one_of_coprime`).
3. **Prime trichotomy, dyadic mod-`8` criterion, and odd-prime Kronecker reciprocity**: proves
   the general prime trichotomy (`quadChar_prime_trichotomy`) and its odd-discriminant classical
   specialization (`quadChar_odd_prime_trichotomy`), pairwise branch disjointness, the dyadic
     mod-`8`
   equivalences (`quadChar_two_eq_one_iff_mod_eight_eq_seven`,
   `quadChar_two_eq_neg_one_iff_mod_eight_eq_three`), odd-prime Kronecker reciprocity
   `quadChar D hD (p : ZMod D) = (legendreSym p (-D) : ℂ)` (`quadChar_odd_prime_eq_legendreSym`),
   and nonnegativity/upper bounds on the prime-power local logarithmic weight
   (`local_quad_log_weight_bounds`).
4. **Ground witnesses and hypothesis sharpness**: exhibits explicit `0`-binder ground witnesses
   across all three prime-splitting branches (`D = 3`, `D = 7` at `p = 2, 3, 7`) and refutes
   relaxations omitting `hp : p.Prime` (`not_prime_trichotomy_at_composite_six`) or `hodd : Odd D`
   in the dyadic unramified criterion (`dyadic_ramified_for_even_discr_neg_four`).

## Main declarations

* `QuadraticPrimeSplit.mod_four_eq_three_of_odd`,
  `QuadraticPrimeSplit.three_le_of_odd`,
  `QuadraticPrimeSplit.squarefree_of_odd`,
  `QuadraticPrimeSplit.mod_eight_eq_three_or_seven_of_odd`,
  `QuadraticPrimeSplit.isFundamentalDiscr_neg_of_prime_mod_four`.
* `QuadraticPrimeSplit.quadChar_eq_zero_iff_not_isUnit`,
  `QuadraticPrimeSplit.quadChar_eq_one_or_neg_one_of_isUnit`,
  `QuadraticPrimeSplit.quadChar_sq_eq_ite`,
  `QuadraticPrimeSplit.quadChar_natCast_eq_zero_iff`.
* `quadChar_prime_trichotomy`, `quadChar_odd_prime_trichotomy`,
  `quadChar_two_eq_one_iff_mod_eight_eq_seven`,
  `quadChar_two_eq_neg_one_iff_mod_eight_eq_three`,
  `quadChar_odd_prime_eq_legendreSym`, `local_quad_log_weight_bounds`.
* `QuadraticPrimeSplit.quadChar_three_ramified_at_three`,
  `QuadraticPrimeSplit.quadChar_three_inert_at_two`,
  `QuadraticPrimeSplit.quadChar_three_split_at_seven`,
  `QuadraticPrimeSplit.quadChar_seven_split_at_two`,
  `QuadraticPrimeSplit.not_prime_trichotomy_at_composite_six`,
  `QuadraticPrimeSplit.dyadic_ramified_for_even_discr_neg_four`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open scoped Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit

/-! ### 0. Chowla–Selberg Logarithmic CM Period, Quadratic Scale, and Local Densities -/

/-- The **Chowla–Selberg logarithmic CM period**
`log Ω_D = γ + log(2π / √D) - Re (L'/L)(1, ε_D)`. -/
@[expose] noncomputable def chowlaSelbergLogPeriod (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : ℝ :=
  have : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt D) -
    (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re

/-- Definitional unfolding of `chowlaSelbergLogPeriod`. -/
theorem chowlaSelbergLogPeriod_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    have : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    chowlaSelbergLogPeriod D hD =
      Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt D) -
        (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by
  intro _
  rfl

/-- **Transcendental CM period and `√D` cancellation**: adding `log(w √D / (2π))` to
`chowlaSelbergLogPeriod D hD` yields `log w + γ - Re (L'/L)(1, ε_D)`. -/
theorem chowlaSelberg_siegel_log_cancel (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {w : ℝ} (hw : 0 < w) :
    have : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    Real.log (w * (Real.sqrt D / (2 * Real.pi))) + chowlaSelbergLogPeriod D hD =
      Real.log w + Real.eulerMascheroniConstant -
        (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by
  intro _
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  rw [chowlaSelbergLogPeriod_def, Real.log_mul hw.ne' (by positivity),
    Real.log_div hsqrt.ne' (by positivity), Real.log_div (by positivity) hsqrt.ne']
  ring

/-- **Kronecker–Landau Quadratic Logarithmic-Derivative Scale** across all primitive quadratic
Dirichlet characters (`χ.IsPrimitive ∧ χ ^ 2 = 1`) of conductor `2 ≤ f` dividing
`4 * natRadical (2 * N_lvl)`. -/
@[expose] noncomputable def quadLogDerivScale (N_lvl : ℕ) : ℝ :=
  ((((Nat.divisors (4 * natRadical (2 * N_lvl))).filter (2 ≤ ·)).attach.sup fun f ↦
    let _instNZ : NeZero f.1 :=
      ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Finset.mem_filter.mp f.2).2)⟩
    let instFT : Fintype (DirichletCharacter ℂ f.1) := Fintype.ofFinite _
    (@Finset.filter (DirichletCharacter ℂ f.1) (fun χ ↦ χ.IsPrimitive ∧ χ ^ 2 = 1)
      (Classical.decPred _) (@Finset.univ _ instFT)).sup fun χ ↦
        (⟨|(logDeriv χ.LFunction 1).re|, abs_nonneg _⟩ : NNReal)) : NNReal)

/-- Definitional unfolding of `quadLogDerivScale`. -/
theorem quadLogDerivScale_def (N_lvl : ℕ) :
    quadLogDerivScale N_lvl =
      ((((Nat.divisors (4 * natRadical (2 * N_lvl))).filter (2 ≤ ·)).attach.sup fun f ↦
        let _instNZ : NeZero f.1 :=
          ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Finset.mem_filter.mp f.2).2)⟩
        let instFT : Fintype (DirichletCharacter ℂ f.1) := Fintype.ofFinite _
        (@Finset.filter (DirichletCharacter ℂ f.1) (fun χ ↦ χ.IsPrimitive ∧ χ ^ 2 = 1)
          (Classical.decPred _) (@Finset.univ _ instFT)).sup fun χ ↦
            (⟨|(logDeriv χ.LFunction 1).re|, abs_nonneg _⟩ : NNReal)) : NNReal) :=
  rfl

/-- Nonnegativity of `quadLogDerivScale`. -/
theorem quadLogDerivScale_nonneg (N_lvl : ℕ) : 0 ≤ quadLogDerivScale N_lvl := by
  rw [quadLogDerivScale_def]
  exact NNReal.coe_nonneg _

/-- Every primitive quadratic Dirichlet character `χ` of conductor `2 ≤ f` dividing
`4 * natRadical (2 * N_lvl)` satisfies `|(logDeriv χ.LFunction 1).re| ≤ quadLogDerivScale N_lvl`.
-/
theorem abs_re_logDeriv_le_quadLogDerivScale {N_lvl f : ℕ} [NeZero f]
    (hf2 : 2 ≤ f) (hdvd : f ∣ 4 * natRadical (2 * N_lvl))
    {χ : DirichletCharacter ℂ f} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    |(logDeriv χ.LFunction 1).re| ≤ quadLogDerivScale N_lvl := by
  let instFTf : Fintype (DirichletCharacter ℂ f) := Fintype.ofFinite _
  have hrad_pos : 1 ≤ natRadical (2 * N_lvl) := one_le_natRadical _
  have h4_ne : 4 * natRadical (2 * N_lvl) ≠ 0 := by omega
  have hf_mem : f ∈ (Nat.divisors (4 * natRadical (2 * N_lvl))).filter (2 ≤ ·) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, h4_ne⟩, hf2⟩
  let f_sub : {d // d ∈ (Nat.divisors (4 * natRadical (2 * N_lvl))).filter (2 ≤ ·)} :=
    ⟨f, hf_mem⟩
  let g_char : DirichletCharacter ℂ f → NNReal :=
    fun ψ ↦ ⟨|(logDeriv ψ.LFunction 1).re|, abs_nonneg _⟩
  have hχ_mem : χ ∈ @Finset.filter (DirichletCharacter ℂ f)
      (fun ψ ↦ ψ.IsPrimitive ∧ ψ ^ 2 = 1) (Classical.decPred _) (@Finset.univ _ instFTf) := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨@Finset.mem_univ _ instFTf χ, hprim, hsq⟩
  have h1 : g_char χ ≤ (@Finset.filter (DirichletCharacter ℂ f)
      (fun ψ ↦ ψ.IsPrimitive ∧ ψ ^ 2 = 1) (Classical.decPred _)
      (@Finset.univ _ instFTf)).sup g_char :=
    Finset.le_sup hχ_mem
  have h2 := Finset.le_sup (f := fun d :
      {d // d ∈ (Nat.divisors (4 * natRadical (2 * N_lvl))).filter (2 ≤ ·)} ↦
      let _instNZ : NeZero d.1 :=
        ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Finset.mem_filter.mp d.2).2)⟩
      let instFTd : Fintype (DirichletCharacter ℂ d.1) := Fintype.ofFinite _
      (@Finset.filter (DirichletCharacter ℂ d.1) (fun ψ ↦ ψ.IsPrimitive ∧ ψ ^ 2 = 1)
        (Classical.decPred _) (@Finset.univ _ instFTd)).sup fun ψ ↦
          (⟨|(logDeriv ψ.LFunction 1).re|, abs_nonneg _⟩ : NNReal)) (Finset.mem_attach _ f_sub)
  exact NNReal.coe_le_coe.mpr (h1.trans h2)

/-- Conductor-uniform `s = 1` logarithmic-derivative bound across all non-principal Dirichlet
characters modulo `cond`. -/
@[expose] def IsBoundedCondLogDeriv (C_char : ℝ) (cond N_lvl d_desc : ℕ) [NeZero cond] : Prop :=
  ∀ (χ : DirichletCharacter ℂ cond), χ ≠ 1 →
    |(logDeriv χ.LFunction 1).re| ≤
      C_char * (quadLogDerivScale N_lvl +
        (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 +
        (1 + Real.log ((d_desc + 1 : ℕ) : ℝ)) ^ 2)

/-- Quadratic Kronecker character local Siegel–Weil derivative weight `(1 - χ_{-D}(p)^i) log p`
(equal to `log p` at ramified primes `p ∣ D`). -/
@[expose] noncomputable def krQuadDensity (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (p i : ℕ) : ℝ :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  if p ∣ D then Real.log (p : ℝ)
  else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ)

/-- **Imaginary-Quadratic Norm-Representation Multiplicity (`r_K(n) = (1 ⋆ χ_{-D})(n)`)**: the
Dirichlet divisor convolution `∑_{d ∣ n} Re(quadChar D hD d)`. -/
@[expose] noncomputable def normRepCount (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) : ℝ :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  ∑ d ∈ n.divisors, (_root_.UnitaryShimura.quadChar D hD (d : ZMod D)).re

/-- Definitional unfolding of `normRepCount`. -/
theorem normRepCount_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    normRepCount D hD n =
      ∑ d ∈ n.divisors, (_root_.UnitaryShimura.quadChar D hD (d : ZMod D)).re :=
  by rfl

/-- Field discriminant of `QuadNeg3 = ℚ(√-3)` equals `-3`. -/
theorem discr_quadNeg3_eq_neg_three :
    NumberField.discr _root_.UnitaryShimura.QuadNeg3 = -(3 : ℤ) :=
  QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -3) Int.prime_three.squarefree.neg
    (by decide)

/-- Discriminant and conjugation properties of `QuadNeg3 = ℚ(√-3)` (`D = 3`). -/
theorem quadNeg3_discr_props :
    _root_.UnitaryShimura.conjNeg3 ≠ 1 ∧
      Module.finrank ℚ _root_.UnitaryShimura.QuadNeg3 = 2 ∧
      Int.IsFundamentalDiscr (-(3 : ℤ)) ∧
      Odd (3 : ℕ) ∧
      NumberField.discr _root_.UnitaryShimura.QuadNeg3 = -(3 : ℤ) :=
  ⟨_root_.UnitaryShimura.conjNeg3_ne_one,
    Algebra.IsQuadraticExtension.finrank_eq_two ℚ _root_.UnitaryShimura.QuadNeg3,
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by decide, Int.prime_three.squarefree.neg⟩),
    by decide, discr_quadNeg3_eq_neg_three⟩

/-! ### 1. Arithmetic of Odd Negative Fundamental Discriminants -/

section OddNegFundamentalDiscr

/-- Every odd positive integer `D` for which `-D` is a fundamental discriminant satisfies
`D % 4 = 3`. -/
theorem mod_four_eq_three_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : D % 4 = 3 := by
  have hmod4 := hD.emod_four_eq_zero_or_one
  have hmod2 := Nat.odd_iff.mp hodd
  omega

/-- Every odd positive integer `D` with `-D` a fundamental discriminant satisfies `3 ≤ D`. -/
theorem three_le_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : 3 ≤ D := by
  have hmod := mod_four_eq_three_of_odd hD hodd
  omega

/-- `-1` is not a fundamental discriminant, showing that `3 ≤ D` is sharp among odd positive `D`. -/
theorem not_isFundamentalDiscr_neg_one : ¬ Int.IsFundamentalDiscr (-1 : ℤ) := by
  intro h1
  have hmod := h1.emod_four_eq_zero_or_one
  omega

/-- Every odd positive integer `D` with `-D` a fundamental discriminant is squarefree. -/
theorem squarefree_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : Squarefree D := by
  have hmod := mod_four_eq_three_of_odd hD hodd
  have hsf : Squarefree (-(D : ℤ)) := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, h⟩ | ⟨h0, _⟩
    · exact h
    · omega
  exact Int.squarefree_natCast.mp (fun x hx ↦ hsf x (hx.trans (dvd_neg.mpr dvd_rfl)))

/-- Every odd positive integer `D` with `-D` a fundamental discriminant satisfies
`D % 8 = 3 ∨ D % 8 = 7`. -/
theorem mod_eight_eq_three_or_seven_of_odd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) : D % 8 = 3 ∨ D % 8 = 7 := by
  have hmod := mod_four_eq_three_of_odd hD hodd
  omega

/-- Every rational prime `q` congruent to `3` modulo `4` yields an odd negative fundamental
discriminant `-q`. -/
theorem isFundamentalDiscr_neg_of_prime_mod_four {q : ℕ} (hq : q.Prime) (hmod : q % 4 = 3) :
    Int.IsFundamentalDiscr (-(q : ℤ)) ∧ Odd q := by
  have hneg_mod : (-(q : ℤ)) % 4 = 1 := by
    omega
  have hsf : Squarefree (-(q : ℤ)) := (Nat.prime_iff_prime_int.mp hq).squarefree.neg
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  exact ⟨Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hneg_mod, hsf⟩), hodd⟩

end OddNegFundamentalDiscr

/-! ### 2. Order-`2` Unit Dichotomy and Value Characterization of `_root_.UnitaryShimura.quadChar`
-/

section QuadCharUnitValues

/-- `_root_.UnitaryShimura.quadChar D hD x` vanishes on `x : ZMod D` if and only if `x` is not a
unit. -/
theorem quadChar_eq_zero_iff_not_isUnit {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (x : ZMod D) :
    _root_.UnitaryShimura.quadChar D hD x = 0 ↔ ¬ IsUnit x := by
  refine ⟨fun h0 hu ↦ ?_, fun hnu ↦ MulChar.map_nonunit (_root_.UnitaryShimura.quadChar D hD) hnu⟩
  have hunit : IsUnit (_root_.UnitaryShimura.quadChar D hD x) :=
    hu.map (_root_.UnitaryShimura.quadChar D hD)
  rw [h0] at hunit
  exact not_isUnit_zero hunit

/-- On every unit `u : (ZMod D)ˣ`, `_root_.UnitaryShimura.quadChar D hD` takes values in `{1, -1}`.
-/
theorem quadChar_unit_eq_one_or_neg_one {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (u : (ZMod D)ˣ) :
    _root_.UnitaryShimura.quadChar D hD (u : ZMod D) = 1 ∨
      _root_.UnitaryShimura.quadChar D hD (u : ZMod D) = -1 := by
  rcases _root_.UnitaryShimura.quadChar_isQuadratic D hD (u : ZMod D) with h0 | h1 | hneg
  · exact False.elim ((quadChar_eq_zero_iff_not_isUnit hD (u : ZMod D)).mp h0 u.isUnit)
  · exact Or.inl h1
  · exact Or.inr hneg

/-- For every element `x : ZMod D` that is a unit, `_root_.UnitaryShimura.quadChar D hD x` equals
`1` or
`-1`. -/
theorem quadChar_eq_one_or_neg_one_of_isUnit {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {x : ZMod D} (hx : IsUnit x) :
    _root_.UnitaryShimura.quadChar D hD x = 1 ∨ _root_.UnitaryShimura.quadChar D hD x = -1 := by
  obtain ⟨u, rfl⟩ := hx
  exact quadChar_unit_eq_one_or_neg_one hD u

/-- Indicator square identity `(quadChar D hD x) ^ 2 = if IsUnit x then 1 else 0` on `ZMod D`. -/
theorem quadChar_sq_eq_ite {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (x : ZMod D)
    [Decidable (IsUnit x)] :
    (_root_.UnitaryShimura.quadChar D hD x) ^ 2 = if IsUnit x then 1 else 0 := by
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx]
    rcases quadChar_eq_one_or_neg_one_of_isUnit hD hx with h1 | hneg
    · rw [h1, one_pow]
    · rw [hneg, neg_one_sq]
  · rw [ite_eq_right hx, (quadChar_eq_zero_iff_not_isUnit hD x).mpr hx, zero_pow two_ne_zero]

/-- Every value of `_root_.UnitaryShimura.quadChar D hD` has zero imaginary part. -/
@[scoped simp]
theorem quadChar_im_eq_zero {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (x : ZMod D) :
    (_root_.UnitaryShimura.quadChar D hD x).im = 0 :=
  DirichletCharacter.im_apply_eq_zero_of_isQuadratic (_root_.UnitaryShimura.quadChar_isQuadratic D
    hD) x

/-- Every value of `_root_.UnitaryShimura.quadChar D hD` coincides with the complex coercion of its
real
part. -/
theorem quadChar_eq_ofReal_re {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (x : ZMod D) :
    _root_.UnitaryShimura.quadChar D hD x = ((_root_.UnitaryShimura.quadChar D hD x).re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [quadChar_im_eq_zero hD x, Complex.ofReal_im]

/-- On units of `ZMod D`, the real part `(quadChar D hD x).re` takes values in `{1, -1}`. -/
theorem quadChar_re_eq_one_or_neg_one_of_isUnit {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {x : ZMod D} (hx : IsUnit x) :
    (_root_.UnitaryShimura.quadChar D hD x).re = 1 ∨
      (_root_.UnitaryShimura.quadChar D hD x).re = -1 := by
  rcases quadChar_eq_one_or_neg_one_of_isUnit hD hx with h1 | hneg
  · left
    rw [h1, Complex.one_re]
  · right
    rw [hneg, Complex.neg_re, Complex.one_re]

/-- At a natural number `n : ℕ`, `_root_.UnitaryShimura.quadChar D hD (n : ZMod D) = 0` holds if and
only
if `n` and `D` are not coprime. -/
theorem quadChar_natCast_eq_zero_iff {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    _root_.UnitaryShimura.quadChar D hD (n : ZMod D) = 0 ↔ ¬ Nat.Coprime n D := by
  rw [quadChar_eq_zero_iff_not_isUnit hD, ZMod.isUnit_iff_coprime]

/-- At any natural number `n` coprime to `D`, `_root_.UnitaryShimura.quadChar D hD (n : ZMod D)`
equals
`1` or `-1`. -/
theorem quadChar_natCast_eq_one_or_neg_one_of_coprime {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {n : ℕ} (hcop : Nat.Coprime n D) :
    _root_.UnitaryShimura.quadChar D hD (n : ZMod D) = 1 ∨
      _root_.UnitaryShimura.quadChar D hD (n : ZMod D) = -1 :=
  quadChar_eq_one_or_neg_one_of_isUnit hD ((ZMod.isUnit_iff_coprime n D).mpr hcop)

end QuadCharUnitValues

/-! ### 3. Prime Splitting Trichotomy, Dyadic Mod-`8` Law, and Kronecker Reciprocity -/

section PrimeTrichotomyAndReciprocity

/-- At a rational prime `p`, `_root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 0` holds if and
only if
`p ∣ D`. -/
theorem quadChar_prime_eq_zero_iff_dvd {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) :
    _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 0 ↔ p ∣ D := by
  rw [quadChar_natCast_eq_zero_iff hD p, hp.coprime_iff_not_dvd, not_not]

/-- At every unramified prime `p ∤ D`, `_root_.UnitaryShimura.quadChar D hD (p : ZMod D)` is either
`1`
(split) or `-1` (inert). -/
theorem quadChar_prime_eq_one_or_neg_one_of_not_dvd {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p ∣ D)) :
    _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 ∨
      _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 :=
  quadChar_natCast_eq_one_or_neg_one_of_coprime hD (hp.coprime_iff_not_dvd.mpr hndvd)

/-- **General Prime Splitting Trichotomy for `_root_.UnitaryShimura.quadChar`**: for every negative
fundamental discriminant `-D < 0` (odd or even) and every rational prime `p`, either `p ∣ D`,
`p ∤ D` with `quadChar D hD p = 1`, or `p ∤ D` with `quadChar D hD p = -1`. -/
theorem quadChar_prime_trichotomy
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) :
    p ∣ D ∨
      (¬ (p ∣ D) ∧
        let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
        _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) ∨
      (¬ (p ∣ D) ∧
        let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
        _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) := by
  by_cases hdvd : p ∣ D
  · exact Or.inl hdvd
  · rcases quadChar_prime_eq_one_or_neg_one_of_not_dvd hD hp hdvd with h1 | hneg
    · exact Or.inr (Or.inl ⟨hdvd, h1⟩)
    · exact Or.inr (Or.inr ⟨hdvd, hneg⟩)

/-- **Main Theorem (`QuadCharPrimeTrichotomy`)**: prime trichotomy for the primitive quadratic
Kronecker character `_root_.UnitaryShimura.quadChar D hD` associated with an odd negative
  fundamental
discriminant `-D < 0` (`p ∣ D`, split `+1`, or inert `-1`). -/
theorem quadChar_odd_prime_trichotomy
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    {p : ℕ} (hp : p.Prime) :
    p ∣ D ∨
      (¬ (p ∣ D) ∧
        let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
        _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1) ∨
      (¬ (p ∣ D) ∧
        let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
        _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1) := by
  have _h3 : 3 ≤ D := three_le_of_odd hD hodd
  exact quadChar_prime_trichotomy hD hp

/-- Mutual exclusivity between the split (`+1`) and inert (`-1`) character values on `ZMod D`. -/
theorem quadChar_ne_neg_one_of_eq_one {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {x : ZMod D} (h1 : _root_.UnitaryShimura.quadChar D hD x = 1) :
    _root_.UnitaryShimura.quadChar D hD x ≠ -1 := by
  rw [h1]
  norm_num

/-- Any prime `p` with `quadChar D hD (p : ZMod D) ≠ 0` is unramified (`¬ (p ∣ D)`). -/
theorem not_dvd_of_quadChar_prime_ne_zero {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) (hne : _root_.UnitaryShimura.quadChar D hD (p : ZMod D) ≠ 0) :
    ¬ (p ∣ D) := by
  rwa [← quadChar_prime_eq_zero_iff_dvd hD hp]

/-- For odd `D` with `-D` fundamental, `_root_.UnitaryShimura.quadChar D hD` evaluates at any
natural
number `n` to the Jacobi symbol `(jacobiSym (n : ℤ) D : ℂ)`. -/
theorem quadChar_natCast_eq_jacobiSym {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) (n : ℕ) :
    _root_.UnitaryShimura.quadChar D hD (n : ZMod D) = (jacobiSym (n : ℤ) D : ℂ) := by
  simpa only [Int.cast_natCast] using _root_.UnitaryShimura.quadChar_intCast_eq_jacobiSym D hD hodd
    (n : ℤ)

/-- **Dyadic Split Criterion (`D % 8 = 7`)**: for odd `D` with `-D` fundamental, `2 ∤ D` and
`quadChar D hD 2 = 1` whenever `D % 8 = 7`. -/
theorem quadChar_two_of_mod_eight_eq_seven {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) (h7 : D % 8 = 7) :
    ¬ (2 ∣ D) ∧ _root_.UnitaryShimura.quadChar D hD (2 : ZMod D) = 1 := by
  have hndvd : ¬ (2 ∣ D) := by
    have hmod2 := Nat.odd_iff.mp hodd
    omega
  refine ⟨hndvd, ?_⟩
  have h2 := _root_.UnitaryShimura.quadChar_intCast_eq_jacobiSym D hD hodd 2
  rw [Int.cast_ofNat] at h2
  rw [h2, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have hmod2 : D % 2 ≠ 0 := by
    have ho := Nat.odd_iff.mp hodd
    omega
  rw [ite_eq_right hmod2, ite_eq_left (Or.inr h7), Int.cast_one]

/-- **Dyadic Inert Criterion (`D % 8 = 3`)**: for odd `D` with `-D` fundamental, `2 ∤ D` and
`quadChar D hD 2 = -1` whenever `D % 8 = 3`. -/
theorem quadChar_two_of_mod_eight_eq_three {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) (h3 : D % 8 = 3) :
    ¬ (2 ∣ D) ∧ _root_.UnitaryShimura.quadChar D hD (2 : ZMod D) = -1 := by
  have hndvd : ¬ (2 ∣ D) := by
    have hmod2 := Nat.odd_iff.mp hodd
    omega
  refine ⟨hndvd, ?_⟩
  have h2 := _root_.UnitaryShimura.quadChar_intCast_eq_jacobiSym D hD hodd 2
  rw [Int.cast_ofNat] at h2
  rw [h2, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have hmod2 : D % 2 ≠ 0 := by
    have ho := Nat.odd_iff.mp hodd
    omega
  have hnot17 : ¬ (D % 8 = 1 ∨ D % 8 = 7) := by
    omega
  rw [ite_eq_right hmod2, ite_eq_right hnot17, Int.cast_neg, Int.cast_one]

/-- Exact equivalence `quadChar D hD (2 : ZMod D) = 1 ↔ D % 8 = 7` for odd `D`. -/
theorem quadChar_two_eq_one_iff_mod_eight_eq_seven {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D) :
    _root_.UnitaryShimura.quadChar D hD (2 : ZMod D) = 1 ↔ D % 8 = 7 := by
  refine ⟨fun h1 ↦ ?_, fun h7 ↦ (quadChar_two_of_mod_eight_eq_seven hD hodd h7).2⟩
  rcases mod_eight_eq_three_or_seven_of_odd hD hodd with h3 | h7
  · exfalso
    exact quadChar_ne_neg_one_of_eq_one hD h1 (quadChar_two_of_mod_eight_eq_three hD hodd h3).2
  · exact h7

/-- Exact equivalence `quadChar D hD (2 : ZMod D) = -1 ↔ D % 8 = 3` for odd `D`. -/
theorem quadChar_two_eq_neg_one_iff_mod_eight_eq_three {D : ℕ}
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D) :
    _root_.UnitaryShimura.quadChar D hD (2 : ZMod D) = -1 ↔ D % 8 = 3 := by
  refine ⟨fun hneg ↦ ?_, fun h3 ↦ (quadChar_two_of_mod_eight_eq_three hD hodd h3).2⟩
  rcases mod_eight_eq_three_or_seven_of_odd hD hodd with h3 | h7
  · exact h3
  · exfalso
    exact quadChar_ne_neg_one_of_eq_one hD
      (quadChar_two_of_mod_eight_eq_seven hD hodd h7).2 hneg

/-- **Odd-Prime Kronecker Reciprocity**: for every odd negative fundamental discriminant `-D` and
every odd prime `p`, `_root_.UnitaryShimura.quadChar D hD (p : ZMod D)` equals the Legendre symbol
`(legendreSym p (-(D : ℤ)) : ℂ)`. -/
theorem quadChar_odd_prime_eq_legendreSym {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = (legendreSym p (-(D : ℤ)) : ℂ) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hD4 : D % 4 = 3 := mod_four_eq_three_of_odd hD hodd
  rw [quadChar_natCast_eq_jacobiSym hD hodd p, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.neg (D : ℤ) hp_odd]
  congr 1
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd) with hp1 | hp3
  · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hp1 hodd]
  · rw [ZMod.χ₄_nat_three_mod_four hp3, neg_one_mul,
      jacobiSym.quadratic_reciprocity_three_mod_four hp3 hD4]

/-- Pointwise evaluation and two-sided `[0, 2 log p]` bounds on the local Kudla–Rapoport / Euler
quadratic logarithmic derivative weight at any prime `p` and exponent `i : ℕ`. -/
theorem local_quad_log_weight_bounds {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    let w : ℝ := if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ)
    0 ≤ w ∧ w ≤ 2 * Real.log (p : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  dsimp only
  rcases quadChar_prime_trichotomy hD hp with hdvd | ⟨hndvd, h1⟩ | ⟨hndvd, hneg⟩
  · rw [ite_eq_left hdvd]
    exact ⟨hlog_nn, by linarith⟩
  · rw [ite_eq_right hndvd, h1, Complex.one_re, one_pow, sub_self, zero_mul]
    exact ⟨le_rfl, by linarith⟩
  · rw [ite_eq_right hndvd, hneg, Complex.neg_re, Complex.one_re]
    rcases Nat.even_or_odd i with he | ho
    · rw [he.neg_one_pow, sub_self, zero_mul]
      exact ⟨le_rfl, by linarith⟩
    · rw [ho.neg_one_pow, show (1 : ℝ) - -1 = 2 by ring]
      exact ⟨by linarith, le_rfl⟩

end PrimeTrichotomyAndReciprocity

/-! ### 4. Ground Branch Witnesses and Hypothesis Sharpness Refutations -/

section GroundTrichotomyWitnesses

/-- Ground witness that `-3` is an odd fundamental discriminant (`D = 3`). -/
theorem discr_neg_three_odd : Int.IsFundamentalDiscr (-(3 : ℤ)) ∧ Odd (3 : ℕ) :=
  isFundamentalDiscr_neg_of_prime_mod_four (by norm_num) (by norm_num)

/-- Ground witness that `-7` is an odd fundamental discriminant (`D = 7`). -/
theorem discr_neg_seven_odd : Int.IsFundamentalDiscr (-(7 : ℤ)) ∧ Odd (7 : ℕ) :=
  isFundamentalDiscr_neg_of_prime_mod_four (by norm_num) (by norm_num)

/-- **Ground Ramified-Branch Witness (`D = 3`, `p = 3`)**: `3 ∣ 3` and
`quadChar 3 _ (3 : ZMod 3) = 0`. -/
theorem quadChar_three_ramified_at_three :
    3 ∣ 3 ∧
      _root_.UnitaryShimura.quadChar 3 discr_neg_three_odd.1 (3 : ZMod 3) = 0 := by
  refine ⟨dvd_rfl, ?_⟩
  have h3 := (quadChar_prime_eq_zero_iff_dvd discr_neg_three_odd.1 Nat.prime_three).mpr dvd_rfl
  simpa using h3

/-- **Ground Inert-Branch Witness (`D = 3`, `p = 2`)**: `¬ (2 ∣ 3)` and
`quadChar 3 _ (2 : ZMod 3) = -1`. -/
theorem quadChar_three_inert_at_two :
    ¬ (2 ∣ 3) ∧
      _root_.UnitaryShimura.quadChar 3 discr_neg_three_odd.1 (2 : ZMod 3) = -1 :=
  quadChar_two_of_mod_eight_eq_three discr_neg_three_odd.1 discr_neg_three_odd.2 (by norm_num)

/-- **Ground Odd-Prime Split-Branch Witness (`D = 3`, `p = 7`)**: `¬ (7 ∣ 3)` and
`quadChar 3 _ (7 : ZMod 3) = 1`. -/
theorem quadChar_three_split_at_seven :
    ¬ (7 ∣ 3) ∧
      _root_.UnitaryShimura.quadChar 3 discr_neg_three_odd.1 (7 : ZMod 3) = 1 := by
  refine ⟨by norm_num, ?_⟩
  have h7 :=
    _root_.UnitaryShimura.quadChar_intCast_eq_jacobiSym 3 discr_neg_three_odd.1
      discr_neg_three_odd.2 7
  rw [Int.cast_ofNat] at h7
  rw [h7]
  norm_num

/-- **Ground Dyadic Split-Branch Witness (`D = 7`, `p = 2`)**: `¬ (2 ∣ 7)` and
`quadChar 7 _ (2 : ZMod 7) = 1`. -/
theorem quadChar_seven_split_at_two :
    ¬ (2 ∣ 7) ∧
      _root_.UnitaryShimura.quadChar 7 discr_neg_seven_odd.1 (2 : ZMod 7) = 1 :=
  quadChar_two_of_mod_eight_eq_seven discr_neg_seven_odd.1 discr_neg_seven_odd.2 (by norm_num)

/-- At composite `n = 6` and `D = 3`, `6` does not divide `3`, while
`quadChar 3 _ (6 : ZMod 3) = 0`. -/
theorem quadChar_three_at_six_eq_zero :
    ¬ (6 ∣ 3) ∧
      _root_.UnitaryShimura.quadChar 3 discr_neg_three_odd.1 (6 : ZMod 3) = 0 := by
  refine ⟨by norm_num, ?_⟩
  have h0 := (quadChar_natCast_eq_zero_iff discr_neg_three_odd.1 6).mpr (by norm_num)
  simpa using h0

/-- **Primality-Hypothesis Sharpness (`D = 3`, composite `n = 6`)**: refutes all three disjuncts of
`quadChar_odd_prime_trichotomy` at composite `n = 6` when `hp : n.Prime` is omitted. -/
theorem not_prime_trichotomy_at_composite_six :
    ¬ (6 ∣ 3 ∨
      (¬ (6 ∣ 3) ∧ _root_.UnitaryShimura.quadChar 3 discr_neg_three_odd.1 (6 : ZMod 3) = 1) ∨
      (¬ (6 ∣ 3) ∧ _root_.UnitaryShimura.quadChar 3 discr_neg_three_odd.1 (6 : ZMod 3) = -1)) := by
  obtain ⟨hndvd, h0⟩ := quadChar_three_at_six_eq_zero
  rintro (hd | ⟨_, h1⟩ | ⟨_, hneg⟩)
  · exact hndvd hd
  · rw [h0] at h1
    norm_num at h1
  · rw [h0] at hneg
    norm_num at hneg

/-- **Oddness-Hypothesis Sharpness at `p = 2` (`D = 4`)**: `-4` is an even negative fundamental
discriminant (`Int.IsFundamentalDiscr (-4)`), yet `2 ∣ 4` and `quadChar 4 _ (2 : ZMod 4) = 0`,
confirming that `hodd : Odd D` is essential in the dyadic unramified `±1` criteria. -/
theorem dyadic_ramified_for_even_discr_neg_four :
    ∃ hD4 : Int.IsFundamentalDiscr (-(4 : ℤ)),
      2 ∣ 4 ∧ _root_.UnitaryShimura.quadChar 4 hD4 (2 : ZMod 4) = 0 := by
  have hD4 : Int.IsFundamentalDiscr (-(4 : ℤ)) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inr ⟨by omega, by simp, Or.inr (by omega)⟩)
  refine ⟨hD4, by norm_num, ?_⟩
  have h2 := (quadChar_prime_eq_zero_iff_dvd hD4 Nat.prime_two).mpr (by norm_num)
  simpa using h2

end GroundTrichotomyWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
