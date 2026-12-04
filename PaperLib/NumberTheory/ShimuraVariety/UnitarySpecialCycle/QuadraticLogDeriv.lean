/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.AbelianLogDeriv
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate

/-!
# Explicit Siegel-Free Logarithmic-Derivative Bounds for Quadratic Dirichlet L-Functions

Develops explicit, Siegel-free Landau and Polya–Cauchy logarithmic-derivative bounds at `s = 1`
for real and imaginary quadratic Dirichlet characters attached to fundamental discriminants,
extending `UnitaryShimura.AbelianLogDeriv` and `UnitaryShimura.KroneckerConductor` and linking
`|(L'/L)(1, χ_D)|` to discriminant log-scales and Chowla–Selberg periods, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Real Quadratic Fundamental Discriminants and Even Kronecker Characters (`realQuadChar`)**:
   Defines the canonical primitive even quadratic Dirichlet character `realQuadChar D hD` modulo
   `D` for every positive fundamental discriminant `D : ℕ` (`Int.IsFundamentalDiscr (D : ℤ)`).
   Proves `5 ≤ D` for every non-trivial positive fundamental discriminant (`2 ≤ D`), primitivity,
   quadratic order, even parity, root number `1`, Gauss sum `√D`, positivity on `[1, ∞)`, realness
   of `logDeriv`, and the sharp effective golden-ratio lower bound
   `2 / (3 * √D) ≤ 2 * log φ / √D ≤ Re L(1, χ_D)` via
   `TauCeti.Multiquadratic.two_mul_log_goldenRatio_div_sqrt_le_LFunction_one_re`.
2. **Explicit Polya–Abel Convexity and Cauchy Derivative Bounds at `s = 1`**:
   Using period-`q` Abel partial summation split at the modulus `q` and elementary telescoping
   bounds, proves for every non-principal Dirichlet character `χ : DirichletCharacter ℂ q`
   (`2 ≤ q`):
   - `‖χ.LFunction w‖ ≤ 8 * (1 + log q)` on the closed disk `closedBall 1 (2 * (1 + log q))⁻¹`,
   - `‖deriv χ.LFunction 1‖ ≤ 16 * (1 + log q) ^ 2` via Cauchy's integral formula.
3. **Unconditional Effective Siegel-Free Bounds and Conditional Zero-Free-Disk Refinements**:
   Combines the explicit derivative bound with Dirichlet's golden-ratio lower bound to prove the
   completely effective, Siegel-free inequality
   `‖logDeriv χ_D.LFunction 1‖ ≤ (8 / log φ) * √|D| * (1 + log |D|) ^ 2`
   and its explicit integer form `≤ 24 * √|D| * (1 + log |D|) ^ 2` for every fundamental
   discriminant `D ≠ 1` (both real quadratic `realQuadChar` and imaginary quadratic `quadChar`).
   Also establishes the optimal `O((1 + log D) ^ 2)` refinement under a zero-free-disk certificate
   `IsZeroFreeLogDisk`, imprimitive level-raise bounds via `eulerFactorShift`, domination by
   `quadLogDerivScale`, and a Hasse–Kronecker conductor bridge for abelian CM fields.
4. **Chowla–Selberg Period Bounds and Biquadratic CM Coupling**:
   Connects `|(logDeriv (quadChar D hD).LFunction 1).re|` directly to
   `chowlaSelbergLogPeriod D hD`, proving the unconditional effective envelope
   `|chowlaSelbergLogPeriod D hD - (γ + log(2π / √D))| ≤ 24 * √D * (1 + log D) ^ 2`, two-sided
   effective bounds on `chowlaSelbergLogPeriod`, and combined biquadratic `(-D₁, -D₁D₂)` envelopes,
   verified on closed `0`-binder witnesses (`D = 5, 8, 12, 13` and `ℚ(√-3, √5) / ℚ(√5)`).

## Main definitions

* `realQuadChar`: primitive even quadratic Dirichlet character modulo `D` for a positive
  fundamental discriminant `D`.
* `effectiveQuadLogDerivBound`: explicit Siegel-free logarithmic-derivative envelope
  `24 * √D * (1 + log D) ^ 2`.

## Main results

* `five_le_of_isFundamentalDiscr_pos`, `realQuadChar_isPrimitive`, `realQuadChar_even`,
  `realQuadChar_LFunction_pos`, `realQuadChar_gaussSum`, `one_third_le_log_goldenRatio`,
  `two_thirds_div_sqrt_le_realQuadL`.
* `norm_LFunction_le_of_dist_one_le`, `norm_LFunction_one_le`, `norm_deriv_LFunction_one_le`.
* `norm_logDeriv_fundamentalDiscr_one_le`, `norm_logDeriv_realQuadChar_one_le`,
  `norm_logDeriv_quadChar_one_le`, `norm_logDeriv_realQuadChar_of_zeroFreeDisk`,
  `norm_logDeriv_changeLevel_realQuadChar_one_le`, `realQuadChar_le_quadLogDerivScale_of_dvd`,
  `abelian_hasse_conductor_logDeriv_bound`.
* `abs_chowlaSelbergLogPeriod_sub_arch_eq`, `chowlaSelbergLogPeriod_effective_bounds`,
  `isFundamentalDiscr_neg_mul_of_coprime`, `biquadratic_chowlaSelberg_realQuad_bound`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics **74**,
  Springer, New York, 2000, Chapter 14.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications **53**, Providence, RI, 2004, Chapters 3 and 5.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), no. 3, 625–683, doi:10.2307/2946559.
* S. Chowla and A. Selberg, *On Epstein's zeta-function*, J. Reine Angew. Math. **227** (1967),
  86–110.
-/

public noncomputable section

open Complex Filter Finset Metric NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.AbelianLogDeriv
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
open scoped BigOperators Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.QuadraticLogDeriv

/-! ### Section 1: Real Quadratic Fundamental Discriminants and Even Kronecker Characters -/

section RealQuadraticCharacters

/-- Every natural number `D` whose integer cast is a fundamental discriminant is nonzero. -/
theorem neZero_of_isFundamentalDiscr_pos {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    NeZero D :=
  ⟨fun h ↦ hD.ne_zero (by simp [h])⟩

/-- Every non-trivial positive fundamental discriminant `D ≥ 2` satisfies `5 ≤ D` (the smallest
positive fundamental discriminants beyond `1` being `5, 8, 12, 13, ...`). -/
theorem five_le_of_isFundamentalDiscr_pos {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ))
    (hD2 : 2 ≤ D) : 5 ≤ D := by
  by_contra hlt
  have hcases : D = 2 ∨ D = 3 ∨ D = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hm := hD.emod_four_eq_zero_or_one
    omega
  · have hm := hD.emod_four_eq_zero_or_one
    omega
  · rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, _⟩ | ⟨_, _, hdiv⟩
    · omega
    · omega

private lemma changeLevel_transport {R : Type*} [CommMonoidWithZero R]
    (P : ∀ n : ℕ, DirichletCharacter R n → Prop) {m n : ℕ} (h : m = n)
    {χ : DirichletCharacter R m} (hχ : P m χ) :
    P n (DirichletCharacter.changeLevel (dvd_of_eq h) χ) := by
  subst h
  rwa [DirichletCharacter.changeLevel_self]

/-- Canonical primitive even quadratic Dirichlet character modulo `D` attached to a positive
fundamental discriminant `D : ℕ` (`Int.IsFundamentalDiscr (D : ℤ)`). -/
@[expose]
def realQuadChar (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) : DirichletCharacter ℂ D :=
  DirichletCharacter.changeLevel (dvd_of_eq (Int.natAbs_natCast D))
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (D : ℤ) hD)

/-- Definitional unfolding of `realQuadChar`. -/
theorem realQuadChar_def (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    realQuadChar D hD =
      DirichletCharacter.changeLevel (dvd_of_eq (Int.natAbs_natCast D))
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (D : ℤ) hD) :=
  rfl

/-- Primitivity of `realQuadChar D hD`. -/
theorem realQuadChar_isPrimitive (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    (realQuadChar D hD).IsPrimitive :=
  changeLevel_transport (fun _ χ ↦ χ.IsPrimitive) (Int.natAbs_natCast D)
    (TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD)

/-- Quadraticity (`IsQuadratic`) of `realQuadChar D hD`. -/
theorem realQuadChar_isQuadratic (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    (realQuadChar D hD).IsQuadratic :=
  changeLevel_transport (fun _ χ ↦ χ.IsQuadratic) (Int.natAbs_natCast D)
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD)

/-- Order-`2` relation `(realQuadChar D hD) ^ 2 = 1`. -/
theorem realQuadChar_sq_eq_one (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    (realQuadChar D hD) ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  rcases realQuadChar_isQuadratic D hD (x : ZMod D) with h0 | h1 | hneg
  · exfalso
    have hu : IsUnit (realQuadChar D hD (x : ZMod D)) := x.isUnit.map (realQuadChar D hD)
    rw [h0] at hu
    exact not_isUnit_zero hu
  · rw [h1, one_pow]
  · rw [hneg, neg_one_sq]

/-- Even parity `(realQuadChar D hD).Even` (`χ(-1) = 1`) for every positive fundamental
discriminant `D`. -/
theorem realQuadChar_even (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    (realQuadChar D hD).Even := by
  refine changeLevel_transport (fun _ χ ↦ χ.Even) (Int.natAbs_natCast D) ?_
  have _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
  have hpos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr (NeZero.pos D)
  rw [DirichletCharacter.Even, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one, Int.sign_eq_one_of_pos hpos,
    Int.cast_one]

/-- Non-principality `realQuadChar D hD ≠ 1` for every positive fundamental discriminant `D ≥ 2`.
-/
theorem realQuadChar_ne_one {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ)) (hD2 : 2 ≤ D) :
    realQuadChar D hD ≠ 1 := by
  refine changeLevel_transport (fun _ χ ↦ χ ≠ 1) (Int.natAbs_natCast D) ?_
  rw [ne_eq, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]
  omega

/-- Global root number `(realQuadChar D hD).rootNumber = 1`. -/
theorem realQuadChar_rootNumber (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    (realQuadChar D hD).rootNumber = 1 := by
  intro _
  exact DirichletCharacter.rootNumber_eq_one_of_isQuadratic_of_isPrimitive
    (realQuadChar_isPrimitive D hD) (realQuadChar_isQuadratic D hD)

/-- Exact Gauss sum `gaussSum (realQuadChar D hD) ZMod.stdAddChar = √D` for every positive
fundamental discriminant `D`. -/
theorem realQuadChar_gaussSum (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    gaussSum (realQuadChar D hD) ZMod.stdAddChar = (Real.sqrt (D : ℝ) : ℂ) := by
  intro _
  classical
  have h := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
    (realQuadChar_isPrimitive D hD) (realQuadChar_isQuadratic D hD)
  rw [ite_eq_left (realQuadChar_even D hD), pow_zero, one_mul] at h
  rw [h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg D)]
  push_cast
  rfl

private theorem lfunction_changeLevel_eq {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (χ : DirichletCharacter ℂ m) (s : ℂ) :
    (DirichletCharacter.changeLevel (dvd_of_eq h) χ).LFunction s = χ.LFunction s := by
  subst h
  rw [DirichletCharacter.changeLevel_self]

/-- Exact equality of continued `L`-functions between `realQuadChar D hD` and
`TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (D : ℤ) hD`. -/
theorem realQuadChar_LFunction_eq (D : ℕ) (hD : Int.IsFundamentalDiscr (D : ℤ)) (s : ℂ) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    (realQuadChar D hD).LFunction s =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (D : ℤ) hD).LFunction s := by
  intro _
  have _ : NeZero (D : ℤ).natAbs := hD.neZero_natAbs
  rw [realQuadChar_def]
  exact lfunction_changeLevel_eq (Int.natAbs_natCast D) _ s

/-- Positivity and realness of `L(x, realQuadChar D hD)` for every real `x ≥ 1` and positive
fundamental discriminant `D ≥ 2`. -/
theorem realQuadChar_LFunction_pos {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ)) (hD2 : 2 ≤ D)
    {x : ℝ} (hx : 1 ≤ x) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    0 < ((realQuadChar D hD).LFunction x).re ∧ ((realQuadChar D hD).LFunction x).im = 0 := by
  intro _
  have _ : NeZero (D : ℤ).natAbs := hD.neZero_natAbs
  rw [realQuadChar_LFunction_eq]
  have hpos := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_LFunction_pos hD
    (by omega : (D : ℤ) ≠ 1) hx
  exact ⟨(Complex.pos_iff.mp hpos).1, (Complex.pos_iff.mp hpos).2.symm⟩

/-- Realness of `logDeriv (realQuadChar D hD).LFunction x` at every real argument `x` for `D ≥ 2`.
-/
theorem realQuadChar_logDeriv_im_eq_zero {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ))
    (hD2 : 2 ≤ D) (x : ℝ) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    (logDeriv (realQuadChar D hD).LFunction x).im = 0 := by
  intro _
  have h1 := DirichletCharacter.deriv_LFunction_im_eq_zero_of_isQuadratic
    (realQuadChar_isQuadratic D hD) x
  have h2 := DirichletCharacter.LFunction_im_eq_zero_of_isQuadratic
    (realQuadChar_isQuadratic D hD) x (Or.inr (realQuadChar_ne_one hD hD2))
  have hder : deriv (realQuadChar D hD).LFunction x =
      ((deriv (realQuadChar D hD).LFunction x).re : ℂ) := Complex.ext rfl (by simp [h1])
  have hval : (realQuadChar D hD).LFunction x =
      (((realQuadChar D hD).LFunction x).re : ℂ) := Complex.ext rfl (by simp [h2])
  rw [logDeriv_apply, hder, hval, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Concrete real quadratic fundamental discriminants `D = 5, 8, 12, 13`. -/
theorem isFundamentalDiscr_real_ground :
    Int.IsFundamentalDiscr (5 : ℤ) ∧
      Int.IsFundamentalDiscr (8 : ℤ) ∧
      Int.IsFundamentalDiscr (12 : ℤ) ∧
      Int.IsFundamentalDiscr (13 : ℤ) := by
  have h5 : Int.IsFundamentalDiscr (5 : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨by decide, (Nat.prime_iff_prime_int.mp (by norm_num)).squarefree⟩)
  have h8 : Int.IsFundamentalDiscr (8 : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inr ⟨by decide, (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree,
        Or.inl (by decide)⟩)
  have h12 : Int.IsFundamentalDiscr (12 : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inr ⟨by decide, (Nat.prime_iff_prime_int.mp Nat.prime_three).squarefree,
        Or.inr (by decide)⟩)
  have h13 : Int.IsFundamentalDiscr (13 : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨by decide, (Nat.prime_iff_prime_int.mp (by norm_num)).squarefree⟩)
  exact ⟨h5, h8, h12, h13⟩

/-- Elementary explicit lower bound `1 / 3 ≤ Real.log Real.goldenRatio` (since
`3 / 2 < (1 + √5) / 2` and `1 - 2 / 3 ≤ log (3 / 2)`). -/
theorem one_third_le_log_goldenRatio : (1 / 3 : ℝ) ≤ Real.log Real.goldenRatio := by
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hphi_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have hneg : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  exact hlog32.trans (Real.log_le_log (by norm_num) hphi_gt.le)

/-- **Effective Dirichlet Golden-Ratio Lower Bound on `L(1, realQuadChar D hD)`**: for every
positive fundamental discriminant `D ≥ 2`,
`2 / (3 * √D) ≤ 2 * log φ / √D ≤ Re L(1, realQuadChar D hD)`. -/
theorem two_thirds_div_sqrt_le_realQuadL {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ))
    (hD2 : 2 ≤ D) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    2 / (3 * Real.sqrt (D : ℝ)) ≤ 2 * Real.log Real.goldenRatio / Real.sqrt (D : ℝ) ∧
      2 * Real.log Real.goldenRatio / Real.sqrt (D : ℝ) ≤
        ((realQuadChar D hD).LFunction 1).re := by
  intro _
  have _ : NeZero (D : ℤ).natAbs := hD.neZero_natAbs
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hlow := TauCeti.Multiquadratic.two_mul_log_goldenRatio_div_sqrt_le_LFunction_one_re hD
    (by omega : (D : ℤ) ≠ 1)
  have habs : |((D : ℤ) : ℝ)| = (D : ℝ) := by
    push_cast
    exact abs_of_pos hD_pos
  rw [habs] at hlow
  rw [realQuadChar_LFunction_eq]
  refine ⟨?_, hlow⟩
  have h23 : (2 / 3 : ℝ) ≤ 2 * Real.log Real.goldenRatio := by
    linarith [one_third_le_log_goldenRatio]
  calc 2 / (3 * Real.sqrt (D : ℝ)) = (2 / 3 : ℝ) / Real.sqrt (D : ℝ) := by ring
    _ ≤ 2 * Real.log Real.goldenRatio / Real.sqrt (D : ℝ) :=
        div_le_div_of_nonneg_right h23 hsqrt_pos.le

end RealQuadraticCharacters

/-! ### Section 2: Explicit Polya–Abel Convexity and Cauchy Derivative Bounds at `s = 1` -/

section PolyaCauchyBounds

private theorem char_sum_range_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ k ∈ Finset.range q, χ (k + 1 : ℕ) = 0 := by
  have h0 : ∑ k ∈ Finset.range q, χ (k : ℕ) = 0 := by
    rw [← χ.sum_eq_zero_of_ne_one hχ]
    exact (Finset.sum_bij (fun (j : ZMod q) _ ↦ j.val)
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j)) (fun _ _ _ _ h ↦ ZMod.val_injective q h)
      (fun b hb ↦ ⟨(b : ZMod q), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩)
      (fun _ _ ↦ by simp)).symm
  have h12 : (∑ k ∈ Finset.range q, χ (k + 1 : ℕ)) + χ (0 : ℕ) =
      (∑ k ∈ Finset.range q, χ (k : ℕ)) + χ (q : ℕ) :=
    (Finset.sum_range_succ' (fun k ↦ χ (k : ℕ)) q).symm.trans
      (Finset.sum_range_succ (fun k ↦ χ (k : ℕ)) q)
  have hq0 : χ (q : ℕ) = χ (0 : ℕ) := by simp
  rw [h0, zero_add, hq0] at h12
  exact add_right_cancel (h12.trans (zero_add _).symm)

private theorem char_partial_sum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Finset.range n, χ (k + 1 : ℕ)‖ ≤ q := by
  set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, χ (k + 1 : ℕ)
  have hper : ∀ m : ℕ, S (m + q) = S m := fun m ↦ by
    induction m with
    | zero =>
      dsimp only [S]
      rw [Nat.zero_add, Finset.sum_range_zero]
      exact char_sum_range_eq_zero hχ
    | succ m ih =>
      dsimp only [S] at ih ⊢
      rw [Nat.succ_add, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp
  have hmod : ∀ r t : ℕ, S (r + q * t) = S r := fun r t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  change ‖S n‖ ≤ q
  conv_lhs => rw [← Nat.mod_add_div n q, hmod]
  calc ‖S (n % q)‖ ≤ ∑ k ∈ Finset.range (n % q), ‖χ (k + 1 : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n % q), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ χ.norm_le_one _
    _ = ((n % q : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le

private theorem norm_cpow_succ_sub_le {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖ ≤
      ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast Nat.le_succ (n + 1)
  have hsub : b - a = 1 := by
    dsimp only [a, b]
    push_cast
    ring
  have hnw : -w ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by simp [h0] at hw
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) t :=
    fun t ht ↦ hasDerivAt_ofReal_cpow_const (ha_pos.trans_le ht.1).ne' hnw
  have hbound : ∀ t ∈ Set.Icc a b, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * a ^ (-w.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [sub_re, neg_re, one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    rw [show -w.re - 1 = -(w.re + 1) by ring, Real.rpow_neg ht_pos.le, Real.rpow_neg ha_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
      (Real.rpow_le_rpow ha_pos.le ht.1 (by linarith))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ (hderiv t ht).deriv.symm ▸ hbound t ht)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a), hsub, mul_one, norm_sub_rev]
    at hmvt
  simpa [a, b] using hmvt

private theorem harmonic_range_le_one_add_log {q : ℕ} (hq : 1 ≤ q) :
    ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (q : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hm1_pos.ne']
        ring
      linarith
    linarith

private theorem rpow_tail_step_le {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    α * (((m + 1 : ℕ) : ℝ) ^ (-α - 1)) ≤
      (m : ℝ) ^ (-α) - (((m + 1 : ℕ) : ℝ) ^ (-α)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hinv
    rw [Real.log_div hm1_pos.ne' hm_pos.ne']
    have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [hm1_pos.ne']
      ring
    linarith
  have hexp : 1 + α / ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ α := by
    calc 1 + α / ((m + 1 : ℕ) : ℝ)
        = 1 + α * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 1 + α * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hlog hα.le]
      _ ≤ Real.exp (α * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ))) := by
          linarith [Real.add_one_le_exp (α * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)))]
      _ = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ α := by
          rw [Real.rpow_def_of_pos (div_pos hm1_pos hm_pos), mul_comm]
  have hpow_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ (-α) := Real.rpow_pos_of_pos hm1_pos _
  have hmul := mul_le_mul_of_nonneg_right hexp hpow_pos.le
  have hlhs : (1 + α / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-α) =
      ((m + 1 : ℕ) : ℝ) ^ (-α) + α * ((m + 1 : ℕ) : ℝ) ^ (-α - 1) := by
    have hdiv_pow : ((m + 1 : ℕ) : ℝ) ^ (-α) / ((m + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) ^ (-α - 1) := by
      rw [Real.rpow_sub hm1_pos, Real.rpow_one]
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, hdiv_pow]
  have hrhs : ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ α) * ((m + 1 : ℕ) : ℝ) ^ (-α) =
      (m : ℝ) ^ (-α) := by
    rw [Real.div_rpow hm1_pos.le hm_pos.le, div_mul_eq_mul_div,
      ← Real.rpow_add hm1_pos, add_neg_cancel, Real.rpow_zero, one_div, Real.rpow_neg hm_pos.le]
  linarith

private theorem tsum_rpow_tail_le {α : ℝ} (hα : 0 < α) {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun j : ℕ ↦ ((q + j + 1 : ℕ) : ℝ) ^ (-α - 1)) ∧
      ∑' j : ℕ, ((q + j + 1 : ℕ) : ℝ) ^ (-α - 1) ≤ (q : ℝ) ^ (-α) / α := by
  have hsum_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(α + 1))) := by
    simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum : Summable (fun j : ℕ ↦ ((q + j + 1 : ℕ) : ℝ) ^ (-α - 1)) := by
    have h1 := (summable_nat_add_iff (q + 1)).mpr hsum_base
    refine h1.congr fun j ↦ ?_
    have heq : j + (q + 1) = q + j + 1 := by omega
    rw [heq, show -(α + 1) = -α - 1 by ring]
  refine ⟨hsum, ?_⟩
  have hpart : ∀ N : ℕ,
      α * ∑ j ∈ Finset.range N, ((q + j + 1 : ℕ) : ℝ) ^ (-α - 1) ≤ (q : ℝ) ^ (-α) := by
    intro N
    have htele : α * ∑ j ∈ Finset.range N, ((q + j + 1 : ℕ) : ℝ) ^ (-α - 1) ≤
        (q : ℝ) ^ (-α) - ((q + N : ℕ) : ℝ) ^ (-α) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep := rpow_tail_step_le hα (m := q + k) (by omega)
        have hcast : q + k + 1 = q + (k + 1) := by omega
        rw [hcast] at hstep ⊢
        linarith
    have hnn : 0 ≤ ((q + N : ℕ) : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hlim : ∑' j : ℕ, ((q + j + 1 : ℕ) : ℝ) ^ (-α - 1) ≤ (q : ℝ) ^ (-α) / α := by
    refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
    exact (le_div_iff₀' hα).mpr (hpart N)
  exact hlim

private theorem cauchy_deriv_bound_on_disk {f : ℂ → ℂ} {z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) (hb : ∀ w ∈ sphere z r, ‖f w‖ ≤ B) :
    ‖deriv f z‖ ≤ B / r := by
  have hnorm_rhs : ‖(2 * Real.pi * I : ℂ) • deriv f z‖ = 2 * Real.pi * ‖deriv f z‖ := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
  have hbound_int :
      ‖∮ w in C(z, r), (1 / (w - z) ^ 2) • f w‖ ≤ 2 * Real.pi * r * (B / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_dist : ‖w - z‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_dist, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb w hw) (by positivity)
  have hmul_eq : 2 * Real.pi * r * (B / r ^ 2) = 2 * Real.pi * (B / r) := by
    field_simp [hr.ne']
  rw [hf.deriv_eq_smul_circleIntegral hr, hnorm_rhs, hmul_eq] at hbound_int
  exact le_of_mul_le_mul_left hbound_int Real.two_pi_pos

/-- **Explicit Polya–Abel Disk Bound for Non-Principal Dirichlet `L`-Functions**: for every
modulus `q ≥ 2`, non-principal character `χ : DirichletCharacter ℂ q`, and complex point
`w ∈ closedBall 1 (2 * (1 + log q))⁻¹`, `‖χ.LFunction w‖ ≤ 8 * (1 + log q)`. -/
theorem norm_LFunction_le_of_dist_one_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {w : ℂ}
    (hw : w ∈ closedBall (1 : ℂ) (2 * (1 + Real.log (q : ℝ)))⁻¹) :
    ‖χ.LFunction w‖ ≤ 8 * (1 + Real.log (q : ℝ)) := by
  set L : ℝ := 1 + Real.log (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
  set r : ℝ := (2 * L)⁻¹
  have hr_pos : 0 < r := by
    dsimp only [r, L]
    positivity
  have hr_le_half : r ≤ 1 / 2 := by
    dsimp only [r, L]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have hw_dist : ‖w - 1‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hw_re_ge : 1 - r ≤ w.re := by
    have hre := (Complex.abs_re_le_norm (w - 1)).trans hw_dist
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_le.mp hre).1]
  have hw_norm_le : ‖w‖ ≤ 3 / 2 := by
    have htri := norm_add_le (w - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    linarith
  set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, χ (k + 1 : ℕ)
  have hSq : S q = 0 := char_sum_range_eq_zero hχ
  have hS_le : ∀ m : ℕ, ‖S m‖ ≤ (q : ℝ) := char_partial_sum_le hχ
  set F : ℕ → ℂ → ℂ := fun j z ↦
    S (q + j + 1) * (((q + j + 1 : ℕ) : ℂ) ^ (-z) - ((q + j + 2 : ℕ) : ℂ) ^ (-z))
  set head : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range q, χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z)
  have hsum_98 : Summable (fun j : ℕ ↦ ((q + j + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) := by
    have hbase := (tsum_rpow_tail_le (α := 1 / 8) (by norm_num) (by omega : 1 ≤ q)).1
    exact hbase.congr fun j ↦ by norm_num
  set R_u : ℝ := ‖w‖ + 3
  set U : Set ℂ := {z : ℂ | 1 / 8 < z.re} ∩ ball 0 R_u
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hU_pre : IsPreconnected U :=
    ((convex_halfSpace_re_gt (1 / 8)).inter (convex_ball 0 R_u)).isPreconnected
  have hhead_diff : DifferentiableOn ℂ head U := by
    refine Differentiable.differentiableOn ?_
    refine Differentiable.fun_sum fun k _ ↦ ?_
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpow_d : Differentiable ℂ (fun z : ℂ ↦ ((k + 1 : ℕ) : ℂ) ^ (-z)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hk_ne)
    exact hpow_d.const_mul _
  have hF_diff : ∀ j : ℕ, DifferentiableOn ℂ (F j) U := fun j ↦ by
    have h1 : ((q + j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((q + j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : Differentiable ℂ (fun z : ℂ ↦ ((q + j + 1 : ℕ) : ℂ) ^ (-z)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl h1)
    have hd2 : Differentiable ℂ (fun z : ℂ ↦ ((q + j + 2 : ℕ) : ℂ) ^ (-z)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl h2)
    exact ((hd1.sub hd2).const_mul (S (q + j + 1))).differentiableOn
  have hF_term_le : ∀ (j : ℕ) {z : ℂ}, 1 / 8 < z.re →
      ‖F j z‖ ≤ (q : ℝ) * ‖z‖ * ((q + j + 1 : ℕ) : ℝ) ^ (-z.re - 1) := fun j {z} hz ↦ by
    dsimp only [F]
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hS_le (q + j + 1)) (norm_cpow_succ_sub_le (by linarith) (q + j))
      (norm_nonneg _) (Nat.cast_nonneg q)
  have hF_le_U : ∀ (j : ℕ) (z : ℂ), z ∈ U →
      ‖F j z‖ ≤ (q : ℝ) * R_u * ((q + j + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := fun j z hz ↦ by
    have hz_re : (1 / 8 : ℝ) < z.re := hz.1
    have hzR : ‖z‖ ≤ R_u := (mem_ball_zero_iff.mp hz.2).le
    have hpow : ((q + j + 1 : ℕ) : ℝ) ^ (-z.re - 1) ≤
        ((q + j + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q + j + 1))
        (by linarith)
    exact (hF_term_le j hz_re).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hzR (Nat.cast_nonneg q)) hpow
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
  have hG_diff : DifferentiableOn ℂ (fun z ↦ head z + ∑' j : ℕ, F j z) U :=
    hhead_diff.add (Complex.differentiableOn_tsum_of_summable_norm
      (hsum_98.mul_left ((q : ℝ) * R_u)) hF_diff hU_open hF_le_U)
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → χ.LFunction z = head z + ∑' j : ℕ, F j z := fun z hz ↦ by
    rw [χ.LFunction_eq_LSeries hz]
    have htele : ∀ M : ℕ,
        ∑ k ∈ Finset.range (q + M), χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z) =
          head z + (∑ j ∈ Finset.range M, F j z) +
            S (q + M) * ((q + M + 1 : ℕ) : ℂ) ^ (-z) := fun M ↦ by
      induction M with
      | zero =>
        simp [head, hSq]
      | succ M ih =>
        rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        dsimp only [F]
        have hS_step : S (q + M + 1) = S (q + M) + χ (q + M + 1 : ℕ) := by
          dsimp only [S]
          rw [Finset.sum_range_succ]
        have hcast2 : q + M + 1 + 1 = q + M + 2 := by omega
        rw [hcast2, hS_step]
        ring
    have hF_sum : Summable (fun j : ℕ ↦ F j z) :=
      Summable.of_norm_bounded ((tsum_rpow_tail_le (by linarith : 0 < z.re)
        (by omega : 1 ≤ q)).1.mul_left ((q : ℝ) * ‖z‖))
        fun j ↦ hF_term_le j (by linarith)
    have hrem_zero :
        Tendsto (fun M : ℕ ↦ S (q + M) * ((q + M + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun M : ℕ ↦ (q : ℝ) * ((q + M + 1 : ℕ) : ℝ) ^ (-z.re))
        (fun M ↦ ?_) ?_
      · rw [norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (by omega : 0 < q + M + 1)),
          neg_re]
        exact mul_le_mul_of_nonneg_right (hS_le (q + M)) (by positivity)
      · rw [show (0 : ℝ) = (q : ℝ) * 0 by ring]
        have hsh : Tendsto (fun M : ℕ ↦ ((q + M + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp
            (((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat q)).congr
              fun M ↦ by dsimp only [Function.comp_apply]; omega)
        exact Tendsto.const_mul (q : ℝ) ((tendsto_rpow_neg_atTop (by linarith)).comp hsh)
    have h1 : HasSum (fun k : ℕ ↦ LSeries.term (χ ·) z (k + 1))
        (LSeries (χ ·) z - ∑ i ∈ Finset.range 1, LSeries.term (χ ·) z i) :=
      (hasSum_nat_add_iff' 1).mpr (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).hasSum
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h1
    have hterm : ∀ k : ℕ, LSeries.term (χ ·) z (k + 1) =
        χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z) := fun k ↦ by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]
    have hlhs_base := (h1.congr_fun fun k ↦ (hterm k).symm).tendsto_sum_nat
    have hlhs : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (q + M),
        χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 (LSeries (χ ·) z)) :=
      (hlhs_base.comp (tendsto_add_atTop_nat q)).congr
        fun M ↦ by dsimp only [Function.comp_apply]; rw [add_comm]
    have hrhs : Tendsto (fun M : ℕ ↦ head z + (∑ j ∈ Finset.range M, F j z) +
        S (q + M) * ((q + M + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 (head z + ∑' j : ℕ, F j z)) := by
      simpa using (tendsto_const_nhds.add hF_sum.hasSum.tendsto_sum_nat).add hrem_zero
    exact tendsto_nhds_unique hlhs (hrhs.congr fun M ↦ (htele M).symm)
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, mem_ball_zero_iff.mpr (by
    dsimp only [R_u]
    linarith [norm_nonneg w, show ‖(2 : ℂ)‖ = 2 by norm_num])⟩
  have hwU : w ∈ U := ⟨show (1 / 8 : ℝ) < w.re by linarith, mem_ball_zero_iff.mpr (by
    dsimp only [R_u]
    linarith)⟩
  have heq_w : χ.LFunction w = head w + ∑' j : ℕ, F j w :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open)
      (hG_diff.analyticOnNhd hU_open) hU_pre h2U
      (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (2 : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re} by simp)] with z hz
        exact heq_gt1 z hz) hwU
  have hqr_le2 : (q : ℝ) ^ r ≤ 2 := by
    have hfrac : Real.log (q : ℝ) * r ≤ 1 / 2 := by
      dsimp only [r]
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) two_pos]
      dsimp only [L]
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at hneg
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hmul
      linarith
    rw [Real.rpow_def_of_pos hq_pos]
    exact (Real.exp_le_exp.mpr hfrac).trans hexp_half
  have hhead_le : ‖head w‖ ≤ 2 * L := by
    dsimp only [head]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ k ∈ Finset.range q,
        ‖χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk1_leq : ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk1_pos, neg_re]
      calc ‖χ (k + 1 : ℕ)‖ * ((k + 1 : ℕ) : ℝ) ^ (-w.re)
          ≤ 1 * ((k + 1 : ℕ) : ℝ) ^ (-w.re) :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hk1_pos.le _)
        _ = ((k + 1 : ℕ) : ℝ) ^ (-w.re) := one_mul _
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ (r - 1) :=
            Real.rpow_le_rpow_of_exponent_le hk1_ge1 (by linarith)
        _ = ((k + 1 : ℕ) : ℝ) ^ r * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_sub hk1_pos, Real.rpow_one, mul_one_div]
        _ ≤ (q : ℝ) ^ r * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk1_pos.le hk1_leq hr_pos.le)
              (by positivity)
        _ ≤ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hqr_le2 (by positivity)
    calc ∑ k ∈ Finset.range q, ‖χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-w)‖
        ≤ ∑ k ∈ Finset.range q, 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hpt
      _ = 2 * ∑ k ∈ Finset.range q, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * L := mul_le_mul_of_nonneg_left (harmonic_range_le_one_add_log (by omega))
          zero_le_two
  have htail_le : ‖∑' j : ℕ, F j w‖ ≤ 6 := by
    obtain ⟨hsum_w, htsum_le⟩ := tsum_rpow_tail_le (α := w.re) (by linarith) (by omega : 1 ≤ q)
    have hdom := hsum_w.mul_left ((q : ℝ) * ‖w‖)
    have hpt : ∀ j : ℕ, ‖F j w‖ ≤ (q : ℝ) * ‖w‖ * ((q + j + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
      fun j ↦ hF_term_le j (by linarith)
    have htsum_norm : ‖∑' j : ℕ, F j w‖ ≤ (q : ℝ) * ‖w‖ * ((q : ℝ) ^ (-w.re) / w.re) := by
      calc ‖∑' j : ℕ, F j w‖
          ≤ ∑' j : ℕ, ‖F j w‖ :=
            norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt)
        _ ≤ ∑' j : ℕ, (q : ℝ) * ‖w‖ * ((q + j + 1 : ℕ) : ℝ) ^ (-w.re - 1) :=
            (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt).tsum_le_tsum hpt hdom
        _ = (q : ℝ) * ‖w‖ * ∑' j : ℕ, ((q + j + 1 : ℕ) : ℝ) ^ (-w.re - 1) := tsum_mul_left
        _ ≤ (q : ℝ) * ‖w‖ * ((q : ℝ) ^ (-w.re) / w.re) :=
            mul_le_mul_of_nonneg_left htsum_le (by positivity)
    have hpow_comb : (q : ℝ) * (q : ℝ) ^ (-w.re) = (q : ℝ) ^ (1 - w.re) := by
      rw [Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_neg hq_pos.le, div_eq_mul_inv]
    have hratio_le : ‖w‖ / w.re ≤ 3 := by
      rw [div_le_iff₀ (by linarith : 0 < w.re)]
      linarith
    have hqpow_le : (q : ℝ) ^ (1 - w.re) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)).trans hqr_le2
    calc ‖∑' j : ℕ, F j w‖
        ≤ (q : ℝ) * ‖w‖ * ((q : ℝ) ^ (-w.re) / w.re) := htsum_norm
      _ = (‖w‖ / w.re) * ((q : ℝ) * (q : ℝ) ^ (-w.re)) := by ring
      _ = (‖w‖ / w.re) * (q : ℝ) ^ (1 - w.re) := by rw [hpow_comb]
      _ ≤ 3 * 2 := mul_le_mul hratio_le hqpow_le (Real.rpow_nonneg hq_pos.le _) (by norm_num)
      _ = 6 := by norm_num
  rw [heq_w]
  calc ‖head w + ∑' j : ℕ, F j w‖ ≤ ‖head w‖ + ‖∑' j : ℕ, F j w‖ := norm_add_le _ _
    _ ≤ 2 * L + 6 := add_le_add hhead_le htail_le
    _ ≤ 8 * L := by dsimp only [L]; linarith

/-- Explicit Polya–Abel upper bound at `s = 1`: for every `q ≥ 2` and non-principal
`χ : DirichletCharacter ℂ q`, `‖χ.LFunction 1‖ ≤ 8 * (1 + Real.log q)`. -/
theorem norm_LFunction_one_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ 8 * (1 + Real.log (q : ℝ)) := by
  have hr_nn : 0 ≤ (2 * (1 + Real.log (q : ℝ)))⁻¹ := by
    have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    exact inv_nonneg.mpr (by linarith)
  exact norm_LFunction_le_of_dist_one_le hq hχ (mem_closedBall_self hr_nn)

/-- **Explicit Polya–Cauchy Derivative Bound at `s = 1`**: for every modulus `q ≥ 2` and
non-principal Dirichlet character `χ : DirichletCharacter ℂ q`,
`‖deriv χ.LFunction 1‖ ≤ 16 * (1 + Real.log q) ^ 2`. -/
theorem norm_deriv_LFunction_one_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖deriv χ.LFunction 1‖ ≤ 16 * (1 + Real.log (q : ℝ)) ^ 2 := by
  set L : ℝ := 1 + Real.log (q : ℝ)
  have hL_pos : 0 < L := by
    have hnn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  set r : ℝ := (2 * L)⁻¹
  have hr_pos : 0 < r := by positivity
  have hcb := cauchy_deriv_bound_on_disk hr_pos
    ((χ.differentiable_LFunction hχ).differentiableOn)
    (fun w hw ↦ norm_LFunction_le_of_dist_one_le hq hχ (sphere_subset_closedBall hw))
  have hrhs : (8 * L) / r = 16 * L ^ 2 := by
    dsimp only [r]
    field_simp [hL_pos.ne']
    ring
  rwa [hrhs] at hcb

end PolyaCauchyBounds

/-! ### Section 3: Explicit Siegel-Free Logarithmic-Derivative Bounds & Zero-Free Refinements -/

section SiegelFreeLogDerivBounds

/-- Explicit Siegel-free logarithmic-derivative envelope `24 * √D * (1 + log D) ^ 2` for a
quadratic fundamental discriminant of magnitude `D`. -/
@[expose]
def effectiveQuadLogDerivBound (D : ℕ) : ℝ :=
  24 * Real.sqrt (D : ℝ) * (1 + Real.log (D : ℝ)) ^ 2

/-- Definitional unfolding of `effectiveQuadLogDerivBound`. -/
theorem effectiveQuadLogDerivBound_def (D : ℕ) :
    effectiveQuadLogDerivBound D = 24 * Real.sqrt (D : ℝ) * (1 + Real.log (D : ℝ)) ^ 2 :=
  rfl

/-- Nonnegativity of `effectiveQuadLogDerivBound D` for all `D : ℕ`. -/
theorem effectiveQuadLogDerivBound_nonneg (D : ℕ) : 0 ≤ effectiveQuadLogDerivBound D := by
  rw [effectiveQuadLogDerivBound_def]
  positivity

/-- Strict positivity of `effectiveQuadLogDerivBound D` for all `1 ≤ D`. -/
theorem effectiveQuadLogDerivBound_pos {D : ℕ} (hD : 1 ≤ D) :
    0 < effectiveQuadLogDerivBound D := by
  rw [effectiveQuadLogDerivBound_def]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD_pos)) (sq_pos_of_pos (by linarith))

/-- Monotonicity of `effectiveQuadLogDerivBound` on `1 ≤ D₁ ≤ D₂`. -/
theorem effectiveQuadLogDerivBound_mono {D₁ D₂ : ℕ} (h1 : 1 ≤ D₁) (h12 : D₁ ≤ D₂) :
    effectiveQuadLogDerivBound D₁ ≤ effectiveQuadLogDerivBound D₂ := by
  rw [effectiveQuadLogDerivBound_def, effectiveQuadLogDerivBound_def]
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := Nat.cast_pos.mpr h1
  have h12_r : (D₁ : ℝ) ≤ (D₂ : ℝ) := Nat.cast_le.mpr h12
  have hsqrt : Real.sqrt (D₁ : ℝ) ≤ Real.sqrt (D₂ : ℝ) := Real.sqrt_le_sqrt h12_r
  have hlog1_nn : 0 ≤ 1 + Real.log (D₁ : ℝ) := by
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr h1)]
  have hlog : 1 + Real.log (D₁ : ℝ) ≤ 1 + Real.log (D₂ : ℝ) := by
    linarith [Real.log_le_log hD1_pos h12_r]
  have hsq : (1 + Real.log (D₁ : ℝ)) ^ 2 ≤ (1 + Real.log (D₂ : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog1_nn hlog 2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hsq (sq_nonneg _) (by positivity)

/-- **Unconditional Effective Siegel-Free Logarithmic-Derivative Bound for All Fundamental
Discriminants**: for every fundamental discriminant `D : ℤ` with `D ≠ 1`,
`‖logDeriv χ_D.LFunction 1‖ ≤ (8 / log φ) * √|D| * (1 + log |D|) ^ 2`
and `≤ 24 * √|D| * (1 + log |D|) ^ 2`. -/
theorem norm_logDeriv_fundamentalDiscr_one_le {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hD1 : D ≠ 1) :
    let _ : NeZero D.natAbs := hD.neZero_natAbs
    ‖logDeriv (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1‖ ≤
        (8 / Real.log Real.goldenRatio) * Real.sqrt (D.natAbs : ℝ) *
          (1 + Real.log (D.natAbs : ℝ)) ^ 2 ∧
      ‖logDeriv (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1‖ ≤
        effectiveQuadLogDerivBound D.natAbs := by
  have _ : NeZero D.natAbs := hD.neZero_natAbs
  have hq2 : 2 ≤ D.natAbs := by
    have hne0 : D ≠ 0 := hD.ne_zero
    by_contra hlt
    have h1 : D = -1 := by omega
    rw [h1] at hD
    exact not_isFundamentalDiscr_neg_one hD
  set χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD
  have hχ : χ ≠ 1 := by
    rw [ne_eq, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff]
    exact hD1
  have hnum : ‖deriv χ.LFunction 1‖ ≤ 16 * (1 + Real.log (D.natAbs : ℝ)) ^ 2 :=
    norm_deriv_LFunction_one_le hq2 hχ
  have hden_re :=
    TauCeti.Multiquadratic.two_mul_log_goldenRatio_div_sqrt_le_LFunction_one_re hD hD1
  have habs_eq : |(D : ℝ)| = (D.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_eq] at hden_re
  have hlogphi_pos : 0 < Real.log Real.goldenRatio := by
    linarith [one_third_le_log_goldenRatio]
  have hD_pos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < D.natAbs)
  have hsqrt_pos : 0 < Real.sqrt (D.natAbs : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hden_pos : 0 < 2 * Real.log Real.goldenRatio / Real.sqrt (D.natAbs : ℝ) := by positivity
  have hden : 2 * Real.log Real.goldenRatio / Real.sqrt (D.natAbs : ℝ) ≤ ‖χ.LFunction 1‖ :=
    hden_re.trans (Complex.re_le_norm _)
  have h1 : ‖logDeriv χ.LFunction 1‖ ≤
      (8 / Real.log Real.goldenRatio) * Real.sqrt (D.natAbs : ℝ) *
        (1 + Real.log (D.natAbs : ℝ)) ^ 2 := by
    rw [logDeriv_apply, norm_div]
    calc ‖deriv χ.LFunction 1‖ / ‖χ.LFunction 1‖
        ≤ (16 * (1 + Real.log (D.natAbs : ℝ)) ^ 2) /
            (2 * Real.log Real.goldenRatio / Real.sqrt (D.natAbs : ℝ)) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = (8 / Real.log Real.goldenRatio) * Real.sqrt (D.natAbs : ℝ) *
            (1 + Real.log (D.natAbs : ℝ)) ^ 2 := by
          field_simp [hlogphi_pos.ne', hsqrt_pos.ne']
          ring
  have h8_le : 8 / Real.log Real.goldenRatio ≤ 24 := by
    rw [div_le_iff₀ hlogphi_pos]
    linarith [one_third_le_log_goldenRatio]
  refine ⟨h1, h1.trans ?_⟩
  rw [effectiveQuadLogDerivBound_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h8_le hsqrt_pos.le) (sq_nonneg _)

/-- **Explicit Siegel-Free Logarithmic-Derivative Bound for Real Quadratic Characters**: for every
positive fundamental discriminant `D ≥ 2`, `|(logDeriv (realQuadChar D hD).LFunction 1).re|` and
`‖logDeriv (realQuadChar D hD).LFunction 1‖` are bounded unconditionally by
`24 * √D * (1 + log D) ^ 2`. -/
theorem norm_logDeriv_realQuadChar_one_le {D : ℕ} (hD : Int.IsFundamentalDiscr (D : ℤ))
    (hD2 : 2 ≤ D) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    ‖logDeriv (realQuadChar D hD).LFunction 1‖ ≤ effectiveQuadLogDerivBound D ∧
      |(logDeriv (realQuadChar D hD).LFunction 1).re| ≤ effectiveQuadLogDerivBound D := by
  intro _
  have _ : NeZero (D : ℤ).natAbs := hD.neZero_natAbs
  have hfun : (realQuadChar D hD).LFunction =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (D : ℤ) hD).LFunction :=
    funext fun s ↦ realQuadChar_LFunction_eq D hD s
  have hbound :
      ‖logDeriv (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (D : ℤ) hD).LFunction
          1‖ ≤ effectiveQuadLogDerivBound D := by
    simpa [Int.natAbs_natCast] using
      (norm_logDeriv_fundamentalDiscr_one_le hD (by omega : (D : ℤ) ≠ 1)).2
  rw [hfun]
  exact ⟨hbound, (Complex.abs_re_le_norm _).trans hbound⟩

/-- **Explicit Siegel-Free Logarithmic-Derivative Bound for Imaginary Quadratic Characters**: for
every negative fundamental discriminant `-D < 0`, `‖logDeriv (quadChar D hD).LFunction 1‖` and
`|(logDeriv (quadChar D hD).LFunction 1).re|` are bounded unconditionally by
`24 * √D * (1 + log D) ^ 2`. -/
theorem norm_logDeriv_quadChar_one_le {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    ‖logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1‖ ≤
        effectiveQuadLogDerivBound D ∧
      |(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re| ≤
        effectiveQuadLogDerivBound D := by
  intro _
  have _ : NeZero (-(D : ℤ)).natAbs := hD.neZero_natAbs
  have hfun : (_root_.UnitaryShimura.quadChar D hD).LFunction =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD).LFunction := by
    funext s
    rw [_root_.UnitaryShimura.quadChar_def]
    exact lfunction_changeLevel_eq (by simp : (-(D : ℤ)).natAbs = D) _ s
  have hDne1 : -(D : ℤ) ≠ 1 := by omega
  have hbound :
      ‖logDeriv (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (-(D : ℤ)) hD).LFunction
          1‖ ≤ effectiveQuadLogDerivBound D := by
    simpa using (norm_logDeriv_fundamentalDiscr_one_le hD hDne1).2
  rw [hfun]
  exact ⟨hbound, (Complex.abs_re_le_norm _).trans hbound⟩

/-- **Siegel-Free Zero-Free-Disk Refinement (Landau–Borel–Carathéodory)**: if the real quadratic
`L`-function `L(s, realQuadChar D hD)` admits a zero-free logarithmic disk certificate
`IsZeroFreeLogDisk _ (1 + 2 * δ) (4 * δ) (M_scale * (1 + log D))` with
`δ = (c * (1 + log D))⁻¹`, then `‖logDeriv (realQuadChar D hD).LFunction 1‖` satisfies the optimal
polylogarithmic bound `6 * c * M_scale * (1 + log D) ^ 2`. -/
theorem norm_logDeriv_realQuadChar_of_zeroFreeDisk {D : ℕ}
    (hD : Int.IsFundamentalDiscr (D : ℤ)) (hD2 : 2 ≤ D) {c M_scale : ℝ}
    (hc : 0 < c)
    (hdisk :
      let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
      let L : ℝ := 1 + Real.log (D : ℝ)
      let δ : ℝ := (c * L)⁻¹
      IsZeroFreeLogDisk (realQuadChar D hD).LFunction (1 + (2 * δ : ℝ)) (4 * δ) (M_scale * L)) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    ‖logDeriv (realQuadChar D hD).LFunction 1‖ ≤
      6 * c * M_scale * (1 + Real.log (D : ℝ)) ^ 2 := by
  intro _
  set L : ℝ := 1 + Real.log (D : ℝ)
  have hL_pos : 0 < L := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D) : (1 : ℝ) ≤ D)]
  set δ : ℝ := (c * L)⁻¹
  set c₀ : ℂ := 1 + (2 * δ : ℝ)
  have hsub : (1 : ℂ) - c₀ = -(2 * δ : ℝ) := by
    dsimp only [c₀]
    ring
  have h1_mem : (1 : ℂ) ∈ closedBall c₀ ((4 * δ) / 2) := by
    rw [mem_closedBall, dist_eq_norm, hsub, norm_neg, Complex.norm_of_nonneg (by positivity)]
    linarith
  have hb := norm_logDeriv_of_zeroFreeDisk hdisk 1 h1_mem
  have hcalc : 24 * (M_scale * L) / (4 * δ) = 6 * c * M_scale * L ^ 2 := by
    dsimp only [δ]
    field_simp [hc.ne', hL_pos.ne']
    ring
  rwa [hcalc] at hb

/-- **Imprimitive Real Quadratic Level-Raise Bound**: raising `realQuadChar D hD` (`D ≥ 2`) to any
multiple `cond` (`D ∣ cond`) shifts `logDeriv` at `s = 1` by `eulerFactorShift`, yielding the
explicit bound `effectiveQuadLogDerivBound D + Real.log (natRadical cond)`. -/
theorem norm_logDeriv_changeLevel_realQuadChar_one_le {D cond : ℕ} [NeZero cond]
    (hD : Int.IsFundamentalDiscr (D : ℤ)) (hD2 : 2 ≤ D) (hdvd : D ∣ cond) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    ‖logDeriv (DirichletCharacter.changeLevel hdvd (realQuadChar D hD)).LFunction 1‖ ≤
      effectiveQuadLogDerivBound D + Real.log (natRadical cond : ℝ) := by
  intro _
  rw [logDeriv_changeLevel_one hdvd (realQuadChar_ne_one hD hD2)]
  calc ‖logDeriv (realQuadChar D hD).LFunction 1 + eulerFactorShift (realQuadChar D hD) cond‖
      ≤ ‖logDeriv (realQuadChar D hD).LFunction 1‖ +
          ‖eulerFactorShift (realQuadChar D hD) cond‖ := norm_add_le _ _
    _ ≤ effectiveQuadLogDerivBound D + Real.log (natRadical cond : ℝ) :=
        add_le_add (norm_logDeriv_realQuadChar_one_le hD hD2).1
          (norm_eulerShift_le_log_rad (realQuadChar D hD) cond)

/-- Domination of `realQuadChar D hD` by `QuadraticPrimeSplit.quadLogDerivScale N_lvl` whenever
`D ≥ 2` divides `4 * natRadical (2 * N_lvl)` (in particular whenever `D ∣ N_lvl`). -/
theorem realQuadChar_le_quadLogDerivScale_of_dvd {D N_lvl : ℕ}
    (hD : Int.IsFundamentalDiscr (D : ℤ)) (hD2 : 2 ≤ D)
    (hdvd : D ∣ 4 * natRadical (2 * N_lvl)) :
    let _ : NeZero D := neZero_of_isFundamentalDiscr_pos hD
    |(logDeriv (realQuadChar D hD).LFunction 1).re| ≤ quadLogDerivScale N_lvl := by
  intro _
  exact abs_re_logDeriv_le_quadLogDerivScale hD2 hdvd
    (realQuadChar_isPrimitive D hD) (realQuadChar_sq_eq_one D hD)

/-- **Abelian CM Field Hasse–Kronecker Conductor & Log-Derivative Bridge**: combining
`KroneckerConductor.conductor_dvd_discr_and_wild_radical` with
`AbelianLogDeriv.exists_isBoundedCondLogDeriv_of_hasse_dvd`, there exists an absolute constant
`C_char ≥ 1` such that for every abelian number field `L / ℚ` of even degree `2 * d` (`1 ≤ d`)
containing an embedded subfield `ιK : K →ₐ[ℚ] L` with subgroup `H_sub ≤ cmInflatedSubgroup ιK`
satisfying `d ∣ descendedCmDegree ιK H_sub` (in particular `d = descendedCmDegree ιK H_sub`), the
least cyclotomic conductor `cond = Ideal.absNorm (abelianConductor ℚ L).finitePart` satisfies
`IsBoundedCondLogDeriv C_char cond N_lvl (descendedCmDegree ιK H_sub)` for every multiple `N_lvl`
of `|discr L|`. -/
theorem abelian_hasse_conductor_logDeriv_bound :
    ∃ C_char : ℝ, 1 ≤ C_char ∧
      ∀ (K L : Type) [Field K] [Field L] [NumberField L] [Algebra ℚ K] [IsAbelianGalois ℚ L]
        (ιK : K →ₐ[ℚ] L) {H_sub : Subgroup (L ≃ₐ[ℚ] L)}
        (_hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
        {d : ℕ} (_hd : 1 ≤ d) (_hrank : 2 * d = Module.finrank ℚ L)
        (_hd_dvd : d ∣ descendedCmDegree ιK H_sub)
        {N_lvl : ℕ} (_hN_lvl : 1 ≤ N_lvl) (_hdisc_dvd : (NumberField.discr L).natAbs ∣ N_lvl),
        let cond : ℕ := Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart
        ∃ (_ : NeZero cond),
          3 ≤ cond ∧
          cond ∣ N_lvl ∧
          IsBoundedCondLogDeriv C_char cond N_lvl (descendedCmDegree ιK H_sub) := by
  obtain ⟨C_char, hC1, hbound⟩ := exists_isBoundedCondLogDeriv_of_hasse_dvd.{0}
  refine ⟨C_char, hC1, fun K L _ _ _ _ _ ιK {H_sub} hH_sub {d} hd hrank hd_dvd {N_lvl}
      hN_lvl hdisc_dvd ↦ ?_⟩
  set cond : ℕ := Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L).finitePart
  obtain ⟨h3, hcond_discr, hcond_wild_d⟩ := conductor_dvd_discr_and_wild_radical L hd hrank
  have _instNZ : NeZero cond := ⟨by omega⟩
  have hcond_wild :
      cond ∣ 8 * descendedCmDegree ιK H_sub * natRadical (2 * (NumberField.discr L).natAbs) := by
    have hmul : 8 * d * natRadical (2 * (NumberField.discr L).natAbs) ∣
        8 * descendedCmDegree ιK H_sub * natRadical (2 * (NumberField.discr L).natAbs) :=
      Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 8 hd_dvd) _
    exact hcond_wild_d.trans hmul
  exact ⟨_instNZ, h3, hcond_discr.trans hdisc_dvd,
    hbound ιK hH_sub h3 hcond_discr hcond_wild hN_lvl hdisc_dvd⟩

end SiegelFreeLogDerivBounds

/-! ### Section 4: Connection to Chowla–Selberg Periods and Biquadratic CM Towers -/

section ChowlaSelbergPeriodBounds

/-- Exact identity relating the discrepancy between `chowlaSelbergLogPeriod D hD` and the
archimedean period term `γ + log(2π / √D)` to `|(logDeriv (quadChar D hD).LFunction 1).re|`. -/
theorem abs_chowlaSelbergLogPeriod_sub_arch_eq (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    |chowlaSelbergLogPeriod D hD -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ)))| =
      |(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re| := by
  intro _
  rw [chowlaSelbergLogPeriod_def]
  have hsub : Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ)) -
      (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re -
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ))) =
      -((logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re) := by ring
  rw [hsub, abs_neg]

/-- **Effective Siegel-Free Chowla–Selberg Period Envelope**: for every negative fundamental
discriminant `-D < 0`, `chowlaSelbergLogPeriod D hD` deviates from `γ + log(2π / √D)` by at most
`24 * √D * (1 + log D) ^ 2`, giving explicit unconditional two-sided bounds on the Chowla–Selberg
logarithmic CM period. -/
theorem chowlaSelbergLogPeriod_effective_bounds (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    |chowlaSelbergLogPeriod D hD -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ)))| ≤
        effectiveQuadLogDerivBound D ∧
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ)) -
          effectiveQuadLogDerivBound D ≤ chowlaSelbergLogPeriod D hD ∧
        chowlaSelbergLogPeriod D hD ≤
          Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ)) +
            effectiveQuadLogDerivBound D) := by
  have h1 : |chowlaSelbergLogPeriod D hD -
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D : ℝ)))| ≤
      effectiveQuadLogDerivBound D := by
    rw [abs_chowlaSelbergLogPeriod_sub_arch_eq D hD]
    exact (norm_logDeriv_quadChar_one_le hD).2
  have h2 := abs_le.mp h1
  exact ⟨h1, by linarith, by linarith⟩

/-- For coprime fundamental discriminants `-D₁ < 0` and `D₂ > 0`, their product `-(D₁ * D₂)` is
again a negative fundamental discriminant (matching the second imaginary quadratic subfield
`ℚ(√(-D₁D₂))` of the biquadratic CM extension `ℚ(√(-D₁), √D₂)` over `ℚ(√D₂)`). -/
theorem isFundamentalDiscr_neg_mul_of_coprime {D₁ D₂ : ℕ}
    (hD₁ : Int.IsFundamentalDiscr (-(D₁ : ℤ))) (hD₂ : Int.IsFundamentalDiscr (D₂ : ℤ))
    (hcop : Nat.Coprime D₁ D₂) :
    Int.IsFundamentalDiscr (-((D₁ * D₂ : ℕ) : ℤ)) := by
  have h1 := Int.isFundamentalDiscr_def.mp hD₁
  have h2 := Int.isFundamentalDiscr_def.mp hD₂
  rw [Int.isFundamentalDiscr_def]
  have hmul_eq : -((D₁ * D₂ : ℕ) : ℤ) = (-(D₁ : ℤ)) * (D₂ : ℤ) := by push_cast; ring
  have hcop_int : IsCoprime (-(D₁ : ℤ)) (D₂ : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).neg_left
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul_eq, Int.mul_emod]
    rcases h1.1 with hm1 | hm1 <;> rcases h2.1 with hm2 | hm2 <;> simp [hm1, hm2]
  · intro x hx
    rw [hmul_eq] at hx
    rcases h1.1 with hm1 | hm1
    · have h2odd : (D₂ : ℤ) % 4 = 1 := by
        rcases h2.1 with hm2 | hm2
        · exfalso
          have h2g : 2 ∣ Nat.gcd D₁ D₂ := Nat.dvd_gcd (by omega) (by omega)
          rw [hcop.gcd_eq_one] at h2g
          omega
        · exact hm2
      obtain ⟨x₁, hx₁⟩ : (4 : ℤ) ∣ -(D₁ : ℤ) := Int.dvd_of_emod_eq_zero hm1
      have hbad := h1.2.1 x₁ hx₁
      have hx_eq : x = x₁ * (D₂ : ℤ) := by rw [hx₁] at hx; linarith
      have hmodx : x % 4 = x₁ % 4 := by
        rw [hx_eq, Int.mul_emod, h2odd, mul_one, Int.emod_emod]
      exact ⟨fun h4x ↦ hbad.1 (Int.dvd_of_emod_eq_zero (by omega)), by omega⟩
    · rcases h2.1 with hm2 | hm2
      · obtain ⟨x₂, hx₂⟩ : (4 : ℤ) ∣ (D₂ : ℤ) := Int.dvd_of_emod_eq_zero hm2
        have hbad := h2.2.1 x₂ hx₂
        have hx_eq : x = (-(D₁ : ℤ)) * x₂ := by rw [hx₂] at hx; linarith
        have hmodx : x % 4 = x₂ % 4 := by
          rw [hx_eq, Int.mul_emod, hm1, one_mul, Int.emod_emod]
        exact ⟨fun h4x ↦ hbad.1 (Int.dvd_of_emod_eq_zero (by omega)), by omega⟩
      · exfalso
        have hmod : ((-(D₁ : ℤ)) * (D₂ : ℤ)) % 4 = 1 := by
          rw [Int.mul_emod, hm1, hm2]
          norm_num
        omega
  · intro p hp hodd hp2
    rw [hmul_eq] at hp2
    have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_mul : (p : ℤ) ∣ (-(D₁ : ℤ)) * (D₂ : ℤ) :=
      dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hp2
    rcases hprime_int.dvd_or_dvd hdvd_mul with hp1 | hp2'
    · have hcop_p : IsCoprime ((p : ℤ) ^ 2) (D₂ : ℤ) :=
        IsCoprime.pow_left <|
          hprime_int.irreducible.coprime_iff_not_dvd.mpr fun hpd2 ↦
            hprime_int.not_isUnit (hcop_int.isUnit_of_dvd' hp1 hpd2)
      exact h1.2.2 p hp hodd (hcop_p.dvd_of_dvd_mul_right hp2)
    · have hcop_p : IsCoprime ((p : ℤ) ^ 2) (-(D₁ : ℤ)) :=
        IsCoprime.pow_left <|
          hprime_int.irreducible.coprime_iff_not_dvd.mpr fun hpd1 ↦
            hprime_int.not_isUnit (hcop_int.isUnit_of_dvd' hpd1 hp2')
      exact h2.2.2 p hp hodd (hcop_p.dvd_of_dvd_mul_left hp2)

/-- **Biquadratic CM Tower Chowla–Selberg Coupling**: for any coprime negative fundamental
discriminant `-D₁ < 0` and positive real-quadratic fundamental discriminant `D₂ > 0` (matching the
biquadratic CM extension `ℚ(√(-D₁), √D₂)` over `ℚ(√D₂)`, whose relative quadratic character splits
into the two odd quadratic Dirichlet characters `χ_{-D₁}` and `χ_{-D₁D₂}`), both the coupled period
`chowlaSelbergLogPeriod D₁ hD₁ - Re (L'/L)(1, χ_{-D₁D₂})` and the symmetric Chowla–Selberg period
sum `chowlaSelbergLogPeriod D₁ hD₁ + chowlaSelbergLogPeriod (D₁ * D₂) hD₁₂` stay within
`effectiveQuadLogDerivBound D₁ + effectiveQuadLogDerivBound (D₁ * D₂)` of their archimedean main
terms. -/
theorem biquadratic_chowlaSelberg_realQuad_bound {D₁ D₂ : ℕ}
    (hD₁ : Int.IsFundamentalDiscr (-(D₁ : ℤ))) (hD₂ : Int.IsFundamentalDiscr (D₂ : ℤ))
    (hcop : Nat.Coprime D₁ D₂) :
    let hD₁₂ : Int.IsFundamentalDiscr (-((D₁ * D₂ : ℕ) : ℤ)) :=
      isFundamentalDiscr_neg_mul_of_coprime hD₁ hD₂ hcop
    let _ : NeZero (D₁ * D₂) := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD₁₂
    |(chowlaSelbergLogPeriod D₁ hD₁ -
          (logDeriv (_root_.UnitaryShimura.quadChar (D₁ * D₂) hD₁₂).LFunction 1).re) -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D₁ : ℝ)))| ≤
      effectiveQuadLogDerivBound D₁ + effectiveQuadLogDerivBound (D₁ * D₂) ∧
    |(chowlaSelbergLogPeriod D₁ hD₁ + chowlaSelbergLogPeriod (D₁ * D₂) hD₁₂) -
        (2 * Real.eulerMascheroniConstant +
          Real.log (2 * Real.pi / Real.sqrt (D₁ : ℝ)) +
          Real.log (2 * Real.pi / Real.sqrt ((D₁ * D₂ : ℕ) : ℝ)))| ≤
      effectiveQuadLogDerivBound D₁ + effectiveQuadLogDerivBound (D₁ * D₂) := by
  intro hD₁₂ _
  have h1 := (chowlaSelbergLogPeriod_effective_bounds D₁ hD₁).1
  have h2 := (norm_logDeriv_quadChar_one_le hD₁₂).2
  have h3 := (chowlaSelbergLogPeriod_effective_bounds (D₁ * D₂) hD₁₂).1
  have hsplit1 : (chowlaSelbergLogPeriod D₁ hD₁ -
        (logDeriv (_root_.UnitaryShimura.quadChar (D₁ * D₂) hD₁₂).LFunction 1).re) -
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D₁ : ℝ))) =
      (chowlaSelbergLogPeriod D₁ hD₁ -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D₁ : ℝ)))) +
      (-(logDeriv (_root_.UnitaryShimura.quadChar (D₁ * D₂) hD₁₂).LFunction 1).re) := by ring
  have hsplit2 : (chowlaSelbergLogPeriod D₁ hD₁ + chowlaSelbergLogPeriod (D₁ * D₂) hD₁₂) -
      (2 * Real.eulerMascheroniConstant +
        Real.log (2 * Real.pi / Real.sqrt (D₁ : ℝ)) +
        Real.log (2 * Real.pi / Real.sqrt ((D₁ * D₂ : ℕ) : ℝ))) =
      (chowlaSelbergLogPeriod D₁ hD₁ -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt (D₁ : ℝ)))) +
      (chowlaSelbergLogPeriod (D₁ * D₂) hD₁₂ -
        (Real.eulerMascheroniConstant +
          Real.log (2 * Real.pi / Real.sqrt ((D₁ * D₂ : ℕ) : ℝ)))) := by ring
  refine ⟨?_, ?_⟩
  · rw [hsplit1]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add h1 h2)
  · rw [hsplit2]
    exact (abs_add_le _ _).trans (add_le_add h1 h3)

/-- Exact cancellation of the transcendental factor `√D / (2π)` paired with the effective
Siegel-free bound on `log w + γ - chowlaSelbergLogPeriod D hD - log(w √D / (2π))` for any `w > 0`.
-/
theorem chowlaSelberg_siegel_cancel_effective_bound (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {w : ℝ} (hw : 0 < w) :
    |(Real.log (w * (Real.sqrt (D : ℝ) / (2 * Real.pi))) + chowlaSelbergLogPeriod D hD) -
        (Real.log w + Real.eulerMascheroniConstant)| ≤
      effectiveQuadLogDerivBound D := by
  have _ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rw [chowlaSelberg_siegel_log_cancel D hD hw]
  have hsub : Real.log w + Real.eulerMascheroniConstant -
      (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re -
      (Real.log w + Real.eulerMascheroniConstant) =
      -(logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re := by ring
  rw [hsub, abs_neg]
  exact (norm_logDeriv_quadChar_one_le hD).2

end ChowlaSelbergPeriodBounds

/-! ### Section 5: Closed `0`-Binder Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Closed `0`-binder witness for real quadratic fundamental discriminants `D = 5` and `D = 12`
(`ℚ(√5)` and the totally real subfield `ℚ(√3)` of `ℚ(ζ₁₂)`): verifies even parity, primitivity,
positivity of `L(1, χ_D)`, explicit Polya–Cauchy derivative bounds, and unconditional Siegel-free
logarithmic-derivative bounds. -/
private example :
    let h5 : Int.IsFundamentalDiscr (5 : ℤ) := isFundamentalDiscr_real_ground.1
    let h12 : Int.IsFundamentalDiscr (12 : ℤ) := isFundamentalDiscr_real_ground.2.2.1
    (realQuadChar 5 h5).Even ∧
      (realQuadChar 5 h5).IsPrimitive ∧
      2 / (3 * Real.sqrt 5) ≤ ((realQuadChar 5 h5).LFunction 1).re ∧
      ‖logDeriv (realQuadChar 5 h5).LFunction 1‖ ≤ effectiveQuadLogDerivBound 5 ∧
      ‖logDeriv (realQuadChar 12 h12).LFunction 1‖ ≤ effectiveQuadLogDerivBound 12 := by
  set h5 : Int.IsFundamentalDiscr (5 : ℤ) := isFundamentalDiscr_real_ground.1
  set h12 : Int.IsFundamentalDiscr (12 : ℤ) := isFundamentalDiscr_real_ground.2.2.1
  have hlow5 := two_thirds_div_sqrt_le_realQuadL h5 (by norm_num)
  exact ⟨realQuadChar_even 5 h5, realQuadChar_isPrimitive 5 h5,
    hlow5.1.trans hlow5.2,
    (norm_logDeriv_realQuadChar_one_le h5 (by norm_num)).1,
    (norm_logDeriv_realQuadChar_one_le h12 (by norm_num)).1⟩

/-- Closed `0`-binder biquadratic CM witness for `ℚ(√-3, √5) / ℚ(√5)` (`D₁ = 3`, `D₂ = 5`,
`D₁ * D₂ = 15`, odd characters `χ_{-3}` and `χ_{-15}`): verifies the coupled Chowla–Selberg
Siegel-free envelopes together with domination of `realQuadChar 12` by `quadLogDerivScale 12`. -/
private example :
    let h3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    let h5 : Int.IsFundamentalDiscr (5 : ℤ) := isFundamentalDiscr_real_ground.1
    let h12 : Int.IsFundamentalDiscr (12 : ℤ) := isFundamentalDiscr_real_ground.2.2.1
    let h15 : Int.IsFundamentalDiscr (-((3 * 5 : ℕ) : ℤ)) :=
      isFundamentalDiscr_neg_mul_of_coprime h3 h5 (by decide)
    let _ : NeZero (3 * 5) := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg h15
    |(chowlaSelbergLogPeriod 3 h3 -
          (logDeriv (_root_.UnitaryShimura.quadChar (3 * 5) h15).LFunction 1).re) -
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / Real.sqrt 3))| ≤
        effectiveQuadLogDerivBound 3 + effectiveQuadLogDerivBound 15 ∧
      |(chowlaSelbergLogPeriod 3 h3 + chowlaSelbergLogPeriod (3 * 5) h15) -
          (2 * Real.eulerMascheroniConstant +
            Real.log (2 * Real.pi / Real.sqrt 3) +
            Real.log (2 * Real.pi / Real.sqrt 15))| ≤
        effectiveQuadLogDerivBound 3 + effectiveQuadLogDerivBound 15 ∧
      |(logDeriv (realQuadChar 12 h12).LFunction 1).re| ≤ quadLogDerivScale 12 := by
  set h3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  set h5 : Int.IsFundamentalDiscr (5 : ℤ) := isFundamentalDiscr_real_ground.1
  set h12 : Int.IsFundamentalDiscr (12 : ℤ) := isFundamentalDiscr_real_ground.2.2.1
  have hbiq := biquadratic_chowlaSelberg_realQuad_bound h3 h5 (by decide)
  have hdvd12 : 12 ∣ 4 * natRadical (2 * 12) := by
    have h3_dvd : 3 ∣ natRadical (2 * 12) :=
      (prime_dvd_natRadical_iff Nat.prime_three (by norm_num)).mpr (by norm_num)
    exact Nat.mul_dvd_mul_left 4 h3_dvd
  exact ⟨by simpa using hbiq.1, by simpa using hbiq.2,
    realQuadChar_le_quadLogDerivScale_of_dvd h12 (by norm_num) hdvd12⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.QuadraticLogDeriv
