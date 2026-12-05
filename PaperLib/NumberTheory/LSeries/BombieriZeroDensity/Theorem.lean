/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LFunctions.InghamDichotomy
public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.InghamContour
import PaperLib.NumberTheory.LSeries.BombieriZeroDensity.Dichotomy
import PaperLib.NumberTheory.LSeries.DivisorPowerBounds
import PaperLib.NumberTheory.LSeries.HybridLargeSieve
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Bombieri's Large-Sieve Zero-Density Theorem

This module defines the full primitive family zero-density sum
`PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum`, proves its basic monotonicity and
boundary estimates, establishes the Class I large-values bound
`PaperLib.DirichletCharacter.exists_bombieri_classOne_le`, and combines them with
`PaperLib.DirichletCharacter.bombieri_zero_dichotomy` and
`PaperLib.DirichletCharacter.exists_bombieri_classTwo_le` to prove Bombieri's large-sieve
zero-density theorem (Bombieri 1965, Theorem 5), unconditionally under standard Lean axioms: for
every $\varepsilon > 0$, there exists $C > 0$ depending only on $\varepsilon$ such that for all
integers $Q \ge 1$, real $T \ge 1$, and real $1 / 2 \le \sigma \le 1$,
\[
  \sum_{1 \le q \le Q} \sum_{\substack{\chi \bmod q \\ \chi\;\mathrm{primitive}}}
    N(\sigma, T, \chi)
  \le C\,T\,(Q^2 + Q T)^{\frac{4(1 - \sigma)}{3 - 2\sigma}}\,(Q T)^{\varepsilon}.
\]

## Main definitions

- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum`: the full primitive family
  zero-density sum $\widetilde{N}^*(Q, \sigma, T)$.

## Main results

- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum_nonneg`,
  `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum_eq_zero_of_one_le`,
  `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum_zero`,
  `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum_mono_Q`,
  `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum_anti_sigma`,
  `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum_mono_T`: basic properties.
- `PaperLib.DirichletCharacter.exists_zeroDensityCount_modOne_le`,
  `PaperLib.DirichletCharacter.exists_primitiveFamilyZeroDensitySum_trivial_le`,
  `PaperLib.DirichletCharacter.exists_primitiveFamilyZeroDensitySum_edge_le`,
  `PaperLib.DirichletCharacter.exists_primitiveFamilyZeroDensitySum_small_le`: principal,
  trivial, near-`1 / 2`, and small-`M₀` bounds.
- `PaperLib.DirichletCharacter.exists_bombieri_classOne_le`: Class I cardinality bound.
- `PaperLib.DirichletCharacter.exists_primitiveFamilyZeroDensitySum_bombieri_le`: Bombieri's
  large-sieve zero-density theorem.

## References

- E. Bombieri, *On the large sieve*, Mathematika 12 (1965), 201–225,
  `doi:10.1112/s0025579300005313`.
- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics 74,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4757-5927-3`.
- H. L. Montgomery, *Topics in Multiplicative Number Theory*, Lecture Notes in Mathematics 227,
  Springer-Verlag, Berlin, 1971, `doi:10.1007/bfb0060851`.
-/

public section

open scoped BigOperators _root_.DirichletCharacter
open Complex Real Finset _root_.DirichletCharacter PaperLib

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Primitive family zero-density sum and basic properties -/

/-- The full primitive family zero-density sum
`∑_{1 ≤ q ≤ Q} ∑_{χ mod q}^* N(σ, T, χ)`, including the primitive character `1 mod 1`. -/
noncomputable def primitiveFamilyZeroDensitySum (Q : ℕ) (σ T : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).attach,
    ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
        (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1)),
      (@_root_.DirichletCharacter.zeroDensityCount q.1
        ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩ χ σ T : ℝ)

/-- Definitional expansion of `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum`. -/
theorem primitiveFamilyZeroDensitySum_def (Q : ℕ) (σ T : ℝ) :
    primitiveFamilyZeroDensitySum Q σ T =
      ∑ q ∈ (Finset.Icc 1 Q).attach,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1)),
          (@_root_.DirichletCharacter.zeroDensityCount q.1
            ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩ χ σ T : ℝ) := by
  rw [primitiveFamilyZeroDensitySum]

private noncomputable def modPrimitiveZeroDensitySum (q : ℕ) (σ T : ℝ) : ℝ :=
  if hq : 1 ≤ q then
    ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
        (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
      (@_root_.DirichletCharacter.zeroDensityCount q ⟨Nat.ne_of_gt hq⟩ χ σ T : ℝ)
  else 0

private lemma modPrimitiveZeroDensitySum_nonneg (q : ℕ) (σ T : ℝ) :
    0 ≤ modPrimitiveZeroDensitySum q σ T := by
  dsimp only [modPrimitiveZeroDensitySum]; split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · exact le_rfl

private lemma primitiveFamilyZeroDensitySum_eq_sum_Icc (Q : ℕ) (σ T : ℝ) :
    primitiveFamilyZeroDensitySum Q σ T =
      ∑ q ∈ Finset.Icc 1 Q, modPrimitiveZeroDensitySum q σ T := by
  rw [primitiveFamilyZeroDensitySum_def]
  have hcongr :
      ∑ q ∈ (Finset.Icc 1 Q).attach,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1)),
          (@_root_.DirichletCharacter.zeroDensityCount q.1
            ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩ χ σ T : ℝ) =
      ∑ q ∈ (Finset.Icc 1 Q).attach, modPrimitiveZeroDensitySum q.1 σ T := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [modPrimitiveZeroDensitySum, (mem_Icc.mp q.2).1, ↓reduceDIte]
  rw [hcongr]
  exact Finset.sum_attach (Finset.Icc 1 Q) (fun q ↦ modPrimitiveZeroDensitySum q σ T)

/-- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum` is nonnegative. -/
theorem primitiveFamilyZeroDensitySum_nonneg (Q : ℕ) (σ T : ℝ) :
    0 ≤ primitiveFamilyZeroDensitySum Q σ T := by
  rw [primitiveFamilyZeroDensitySum_eq_sum_Icc]
  exact Finset.sum_nonneg fun q _ ↦ modPrimitiveZeroDensitySum_nonneg q σ T

/-- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum` vanishes when `σ ≥ 1`. -/
theorem primitiveFamilyZeroDensitySum_eq_zero_of_one_le (Q : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    primitiveFamilyZeroDensitySum Q σ T = 0 := by
  rw [primitiveFamilyZeroDensitySum_def]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun χ _ ↦ ?_
  have : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  simp [zeroDensityCount_eq_zero_of_one_le χ hσ T]

/-- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum` vanishes when `Q = 0`. -/
@[simp]
theorem primitiveFamilyZeroDensitySum_zero (σ T : ℝ) :
    primitiveFamilyZeroDensitySum 0 σ T = 0 := by
  rw [primitiveFamilyZeroDensitySum_eq_sum_Icc]; simp

/-- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum` is monotone in `Q`. -/
theorem primitiveFamilyZeroDensitySum_mono_Q {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) (σ T : ℝ) :
    primitiveFamilyZeroDensitySum Q₁ σ T ≤ primitiveFamilyZeroDensitySum Q₂ σ T := by
  rw [primitiveFamilyZeroDensitySum_eq_sum_Icc, primitiveFamilyZeroDensitySum_eq_sum_Icc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ)
    fun q _ _ ↦ modPrimitiveZeroDensitySum_nonneg q σ T

/-- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum` is antitone in `σ`. -/
theorem primitiveFamilyZeroDensitySum_anti_sigma (Q : ℕ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (T : ℝ) :
    primitiveFamilyZeroDensitySum Q σ₂ T ≤ primitiveFamilyZeroDensitySum Q σ₁ T := by
  rw [primitiveFamilyZeroDensitySum_def, primitiveFamilyZeroDensitySum_def]
  refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun χ _ ↦ ?_
  have : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  exact Nat.cast_le.mpr (zeroDensityCount_anti_sigma χ hσ)

/-- `PaperLib.DirichletCharacter.primitiveFamilyZeroDensitySum` is monotone in `T`. -/
theorem primitiveFamilyZeroDensitySum_mono_T (Q : ℕ) (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    primitiveFamilyZeroDensitySum Q σ T₁ ≤ primitiveFamilyZeroDensitySum Q σ T₂ := by
  rw [primitiveFamilyZeroDensitySum_def, primitiveFamilyZeroDensitySum_def]
  refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun χ _ ↦ ?_
  have : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  exact Nat.cast_le.mpr (zeroDensityCount_mono_T χ hT)

/-! ### Section 2: Principal-character, trivial, and boundary bounds -/

private lemma log_le_inv_mul_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have hx_pos : 0 < x := by linarith
  have h1 : α * Real.log x ≤ Real.exp (α * Real.log x) := by
    linarith [Real.add_one_le_exp (α * Real.log x)]
  have hexp : Real.exp (α * Real.log x) = x ^ α := by
    rw [mul_comm, Real.rpow_def_of_pos hx_pos]
  rw [hexp] at h1
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα.le)

/-- Principal-character bound at `q = 1`: for every `ε > 0`, there exists `C_one > 0` depending
only on `ε` such that for all `Q ≥ 1`, `T ≥ 1`, and `1 / 2 ≤ σ ≤ 1`,
`N(σ, T, 1 mod 1) ≤ C_one * T * (Q^2 + Q * T)^(4(1 - σ) / (3 - 2σ)) * (Q * T)^ε`. -/
theorem exists_zeroDensityCount_modOne_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_one > (0 : ℝ), ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ},
      1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
        (_root_.DirichletCharacter.zeroDensityCount
          (1 : _root_.DirichletCharacter ℂ 1) σ T : ℝ) ≤
          C_one * T * ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) *
            ((Q : ℝ) * T) ^ ε := by
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_zeroDensityCount_le_log
  refine ⟨2 * C_log * (Real.log 5 + ε⁻¹), by positivity, ?_⟩
  intro Q hQ σ T hσ_lo hσ_hi hT
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hQT1 : (1 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
  have hM₀1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 + (Q : ℝ) * T := by nlinarith
  have hM_rpow : (1 : ℝ) ≤ ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) :=
    Real.one_le_rpow hM₀1 (div_nonneg (by linarith) (by linarith))
  have hT_rpow : T ^ ε ≤ ((Q : ℝ) * T) ^ ε :=
    Real.rpow_le_rpow (by linarith) (by nlinarith) hε.le
  have hbase := hlog_bd (1 : _root_.DirichletCharacter ℂ 1) σ T (by linarith) (by linarith)
  have hlog_5T : Real.log (5 * T) ≤ (Real.log 5 + ε⁻¹) * T ^ ε := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h1 : Real.log 5 ≤ Real.log 5 * T ^ ε :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) (Real.one_le_rpow hT hε.le)
    linarith [log_le_inv_mul_rpow hT hε]
  have hlog_mono : Real.log ((1 : ℝ) * (T + 4)) ≤ Real.log (5 * T) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((1 : ℝ) * (T + 4)) := Real.log_nonneg (by linarith)
  calc (zeroDensityCount (1 : _root_.DirichletCharacter ℂ 1) σ T : ℝ)
      ≤ C_log * (T + 1) * Real.log ((1 : ℝ) * (T + 4)) := by simpa using hbase
    _ ≤ C_log * (2 * T) * Real.log (5 * T) := by gcongr; linarith
    _ ≤ C_log * (2 * T) * ((Real.log 5 + ε⁻¹) * T ^ ε) := by gcongr
    _ ≤ 2 * C_log * (Real.log 5 + ε⁻¹) * T * ((Q : ℝ) * T) ^ ε := by
        rw [show C_log * (2 * T) * ((Real.log 5 + ε⁻¹) * T ^ ε) =
          2 * C_log * (Real.log 5 + ε⁻¹) * T * T ^ ε by ring]; gcongr
    _ ≤ (2 * C_log * (Real.log 5 + ε⁻¹)) * T *
          ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε := by
        calc _ = (2 * C_log * (Real.log 5 + ε⁻¹)) * T * 1 * ((Q : ℝ) * T) ^ ε := by ring
          _ ≤ _ := by gcongr

/-- Trivial logarithmic bound for the primitive family zero-density sum:
`N~*(Q, σ, T) ≤ C_triv * Q^2 * T * log (Q * (T + 4))` for `Q ≥ 1`, `σ > 0`, `T ≥ 1`. -/
theorem exists_primitiveFamilyZeroDensitySum_trivial_le :
    ∃ C_triv > (0 : ℝ), ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ},
      0 < σ → 1 ≤ T →
        primitiveFamilyZeroDensitySum Q σ T ≤
          C_triv * (Q : ℝ) ^ 2 * T * Real.log ((Q : ℝ) * (T + 4)) := by
  obtain ⟨C_log, hC_log, hlog_bd⟩ := exists_zeroDensityCount_le_log
  refine ⟨2 * C_log, by positivity, ?_⟩
  intro Q hQ σ T hσ hT
  classical
  rw [primitiveFamilyZeroDensitySum_def]
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hlogQ_nn : 0 ≤ Real.log ((Q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  have hcardQ : (((Finset.Icc 1 Q).attach).card : ℝ) = (Q : ℝ) := by
    rw [Finset.card_attach, Nat.card_Icc]; simp
  calc ∑ q ∈ (Finset.Icc 1 Q).attach,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1)),
          (@zeroDensityCount q.1 ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩ χ σ T : ℝ)
      ≤ ∑ _q ∈ (Finset.Icc 1 Q).attach,
          (Q : ℝ) * (2 * C_log * T * Real.log ((Q : ℝ) * (T + 4))) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have hq_lo : 1 ≤ q.1 := (mem_Icc.mp q.2).1
        have hq_hi : q.1 ≤ Q := (mem_Icc.mp q.2).2
        have : NeZero q.1 := ⟨Nat.ne_of_gt hq_lo⟩
        have hq_le : (q.1 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hq_hi
        have hq1 : (1 : ℝ) ≤ (q.1 : ℝ) := Nat.one_le_cast.mpr hq_lo
        have hlog_mono : Real.log ((q.1 : ℝ) * (T + 4)) ≤ Real.log ((Q : ℝ) * (T + 4)) :=
          Real.log_le_log (by positivity) (by nlinarith)
        have hlog_nn : 0 ≤ Real.log ((q.1 : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
        have hterm : ∀ χ : _root_.DirichletCharacter ℂ q.1,
            (zeroDensityCount χ σ T : ℝ) ≤ 2 * C_log * T * Real.log ((Q : ℝ) * (T + 4)) :=
          fun χ ↦ by
          calc (zeroDensityCount χ σ T : ℝ)
              ≤ C_log * (T + 1) * Real.log ((q.1 : ℝ) * (T + 4)) := hlog_bd χ σ T hσ (by linarith)
            _ ≤ C_log * (2 * T) * Real.log ((Q : ℝ) * (T + 4)) := by gcongr; linarith
            _ = 2 * C_log * T * Real.log ((Q : ℝ) * (T + 4)) := by ring
        have hcard_filt :
            ((@Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
              (Classical.decPred _)
              (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1))).card : ℝ) ≤ (Q : ℝ) := by
          have hsub_tot :
              (@Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
                (Classical.decPred _)
                (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1))).card ≤
              Fintype.card (_root_.DirichletCharacter ℂ q.1) :=
            Finset.card_le_univ _
          have hcard_char : Fintype.card (_root_.DirichletCharacter ℂ q.1) = q.1.totient := by
            rw [← Nat.card_eq_fintype_card]; exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ q.1
          exact_mod_cast hsub_tot.trans (hcard_char ▸ (Nat.totient_le q.1).trans hq_hi)
        calc ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
                (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1)),
              (zeroDensityCount χ σ T : ℝ)
            ≤ ∑ _χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q.1) (fun χ ↦ χ.IsPrimitive)
                (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q.1)),
              (2 * C_log * T * Real.log ((Q : ℝ) * (T + 4))) := Finset.sum_le_sum fun χ _ ↦ hterm χ
          _ ≤ (Q : ℝ) * (2 * C_log * T * Real.log ((Q : ℝ) * (T + 4))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = 2 * C_log * (Q : ℝ) ^ 2 * T * Real.log ((Q : ℝ) * (T + 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardQ]; ring

/-- Boundary bound near `σ = 1 / 2`: for every `ε > 0` with `δ₀ = min (1 / 8) (ε / 8)`, there
exists `C_edge > 0` such that `N~*(Q, σ, T) ≤ C_edge * T * (Q^2 + Q * T)^(4(1 - σ)/(3 - 2σ)) *
(Q * T)^ε` whenever `1 ≤ Q`, `1 ≤ T`, and `1 / 2 ≤ σ ≤ 1 / 2 + δ₀`. -/
theorem exists_primitiveFamilyZeroDensitySum_edge_le {ε : ℝ} (hε : 0 < ε) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    ∃ C_edge > (0 : ℝ), ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ},
      1 / 2 ≤ σ → σ ≤ 1 / 2 + δ₀ → 1 ≤ T →
        primitiveFamilyZeroDensitySum Q σ T ≤
          C_edge * T * ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) *
            ((Q : ℝ) * T) ^ ε := by
  intro δ₀
  obtain ⟨C_triv, hC_triv, htriv⟩ := exists_primitiveFamilyZeroDensitySum_trivial_le
  refine ⟨2 * C_triv * (Real.log 5 + 2 * ε⁻¹), by positivity, ?_⟩
  intro Q hQ σ T hσ_lo hσ_hi hT
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hQT1 : (1 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
  have hM₀ : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 + (Q : ℝ) * T := by nlinarith
  have hM₀1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 + (Q : ℝ) * T := by nlinarith
  have hQ_le_QT : (Q : ℝ) ≤ (Q : ℝ) * T := le_mul_of_one_le_right (by linarith) hT
  have hM₀_le : (Q : ℝ) ^ 2 + (Q : ℝ) * T ≤ 2 * ((Q : ℝ) * T) ^ 2 := by nlinarith
  have hδ₀_le1 : δ₀ ≤ 1 / 8 := min_le_left _ _
  have hδ₀_le2 : δ₀ ≤ ε / 8 := min_le_right _ _
  have h32σ : (7 / 4 : ℝ) ≤ 3 - 2 * σ := by linarith
  have hexp_ge : 1 - 2 * δ₀ ≤ 4 * (1 - σ) / (3 - 2 * σ) := by
    have hsub : 1 - 4 * (1 - σ) / (3 - 2 * σ) = (2 * σ - 1) / (3 - 2 * σ) := by
      have hne : 3 - 2 * σ ≠ 0 := by linarith
      calc 1 - 4 * (1 - σ) / (3 - 2 * σ)
          = (3 - 2 * σ) / (3 - 2 * σ) - 4 * (1 - σ) / (3 - 2 * σ) := by rw [div_self hne]
        _ = ((3 - 2 * σ) - 4 * (1 - σ)) / (3 - 2 * σ) := (sub_div _ _ _).symm
        _ = (2 * σ - 1) / (3 - 2 * σ) := by congr 1; ring
    have hdiv : (2 * σ - 1) / (3 - 2 * σ) ≤ 2 * δ₀ :=
      calc (2 * σ - 1) / (3 - 2 * σ) ≤ (2 * δ₀) / (7 / 4) := by gcongr; linarith
        _ ≤ 2 * δ₀ := by linarith
    linarith
  have hM_rpow : ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (1 - 2 * δ₀) ≤
      ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) :=
    Real.rpow_le_rpow_of_exponent_le hM₀1 hexp_ge
  have hpow_neg : (2 * ((Q : ℝ) * T) ^ 2) ^ (-2 * δ₀) ≤
      ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (-2 * δ₀) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hM₀_le (by linarith)
  have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-2 * δ₀) := by
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ -2 * δ₀)
  have hQT_neg : ((Q : ℝ) * T) ^ (-ε / 2) ≤ ((Q : ℝ) * T) ^ (-4 * δ₀) :=
    Real.rpow_le_rpow_of_exponent_le hQT1 (by linarith)
  have hM_lower : (1 / 2 : ℝ) * (Q : ℝ) ^ 2 * ((Q : ℝ) * T) ^ (-ε / 2) ≤
      ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) := by
    have h1 : ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (1 - 2 * δ₀) =
        ((Q : ℝ) ^ 2 + (Q : ℝ) * T) * ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (-2 * δ₀) := by
      rw [show (1 - 2 * δ₀ : ℝ) = 1 + (-2 * δ₀) by ring, Real.rpow_add (by linarith),
        Real.rpow_one]
    have h2 : (2 * ((Q : ℝ) * T) ^ 2) ^ (-2 * δ₀) =
        (2 : ℝ) ^ (-2 * δ₀) * ((Q : ℝ) * T) ^ (-4 * δ₀) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ((Q : ℝ) * T) 2,
        ← Real.rpow_mul (by positivity)]; ring_nf
    calc (1 / 2 : ℝ) * (Q : ℝ) ^ 2 * ((Q : ℝ) * T) ^ (-ε / 2)
        ≤ (2 : ℝ) ^ (-2 * δ₀) * (Q : ℝ) ^ 2 * ((Q : ℝ) * T) ^ (-4 * δ₀) := by gcongr
      _ = (Q : ℝ) ^ 2 * (2 * ((Q : ℝ) * T) ^ 2) ^ (-2 * δ₀) := by rw [h2]; ring
      _ ≤ ((Q : ℝ) ^ 2 + (Q : ℝ) * T) * ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (-2 * δ₀) := by gcongr
      _ = ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (1 - 2 * δ₀) := h1.symm
      _ ≤ ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) := hM_rpow
  have hlog_bd : Real.log ((Q : ℝ) * (T + 4)) ≤
      (Real.log 5 + 2 * ε⁻¹) * ((Q : ℝ) * T) ^ (ε / 2) := by
    calc Real.log ((Q : ℝ) * (T + 4))
        ≤ Real.log (5 * ((Q : ℝ) * T)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 5 + Real.log ((Q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 5 * ((Q : ℝ) * T) ^ (ε / 2) + (ε / 2)⁻¹ * ((Q : ℝ) * T) ^ (ε / 2) :=
          add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num))
            (Real.one_le_rpow hQT1 (by linarith))) (log_le_inv_mul_rpow hQT1 (by linarith))
      _ = (Real.log 5 + 2 * ε⁻¹) * ((Q : ℝ) * T) ^ (ε / 2) := by ring
  have hQT_split : ((Q : ℝ) * T) ^ (-ε / 2) * ((Q : ℝ) * T) ^ ε = ((Q : ℝ) * T) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  calc primitiveFamilyZeroDensitySum Q σ T
      ≤ C_triv * (Q : ℝ) ^ 2 * T * Real.log ((Q : ℝ) * (T + 4)) := htriv Q hQ (by linarith) hT
    _ ≤ C_triv * (Q : ℝ) ^ 2 * T * ((Real.log 5 + 2 * ε⁻¹) * ((Q : ℝ) * T) ^ (ε / 2)) := by gcongr
    _ = 2 * C_triv * (Real.log 5 + 2 * ε⁻¹) * T *
          ((1 / 2 : ℝ) * (Q : ℝ) ^ 2 * ((Q : ℝ) * T) ^ (-ε / 2)) * ((Q : ℝ) * T) ^ ε := by
        rw [← hQT_split]; ring
    _ ≤ _ := by gcongr

/-- Small-range bound: for any `ε > 0` and threshold `M_thresh ≥ 1`, there exists `C_small > 0`
such that `N~*(Q, σ, T) ≤ C_small * T * (Q^2 + Q * T)^(4(1 - σ)/(3 - 2σ)) * (Q * T)^ε`
whenever `1 ≤ Q`, `1 ≤ T`, `1 / 2 ≤ σ ≤ 1`, and `Q^2 + Q * T < M_thresh`. -/
theorem exists_primitiveFamilyZeroDensitySum_small_le {ε M_thresh : ℝ} (hε : 0 < ε)
    (hM : 1 ≤ M_thresh) :
    ∃ C_small > (0 : ℝ), ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ},
      1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T → (Q : ℝ) ^ 2 + (Q : ℝ) * T < M_thresh →
        primitiveFamilyZeroDensitySum Q σ T ≤
          C_small * T * ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) *
            ((Q : ℝ) * T) ^ ε := by
  obtain ⟨C_triv, hC_triv, htriv⟩ := exists_primitiveFamilyZeroDensitySum_trivial_le
  refine ⟨C_triv * M_thresh ^ 3 * Real.log (M_thresh * (M_thresh + 4)),
    mul_pos (mul_pos hC_triv (pow_pos (by linarith) 3)) (Real.log_pos (by nlinarith)), ?_⟩
  intro Q hQ σ T hσ_lo hσ_hi hT hsmall
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hQ_lt : (Q : ℝ) ≤ M_thresh := by nlinarith
  have hT_lt : T ≤ M_thresh := by nlinarith
  have hQT1 : (1 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
  have hM₀1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 + (Q : ℝ) * T := by nlinarith
  have hM_rpow : (1 : ℝ) ≤ ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) :=
    Real.one_le_rpow hM₀1 (div_nonneg (by linarith) (by linarith))
  have hQT_rpow : (1 : ℝ) ≤ ((Q : ℝ) * T) ^ ε := Real.one_le_rpow hQT1 hε.le
  have hlog_nn : 0 ≤ Real.log ((Q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
  have hlog_mono : Real.log ((Q : ℝ) * (T + 4)) ≤ Real.log (M_thresh * (M_thresh + 4)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hpos : 0 ≤ C_triv * M_thresh ^ 3 * Real.log (M_thresh * (M_thresh + 4)) :=
    mul_nonneg (mul_nonneg hC_triv.le (by positivity)) (Real.log_nonneg (by nlinarith))
  calc primitiveFamilyZeroDensitySum Q σ T
      ≤ C_triv * (Q : ℝ) ^ 2 * T * Real.log ((Q : ℝ) * (T + 4)) := htriv Q hQ (by linarith) hT
    _ ≤ C_triv * M_thresh ^ 2 * M_thresh * Real.log (M_thresh * (M_thresh + 4)) := by gcongr
    _ = (C_triv * M_thresh ^ 3 * Real.log (M_thresh * (M_thresh + 4))) * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

/-! ### Section 3: Class I large-values bound -/

private lemma two_thirds_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 ≤ 2.8 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp2 : Real.exp 2 ≤ (2 : ℝ) ^ (3 : ℕ) := by
    rw [show Real.exp 2 = Real.exp (((2 : ℕ) : ℝ) * 1) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 2).trans (by norm_num)
  have hlog := Real.log_le_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith

private lemma sum_Icc_card_divisors_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2 ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) ^ 4 := by
  calc ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 M, (PaperLib.Nat.divTupleCount 4 n : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have h := PaperLib.Nat.divTupleCount_mul_divTupleCount_le 2 2 n
        rw [PaperLib.Nat.divTupleCount_two] at h
        simpa [sq] using (Nat.cast_le (α := ℝ)).mpr h
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * ((PaperLib.Nat.divTupleCount 4 n : ℝ) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
        have hnM : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
        rw [mul_div_assoc', le_div_iff₀ hn_pos]
        exact (mul_le_mul_of_nonneg_left hnM (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
    _ = (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, (PaperLib.Nat.divTupleCount 4 n : ℝ) / (n : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ 4 := by
        gcongr; exact PaperLib.Nat.sum_Icc_divTupleCount_div_le 4 hM

private lemma log_two_mul_M_ge_one {M₀ : ℝ} (hM₀ : 4 ≤ M₀) : 1 ≤ Real.log (2 * M₀) := by
  have hlog := Real.log_le_log (by positivity)
    (show (2 : ℝ) ^ (2 : ℕ) ≤ 2 * M₀ by norm_num; linarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith [two_thirds_le_log_two]

private lemma bombieri_classOne_param_bounds {M₀ σ η : ℝ} (hM₀ : 4 ≤ M₀) (hσ_lo : 1 / 2 ≤ σ)
    (hσ_lt : σ < 1) (hη : 0 ≤ η) :
    let X : ℕ := ⌈M₀ ^ (1 / (3 - 2 * σ))⌉₊
    let Y : ℝ := M₀ ^ (2 / (3 - 2 * σ))
    let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
    1 ≤ X ∧ X ≤ Y₁ ∧ M₀ ≤ Y ∧ Y ≤ M₀ ^ 2 := by
  intro X Y Y₁
  have hM1 : 1 ≤ M₀ := by linarith
  have hexp1_lo : (1 / 2 : ℝ) ≤ 1 / (3 - 2 * σ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hexp2_lo : (1 : ℝ) ≤ 2 / (3 - 2 * σ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hexp2_hi : 2 / (3 - 2 * σ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hMY : M₀ ≤ Y := by
    simpa only [Y, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM1 hexp2_lo
  have hYM2 : Y ≤ M₀ ^ 2 := by
    simpa only [Y, Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hM1 hexp2_hi
  have hM_half : (2 : ℝ) ≤ M₀ ^ (1 / 2 : ℝ) := by
    have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact h4.trans_le (Real.rpow_le_rpow (by norm_num) hM₀ (by norm_num))
  have hM_exp1_ge2 : (2 : ℝ) ≤ M₀ ^ (1 / (3 - 2 * σ)) :=
    hM_half.trans (Real.rpow_le_rpow_of_exponent_le hM1 hexp1_lo)
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (by linarith)
  have hX_lt : (X : ℝ) < M₀ ^ (1 / (3 - 2 * σ)) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hX_le_Y : (X : ℝ) ≤ Y := by
    have hmul : 2 * M₀ ^ (1 / (3 - 2 * σ)) ≤ M₀ ^ (1 / (3 - 2 * σ)) * M₀ ^ (1 / (3 - 2 * σ)) :=
      mul_le_mul_of_nonneg_right hM_exp1_ge2 (by linarith)
    have hadd : M₀ ^ (1 / (3 - 2 * σ)) * M₀ ^ (1 / (3 - 2 * σ)) = Y := by
      rw [← Real.rpow_add (by linarith)]; dsimp only [Y]; congr 1; ring
    linarith
  have hY_le_Y1 : Y ≤ Y ^ (1 + η) :=
    (Real.rpow_one Y).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  exact ⟨hX1, Nat.le_floor (hX_le_Y.trans hY_le_Y1), hMY, hYM2⟩

private lemma classOne_tail_bound {ε C_log : ℝ} (hε : 0 < ε) (_hC_log : 0 < C_log)
    (hlog_abs : ∀ Q : ℝ, 1 ≤ Q → (Real.log (Q + 2)) ^ 8 ≤ C_log * Q ^ (ε / 4))
    {Q : ℕ} (hQ : 1 ≤ Q) {T σ η K : ℝ} (hT : 1 ≤ T) (_hσ_lt : σ < 1)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1 / 8) (hη_le2 : η ≤ ε / 64)
    (hK_nn : 0 ≤ K) (hK_le : K ≤ 5 * Real.log (2 * ((Q : ℝ) ^ 2 + (Q : ℝ) * T)))
    (hM4 : 4 ≤ (Q : ℝ) ^ 2 + (Q : ℝ) * T) :
    let M₀ : ℝ := (Q : ℝ) ^ 2 + (Q : ℝ) * T
    let C_raw : ℝ := 16 * 5 ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * 4 * 4 ^ 8
    16 * K ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
        T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η)) ≤
      C_raw * C_log * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) := by
  intro M₀ C_raw
  have hM1 : 1 ≤ M₀ := by linarith only [hM4]
  have hlog2M_ge1 : 1 ≤ Real.log (2 * M₀) := log_two_mul_M_ge_one hM4
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hQT1 : (1 : ℝ) ≤ (Q : ℝ) * T := one_le_mul_of_one_le_of_one_le hQ1 hT
  have hQ_le_QT : (Q : ℝ) ≤ (Q : ℝ) * T := le_mul_of_one_le_right (by positivity) hT
  have hM₀_le : M₀ ≤ 2 * ((Q : ℝ) * T) ^ 2 := by
    dsimp only [M₀]; nlinarith only [hQ_le_QT, hQT1, hQ1]
  have hMeta_bd : 1 + M₀ ^ (2 * η) ≤ 2 * M₀ ^ (2 * η) := by
    linarith only [Real.one_le_rpow hM1 (by linarith only [hη_pos] : 0 ≤ 2 * η)]
  have hM2eta_bd : M₀ ^ (2 * η) ≤ 2 * ((Q : ℝ) * T) ^ (ε / 4) := by
    have h2 : (2 : ℝ) ^ (2 * η) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith only [hη_le1] : 2 * η ≤ 1)).trans_eq (Real.rpow_one 2)
    have hQT_exp : ((Q : ℝ) * T) ^ (4 * η) ≤ ((Q : ℝ) * T) ^ (ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hQT1 (by linarith only [hη_le2, hε])
    calc M₀ ^ (2 * η) ≤ (2 * ((Q : ℝ) * T) ^ 2) ^ (2 * η) :=
          Real.rpow_le_rpow (by positivity) hM₀_le (by positivity)
      _ = (2 : ℝ) ^ (2 * η) * ((Q : ℝ) * T) ^ (4 * η) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast ((Q : ℝ) * T) 2,
            ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (2 * η) = 4 * η by ring]
      _ ≤ 2 * ((Q : ℝ) * T) ^ (ε / 4) := mul_le_mul h2 hQT_exp (by positivity) (by norm_num)
  have hlog_bd8 : (Real.log (2 * M₀)) ^ 8 ≤ 4 ^ 8 * (C_log * ((Q : ℝ) * T) ^ (ε / 4)) := by
    have h2M_le : 2 * M₀ ≤ (2 * ((Q : ℝ) * T)) ^ 2 := by nlinarith only [hM₀_le]
    have hlog_2QT : Real.log (2 * ((Q : ℝ) * T)) ≤ 2 * Real.log ((Q : ℝ) * T + 2) := by
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
          (Real.log_exp 1)
      have h1_qt2 : 1 ≤ Real.log ((Q : ℝ) * T + 2) := (Real.log_exp 1).symm.le.trans
        (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith only [hQT1])))
      calc Real.log (2 * ((Q : ℝ) * T))
          = Real.log 2 + Real.log ((Q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 1 + Real.log ((Q : ℝ) * T + 2) :=
            add_le_add hlog2 (Real.log_le_log (by positivity) (by linarith only [hQT1]))
        _ ≤ 2 * Real.log ((Q : ℝ) * T + 2) := by linarith only [h1_qt2]
    have hlog_le : Real.log (2 * M₀) ≤ 4 * Real.log ((Q : ℝ) * T + 2) := by
      have h1 := (Real.log_le_log (by positivity) h2M_le).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
      linarith only [h1, hlog_2QT]
    calc (Real.log (2 * M₀)) ^ 8 ≤ (4 * Real.log ((Q : ℝ) * T + 2)) ^ 8 :=
          pow_le_pow_left₀ (by linarith only [hlog2M_ge1]) hlog_le 8
      _ = 4 ^ 8 * (Real.log ((Q : ℝ) * T + 2)) ^ 8 := by ring
      _ ≤ 4 ^ 8 * (C_log * ((Q : ℝ) * T) ^ (ε / 4)) :=
          mul_le_mul_of_nonneg_left (hlog_abs ((Q : ℝ) * T) hQT1) (by positivity)
  have hQT_eps : ((Q : ℝ) * T) ^ (ε / 4) * ((Q : ℝ) * T) ^ (ε / 4) = ((Q : ℝ) * T) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity), show ε / 4 + ε / 4 = ε / 2 by ring]
  have hK2_le : K ^ 2 ≤ (5 * Real.log (2 * M₀)) ^ 2 := pow_le_pow_left₀ hK_nn hK_le 2
  have hMeta_qt : 1 + M₀ ^ (2 * η) ≤ 4 * ((Q : ℝ) * T) ^ (ε / 4) :=
    (hMeta_bd.trans (mul_le_mul_of_nonneg_left hM2eta_bd (by norm_num))).trans_eq (by ring)
  calc 16 * K ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
        T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η))
      = (16 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) *
          (Real.log (2 * M₀)) ^ 6) * (K ^ 2 * (1 + M₀ ^ (2 * η))) := by ring
    _ ≤ (16 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) *
          (Real.log (2 * M₀)) ^ 6) *
          ((5 * Real.log (2 * M₀)) ^ 2 * (4 * ((Q : ℝ) * T) ^ (ε / 4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK2_le hMeta_qt (by positivity) (by positivity))
          (by positivity)
    _ = (16 * 5 ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * 4 * T *
          M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 4)) *
          (Real.log (2 * M₀)) ^ 8 := by ring
    _ ≤ (16 * 5 ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * 4 * T *
          M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 4)) *
          (4 ^ 8 * (C_log * ((Q : ℝ) * T) ^ (ε / 4))) :=
        mul_le_mul_of_nonneg_left hlog_bd8 (by positivity)
    _ = C_raw * C_log * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) *
          (((Q : ℝ) * T) ^ (ε / 4) * ((Q : ℝ) * T) ^ (ε / 4)) := by dsimp only [C_raw]; ring
    _ = C_raw * C_log * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) := by
        rw [hQT_eps]

/-- **Class I large-values bound**: for any `ε > 0`, with `δ₀ = min (1 / 8) (ε / 8)` and
`η = min (1 / 8) (ε / 64)`, there exists `C₁ > 0` depending only on `ε` such that any
`1`-separated family `R₁(q, χ)` (`2 ≤ q ≤ Q`, `χ` primitive) of points in
`[σ, 1) × [-T, T]` satisfying Alternative (I) has total cardinality at most
`C₁ * T * M₀^(4(1 - σ)/(3 - 2σ)) * (Q * T)^(ε / 2)`. -/
theorem exists_bombieri_classOne_le {ε : ℝ} (hε : 0 < ε) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    let η : ℝ := min (1 / 8) (ε / 64)
    ∃ C₁ > (0 : ℝ), ∀ (Q : ℕ) {σ T : ℝ}
      (R₁ : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ),
      1 ≤ Q → 1 ≤ T → 1 / 2 + δ₀ ≤ σ → σ < 1 →
      let M₀ : ℝ := (Q : ℝ) ^ 2 + (Q : ℝ) * T
      4 ≤ M₀ →
      let X : ℕ := ⌈M₀ ^ (1 / (3 - 2 * σ))⌉₊
      let Y : ℝ := M₀ ^ (2 / (3 - 2 * σ))
      let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
      (∀ q ∈ Finset.Icc 2 Q,
        ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ∀ ρ ∈ R₁ q χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∀ q ∈ Finset.Icc 2 Q,
        ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          (R₁ q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ q ∈ Finset.Icc 2 Q,
        ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ∀ ρ ∈ R₁ q χ,
            1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁,
              _root_.DirichletCharacter.inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖) →
      (∑ q ∈ Finset.Icc 2 Q,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ((R₁ q χ).card : ℝ)) ≤
        C₁ * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) := by
  intro δ₀ η
  obtain ⟨C_log, hC_log, hlog_abs⟩ :=
    exists_log_add_two_pow_le_rpow 8 (by linarith : 0 < ε / 4)
  let C_raw : ℝ := 16 * 5 ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * 4 * 4 ^ 8
  refine ⟨C_raw * C_log, by positivity, ?_⟩
  intro Q σ T R₁ hQ hT hσ_lo hσ_lt M₀ hM4 X Y Y₁ hR_box hR_sep hR_low
  classical
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le1 : η ≤ 1 / 8 := min_le_left _ _
  have hη_le2 : η ≤ ε / 64 := min_le_right _ _
  rcases bombieri_classOne_param_bounds hM4 (by linarith [hδ₀_pos] : 1 / 2 ≤ σ) hσ_lt hη_pos.le
    with ⟨hX1, hXY₁, hMY, hYM2⟩
  have hM1 : 1 ≤ M₀ := by linarith
  have hY1 : 1 ≤ Y := le_trans hM1 hMY
  have hlog2M_ge1 : 1 ≤ Real.log (2 * M₀) := log_two_mul_M_ge_one hM4
  let K : ℕ := Nat.clog 2 (Y₁ / X + 1)
  let b_trunc : ℕ → ℂ := fun n ↦ if n ≤ Y₁ then inghamCoeff X Y n else 0
  let P_char : ∀ q : ℕ, Finset (_root_.DirichletCharacter ℂ q) := fun q ↦
    @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
      (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q))
  have hY₁_le_Yeta : (Y₁ : ℝ) ≤ Y ^ (1 + η) := Nat.floor_le (by positivity)
  have hY₁_le_M : (Y₁ : ℝ) ≤ M₀ ^ (9 / 4 : ℝ) := by
    calc (Y₁ : ℝ) ≤ Y ^ (1 + η) := hY₁_le_Yeta
      _ ≤ (M₀ ^ 2) ^ (1 + η) := Real.rpow_le_rpow (by positivity) hYM2 (by positivity)
      _ = M₀ ^ (2 * (1 + η)) := by
          rw [← Real.rpow_natCast M₀ 2, ← Real.rpow_mul (by positivity)]; ring_nf
      _ ≤ M₀ ^ (9 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hdiv_pos : 1 ≤ Y₁ / X := Nat.div_pos hXY₁ hX1
  have hK1 : 1 ≤ K := Nat.clog_pos (by norm_num) (by omega)
  have hK_le : (K : ℝ) ≤ 5 * Real.log (2 * M₀) := by
    have hpow_le : (2 ^ (K - 1) : ℝ) ≤ (Y₁ : ℝ) / (X : ℝ) := by
      have hcast : (2 ^ (K - 1) : ℝ) ≤ ((Y₁ / X : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Nat.pow_pred_clog_lt_self 2 (by omega))
      refine hcast.trans ?_; rw [le_div_iff₀ (Nat.cast_pos.mpr hX1)]
      exact_mod_cast Nat.div_mul_le_self Y₁ X
    have hpow_le_M : (2 ^ (K - 1) : ℝ) ≤ M₀ ^ (9 / 4 : ℝ) :=
      hpow_le.trans ((div_le_self (Nat.cast_nonneg Y₁) (Nat.one_le_cast.mpr hX1)).trans hY₁_le_M)
    have hlog_pow : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ (9 / 4 : ℝ) * Real.log M₀ := by
      simpa only [Real.log_pow, Real.log_rpow (by linarith : 0 < M₀)] using
        Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (K - 1)) hpow_le_M
    have hK_sub : ((K - 1 : ℕ) : ℝ) ≤ 27 / 8 * Real.log M₀ := by
      have h1 : ((K - 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left two_thirds_le_log_two (Nat.cast_nonneg _)
      linarith only [h1, hlog_pow]
    have hlogM_le : Real.log M₀ ≤ Real.log (2 * M₀) :=
      Real.log_le_log (by linarith only [hM4]) (by linarith only [hM4])
    have hK_cast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : K = K - 1 + 1)
    linarith only [hK_sub, hlogM_le, hlog2M_ge1, hK_cast]
  have hCS_point : ∀ q ∈ Finset.Icc 2 Q, ∀ χ ∈ P_char q, ∀ ρ ∈ R₁ q χ,
      (1 : ℝ) ≤ 16 * (K : ℝ) * ∑ j ∈ Finset.range K,
        ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
    intro q hq χ hχ ρ hρ
    have hlow := hR_low q hq χ hχ ρ hρ
    have hsum_eq :
        ∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) =
          ∑ j ∈ Finset.range K,
            ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ) := by
      rw [sum_Ioc_dyadic_cover (fun n ↦ inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)) hX1]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [b_trunc]; split_ifs <;> simp
    have hnorm_sq : (1 / 16 : ℝ) ≤
        ‖∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
            b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
      rw [← hsum_eq]; exact (by norm_num : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2) ▸
        pow_le_pow_left₀ (by norm_num) hlow 2
    have htri :
        ‖∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
            b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
          (K : ℝ) * ∑ j ∈ Finset.range K,
            ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
      have h1 := norm_sum_le (Finset.range K) fun j ↦
        ∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
        (f := fun j ↦ ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖)
      rw [Finset.card_range] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    linarith
  let R₁' : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ := fun q χ ↦
    if 2 ≤ q then R₁ q χ else ∅
  have hsum_R₁_le :
      (∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ((R₁ q χ).card : ℝ)) ≤
        16 * (K : ℝ) * ∑ j ∈ Finset.range K,
          ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁' q χ,
            ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
              b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
    have h1 :
        (∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ((R₁ q χ).card : ℝ)) ≤
          16 * (K : ℝ) * ∑ j ∈ Finset.range K,
            ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁ q χ,
              ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
      have hinner :
          (∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ((R₁ q χ).card : ℝ)) ≤
            16 * (K : ℝ) * ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q,
              ∑ ρ ∈ R₁ q χ, ∑ j ∈ Finset.range K,
                ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                  b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun χ hχ ↦ ?_
        rw [Finset.mul_sum]
        calc ((R₁ q χ).card : ℝ) = ∑ _ρ ∈ R₁ q χ, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ ρ ∈ R₁ q χ, 16 * (K : ℝ) * ∑ j ∈ Finset.range K,
                ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                  b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 :=
              Finset.sum_le_sum fun ρ hρ ↦ hCS_point q hq χ hχ ρ hρ
      have hswap :
          (∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁ q χ, ∑ j ∈ Finset.range K,
              ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2) =
            ∑ j ∈ Finset.range K, ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁ q χ,
              ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 := by
        calc _ = ∑ q ∈ Finset.Icc 2 Q, ∑ χ ∈ P_char q, ∑ j ∈ Finset.range K, ∑ ρ ∈ R₁ q χ,
                ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                  b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 :=
              Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun χ _ ↦ Finset.sum_comm
          _ = ∑ q ∈ Finset.Icc 2 Q, ∑ j ∈ Finset.range K, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁ q χ,
                ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
                  b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 :=
              Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      exact hinner.trans_eq (congrArg (16 * (K : ℝ) * ·) hswap)
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2))
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq' ?_
    refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun χ _ ↦ ?_
    simp [R₁', (Finset.mem_Icc.mp hq).1]
  have hj_block : ∀ j ∈ Finset.range K,
      ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁' q χ,
        ‖∑ n ∈ Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
        2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
          (T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η))) := by
    intro j hj
    have hj_lt : j < K := Finset.mem_range.mp hj
    set N : ℕ := 2 ^ j * X
    have hN1 : 1 ≤ N := Nat.mul_pos (pow_pos (by norm_num) j) hX1
    have hXN : X ≤ N := Nat.le_mul_of_pos_left X (pow_pos (by norm_num) j)
    have hNY₁ : N ≤ Y₁ := by
      have hpow_le : 2 ^ (K - 1) ≤ Y₁ / X :=
        Nat.lt_succ_iff.mp (Nat.pow_pred_clog_lt_self 2 (by omega))
      have hj_le : 2 ^ j ≤ 2 ^ (K - 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_pred_of_lt hj_lt)
      calc N = 2 ^ j * X := rfl
        _ ≤ 2 ^ (K - 1) * X := Nat.mul_le_mul_right X hj_le
        _ ≤ (Y₁ / X) * X := Nat.mul_le_mul_right X hpow_le
        _ ≤ Y₁ := Nat.div_mul_le_self Y₁ X
    have hsieve_raw := PaperLib.LargeSieve.discrete_hybrid_largeSieve_cpow_dyadic_le
      (Q := Q) (N := N) hQ hN1 (σ := σ) (T := T) hT b_trunc R₁'
      (fun q hq χ hχ ρ hρ ↦ by
        have hχ' : χ ∈ P_char q := by
          simpa only [P_char, Finset.mem_filter] using Finset.mem_filter.mp hχ
        by_cases hq2 : 2 ≤ q
        · have hq' : q ∈ Finset.Icc 2 Q := Finset.mem_Icc.mpr ⟨hq2, (Finset.mem_Icc.mp hq).2⟩
          simp only [R₁', hq2, ↓reduceIte] at hρ
          have hb := hR_box q hq' χ hχ' ρ hρ; exact ⟨hb.1, by linarith [hb.2.1]⟩
        · simp [R₁', hq2] at hρ)
      (fun q hq χ hχ ρ hρ ↦ by
        have hχ' : χ ∈ P_char q := by
          simpa only [P_char, Finset.mem_filter] using Finset.mem_filter.mp hχ
        by_cases hq2 : 2 ≤ q
        · have hq' : q ∈ Finset.Icc 2 Q := Finset.mem_Icc.mpr ⟨hq2, (Finset.mem_Icc.mp hq).2⟩
          simp only [R₁', hq2, ↓reduceIte] at hρ; exact (hR_box q hq' χ hχ' ρ hρ).2.2
        · simp [R₁', hq2] at hρ)
      (fun q hq χ hχ ↦ by
        have hχ' : χ ∈ P_char q := by
          simpa only [P_char, Finset.mem_filter] using Finset.mem_filter.mp hχ
        by_cases hq2 : 2 ≤ q
        · have hq' : q ∈ Finset.Icc 2 Q := Finset.mem_Icc.mpr ⟨hq2, (Finset.mem_Icc.mp hq).2⟩
          simp only [R₁', hq2, ↓reduceIte]; exact hR_sep q hq' χ hχ'
        · simp [R₁', hq2])
    have hsieve :
        (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁' q χ,
          ‖∑ n ∈ Finset.Ioc N (2 * N), b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2) ≤
          2048 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
            ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
      refine hsieve_raw.trans_eq' ?_
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext χ; simp only [P_char, Finset.mem_filter]
    have hlog2Y : Real.log (2 * Y) ≤ 3 * Real.log (2 * M₀) := by
      have h2Y_le : 2 * Y ≤ (2 * M₀) ^ 2 := by
        calc 2 * Y ≤ 2 * M₀ ^ 2 := by gcongr
          _ ≤ 4 * M₀ ^ 2 := by nlinarith
          _ = (2 * M₀) ^ 2 := by ring
      have h1 := (Real.log_le_log (by positivity) h2Y_le).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
      linarith
    have hb_pt : ∀ n ∈ Finset.Ioc N (2 * N),
        ‖b_trunc n‖ ≤ 6 * Real.exp 2 * Real.log (2 * M₀) * (n.divisors.card : ℝ) := fun n hn ↦ by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hW := norm_inghamSmoothingWeight_div_le_log hY1 hn1
      have hcoeff : ‖inghamCoeff X Y n‖ ≤
          6 * Real.exp 2 * Real.log (2 * M₀) * (n.divisors.card : ℝ) := by
        rw [inghamCoeff_def, norm_mul]
        calc ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ *
              ‖inghamSmoothingWeight ((n : ℝ) / Y)‖
            ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * Real.log (2 * Y)) :=
              mul_le_mul (norm_inghamCoeff_divisor_part_le X n) hW (norm_nonneg _)
                (Nat.cast_nonneg _)
          _ ≤ (n.divisors.card : ℝ) * (2 * Real.exp 2 * (3 * Real.log (2 * M₀))) := by gcongr
          _ = 6 * Real.exp 2 * Real.log (2 * M₀) * (n.divisors.card : ℝ) := by ring
      dsimp only [b_trunc]; split_ifs
      · exact hcoeff
      · rw [norm_zero]; positivity
    have hlog2N_le : Real.log (2 * (N : ℝ)) + 1 ≤ 5 * Real.log (2 * M₀) := by
      have h294 : (2 : ℝ) ≤ (2 : ℝ) ^ (9 / 4 : ℝ) :=
        (Real.rpow_one 2).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have h2N_le : 2 * (N : ℝ) ≤ (2 * M₀) ^ (9 / 4 : ℝ) := by
        calc 2 * (N : ℝ) ≤ 2 * (Y₁ : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hNY₁
          _ ≤ 2 * M₀ ^ (9 / 4 : ℝ) := by gcongr
          _ ≤ (2 : ℝ) ^ (9 / 4 : ℝ) * M₀ ^ (9 / 4 : ℝ) := by gcongr
          _ = (2 * M₀) ^ (9 / 4 : ℝ) := (Real.mul_rpow (by norm_num) (by linarith)).symm
      linarith [(Real.log_le_log (by positivity) h2N_le).trans_eq (Real.log_rpow (by linarith) _)]
    have hcoeff_sum :
        ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) ≤
          (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 * (N : ℝ) ^ (1 - 2 * σ) := by
      have hterm_le : ∀ n ∈ Finset.Ioc N (2 * N),
          ‖b_trunc n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) ≤
            ((6 * Real.exp 2 * Real.log (2 * M₀)) ^ 2 * (N : ℝ) ^ (-(2 * σ))) *
              (n.divisors.card : ℝ) ^ 2 := fun n hn ↦ by
        have hnrpow : (n : ℝ) ^ (-(2 * σ)) ≤ (N : ℝ) ^ (-(2 * σ)) :=
          Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hN1)
            (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le) (by linarith [hδ₀_pos])
        have hbn : ‖b_trunc n‖ ^ 2 ≤
            (6 * Real.exp 2 * Real.log (2 * M₀)) ^ 2 * (n.divisors.card : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb_pt n hn) 2
        exact (mul_le_mul hbn hnrpow (by positivity) (by positivity)).trans_eq (by ring)
      have hdiv_sum :
          ∑ n ∈ Finset.Ioc N (2 * N), (n.divisors.card : ℝ) ^ 2 ≤
            (2 * (N : ℝ)) * (5 * Real.log (2 * M₀)) ^ 4 := by
        have hsub : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := fun n hn ↦
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
        calc ∑ n ∈ Finset.Ioc N (2 * N), (n.divisors.card : ℝ) ^ 2
            ≤ ∑ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
          _ ≤ ((2 * N : ℕ) : ℝ) * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ 4 :=
              sum_Icc_card_divisors_sq_le (by omega)
          _ ≤ (2 * (N : ℝ)) * (5 * Real.log (2 * M₀)) ^ 4 := by
              push_cast; gcongr
              exact add_nonneg (Real.log_nonneg (by norm_cast; omega)) zero_le_one
      have hNpow_eq : (N : ℝ) ^ (-(2 * σ)) * (N : ℝ) = (N : ℝ) ^ (1 - 2 * σ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add (Nat.cast_pos.mpr hN1)]; congr 1; ring
      calc ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ))
          ≤ ∑ n ∈ Finset.Ioc N (2 * N),
              ((6 * Real.exp 2 * Real.log (2 * M₀)) ^ 2 * (N : ℝ) ^ (-(2 * σ))) *
                (n.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
        _ = ((6 * Real.exp 2 * Real.log (2 * M₀)) ^ 2 * (N : ℝ) ^ (-(2 * σ))) *
              ∑ n ∈ Finset.Ioc N (2 * N), (n.divisors.card : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ ((6 * Real.exp 2 * Real.log (2 * M₀)) ^ 2 * (N : ℝ) ^ (-(2 * σ))) *
              ((2 * (N : ℝ)) * (5 * Real.log (2 * M₀)) ^ 4) := by gcongr
        _ = (6 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
              ((N : ℝ) ^ (-(2 * σ)) * (N : ℝ)) := by ring
        _ ≤ (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
              (N : ℝ) ^ (1 - 2 * σ) := by rw [hNpow_eq]; gcongr; norm_num
    have hpow_combine :
        ((Q : ℝ) ^ 2 * T + (N : ℝ)) * (N : ℝ) ^ (1 - 2 * σ) ≤
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η)) := by
      have h12σ : 1 - 2 * σ ≤ 0 := by linarith [hδ₀_pos]
      have h22σ : 0 ≤ 2 - 2 * σ := by linarith
      have hX_ge : M₀ ^ (1 / (3 - 2 * σ)) ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hXN)
      have hQ2T_le : (Q : ℝ) ^ 2 * T ≤ T * M₀ := by
        have hQ2M : (Q : ℝ) ^ 2 ≤ M₀ := by
          dsimp only [M₀]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (by linarith : 0 ≤ T)]
        exact (mul_le_mul_of_nonneg_right hQ2M (by linarith)).trans_eq (by ring)
      have hterm1 : (Q : ℝ) ^ 2 * T * (N : ℝ) ^ (1 - 2 * σ) ≤
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) := by
        have hN_pow := Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge h12σ
        have hM_comb : M₀ * (M₀ ^ (1 / (3 - 2 * σ))) ^ (1 - 2 * σ) =
            M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one M₀]
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]; congr 1
          field_simp [show 3 - 2 * σ ≠ 0 by linarith]; ring
        calc (Q : ℝ) ^ 2 * T * (N : ℝ) ^ (1 - 2 * σ)
            ≤ (T * M₀) * (M₀ ^ (1 / (3 - 2 * σ))) ^ (1 - 2 * σ) :=
              mul_le_mul hQ2T_le hN_pow (by positivity) (by positivity)
          _ = T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) := by rw [mul_assoc, hM_comb]
      have hterm2 : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) ≤
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * M₀ ^ (2 * η) := by
        have hNN : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) = (N : ℝ) ^ (2 - 2 * σ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add (Nat.cast_pos.mpr hN1)]; congr 1; ring
        have hNY_le : (N : ℝ) ≤ Y ^ (1 + η) := (Nat.cast_le.mpr hNY₁).trans hY₁_le_Yeta
        have hM_comb : (Y ^ (1 + η)) ^ (2 - 2 * σ) =
            M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * M₀ ^ (η * (4 * (1 - σ) / (3 - 2 * σ))) := by
          dsimp only [Y]
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            ← Real.rpow_add (by positivity)]; congr 1
          field_simp [show 3 - 2 * σ ≠ 0 by linarith]; ring
        have hexp_le2 : η * (4 * (1 - σ) / (3 - 2 * σ)) ≤ 2 * η := by
          have hfrac : 4 * (1 - σ) / (3 - 2 * σ) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith [hδ₀_pos]
          exact (mul_le_mul_of_nonneg_left hfrac hη_pos.le).trans_eq (mul_comm η 2)
        have hM_eta : M₀ ^ (η * (4 * (1 - σ) / (3 - 2 * σ))) ≤ M₀ ^ (2 * η) :=
          Real.rpow_le_rpow_of_exponent_le hM1 hexp_le2
        calc (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) = (N : ℝ) ^ (2 - 2 * σ) := hNN
          _ ≤ (Y ^ (1 + η)) ^ (2 - 2 * σ) := Real.rpow_le_rpow (Nat.cast_nonneg N) hNY_le h22σ
          _ = M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * M₀ ^ (η * (4 * (1 - σ) / (3 - 2 * σ))) :=
              hM_comb
          _ ≤ 1 * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * M₀ ^ (2 * η) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hM_eta (by positivity)
          _ ≤ T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * M₀ ^ (2 * η) := by gcongr
      calc ((Q : ℝ) ^ 2 * T + (N : ℝ)) * (N : ℝ) ^ (1 - 2 * σ)
          = (Q : ℝ) ^ 2 * T * (N : ℝ) ^ (1 - 2 * σ) + (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) := by ring
        _ ≤ T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) +
              T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * M₀ ^ (2 * η) := add_le_add hterm1 hterm2
        _ = T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η)) := by ring
    calc ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ P_char q, ∑ ρ ∈ R₁' q χ,
          ‖∑ n ∈ Finset.Ioc N (2 * N), b_trunc n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2
        ≤ 2048 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
            ∑ n ∈ Finset.Ioc N (2 * N), ‖b_trunc n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := hsieve
      _ ≤ 2048 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
            ((16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
              (N : ℝ) ^ (1 - 2 * σ)) := mul_le_mul_of_nonneg_left hcoeff_sum (by positivity)
      _ = 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
            (((Q : ℝ) ^ 2 * T + (N : ℝ)) * (N : ℝ) ^ (1 - 2 * σ)) := by ring
      _ ≤ 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
            (T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η))) :=
          mul_le_mul_of_nonneg_left hpow_combine (by positivity)
  have htail := classOne_tail_bound hε hC_log hlog_abs hQ hT hσ_lt hη_pos hη_le1 hη_le2
    (Nat.cast_nonneg K) hK_le hM4
  calc (∑ q ∈ Finset.Icc 2 Q,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ((R₁ q χ).card : ℝ))
      ≤ 16 * (K : ℝ) * ∑ j ∈ Finset.range K,
          (2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
            (T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η)))) :=
        hsum_R₁_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_block) (by positivity))
    _ = 16 * (K : ℝ) ^ 2 * 2048 * (16 * Real.exp 2) ^ 2 * 2 * 5 ^ 4 * (Real.log (2 * M₀)) ^ 6 *
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * (1 + M₀ ^ (2 * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ C_raw * C_log * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) :=
        htail

/-! ### Section 4: Bombieri's large-sieve zero-density theorem -/

private lemma ne_one_of_isPrimitive_of_two_le {q : ℕ} [NeZero q]
    {χ : _root_.DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hq : 2 ≤ q) : χ ≠ 1 := by
  intro h1; have hc := (isPrimitive_def χ).mp hprim; rw [h1, conductor_one] at hc; omega

private lemma primitiveFamilyZeroDensitySum_eq_modOne_add {Q : ℕ} (hQ : 1 ≤ Q) (σ T : ℝ) :
    primitiveFamilyZeroDensitySum Q σ T =
      (zeroDensityCount (1 : _root_.DirichletCharacter ℂ 1) σ T : ℝ) +
      ∑ q ∈ Finset.Icc 2 Q, modPrimitiveZeroDensitySum q σ T := by
  rw [primitiveFamilyZeroDensitySum_eq_sum_Icc]
  have hIcc : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; congr 1
  have hprim1 : (1 : _root_.DirichletCharacter ℂ 1).IsPrimitive := by
    rw [isPrimitive_def, conductor_one]
  have huniv1 : (Finset.univ : Finset (_root_.DirichletCharacter ℂ 1)) = {1} := by
    ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
  simp only [modPrimitiveZeroDensitySum, le_refl, ↓reduceDIte, huniv1, Finset.filter_singleton,
    hprim1, ↓reduceIte, Finset.sum_singleton]

/-- **Bombieri's large-sieve zero-density theorem** (Bombieri 1965, Theorem 5): for every
`ε > 0`, there exists a constant `C > 0` depending only on `ε` such that for all integers `Q ≥ 1`,
all real `T ≥ 1`, and all real `σ` with `1 / 2 ≤ σ ≤ 1`,
\[
  \sum_{1 \le q \le Q} \sum_{\substack{\chi \bmod q \\ \chi\;\mathrm{primitive}}}
    N(\sigma, T, \chi)
  \le C\,T\,(Q^2 + Q T)^{\frac{4(1 - \sigma)}{3 - 2\sigma}}\,(Q T)^{\varepsilon}.
\] -/
theorem exists_primitiveFamilyZeroDensitySum_bombieri_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (Q : ℕ) {σ T : ℝ},
      1 ≤ Q → 1 / 2 ≤ σ → σ ≤ 1 → 1 ≤ T →
        primitiveFamilyZeroDensitySum Q σ T ≤
          C * T * ((Q : ℝ) ^ 2 + (Q : ℝ) * T) ^ (4 * (1 - σ) / (3 - 2 * σ)) *
            ((Q : ℝ) * T) ^ ε := by
  let δ₀ : ℝ := min (1 / 8) (ε / 8)
  obtain ⟨A₀, B₀, M_thresh, hA₀, hB₀, hM_thresh, hdich⟩ := bombieri_zero_dichotomy hε
  obtain ⟨C_one, hC_one, hone⟩ := exists_zeroDensityCount_modOne_le hε
  obtain ⟨C_edge, hC_edge, hedge⟩ := exists_primitiveFamilyZeroDensitySum_edge_le hε
  obtain ⟨C_small, hC_small, hsmall⟩ :=
    exists_primitiveFamilyZeroDensitySum_small_le hε (by linarith : 1 ≤ M_thresh)
  obtain ⟨C₁, hC₁, hclassI⟩ := exists_bombieri_classOne_le hε
  obtain ⟨C₂, hC₂, hclassII⟩ := exists_bombieri_classTwo_le hε hA₀ hB₀
  obtain ⟨C_band, hC_band, hband⟩ := exists_dirichletZeroCount_unit_band_le
  let C_tot : ℝ := max (max C_edge C_small)
    (C_one + 3 * C_band * (Real.log 6 + 2 * ε⁻¹) * (C₁ + C₂))
  refine ⟨C_tot, lt_of_lt_of_le (lt_of_lt_of_le hC_edge (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro Q σ T hQ hσ_lo hσ_hi hT
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hQT1 : (1 : ℝ) ≤ (Q : ℝ) * T := one_le_mul_of_one_le_of_one_le hQ1 hT
  let M₀ : ℝ := (Q : ℝ) ^ 2 + (Q : ℝ) * T
  have hM1 : 1 ≤ M₀ := by dsimp only [M₀]; nlinarith only [hQ1, hT]
  have hM_rpow_nn : 0 ≤ M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) := Real.rpow_nonneg (by linarith) _
  have hQT_rpow_nn : 0 ≤ ((Q : ℝ) * T) ^ ε := Real.rpow_nonneg (by positivity) _
  rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt
  · rw [primitiveFamilyZeroDensitySum_eq_zero_of_one_le Q le_rfl T]; positivity
  by_cases hσ_edge : σ ≤ 1 / 2 + δ₀
  · calc primitiveFamilyZeroDensitySum Q σ T
        ≤ C_edge * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε :=
          hedge Q hQ hσ_lo hσ_edge hT
      _ ≤ C_tot * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε := by
          gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  push Not at hσ_edge
  by_cases hM_small : M₀ < M_thresh
  · calc primitiveFamilyZeroDensitySum Q σ T
        ≤ C_small * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε :=
          hsmall Q hQ hσ_lo hσ_hi hT hM_small
      _ ≤ C_tot * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε := by
          gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  push Not at hM_small
  classical
  have hM4 : 4 ≤ M₀ := hM_thresh.trans hM_small
  have hd := hdich hQ hT hσ_edge.le hσ_lt hM_small
  set X : ℕ := ⌈M₀ ^ (1 / (3 - 2 * σ))⌉₊
  set Y : ℝ := M₀ ^ (2 / (3 - 2 * σ))
  set Y₁ : ℕ := ⌊Y ^ (1 + min (1 / 8) (ε / 64))⌋₊
  set V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * M₀)) + 2
  let Z : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ := fun q χ ↦
    if hq1 : 1 ≤ q then @zeroDensityFinset q ⟨Nat.ne_of_gt hq1⟩ χ σ T else ∅
  let I_int : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℤ := fun q χ ↦
    (Z q χ).image (fun ρ ↦ ⌊ρ.im⌋)
  let pick : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → ℤ → ℂ := fun q χ k ↦
    if h : ((Z q χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k)).Nonempty then h.choose else 0
  have hpick_mem : ∀ (q : ℕ) (χ : _root_.DirichletCharacter ℂ q) (k : ℤ),
      k ∈ I_int q χ → pick q χ k ∈ Z q χ ∧ ⌊(pick q χ k).im⌋ = k := fun q χ k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨ρ, hρZ, rfl⟩
    have hne : ((Z q χ).filter (fun ρ' ↦ ⌊ρ'.im⌋ = ⌊ρ.im⌋)).Nonempty :=
      ⟨ρ, Finset.mem_filter.mpr ⟨hρZ, rfl⟩⟩
    rw [show pick q χ ⌊ρ.im⌋ = hne.choose by simp only [pick, hne, ↓reduceDIte]]
    exact Finset.mem_filter.mp hne.choose_spec
  let R_res : ℤ → ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ := fun r q χ ↦
    ((I_int q χ).filter (fun k ↦ k % 3 = r)).image (pick q χ)
  have hR_sub : ∀ (r : ℤ) (q : ℕ) (χ : _root_.DirichletCharacter ℂ q),
      R_res r q χ ⊆ Z q χ := fun r q χ ρ hρ ↦ by
    rcases Finset.mem_image.mp hρ with ⟨k, hk, rfl⟩
    exact (hpick_mem q χ k (Finset.mem_filter.mp hk).1).1
  have hR_box : ∀ (r : ℤ) (q : ℕ), q ∈ Finset.Icc 2 Q →
      ∀ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
          (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
      ∀ ρ ∈ R_res r q χ, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := fun r q hq χ _ ρ hρ ↦ by
    have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hρZ := hR_sub r q χ hρ
    simp only [Z, hq1, ↓reduceDIte, mem_zeroDensityFinset] at hρZ
    exact ⟨hρZ.2.2.2.1, hρZ.2.2.1, hρZ.2.2.2.2⟩
  have hR_sep : ∀ (r : ℤ) (q : ℕ) (χ : _root_.DirichletCharacter ℂ q),
      (R_res r q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im| :=
    fun r q χ ρ₁ hρ₁ ρ₂ hρ₂ hne ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hρ₁) with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hρ₂) with ⟨k₂, hk₂, rfl⟩
    have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
    have hmod : (k₁ - k₂) % 3 = 0 := by
      rw [Int.sub_emod, (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2,
        sub_self, Int.zero_emod]
    rcases Int.dvd_of_emod_eq_zero hmod with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by intro h0; apply hk_ne; omega
    have h3 : (3 : ℤ) ≤ |k₁ - k₂| := by
      rw [hm, abs_mul, show |(3 : ℤ)| = 3 by norm_num]
      nlinarith only [(abs_pos.mpr hm_ne : (1 : ℤ) ≤ |m|)]
    have h3r : (3 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by exact_mod_cast h3
    have hf1 := (hpick_mem q χ k₁ (Finset.mem_filter.mp hk₁).1).2
    have hf2 := (hpick_mem q χ k₂ (Finset.mem_filter.mp hk₂).1).2
    have h1_lo := Int.floor_le (pick q χ k₁).im; rw [hf1] at h1_lo
    have h1_hi := Int.lt_floor_add_one (pick q χ k₁).im; rw [hf1] at h1_hi
    have h2_lo := Int.floor_le (pick q χ k₂).im; rw [hf2] at h2_lo
    have h2_hi := Int.lt_floor_add_one (pick q χ k₂).im; rw [hf2] at h2_hi
    rcases le_or_gt (k₁ : ℝ) (k₂ : ℝ) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h3r
      exact (by linarith : 1 ≤ (pick q χ k₂).im - (pick q χ k₁).im).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [abs_of_pos (by linarith)] at h3r
      exact (by linarith : 1 ≤ (pick q χ k₁).im - (pick q χ k₂).im).trans (le_abs_self _)
  have hR_sum_r : ∀ r : ℤ,
      (∑ q ∈ Finset.Icc 2 Q,
        ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
            (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
          ((R_res r q χ).card : ℝ)) ≤
        (C₁ + C₂) * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ (ε / 2) := by
    intro r
    let R₁ : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ := fun q χ ↦
      (R_res r q χ).filter fun ρ ↦
        1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖
    let R₂ : ∀ q : ℕ, _root_.DirichletCharacter ℂ q → Finset ℂ := fun q χ ↦
      (R_res r q χ).filter fun ρ ↦
        ¬ (1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖)
    have hcard_split : ∀ (q : ℕ) (χ : _root_.DirichletCharacter ℂ q),
        ((R_res r q χ).card : ℝ) = ((R₁ q χ).card : ℝ) + ((R₂ q χ).card : ℝ) := fun q χ ↦ by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := R_res r q χ)
        (fun ρ ↦ 1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁,
          inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖)).symm
    have h1 := hclassI Q R₁ hQ hT hσ_edge.le hσ_lt hM4
      (fun q hq χ hχ ρ hρ ↦ hR_box r q hq χ hχ ρ (Finset.mem_filter.mp hρ).1)
      (fun q hq χ hχ ρ₁ hρ₁ ρ₂ hρ₂ hne ↦
        hR_sep r q χ (Finset.mem_filter.mp hρ₁).1 (Finset.mem_filter.mp hρ₂).1 hne)
      (fun q hq χ hχ ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
    have h2 := hclassII Q R₂ hQ hT hσ_edge.le hσ_lt hM4
      (fun q hq χ hχ ρ hρ ↦ hR_box r q hq χ hχ ρ (Finset.mem_filter.mp hρ).1)
      (fun q hq χ hχ ρ₁ hρ₁ ρ₂ hρ₂ hne ↦
        hR_sep r q χ (Finset.mem_filter.mp hρ₁).1 (Finset.mem_filter.mp hρ₂).1 hne)
      (fun {q} _ hq χ hχ ρ hρ ↦ by
        rcases Finset.mem_filter.mp hρ with ⟨hρR, hnotI⟩
        have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
        have hρZ := hR_sub r q χ hρR
        simp only [Z, hq1, ↓reduceDIte, mem_zeroDensityFinset] at hρZ
        exact (hd.2 χ (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
          (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hχ)
          hρZ.2.2.2.1 hρZ.2.2.1 hρZ.2.2.2.2 hρZ.1).resolve_left hnotI)
    calc (∑ q ∈ Finset.Icc 2 Q,
          ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
              (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
            ((R_res r q χ).card : ℝ))
        = (∑ q ∈ Finset.Icc 2 Q,
            ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
                (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
              ((R₁ q χ).card : ℝ)) +
          (∑ q ∈ Finset.Icc 2 Q,
            ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
                (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
              ((R₂ q χ).card : ℝ)) := by simp_rw [hcard_split, Finset.sum_add_distrib]
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)
  have hcount_le_R : ∀ (q : ℕ) (hq : q ∈ Finset.Icc 2 Q),
      ∀ χ ∈ (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)).filter IsPrimitive,
      let _ : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
      (zeroDensityCount χ σ T : ℝ) ≤ C_band * Real.log ((Q : ℝ) * (T + 5)) *
          (((R_res 0 q χ).card : ℝ) + ((R_res 1 q χ).card : ℝ) + ((R_res 2 q χ).card : ℝ)) := by
    intro q hq χ hχ
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq1 : 1 ≤ q := by omega
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have : NeZero q := ⟨by omega⟩
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    have hne : χ ≠ 1 := ne_one_of_isPrimitive_of_two_le hprim hq2
    have hZ_eq : Z q χ = zeroDensityFinset χ σ T := by simp [Z, hq1]
    have hbucket_bd : ∀ k ∈ I_int q χ,
        ∑ ρ ∈ (Z q χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k), (zeroDensityOrder χ ρ : ℝ) ≤
          C_band * Real.log ((Q : ℝ) * (T + 5)) := fun k hk ↦ by
      have hsub_band : (Z q χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k) ⊆
          dirichletZeroFinset χ ((k : ℝ) - 1) ((k : ℝ) + 1) := fun ρ hρ ↦ by
        rcases Finset.mem_filter.mp hρ with ⟨hρZ, hfl⟩
        rw [hZ_eq, mem_zeroDensityFinset] at hρZ
        rw [mem_dirichletZeroFinset hne]
        have hlo := Int.floor_le ρ.im; rw [hfl] at hlo
        have hhi := Int.lt_floor_add_one ρ.im; rw [hfl] at hhi
        exact ⟨hρZ.1, hρZ.2.1, hρZ.2.2.1, by linarith, by linarith⟩
      have hsum_le :
          ∑ ρ ∈ (Z q χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k), (zeroDensityOrder χ ρ : ℝ) ≤
            (dirichletZeroCount χ ((k : ℝ) - 1) ((k : ℝ) + 1) : ℝ) := by
        rw [Finset.sum_congr rfl fun ρ _ ↦ by rw [zeroDensityOrder_of_ne_one hne],
          dirichletZeroCount_def, Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_band fun _ _ _ ↦ Nat.cast_nonneg _
      have hk_abs : |(k : ℝ)| ≤ T + 1 := by
        rcases Finset.mem_image.mp hk with ⟨ρ, hρZ, rfl⟩
        rw [hZ_eq, mem_zeroDensityFinset] at hρZ
        have him := abs_le.mp hρZ.2.2.2.2
        rw [abs_le]; constructor <;> linarith [Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im]
      have hlog_mono : Real.log ((q : ℝ) * (|(k : ℝ)| + 4)) ≤ Real.log ((Q : ℝ) * (T + 5)) := by
        refine Real.log_le_log (by positivity) ?_
        have hqQ' : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
        nlinarith [abs_nonneg (k : ℝ)]
      exact hsum_le.trans ((hband χ hprim hne (k : ℝ)).trans
        (mul_le_mul_of_nonneg_left hlog_mono hC_band.le))
    have hI_card : ((I_int q χ).card : ℝ) =
        ((R_res 0 q χ).card : ℝ) + ((R_res 1 q χ).card : ℝ) + ((R_res 2 q χ).card : ℝ) := by
      have hinj : ∀ r : ℤ,
          (((I_int q χ).filter (fun k ↦ k % 3 = r)).image (pick q χ)).card =
            ((I_int q χ).filter (fun k ↦ k % 3 = r)).card := fun r ↦
        Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ by
          rw [← (hpick_mem q χ k₁ (Finset.mem_filter.mp hk₁).1).2,
            ← (hpick_mem q χ k₂ (Finset.mem_filter.mp hk₂).1).2, heq]
      have hd01 : Disjoint ((I_int q χ).filter (fun k ↦ k % 3 = 0))
          ((I_int q χ).filter (fun k ↦ k % 3 = 1)) :=
        Finset.disjoint_left.mpr fun k h0 h1 ↦ by
          linarith [(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h1).2]
      have hd01_2 : Disjoint (((I_int q χ).filter (fun k ↦ k % 3 = 0)) ∪
          ((I_int q χ).filter (fun k ↦ k % 3 = 1)))
          ((I_int q χ).filter (fun k ↦ k % 3 = 2)) :=
        Finset.disjoint_left.mpr fun k h01 h2 ↦ by
          rcases Finset.mem_union.mp h01 with h0 | h1 <;>
            linarith [(Finset.mem_filter.mp ‹_›).2, (Finset.mem_filter.mp h2).2]
      have hunion : ((I_int q χ).filter (fun k ↦ k % 3 = 0)) ∪
          ((I_int q χ).filter (fun k ↦ k % 3 = 1)) ∪
          ((I_int q χ).filter (fun k ↦ k % 3 = 2)) = I_int q χ := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · rintro ((h | h) | h) <;> exact h.1
        · intro hk; have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · exact Or.inl (Or.inl ⟨hk, h0⟩)
          · exact Or.inl (Or.inr ⟨hk, h1⟩)
          · exact Or.inr ⟨hk, h2⟩
      have hcard_nat : (I_int q χ).card =
          (R_res 0 q χ).card + (R_res 1 q χ).card + (R_res 2 q χ).card := by
        dsimp only [R_res]; rw [hinj 0, hinj 1, hinj 2, ← Finset.card_union_of_disjoint hd01,
          ← Finset.card_union_of_disjoint hd01_2, hunion]
      exact_mod_cast hcard_nat
    have hfiber : (zeroDensityCount χ σ T : ℝ) =
        ∑ k ∈ I_int q χ, ∑ ρ ∈ (Z q χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k),
          (zeroDensityOrder χ ρ : ℝ) := by
      rw [zeroDensityCount_def, ← hZ_eq, Nat.cast_sum]
      exact (Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ ↦ ⌊ρ.im⌋)
        (fun ρ hρ ↦ Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
        (fun ρ ↦ (zeroDensityOrder χ ρ : ℝ))).symm
    calc (zeroDensityCount χ σ T : ℝ)
        = ∑ k ∈ I_int q χ, ∑ ρ ∈ (Z q χ).filter (fun ρ ↦ ⌊ρ.im⌋ = k),
            (zeroDensityOrder χ ρ : ℝ) := hfiber
      _ ≤ ∑ _k ∈ I_int q χ, C_band * Real.log ((Q : ℝ) * (T + 5)) := Finset.sum_le_sum hbucket_bd
      _ = C_band * Real.log ((Q : ℝ) * (T + 5)) * ((I_int q χ).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = C_band * Real.log ((Q : ℝ) * (T + 5)) *
            (((R_res 0 q χ).card : ℝ) + ((R_res 1 q χ).card : ℝ) + ((R_res 2 q χ).card : ℝ)) := by
          rw [hI_card]
  have hlogQT5 : Real.log ((Q : ℝ) * (T + 5)) ≤
      (Real.log 6 + 2 * ε⁻¹) * ((Q : ℝ) * T) ^ (ε / 2) := by
    calc Real.log ((Q : ℝ) * (T + 5))
        ≤ Real.log (6 * ((Q : ℝ) * T)) :=
          Real.log_le_log (by positivity) (by nlinarith only [hQ1, hT])
      _ = Real.log 6 + Real.log ((Q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 6 * ((Q : ℝ) * T) ^ (ε / 2) + (ε / 2)⁻¹ * ((Q : ℝ) * T) ^ (ε / 2) :=
          add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num))
            (Real.one_le_rpow hQT1 (by linarith only [hε])))
            (log_le_inv_mul_rpow hQT1 (by linarith only [hε]))
      _ = (Real.log 6 + 2 * ε⁻¹) * ((Q : ℝ) * T) ^ (ε / 2) := by ring
  have hsum_q2Q :
      ∑ q ∈ Finset.Icc 2 Q, modPrimitiveZeroDensitySum q σ T ≤
        3 * C_band * (Real.log 6 + 2 * ε⁻¹) * (C₁ + C₂) *
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε := by
    have h1 :
        ∑ q ∈ Finset.Icc 2 Q, modPrimitiveZeroDensitySum q σ T ≤
          C_band * Real.log ((Q : ℝ) * (T + 5)) *
            ((∑ q ∈ Finset.Icc 2 Q,
              ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
                  (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
                ((R_res 0 q χ).card : ℝ)) +
             (∑ q ∈ Finset.Icc 2 Q,
              ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
                  (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
                ((R_res 1 q χ).card : ℝ)) +
             (∑ q ∈ Finset.Icc 2 Q,
              ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
                  (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
                ((R_res 2 q χ).card : ℝ))) := by
      have hsub_le : ∑ q ∈ Finset.Icc 2 Q, modPrimitiveZeroDensitySum q σ T ≤
          ∑ q ∈ Finset.Icc 2 Q,
            ∑ χ ∈ @Finset.filter (_root_.DirichletCharacter ℂ q) (fun χ ↦ χ.IsPrimitive)
                (Classical.decPred _) (Finset.univ : Finset (_root_.DirichletCharacter ℂ q)),
              C_band * Real.log ((Q : ℝ) * (T + 5)) *
                (((R_res 0 q χ).card : ℝ) + ((R_res 1 q χ).card : ℝ) +
                  ((R_res 2 q χ).card : ℝ)) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
        simp only [modPrimitiveZeroDensitySum, hq1, ↓reduceDIte]
        exact Finset.sum_le_sum fun χ hχ ↦ hcount_le_R q hq χ (by simpa using hχ)
      refine hsub_le.trans_eq ?_
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hlog_nn : 0 ≤ C_band * Real.log ((Q : ℝ) * (T + 5)) :=
      mul_nonneg hC_band.le (Real.log_nonneg (by nlinarith only [hQ1, hT]))
    have hQT_eps : ((Q : ℝ) * T) ^ (ε / 2) * ((Q : ℝ) * T) ^ (ε / 2) = ((Q : ℝ) * T) ^ ε := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc ∑ q ∈ Finset.Icc 2 Q, modPrimitiveZeroDensitySum q σ T
        ≤ C_band * Real.log ((Q : ℝ) * (T + 5)) *
            (3 * ((C₁ + C₂) * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) *
              ((Q : ℝ) * T) ^ (ε / 2))) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hlog_nn)
          linarith only [hR_sum_r 0, hR_sum_r 1, hR_sum_r 2]
      _ ≤ (C_band * ((Real.log 6 + 2 * ε⁻¹) * ((Q : ℝ) * T) ^ (ε / 2))) *
            (3 * ((C₁ + C₂) * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) *
              ((Q : ℝ) * T) ^ (ε / 2))) := by gcongr
      _ = 3 * C_band * (Real.log 6 + 2 * ε⁻¹) * (C₁ + C₂) *
            T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) *
            (((Q : ℝ) * T) ^ (ε / 2) * ((Q : ℝ) * T) ^ (ε / 2)) := by ring
      _ = _ := by rw [hQT_eps]
  rw [primitiveFamilyZeroDensitySum_eq_modOne_add hQ σ T]
  calc (zeroDensityCount (1 : _root_.DirichletCharacter ℂ 1) σ T : ℝ) +
      ∑ q ∈ Finset.Icc 2 Q, modPrimitiveZeroDensitySum q σ T
      ≤ C_one * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε +
        3 * C_band * (Real.log 6 + 2 * ε⁻¹) * (C₁ + C₂) *
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε :=
        add_le_add (hone Q hQ hσ_lo hσ_hi hT) hsum_q2Q
    _ = (C_one + 3 * C_band * (Real.log 6 + 2 * ε⁻¹) * (C₁ + C₂)) *
          T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε := by ring
    _ ≤ C_tot * T * M₀ ^ (4 * (1 - σ) / (3 - 2 * σ)) * ((Q : ℝ) * T) ^ ε := by
        gcongr; exact le_max_right _ _

end PaperLib.DirichletCharacter
