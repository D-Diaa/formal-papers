module

public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.StarkResidueTower

import PaperLib.NumberTheory.ClassFieldHecke.BrauerDescent
import PaperLib.NumberTheory.ClassFieldHecke.StarkZeroBound
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Units

/-!
# Effective Stark Residue Lower Bounds, Galois Towers, and Unramified Sharpness

This module establishes Stark's effective lower bounds on the Dedekind zeta residue
`dedekindZeta_residue L` (Stark 1974, Lemma 4 and Theorem 2), proves explicit effective
Brauer–Siegel theorems for zero-free towers, quadratic-induced towers, odd-degree Galois extensions,
and high-degree Galois extensions (`[L : ℚ] ≥ 8 / ε`), and provides concrete base-case witnesses
and unramified class-field tower sharpness theorems under standard Lean axioms:

1. **Stark zero-isolation radius and effective zero-free bounds** (`\label{subsec:sbl-zero-free}`):
   `starkBrauerRadius`, `starkBrauerZeroFreeLower`, explicit residue lower bounds on zero-free
   intervals, two-sided residue sandwich, and sequence Brauer–Siegel convergence.
2. **Quadratic-induced exceptional zeros and Galois theorems** (`\label{subsec:sbl-galois}`):
   explicit residue bounds for quadratic-induced and bounded-discriminant towers, unconditional
   odd-degree and arbitrary Galois residue bounds (`L : Type u`), and explicit effective
   Brauer–Siegel and `h_L * R_L` power-sandwich bounds for odd-degree and `[L : ℚ] ≥ 8 / ε` fields.
3. **Concrete witnesses and unramified tower sharpness** (`\label{subsec:sbl-witnesses}`):
   witnesses on `ℚ`, `ℚ(i)`, and `ℚ(√-5)`, and sharpness in unramified class-field towers.

## References

* H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, Lemma 4 and Theorem 2.
* S. Lang, *Algebraic Number Theory*, Chapter XVI.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField NumberField.BrauerSiegel NumberField.Hecke
open NumberField.InfinitePlace Polynomial Set TauCeti TauCeti.GlobalNumberFields
open TauCeti.LFunctions
open scoped NumberField Real Topology

namespace NumberField.StarkLagarias

/-! ### Part 1: Private Numerical and Logarithmic Helpers -/

private lemma exp_one_gt_27_div_10_aux : (27 / 10 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_le_three_aux : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

private lemma nat_le_exp_of_pow_aux {n m : ℕ} (h : (n : ℝ) ≤ (27 / 10 : ℝ) ^ m) :
    (n : ℝ) ≤ Real.exp (m : ℝ) := by
  calc (n : ℝ) ≤ (27 / 10 : ℝ) ^ m := h
    _ ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) exp_one_gt_27_div_10_aux.le m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma exp_four_eq_mul : Real.exp 4 = Real.exp 1 * Real.exp 3 := by
  rw [← Real.exp_add]
  norm_num

private lemma log_le_mul_sub_log_aux {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.log t ≤ a * t - Real.log a := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ha ht)
  rw [Real.log_mul ha.ne' ht.ne'] at h
  linarith

private lemma threshold_pos_and_one_lt_exp {ε : ℝ} (hε : 0 < ε) (K : ℝ) (hK : 0 < K) (X : ℝ) :
    0 < min (ε / (4 * Real.log (2 / min 1 ε))) (ε / K) ∧ 1 < Real.exp (max 1 X) := by
  have hpos : 0 < min 1 ε := lt_min zero_lt_one hε
  have hgt1 : 1 < 2 / min 1 ε := by
    rw [one_lt_div hpos]
    linarith [min_le_left 1 ε]
  have hL : 0 < Real.log (2 / min 1 ε) := Real.log_pos hgt1
  exact ⟨lt_min (by positivity) (by positivity),
    Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left 1 X))⟩

private lemma le_log_of_exp_le_aux {M D : ℝ} (h : Real.exp M ≤ D) : M ≤ Real.log D := by
  rw [← Real.log_exp M]
  exact Real.log_le_log (Real.exp_pos M) h

private lemma one_lt_finrank_of_one_lt_discr (L : Type*) [Field L] [NumberField L]
    (hD : (1 : ℝ) < ((discr L).natAbs : ℝ)) :
    1 < Module.finrank ℚ L := by
  by_contra hle1
  have hfin1 : Module.finrank ℚ L = 1 := by
    have hpos := Module.finrank_pos (R := ℚ) (M := L)
    omega
  have hbot_dim : Module.finrank ℚ (⊥ : Subalgebra ℚ L) = Module.finrank ℚ L := by
    rw [(Algebra.botEquiv ℚ L).toLinearEquiv.finrank_eq, Module.finrank_self, hfin1]
  have hbot : (⊥ : Subalgebra ℚ L) = ⊤ :=
    Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hbot_dim)
  let e : ℚ ≃ₐ[ℚ] L :=
    (Algebra.botEquiv ℚ L).symm.trans ((Subalgebra.equivOfEq ⊥ ⊤ hbot).trans Subalgebra.topEquiv)
  have hd_rat : discr L = discr ℚ := (NumberField.discr_eq_discr_of_algEquiv ℚ e).symm
  rw [hd_rat, NumberField.discr_rat] at hD
  norm_num at hD

private lemma log_residue_div_log_discr_le_eps (L : Type*) [Field L] [NumberField L]
    {ε : ℝ} (hε : 0 < ε)
    (hlogD_pos : 0 < Real.log ((discr L).natAbs : ℝ))
    (hM2 : 4 * Real.log 2 / ε ≤ Real.log ((discr L).natAbs : ℝ))
    (hd1 : (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤
      ε / (4 * Real.log (2 / min 1 ε))) :
    Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ) ≤ ε := by
  set α₀ : ℝ := min 1 ε
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hα₀_pos : 0 < α₀ := lt_min zero_lt_one hε
  have hα₀_le1 : α₀ ≤ 1 := min_le_left 1 ε
  have hα₀_leε : α₀ ≤ ε := min_le_right 1 ε
  have h2α_gt1 : 1 < 2 / α₀ := by
    rw [one_lt_div hα₀_pos]
    linarith
  have hL_pos : 0 < Real.log (2 / α₀) := Real.log_pos h2α_gt1
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero L))
  have hlog_ub := Real.log_le_log (dedekindZeta_residue_pos L)
    (starkBrauer_dedekindZeta_residue_le_explicit L α₀ hα₀_pos hα₀_le1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hD_pos, Real.log_pow] at hlog_ub
  rw [div_le_iff₀ hlogD_pos]
  have hterm1 : Real.log 2 ≤ (ε / 4) * Real.log D := by
    linarith [(div_le_iff₀ hε).mp hM2]
  have hterm3 : (n : ℝ) * Real.log (2 / α₀) ≤ (ε / 4) * Real.log D := by
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hlogD_pos).mp hd1) hL_pos.le
    have h3 : (ε / (4 * Real.log (2 / α₀))) * Real.log D * Real.log (2 / α₀) =
        (ε / 4) * Real.log D := by field_simp [hL_pos.ne']
    linarith
  have hterm2 : D.log * (α₀ / 2) ≤ (ε / 2) * Real.log D := by nlinarith
  linarith

private lemma abs_classRegRatio_sub_one_le_three_mul (L : Type*) [Field L] [NumberField L]
    {ε : ℝ} (hD_gt1 : (1 : ℝ) < ((discr L).natAbs : ℝ))
    (hres : |Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ)| ≤ ε)
    (hd20 : (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤ ε / 20) :
    |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  have hD_nat : 1 < (discr L).natAbs := by exact_mod_cast hD_gt1
  set D : ℝ := ((discr L).natAbs : ℝ)
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  rw [starkBrauer_classRegRatio_sub_one_eq L hD_nat]
  have hsplit :
      2 * (Real.log (dedekindZeta_residue L) + Real.log (Units.torsionOrder L : ℝ) -
        (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D =
      2 * (Real.log (dedekindZeta_residue L) / Real.log D) +
      2 * ((Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D) := by ring
  rw [hsplit]
  have hsig_le :
      |(Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hlogD_pos]
    have h2 : |Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
        (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)| / Real.log D ≤
        10 * ((Module.finrank ℚ L : ℝ) / Real.log D) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (starkBrauer_abs_torsion_sig_le L) hlogD_pos.le
    linarith
  have htri := abs_add_le
    (2 * (Real.log (dedekindZeta_residue L) / Real.log D))
    (2 * ((Real.log (Units.torsionOrder L : ℝ) - (nrRealPlaces L : ℝ) * Real.log 2 -
      (nrComplexPlaces L : ℝ) * Real.log (2 * Real.pi)) / Real.log D))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

/-! ### Part 2: Stark Zero-Isolation Radius and Effective Zero-Free Bounds (Case A) -/

/-- Stark's logarithmic zero-isolation half-width `1 / (4 * log |d_L|)`. -/
def starkBrauerRadius (L : Type*) [Field L] [NumberField L] : ℝ :=
  1 / (4 * Real.log ((discr L).natAbs : ℝ))

/-- Definitional formula for `starkBrauerRadius`. -/
theorem starkBrauer_radius_def (L : Type*) [Field L] [NumberField L] :
    starkBrauerRadius L = 1 / (4 * Real.log ((discr L).natAbs : ℝ)) :=
  rfl

/-- On `ℚ`, `|d_ℚ| = 1`, so `starkBrauerRadius ℚ = 0`. -/
@[simp]
theorem starkBrauer_radius_rat : starkBrauerRadius ℚ = 0 := by
  simp [starkBrauerRadius]

/-- On `ℚ(i) = CyclotomicField 4 ℚ`, the Stark radius equals `1 / (4 * log 4)`. -/
@[simp]
theorem starkBrauer_radius_cyclotomicFour :
    starkBrauerRadius (CyclotomicField 4 ℚ) = 1 / (4 * Real.log 4) := by
  rw [starkBrauer_radius_def, NumberField.WorkedExamples.natAbs_discr_cyclotomicField_four]
  norm_num

/-- Strict positivity of `starkBrauerRadius L` whenever `[L : ℚ] > 1`. -/
theorem starkBrauer_radius_pos (L : Type*) [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    0 < starkBrauerRadius L := by
  rw [starkBrauer_radius_def]
  have hlog := one_lt_log_natAbs_discr_of_one_lt_finrank h
  positivity

/-- For `[L : ℚ] > 1`, `starkBrauerRadius L < 1 / 4`. -/
theorem starkBrauer_radius_lt_quarter (L : Type*) [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    starkBrauerRadius L < 1 / 4 := by
  rw [starkBrauer_radius_def]
  have hlog := one_lt_log_natAbs_discr_of_one_lt_finrank h
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma exp_stark_window_le (L : Type*) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L) (t : ℝ) (ht : t ≤ starkBrauerRadius L) :
    Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ)) - 3) ≤
      Real.exp (-6 * t *
        (309 * (Module.finrank ℚ L : ℝ) + 2 * Real.log ((discr L).natAbs : ℝ))) := by
  set logD : ℝ := Real.log ((discr L).natAbs : ℝ)
  have hlog_pos : 0 < logD := zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  rw [starkBrauer_radius_def] at ht
  refine Real.exp_le_exp.mpr ?_
  have h1 : 6 * t * (309 * (Module.finrank ℚ L : ℝ) + 2 * logD) ≤
      6 * (1 / (4 * logD)) * (309 * (Module.finrank ℚ L : ℝ) + 2 * logD) := by
    have hpos : 0 ≤ 309 * (Module.finrank ℚ L : ℝ) + 2 * logD := by positivity
    nlinarith
  have h2 : 6 * (1 / (4 * logD)) * (309 * (Module.finrank ℚ L : ℝ) + 2 * logD) =
      (927 / 2 : ℝ) * ((Module.finrank ℚ L : ℝ) / logD) + 3 := by
    field_simp [hlog_pos.ne']
    ring
  have hnn : 0 ≤ (Module.finrank ℚ L : ℝ) / logD := by positivity
  linarith

/-- Stark's explicit zero-free residue lower envelope
`(1 / (8 * e^4 * log |d_L|)) * exp(-464 * ([L : ℚ] / log |d_L|))`. -/
def starkBrauerZeroFreeLower (L : Type*) [Field L] [NumberField L] : ℝ :=
  (1 / (8 * Real.exp 4 * Real.log ((discr L).natAbs : ℝ))) *
    Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ)))

/-- Definitional formula for `starkBrauerZeroFreeLower`. -/
theorem starkBrauer_zeroFreeLower_def (L : Type*) [Field L] [NumberField L] :
    starkBrauerZeroFreeLower L =
      (1 / (8 * Real.exp 4 * Real.log ((discr L).natAbs : ℝ))) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ))) :=
  rfl

/-- On `ℚ`, `starkBrauerZeroFreeLower ℚ = 0`. -/
@[simp]
theorem starkBrauer_zeroFreeLower_rat : starkBrauerZeroFreeLower ℚ = 0 := by
  simp [starkBrauerZeroFreeLower]

/-- Strict positivity of `starkBrauerZeroFreeLower L` whenever `[L : ℚ] > 1`. -/
theorem starkBrauer_zeroFreeLower_pos (L : Type*) [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    0 < starkBrauerZeroFreeLower L := by
  rw [starkBrauer_zeroFreeLower_def]
  have hlog_pos : 0 < Real.log ((discr L).natAbs : ℝ) :=
    zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank h)
  positivity

/-- Uniform Minkowski lower bound on `starkBrauerZeroFreeLower L` for `[L : ℚ] > 1`:
`exp(-1863) / log |d_L| ≤ starkBrauerZeroFreeLower L`. -/
theorem starkBrauer_zeroFreeLower_ge_minkowski (L : Type*) [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    Real.exp (-1863) / Real.log ((discr L).natAbs : ℝ) ≤ starkBrauerZeroFreeLower L := by
  rw [starkBrauer_zeroFreeLower_def]
  set logD : ℝ := Real.log ((discr L).natAbs : ℝ)
  have hlog_pos : 0 < logD := zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank h)
  have hdeg : (Module.finrank ℚ L : ℝ) / logD ≤ 4 :=
    (div_le_iff₀ hlog_pos).mpr (by linarith [finrank_le_four_mul_log_natAbs_discr h])
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    simpa using nat_le_exp_of_pow_aux (n := 8) (m := 3) (by norm_num)
  have h8e4 : 8 * Real.exp 4 ≤ Real.exp 7 := by
    calc 8 * Real.exp 4 ≤ Real.exp 3 * Real.exp 4 :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp 7 := by
          rw [← Real.exp_add]
          norm_num
  have hpre : Real.exp (-7) / logD ≤ 1 / (8 * Real.exp 4 * logD) := by
    rw [Real.exp_neg, div_eq_inv_mul, one_div, mul_comm (8 * Real.exp 4) logD, mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h8e4) (by positivity)
  have hexp : Real.exp (-1856) ≤ Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / logD)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-1863) / logD
      = (Real.exp (-7) / logD) * Real.exp (-1856) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        norm_num
    _ ≤ (1 / (8 * Real.exp 4 * logD)) *
          Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / logD)) :=
        mul_le_mul hpre hexp (by positivity) (by positivity)

/-- **Effective residue lower bound on a zero-free interval `[1 - α, 1)`**: for any number field
`L` and `α ∈ (0, 1 / 4]`, if `dedekindZetaCont L` has no real zero in `Set.Ico (1 - α) 1`, then
`(α / (2 * e)) * exp(-6 * α * (309 * [L : ℚ] + 2 * log |d_L|)) ≤ κ_L`. -/
theorem starkBrauer_residue_lower_of_zeroFree_Ico (L : Type*) [Field L] [NumberField L]
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 4)
    (hno : ∀ β ∈ Set.Ico (1 - α) 1, dedekindZetaCont L (β : ℂ) ≠ 0) :
    (α / (2 * Real.exp 1)) *
        Real.exp (-6 * α *
          (309 * (Module.finrank ℚ L : ℝ) + 2 * Real.log ((discr L).natAbs : ℝ))) ≤
      dedekindZeta_residue L := by
  have hneg : (dedekindZetaCont L ((1 - α : ℝ) : ℂ)).re ≤ 0 :=
    (dedekindZetaCont_real_neg_of_no_zero hα₀ (by linarith) (fun β h1 h2 ↦ hno β ⟨h1, h2⟩)).le
  have hSL := starkBrauer_siegel_lang_exp_lower L (β := 1 - α) (by linarith) (by linarith) hneg
  have hsub : 1 - (1 - α) = α := by ring
  rwa [hsub] at hSL

/-- **Stark's Lemma 4 (Case A: Zero-Free Stark Interval)**: if `[L : ℚ] > 1` and
`dedekindZetaCont L` has no real zero in `Set.Ico (1 - starkBrauerRadius L) 1`, then
`starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L`. -/
theorem starkBrauer_residue_lower_stark_interval (L : Type*) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L)
    (hno : ∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) :
    starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L := by
  have hα_pos := starkBrauer_radius_pos L hL
  have hlow := starkBrauer_residue_lower_of_zeroFree_Ico L (starkBrauerRadius L)
    hα_pos (starkBrauer_radius_lt_quarter L hL).le hno
  set logD : ℝ := Real.log ((discr L).natAbs : ℝ)
  have hlog_pos : 0 < logD := zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  have hexp_le := exp_stark_window_le L hL (starkBrauerRadius L) le_rfl
  rw [starkBrauer_zeroFreeLower_def]
  have hrew_lhs :
      (1 / (8 * Real.exp 4 * logD)) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / logD)) =
      (starkBrauerRadius L / (2 * Real.exp 1)) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / logD) - 3) := by
    rw [starkBrauer_radius_def]
    change (1 / (8 * Real.exp 4 * logD)) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / logD)) =
      ((1 / (4 * logD)) / (2 * Real.exp 1)) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / logD) - 3)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, exp_four_eq_mul]
    field_simp [hlog_pos.ne', (Real.exp_pos 1).ne', (Real.exp_pos 3).ne']
    ring
  rw [hrew_lhs]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hlow

/-- **Two-sided residue sandwich pairing Stark's zero-free lower bound with
`exists_dedekindZeta_residue_le`**: there exists a universal constant `M₁ ≥ 1` such that every
number field `L` with `[L : ℚ] > 1` and no real zero in `Set.Ico (1 - starkBrauerRadius L) 1`
satisfies `starkBrauerZeroFreeLower L ≤ κ_L ≤ 2 * |d_L|^(α / 2) * (2 * M₁ / α)^[L : ℚ]` for all
`α ∈ (0, 1]`. -/
theorem starkBrauer_zeroFree_residue_sandwich :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧
      ∀ (L : Type*) [Field L] [NumberField L],
        1 < Module.finrank ℚ L →
        (∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) →
        ∀ α : ℝ, 0 < α → α ≤ 1 →
          starkBrauerZeroFreeLower L ≤ dedekindZeta_residue L ∧
            dedekindZeta_residue L ≤
              2 * ((discr L).natAbs : ℝ) ^ (α / 2) * (2 * M₁ / α) ^ Module.finrank ℚ L := by
  obtain ⟨M₁, hM₁, hup⟩ := exists_dedekindZeta_residue_le
  exact ⟨M₁, hM₁, fun L _ _ hL hno _ hα hα1 ↦
    ⟨starkBrauer_residue_lower_stark_interval L hL hno, hup L hα hα1⟩⟩

/-- **Explicit two-sided effective bound on `|log κ_L / log |d_L||` in the Stark zero-free
regime**: for every `ε > 0`, explicit closed-form thresholds `δ_zf(ε) > 0` and `D_zf(ε) > 1`
bound `|log κ_L / log |d_L|| ≤ ε` whenever `ζ_L` has no zero in `[1 - starkBrauerRadius L, 1)`. -/
theorem starkBrauer_zeroFree_two_sided_log_residue (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 1856)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (7 + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type*) [Field L] [NumberField L],
        1 < Module.finrank ℚ L →
        D₀ ≤ ((discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤ δ₀ →
        (∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1, dedekindZetaCont L (β : ℂ) ≠ 0) →
        |Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ)| ≤ ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1⟩ := threshold_pos_and_one_lt_exp hε 1856 (by norm_num)
    (max (4 * Real.log 2 / ε) (4 * (7 + |Real.log (ε / 4)|) / ε))
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ hL hD_ge hd_le hno ↦ ?_⟩
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hlogD_geM := le_log_of_exp_le_aux hD_ge
  have hlogD_ge1 : 1 ≤ Real.log D := (le_max_left _ _).trans hlogD_geM
  have hlogD_pos : 0 < Real.log D := zero_lt_one.trans_le hlogD_ge1
  refine abs_le.mpr ⟨?_, log_residue_div_log_discr_le_eps L hε hlogD_pos
    (((le_max_left _ _).trans (le_max_right _ _)).trans hlogD_geM)
    (hd_le.trans (min_le_left _ _))⟩
  have hlow := starkBrauer_residue_lower_stark_interval L hL hno
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    simpa using nat_le_exp_of_pow_aux (n := 8) (m := 3) (by norm_num)
  have h8e4 : 8 * Real.exp 4 ≤ Real.exp 7 := by
    calc 8 * Real.exp 4 ≤ Real.exp 3 * Real.exp 4 :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp 7 := by
          rw [← Real.exp_add]
          norm_num
  have hzfl_ge :
      (Real.exp (-7) / Real.log D) * Real.exp (-464 * ((n : ℝ) / Real.log D)) ≤
        starkBrauerZeroFreeLower L := by
    rw [starkBrauer_zeroFreeLower_def]
    have hpre : Real.exp (-7) / Real.log D ≤ 1 / (8 * Real.exp 4 * Real.log D) := by
      rw [Real.exp_neg, div_eq_inv_mul, one_div, mul_comm (8 * Real.exp 4) (Real.log D), mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h8e4) (by positivity)
    exact mul_le_mul_of_nonneg_right hpre (by positivity)
  have hlog_lb := Real.log_le_log (by positivity) (hzfl_ge.trans hlow)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (Real.exp_pos _).ne' hlogD_pos.ne', Real.log_exp, Real.log_exp] at hlog_lb
  have hll := log_le_mul_sub_log_aux (a := ε / 4) (t := Real.log D) (by positivity) hlogD_pos
  have habs_log : -|Real.log (ε / 4)| ≤ Real.log (ε / 4) := neg_abs_le _
  rw [le_div_iff₀ hlogD_pos]
  have hM3 : 4 * (7 + |Real.log (ε / 4)|) / ε ≤ Real.log D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogD_geM
  have hterm1 : 7 + |Real.log (ε / 4)| ≤ (ε / 4) * Real.log D := by
    linarith [(div_le_iff₀ hε).mp hM3]
  have hd2 : (n : ℝ) / Real.log D ≤ ε / 1856 := hd_le.trans (min_le_right _ _)
  have h464 : 464 * ((n : ℝ) / Real.log D) ≤ ε / 4 := by linarith
  have hmul_ge : 464 * ((n : ℝ) / Real.log D) ≤ 464 * ((n : ℝ) / Real.log D) * Real.log D :=
    le_mul_of_one_le_right (by positivity) hlogD_ge1
  have hterm3 : 464 * ((n : ℝ) / Real.log D) * Real.log D ≤ (ε / 4) * Real.log D :=
    mul_le_mul_of_nonneg_right h464 hlogD_pos.le
  have hnn : 0 ≤ (ε / 4) * Real.log D := by positivity
  linarith

/-- **Effective sequence Brauer–Siegel theorem without exceptional zeros**: along any sequence
`(L k)` of number fields with `|d_{L k}| → ∞`, `[L k : ℚ] / log |d_{L k}| → 0`, and eventually no
real zero in `Set.Ico (1 - starkBrauerRadius (L k)) 1`,
`starkBrauerClassRegRatio (L k) → 1`. -/
theorem starkBrauer_zeroFree_brauerSiegel_effective {L : ℕ → Type*}
    [∀ k, Field (L k)] [∀ k, NumberField (L k)]
    (hD : Tendsto (fun k ↦ ((discr (L k)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
      Real.log ((discr (L k)).natAbs : ℝ)) atTop (𝓝 0))
    (hno : ∀ᶠ k in atTop,
      ∀ β ∈ Set.Ico (1 - starkBrauerRadius (L k)) 1, dedekindZetaCont (L k) (β : ℂ) ≠ 0) :
    Tendsto (fun k ↦ starkBrauerClassRegRatio (L k)) atTop (𝓝 1) := by
  rw [(starkBrauer_tendsto_classRegRatio_one_iff hD hd), Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨hδ₀_pos, _, hbound⟩ := starkBrauer_zeroFree_two_sided_log_residue (ε / 2) (half_pos hε)
  set α₀ : ℝ := min 1 (ε / 2)
  set δ₀ : ℝ := min ((ε / 2) / (4 * Real.log (2 / α₀))) ((ε / 2) / 1856)
  set D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / (ε / 2))
    (4 * (7 + |Real.log ((ε / 2) / 4)|) / (ε / 2))))
  have hev : ∀ᶠ k in atTop,
      max D₀ 2 ≤ ((discr (L k)).natAbs : ℝ) ∧
      (Module.finrank ℚ (L k) : ℝ) / Real.log ((discr (L k)).natAbs : ℝ) ≤ δ₀ ∧
      (∀ β ∈ Set.Ico (1 - starkBrauerRadius (L k)) 1, dedekindZetaCont (L k) (β : ℂ) ≠ 0) := by
    filter_upwards [hD.eventually_ge_atTop (max D₀ 2), hd.eventually (gt_mem_nhds hδ₀_pos), hno]
      with k hkD hkd hkno
    exact ⟨hkD, hkd.le, hkno⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hkD, hkd, hkno⟩ := hN k hk
  have hk_deg := one_lt_finrank_of_one_lt_discr (L k) (by linarith [le_max_right D₀ 2])
  rw [Real.dist_eq, sub_zero]
  exact (hbound (L k) hk_deg ((le_max_left D₀ 2).trans hkD) hkd hkno).trans_lt (half_lt_self hε)

/-! ### Part 3: Quadratic-Induced Exceptional Zeros and Effective Galois Theorems -/

/-- **Stark's Residue Lower Bound with Quadratic-Induced Exceptional Zero (Case B)**:
if `[L : ℚ] > 1` and every real zero of `dedekindZetaCont L` in
`Set.Ico (1 - starkBrauerRadius L) 1` arises from a quadratic intermediate field `F` of `L`, then
`(1 / (11200000 * e^4)) * min (1 / log |d_L|) (|d_L|^(-2 / [L : ℚ])) *
  exp(-464 * [L : ℚ] / log |d_L|) ≤ κ_L`. -/
theorem starkBrauer_residue_lower_quad_induced (L : Type*) [Field L] [NumberField L]
    (hL : 1 < Module.finrank ℚ L)
    (hquad : ∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1,
      dedekindZetaCont L (β : ℂ) = 0 →
      ∃ F : IntermediateField ℚ L,
        Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0) :
    (1 / (11200000 * Real.exp 4)) *
        min (1 / Real.log ((discr L).natAbs : ℝ))
          (((discr L).natAbs : ℝ) ^ (-(2 / (Module.finrank ℚ L : ℝ)))) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ))) ≤
      dedekindZeta_residue L := by
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hlog_pos : 0 < Real.log D := zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  by_cases hex : ∃ β ∈ Set.Ico (1 - starkBrauerRadius L) 1, dedekindZetaCont L (β : ℂ) = 0
  · obtain ⟨β, ⟨hβ_lo, hβ_hi⟩, hζL⟩ := hex
    obtain ⟨F, hF2, hζF⟩ := hquad β ⟨hβ_lo, hβ_hi⟩ hζL
    have hrad_lt := starkBrauer_radius_lt_quarter L hL
    have hgap := starkBrauer_tower_zero_gap_rpow F L hF2 (by linarith) hβ_hi hζF
    rw [starkBrauer_quadTowerGap_def] at hgap
    have hSL := starkBrauer_siegel_lang_exp_lower L (by linarith) hβ_hi
      (by rw [hζL, Complex.zero_re])
    have hexp_le := exp_stark_window_le L hL (1 - β) (by linarith)
    have hpre :
        (1 / (11200000 * Real.exp 4)) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) *
          Real.exp (-464 * ((n : ℝ) / Real.log D)) =
        (((1 / 5600000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ))))) /
          (2 * Real.exp 1)) *
          Real.exp (-464 * ((n : ℝ) / Real.log D) - 3) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, exp_four_eq_mul]
      field_simp [(Real.exp_pos 1).ne', (Real.exp_pos 3).ne']
      ring
    rw [hpre]
    have hgap_min : (1 / 5600000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) ≤ 1 - β :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hgap
    exact (mul_le_mul (div_le_div_of_nonneg_right hgap_min (by positivity)) hexp_le
      (by positivity) (by positivity)).trans hSL
  · push Not at hex
    have hzf := starkBrauer_residue_lower_stark_interval L hL hex
    rw [starkBrauer_zeroFreeLower_def] at hzf
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hzf
    calc (1 / (11200000 * Real.exp 4)) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ))))
        ≤ (1 / (11200000 * Real.exp 4)) * (1 / Real.log D) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (1 / (8 * Real.exp 4)) * (1 / Real.log D) := by
          gcongr
          norm_num
      _ = 1 / (8 * Real.exp 4 * Real.log D) := by ring

/-- **Effective residue lower bound for towers with bounded quadratic subfield discriminant
`B₀`**: when any real zero in `Set.Ico (1 - starkBrauerRadius L) 1` comes from a quadratic
subfield `F ⊆ L` with `|d_F| ≤ B₀` (`1 ≤ B₀`), we obtain an explicit effective bound in `B₀`. -/
theorem starkBrauer_residue_lower_bounded_quad_discr (L : Type*) [Field L] [NumberField L]
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) (hL : 1 < Module.finrank ℚ L)
    (hquad : ∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1,
      dedekindZetaCont L (β : ℂ) = 0 →
      ∃ F : IntermediateField ℚ L,
        Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
        ((discr F).natAbs : ℝ) ≤ B₀) :
    (1 / (11200000 * Real.exp 4)) *
        min (1 / Real.log ((discr L).natAbs : ℝ)) (1 / B₀) *
        Real.exp (-464 * ((Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ))) ≤
      dedekindZeta_residue L := by
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hlog_pos : 0 < Real.log D := zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  by_cases hex : ∃ β ∈ Set.Ico (1 - starkBrauerRadius L) 1, dedekindZetaCont L (β : ℂ) = 0
  · obtain ⟨β, ⟨hβ_lo, hβ_hi⟩, hζL⟩ := hex
    obtain ⟨F, hF2, hζF, hFB₀⟩ := hquad β ⟨hβ_lo, hβ_hi⟩ hζL
    have hrad_lt := starkBrauer_radius_lt_quarter L hL
    have hDF_pos : (0 : ℝ) < ((discr F).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
    have hgapB₀ : 1 / (5600000 * B₀) ≤ 1 - β :=
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hFB₀ (by norm_num))).trans
          (starkBrauer_quad_zero_gap_inv_discr F hF2 (by linarith) hβ_hi hζF)
    have hSL := starkBrauer_siegel_lang_exp_lower L (by linarith) hβ_hi
      (by rw [hζL, Complex.zero_re])
    have hexp_le := exp_stark_window_le L hL (1 - β) (by linarith)
    have hpre :
        (1 / (11200000 * Real.exp 4)) * min (1 / Real.log D) (1 / B₀) *
          Real.exp (-464 * ((n : ℝ) / Real.log D)) =
        (((1 / 5600000 : ℝ) * min (1 / Real.log D) (1 / B₀)) / (2 * Real.exp 1)) *
          Real.exp (-464 * ((n : ℝ) / Real.log D) - 3) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, exp_four_eq_mul]
      field_simp [(Real.exp_pos 1).ne', (Real.exp_pos 3).ne']
      ring
    rw [hpre]
    have hgap_min : (1 / 5600000 : ℝ) * min (1 / Real.log D) (1 / B₀) ≤ 1 - β := by
      calc (1 / 5600000 : ℝ) * min (1 / Real.log D) (1 / B₀)
          ≤ (1 / 5600000 : ℝ) * (1 / B₀) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ = 1 / (5600000 * B₀) := by ring
        _ ≤ 1 - β := hgapB₀
    exact (mul_le_mul (div_le_div_of_nonneg_right hgap_min (by positivity)) hexp_le
      (by positivity) (by positivity)).trans hSL
  · push Not at hex
    have hzf := starkBrauer_residue_lower_stark_interval L hL hex
    rw [starkBrauer_zeroFreeLower_def] at hzf
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hzf
    calc (1 / (11200000 * Real.exp 4)) * min (1 / Real.log D) (1 / B₀)
        ≤ (1 / (11200000 * Real.exp 4)) * (1 / Real.log D) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (1 / (8 * Real.exp 4)) * (1 / Real.log D) := by
          gcongr
          norm_num
      _ = 1 / (8 * Real.exp 4 * Real.log D) := by ring

/-- **Two-sided effective bound on `|log κ_L / log |d_L||` under bounded quadratic base
discriminant `B₀`**: for every `B₀ ≥ 1` and `ε > 0`, explicit closed-form thresholds `δ > 0` and
`D₀ > 1` guarantee `|log κ_L / log |d_L|| ≤ ε`. -/
theorem starkBrauer_bounded_quad_two_sided_log_residue (B₀ ε : ℝ) (hB₀ : 1 ≤ B₀) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 1856)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (21 + Real.log B₀ + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type*) [Field L] [NumberField L],
        1 < Module.finrank ℚ L →
        D₀ ≤ ((discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤ δ₀ →
        (∀ β ∈ Set.Ico (1 - starkBrauerRadius L) 1,
          dedekindZetaCont L (β : ℂ) = 0 →
          ∃ F : IntermediateField ℚ L,
            Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
            ((discr F).natAbs : ℝ) ≤ B₀) →
        |Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ)| ≤ ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1⟩ := threshold_pos_and_one_lt_exp hε 1856 (by norm_num)
    (max (4 * Real.log 2 / ε) (4 * (21 + Real.log B₀ + |Real.log (ε / 4)|) / ε))
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ hL hD_ge hd_le hquad ↦ ?_⟩
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hlogD_geM := le_log_of_exp_le_aux hD_ge
  have hlogD_ge1 : 1 ≤ Real.log D := (le_max_left _ _).trans hlogD_geM
  have hlogD_pos : 0 < Real.log D := zero_lt_one.trans_le hlogD_ge1
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le hB₀
  refine abs_le.mpr ⟨?_, log_residue_div_log_discr_le_eps L hε hlogD_pos
    (((le_max_left _ _).trans (le_max_right _ _)).trans hlogD_geM)
    (hd_le.trans (min_le_left _ _))⟩
  have hlow := starkBrauer_residue_lower_bounded_quad_discr L B₀ hB₀ hL hquad
  have h11e6 : 11200000 * Real.exp 4 ≤ Real.exp 21 := by
    have h17 : (11200000 : ℝ) ≤ Real.exp 17 := by
      simpa using nat_le_exp_of_pow_aux (n := 11200000) (m := 17) (by norm_num)
    calc 11200000 * Real.exp 4 ≤ Real.exp 17 * Real.exp 4 :=
          mul_le_mul_of_nonneg_right h17 (Real.exp_pos _).le
      _ = Real.exp 21 := by
          rw [← Real.exp_add]
          norm_num
  have hmin_ge : 1 / (B₀ * Real.log D) ≤ min (1 / Real.log D) (1 / B₀) :=
    le_min (one_div_le_one_div_of_le hlogD_pos (le_mul_of_one_le_left hlogD_pos.le hB₀))
      (one_div_le_one_div_of_le hB₀_pos (le_mul_of_one_le_right hB₀_pos.le hlogD_ge1))
  have hlow2 :
      (Real.exp (-21) / (B₀ * Real.log D)) * Real.exp (-464 * ((n : ℝ) / Real.log D)) ≤
        dedekindZeta_residue L := by
    refine le_trans ?_ hlow
    have hpre : Real.exp (-21) ≤ 1 / (11200000 * Real.exp 4) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) h11e6
    rw [div_eq_mul_one_div (Real.exp (-21)) (B₀ * Real.log D)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hpre hmin_ge (by positivity) (by positivity))
      (by positivity)
  have hlog_lb := Real.log_le_log (by positivity) hlow2
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_mul hB₀_pos.ne' hlogD_pos.ne', Real.log_exp, Real.log_exp] at hlog_lb
  have hll := log_le_mul_sub_log_aux (a := ε / 4) (t := Real.log D) (by positivity) hlogD_pos
  have habs_log : -|Real.log (ε / 4)| ≤ Real.log (ε / 4) := neg_abs_le _
  rw [le_div_iff₀ hlogD_pos]
  have hM3 : 4 * (21 + Real.log B₀ + |Real.log (ε / 4)|) / ε ≤ Real.log D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogD_geM
  have hterm1 : 21 + Real.log B₀ + |Real.log (ε / 4)| ≤ (ε / 4) * Real.log D := by
    linarith [(div_le_iff₀ hε).mp hM3]
  have hd2 : (n : ℝ) / Real.log D ≤ ε / 1856 := hd_le.trans (min_le_right _ _)
  have h464 : 464 * ((n : ℝ) / Real.log D) ≤ ε / 4 := by linarith
  have hmul_ge : 464 * ((n : ℝ) / Real.log D) ≤ 464 * ((n : ℝ) / Real.log D) * Real.log D :=
    le_mul_of_one_le_right (by positivity) hlogD_ge1
  have hterm3 : 464 * ((n : ℝ) / Real.log D) * Real.log D ≤ (ε / 4) * Real.log D :=
    mul_le_mul_of_nonneg_right h464 hlogD_pos.le
  have hnn : 0 ≤ (ε / 4) * Real.log D := by positivity
  linarith

/-- **Effective sequence Brauer–Siegel theorem for towers with bounded quadratic discriminant
`B₀`**: along any sequence `(L k)` with `|d_{L k}| → ∞`, `[L k : ℚ] / log |d_{L k}| → 0`, and
eventually every real zero in `Set.Ico (1 - starkBrauerRadius (L k)) 1` descending to a quadratic
subfield of absolute discriminant at most `B₀`, `starkBrauerClassRegRatio (L k) → 1`. -/
theorem starkBrauer_bounded_quad_brauerSiegel_effective {L : ℕ → Type*}
    [∀ k, Field (L k)] [∀ k, NumberField (L k)] (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (hD : Tendsto (fun k ↦ ((discr (L k)).natAbs : ℝ)) atTop atTop)
    (hd : Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
      Real.log ((discr (L k)).natAbs : ℝ)) atTop (𝓝 0))
    (hquad : ∀ᶠ k in atTop,
      ∀ β ∈ Set.Ico (1 - starkBrauerRadius (L k)) 1,
        dedekindZetaCont (L k) (β : ℂ) = 0 →
        ∃ F : IntermediateField ℚ (L k),
          Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
          ((discr F).natAbs : ℝ) ≤ B₀) :
    Tendsto (fun k ↦ starkBrauerClassRegRatio (L k)) atTop (𝓝 1) := by
  rw [(starkBrauer_tendsto_classRegRatio_one_iff hD hd), Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨hδ₀_pos, _, hbound⟩ :=
    starkBrauer_bounded_quad_two_sided_log_residue B₀ (ε / 2) hB₀ (half_pos hε)
  set α₀ : ℝ := min 1 (ε / 2)
  set δ₀ : ℝ := min ((ε / 2) / (4 * Real.log (2 / α₀))) ((ε / 2) / 1856)
  set D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / (ε / 2))
    (4 * (21 + Real.log B₀ + |Real.log ((ε / 2) / 4)|) / (ε / 2))))
  have hev : ∀ᶠ k in atTop,
      max D₀ 2 ≤ ((discr (L k)).natAbs : ℝ) ∧
      (Module.finrank ℚ (L k) : ℝ) / Real.log ((discr (L k)).natAbs : ℝ) ≤ δ₀ ∧
      (∀ β ∈ Set.Ico (1 - starkBrauerRadius (L k)) 1,
        dedekindZetaCont (L k) (β : ℂ) = 0 →
        ∃ F : IntermediateField ℚ (L k),
          Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
          ((discr F).natAbs : ℝ) ≤ B₀) := by
    filter_upwards [hD.eventually_ge_atTop (max D₀ 2), hd.eventually (gt_mem_nhds hδ₀_pos), hquad]
      with k hkD hkd hkq
    exact ⟨hkD, hkd.le, hkq⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hkD, hkd, hkq⟩ := hN k hk
  have hk_deg := one_lt_finrank_of_one_lt_discr (L k) (by linarith [le_max_right D₀ 2])
  rw [Real.dist_eq, sub_zero]
  exact (hbound (L k) hk_deg ((le_max_left D₀ 2).trans hkD) hkd hkq).trans_lt (half_lt_self hε)

private lemma dedekindZetaCont_eq_of_algEquiv {K₁ : Type*} {K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (e : K₁ ≃ₐ[ℚ] K₂) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaCont K₁ s = dedekindZetaCont K₂ s := by
  have hagree : dedekindZetaMulSubOne K₁ =ᶠ[𝓝 (2 : ℂ)] dedekindZetaMulSubOne K₂ := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0] at hz
      norm_num at hz
    have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hz
      norm_num at hz
    rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaMulSubOne_eq_mul hz0 hz1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz, dedekindZeta_eq_of_algEquiv e z]
  have hmul := analyticOnNhd_dedekindZetaMulSubOne.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_dedekindZetaMulSubOne (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  rw [dedekindZetaMulSubOne_eq_mul hs0 hs1, dedekindZetaMulSubOne_eq_mul hs0 hs1] at hmul
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs1) hmul

private lemma galois_typeZero_real_zero_descent (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : 1 < Module.finrank ℚ L) {β : ℝ}
    (hβ_lo : 1 - 1 / (1223000 * Real.log ((discr L).natAbs : ℝ)) ≤ β) (hβ_hi : β < 1)
    (hζ : dedekindZetaCont L (β : ℂ) = 0) :
    ∃ F : IntermediateField ℚ L,
      Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 := by
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hlog1 : 1 < Real.log D := one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_pos : 0 < Real.log D := zero_lt_one.trans hlog1
  have hn_le : (n : ℝ) ≤ 4 * Real.log D := finrank_le_four_mul_log_natAbs_discr hL
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero L)
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge1
  set B : ℝ := (58 * Real.exp 300) ^ n * D ^ 2
  have hC_ge1 : (1 : ℝ) ≤ 58 * Real.exp 300 := by
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 300)]
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_ge1) (one_le_pow₀ hD_ge1)
  have h58 : 58 * Real.exp 300 ≤ Real.exp 305 := by
    have h5 : (58 : ℝ) ≤ Real.exp 5 := by
      simpa using nat_le_exp_of_pow_aux (n := 58) (m := 5) (by norm_num)
    calc 58 * Real.exp 300 ≤ Real.exp 5 * Real.exp 300 :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = Real.exp 305 := by
          rw [← Real.exp_add]
          norm_num
  have hB_le : B ≤ Real.exp (305 * (n : ℝ) + 2 * Real.log D) := by
    have hD2 : D ^ 2 = Real.exp (2 * Real.log D) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hD_pos]
      norm_cast
    calc (58 * Real.exp 300) ^ n * D ^ 2
        ≤ (Real.exp 305) ^ n * Real.exp (2 * Real.log D) := by
          rw [← hD2]
          gcongr
      _ = Real.exp (305 * (n : ℝ) + 2 * Real.log D) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
  have hlogB : 1 + Real.log B ≤ 1223 * Real.log D := by
    have h1 := Real.log_le_log (by linarith) hB_le
    rw [Real.log_exp] at h1
    linarith
  have hr_ge : 1 / (1223000 * Real.log D) ≤ 1 / (1000 * (1 + Real.log B)) :=
    one_div_le_one_div_of_le (by linarith [Real.log_nonneg hB1]) (by linarith)
  have hord := (atMostOne_real_zero_of_disk_bound hB1
    (fun _ hs ↦ starkBrauer_norm_dedekindZetaMulSubOne_le_explicit L hs)).2 β
    (by linarith) hβ_hi hζ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hβ_deg : 1 - 1 / (n : ℝ) < β := by
    have hlt : 1 / (1223000 * Real.log D) < 1 / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn_pos]
      linarith
    linarith
  obtain ⟨F, hF2, hζF, _⟩ := exists_quadratic_subfield_zero_of_simple_zero L hβ_deg hβ_hi hord
  exact ⟨F, hF2, hζF⟩

/-- **Zero-freeness near `s = 1` for odd-degree Galois extensions**: for every Galois number field
`L / ℚ` (`L : Type u`) with `[L : ℚ] > 1` and `Odd [L : ℚ]`, `dedekindZetaCont L` has no real
zero in `Set.Ico (1 - 1 / (1223000 * log |d_L|)) 1`. -/
theorem starkBrauer_odd_galois_zeroFree.{u} (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : 1 < Module.finrank ℚ L) (hodd : Odd (Module.finrank ℚ L)) :
    ∀ β ∈ Set.Ico (1 - 1 / (1223000 * Real.log ((discr L).natAbs : ℝ))) 1,
      dedekindZetaCont L (β : ℂ) ≠ 0 := by
  intro β ⟨hβ_lo, hβ_hi⟩ hζ
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L' : IntermediateField ℚ ℂ := φ.fieldRange
  let e : L ≃ₐ[ℚ] L' := φ.equivFieldRange
  have : Module.Finite ℚ L' := Module.Finite.equiv e.toLinearEquiv
  have : NumberField L' := ⟨⟩
  have : IsGalois ℚ L' := IsGalois.of_algEquiv e
  have hfin : Module.finrank ℚ L' = Module.finrank ℚ L := e.toLinearEquiv.finrank_eq.symm
  have hdiscr : discr L' = discr L := (NumberField.discr_eq_discr_of_algEquiv L e).symm
  have hlog1 : 1 < Real.log ((discr L).natAbs : ℝ) :=
    one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hβ_pos : 0 < β := by
    have hdiv : 1 / (1223000 * Real.log ((discr L).natAbs : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hζ' : dedekindZetaCont L' (β : ℂ) = 0 := by
    rw [← dedekindZetaCont_eq_of_algEquiv e (by simpa using hβ_pos) (by exact_mod_cast hβ_hi.ne)]
    exact hζ
  have hβ_lo' : 1 - 1 / (1223000 * Real.log ((discr L').natAbs : ℝ)) ≤ β := by rwa [hdiscr]
  obtain ⟨F, hF2, _⟩ := galois_typeZero_real_zero_descent L' (hfin ▸ hL) hβ_lo' hβ_hi hζ'
  have hmul := Module.finrank_mul_finrank ℚ F L'
  rw [hF2, hfin] at hmul
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **Unconditional effective residue lower bound for odd-degree Galois extensions**: for every
Galois number field `L / ℚ` (`L : Type u`) with `[L : ℚ] > 1` and `Odd [L : ℚ]`,
`1 / (25000000 * log |d_L|) ≤ dedekindZeta_residue L`. -/
theorem starkBrauer_odd_galois_residue_lower.{u} (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : 1 < Module.finrank ℚ L) (hodd : Odd (Module.finrank ℚ L)) :
    1 / (25000000 * Real.log ((discr L).natAbs : ℝ)) ≤ dedekindZeta_residue L := by
  set logD : ℝ := Real.log ((discr L).natAbs : ℝ)
  have hlog1 : 1 < logD := one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hlog_pos : 0 < logD := zero_lt_one.trans hlog1
  have hn_le : (Module.finrank ℚ L : ℝ) ≤ 4 * logD := finrank_le_four_mul_log_natAbs_discr hL
  set r_gal : ℝ := 1 / (1223000 * logD)
  have hr_le : r_gal ≤ 1 / 4 := by
    dsimp only [r_gal]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlow := starkBrauer_residue_lower_of_zeroFree_Ico L r_gal (by positivity) hr_le
    (starkBrauer_odd_galois_zeroFree L hL hodd)
  have hexp_ge :
      Real.exp (-1) ≤
        Real.exp (-6 * r_gal * (309 * (Module.finrank ℚ L : ℝ) + 2 * logD)) := by
    refine Real.exp_le_exp.mpr ?_
    have h2 : 6 * r_gal * (309 * (Module.finrank ℚ L : ℝ) + 2 * logD) ≤
        6 * r_gal * (1238 * logD) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 6 * r_gal * (1238 * logD) = 7428 / 1223000 := by
      dsimp only [r_gal]
      field_simp [hlog_pos.ne']
      norm_num
    linarith
  have he2 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith [exp_one_le_three_aux, Real.exp_pos 1]
  have hpre : 1 / (25000000 * logD) ≤ (r_gal / (2 * Real.exp 1)) * Real.exp (-1) := by
    rw [Real.exp_neg]
    dsimp only [r_gal]
    have hrhs : ((1 / (1223000 * logD)) / (2 * Real.exp 1)) * (Real.exp 1)⁻¹ =
        1 / (2446000 * Real.exp 1 * Real.exp 1 * logD) := by ring
    rw [hrhs]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.exp_pos 1])
  exact hpre.trans ((mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans hlow)

/-- **Stark's unconditional effective residue lower bound for arbitrary Galois extensions**:
for every Galois number field `L / ℚ` (`L : Type u`) with `[L : ℚ] > 1`,
`(1 / 110000000) * min (1 / log |d_L|) (|d_L|^(-2 / [L : ℚ])) ≤ dedekindZeta_residue L`. -/
theorem starkBrauer_galois_effective_residue_lower.{u} (L : Type u) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : 1 < Module.finrank ℚ L) :
    (1 / 110000000 : ℝ) *
        min (1 / Real.log ((discr L).natAbs : ℝ))
          (((discr L).natAbs : ℝ) ^ (-(2 / (Module.finrank ℚ L : ℝ)))) ≤
      dedekindZeta_residue L := by
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L' : IntermediateField ℚ ℂ := φ.fieldRange
  let e : L ≃ₐ[ℚ] L' := φ.equivFieldRange
  have : Module.Finite ℚ L' := Module.Finite.equiv e.toLinearEquiv
  have : NumberField L' := ⟨⟩
  have : IsGalois ℚ L' := IsGalois.of_algEquiv e
  have hfin : Module.finrank ℚ L' = Module.finrank ℚ L := e.toLinearEquiv.finrank_eq.symm
  have hdiscr : discr L' = discr L := (NumberField.discr_eq_discr_of_algEquiv L e).symm
  have hres : dedekindZeta_residue L' = dedekindZeta_residue L :=
    (dedekindZeta_residue_eq_of_algEquiv e).symm
  rw [← hres, ← hdiscr, ← hfin]
  have hL' : 1 < Module.finrank ℚ L' := hfin ▸ hL
  set D : ℝ := ((discr L').natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L'
  have hlog1 : 1 < Real.log D := one_lt_log_natAbs_discr_of_one_lt_finrank hL'
  have hlog_pos : 0 < Real.log D := zero_lt_one.trans hlog1
  have hn_le : (n : ℝ) ≤ 4 * Real.log D := finrank_le_four_mul_log_natAbs_discr hL'
  set r_gal : ℝ := 1 / (1223000 * Real.log D)
  have hr_le : r_gal ≤ 1 / 4 := by
    dsimp only [r_gal]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_r : 6 * r_gal * (309 * (n : ℝ) + 2 * Real.log D) ≤ 1 := by
    have h2 : 6 * r_gal * (309 * (n : ℝ) + 2 * Real.log D) ≤ 6 * r_gal * (1238 * Real.log D) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 6 * r_gal * (1238 * Real.log D) = 7428 / 1223000 := by
      dsimp only [r_gal]
      field_simp [hlog_pos.ne']
      norm_num
    linarith
  have he2 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith [exp_one_le_three_aux, Real.exp_pos 1]
  by_cases hex : ∃ β ∈ Set.Ico (1 - r_gal) 1, dedekindZetaCont L' (β : ℂ) = 0
  · obtain ⟨β, ⟨hβ_lo, hβ_hi⟩, hζL'⟩ := hex
    obtain ⟨F, hF2, hζF⟩ := galois_typeZero_real_zero_descent L' hL' hβ_lo hβ_hi hζL'
    have hgap := starkBrauer_tower_zero_gap_rpow F L' hF2 (by linarith) hβ_hi hζF
    rw [starkBrauer_quadTowerGap_def] at hgap
    have hSL := starkBrauer_siegel_lang_exp_lower L' (by linarith) hβ_hi
      (by rw [hζL', Complex.zero_re])
    have hexp_ge :
        Real.exp (-1) ≤ Real.exp (-6 * (1 - β) * (309 * (n : ℝ) + 2 * Real.log D)) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ 309 * (n : ℝ) + 2 * Real.log D := by positivity
      have hle : 6 * (1 - β) * (309 * (n : ℝ) + 2 * Real.log D) ≤
          6 * r_gal * (309 * (n : ℝ) + 2 * Real.log D) := by nlinarith
      linarith
    have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero L'))
    have hpre :
        (1 / 110000000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) ≤
          ((1 - β) / (2 * Real.exp 1)) * Real.exp (-1) := by
      have h1 : (1 / 110000000 : ℝ) ≤ (1 / 5600000 : ℝ) / (2 * Real.exp 1 * Real.exp 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.exp_pos 1]
      have h2 : (1 / 5600000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) ≤ 1 - β :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hgap
      rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
      calc (1 / 110000000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ))))
          ≤ ((1 / 5600000 : ℝ) / (2 * Real.exp 1 * Real.exp 1)) *
              min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right h1 (le_min (by positivity) (by positivity))
        _ = ((1 / 5600000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ))))) /
              (2 * Real.exp 1 * Real.exp 1) := by ring
        _ ≤ (1 - β) / (2 * Real.exp 1 * Real.exp 1) :=
            div_le_div_of_nonneg_right h2 (by positivity)
    exact hpre.trans ((mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans hSL)
  · push Not at hex
    have hlow := starkBrauer_residue_lower_of_zeroFree_Ico L' r_gal (by positivity) hr_le hex
    have hexp_ge :
        Real.exp (-1) ≤ Real.exp (-6 * r_gal * (309 * (n : ℝ) + 2 * Real.log D)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpre :
        (1 / 110000000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) ≤
          (r_gal / (2 * Real.exp 1)) * Real.exp (-1) := by
      have h1 : (1 / 110000000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) ≤
          (1 / 25000000 : ℝ) * (1 / Real.log D) := by
        calc (1 / 110000000 : ℝ) * min (1 / Real.log D) (D ^ (-(2 / (n : ℝ))))
            ≤ (1 / 110000000 : ℝ) * (1 / Real.log D) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ ≤ (1 / 25000000 : ℝ) * (1 / Real.log D) := by
              gcongr
              norm_num
      rw [Real.exp_neg]
      dsimp only [r_gal]
      have hrhs : ((1 / (1223000 * Real.log D)) / (2 * Real.exp 1)) * (Real.exp 1)⁻¹ =
          (1 / (2446000 * Real.exp 1 * Real.exp 1)) * (1 / Real.log D) := by ring
      rw [hrhs]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.exp_pos 1])
    exact hpre.trans ((mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans hlow)

/-- **Stark's effective Brauer–Siegel bound for odd-degree Galois extensions**: for every `ε > 0`,
explicit closed-form thresholds `δ > 0` and `D₀ > 1` guarantee both
`|log κ_L / log |d_L|| ≤ ε` and `|starkBrauerClassRegRatio L - 1| ≤ 3 * ε` for every odd-degree
Galois number field `L / ℚ` (`L : Type u`). -/
theorem starkBrauer_odd_galois_effective_bound.{u} (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 20)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (2 * (18 + |Real.log (ε / 2)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
        Odd (Module.finrank ℚ L) →
        D₀ ≤ ((discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤ δ₀ →
        |Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ)| ≤ ε ∧
          |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1⟩ := threshold_pos_and_one_lt_exp hε 20 (by norm_num)
    (max (4 * Real.log 2 / ε) (2 * (18 + |Real.log (ε / 2)|) / ε))
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ _ hodd hD_ge hd_le ↦ ?_⟩
  set D : ℝ := ((discr L).natAbs : ℝ)
  have hD_gt1 : 1 < D := lt_of_lt_of_le hD₀_gt1 hD_ge
  have hL_gt1 := one_lt_finrank_of_one_lt_discr L hD_gt1
  have hlogD_geM := le_log_of_exp_le_aux hD_ge
  have hlogD_pos : 0 < Real.log D := zero_lt_one.trans_le ((le_max_left _ _).trans hlogD_geM)
  have hres_abs : |Real.log (dedekindZeta_residue L) / Real.log D| ≤ ε := by
    refine abs_le.mpr ⟨?_, log_residue_div_log_discr_le_eps L hε hlogD_pos
      (((le_max_left _ _).trans (le_max_right _ _)).trans hlogD_geM)
      (hd_le.trans (min_le_left _ _))⟩
    have hlow := starkBrauer_odd_galois_residue_lower L hL_gt1 hodd
    have h25e6 : (25000000 : ℝ) ≤ Real.exp 18 := by
      simpa using nat_le_exp_of_pow_aux (n := 25000000) (m := 18) (by norm_num)
    have hlow2 : Real.exp (-18) / Real.log D ≤ dedekindZeta_residue L := by
      refine le_trans ?_ hlow
      rw [Real.exp_neg, div_eq_inv_mul, one_div, mul_comm (25000000 : ℝ) (Real.log D), mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h25e6) (by positivity)
    have hlog_lb := Real.log_le_log (by positivity) hlow2
    rw [Real.log_div (Real.exp_pos _).ne' hlogD_pos.ne', Real.log_exp] at hlog_lb
    have hll := log_le_mul_sub_log_aux (a := ε / 2) (t := Real.log D) (by positivity) hlogD_pos
    have habs_log : -|Real.log (ε / 2)| ≤ Real.log (ε / 2) := neg_abs_le _
    rw [le_div_iff₀ hlogD_pos]
    have hM3 : 2 * (18 + |Real.log (ε / 2)|) / ε ≤ Real.log D :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogD_geM
    have hterm1 : 18 + |Real.log (ε / 2)| ≤ (ε / 2) * Real.log D := by
      linarith [(div_le_iff₀ hε).mp hM3]
    linarith
  exact ⟨hres_abs,
    abs_classRegRatio_sub_one_le_three_mul L hD_gt1 hres_abs (hd_le.trans (min_le_right _ _))⟩

/-- **Stark's Theorem 2 (Effective High-Degree Galois Brauer–Siegel Theorem)**: for every `ε > 0`,
explicit closed-form thresholds `δ > 0` and `D₀ > 1` guarantee both
`|log κ_L / log |d_L|| ≤ ε` and `|starkBrauerClassRegRatio L - 1| ≤ 3 * ε` for every Galois number
field `L / ℚ` (`L : Type u`) with `[L : ℚ] > 1`, `8 / ε ≤ [L : ℚ]`, `|d_L| ≥ D₀`, and
`[L : ℚ] / log |d_L| ≤ δ`. -/
theorem starkBrauer_high_degree_galois_effective_bound.{u} (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 20)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (19 + |Real.log (ε / 4)|) / ε)))
    0 < δ₀ ∧ 1 < D₀ ∧
      ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
        1 < Module.finrank ℚ L →
        8 / ε ≤ (Module.finrank ℚ L : ℝ) →
        D₀ ≤ ((discr L).natAbs : ℝ) →
        (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤ δ₀ →
        |Real.log (dedekindZeta_residue L) / Real.log ((discr L).natAbs : ℝ)| ≤ ε ∧
          |starkBrauerClassRegRatio L - 1| ≤ 3 * ε := by
  intro α₀ δ₀ D₀
  obtain ⟨hδ₀_pos, hD₀_gt1⟩ := threshold_pos_and_one_lt_exp hε 20 (by norm_num)
    (max (4 * Real.log 2 / ε) (4 * (19 + |Real.log (ε / 4)|) / ε))
  refine ⟨hδ₀_pos, hD₀_gt1, fun L _ _ _ hL_gt1 hn_large hD_ge hd_le ↦ ?_⟩
  set D : ℝ := ((discr L).natAbs : ℝ)
  set n : ℕ := Module.finrank ℚ L
  have hD_gt1 : 1 < D := lt_of_lt_of_le hD₀_gt1 hD_ge
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt1
  have hlogD_geM := le_log_of_exp_le_aux hD_ge
  have hlogD_ge1 : 1 ≤ Real.log D := (le_max_left _ _).trans hlogD_geM
  have hlogD_pos : 0 < Real.log D := zero_lt_one.trans_le hlogD_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hres_abs : |Real.log (dedekindZeta_residue L) / Real.log D| ≤ ε := by
    refine abs_le.mpr ⟨?_, log_residue_div_log_discr_le_eps L hε hlogD_pos
      (((le_max_left _ _).trans (le_max_right _ _)).trans hlogD_geM)
      (hd_le.trans (min_le_left _ _))⟩
    have hlow := starkBrauer_galois_effective_residue_lower L hL_gt1
    have h11e7 : (110000000 : ℝ) ≤ Real.exp 19 := by
      simpa using nat_le_exp_of_pow_aux (n := 110000000) (m := 19) (by norm_num)
    have hD_rpow_ge1 : 1 ≤ D ^ (2 / (n : ℝ)) := Real.one_le_rpow hD_gt1.le (by positivity)
    have hmin_ge :
        (1 / Real.log D) * D ^ (-(2 / (n : ℝ))) ≤
          min (1 / Real.log D) (D ^ (-(2 / (n : ℝ)))) := by
      rw [Real.rpow_neg hD_pos.le]
      exact le_min
        ((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hD_rpow_ge1) (by positivity)).trans_eq
          (mul_one _))
        ((mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hlogD_ge1 hlogD_pos.le)
          (by positivity)).trans_eq (one_mul _))
    have hlow2 :
        Real.exp (-19) * (1 / Real.log D) * D ^ (-(2 / (n : ℝ))) ≤
          dedekindZeta_residue L := by
      refine le_trans ?_ hlow
      rw [mul_assoc]
      have hpre : Real.exp (-19) ≤ 1 / 110000000 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h11e7
      exact mul_le_mul hpre hmin_ge (by positivity) (by positivity)
    have hlog_lb := Real.log_le_log (by positivity) hlow2
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp,
      one_div, Real.log_inv, Real.log_rpow hD_pos] at hlog_lb
    have hll := log_le_mul_sub_log_aux (a := ε / 4) (t := Real.log D) (by positivity) hlogD_pos
    have habs_log : -|Real.log (ε / 4)| ≤ Real.log (ε / 4) := neg_abs_le _
    have h2n_le : 2 / (n : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hn_pos]
      linarith [(div_le_iff₀ hε).mp hn_large]
    rw [le_div_iff₀ hlogD_pos]
    have hM3 : 4 * (19 + |Real.log (ε / 4)|) / ε ≤ Real.log D :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogD_geM
    have hterm1 : 19 + |Real.log (ε / 4)| ≤ (ε / 4) * Real.log D := by
      linarith [(div_le_iff₀ hε).mp hM3]
    have hterm2 : D.log * (2 / (n : ℝ)) ≤ (ε / 4) * Real.log D := by
      linarith [mul_le_mul_of_nonneg_left h2n_le hlogD_pos.le]
    have hnn : 0 ≤ (ε / 4) * Real.log D := by positivity
    linarith
  exact ⟨hres_abs,
    abs_classRegRatio_sub_one_le_three_mul L hD_gt1 hres_abs (hd_le.trans (min_le_right _ _))⟩

/-- **Effective two-sided algebraic power sandwich on `h_L * R_L` for high-degree Galois
extensions**: for every `ε > 0`, under the explicit closed-form thresholds of Stark's Theorem 2,
`|d_L|^(1 / 2 - 3 * ε / 2) ≤ (classNumber L : ℝ) * Units.regulator L ≤
  |d_L|^(1 / 2 + 3 * ε / 2)`. -/
theorem starkBrauer_high_degree_galois_rpow_sandwich.{u} (ε : ℝ) (hε : 0 < ε) :
    let α₀ : ℝ := min 1 ε
    let δ₀ : ℝ := min (ε / (4 * Real.log (2 / α₀))) (ε / 20)
    let D₀ : ℝ := Real.exp (max 1 (max (4 * Real.log 2 / ε)
      (4 * (19 + |Real.log (ε / 4)|) / ε)))
    ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
      1 < Module.finrank ℚ L →
      8 / ε ≤ (Module.finrank ℚ L : ℝ) →
      D₀ ≤ ((discr L).natAbs : ℝ) →
      (Module.finrank ℚ L : ℝ) / Real.log ((discr L).natAbs : ℝ) ≤ δ₀ →
      ((discr L).natAbs : ℝ) ^ (1 / 2 - 3 * ε / 2) ≤
          (classNumber L : ℝ) * Units.regulator L ∧
        (classNumber L : ℝ) * Units.regulator L ≤
          ((discr L).natAbs : ℝ) ^ (1 / 2 + 3 * ε / 2) := by
  intro α₀ δ₀ D₀ L _ _ _ hL_gt1 hn_large hD_ge hd_le
  obtain ⟨_, hD₀_gt1, hmain⟩ := starkBrauer_high_degree_galois_effective_bound.{u} ε hε
  have hBS := (hmain L hL_gt1 hn_large hD_ge hd_le).2
  set D : ℝ := ((discr L).natAbs : ℝ)
  have hD_gt1 : 1 < D := lt_of_lt_of_le hD₀_gt1 hD_ge
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt1
  have hlog_sqrt : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hD_pos.le
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt D) := by
    rw [hlog_sqrt]
    exact half_pos (Real.log_pos hD_gt1)
  rw [starkBrauer_classRegRatio_def, abs_le] at hBS
  have hprod_pos : 0 < (classNumber L : ℝ) * Units.regulator L :=
    mul_pos (Nat.cast_pos.mpr (classNumber_pos L)) (Units.regulator_pos L)
  have hlo : (1 / 2 - 3 * ε / 2) * Real.log D ≤
      Real.log ((classNumber L : ℝ) * Units.regulator L) := by
    have h1 := (le_div_iff₀ hlog_sqrt_pos).mp (by linarith [hBS.1] :
      1 - 3 * ε ≤ Real.log ((classNumber L : ℝ) * Units.regulator L) / Real.log (Real.sqrt D))
    rw [hlog_sqrt] at h1
    linarith
  have hhi : Real.log ((classNumber L : ℝ) * Units.regulator L) ≤
      (1 / 2 + 3 * ε / 2) * Real.log D := by
    have h1 := (div_le_iff₀ hlog_sqrt_pos).mp (by linarith [hBS.2] :
      Real.log ((classNumber L : ℝ) * Units.regulator L) / Real.log (Real.sqrt D) ≤ 1 + 3 * ε)
    rw [hlog_sqrt] at h1
    linarith
  rw [Real.rpow_def_of_pos hD_pos, Real.rpow_def_of_pos hD_pos, ← Real.exp_log hprod_pos]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-! ### Part 4: Concrete Witnesses and Unramified Class-Field Tower Sharpness -/

/-- **Concrete base-case witness on `ℚ`**: `dedekindZeta_residue ℚ = 1`, `dedekindZetaCont ℚ`
has no zeros on `(0, 1)`, and `ℚ` simultaneously inhabits both the zero-free lower bound at
`α = 1 / 4` and the explicit residue upper bound at `α = 1`. -/
theorem starkBrauer_witness_rat :
    dedekindZeta_residue ℚ = 1 ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) 1, dedekindZetaCont ℚ (β : ℂ) ≠ 0) ∧
      ((1 / 4 : ℝ) / (2 * Real.exp 1)) * Real.exp (-(927 / 2 : ℝ)) ≤
        dedekindZeta_residue ℚ ∧
      dedekindZeta_residue ℚ ≤ 4 := by
  have hres1 : dedekindZeta_residue ℚ = 1 := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hlim1 : Tendsto (dedekindZetaMulSubOne ℚ) (𝓝[≠] (1 : ℂ))
        (𝓝 (dedekindZeta_residue ℚ : ℂ)) := by
      rw [← dedekindZetaMulSubOne_one (K := ℚ)]
      exact ((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).continuousOn.continuousAt
        (hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}))).tendsto.mono_left
          nhdsWithin_le_nhds
    have hlim2 : Tendsto (dedekindZetaMulSubOne ℚ) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}))]
        with z hz1 hz_pos
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0] at hz_pos
        norm_num at hz_pos
      rw [dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaCont_rat_eq_riemannZeta hz_pos hz1]
    exact_mod_cast tendsto_nhds_unique hlim1 hlim2
  have hno_Ioo : ∀ β ∈ Set.Ioo (0 : ℝ) 1, dedekindZetaCont ℚ (β : ℂ) ≠ 0 :=
    fun β ⟨h0, h1⟩ ↦ dedekindZetaCont_rat_ne_zero_of_Ioo h0 h1
  have hlow := starkBrauer_residue_lower_of_zeroFree_Ico ℚ (1 / 4 : ℝ) (by norm_num) le_rfl
    (fun β ⟨h0, h1⟩ ↦ dedekindZetaCont_rat_ne_zero_of_Ioo (by linarith) h1)
  rw [Module.finrank_self, NumberField.discr_rat] at hlow
  simp only [Nat.cast_one, Int.natAbs_one, Real.log_one, mul_zero, add_zero, mul_one] at hlow
  have hexp_eq : (-6 : ℝ) * (1 / 4 : ℝ) * 309 = -(927 / 2 : ℝ) := by norm_num
  rw [hexp_eq] at hlow
  exact ⟨hres1, hno_Ioo, hlow, hres1.le.trans (by norm_num)⟩

/-- **Concrete Galois witness on the Gaussian rationals `ℚ(i) = CyclotomicField 4 ℚ`**:
positivity of `starkBrauerZeroFreeLower`, strict domination by `dedekindZeta_residue`, and
explicit two-sided bounds `1 / 2 ≤ κ_{ℚ(i)} ≤ 16`. -/
theorem starkBrauer_witness_cyclotomicFour :
    starkBrauerRadius (CyclotomicField 4 ℚ) = 1 / (4 * Real.log 4) ∧
      0 < starkBrauerZeroFreeLower (CyclotomicField 4 ℚ) ∧
      starkBrauerZeroFreeLower (CyclotomicField 4 ℚ) <
        dedekindZeta_residue (CyclotomicField 4 ℚ) ∧
      1 / 2 ≤ dedekindZeta_residue (CyclotomicField 4 ℚ) ∧
      dedekindZeta_residue (CyclotomicField 4 ℚ) ≤ 16 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfin2 : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 4) (by norm_num))]
    decide
  have hd4 : (discr (CyclotomicField 4 ℚ)).natAbs = 4 :=
    NumberField.WorkedExamples.natAbs_discr_cyclotomicField_four
  have hzfl_pos : 0 < starkBrauerZeroFreeLower (CyclotomicField 4 ℚ) :=
    starkBrauer_zeroFreeLower_pos (CyclotomicField 4 ℚ) (by omega)
  set ζ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hζ : IsPrimitiveRoot ζ 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hmin := hζ.minpoly_toInteger_eq_X_sq_add_one
  have hcoe : (hζ.toInteger : CyclotomicField 4 ℚ) = ζ := IsPrimitiveRoot.coe_toInteger hζ
  have hgen : Algebra.adjoin ℚ {(hζ.toInteger : CyclotomicField 4 ℚ)} = ⊤ := by
    rw [hcoe]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrk0 : Units.rank (CyclotomicField 4 ℚ) = 0 :=
    TauCeti.NumberField.GaussianRationals.units_rank_eq_zero hmin hgen
  have hcl1 : classNumber (CyclotomicField 4 ℚ) = 1 :=
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hmin hgen
  have hreg1 : Units.regulator (CyclotomicField 4 ℚ) = 1 :=
    Units.regulator_eq_one_of_rank_eq_zero (CyclotomicField 4 ℚ) hrk0
  have hsig := card_add_two_mul_card_eq_rank (CyclotomicField 4 ℚ)
  rw [hfin2] at hsig
  have hcard :
      nrRealPlaces (CyclotomicField 4 ℚ) + nrComplexPlaces (CyclotomicField 4 ℚ) - 1 = 0 := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact hrk0
  have hr1 : nrRealPlaces (CyclotomicField 4 ℚ) = 0 := by omega
  have hr2 : nrComplexPlaces (CyclotomicField 4 ℚ) = 1 := by omega
  have hw4 : Units.torsionOrder (CyclotomicField 4 ℚ) = 4 := by
    rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hfin2,
      NumberField.WorkedExamples.discr_cyclotomicField_four]
    simp
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have h4sq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4sq, Real.sqrt_sq (by norm_num)]
  have hres_half : 1 / 2 ≤ dedekindZeta_residue (CyclotomicField 4 ℚ) := by
    have habs : |(discr (CyclotomicField 4 ℚ) : ℝ)| = 4 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, hd4]
      norm_num
    rw [dedekindZeta_residue_def, habs, hr1, hr2, hreg1, hcl1, hw4, hsqrt4]
    simp only [pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one]
    linarith [Real.pi_gt_three]
  have hres_le16 : dedekindZeta_residue (CyclotomicField 4 ℚ) ≤ 16 := by
    have hup := starkBrauer_dedekindZeta_residue_le_explicit
      (CyclotomicField 4 ℚ) 1 zero_lt_one le_rfl
    rw [hd4, hfin2, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, hsqrt4] at hup
    linarith
  have hzfl_lt : starkBrauerZeroFreeLower (CyclotomicField 4 ℚ) <
      dedekindZeta_residue (CyclotomicField 4 ℚ) := by
    rw [starkBrauer_zeroFreeLower_def, hd4, hfin2]
    have hlog4_ge1 : (1 : ℝ) ≤ Real.log ((4 : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (exp_one_le_three_aux.trans (by norm_num))
    have he4_ge1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hexp_le1 : Real.exp (-464 * (((2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : (0 : ℝ) < ((2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ) := by positivity
      linarith
    have hpre_le : 1 / (8 * Real.exp 4 * Real.log ((4 : ℕ) : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hprod_le :
        (1 / (8 * Real.exp 4 * Real.log ((4 : ℕ) : ℝ))) *
          Real.exp (-464 * (((2 : ℕ) : ℝ) / Real.log ((4 : ℕ) : ℝ))) ≤ 1 / 8 :=
      (mul_le_mul hpre_le hexp_le1 (by positivity) (by norm_num)).trans_eq (mul_one _)
    linarith
  exact ⟨starkBrauer_radius_cyclotomicFour, hzfl_pos, hzfl_lt, hres_half, hres_le16⟩

/-- **Concrete imaginary quadratic witness on `ℚ(√-5)`**: explicit evaluation of
`starkBrauerRadius`, positivity of `starkBrauerZeroFreeLower`, and `1 / √20 ≤ κ_{ℚ(√-5)}`. -/
theorem starkBrauer_witness_sqrt_neg_five :
    let F := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    starkBrauerRadius F = 1 / (4 * Real.log 20) ∧
      0 < starkBrauerZeroFreeLower F ∧
      1 / Real.sqrt 20 ≤ dedekindZeta_residue F := by
  intro F
  have hsf : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  have hdiscr : discr F = -20 := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf (by decide)]
    norm_num
  have hd20 : (discr F).natAbs = 20 := by
    rw [hdiscr]
    decide
  have hfin2 : Module.finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have htc : IsTotallyComplex F := QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hrad : starkBrauerRadius F = 1 / (4 * Real.log 20) := by
    rw [starkBrauer_radius_def, hd20]
    norm_num
  have hres := starkBrauer_imagQuad_residue_lower F hfin2
  rw [hd20] at hres
  exact ⟨hrad, starkBrauer_zeroFreeLower_pos F (by omega), by simpa using hres⟩

/-- **Hypothesis-sharpness for unramified class-field towers (Golod–Shafarevich regime)**:
along any sequence `(L k)` of extensions of a base field `K₀` (`[K₀ : ℚ] > 1`) with unramified
discriminant scaling `|d_{L k}| = |d_{K₀}|^[L k : K₀]` and `[L k : K₀] → ∞`:
1. The ratio `[L k : ℚ] / log |d_{L k}|` equals the positive constant `[K₀ : ℚ] / log |d_{K₀}|`
   and does not converge to `0`.
2. Any fixed point `β₀ < 1` (such as an inherited real zero of `ζ_{K₀}`) eventually lies
   strictly below `1 - starkBrauerRadius (L k)`, escaping Stark's isolation window. -/
theorem starkBrauer_sharpness_unramified_tower_window
    (K₀ : Type*) [Field K₀] [NumberField K₀] (hK₀ : 1 < Module.finrank ℚ K₀)
    (L : ℕ → Type*) [∀ k, Field (L k)] [∀ k, NumberField (L k)] [∀ k, Algebra K₀ (L k)]
    (hunram : ∀ k, (discr (L k)).natAbs = (discr K₀).natAbs ^ Module.finrank K₀ (L k))
    (htower : Tendsto (fun k ↦ Module.finrank K₀ (L k)) atTop atTop)
    {β₀ : ℝ} (hβ₀_hi : β₀ < 1) :
    (∀ k, (Module.finrank ℚ (L k) : ℝ) / Real.log ((discr (L k)).natAbs : ℝ) =
      (Module.finrank ℚ K₀ : ℝ) / Real.log ((discr K₀).natAbs : ℝ)) ∧
    ¬ Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
      Real.log ((discr (L k)).natAbs : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, β₀ ∉ Set.Ico (1 - starkBrauerRadius (L k)) 1) := by
  have hlogK₀_pos : 0 < Real.log ((discr K₀).natAbs : ℝ) :=
    zero_lt_one.trans (one_lt_log_natAbs_discr_of_one_lt_finrank hK₀)
  have hdegK₀_pos : (0 : ℝ) < (Module.finrank ℚ K₀ : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hratio_eq : ∀ k, (Module.finrank ℚ (L k) : ℝ) / Real.log ((discr (L k)).natAbs : ℝ) =
      (Module.finrank ℚ K₀ : ℝ) / Real.log ((discr K₀).natAbs : ℝ) := fun k ↦ by
    have hmul := Module.finrank_mul_finrank ℚ K₀ (L k)
    have hm_pos : (0 : ℝ) < (Module.finrank K₀ (L k) : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hd_cast : ((discr (L k)).natAbs : ℝ) =
        ((discr K₀).natAbs : ℝ) ^ Module.finrank K₀ (L k) := by
      rw [hunram k]
      push_cast
      rfl
    rw [hd_cast, Real.log_pow, ← hmul, Nat.cast_mul]
    field_simp [hm_pos.ne', hlogK₀_pos.ne']
  have hnot_zero : ¬ Tendsto (fun k ↦ (Module.finrank ℚ (L k) : ℝ) /
      Real.log ((discr (L k)).natAbs : ℝ)) atTop (𝓝 0) := fun h0 ↦
    (div_pos hdegK₀_pos hlogK₀_pos).ne'
      (tendsto_nhds_unique tendsto_const_nhds (h0.congr hratio_eq))
  have hev_escape : ∀ᶠ k in atTop, β₀ ∉ Set.Ico (1 - starkBrauerRadius (L k)) 1 := by
    have h1mβ_pos : 0 < 1 - β₀ := sub_pos.mpr hβ₀_hi
    set N₀ : ℕ := Nat.ceil (1 / (4 * (1 - β₀) * Real.log ((discr K₀).natAbs : ℝ))) + 1
    filter_upwards [htower.eventually_ge_atTop N₀] with k hk hmem
    have hm_gt : 1 / (4 * (1 - β₀) * Real.log ((discr K₀).natAbs : ℝ)) <
        (Module.finrank K₀ (L k) : ℝ) := by
      have hceil := Nat.le_ceil (1 / (4 * (1 - β₀) * Real.log ((discr K₀).natAbs : ℝ)))
      have hk_r : (N₀ : ℝ) ≤ (Module.finrank K₀ (L k) : ℝ) := by exact_mod_cast hk
      dsimp only [N₀] at hk_r
      push_cast at hk_r
      linarith
    have hd_cast : ((discr (L k)).natAbs : ℝ) =
        ((discr K₀).natAbs : ℝ) ^ Module.finrank K₀ (L k) := by
      rw [hunram k]
      push_cast
      rfl
    have hrad_lt : starkBrauerRadius (L k) < 1 - β₀ := by
      rw [starkBrauer_radius_def, hd_cast, Real.log_pow]
      have hm_pos : (0 : ℝ) < (Module.finrank K₀ (L k) : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
      rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by positivity)).mp hm_gt]
    linarith [hmem.1]
  exact ⟨hratio_eq, hnot_zero, hev_escape⟩

/-- **Unconditional concrete arithmetic model of unramified tower sharpness**: for any integer
base discriminant `d₀ ≥ 3` and fixed `β₀ < 1`, along `D_m = d₀^(m + 1)` and `n_m = 2*(m + 1)`,
the ratio `n_m / log D_m = 2 / log d₀` stays bounded away from `0` and `β₀` escapes
`Set.Ico (1 - 1 / (4 * log D_m)) 1` for all sufficiently large `m`. -/
theorem starkBrauer_sharpness_unramified_numeric_model (d₀ : ℕ) (hd₀ : 3 ≤ d₀)
    {β₀ : ℝ} (hβ₀_hi : β₀ < 1) :
    let D : ℕ → ℝ := fun m ↦ (d₀ : ℝ) ^ (m + 1)
    let n : ℕ → ℕ := fun m ↦ 2 * (m + 1)
    (∀ m, (n m : ℝ) / Real.log (D m) = 2 / Real.log (d₀ : ℝ)) ∧
    ¬ Tendsto (fun m ↦ (n m : ℝ) / Real.log (D m)) atTop (𝓝 0) ∧
    (∀ᶠ m in atTop, β₀ ∉ Set.Ico (1 - 1 / (4 * Real.log (D m))) 1) := by
  intro D n
  have hd₀_gt1 : (1 : ℝ) < (d₀ : ℝ) := by
    have h3 : (3 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
    linarith
  have hlog_pos : 0 < Real.log (d₀ : ℝ) := Real.log_pos hd₀_gt1
  have hratio : ∀ m, (n m : ℝ) / Real.log (D m) = 2 / Real.log (d₀ : ℝ) := fun m ↦ by
    dsimp only [D, n]
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hlog_pos.ne']
  have hnot_zero : ¬ Tendsto (fun m ↦ (n m : ℝ) / Real.log (D m)) atTop (𝓝 0) := fun h0 ↦
    (div_pos (by norm_num) hlog_pos).ne'
      (tendsto_nhds_unique tendsto_const_nhds (h0.congr hratio))
  have hev : ∀ᶠ m in atTop, β₀ ∉ Set.Ico (1 - 1 / (4 * Real.log (D m))) 1 := by
    have h1mβ : 0 < 1 - β₀ := sub_pos.mpr hβ₀_hi
    set M₀ : ℕ := Nat.ceil (1 / (4 * (1 - β₀) * Real.log (d₀ : ℝ))) + 1
    filter_upwards [eventually_ge_atTop M₀] with m hm hmem
    have hm1_gt : 1 / (4 * (1 - β₀) * Real.log (d₀ : ℝ)) < ((m + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (1 / (4 * (1 - β₀) * Real.log (d₀ : ℝ)))
      have hm_r : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp only [M₀] at hm_r
      push_cast at hm_r ⊢
      linarith
    have hlt : 1 / (4 * Real.log (D m)) < 1 - β₀ := by
      dsimp only [D]
      rw [Real.log_pow, div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by positivity)).mp hm1_gt]
    linarith [hmem.1]
  exact ⟨hratio, hnot_zero, hev⟩

end NumberField.StarkLagarias
