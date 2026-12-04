/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DiscreteBMO.Oscillation

/-!
# Discrete `BMO(ℤ)` Seminorm and Infimum Characterization

The space `BMO(ℤ)` of sequences on `ℤ` of bounded mean oscillation
(`PaperLib.Analysis.DiscreteBMO.MemDiscreteBMO` and
`PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm`), its interval-supremum identity, the
infimum-constant characterization of both `M^#` and the `BMO(ℤ)` seminorm, the sharp Cauchy–Schwarz
`ℓ^∞` bound `‖a‖_* ≤ ‖a‖_∞`, the strict inclusion `ℓ^∞(ℤ) ⊂neq BMO(ℤ)` via `k ↦ log (|k| + 1)`,
exact evaluation `‖δ₀‖_* = 1 / 2`, sharpness of the factor `2` in `M^#(|a|) ≤ 2 M^# a` via
`δ₀ - δ₁`, and the linear non-membership witness `M^# id(m) = ⊤`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm`: the `ℝ≥0∞`-valued `BMO(ℤ)` seminorm
  `‖a‖_* = sup_{m ∈ ℤ} M^# a(m)`.
* `PaperLib.Analysis.DiscreteBMO.MemDiscreteBMO`: membership predicate `discreteBMOSeminorm a < ⊤`.

## Main results

* `PaperLib.Analysis.DiscreteBMO.memDiscreteBMO_iff`,
  `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm_eq_iSup_interval`: interval-supremum identity,
  constant invariance, absolute homogeneity, subadditivity, and `|a|` bounds.
* Infimum characterization of `discreteSharpMaximalENorm` and `discreteBMOSeminorm`:
  `PaperLib.Analysis.DiscreteBMO.half_mul_discreteSharpMaximalENorm_le_iSup_iInf`,
  `PaperLib.Analysis.DiscreteBMO.iSup_iInf_le_discreteSharpMaximalENorm`,
  `PaperLib.Analysis.DiscreteBMO.half_mul_discreteBMOSeminorm_le_iSup_iInf`,
  `PaperLib.Analysis.DiscreteBMO.iSup_iInf_le_discreteBMOSeminorm`,
  `PaperLib.Analysis.DiscreteBMO.half_mul_toReal_discreteBMOSeminorm_le`,
  `PaperLib.Analysis.DiscreteBMO.toReal_iSup_iInf_le_discreteBMOSeminorm`,
  `PaperLib.Analysis.DiscreteBMO.half_mul_discreteBMOSeminorm_toReal_le_sSup`,
  `PaperLib.Analysis.DiscreteBMO.sSup_sInf_le_discreteBMOSeminorm_toReal`.
* Sharp Cauchy–Schwarz `ℓ^∞` embedding and strict inclusion `ℓ^∞(ℤ) ⊂neq BMO(ℤ)`:
  `PaperLib.Analysis.DiscreteBMO.discreteMeanOsc_le_of_bdd`,
  `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm_le_of_bdd`,
  `PaperLib.Analysis.DiscreteBMO.memDiscreteBMO_of_bdd`,
  `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm_log_abs_add_one_le`,
  `PaperLib.Analysis.DiscreteBMO.memDiscreteBMO_log_abs_add_one`,
  `PaperLib.Analysis.DiscreteBMO.not_bdd_log_abs_add_one`.
* Sharpness of factor `2` in `M^#(|a|) ≤ 2 M^# a` via `δ₀ - δ₁`
  (in `PaperLib.Analysis.DiscreteBMO`):
  `discreteSharpMaximalENorm_single_zero_sub_single_one_of_ge_four`,
  `discreteSharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_four`,
  `discreteSharpMaximalENorm_lt_abs_single_zero_sub_single_one`,
  `discreteSharpMaximalENorm_single_zero_sub_single_one_at_three`,
  `discreteSharpMaximalENorm_abs_single_zero_sub_single_one_at_three`,
  `tendsto_discreteSharpMaximal_abs_div_single_zero_sub_single_one`,
  `exists_lt_mul_discreteSharpMaximalENorm_abs`.
* Canonical witnesses:
  `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm_single_zero`,
  `PaperLib.Analysis.DiscreteBMO.memDiscreteBMO_single_zero`,
  `PaperLib.Analysis.DiscreteBMO.discreteSharpMaximalENorm_id_eq_top`,
  `PaperLib.Analysis.DiscreteBMO.not_memDiscreteBMO_id`,
  `PaperLib.Analysis.DiscreteBMO.discreteBMOSeminorm_id_eq_top`.

## References

* Fritz John and Louis Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426, DOI: `10.1002/cpa.3160140317`.
* Charles Fefferman and Elias M. Stein, *`H^p` spaces of several variables*, Acta Math. **129**
  (1972), 137–193, DOI: `10.1007/bf02392215`.
* Ronald R. Coifman and Charles Fefferman, *Weighted norm inequalities for maximal functions and
  singular integrals*, Studia Math. **51** (1974), 241–250, DOI: `10.4064/sm-51-3-241-250`.
* Loukas Grafakos, *Classical Fourier Analysis*, 3rd ed., Grad. Texts in Math. **249**, Springer,
  2014, DOI: `10.1007/978-1-4939-1194-3`.
* Loukas Grafakos, *Modern Fourier Analysis*, 3rd ed., Grad. Texts in Math. **250**, Springer,
  2014, DOI: `10.1007/978-1-4939-1230-8`.
-/

public section

open Finset Set
open scoped BigOperators ENNReal

namespace PaperLib.Analysis.DiscreteBMO

open MeasureTheory

/-! ### 1. The `BMO(ℤ)` Seminorm and Membership -/

/-- The `ℝ≥0∞`-valued `BMO(ℤ)` seminorm `‖a‖_* = sup_{m ∈ ℤ} M^# a(m)`. -/
@[expose] noncomputable def discreteBMOSeminorm (a : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ m : ℤ, discreteSharpMaximalENorm a m

/-- Definitional unfolding of `discreteBMOSeminorm`. -/
theorem discreteBMOSeminorm_def (a : ℤ → ℝ) :
    discreteBMOSeminorm a = ⨆ m : ℤ, discreteSharpMaximalENorm a m := rfl

/-- Membership predicate for `BMO(ℤ)`: `a : ℤ → ℝ` has bounded mean oscillation if
`discreteBMOSeminorm a < ⊤`. -/
@[expose] def MemDiscreteBMO (a : ℤ → ℝ) : Prop :=
  discreteBMOSeminorm a < ⊤

@[simp, grind =]
theorem memDiscreteBMO_iff {a : ℤ → ℝ} : MemDiscreteBMO a ↔ discreteBMOSeminorm a < ⊤ :=
  Iff.rfl

/-- Finite-seminorm projection from `MemDiscreteBMO a`. -/
theorem MemDiscreteBMO.seminorm_lt_top {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    discreteBMOSeminorm a < ⊤ := ha

/-- Non-infinite seminorm projection from `MemDiscreteBMO a`. -/
theorem MemDiscreteBMO.seminorm_ne_top {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    discreteBMOSeminorm a ≠ ⊤ := ha.ne

/-- Pointwise bound `M^# a(m) ≤ ‖a‖_*`. -/
theorem discreteSharpMaximalENorm_le_discreteBMOSeminorm (a : ℤ → ℝ) (m : ℤ) :
    discreteSharpMaximalENorm a m ≤ discreteBMOSeminorm a :=
  le_iSup (discreteSharpMaximalENorm a) m

/-- Pointwise finiteness of `M^# a(m)` for `a ∈ BMO(ℤ)`. -/
theorem MemDiscreteBMO.sharpMaximalENorm_lt_top {a : ℤ → ℝ} (ha : MemDiscreteBMO a) (m : ℤ) :
    discreteSharpMaximalENorm a m < ⊤ :=
  (discreteSharpMaximalENorm_le_discreteBMOSeminorm a m).trans_lt ha

/-- Equivalence between the pointwise sharp maximal supremum `sup_{m ∈ ℤ} M^# a(m)` and the
interval supremum `sup_{J interval} osc_J(a)`. -/
theorem discreteBMOSeminorm_eq_iSup_interval (a : ℤ → ℝ) :
    discreteBMOSeminorm a =
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J), ENNReal.ofReal (discreteMeanOsc a J) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m ↦ discreteSharpMaximalENorm_le fun J hJ _ ↦ ?_
    exact le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ ENNReal.ofReal (discreteMeanOsc a J))
      J hJ
  · refine iSup₂_le fun J hJ ↦ ?_
    obtain ⟨m, hm⟩ := hJ.nonempty
    exact (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm).trans
      (discreteSharpMaximalENorm_le_discreteBMOSeminorm a m)

/-- Every discrete interval mean oscillation is at most `discreteBMOSeminorm a`. -/
theorem discreteMeanOsc_le_discreteBMOSeminorm {a : ℤ → ℝ} {J : Finset ℤ}
    (hJ : IsDiscreteInterval J) :
    ENNReal.ofReal (discreteMeanOsc a J) ≤ discreteBMOSeminorm a := by
  rw [discreteBMOSeminorm_eq_iSup_interval]
  exact le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ ENNReal.ofReal (discreteMeanOsc a J)) J hJ

/-- Upper-bound introduction for `discreteBMOSeminorm` from a uniform interval oscillation bound. -/
theorem discreteBMOSeminorm_le {a : ℤ → ℝ} {C : ℝ≥0∞}
    (h : ∀ J : Finset ℤ, IsDiscreteInterval J → ENNReal.ofReal (discreteMeanOsc a J) ≤ C) :
    discreteBMOSeminorm a ≤ C := by
  rw [discreteBMOSeminorm_eq_iSup_interval]
  exact iSup₂_le h

/-- Characterization of `discreteBMOSeminorm a ≤ C` via all discrete intervals. -/
theorem discreteBMOSeminorm_le_iff {a : ℤ → ℝ} {C : ℝ≥0∞} :
    discreteBMOSeminorm a ≤ C ↔
      ∀ J : Finset ℤ, IsDiscreteInterval J → ENNReal.ofReal (discreteMeanOsc a J) ≤ C :=
  ⟨fun h _ hJ ↦ (discreteMeanOsc_le_discreteBMOSeminorm hJ).trans h, discreteBMOSeminorm_le⟩

@[simp]
theorem discreteBMOSeminorm_zero : discreteBMOSeminorm 0 = 0 := by
  simp [discreteBMOSeminorm_def]

@[simp]
theorem discreteBMOSeminorm_const (c : ℝ) : discreteBMOSeminorm (fun _ ↦ c) = 0 := by
  simp [discreteBMOSeminorm_def]

@[simp]
theorem discreteBMOSeminorm_add_const (a : ℤ → ℝ) (c : ℝ) :
    discreteBMOSeminorm (fun k ↦ a k + c) = discreteBMOSeminorm a := by
  simp [discreteBMOSeminorm_def]

/-- Absolute homogeneity of `discreteBMOSeminorm`. -/
theorem discreteBMOSeminorm_smul (c : ℝ) (a : ℤ → ℝ) :
    discreteBMOSeminorm (c • a) = ENNReal.ofReal |c| * discreteBMOSeminorm a := by
  simp [discreteBMOSeminorm_def, discreteSharpMaximalENorm_smul, ENNReal.mul_iSup]

@[simp]
theorem discreteBMOSeminorm_neg (a : ℤ → ℝ) : discreteBMOSeminorm (-a) = discreteBMOSeminorm a := by
  simp [discreteBMOSeminorm_def]

/-- Subadditivity of `discreteBMOSeminorm`. -/
theorem discreteBMOSeminorm_add_le (a b : ℤ → ℝ) :
    discreteBMOSeminorm (a + b) ≤ discreteBMOSeminorm a + discreteBMOSeminorm b := by
  refine iSup_le fun m ↦ (discreteSharpMaximalENorm_add_le a b m).trans ?_
  exact add_le_add (discreteSharpMaximalENorm_le_discreteBMOSeminorm a m)
    (discreteSharpMaximalENorm_le_discreteBMOSeminorm b m)

/-- Subadditivity of `discreteBMOSeminorm` for differences. -/
theorem discreteBMOSeminorm_sub_le (a b : ℤ → ℝ) :
    discreteBMOSeminorm (a - b) ≤ discreteBMOSeminorm a + discreteBMOSeminorm b := by
  simpa [sub_eq_add_neg] using discreteBMOSeminorm_add_le a (-b)

/-- `BMO(ℤ)` seminorm bound for `|a|`: `‖|a|‖_* ≤ 2 ‖a‖_*`. -/
theorem discreteBMOSeminorm_abs_le_two_mul (a : ℤ → ℝ) :
    discreteBMOSeminorm (fun k ↦ |a k|) ≤ 2 * discreteBMOSeminorm a := by
  refine iSup_le fun m ↦ (discreteSharpMaximalENorm_abs_le_two_mul a m).trans ?_
  exact mul_le_mul' le_rfl (discreteSharpMaximalENorm_le_discreteBMOSeminorm a m)

/-- For a nonnegative sequence `a`, `‖|a|‖_* = ‖a‖_*`. -/
theorem discreteBMOSeminorm_abs_eq_of_nonneg {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) :
    discreteBMOSeminorm (fun k ↦ |a k|) = discreteBMOSeminorm a := by
  have habs : (fun k ↦ |a k|) = a := funext fun k ↦ abs_of_nonneg (ha k)
  rw [habs]

/-- The zero sequence belongs to `BMO(ℤ)`. -/
theorem memDiscreteBMO_zero : MemDiscreteBMO 0 := by
  rw [memDiscreteBMO_iff, discreteBMOSeminorm_zero]
  exact ENNReal.zero_lt_top

/-- Every constant sequence belongs to `BMO(ℤ)`. -/
theorem memDiscreteBMO_const (c : ℝ) : MemDiscreteBMO (fun _ : ℤ ↦ c) := by
  rw [memDiscreteBMO_iff, discreteBMOSeminorm_const]
  exact ENNReal.zero_lt_top

/-- `BMO(ℤ)` membership is invariant under adding a constant. -/
theorem MemDiscreteBMO.add_const {a : ℤ → ℝ} (ha : MemDiscreteBMO a) (c : ℝ) :
    MemDiscreteBMO (fun k ↦ a k + c) := by
  rwa [memDiscreteBMO_iff, discreteBMOSeminorm_add_const]

/-- `BMO(ℤ)` is closed under scalar multiplication. -/
theorem MemDiscreteBMO.smul {a : ℤ → ℝ} (ha : MemDiscreteBMO a) (c : ℝ) :
    MemDiscreteBMO (c • a) := by
  rw [memDiscreteBMO_iff, discreteBMOSeminorm_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha

/-- `BMO(ℤ)` is closed under negation. -/
theorem MemDiscreteBMO.neg {a : ℤ → ℝ} (ha : MemDiscreteBMO a) : MemDiscreteBMO (-a) := by
  rwa [memDiscreteBMO_iff, discreteBMOSeminorm_neg]

/-- `BMO(ℤ)` is closed under pointwise addition. -/
theorem MemDiscreteBMO.add {a b : ℤ → ℝ} (ha : MemDiscreteBMO a) (hb : MemDiscreteBMO b) :
    MemDiscreteBMO (a + b) :=
  (discreteBMOSeminorm_add_le a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)

/-- `BMO(ℤ)` is closed under pointwise subtraction. -/
theorem MemDiscreteBMO.sub {a b : ℤ → ℝ} (ha : MemDiscreteBMO a) (hb : MemDiscreteBMO b) :
    MemDiscreteBMO (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

/-- `BMO(ℤ)` is closed under pointwise absolute value. -/
theorem MemDiscreteBMO.abs {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    MemDiscreteBMO (fun k ↦ |a k|) :=
  (discreteBMOSeminorm_abs_le_two_mul a).trans_lt (ENNReal.mul_lt_top (by norm_num) ha)

/-! ### 2. Infimum-Constant Characterization -/

/-- Pointwise lower infimum characterization of `M^# a(m)`:
`(1 / 2) M^# a(m) ≤ sup_{m ∈ J} inf_{b ∈ ℝ} |J|⁻¹ ∑_{k ∈ J} |a(k) - b|`. -/
theorem half_mul_discreteSharpMaximalENorm_le_iSup_iInf (a : ℤ → ℝ) (m : ℤ) :
    (1 / 2 : ℝ≥0∞) * discreteSharpMaximalENorm a m ≤
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
  rw [discreteSharpMaximalENorm_def, ENNReal.mul_iSup]
  refine iSup_le fun J ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hJ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hm ↦ ?_
  have hle :
      ENNReal.ofReal (discreteMeanOsc a J) ≤
        2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) :=
    ofReal_discreteMeanOsc_le_two_mul_iInf a hJ.nonempty
  have hhalf :
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (discreteMeanOsc a J) ≤
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
    calc
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (discreteMeanOsc a J)
        ≤ (1 / 2 : ℝ≥0∞) * (2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) :=
          mul_le_mul' le_rfl hle
      _ = ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
  exact hhalf.trans (le_iSup₂_of_le J hJ (le_iSup_of_le hm le_rfl))

/-- Pointwise upper infimum characterization of `M^# a(m)`:
`sup_{m ∈ J} inf_{b ∈ ℝ} |J|⁻¹ ∑_{k ∈ J} |a(k) - b| ≤ M^# a(m)`. -/
theorem iSup_iInf_le_discreteSharpMaximalENorm (a : ℤ → ℝ) (m : ℤ) :
    (⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
      ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) ≤
      discreteSharpMaximalENorm a m :=
  iSup₂_le fun _ hJ ↦ iSup_le fun hm ↦
    (iInf_ofReal_avg_abs_sub_le_discreteMeanOsc a hJ.nonempty).trans
      (discreteMeanOsc_le_discreteSharpMaximalENorm hJ hm)

/-- Lower infimum characterization of `discreteBMOSeminorm`:
`(1 / 2) ‖a‖_* ≤ sup_{J interval} inf_{b ∈ ℝ} |J|⁻¹ ∑_{k ∈ J} |a(k) - b|`. -/
theorem half_mul_discreteBMOSeminorm_le_iSup_iInf (a : ℤ → ℝ) :
    (1 / 2 : ℝ≥0∞) * discreteBMOSeminorm a ≤
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J),
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
  rw [discreteBMOSeminorm_eq_iSup_interval, ENNReal.mul_iSup]
  refine iSup_le fun J ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hJ ↦ ?_
  have hle :
      ENNReal.ofReal (discreteMeanOsc a J) ≤
        2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) :=
    ofReal_discreteMeanOsc_le_two_mul_iInf a hJ.nonempty
  have hhalf :
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (discreteMeanOsc a J) ≤
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
    calc
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (discreteMeanOsc a J)
        ≤ (1 / 2 : ℝ≥0∞) * (2 * ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) :=
          mul_le_mul' le_rfl hle
      _ = ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ)) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
  exact hhalf.trans (le_iSup₂
    (f := fun J (_ : IsDiscreteInterval J) ↦
      ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) J hJ)

/-- Upper infimum characterization of `discreteBMOSeminorm`:
`sup_{J interval} inf_{b ∈ ℝ} |J|⁻¹ ∑_{k ∈ J} |a(k) - b| ≤ ‖a‖_*`. -/
theorem iSup_iInf_le_discreteBMOSeminorm (a : ℤ → ℝ) :
    (⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J),
      ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) ≤
      discreteBMOSeminorm a :=
  iSup₂_le fun _ hJ ↦
    (iInf_ofReal_avg_abs_sub_le_discreteMeanOsc a hJ.nonempty).trans
      (discreteMeanOsc_le_discreteBMOSeminorm hJ)

/-- Real-valued `.toReal` lower infimum bound under `MemDiscreteBMO a`. -/
theorem half_mul_toReal_discreteBMOSeminorm_le {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    (1 / 2 : ℝ) * (discreteBMOSeminorm a).toReal ≤
      (⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J),
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))).toReal := by
  have htop :
      (⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J),
        ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))) ≠ ⊤ :=
    ((iSup_iInf_le_discreteBMOSeminorm a).trans_lt ha).ne
  have h := ENNReal.toReal_mono htop (half_mul_discreteBMOSeminorm_le_iSup_iInf a)
  simpa [ENNReal.toReal_mul, one_div] using h

/-- Real-valued `.toReal` upper infimum bound under `MemDiscreteBMO a`. -/
theorem toReal_iSup_iInf_le_discreteBMOSeminorm {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    (⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J),
      ⨅ b : ℝ, ENNReal.ofReal ((∑ k ∈ J, |a k - b|) / (J.card : ℝ))).toReal ≤
      (discreteBMOSeminorm a).toReal :=
  ENNReal.toReal_mono ha.ne (iSup_iInf_le_discreteBMOSeminorm a)

/-- Real-valued `sSup`–`sInf` lower characterization under `MemDiscreteBMO a`:
`(1 / 2) ‖a‖_* ≤ sup_{J interval} inf_{b ∈ ℝ} |J|⁻¹ ∑_{k ∈ J} |a(k) - b|`. -/
theorem half_mul_discreteBMOSeminorm_toReal_le_sSup {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    (1 / 2 : ℝ) * (discreteBMOSeminorm a).toReal ≤
      sSup (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
        sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))) := by
  have hbdd :
      BddAbove (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
        sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))) := by
    refine ⟨(discreteBMOSeminorm a).toReal, ?_⟩
    rintro _ ⟨J, rfl⟩
    refine (sInf_avg_abs_sub_le_discreteMeanOsc a J.property.nonempty).trans ?_
    have h := ENNReal.toReal_mono ha.ne (discreteMeanOsc_le_discreteBMOSeminorm J.property)
    rwa [ENNReal.toReal_ofReal (discreteMeanOsc_nonneg a J.val)] at h
  have hosc :
      ∀ J : Finset ℤ, IsDiscreteInterval J →
        discreteMeanOsc a J ≤
          2 * sSup (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
            sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))) := by
    intro J hJ
    refine (discreteMeanOsc_le_two_mul_inf a hJ.nonempty).trans ?_
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨⟨J, hJ⟩, rfl⟩) zero_le_two
  have henorm :
      discreteBMOSeminorm a ≤
        ENNReal.ofReal (2 * sSup (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
          sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ)))) :=
    discreteBMOSeminorm_le fun J hJ ↦ ENNReal.ofReal_le_ofReal (hosc J hJ)
  have hle :
      (discreteBMOSeminorm a).toReal ≤
        2 * sSup (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
          sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
    have hnonneg :
        0 ≤ 2 * sSup (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
          sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))) :=
      (discreteMeanOsc_nonneg a {0}).trans (hosc {0} (isDiscreteInterval_singleton 0))
    rwa [ENNReal.toReal_ofReal hnonneg] at h
  linarith

/-- Real-valued `sSup`–`sInf` upper characterization under `MemDiscreteBMO a`:
`sup_{J interval} inf_{b ∈ ℝ} |J|⁻¹ ∑_{k ∈ J} |a(k) - b| ≤ ‖a‖_*`. -/
theorem sSup_sInf_le_discreteBMOSeminorm_toReal {a : ℤ → ℝ} (ha : MemDiscreteBMO a) :
    sSup (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
      sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))) ≤
      (discreteBMOSeminorm a).toReal := by
  have hne :
      (Set.range fun J : {J : Finset ℤ // IsDiscreteInterval J} ↦
        sInf (Set.range fun b : ℝ ↦ (∑ k ∈ J.val, |a k - b|) / (J.val.card : ℝ))).Nonempty :=
    ⟨_, ⟨{0}, isDiscreteInterval_singleton 0⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨J, rfl⟩
  refine (sInf_avg_abs_sub_le_discreteMeanOsc a J.property.nonempty).trans ?_
  have h := ENNReal.toReal_mono ha.ne (discreteMeanOsc_le_discreteBMOSeminorm J.property)
  rwa [ENNReal.toReal_ofReal (discreteMeanOsc_nonneg a J.val)] at h

/-! ### 3. Boundedness, Strict Inclusion `ℓ^∞ ⊂neq BMO`, Sharpness, and Witnesses -/

private lemma sq_sum_le_card_mul_sum_sq (J : Finset ℤ) (f : ℤ → ℝ) :
    (∑ k ∈ J, f k) ^ 2 ≤ (J.card : ℝ) * ∑ k ∈ J, f k ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs

/-- Sharp Cauchy–Schwarz bound on discrete mean oscillation: if `0 ≤ C` and `|a k| ≤ C` on `J`,
then `discreteMeanOsc a J ≤ C`. -/
theorem discreteMeanOsc_le_of_bdd {a : ℤ → ℝ} {J : Finset ℤ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k ∈ J, |a k| ≤ C) : discreteMeanOsc a J ≤ C := by
  by_cases hJ : J.Nonempty
  · set L : ℝ := (J.card : ℝ)
    set μ : ℝ := discreteIntervalAvg a J
    have hL : 0 < L := Nat.cast_pos.mpr hJ.card_pos
    have hsum_avg : ∑ k ∈ J, a k = L * μ := by
      rw [show μ = (∑ k ∈ J, a k) / L from discreteIntervalAvg_of_nonempty a hJ,
        mul_div_cancel₀ _ hL.ne']
    have hvar : ∑ k ∈ J, (a k - μ) ^ 2 = (∑ k ∈ J, a k ^ 2) - L * μ ^ 2 := by
      calc
        ∑ k ∈ J, (a k - μ) ^ 2
          = ∑ k ∈ J, (a k ^ 2 - 2 * μ * a k + μ ^ 2) :=
              Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k ∈ J, a k ^ 2) - 2 * μ * (∑ k ∈ J, a k) + L * μ ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, nsmul_eq_mul]
              dsimp only [L]
        _ = (∑ k ∈ J, a k ^ 2) - L * μ ^ 2 := by
              rw [hsum_avg]
              ring
    have hsq_sum : ∑ k ∈ J, a k ^ 2 ≤ L * C ^ 2 := by
      calc
        ∑ k ∈ J, a k ^ 2
          ≤ ∑ _k ∈ J, C ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [← sq_abs (a k)]
              exact pow_le_pow_left₀ (abs_nonneg _) (ha k hk) 2
        _ = L * C ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcs : (∑ k ∈ J, |a k - μ|) ^ 2 ≤ (L * C) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq J (fun k ↦ |a k - μ|)
      have h2 : ∑ k ∈ J, |a k - μ| ^ 2 = ∑ k ∈ J, (a k - μ) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ sq_abs _
      have h3 : (∑ k ∈ J, (a k - μ) ^ 2) ≤ L * C ^ 2 := by
        rw [hvar]
        nlinarith [sq_nonneg μ]
      calc
        (∑ k ∈ J, |a k - μ|) ^ 2
          ≤ L * ∑ k ∈ J, |a k - μ| ^ 2 := h1
        _ = L * ∑ k ∈ J, (a k - μ) ^ 2 := by rw [h2]
        _ ≤ L * (L * C ^ 2) := mul_le_mul_of_nonneg_left h3 hL.le
        _ = (L * C) ^ 2 := by ring
    have hsum_le : ∑ k ∈ J, |a k - μ| ≤ L * C := by
      by_contra! hlt
      have hsq_lt : (L * C) ^ 2 < (∑ k ∈ J, |a k - μ|) ^ 2 := by
        nlinarith [mul_nonneg hL.le hC]
      exact not_lt_of_ge hcs hsq_lt
    rw [discreteMeanOsc_of_nonempty a hJ, div_le_iff₀ hL]
    simpa [μ, mul_comm] using hsum_le
  · simp [discreteMeanOsc_def, hJ, hC]

/-- Sharp `ℓ^∞` bound for `discreteBMOSeminorm`: if `|a k| ≤ C` for all `k`, then
`discreteBMOSeminorm a ≤ ENNReal.ofReal C`. -/
theorem discreteBMOSeminorm_le_of_bdd {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C) :
    discreteBMOSeminorm a ≤ ENNReal.ofReal C := by
  have hC : 0 ≤ C := (abs_nonneg (a 0)).trans (ha 0)
  exact discreteBMOSeminorm_le fun J _ ↦
    ENNReal.ofReal_le_ofReal (discreteMeanOsc_le_of_bdd hC fun k _ ↦ ha k)

/-- Inclusion `ℓ^∞(ℤ) ⊆ BMO(ℤ)`: every uniformly bounded sequence has bounded mean oscillation. -/
theorem memDiscreteBMO_of_bdd {a : ℤ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C) : MemDiscreteBMO a :=
  (discreteBMOSeminorm_le_of_bdd ha).trans_lt ENNReal.ofReal_lt_top

private lemma single_zero_sub_single_one_apply (k : ℤ) :
    (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k =
      if k = 0 then 1 else if k = 1 then -1 else 0 := by
  by_cases h0 : k = 0
  · subst h0
    simp
  · by_cases h1 : k = 1
    · subst h1
      simp
    · simp [h0, h1]

private lemma discreteMeanOsc_single_zero_sub_single_one_Icc {u v : ℤ} (huv : u ≤ v) (hv : 3 ≤ v) :
    (2 ≤ u →
      discreteMeanOsc (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) (Finset.Icc u v) = 0 ∧
      discreteMeanOsc (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|)
        (Finset.Icc u v) = 0) ∧
    (u = 1 →
      discreteMeanOsc (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) (Finset.Icc u v) =
        2 * ((v : ℝ) - 1) / (v : ℝ) ^ 2 ∧
      discreteMeanOsc (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|)
        (Finset.Icc u v) =
        2 * ((v : ℝ) - 1) / (v : ℝ) ^ 2) ∧
    (u ≤ 0 →
      discreteMeanOsc (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) (Finset.Icc u v) =
        2 / ((Finset.Icc u v).card : ℝ) ∧
      discreteMeanOsc (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|)
        (Finset.Icc u v) =
        4 * (((Finset.Icc u v).card : ℝ) - 2) / ((Finset.Icc u v).card : ℝ) ^ 2) := by
  let d : ℤ → ℝ := Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)
  let dAbs : ℤ → ℝ := fun k ↦ |d k|
  let J : Finset ℤ := Finset.Icc u v
  have hJne : J.Nonempty := ⟨u, Finset.left_mem_Icc.mpr huv⟩
  refine ⟨fun hu2 ↦ ?_, fun hu1 ↦ ?_, fun hu0 ↦ ?_⟩
  · have hzero : ∀ k ∈ J, d k = 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      dsimp only [d]
      rw [single_zero_sub_single_one_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
    have havg : discreteIntervalAvg d J = 0 := by
      rw [discreteIntervalAvg_of_nonempty d hJne, Finset.sum_eq_zero hzero, zero_div]
    have havg_abs : discreteIntervalAvg dAbs J = 0 := by
      rw [discreteIntervalAvg_of_nonempty dAbs hJne,
        Finset.sum_eq_zero fun k hk ↦ by simp [dAbs, hzero k hk], zero_div]
    constructor
    · rw [discreteMeanOsc_of_nonempty d hJne, havg,
        Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk], zero_div]
    · rw [discreteMeanOsc_of_nonempty dAbs hJne, havg_abs,
        Finset.sum_eq_zero fun k hk ↦ by simp [dAbs, hzero k hk], zero_div]
  · subst hu1
    have h1J : (1 : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hcard_nat : J.card = v.toNat := by
      rw [show J = Finset.Icc 1 v from rfl, Int.card_Icc]
      omega
    have hcard : (J.card : ℝ) = (v : ℝ) := by
      rw [hcard_nat]
      have : ((v.toNat : ℤ) : ℝ) = (v : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      exact_mod_cast this
    have hvpos : (0 : ℝ) < (v : ℝ) := by
      have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    have herase : ∀ k ∈ J.erase 1, d k = 0 := fun k hk ↦ by
      have hne1 : k ≠ 1 := Finset.ne_of_mem_erase hk
      have hkJ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
      dsimp only [d]
      rw [single_zero_sub_single_one_apply, ite_eq_right (by omega), ite_eq_right hne1]
    have hsum_d : ∑ k ∈ J, d k = -1 := by
      rw [← Finset.add_sum_erase J d h1J, Finset.sum_eq_zero herase, add_zero]
      simp [d]
    have hsum_abs : ∑ k ∈ J, dAbs k = 1 := by
      rw [← Finset.add_sum_erase J dAbs h1J,
        Finset.sum_eq_zero fun k hk ↦ by simp [dAbs, herase k hk], add_zero]
      simp [dAbs, d]
    have havg_d : discreteIntervalAvg d J = -1 / (v : ℝ) := by
      rw [discreteIntervalAvg_of_nonempty d hJne, hsum_d, hcard]
    have havg_abs : discreteIntervalAvg dAbs J = 1 / (v : ℝ) := by
      rw [discreteIntervalAvg_of_nonempty dAbs hJne, hsum_abs, hcard]
    have herase_card : ((J.erase 1).card : ℝ) = (v : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem h1J, Nat.cast_sub (by omega), hcard, Nat.cast_one]
    have hosc_d : ∑ k ∈ J, |d k - discreteIntervalAvg d J| = 2 * ((v : ℝ) - 1) / (v : ℝ) := by
      rw [← Finset.add_sum_erase J (fun k ↦ |d k - discreteIntervalAvg d J|) h1J, havg_d]
      have h1term : |d 1 - (-1 / (v : ℝ))| = 1 - 1 / (v : ℝ) := by
        have hv1 : 1 / (v : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : (1 : ℤ) ≤ v))
          hvpos.le
        have hd1 : d 1 = -1 := by simp [d]
        rw [hd1, show (-1 : ℝ) - -1 / (v : ℝ) = -(1 - 1 / (v : ℝ)) by ring,
          abs_neg, abs_of_nonneg (sub_nonneg.mpr hv1)]
      have heterm : ∑ k ∈ J.erase 1, |d k - (-1 / (v : ℝ))| = ((v : ℝ) - 1) * (1 / (v : ℝ)) := by
        have hcongr :
            ∑ k ∈ J.erase 1, |d k - (-1 / (v : ℝ))| = ∑ _k ∈ J.erase 1, (1 / (v : ℝ)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [herase k hk, show (0 : ℝ) - -1 / (v : ℝ) = 1 / (v : ℝ) by ring,
              abs_of_nonneg (by positivity)]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, herase_card]
      rw [h1term, heterm]
      field_simp
      ring
    have hosc_abs :
        ∑ k ∈ J, |dAbs k - discreteIntervalAvg dAbs J| = 2 * ((v : ℝ) - 1) / (v : ℝ) := by
      rw [← Finset.add_sum_erase J (fun k ↦ |dAbs k - discreteIntervalAvg dAbs J|) h1J, havg_abs]
      have h1term : |dAbs 1 - 1 / (v : ℝ)| = 1 - 1 / (v : ℝ) := by
        have hv1 : 1 / (v : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : (1 : ℤ) ≤ v))
          hvpos.le
        have hd1 : dAbs 1 = 1 := by simp [dAbs, d]
        rw [hd1, abs_of_nonneg (sub_nonneg.mpr hv1)]
      have heterm : ∑ k ∈ J.erase 1, |dAbs k - 1 / (v : ℝ)| = ((v : ℝ) - 1) * (1 / (v : ℝ)) := by
        have hcongr :
            ∑ k ∈ J.erase 1, |dAbs k - 1 / (v : ℝ)| = ∑ _k ∈ J.erase 1, (1 / (v : ℝ)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [show dAbs k = 0 by simp [dAbs, herase k hk], zero_sub, abs_neg,
              abs_of_nonneg (by positivity)]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, herase_card]
      rw [h1term, heterm]
      field_simp
      ring
    constructor
    · rw [discreteMeanOsc_of_nonempty d hJne, hosc_d, hcard, div_div, ← sq]
    · rw [discreteMeanOsc_of_nonempty dAbs hJne, hosc_abs, hcard, div_div, ← sq]
  · have h0J : (0 : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨hu0, by omega⟩
    have h1J : (1 : ℤ) ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1J' : (1 : ℤ) ∈ J.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero, h1J⟩
    have h4card : 4 ≤ J.card := by
      rw [show J = Finset.Icc u v from rfl, Int.card_Icc]
      omega
    have hL4 : (4 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast h4card
    have hLpos : (0 : ℝ) < (J.card : ℝ) := by linarith
    have herase01 : ∀ k ∈ (J.erase 0).erase 1, d k = 0 := fun k hk ↦ by
      have hne1 : k ≠ 1 := Finset.ne_of_mem_erase hk
      have hne0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      dsimp only [d]
      rw [single_zero_sub_single_one_apply, ite_eq_right hne0, ite_eq_right hne1]
    have hsum_d : ∑ k ∈ J, d k = 0 := by
      rw [← Finset.add_sum_erase J d h0J, ← Finset.add_sum_erase (J.erase 0) d h1J',
        Finset.sum_eq_zero herase01, add_zero]
      simp [d]
    have hsum_abs : ∑ k ∈ J, dAbs k = 2 := by
      rw [← Finset.add_sum_erase J dAbs h0J, ← Finset.add_sum_erase (J.erase 0) dAbs h1J',
        Finset.sum_eq_zero fun k hk ↦ by simp [dAbs, herase01 k hk], add_zero]
      simp only [dAbs, d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
        Pi.single_eq_of_ne zero_ne_one]
      norm_num
    have havg_d : discreteIntervalAvg d J = 0 := by
      rw [discreteIntervalAvg_of_nonempty d hJne, hsum_d, zero_div]
    have havg_abs : discreteIntervalAvg dAbs J = 2 / (J.card : ℝ) := by
      rw [discreteIntervalAvg_of_nonempty dAbs hJne, hsum_abs]
    have herase_card : (((J.erase 0).erase 1).card : ℝ) = (J.card : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem h1J', Finset.card_erase_of_mem h0J,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hosc_d : ∑ k ∈ J, |d k - discreteIntervalAvg d J| = 2 := by
      rw [havg_d, ← Finset.add_sum_erase J (fun k ↦ |d k - 0|) h0J,
        ← Finset.add_sum_erase (J.erase 0) (fun k ↦ |d k - 0|) h1J',
        Finset.sum_eq_zero fun k hk ↦ by simp [herase01 k hk], add_zero]
      simp only [d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
        Pi.single_eq_of_ne zero_ne_one]
      norm_num
    have hosc_abs :
        ∑ k ∈ J, |dAbs k - discreteIntervalAvg dAbs J| = 4 * ((J.card : ℝ) - 2) / (J.card : ℝ) := by
      rw [havg_abs, ← Finset.add_sum_erase J (fun k ↦ |dAbs k - 2 / (J.card : ℝ)|) h0J,
        ← Finset.add_sum_erase (J.erase 0) (fun k ↦ |dAbs k - 2 / (J.card : ℝ)|) h1J']
      have h2le : 2 / (J.card : ℝ) ≤ 1 := by
        rw [div_le_one hLpos]
        linarith
      have h0term : |dAbs 0 - 2 / (J.card : ℝ)| = 1 - 2 / (J.card : ℝ) := by
        have hd0 : dAbs 0 = 1 := by simp [dAbs, d]
        rw [hd0, abs_of_nonneg (sub_nonneg.mpr h2le)]
      have h1term : |dAbs 1 - 2 / (J.card : ℝ)| = 1 - 2 / (J.card : ℝ) := by
        have hd1 : dAbs 1 = 1 := by simp [dAbs, d]
        rw [hd1, abs_of_nonneg (sub_nonneg.mpr h2le)]
      have heterm :
          ∑ k ∈ (J.erase 0).erase 1, |dAbs k - 2 / (J.card : ℝ)| =
            ((J.card : ℝ) - 2) * (2 / (J.card : ℝ)) := by
        have hcongr :
            ∑ k ∈ (J.erase 0).erase 1, |dAbs k - 2 / (J.card : ℝ)| =
              ∑ _k ∈ (J.erase 0).erase 1, (2 / (J.card : ℝ)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [show dAbs k = 0 by simp [dAbs, herase01 k hk], zero_sub, abs_neg,
              abs_of_nonneg (by positivity)]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, herase_card]
      rw [h0term, h1term, heterm]
      field_simp
      ring
    constructor
    · rw [discreteMeanOsc_of_nonempty d hJne, hosc_d]
    · rw [discreteMeanOsc_of_nonempty dAbs hJne, hosc_abs, div_div, ← sq]

private lemma sharpMaximalENorm_single_zero_sub_single_one_of_ge_three {m : ℤ} (hm : 3 ≤ m) :
    discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) m =
      ENNReal.ofReal (2 / ((m : ℝ) + 1)) := by
  let d : ℤ → ℝ := Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  refine le_antisymm ?_ ?_
  · refine discreteSharpMaximalENorm_le fun J hJ hmJ ↦ ENNReal.ofReal_le_ofReal ?_
    rcases hJ with ⟨u, v, huv, rfl⟩
    rw [Finset.mem_Icc] at hmJ
    have hv : 3 ≤ v := by omega
    have hcases := discreteMeanOsc_single_zero_sub_single_one_Icc huv hv
    by_cases hu2 : 2 ≤ u
    · rw [(hcases.1 hu2).1]
      positivity
    · by_cases hu1 : u = 1
      · rw [(hcases.2.1 hu1).1]
        have hv_ge_m : (m : ℝ) ≤ (v : ℝ) := by exact_mod_cast hmJ.2
        have hvm : 2 * ((v : ℝ) - 1) / (v : ℝ) ^ 2 ≤ 2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hv_ge_m)
            (by nlinarith : 0 ≤ (m : ℝ) * (v : ℝ) - (v : ℝ) - (m : ℝ))]
        have hmq : 2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hvm.trans hmq
      · have hu0 : u ≤ 0 := by omega
        rw [(hcases.2.2 hu0).1]
        have hcard_ge : (m : ℝ) + 1 ≤ ((Finset.Icc u v).card : ℝ) := by
          have hcard_int : m + 1 ≤ ((Finset.Icc u v).card : ℤ) := by
            rw [Int.card_Icc]
            omega
          exact_mod_cast hcard_int
        exact div_le_div_of_nonneg_left zero_le_two (by positivity) hcard_ge
  · let J0 : Finset ℤ := Finset.Icc 0 m
    have hJ0 : IsDiscreteInterval J0 := isDiscreteInterval_Icc (by omega)
    have hm0 : m ∈ J0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hcard0 : (J0.card : ℝ) = (m : ℝ) + 1 := by
      have : (J0.card : ℤ) = m + 1 := by
        rw [show J0 = Finset.Icc 0 m from rfl, Int.card_Icc]
        omega
      exact_mod_cast this
    have hosc0 : discreteMeanOsc d J0 = 2 / ((m : ℝ) + 1) := by
      have hcases :=
        (discreteMeanOsc_single_zero_sub_single_one_Icc (u := 0) (v := m) (by omega) hm).2.2 le_rfl
      rw [← hcard0]
      exact hcases.1
    rw [← hosc0]
    exact discreteMeanOsc_le_discreteSharpMaximalENorm hJ0 hm0

private lemma sharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_three {m : ℤ} (hm : 3 ≤ m) :
    discreteSharpMaximalENorm
        (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) m =
      ENNReal.ofReal (4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2) := by
  let dAbs : ℤ → ℝ := fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  refine le_antisymm ?_ ?_
  · refine discreteSharpMaximalENorm_le fun J hJ hmJ ↦ ENNReal.ofReal_le_ofReal ?_
    rcases hJ with ⟨u, v, huv, rfl⟩
    rw [Finset.mem_Icc] at hmJ
    have hv : 3 ≤ v := by omega
    have hcases := discreteMeanOsc_single_zero_sub_single_one_Icc huv hv
    by_cases hu2 : 2 ≤ u
    · rw [(hcases.1 hu2).2]
      positivity
    · by_cases hu1 : u = 1
      · rw [(hcases.2.1 hu1).2]
        have hv_ge_m : (m : ℝ) ≤ (v : ℝ) := by exact_mod_cast hmJ.2
        have hvm : 2 * ((v : ℝ) - 1) / (v : ℝ) ^ 2 ≤ 2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hv_ge_m)
            (by nlinarith : 0 ≤ (m : ℝ) * (v : ℝ) - (v : ℝ) - (m : ℝ))]
        have hmq : 2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 ≤ 4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : 0 ≤ (m : ℝ) ^ 2 - 2 * (m : ℝ) - 1 := by nlinarith
          nlinarith
        exact hvm.trans hmq
      · have hu0 : u ≤ 0 := by omega
        rw [(hcases.2.2 hu0).2]
        set L : ℝ := ((Finset.Icc u v).card : ℝ)
        have hcard_ge : (m : ℝ) + 1 ≤ L := by
          have hcard_int : m + 1 ≤ ((Finset.Icc u v).card : ℤ) := by
            rw [Int.card_Icc]
            omega
          dsimp only [L]
          exact_mod_cast hcard_int
        have hL4 : (4 : ℝ) ≤ L := by linarith
        have hKm : 4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 =
            4 * (((m : ℝ) + 1) - 2) / ((m : ℝ) + 1) ^ 2 := by ring
        rw [hKm, div_le_div_iff₀ (by positivity) (by positivity)]
        set K : ℝ := (m : ℝ) + 1
        have hK4 : 4 ≤ K := by linarith
        have hKL : K ≤ L := hcard_ge
        have hprod : 0 ≤ (L - K) * ((K - 2) * (L - 2) - 4) :=
          mul_nonneg (sub_nonneg.mpr hKL) (by nlinarith)
        nlinarith
  · let J0 : Finset ℤ := Finset.Icc 0 m
    have hJ0 : IsDiscreteInterval J0 := isDiscreteInterval_Icc (by omega)
    have hm0 : m ∈ J0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hcard0 : (J0.card : ℝ) = (m : ℝ) + 1 := by
      have : (J0.card : ℤ) = m + 1 := by
        rw [show J0 = Finset.Icc 0 m from rfl, Int.card_Icc]
        omega
      exact_mod_cast this
    have hosc0 : discreteMeanOsc dAbs J0 = 4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by
      have hcases :=
        (discreteMeanOsc_single_zero_sub_single_one_Icc (u := 0) (v := m) (by omega) hm).2.2 le_rfl
      rw [hcases.2, hcard0]
      ring
    rw [← hosc0]
    exact discreteMeanOsc_le_discreteSharpMaximalENorm hJ0 hm0

/-- Exact value of `M^#(δ₀ - δ₁)(m)` for `m ≥ 4`: `M^#(δ₀ - δ₁)(m) = 2 / (m + 1)`. -/
theorem discreteSharpMaximalENorm_single_zero_sub_single_one_of_ge_four {m : ℤ} (hm : 4 ≤ m) :
    discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) m =
      ENNReal.ofReal (2 / ((m : ℝ) + 1)) :=
  sharpMaximalENorm_single_zero_sub_single_one_of_ge_three (by omega)

/-- Exact value of `M^#(|δ₀ - δ₁|)(m)` for `m ≥ 4`:
`M^#(|δ₀ - δ₁|)(m) = 4(m - 1) / (m + 1)^2`. -/
theorem discreteSharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_four {m : ℤ} (hm : 4 ≤ m) :
    discreteSharpMaximalENorm
        (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) m =
      ENNReal.ofReal (4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2) :=
  sharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_three (by omega)

/-- Strict separation `M^#(δ₀ - δ₁)(m) < M^#(|δ₀ - δ₁|)(m)` for every `m ≥ 4`. -/
theorem discreteSharpMaximalENorm_lt_abs_single_zero_sub_single_one {m : ℤ} (hm : 4 ≤ m) :
    discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) m <
      discreteSharpMaximalENorm
        (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) m := by
  rw [discreteSharpMaximalENorm_single_zero_sub_single_one_of_ge_four hm,
    discreteSharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_four hm]
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hpos : 0 < 4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by positivity
  rw [ENNReal.ofReal_lt_ofReal_iff hpos, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Boundary value at `m = 3`: `M^#(δ₀ - δ₁)(3) = 1 / 2`. -/
theorem discreteSharpMaximalENorm_single_zero_sub_single_one_at_three :
    discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) 3 =
      ENNReal.ofReal (1 / 2) := by
  rw [sharpMaximalENorm_single_zero_sub_single_one_of_ge_three le_rfl]
  norm_num

/-- Boundary value at `m = 3`: `M^#(|δ₀ - δ₁|)(3) = 1 / 2`. -/
theorem discreteSharpMaximalENorm_abs_single_zero_sub_single_one_at_three :
    discreteSharpMaximalENorm
        (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) 3 =
      ENNReal.ofReal (1 / 2) := by
  rw [sharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_three le_rfl]
  norm_num

/-- Asymptotic sharpness of factor `2` in `M^#(|a|) ≤ 2 M^# a`: for `a = δ₀ - δ₁`,
`M^#(|a|)(m) / M^# a(m) → 2` as `m → ∞`. -/
theorem tendsto_discreteSharpMaximal_abs_div_single_zero_sub_single_one :
    Filter.Tendsto
      (fun m : ℤ ↦
        discreteSharpMaximal
            (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) m /
          discreteSharpMaximal (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) m)
      Filter.atTop (nhds (2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  refine ⟨max 4 (N : ℤ), fun m hm ↦ ?_⟩
  have hm4 : 4 ≤ m := (le_max_left 4 (N : ℤ)).trans hm
  have hmN : (N : ℤ) ≤ m := (le_max_right 4 (N : ℤ)).trans hm
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hN_real : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmN
  have hden : discreteSharpMaximal (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) m =
      2 / ((m : ℝ) + 1) := by
    rw [discreteSharpMaximal_def,
      discreteSharpMaximalENorm_single_zero_sub_single_one_of_ge_four hm4,
      ENNReal.toReal_ofReal (by positivity)]
  have hnum :
      discreteSharpMaximal
          (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) m =
        4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by
    rw [discreteSharpMaximal_def,
      discreteSharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_four hm4,
      ENNReal.toReal_ofReal (by positivity)]
  have hratio :
      (4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2) / (2 / ((m : ℝ) + 1)) - 2 =
        -(4 / ((m : ℝ) + 1)) := by
    field_simp
    ring
  rw [Real.dist_eq, hnum, hden, hratio, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 4 / ε < (m : ℝ) := hN.trans_le hN_real
  have h2 : 4 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h1
  nlinarith

/-- No constant `c < 2` satisfies `M^#(|a|)(m) ≤ c M^# a(m)` for all `m` at `a = δ₀ - δ₁`. -/
theorem exists_lt_mul_discreteSharpMaximalENorm_abs {c : ℝ} (hc : c < 2) :
    ∃ m : ℤ,
      ENNReal.ofReal c * discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ)) m <
        discreteSharpMaximalENorm
          (fun k ↦ |(Pi.single 0 (1 : ℝ) - Pi.single 1 (1 : ℝ) : ℤ → ℝ) k|) m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (2 - c))
  let m : ℤ := max 4 (N : ℤ)
  have hm4 : 4 ≤ m := le_max_left 4 (N : ℤ)
  have hmN : (N : ℤ) ≤ m := le_max_right 4 (N : ℤ)
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hN_real : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmN
  refine ⟨m, ?_⟩
  rw [discreteSharpMaximalENorm_single_zero_sub_single_one_of_ge_four hm4,
    discreteSharpMaximalENorm_abs_single_zero_sub_single_one_of_ge_four hm4]
  have hrhs_pos : 0 < 4 * ((m : ℝ) - 1) / ((m : ℝ) + 1) ^ 2 := by positivity
  by_cases hc0 : 0 ≤ c
  · rw [← ENNReal.ofReal_mul hc0, ENNReal.ofReal_lt_ofReal_iff hrhs_pos,
      mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2c : 0 < 2 - c := sub_pos.mpr hc
    have h1 : 4 < (m : ℝ) * (2 - c) := (div_lt_iff₀ h2c).mp (hN.trans_le hN_real)
    nlinarith
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc0), zero_mul, ENNReal.ofReal_pos]
    exact hrhs_pos

private lemma factorial_le_prod_succ (T : Finset ℕ) :
    T.card.factorial ≤ ∏ n ∈ T, (n + 1) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h ↦ lt_irrefl a (hmax a h)
    have hsub : s ⊆ Finset.range a := fun x hx ↦ Finset.mem_range.mpr (hmax x hx)
    have hcard : s.card ≤ a := (Finset.card_le_card hsub).trans_eq (Finset.card_range a)
    rw [Finset.card_insert_of_notMem ha, Nat.factorial_succ, Finset.prod_insert ha]
    exact Nat.mul_le_mul (Nat.succ_le_succ hcard) ih

private lemma sum_log_div_succ_le {S : Finset ℤ} {φ : ℤ → ℕ}
    (hφ : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) {X : ℝ} (hX : 0 < X) :
    ∑ k ∈ S, Real.log (X / ((φ k : ℝ) + 1)) ≤ X := by
  have hpos : ∀ k ∈ S, 0 < X / ((φ k : ℝ) + 1) := fun k _ ↦ by positivity
  have hprod_pos : 0 < ∏ k ∈ S, (X / ((φ k : ℝ) + 1)) := Finset.prod_pos hpos
  have hne : ∀ k ∈ S, X / ((φ k : ℝ) + 1) ≠ 0 := fun k hk ↦ (hpos k hk).ne'
  have hprod_le : ∏ k ∈ S, (X / ((φ k : ℝ) + 1)) ≤ Real.exp X := by
    have hfact_pos : (0 : ℝ) < (S.card.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos S.card)
    have hfact_le : (S.card.factorial : ℝ) ≤ ∏ k ∈ S, ((φ k : ℝ) + 1) := by
      have himg : ∏ k ∈ S, ((φ k : ℝ) + 1) = ∏ n ∈ S.image φ, ((n : ℝ) + 1) :=
        (Finset.prod_image (f := fun n : ℕ ↦ (n : ℝ) + 1) hφ).symm
      rw [himg, ← Finset.card_image_of_injOn hφ]
      exact_mod_cast factorial_le_prod_succ (S.image φ)
    calc
      ∏ k ∈ S, (X / ((φ k : ℝ) + 1))
        = X ^ S.card / ∏ k ∈ S, ((φ k : ℝ) + 1) := by
            rw [Finset.prod_div_distrib, Finset.prod_const]
      _ ≤ X ^ S.card / (S.card.factorial : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg hX.le _) hfact_pos hfact_le
      _ ≤ Real.exp X := Real.pow_div_factorial_le_exp X hX.le S.card
  calc
    ∑ k ∈ S, Real.log (X / ((φ k : ℝ) + 1))
      = Real.log (∏ k ∈ S, (X / ((φ k : ℝ) + 1))) := (Real.log_prod hne).symm
    _ ≤ Real.log (Real.exp X) := Real.log_le_log hprod_pos hprod_le
    _ = X := Real.log_exp X

private lemma discreteMeanOsc_log_abs_add_one_Icc_neg (u v : ℤ) :
    discreteMeanOsc (fun k : ℤ ↦ Real.log (|(k : ℝ)| + 1)) (Finset.Icc u v) =
      discreteMeanOsc (fun k : ℤ ↦ Real.log (|(k : ℝ)| + 1)) (Finset.Icc (-v) (-u)) := by
  let w : ℤ → ℝ := fun k ↦ Real.log (|(k : ℝ)| + 1)
  have heven : ∀ k : ℤ, w (-k) = w k := fun k ↦ by simp [w]
  by_cases huv : u ≤ v
  · have hJ1 : (Finset.Icc u v).Nonempty := ⟨u, Finset.left_mem_Icc.mpr huv⟩
    have hJ2 : (Finset.Icc (-v) (-u)).Nonempty := ⟨-v, Finset.left_mem_Icc.mpr (by omega)⟩
    have hcard : (Finset.Icc u v).card = (Finset.Icc (-v) (-u)).card := by
      rw [Int.card_Icc, Int.card_Icc]
      omega
    have hbij_sum : ∀ f : ℤ → ℝ, (∀ k, f (-k) = f k) →
        ∑ k ∈ Finset.Icc u v, f k = ∑ k ∈ Finset.Icc (-v) (-u), f k := by
      intro f hf
      refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro k hk
        refine ⟨-k, ?_, by ring⟩
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k _
        exact (hf k).symm
    have havg : discreteIntervalAvg w (Finset.Icc u v) =
        discreteIntervalAvg w (Finset.Icc (-v) (-u)) := by
      rw [discreteIntervalAvg_of_nonempty w hJ1, discreteIntervalAvg_of_nonempty w hJ2,
        hcard, hbij_sum w heven]
    rw [discreteMeanOsc_of_nonempty w hJ1, discreteMeanOsc_of_nonempty w hJ2, hcard, havg]
    congr 1
    exact hbij_sum (fun k ↦ |w k - discreteIntervalAvg w (Finset.Icc (-v) (-u))|)
      fun k ↦ by rw [heven]
  · have h1 : ¬ (Finset.Icc u v).Nonempty := fun ⟨k, hk⟩ ↦ by rw [Finset.mem_Icc] at hk; omega
    have h2 : ¬ (Finset.Icc (-v) (-u)).Nonempty := fun ⟨k, hk⟩ ↦ by
      rw [Finset.mem_Icc] at hk
      omega
    simp [discreteMeanOsc_def, h1, h2]

private lemma discreteMeanOsc_log_abs_add_one_Icc_nonneg_left {u v : ℤ} (huv : u ≤ v)
    (hu : 0 ≤ u) :
    discreteMeanOsc (fun k : ℤ ↦ Real.log (|(k : ℝ)| + 1)) (Finset.Icc u v) ≤ 6 := by
  let w : ℤ → ℝ := fun k ↦ Real.log (|(k : ℝ)| + 1)
  let J : Finset ℤ := Finset.Icc u v
  have hJne : J.Nonempty := ⟨u, Finset.left_mem_Icc.mpr huv⟩
  have hL_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJne.card_pos
  have hcard_int : (J.card : ℤ) = v - u + 1 := by
    rw [show J = Finset.Icc u v from rfl, Int.card_Icc]
    omega
  by_cases huL : (J.card : ℤ) ≤ u
  · let b : ℝ := w u
    have hdev : ∑ k ∈ J, |w k - b| ≤ (J.card : ℝ) := by
      calc
        ∑ k ∈ J, |w k - b|
          ≤ ∑ _k ∈ J, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              have huk : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
              have hu0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := hu0.trans huk
              have hku_le : (k : ℝ) + 1 ≤ 2 * ((u : ℝ) + 1) := by
                have hk_int : k + 1 ≤ 2 * (u + 1) := by omega
                exact_mod_cast hk_int
              have hwb_nonneg : 0 ≤ w k - b := by
                dsimp only [w, b]
                rw [abs_of_nonneg hk0, abs_of_nonneg hu0]
                exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
              have hwb_eq : w k - b = Real.log (((k : ℝ) + 1) / ((u : ℝ) + 1)) := by
                dsimp only [w, b]
                rw [abs_of_nonneg hk0, abs_of_nonneg hu0, Real.log_div (by linarith) (by linarith)]
              rw [abs_of_nonneg hwb_nonneg, hwb_eq]
              have hdiv_le : ((k : ℝ) + 1) / ((u : ℝ) + 1) ≤ 2 :=
                (div_le_iff₀ (by linarith)).mpr (by linarith)
              exact (Real.log_le_log (by positivity) hdiv_le).trans
                (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
        _ = (J.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hosc := discreteMeanOsc_le_two_mul_sub w hJne b
    have hdiv : (∑ k ∈ J, |w k - b|) / (J.card : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hdev
    linarith
  · have hu_lt : u < (J.card : ℤ) := not_le.mp huL
    let X : ℝ := 2 * (J.card : ℝ)
    let b : ℝ := Real.log X
    have hX_pos : 0 < X := by positivity
    have hinj : ∀ x ∈ J, ∀ y ∈ J, x.toNat = y.toNat → x = y := fun x hx y hy hxy ↦ by
      rw [Finset.mem_Icc] at hx hy
      have hx0 : 0 ≤ x := hu.trans hx.1
      have hy0 : 0 ≤ y := hu.trans hy.1
      omega
    have hterm : ∀ k ∈ J, |w k - b| = Real.log (X / ((k.toNat : ℝ) + 1)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk0 : 0 ≤ k := hu.trans hk.1
      have hk_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hk_le : (k : ℝ) + 1 ≤ X := by
        have hk_int : k + 1 ≤ 2 * (J.card : ℤ) := by omega
        dsimp only [X]
        exact_mod_cast hk_int
      have hwb : w k ≤ b := by
        dsimp only [w, b]
        rw [abs_of_nonneg hk_real]
        exact Real.log_le_log (by linarith) hk_le
      have htoNat : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
      rw [abs_of_nonpos (sub_nonpos.mpr hwb), neg_sub]
      dsimp only [w, b]
      rw [abs_of_nonneg hk_real, htoNat, Real.log_div hX_pos.ne' (by linarith)]
    have hsum_le : ∑ k ∈ J, |w k - b| ≤ X := by
      rw [Finset.sum_congr rfl hterm]
      exact sum_log_div_succ_le hinj hX_pos
    have hosc := discreteMeanOsc_le_two_mul_sub w hJne b
    have hdiv : (∑ k ∈ J, |w k - b|) / (J.card : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hL_pos]
      simpa [X, mul_comm] using hsum_le
    linarith

/-- The unbounded sequence `w(k) = log (|k| + 1)` has `discreteBMOSeminorm w ≤ 6`. -/
theorem discreteBMOSeminorm_log_abs_add_one_le :
    discreteBMOSeminorm (fun k : ℤ ↦ Real.log (|(k : ℝ)| + 1)) ≤ 6 := by
  let w : ℤ → ℝ := fun k ↦ Real.log (|(k : ℝ)| + 1)
  refine discreteBMOSeminorm_le fun J hJ ↦ ?_
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hJ with ⟨u, v, huv, rfl⟩
  by_cases hu : 0 ≤ u
  · exact discreteMeanOsc_log_abs_add_one_Icc_nonneg_left huv hu
  · by_cases hv : v ≤ 0
    · rw [discreteMeanOsc_log_abs_add_one_Icc_neg]
      exact discreteMeanOsc_log_abs_add_one_Icc_nonneg_left (by omega) (by omega)
    · have hu_lt : u < 0 := not_le.mp hu
      have hv_pos : 0 < v := not_le.mp hv
      let J : Finset ℤ := Finset.Icc u v
      let Jneg : Finset ℤ := Finset.Icc u (-1)
      let Jpos : Finset ℤ := Finset.Icc 1 v
      have hJne : J.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨hu_lt.le, hv_pos.le⟩⟩
      have hL_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJne.card_pos
      have hcard_int : (J.card : ℤ) = v - u + 1 := by
        rw [show J = Finset.Icc u v from rfl, Int.card_Icc]
        omega
      let X : ℝ := (J.card : ℝ)
      let b : ℝ := Real.log X
      have hJsplit : J = Jneg ∪ insert 0 Jpos := by
        ext k
        simp only [J, Jneg, Jpos, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]
        omega
      have hdisj1 : Disjoint Jneg (insert 0 Jpos) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Jneg, Jpos, Finset.mem_Icc, Finset.mem_insert] at hk1 hk2
        omega
      have h0notin : (0 : ℤ) ∉ Jpos := by
        simp only [Jpos, Finset.mem_Icc]
        omega
      have hsum_split :
          ∑ k ∈ J, |w k - b| =
            (∑ k ∈ Jneg, |w k - b|) + |w 0 - b| + ∑ k ∈ Jpos, |w k - b| := by
        rw [hJsplit, Finset.sum_union hdisj1, Finset.sum_insert h0notin]
        ring
      have hneg_inj : ∀ x ∈ Jneg, ∀ y ∈ Jneg, (-x).toNat = (-y).toNat → x = y := by
        intro x hx y hy hxy
        rw [Finset.mem_Icc] at hx hy
        omega
      have hpos_inj : ∀ x ∈ Jpos, ∀ y ∈ Jpos, x.toNat = y.toNat → x = y := by
        intro x hx y hy hxy
        rw [Finset.mem_Icc] at hx hy
        omega
      have hneg_term : ∀ k ∈ Jneg, |w k - b| = Real.log (X / (((-k).toNat : ℝ) + 1)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_neg : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        have hka_le : |(k : ℝ)| + 1 ≤ X := by
          rw [abs_of_nonpos hk_neg]
          have h_int : -k + 1 ≤ (J.card : ℤ) := by omega
          dsimp only [X]
          exact_mod_cast h_int
        have hwb : w k ≤ b := Real.log_le_log (by positivity) hka_le
        have htoNat : ((-k).toNat : ℝ) = -(k : ℝ) := by
          have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [abs_of_nonpos (sub_nonpos.mpr hwb), neg_sub]
        dsimp only [w, b]
        rw [abs_of_nonpos hk_neg, htoNat, Real.log_div hL_pos.ne' (by linarith)]
      have hpos_term : ∀ k ∈ Jpos, |w k - b| = Real.log (X / ((k.toNat : ℝ) + 1)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
        have hka_le : |(k : ℝ)| + 1 ≤ X := by
          rw [abs_of_nonneg hk_pos]
          have h_int : k + 1 ≤ (J.card : ℤ) := by omega
          dsimp only [X]
          exact_mod_cast h_int
        have hwb : w k ≤ b := Real.log_le_log (by positivity) hka_le
        have htoNat : (k.toNat : ℝ) = (k : ℝ) := by
          have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [abs_of_nonpos (sub_nonpos.mpr hwb), neg_sub]
        dsimp only [w, b]
        rw [abs_of_nonneg hk_pos, htoNat, Real.log_div hL_pos.ne' (by linarith)]
      have hsum_neg : ∑ k ∈ Jneg, |w k - b| ≤ X := by
        rw [Finset.sum_congr rfl hneg_term]
        exact sum_log_div_succ_le hneg_inj hL_pos
      have hsum_pos : ∑ k ∈ Jpos, |w k - b| ≤ X := by
        rw [Finset.sum_congr rfl hpos_term]
        exact sum_log_div_succ_le hpos_inj hL_pos
      have h0_term : |w 0 - b| ≤ X := by
        have hL1 : (1 : ℝ) ≤ X := by
          have : 1 ≤ J.card := hJne.card_pos
          dsimp only [X]
          exact_mod_cast this
        have hw0 : w 0 = 0 := by simp [w]
        have hb0 : 0 ≤ b := Real.log_nonneg hL1
        rw [hw0, zero_sub, abs_neg, abs_of_nonneg hb0]
        exact (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
      have htot : ∑ k ∈ J, |w k - b| ≤ 3 * X := by linarith
      have hosc := discreteMeanOsc_le_two_mul_sub w hJne b
      have hdiv : (∑ k ∈ J, |w k - b|) / (J.card : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hL_pos]
        simpa [X, mul_comm] using htot
      linarith

/-- Strict inclusion witness: `k ↦ Real.log (|(k : ℝ)| + 1)` belongs to `BMO(ℤ)`. -/
theorem memDiscreteBMO_log_abs_add_one :
    MemDiscreteBMO (fun k : ℤ ↦ Real.log (|(k : ℝ)| + 1)) :=
  (discreteBMOSeminorm_log_abs_add_one_le).trans_lt (by norm_num)

/-- Unboundedness of `k ↦ Real.log (|(k : ℝ)| + 1)`: `ℓ^∞(ℤ) ⊂neq BMO(ℤ)`. -/
theorem not_bdd_log_abs_add_one :
    ¬ ∃ C : ℝ, ∀ k : ℤ, |Real.log (|(k : ℝ)| + 1)| ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp C)
  have hlog : C < Real.log (|(N : ℝ)| + 1) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [abs_of_nonneg hN0, ← Real.log_exp C]
    exact Real.log_lt_log (Real.exp_pos C) (by linarith)
  have hle : |Real.log (|(N : ℝ)| + 1)| ≤ C := by
    simpa only [Int.cast_natCast] using hC (N : ℤ)
  have habs_le : Real.log (|(N : ℝ)| + 1) ≤ |Real.log (|(N : ℝ)| + 1)| :=
    le_abs_self (Real.log (|(N : ℝ)| + 1))
  linarith

/-- Exact `BMO(ℤ)` seminorm of the Kronecker delta `Pi.single 0 1`: `‖δ₀‖_* = 1 / 2`. -/
theorem discreteBMOSeminorm_single_zero :
    discreteBMOSeminorm (Pi.single 0 (1 : ℝ)) = ENNReal.ofReal (1 / 2) := by
  let a : ℤ → ℝ := Pi.single 0 1
  refine le_antisymm ?_ ?_
  · refine discreteBMOSeminorm_le fun J hJ ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases h0 : (0 : ℤ) ∈ J
    · have hsum : ∑ k ∈ J, a k = 1 := by
        rw [← Finset.add_sum_erase J a h0]
        have hzero : ∑ k ∈ J.erase 0, a k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk) _
        simp [a, hzero]
      have hcard_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
      have hone_le : (1 : ℝ) ≤ (J.card : ℝ) := Nat.one_le_cast.mpr hJ.card_pos
      have havg : discreteIntervalAvg a J = 1 / (J.card : ℝ) := by
        rw [discreteIntervalAvg_of_nonempty a hJ.nonempty, hsum]
      have hosc_sum :
          ∑ k ∈ J, |a k - discreteIntervalAvg a J| =
            2 * ((J.card : ℝ) - 1) / (J.card : ℝ) := by
        rw [← Finset.add_sum_erase J (fun k ↦ |a k - discreteIntervalAvg a J|) h0, havg]
        have h0_term : |a 0 - 1 / (J.card : ℝ)| = 1 - 1 / (J.card : ℝ) := by
          simp only [a, Pi.single_eq_same]
          exact abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hone_le hcard_pos.le))
        have herase_term :
            ∑ k ∈ J.erase 0, |a k - 1 / (J.card : ℝ)| =
              ((J.card : ℝ) - 1) * (1 / (J.card : ℝ)) := by
          have hcongr :
              ∑ k ∈ J.erase 0, |a k - 1 / (J.card : ℝ)| =
                ∑ _k ∈ J.erase 0, (1 / (J.card : ℝ)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [a, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0,
            Nat.cast_sub hJ.card_pos, Nat.cast_one]
        rw [h0_term, herase_term]
        field_simp
        ring
      rw [discreteMeanOsc_of_nonempty a hJ.nonempty, hosc_sum, div_div, ← sq]
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [sq_nonneg ((J.card : ℝ) - 2)]
    · have hne : ∀ k ∈ J, k ≠ 0 := fun k hk h ↦ h0 (h ▸ hk)
      have havg : discreteIntervalAvg a J = 0 := by
        rw [discreteIntervalAvg_of_nonempty a hJ.nonempty]
        have hsum : ∑ k ∈ J, a k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ Pi.single_eq_of_ne (hne k hk) _
        simp [hsum]
      have hosc : discreteMeanOsc a J = 0 := by
        rw [discreteMeanOsc_of_nonempty a hJ.nonempty, havg]
        have hsum : ∑ k ∈ J, |a k - 0| = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [a, Pi.single_eq_of_ne (hne k hk)]
        rw [hsum, zero_div]
      rw [hosc]
      norm_num
  · let J01 : Finset ℤ := Finset.Icc 0 1
    have hJ01 : IsDiscreteInterval J01 := isDiscreteInterval_Icc zero_le_one
    have hosc01 : discreteMeanOsc a J01 = 1 / 2 := by
      have hJeq : J01 = {0, 1} := by decide
      have hsum : ∑ k ∈ J01, a k = 1 := by simp [hJeq, a]
      have hcard : (J01.card : ℝ) = 2 := by norm_num [hJeq]
      have havg : discreteIntervalAvg a J01 = 1 / 2 := by
        rw [discreteIntervalAvg_of_nonempty a hJ01.nonempty, hsum, hcard]
      rw [discreteMeanOsc_of_nonempty a hJ01.nonempty, havg, hcard]
      simp only [hJeq, Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
        Finset.sum_singleton, a, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero]
      norm_num
    rw [← hosc01]
    exact discreteMeanOsc_le_discreteBMOSeminorm hJ01

/-- Non-constant membership witness: `Pi.single 0 1 ∈ BMO(ℤ)`. -/
theorem memDiscreteBMO_single_zero : MemDiscreteBMO (Pi.single 0 (1 : ℝ)) := by
  rw [memDiscreteBMO_iff, discreteBMOSeminorm_single_zero]
  exact ENNReal.ofReal_lt_top

/-- Pointwise divergence of `M^#` on the identity sequence: `M^# id(m) = ⊤` for all `m : ℤ`. -/
theorem discreteSharpMaximalENorm_id_eq_top (m : ℤ) :
    discreteSharpMaximalENorm (fun k : ℤ ↦ (k : ℝ)) m = ⊤ := by
  refine top_unique (not_lt.mp fun hlt ↦ ?_)
  let a : ℤ → ℝ := fun k ↦ (k : ℝ)
  set C : ℝ := discreteSharpMaximal a m
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (max C 0 + 1))
  let J : Finset ℤ := discreteSymmInterval m (2 * N)
  have hJ : IsDiscreteInterval J := isDiscreteInterval_discreteSymmInterval m (2 * N)
  have hmJ : m ∈ J := self_mem_discreteSymmInterval m (2 * N)
  have hsum_symm : ∑ k ∈ J, a k = (J.card : ℝ) * (m : ℝ) := by
    have hbij : ∑ k ∈ J, a k = ∑ k ∈ J, a (2 * m - k) := by
      refine Finset.sum_bij (fun k _ ↦ 2 * m - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_discreteSymmInterval] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro k hk
        refine ⟨2 * m - k, ?_, by ring⟩
        rw [mem_discreteSymmInterval] at hk ⊢
        omega
      · intro k _
        simp [a]
    have hrefl : ∑ k ∈ J, a (2 * m - k) = 2 * (J.card : ℝ) * (m : ℝ) - ∑ k ∈ J, a k := by
      calc
        ∑ k ∈ J, a (2 * m - k)
          = ∑ k ∈ J, (2 * (m : ℝ) - a k) := Finset.sum_congr rfl fun k _ ↦ by
              simp only [a]
              push_cast
              ring
        _ = (∑ _k ∈ J, (2 * (m : ℝ))) - ∑ k ∈ J, a k := by
              rw [← Finset.sum_sub_distrib]
        _ = 2 * (J.card : ℝ) * (m : ℝ) - ∑ k ∈ J, a k := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
    linarith
  have havg : discreteIntervalAvg a J = (m : ℝ) := by
    have hcard_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    rw [discreteIntervalAvg_of_nonempty a hJ.nonempty, hsum_symm,
      mul_div_cancel_left₀ _ hcard_pos.ne']
  let Jpos : Finset ℤ := Finset.Icc (m + (N : ℤ)) (m + 2 * (N : ℤ))
  have hsub : Jpos ⊆ J := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [mem_discreteSymmInterval]
    omega
  have hJpos_card : Jpos.card = N + 1 := by
    rw [Int.card_Icc]
    omega
  have hosc_sum : ((N : ℝ) + 1) * (N : ℝ) ≤ ∑ k ∈ J, |a k - (m : ℝ)| := by
    calc
      ((N : ℝ) + 1) * (N : ℝ)
        = ∑ _k ∈ Jpos, (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hJpos_card, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ k ∈ Jpos, |a k - (m : ℝ)| := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hk_ge : (m : ℝ) + (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have hdiff_nonneg : 0 ≤ (k : ℝ) - (m : ℝ) := by
              have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
              linarith
            simpa [a, abs_of_nonneg hdiff_nonneg] using show (N : ℝ) ≤ (k : ℝ) - (m : ℝ) by linarith
      _ ≤ ∑ k ∈ J, |a k - (m : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  have hJ_card : (J.card : ℝ) = 4 * (N : ℝ) + 1 := by
    simp only [J, card_discreteSymmInterval, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hosc_ge : (N : ℝ) / 4 ≤ discreteMeanOsc a J := by
    rw [discreteMeanOsc_of_nonempty a hJ.nonempty, havg, le_div_iff₀ hcard_pos]
    calc
      (N : ℝ) / 4 * (J.card : ℝ)
        = (N : ℝ) * (4 * (N : ℝ) + 1) / 4 := by rw [hJ_card]; ring
      _ ≤ (N : ℝ) * (4 * ((N : ℝ) + 1)) / 4 := by
          have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
          nlinarith
      _ = ((N : ℝ) + 1) * (N : ℝ) := by ring
      _ ≤ ∑ k ∈ J, |a k - (m : ℝ)| := hosc_sum
  have hle : discreteMeanOsc a J ≤ C := discreteMeanOsc_le_discreteSharpMaximal hJ hmJ hlt
  have hN_lt : C < (N : ℝ) / 4 := by
    have hmax : C ≤ max C 0 := le_max_left C 0
    linarith
  linarith

/-- The identity sequence `k ↦ (k : ℝ)` has infinite `BMO(ℤ)` seminorm. -/
theorem discreteBMOSeminorm_id_eq_top : discreteBMOSeminorm (fun k : ℤ ↦ (k : ℝ)) = ⊤ :=
  top_unique <| (discreteSharpMaximalENorm_id_eq_top 0).symm.trans_le
    (discreteSharpMaximalENorm_le_discreteBMOSeminorm _ 0)

/-- Non-tautology witness: the identity sequence `k ↦ (k : ℝ)` does not belong to `BMO(ℤ)`. -/
theorem not_memDiscreteBMO_id : ¬ MemDiscreteBMO (fun k : ℤ ↦ (k : ℝ)) := by
  rw [memDiscreteBMO_iff, discreteBMOSeminorm_id_eq_top]
  exact lt_irrefl ⊤

end PaperLib.Analysis.DiscreteBMO
