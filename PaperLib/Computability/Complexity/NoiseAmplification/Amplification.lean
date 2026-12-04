/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.NoiseAmplification.HybridReplacement

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell's Noise-Stability Hardness Amplification Within NP

This module formalizes O'Donnell's noise-stability hardness amplification theorem within
$\mathrm{NP}$ (O'Donnell 2004; O'Donnell 2014; Arora and Barak 2009), building on the hybrid
hard-core replacement infrastructure (`NoiseAmplification.HybridReplacement`), and establishing:

1. **General amplification theorems**: `odonnell_noiseStab_amplification_of_hardcore`,
   `odonnell_noiseStab_amplification` (inverse-logarithmic threshold),
   `odonnell_noiseStab_amplification_omega` (explicit `Ω(α^4 δ^2 / k^2 · S)` threshold), and
   `odonnell_noiseStab_amplification_one_sub_two_mul` (`(1 - 2 * δ)` form).
2. **Explicit monotone amplification via `GeneralTribes ∘ RecMaj₃`**:
   `odonnell_amplification_tribes_recMaj3` and `odonnell_amplification_to_inv_sqrt`, achieving
   hardness `1 / 2 + α` and `1 / 2 + 1 / √S'` with a monotone combiner.
3. **Monotone barrier and non-vacuity witnesses**: `monotone_combiner_noiseStab_barrier` showing the
   matching `Ω((1 - δ) / k)` lower barrier on balanced monotone combiners, together with concrete
   finite parity and 3-majority witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

- R. O'Donnell, "Hardness amplification within NP", *Journal of Computer and System Sciences* 69
  (2004), 68--94, DOI `10.1016/j.jcss.2004.04.001`.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
- R. Impagliazzo, "Hard-core distributions for somewhat hard problems", *Proceedings of the 36th
  Annual Symposium on Foundations of Computer Science (FOCS 1995)*, IEEE, 1995, pp. 538--545.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 19, DOI `10.1017/CBO9780511804090`, ISBN 978-0-521-42426-4,
  Zbl 1193.68112.
-/

public section

noncomputable section

open BooleanFunction
open scoped BigOperators BooleanFunction
open PaperLib.BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

namespace PaperLib.Complexity

/-! ### 1. O'Donnell's Noise-Stability Hardness Amplification Theorems -/

section Amplification

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Core Hard-Core Amplification Step**:
from `(μ, 1 / 2 + ε, S' + 1)`-hardness on a `δ`-dense exact-mass measure `μ` (`0 < δ < 1`) and
noise stability bound on `C`, `combineProdBoolFun C f` is `(1 / 2 + α, S')`-average-case hard. -/
theorem odonnell_noiseStab_amplification_of_hardcore {k S' : ℕ} {δ ε α_tgt : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hε0 : 0 ≤ ε)
    {μ : (α → Bool) → ℝ} (hμ : IsDenseMeasure δ μ)
    (hmass : ∑ ω : α → Bool, μ ω = δ * (Fintype.card (α → Bool) : ℝ))
    {f : (α → Bool) → Bool} (hf : IsHardOnMeasure f μ (1 / 2 + ε) (S' + 1))
    {C : (Fin k → Bool) → Bool}
    (hstab : (1 / 2 : ℝ) * Real.sqrt (noiseStab (1 - δ) (fun z ↦ boolSign (C z)) +
        2 * (k : ℝ) * ((|cubeExpect (fun ω ↦ boolSign (f ω))| / 2 + δ * ε) / (1 - δ))) +
      (k : ℝ) * δ * ε ≤ α_tgt) :
    IsAverageCaseHard (combineProdBoolFun C f) (1 / 2 + α_tgt) S' := by
  have hpos : (0 : ℝ) < ∑ _v : (Fin k × α) → Bool, (1 : ℝ) := by simp
  rw [isAverageCaseHard_def, isHardOnMeasure_iff_measureAgreement hpos]
  intro D hD
  rw [measureAgreement_one_eq_half_add_half_cubeExpect]
  let Pμ := hardcoreDist δ μ
  let Pν := compHardcoreDist δ μ
  have hhyb := abs_cubeExpect_combine_sub_coupledExpect_rerand_le D C f hδ0 hδ1.le hμ hmass
    (hf.mono_size (Nat.add_le_add_right hD 1))
  let E_rerand := coupledExpect Pμ Pν δ
    (fun x H ↦ boolSign (D.eval (Function.uncurry x)) *
      cubeExpect (fun r ↦ boolSign (C (rerandomize f x H r))))
  let β := (|cubeExpect (fun ω ↦ boolSign (f ω))| / 2 + δ * ε) / (1 - δ)
  have hβ : |(∑ ω : α → Bool, if f ω = true then Pν ω else 0) - 1 / 2| ≤ β :=
    hardcore_bias_le_of_isHardOnMeasure hδ0 hδ1 hμ hmass hf
  have hsq : E_rerand ^ 2 ≤ noiseStab (1 - δ) (fun z ↦ boolSign (C z)) + 2 * (k : ℝ) * β := by
    refine sq_coupledExpect_rerand_le_noiseStab_add hδ0.le hδ1.le (hardcoreDist_nonneg hδ0 hμ)
      (sum_hardcoreDist hδ0 hmass) (compHardcoreDist_nonneg hμ) (sum_compHardcoreDist hmass) f
      hβ (fun z ↦ boolSign (C z)) (fun z ↦ ?_) (fun x _ ↦ boolSign (D.eval (Function.uncurry x)))
      (fun x _ ↦ ?_)
    · rcases boolSign_eq_one_or_neg_one (C z) with h | h <;> rw [h] <;> norm_num
    · rcases boolSign_eq_one_or_neg_one (D.eval (Function.uncurry x)) with h | h <;>
        rw [h] <;> norm_num
  have hrerand_abs : |E_rerand| ≤
      Real.sqrt (noiseStab (1 - δ) (fun z ↦ boolSign (C z)) + 2 * (k : ℝ) * β) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hE_le : cubeExpect (fun v : (Fin k × α) → Bool ↦
        boolSign (D.eval v) * boolSign (combineProdBoolFun C f v)) ≤
      |E_rerand| + 2 * (k : ℝ) * δ * ε := by
    have := (abs_sub_le_iff.mp hhyb).1
    linarith [le_abs_self E_rerand]
  have hcomb : 1 / 2 + (1 / 2) * cubeExpect (fun v : (Fin k × α) → Bool ↦
        boolSign (D.eval v) * boolSign (combineProdBoolFun C f v)) ≤
      1 / 2 + ((1 / 2 : ℝ) * Real.sqrt (noiseStab (1 - δ) (fun z ↦ boolSign (C z)) +
        2 * (k : ℝ) * β) + (k : ℝ) * δ * ε) := by
    linarith [hrerand_abs, hE_le]
  exact hcomb.trans (by linarith [hstab])

/-- **O'Donnell's Noise-Stability Hardness Amplification Theorem** (inverse-logarithmic threshold):
if `f : (α → Bool) → Bool` is balanced (`cubeExpect (σ ∘ f) = 0`) and `(1 - δ, S)`-average-case
hard (`0 < δ ≤ 1 / 2`), and `C : (Fin k → Bool) → Bool` (`k ≥ 1`) satisfies
`noiseStab (1 - δ) (σ ∘ C) ≤ α_tgt ^ 2` (`0 < α_tgt < 1`), then `combineProdBoolFun C f` is
`(1 / 2 + α_tgt, S')`-average-case hard whenever `S` and `S'` satisfy Impagliazzo's inverse-log
bounds for `ε = α_tgt ^ 2 / (16 * k)`. -/
theorem odonnell_noiseStab_amplification {k S S' : ℕ} {δ α_tgt : ℝ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hα0 : 0 < α_tgt) (hα1 : α_tgt < 1)
    {f : (α → Bool) → Bool} (hf_bal : cubeExpect (fun ω ↦ boolSign (f ω)) = 0)
    (hf_hard : IsAverageCaseHard f (1 - δ) S)
    {C : (Fin k → Bool) → Bool}
    (hC_stab : noiseStab (1 - δ) (fun z ↦ boolSign (C z)) ≤ α_tgt ^ 2)
    (hthresh :
      let ε := α_tgt ^ 2 / (16 * (k : ℝ))
      2 * (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S ∧
      (S' : ℝ) + 1 ≤ (α_tgt ^ 2 / (16 * (k : ℝ))) ^ 2 /
        (32 * Real.log (2 / ((α_tgt ^ 2 / (16 * (k : ℝ))) * δ))) * (S : ℝ)) :
    IsAverageCaseHard (combineProdBoolFun C f) (1 / 2 + α_tgt) S' := by
  let ε : ℝ := α_tgt ^ 2 / (16 * (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    have h1 : α_tgt ^ 2 < 1 := by nlinarith
    have h2 : (16 : ℝ) ≤ 16 * (k : ℝ) := by nlinarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rcases impagliazzo_hardcore_measure_inv_log hδ0 (by linarith) hε0 hε1 hf_hard hthresh.1 with
    ⟨μ, hμ, hmass, hhard_floor⟩
  have hS'_le : S' + 1 ≤ Nat.floor (ε ^ 2 / (32 * Real.log (2 / (ε * δ))) * (S : ℝ)) :=
    Nat.le_floor (by simpa [ε] using hthresh.2)
  have hhard := hhard_floor.mono_size hS'_le
  refine odonnell_noiseStab_amplification_of_hardcore hδ0 (by linarith) hε0.le hμ hmass hhard ?_
  rw [hf_bal, abs_zero, zero_div, zero_add]
  have hδ_div : δ / (1 - δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2k : 2 * (k : ℝ) * (δ * ε / (1 - δ)) ≤ α_tgt ^ 2 / 8 := by
    have hle1 : δ * ε / (1 - δ) ≤ ε := by
      rw [show δ * ε / (1 - δ) = (δ / (1 - δ)) * ε by ring]
      exact mul_le_of_le_one_left hε0.le hδ_div
    have hle2 : 2 * (k : ℝ) * ε = α_tgt ^ 2 / 8 := by
      simp only [ε]; field_simp [hkpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 2 * (k : ℝ))]
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (noiseStab (1 - δ) (fun z ↦ boolSign (C z)) +
      2 * (k : ℝ) * (δ * ε / (1 - δ))) ≤ (3 / 4 : ℝ) * α_tgt := by
    have hinside : noiseStab (1 - δ) (fun z ↦ boolSign (C z)) +
        2 * (k : ℝ) * (δ * ε / (1 - δ)) ≤ (3 / 2 * α_tgt) ^ 2 := by
      nlinarith [hC_stab, h2k]
    have hle := Real.sqrt_le_sqrt hinside
    rw [Real.sqrt_sq (by positivity)] at hle
    linarith
  have hkδε : (k : ℝ) * δ * ε ≤ (1 / 4 : ℝ) * α_tgt := by
    have h1 : (k : ℝ) * δ * ε ≤ (k : ℝ) * (1 / 2) * ε := by gcongr
    have h2 : (k : ℝ) * (1 / 2) * ε = α_tgt ^ 2 / 32 := by
      simp only [ε]; field_simp [hkpos.ne']; ring
    nlinarith
  linarith

/-- **O'Donnell's Noise-Stability Hardness Amplification (Polynomial `Ω(α^4 δ^2 / k^2 · S)` Form)**:
under the polynomial threshold `1024 / (ε^4 δ^2) ≤ S` and `δ ≤ ε = α^2 / (16 k)`,
`combineProdBoolFun C f` is `(1 / 2 + α, S')`-average-case hard whenever
`S' + 1 ≤ (1 / 128) ε^2 δ^2 S`. -/
theorem odonnell_noiseStab_amplification_omega {k S S' : ℕ} {δ α_tgt : ℝ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hα0 : 0 < α_tgt) (hα1 : α_tgt < 1)
    {f : (α → Bool) → Bool} (hf_bal : cubeExpect (fun ω ↦ boolSign (f ω)) = 0)
    (hf_hard : IsAverageCaseHard f (1 - δ) S)
    {C : (Fin k → Bool) → Bool}
    (hC_stab : noiseStab (1 - δ) (fun z ↦ boolSign (C z)) ≤ α_tgt ^ 2)
    (hδε : δ ≤ α_tgt ^ 2 / (16 * (k : ℝ)))
    (hS : 1024 / ((α_tgt ^ 2 / (16 * (k : ℝ))) ^ 4 * δ ^ 2) ≤ (S : ℝ))
    (hS' : (S' : ℝ) + 1 ≤ (1 / 128 : ℝ) * (α_tgt ^ 2 / (16 * (k : ℝ))) ^ 2 * δ ^ 2 * (S : ℝ)) :
    IsAverageCaseHard (combineProdBoolFun C f) (1 / 2 + α_tgt) S' := by
  let ε : ℝ := α_tgt ^ 2 / (16 * (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by
    have h1 : α_tgt ^ 2 < 1 := by nlinarith
    have h2 : (16 : ℝ) ≤ 16 * (k : ℝ) := by nlinarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rcases impagliazzo_hardcore_measure_omega hδ0 hδε hε1 hf_hard hS with
    ⟨μ, hμ, hmass, hhard_floor⟩
  have hS'_le : S' + 1 ≤ Nat.floor ((1 / 128 : ℝ) * ε ^ 2 * δ ^ 2 * (S : ℝ)) :=
    Nat.le_floor (by simpa [ε] using hS')
  have hhard := hhard_floor.mono_size hS'_le
  refine odonnell_noiseStab_amplification_of_hardcore hδ0 (by linarith) hε0.le hμ hmass hhard ?_
  rw [hf_bal, abs_zero, zero_div, zero_add]
  have hδ_div : δ / (1 - δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2k : 2 * (k : ℝ) * (δ * ε / (1 - δ)) ≤ α_tgt ^ 2 / 8 := by
    have hle1 : δ * ε / (1 - δ) ≤ ε := by
      rw [show δ * ε / (1 - δ) = (δ / (1 - δ)) * ε by ring]
      exact mul_le_of_le_one_left hε0.le hδ_div
    have hle2 : 2 * (k : ℝ) * ε = α_tgt ^ 2 / 8 := by
      simp only [ε]; field_simp [hkpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 2 * (k : ℝ))]
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (noiseStab (1 - δ) (fun z ↦ boolSign (C z)) +
      2 * (k : ℝ) * (δ * ε / (1 - δ))) ≤ (3 / 4 : ℝ) * α_tgt := by
    have hinside : noiseStab (1 - δ) (fun z ↦ boolSign (C z)) +
        2 * (k : ℝ) * (δ * ε / (1 - δ)) ≤ (3 / 2 * α_tgt) ^ 2 := by
      nlinarith [hC_stab, h2k]
    have hle := Real.sqrt_le_sqrt hinside
    rw [Real.sqrt_sq (by positivity)] at hle
    linarith
  have hkδε : (k : ℝ) * δ * ε ≤ (1 / 4 : ℝ) * α_tgt := by
    have h1 : (k : ℝ) * δ * ε ≤ (k : ℝ) * (1 / 2) * ε := by gcongr
    have h2 : (k : ℝ) * (1 / 2) * ε = α_tgt ^ 2 / 32 := by
      simp only [ε]; field_simp [hkpos.ne']; ring
    nlinarith
  linarith

/-- `(1 - 2 * δ)` noise-parameter corollary of `odonnell_noiseStab_amplification`
(for `0 < δ ≤ 1/4`). -/
theorem odonnell_noiseStab_amplification_one_sub_two_mul {k S S' : ℕ} {δ α_tgt : ℝ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hα0 : 0 < α_tgt) (hα1 : α_tgt < 1)
    {f : (α → Bool) → Bool} (hf_bal : cubeExpect (fun ω ↦ boolSign (f ω)) = 0)
    (hf_hard : IsAverageCaseHard f (1 - 2 * δ) S)
    {C : (Fin k → Bool) → Bool}
    (hC_stab : noiseStab (1 - 2 * δ) (fun z ↦ boolSign (C z)) ≤ α_tgt ^ 2)
    (hthresh :
      let ε := α_tgt ^ 2 / (16 * (k : ℝ))
      2 * (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * (2 * δ)))) + 1) *
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * (2 * δ)))) + 2) ≤ S ∧
      (S' : ℝ) + 1 ≤ (α_tgt ^ 2 / (16 * (k : ℝ))) ^ 2 /
        (32 * Real.log (2 / ((α_tgt ^ 2 / (16 * (k : ℝ))) * (2 * δ)))) * (S : ℝ)) :
    IsAverageCaseHard (combineProdBoolFun C f) (1 / 2 + α_tgt) S' :=
  odonnell_noiseStab_amplification hk (by linarith) (by linarith) hα0 hα1 hf_bal hf_hard
    hC_stab hthresh

private lemma cubeExpect_pi_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (φ : (κ → Bool) → ℝ) :
    cubeExpect (fun x : ι → Bool ↦ φ (x ∘ e.symm)) = cubeExpect φ := by
  let ePi : (ι → Bool) ≃ (κ → Bool) := Equiv.piCongrLeft (fun _ ↦ Bool) e
  have hePi : ∀ z : ι → Bool, z ∘ e.symm = ePi z := fun z ↦ by
    ext k; simp [ePi, Equiv.piCongrLeft]
  simp_rw [hePi]
  rw [cubeExpect_def, cubeExpect_def]
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  rw [hcard, Fintype.sum_equiv ePi _ φ (fun _ ↦ rfl)]

private lemma noiseStab_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : ℝ) (f : (κ → Bool) → ℝ) :
    noiseStab ρ (fun x : ι → Bool ↦ f (x ∘ e.symm)) = noiseStab ρ f := by
  rw [noiseStab_eq_cubeExpect_sum_noiseKernel, noiseStab_eq_cubeExpect_sum_noiseKernel]
  rw [← cubeExpect_pi_comp_equiv e]
  congr 1; ext y
  let ePi : (ι → Bool) ≃ (κ → Bool) := Equiv.piCongrLeft (fun _ ↦ Bool) e
  have hePi : ∀ z : ι → Bool, z ∘ e.symm = ePi z := fun z ↦ by
    ext k; simp [ePi, Equiv.piCongrLeft]
  simp_rw [hePi]
  rw [← Fintype.sum_equiv ePi]
  intro x
  have hK : noiseKernel ρ y x = noiseKernel ρ (y ∘ e.symm) (ePi x) := by
    simp only [noiseKernel_def]
    rw [← Fintype.prod_equiv e]
    intro i
    simp [ePi, Equiv.piCongrLeft]
  rw [hK, hePi y]

private lemma monotone_comp_equiv {ι κ : Type*} (e : ι ≃ κ) {f : (κ → Bool) → Bool}
    (hf : Monotone f) : Monotone (fun x : ι → Bool ↦ f (x ∘ e.symm)) :=
  fun _ _ hxy ↦ hf fun k ↦ hxy (e.symm k)

private def boolPredOfAntitone {ι : Type*} (G : (ι → Bool) → ℝ) : (ι → Bool) → Bool :=
  fun x ↦ decide (G x = -1)

private lemma monotone_boolPredOfAntitone {ι : Type*} {G : (ι → Bool) → ℝ}
    (hG_anti : Antitone G) (hG_bool : IsBoolValued G) :
    Monotone (boolPredOfAntitone G) := fun x y hxy ↦ by
  classical
  simp only [boolPredOfAntitone]
  rcases isBoolValued_iff.mp hG_bool x with hx | hx <;>
    rcases isBoolValued_iff.mp hG_bool y with hy | hy
  · simp [hx, hy]
  · simp [hx, hy]
  · have hle := hG_anti hxy
    rw [hx, hy] at hle
    norm_num at hle
  · simp [hx, hy]

private lemma boolSign_boolPredOfAntitone {ι : Type*} {G : (ι → Bool) → ℝ}
    (hG_bool : IsBoolValued G) (x : ι → Bool) :
    boolSign (boolPredOfAntitone G x) = G x := by
  classical
  simp only [boolPredOfAntitone]
  rcases isBoolValued_iff.mp hG_bool x with hx | hx
  · have hd : decide ((1 : ℝ) = -1) = false := by norm_num
    rw [hx, hd, boolSign_false]
  · have hd : decide ((-1 : ℝ) = -1) = true := by norm_num
    rw [hx, hd, boolSign_true]

private lemma exists_balanced_generalTribes_noiseStab_le {w : ℕ} (hw : 2 ≤ w) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ^ w ∧
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / (w : ℝ) →
        noiseStab ρ (generalTribesFun m w) ≤ 9 * (2 : ℝ)⁻¹ ^ w := by
  let q : ℝ := 1 - (2 : ℝ)⁻¹ ^ w
  have h2w_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ w := by positivity
  have h2w_le : (2 : ℝ)⁻¹ ^ w ≤ 1 / 4 := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ w := pow_le_pow_right₀ (by norm_num) hw
    rw [inv_pow]
    exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have h2pow_pos : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
  have hex : ∃ n : ℕ, q ^ (n + 1) < 1 / 2 := by
    refine ⟨2 ^ w - 1, ?_⟩
    have hsucc : 2 ^ w - 1 + 1 = 2 ^ w := Nat.sub_add_cancel h2pow_pos
    rw [hsucc]
    have hle_exp : q ^ (2 ^ w) ≤ Real.exp (-1) := by
      have h1 : q ≤ Real.exp (-(2 : ℝ)⁻¹ ^ w) := by
        simpa [q, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ w)
      calc q ^ (2 ^ w) ≤ (Real.exp (-(2 : ℝ)⁻¹ ^ w)) ^ (2 ^ w) := pow_le_pow_left₀ hq0 h1 _
        _ = Real.exp (((2 ^ w : ℕ) : ℝ) * (-(2 : ℝ)⁻¹ ^ w)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-1) := by
            congr 1; push_cast; rw [mul_neg, inv_pow, mul_inv_cancel₀ (by positivity)]
    exact hle_exp.trans_lt (by linarith [Real.exp_neg_one_lt_d9])
  classical
  let m₀ := Nat.find hex
  have hm₀_spec : q ^ (m₀ + 1) < 1 / 2 := Nat.find_spec hex
  have hm₀_le : m₀ ≤ 2 ^ w - 1 := Nat.find_le (by
    have hsucc : 2 ^ w - 1 + 1 = 2 ^ w := Nat.sub_add_cancel h2pow_pos
    rw [hsucc]
    have h1 : q ≤ Real.exp (-(2 : ℝ)⁻¹ ^ w) := by
      simpa [q, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(2 : ℝ)⁻¹ ^ w)
    calc q ^ (2 ^ w) ≤ (Real.exp (-(2 : ℝ)⁻¹ ^ w)) ^ (2 ^ w) := pow_le_pow_left₀ hq0 h1 _
      _ = Real.exp (((2 ^ w : ℕ) : ℝ) * (-(2 : ℝ)⁻¹ ^ w)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-1) := by
          congr 1; push_cast; rw [mul_neg, inv_pow, mul_inv_cancel₀ (by positivity)]
      _ < 1 / 2 := by linarith [Real.exp_neg_one_lt_d9])
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    rw [hz, zero_add, pow_one] at hm₀_spec
    dsimp [q] at hm₀_spec
    linarith
  have hm₀_ge : 1 / 2 ≤ q ^ m₀ := by
    have hlt := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
    rw [Nat.sub_add_cancel hm₀_pos] at hlt
    exact not_lt.mp hlt
  let m : ℕ := if |2 * q ^ m₀ - 1| ≤ |2 * q ^ (m₀ + 1) - 1| then m₀ else m₀ + 1
  have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
  have hm_le : m ≤ 2 ^ w := by dsimp [m]; split_ifs <;> omega
  have hgap : |2 * q ^ m - 1| ≤ (2 : ℝ)⁻¹ ^ w := by
    have hpos_m0 : 0 ≤ 2 * q ^ m₀ - 1 := by linarith
    have hneg_m1 : 2 * q ^ (m₀ + 1) - 1 < 0 := by linarith
    have hsum_abs : |2 * q ^ m₀ - 1| + |2 * q ^ (m₀ + 1) - 1| = 2 * (q ^ m₀ - q ^ (m₀ + 1)) := by
      rw [abs_of_nonneg hpos_m0, abs_of_neg hneg_m1]; ring
    have hdiff_le : q ^ m₀ - q ^ (m₀ + 1) ≤ (2 : ℝ)⁻¹ ^ w := by
      have hfac : q ^ m₀ - q ^ (m₀ + 1) = q ^ m₀ * (2 : ℝ)⁻¹ ^ w := by
        rw [pow_succ]; simp only [q]; ring
      rw [hfac]
      exact mul_le_of_le_one_left h2w_pos.le (pow_le_one₀ hq0 hq1)
    have hmin : min |2 * q ^ m₀ - 1| |2 * q ^ (m₀ + 1) - 1| ≤ (2 : ℝ)⁻¹ ^ w := by
      linarith [min_le_left |2 * q ^ m₀ - 1| |2 * q ^ (m₀ + 1) - 1|,
        min_le_right |2 * q ^ m₀ - 1| |2 * q ^ (m₀ + 1) - 1|]
    dsimp [m]
    split_ifs with hcmp
    · simpa [min_eq_left hcmp] using hmin
    · have hgt := le_of_lt (not_le.mp hcmp)
      simpa [min_eq_right hgt] using hmin
  refine ⟨m, hm1, hm_le, fun {ρ} hρ0 hρw ↦ ?_⟩
  have hρ1 : ρ ≤ 1 :=
    hρw.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ w)))
  have hbase := noiseStab_generalTribesFun_le m w hρ0 hρ1
  have hcb_sq : (cubeExpect (generalTribesFun m w)) ^ 2 ≤ (2 : ℝ)⁻¹ ^ w := by
    rw [cubeExpect_generalTribesFun]
    have habs : |2 * q ^ m - 1| ≤ (2 : ℝ)⁻¹ ^ w := hgap
    have hsq : (2 * q ^ m - 1) ^ 2 ≤ ((2 : ℝ)⁻¹ ^ w) ^ 2 := by
      rw [← sq_abs (2 * q ^ m - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hpow2 : ((2 : ℝ)⁻¹ ^ w) ^ 2 ≤ (2 : ℝ)⁻¹ ^ w := by
      rw [sq]
      exact mul_le_of_le_one_left h2w_pos.le (pow_le_one₀ (by positivity) (by norm_num))
    exact hsq.trans hpow2
  have hexp_bound : (1 + ρ) ^ w - 1 ≤ 2 := by
    have h1 : 1 + ρ ≤ Real.exp ρ := by simpa [add_comm] using Real.add_one_le_exp ρ
    have h2 : (1 + ρ) ^ w ≤ Real.exp ((w : ℝ) * ρ) := by
      calc (1 + ρ) ^ w ≤ (Real.exp ρ) ^ w := pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp ((w : ℝ) * ρ) := by rw [← Real.exp_nat_mul]
    have hwρ : (w : ℝ) * ρ ≤ 1 := by
      have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      exact (mul_le_mul_of_nonneg_left hρw hwpos.le).trans (by rw [mul_one_div_cancel hwpos.ne'])
    have h3 : Real.exp ((w : ℝ) * ρ) ≤ Real.exp 1 := Real.exp_le_exp.mpr hwρ
    linarith [Real.exp_one_lt_d9]
  have hm_real : (m : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hm_le
  have hterm2 : 4 * (m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1) ≤ 8 * (2 : ℝ)⁻¹ ^ w := by
    have h1 : (m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w) ≤ (2 : ℝ)⁻¹ ^ w := by
      have hsplit : (2 : ℝ)⁻¹ ^ (2 * w) = (2 : ℝ)⁻¹ ^ w * (2 : ℝ)⁻¹ ^ w := by
        rw [two_mul, pow_add]
      rw [hsplit, ← mul_assoc]
      calc (m : ℝ) * (2 : ℝ)⁻¹ ^ w * (2 : ℝ)⁻¹ ^ w
          ≤ (2 : ℝ) ^ w * (2 : ℝ)⁻¹ ^ w * (2 : ℝ)⁻¹ ^ w := by gcongr
        _ = (2 : ℝ)⁻¹ ^ w := by
            rw [inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
    have hpos4 : 0 ≤ 4 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w)) := by positivity
    calc 4 * (m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w) * ((1 + ρ) ^ w - 1)
        = (4 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * w))) * ((1 + ρ) ^ w - 1) := by ring
      _ ≤ (4 * ((2 : ℝ)⁻¹ ^ w)) * 2 := by
          gcongr
          linarith [show (1 : ℝ) ≤ (1 + ρ) ^ w from one_le_pow₀ (by linarith)]
      _ = 8 * (2 : ℝ)⁻¹ ^ w := by ring
  linarith

/-- **O'Donnell's Monotone Amplification via `GeneralTribes ∘ RecMaj₃`**:
for any `0 < δ ≤ 1 / 2`, `0 < α_tgt < 1`, and balanced `(1 - δ, S)`-hard `f`, choosing `w ≥ 2`
with `9 * 2⁻¹ ^ w ≤ α_tgt ^ 2` yields a monotone combiner `C : (Fin m → Bool) → Bool` with
`1 ≤ m ≤ 2 ^ w * (1 / δ) ^ 7 * w ^ 7` such that `combineProdBoolFun C f` is
`(1 / 2 + α_tgt, S')`-average-case hard whenever `S` and `S'` satisfy the inverse-log
threshold. -/
theorem odonnell_amplification_tribes_recMaj3 {S S' w : ℕ} {δ α_tgt : ℝ}
    (hw : 2 ≤ w) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hα0 : 0 < α_tgt) (hα1 : α_tgt < 1)
    (hw_stab : 9 * (2 : ℝ)⁻¹ ^ w ≤ α_tgt ^ 2)
    {f : (α → Bool) → Bool} (hf_bal : cubeExpect (fun ω ↦ boolSign (f ω)) = 0)
    (hf_hard : IsAverageCaseHard f (1 - δ) S)
    (hthresh : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (2 : ℝ) ^ w * (1 / δ) ^ 7 * (w : ℝ) ^ 7 →
      let ε := α_tgt ^ 2 / (16 * (m : ℝ))
      2 * (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
        (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S ∧
      (S' : ℝ) + 1 ≤ ε ^ 2 / (32 * Real.log (2 / (ε * δ))) * (S : ℝ)) :
    ∃ (m : ℕ) (C : (Fin m → Bool) → Bool),
      1 ≤ m ∧ (m : ℝ) ≤ (2 : ℝ) ^ w * (1 / δ) ^ 7 * (w : ℝ) ^ 7 ∧
      Monotone C ∧
      IsAverageCaseHard (combineProdBoolFun C f) (1 / 2 + α_tgt) S' := by
  have hδ'0 : 0 < δ / 2 := by positivity
  have hδ'1 : δ / 2 ≤ 1 / 2 := by linarith
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hη0 : 0 < 1 / (w : ℝ) := by positivity
  have hη1 : 1 / (w : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ hw_pos (by norm_num)).mpr (by exact_mod_cast (by omega : 1 * 2 ≤ 1 * w))
  rcases exists_recMaj3_noiseStab_le hδ'0 hδ'1 hη0 hη1 with ⟨d, hd_card, hd_stab⟩
  rcases exists_balanced_generalTribes_noiseStab_le hw with ⟨m₀, hm₀1, hm₀_le, hm₀_stab⟩
  let ι := (Fin m₀ × Fin w) × Tree3 d
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let g_bool : (Fin m₀ × Fin w → Bool) → Bool := boolPredOfAntitone (generalTribesFun m₀ w)
  let h_bool : (Tree3 d → Bool) → Bool := boolPredOfAntitone (recMaj3Fun d)
  let C_raw : (ι → Bool) → Bool := blockComposeBool g_bool h_bool
  let C : (Fin m → Bool) → Bool := fun z ↦ C_raw (z ∘ e.symm)
  have hm_pos : 1 ≤ m := by
    have h2 : 1 ≤ Fintype.card (Tree3 d) := by
      rw [card_tree3]; exact Nat.one_le_pow _ _ (by decide)
    have hm_eq : m = (m₀ * w) * Fintype.card (Tree3 d) := by
      simp [m, ι, Fintype.card_prod, Fintype.card_fin]
    rw [hm_eq]
    exact Nat.mul_pos (Nat.mul_pos hm₀1 (by omega)) h2
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ w * (1 / δ) ^ 7 * (w : ℝ) ^ 7 := by
    have hm₀_real : (m₀ : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hm₀_le
    have hd' : (Fintype.card (Tree3 d) : ℝ) ≤ (1 / δ) ^ 7 * (w : ℝ) ^ 6 := by
      simpa [show 2 * (δ / 2) = δ by ring, one_div_one_div] using hd_card
    have hm_eq : (m : ℝ) = (m₀ : ℝ) * (w : ℝ) * (Fintype.card (Tree3 d) : ℝ) := by
      simp only [m, ι, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hm_eq]
    calc (m₀ : ℝ) * (w : ℝ) * (Fintype.card (Tree3 d) : ℝ)
        ≤ (2 : ℝ) ^ w * (w : ℝ) * ((1 / δ) ^ 7 * (w : ℝ) ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hm₀_real hw_pos.le) hd' (by positivity)
            (by positivity)
      _ = (2 : ℝ) ^ w * (1 / δ) ^ 7 * (w : ℝ) ^ 7 := by ring
  have hC_mono : Monotone C :=
    monotone_comp_equiv e (monotone_blockComposeBool
      (monotone_boolPredOfAntitone (antitone_generalTribesFun m₀ w)
        (isBoolValued_generalTribesFun m₀ w))
      (monotone_boolPredOfAntitone (antitone_recMaj3Fun d) (isBoolValued_recMaj3Fun d)))
  have hC_stab : noiseStab (1 - δ) (fun z ↦ boolSign (C z)) ≤ α_tgt ^ 2 := by
    have heq_fun : (fun z : Fin m → Bool ↦ boolSign (C z)) =
        fun z ↦ (fun x : ι → Bool ↦ boolSign (C_raw x)) (z ∘ e.symm) := rfl
    rw [heq_fun, noiseStab_comp_equiv e (1 - δ) (fun x ↦ boolSign (C_raw x))]
    have hraw_eq : (fun x : ι → Bool ↦ boolSign (C_raw x)) =
        blockComposeFun (generalTribesFun m₀ w) h_bool := by
      ext x
      simp only [C_raw, blockComposeBool_apply, blockComposeFun_apply, g_bool]
      exact boolSign_boolPredOfAntitone (isBoolValued_generalTribesFun m₀ w) _
    have hh_eq : (fun y : Tree3 d → Bool ↦ boolSign (h_bool y)) = recMaj3Fun d :=
      funext (boolSign_boolPredOfAntitone (isBoolValued_recMaj3Fun d))
    have hh_bal : cubeExpect (fun y : Tree3 d → Bool ↦ boolSign (h_bool y)) = 0 := by
      rw [hh_eq, cubeExpect_recMaj3Fun]
    rw [hraw_eq, noiseStab_blockComposeFun (1 - δ) (generalTribesFun m₀ w) hh_bal, hh_eq]
    have hd_stab' : noiseStab (1 - δ) (recMaj3Fun d) ≤ 1 / (w : ℝ) := by
      simpa [show 1 - 2 * (δ / 2) = 1 - δ by ring] using hd_stab
    have hstab_nn : 0 ≤ noiseStab (1 - δ) (recMaj3Fun d) := by
      rw [noiseStab_eq_sum_fourierWeight]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg (by linarith) _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (hm₀_stab hstab_nn hd_stab').trans hw_stab
  refine ⟨m, C, hm_pos, hm_le, hC_mono, ?_⟩
  exact odonnell_noiseStab_amplification hm_pos hδ0 hδ1 hα0 hα1 hf_bal hf_hard hC_stab
    (hthresh m hm_pos hm_le)

/-- **O'Donnell's Amplification to `1 / 2 + 1 / √S'`**:
for every `S' ≥ 4` and `0 < δ ≤ 1 / 2`, setting `w = Nat.clog 2 (9 * S')`, any balanced
`(1 - δ, S)`-average-case hard function `f` amplifies via `generalTribes ∘ recMaj3` to a
monotone combiner `C : (Fin m → Bool) → Bool` such that `combineProdBoolFun C f` is
`(1 / 2 + 1 / Real.sqrt S', S')`-average-case hard whenever `S` satisfies Impagliazzo's inverse-log
threshold for `α_tgt = 1 / Real.sqrt S'`. -/
theorem odonnell_amplification_to_inv_sqrt {S S' : ℕ} (hS'4 : 4 ≤ S') {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {f : (α → Bool) → Bool} (hf_bal : cubeExpect (fun ω ↦ boolSign (f ω)) = 0)
    (hf_hard : IsAverageCaseHard f (1 - δ) S)
    (hthresh :
      let w := Nat.clog 2 (9 * S')
      let α_tgt : ℝ := 1 / Real.sqrt (S' : ℝ)
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (2 : ℝ) ^ w * (1 / δ) ^ 7 * (w : ℝ) ^ 7 →
        let ε := α_tgt ^ 2 / (16 * (m : ℝ))
        2 * (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 1) *
          (2 * Nat.ceil ((4 / ε ^ 2) * Real.log (2 / (ε * δ))) + 2) ≤ S ∧
        (S' : ℝ) + 1 ≤ ε ^ 2 / (32 * Real.log (2 / (ε * δ))) * (S : ℝ)) :
    ∃ (m : ℕ) (C : (Fin m → Bool) → Bool),
      1 ≤ m ∧
      (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (9 * S') * (1 / δ) ^ 7 *
        (Nat.clog 2 (9 * S') : ℝ) ^ 7 ∧
      Monotone C ∧
      IsAverageCaseHard (combineProdBoolFun C f) (1 / 2 + 1 / Real.sqrt (S' : ℝ)) S' := by
  let w := Nat.clog 2 (9 * S')
  have hw_pow : 9 * S' ≤ 2 ^ w := Nat.le_pow_clog (by omega : 1 < 2) (9 * S')
  have hw : 2 ≤ w := by
    by_contra hlt
    have hw1 : w ≤ 1 := by omega
    have hpow2 : 2 ^ w ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hw1
    omega
  have hw_stab : 9 * (2 : ℝ)⁻¹ ^ w ≤ (1 / Real.sqrt (S' : ℝ)) ^ 2 := by
    have hS'pos : (0 : ℝ) < (S' : ℝ) := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hS'pos.le, inv_pow, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) hS'pos]
    have hpow : (9 : ℝ) * (S' : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hw_pow
    linarith
  have hα0 : 0 < 1 / Real.sqrt (S' : ℝ) := by positivity
  have hα1 : 1 / Real.sqrt (S' : ℝ) < 1 := by
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]
    have : (1 : ℝ) < (S' : ℝ) := by exact_mod_cast (by omega : 1 < S')
    linarith
  exact odonnell_amplification_tribes_recMaj3 hw hδ0 hδ1 hα0 hα1 hw_stab hf_bal hf_hard hthresh

/-- **Monotone Noise-Stability Barrier**: every balanced monotone combiner
`C : (Fin k → Bool) → Bool` satisfies `(1 - δ) / k ≤ noiseStab (1 - δ) (σ ∘ C)` for `0 ≤ δ ≤ 1`,
matching the polynomial loss in `odonnell_amplification_tribes_recMaj3`. -/
theorem monotone_combiner_noiseStab_barrier {k : ℕ} {C : (Fin k → Bool) → Bool}
    (hC_mono : Monotone C) (hC_bal : cubeExpect (fun z ↦ boolSign (C z)) = 0)
    {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) / (k : ℝ) ≤ noiseStab (1 - δ) (fun z ↦ boolSign (C z)) := by
  simpa [Fintype.card_fin] using
    div_card_le_noiseStab_boolSign_comp_of_monotone hC_mono hC_bal (sub_nonneg.mpr hδ1)

end Amplification

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

private def xor3Bool (x : Fin 3 → Bool) : Bool := bne (x 0) (bne (x 1) (x 2))

private lemma cubeExpect_xor3_eq_zero :
    cubeExpect (fun x : Fin 3 → Bool ↦ boolSign (xor3Bool x)) = 0 := by
  rw [cubeExpect_def, Fintype.card_fin]
  have hsum : (∑ x : Fin 3 → Bool, boolSign (xor3Bool x)) = 0 := by
    let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1, x 2)
        invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e3 (fun x ↦ boolSign (xor3Bool x))
      (fun p ↦ boolSign (bne p.1 (bne p.2.1 p.2.2))) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [boolSign_false, boolSign_true]
  have hsum_eqv : (@Finset.univ (Fin 3 → Bool) BooleanFunction.instFintypeBoolCube).sum
        (fun x ↦ boolSign (xor3Bool x)) = 0 := by
    rw [← hsum]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hsum_eqv, zero_div]

private lemma wire0_used_coord (w : BooleanCircuit.Wire (Fin 3) 0) :
    ∃ k₁ : Fin 3, ∀ (k : Fin 3) (x : Fin 3 → Bool) (prev : Fin 0 → Bool), k ≠ k₁ →
      w.evalVal (Function.update x k (!x k)) prev = w.evalVal x prev := by
  cases w with
  | const b => exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | input j =>
    exact ⟨j, fun k x _ hk ↦ by simp [Function.update_of_ne hk.symm]⟩
  | gate j => exact Fin.elim0 j

private lemma gate0_used_coords (g : BooleanCircuit.Gate (Fin 3) 0) :
    ∃ k₁ k₂ : Fin 3, ∀ (k : Fin 3) (x : Fin 3 → Bool) (prev : Fin 0 → Bool),
      k ≠ k₁ → k ≠ k₂ → g.evalVal (Function.update x k (!x k)) prev = g.evalVal x prev := by
  cases g with
  | compl w =>
    rcases wire0_used_coord w with ⟨k₁, hk₁⟩
    exact ⟨k₁, k₁, fun k x prev hk _ ↦ by simp [hk₁ k x prev hk]⟩
  | inf w₁ w₂ =>
    rcases wire0_used_coord w₁ with ⟨k₁, hk₁⟩
    rcases wire0_used_coord w₂ with ⟨k₂, hk₂⟩
    exact ⟨k₁, k₂, fun k x prev h1 h2 ↦ by simp [hk₁ k x prev h1, hk₂ k x prev h2]⟩
  | sup w₁ w₂ =>
    rcases wire0_used_coord w₁ with ⟨k₁, hk₁⟩
    rcases wire0_used_coord w₂ with ⟨k₂, hk₂⟩
    exact ⟨k₁, k₂, fun k x prev h1 h2 ↦ by simp [hk₁ k x prev h1, hk₂ k x prev h2]⟩

private lemma exists_ne_two_fin3 (k₁ k₂ : Fin 3) : ∃ k : Fin 3, k ≠ k₁ ∧ k ≠ k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

private lemma circuit_size_le_one_unused_coord (D : BooleanCircuit.Circuit (Fin 3))
    (hD : D.size ≤ 1) :
    ∃ k : Fin 3, ∀ x : Fin 3 → Bool,
      D.eval (Function.update x k (!x k)) = D.eval x := by
  rcases D with ⟨sz, gs, out⟩
  dsimp only at hD
  have hsz : sz = 0 ∨ sz = 1 := by omega
  rcases hsz with rfl | rfl
  · cases out with
    | const b => exact ⟨0, fun x ↦ by cases b <;> simp [BooleanCircuit.Circuit.eval_def]⟩
    | input j =>
      obtain ⟨k, hk, _⟩ := exists_ne_two_fin3 j j
      exact ⟨k, fun x ↦ by
        simp [BooleanCircuit.Circuit.eval_def, Function.update_of_ne hk.symm]⟩
    | gate j => exact Fin.elim0 j
  · cases out with
    | const b => exact ⟨0, fun x ↦ by cases b <;> simp [BooleanCircuit.Circuit.eval_def]⟩
    | input j =>
      obtain ⟨k, hk, _⟩ := exists_ne_two_fin3 j j
      exact ⟨k, fun x ↦ by
        simp [BooleanCircuit.Circuit.eval_def, Function.update_of_ne hk.symm]⟩
    | gate j =>
      have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim j _
      subst hj0
      rcases gate0_used_coords (gs ⟨0, Nat.zero_lt_one⟩) with ⟨k₁, k₂, hk12⟩
      obtain ⟨k, hk1, hk2⟩ := exists_ne_two_fin3 k₁ k₂
      refine ⟨k, fun x ↦ ?_⟩
      simp only [BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.wireVal_gate]
      rw [BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Circuit.gateVal_eq]
      dsimp only [BooleanCircuit.Circuit.gates]
      have hprev : (fun j : Fin 0 ↦
            ({ size := 1, gates := gs, output := BooleanCircuit.Wire.gate ⟨0, Nat.zero_lt_one⟩ } :
              BooleanCircuit.Circuit (Fin 3)).gateVal (Function.update x k (!x k))
              ⟨j.val, Nat.lt_trans j.isLt Nat.zero_lt_one⟩) =
          (fun j : Fin 0 ↦
            ({ size := 1, gates := gs, output := BooleanCircuit.Wire.gate ⟨0, Nat.zero_lt_one⟩ } :
              BooleanCircuit.Circuit (Fin 3)).gateVal x
              ⟨j.val, Nat.lt_trans j.isLt Nat.zero_lt_one⟩) := funext fun j ↦ Fin.elim0 j
      rw [hprev]
      exact hk12 k x _ hk1 hk2

private lemma isHardOnMeasure_xor3_one :
    IsHardOnMeasure xor3Bool (fun _ : Fin 3 → Bool ↦ (1 / 2 : ℝ)) (1 / 2) 1 := by
  intro D hD
  rcases circuit_size_le_one_unused_coord D hD with ⟨k, hk⟩
  let flipK : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun x ↦ Function.update x k (!x k)
      invFun := fun x ↦ Function.update x k (!x k)
      left_inv := fun x ↦ by ext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun x ↦ by ext i; by_cases hi : i = k <;> simp [hi] }
  have hxor_flip : ∀ x : Fin 3 → Bool, xor3Bool (flipK x) = !xor3Bool x := fun x ↦ by
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [xor3Bool, flipK, h0, h1, h2]
  have hsum_eq : (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x = xor3Bool x then 1 else 0)) =
      (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x ≠ xor3Bool x then 1 else 0)) := by
    rw [← Fintype.sum_equiv flipK]
    intro x
    have hD_eq : D.eval (flipK x) = D.eval x := hk x
    rw [hD_eq, hxor_flip x]
    cases D.eval x <;> cases xor3Bool x <;> simp
  have htot : (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x = xor3Bool x then 1 else 0)) +
      (∑ x : Fin 3 → Bool, (1 / 2 : ℝ) * (if D.eval x ≠ xor3Bool x then 1 else 0)) =
      ∑ _x : Fin 3 → Bool, (1 / 2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : D.eval x = xor3Bool x <;> simp [h]
  linarith

private lemma monotone_majorityBool_one : Monotone (majorityBool 1) := fun x y hxy ↦ by
  classical
  by_cases hx : majorityBool 1 x = true
  · have hsup : boolSupport x ⊆ boolSupport y := fun i hi ↦ by
      rw [mem_boolSupport_iff] at hi ⊢
      have hle := hxy i
      rw [hi] at hle
      exact Bool.eq_true_of_true_le hle
    have hy_true : majorityBool 1 y = true := majorityBool_eq_true_iff.mpr
      ((majorityBool_eq_true_iff.mp hx).trans (Finset.card_le_card hsup))
    rw [hx, hy_true]
  · simp only [Bool.not_eq_true] at hx
    rw [hx]
    exact Bool.false_le _

/-- Non-vacuity witness: `majorityBool 1` ($\mathrm{Maj}_3$) is monotone, balanced, and satisfies
`monotone_combiner_noiseStab_barrier` at `δ = 1 / 2`, while `xor3Bool` is balanced and
`(1 / 2, 1)`-hard on the uniform `1 / 2`-dense measure, yielding `(1 / 2 + 3 / 8, 0)`-average-case
hardness of `combineProdBoolFun (majorityBool 1) xor3Bool` via
`odonnell_noiseStab_amplification_of_hardcore`. -/
example :
    Monotone (majorityBool 1) ∧
    cubeExpect (fun z ↦ boolSign (majorityBool 1 z)) = 0 ∧
    (1 - (1 / 2 : ℝ)) / 3 ≤ noiseStab (1 - (1 / 2 : ℝ)) (fun z ↦ boolSign (majorityBool 1 z)) ∧
    cubeExpect (fun x : Fin 3 → Bool ↦ boolSign (xor3Bool x)) = 0 ∧
    IsAverageCaseHard (combineProdBoolFun (majorityBool 1) xor3Bool) (1 / 2 + 3 / 8) 0 := by
  have hfun_eq : (fun z ↦ boolSign (majorityBool 1 z)) = majorityFun 1 :=
    funext fun z ↦ (majorityFun_def 1 z).symm
  have hbal : cubeExpect (fun z ↦ boolSign (majorityBool 1 z)) = 0 := by
    rw [hfun_eq, cubeExpect_majorityFun 1]
  have hamp :
      IsAverageCaseHard (combineProdBoolFun (majorityBool 1) xor3Bool) (1 / 2 + 3 / 8) 0 := by
    have hμ : IsDenseMeasure (1 / 2) (fun _ : Fin 3 → Bool ↦ (1 / 2 : ℝ)) :=
      isDenseMeasure_uniform (by norm_num) (by norm_num)
    have hmass : ∑ _ω : Fin 3 → Bool, (1 / 2 : ℝ) =
        (1 / 2 : ℝ) * (Fintype.card (Fin 3 → Bool) : ℝ) := by
      simp [Finset.sum_const, mul_comm]
    refine odonnell_noiseStab_amplification_of_hardcore (δ := 1 / 2) (ε := 0) (α_tgt := 3 / 8)
      (by norm_num) (by norm_num) (le_rfl) hμ hmass (by simpa using isHardOnMeasure_xor3_one) ?_
    have hstab : noiseStab (1 - (1 / 2 : ℝ)) (fun z ↦ boolSign (majorityBool 1 z)) = 13 / 32 := by
      rw [hfun_eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, noiseStab_majorityFun_one]
      norm_num
    rw [cubeExpect_xor3_eq_zero, abs_zero, zero_div, mul_zero, add_zero, zero_div, mul_zero,
      add_zero, hstab, mul_zero, add_zero]
    have hsq : (13 / 32 : ℝ) ≤ (3 / 4) ^ 2 := by norm_num
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num)] at hle
    linarith
  refine ⟨monotone_majorityBool_one, hbal, ?_, cubeExpect_xor3_eq_zero, hamp⟩
  simpa using monotone_combiner_noiseStab_barrier monotone_majorityBool_one hbal (by norm_num)
    (by norm_num)

end Witnesses

end PaperLib.Complexity

end -- noncomputable section
