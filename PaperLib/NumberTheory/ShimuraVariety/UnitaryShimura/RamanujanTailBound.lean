/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexEquivar
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalInertWhittaker

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutoff Stabilization, Polydisc Cauchy–Bergman Pairing, and Ramified Frobenius Tail Bounds

Establishes cutoff stabilization and subgroup-to-CM decomposition of `divisorCycleValuationAvg`, the
  universal
polydisc Cauchy–Bergman geometric-mean inequality `cm_avg_sqrt_mul_div_le_sqrt_cauchy_bergman`, and
the prime-uniform geometric-series bound on `ramifiedSubgroupJetDiff / R_ten`
(`abs_ramifiedSubgroupJetDiff_div_le`), following Stephen S. Kudla and Michael Rapoport (*Invent.
  Math.* **184**,
2011) and Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and Tonghai
Yang (*Astérisque* **421**, 2020, §4.3 and §7.2).
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open LocalSplitWhittaker (frobOffCmSet)
open CmReflexEquivar (primeFilteredJetAvg)
open CmReflexEquivar (primeFilteredJetAvg_def)
open CmReflexEquivar (ramifiedSubgroupJetDiff)
open CmReflexEquivar (ramifiedSubgroupJetDiff_def)
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.RamanujanTailBound

/-! ### 0. Divisor-Convolved Special-Cycle Pairings and Ramified Fluctuation Averages -/

/-- Divisor-convolved special-cycle finite-place pairing across `cmSet ιK` at cutoff `N_cut`,
normalized by the Siegel–Weil archimedean mass `L(1, χ_{-D})`. -/
@[expose] noncomputable def normRepCycleSum.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  let L₁ : ℝ := ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re
  L₁⁻¹ * (((cmSet ιK).card : ℝ)⁻¹ *
    ∑ σ ∈ cmSet ιK,
      ∑ n ∈ Finset.Icc 1 N_cut,
        if n * ν σ ≤ K_ord then
          normRepCount D hD n *
            ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
        else 0)

/-- Base-case vanishing of `normRepCycleSum` at truncation `N_cut = 0`. -/
@[scoped simp]
theorem normRepCycleSum_zero_cut.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    normRepCycleSum D hD ιK 0 K_ord ν = 0 := by
  simp [normRepCycleSum]

/-- Truncated ramified-prime (`gcd(p, cond) ≠ 1`) Frobenius–inertia valuation sum. -/
@[expose] noncomputable def frobeniusRamifiedValSum.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
    (cond N_cut K_ord : ℕ) (ν' : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  ∑ p ∈ (Finset.range (N_cut + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true),
    (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
      ∑ i ∈ Finset.Icc 1 N_cut,
        ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
            (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
            (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
          (((K_ord / p ^ i - ν' (cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)

/-- **Divisor-Convolved Unitary Special-Cycle Valuation Sum**: combines `normRepCycleSum` with the
zero-CM-mean ramified Frobenius–inertia subgroup fluctuation modulo `cond`. -/
@[expose] noncomputable def divisorCycleValuationSum.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (cond N_cut K_ord : ℕ) (ν' : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  normRepCycleSum D hD ιK N_cut K_ord ν' +
    (frobeniusRamifiedValSum ιK cond N_cut K_ord ν' -
      ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ w ∈ cmSet ιK, frobeniusRamifiedValSum ιK cond N_cut K_ord (fun σ ↦ ν' (w⁻¹ * σ)))

/-- Galois-subgroup average of `divisorCycleValuationSum` across `H_sub ≤ cmInflatedSubgroup ιK`.
-/
@[expose] noncomputable def divisorCycleValuationAvg.{u} {K E : Type u} [Field K] [Field E]
    [NumberField E] [IsCMField E] [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K →ₐ[ℚ] E) (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (cond N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((subSet H_sub).card : ℝ)⁻¹ *
    ∑ u₀ ∈ subSet H_sub,
      divisorCycleValuationSum D hD ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ))

/-! ### 1. Universal Polydisc Cauchy–Bergman Geometric-Mean Inequality -/

/-- **Polydisc Cauchy–Bergman Geometric-Mean Bound**: across any open unit polydisc `rad σ ∈ [0, 1)`
on `cmInflatedSubgroup ιK` with `1 ≤ R_ten`, the CM-averaged square-root product
`|Φ_K|⁻¹ ∑_{σ ∈ Φ_K} √(K_ord * ν σ) / R_ten` is bounded by
`√(cauchyTaylorRemainder * bergmanCurvatureScale)`. -/
theorem cm_avg_sqrt_mul_div_le_sqrt_cauchy_bergman.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (ιK : K →ₐ[ℚ] E) {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    (ν : (E ≃ₐ[ℚ] E) → ℕ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    ((cmSet ιK).card : ℝ)⁻¹ *
        (∑ σ ∈ cmSet ιK, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ≤
      Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  set Φ := cmSet ιK
  have hcard_pos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  set u : (E ≃ₐ[ℚ] E) → ℝ := fun σ ↦
    (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
      bergmanLogWeight (rad σ)
  set v : (E ≃ₐ[ℚ] E) → ℝ := fun σ ↦
    ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ))
  have hu_nn : ∀ σ ∈ Φ, 0 ≤ u σ := fun σ hσ ↦ by
    obtain ⟨hr0, hr1⟩ := hrad σ ((mem_cmSet ιK σ).mp hσ)
    have hw1 : 1 ≤ bergmanLogWeight (rad σ) := one_le_bergmanLogWeight hr0 hr1
    have h1mr : 0 ≤ 1 - (rad σ) ^ 2 := by nlinarith
    exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg h1mr (by positivity))) (by linarith)
  have hv_nn : ∀ σ ∈ Φ, 0 ≤ v σ := fun _ _ ↦ by positivity
  have hpt : ∀ σ ∈ Φ,
      Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ) ≤
        Real.sqrt (u σ) * Real.sqrt (v σ) := fun σ hσ ↦ by
    obtain ⟨hr0, hr1⟩ := hrad σ ((mem_cmSet ιK σ).mp hσ)
    have hw1 : 1 ≤ bergmanLogWeight (rad σ) := one_le_bergmanLogWeight hr0 hr1
    have h1mr : 0 ≤ 1 - (rad σ) ^ 2 := by nlinarith
    set w := bergmanLogWeight (rad σ)
    have hsw1 : 1 ≤ Real.sqrt w := by simpa using Real.sqrt_le_sqrt hw1
    have hsw_pos : 0 < Real.sqrt w := by linarith
    have hsw_le_w : Real.sqrt w ≤ w := by
      have hm := mul_le_mul_of_nonneg_left hsw1 hsw_pos.le
      rwa [mul_one, Real.mul_self_sqrt (by linarith)] at hm
    have hu_ge : ((ν σ : ℝ) / (R_ten : ℝ)) * Real.sqrt w ≤ u σ := by
      calc ((ν σ : ℝ) / (R_ten : ℝ)) * Real.sqrt w
          ≤ ((ν σ : ℝ) / (R_ten : ℝ)) * w :=
            mul_le_mul_of_nonneg_left hsw_le_w (by positivity)
        _ ≤ (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) * w :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (mul_nonneg h1mr (by positivity))) (by linarith)
    have hprod_le : ((K_ord : ℝ) * (ν σ : ℝ)) / ((R_ten : ℝ) ^ 2) ≤ u σ * v σ := by
      have hid : ((K_ord : ℝ) * (ν σ : ℝ)) / ((R_ten : ℝ) ^ 2) =
          (((ν σ : ℝ) / (R_ten : ℝ)) * Real.sqrt w) * v σ := by
        change ((K_ord : ℝ) * (ν σ : ℝ)) / ((R_ten : ℝ) ^ 2) =
          (((ν σ : ℝ) / (R_ten : ℝ)) * Real.sqrt w) * (((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt w)
        field_simp [hR_pos.ne', hsw_pos.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right hu_ge (hv_nn σ hσ)
    have hlhs_sq : (Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ^ 2 =
        ((K_ord : ℝ) * (ν σ : ℝ)) / ((R_ten : ℝ) ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    calc Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)
        = Real.sqrt ((Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (u σ * v σ) := Real.sqrt_le_sqrt (hlhs_sq ▸ hprod_le)
      _ = Real.sqrt (u σ) * Real.sqrt (v σ) := Real.sqrt_mul (hu_nn σ hσ) (v σ)
  have hsum_le :
      (∑ σ ∈ Φ, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ≤
        ∑ σ ∈ Φ, Real.sqrt (u σ) * Real.sqrt (v σ) :=
    Finset.sum_le_sum hpt
  have hcs := BergmanCauchyPair.finset_sum_mul_sq_le_sq_mul_sq
    Φ (fun σ ↦ Real.sqrt (u σ)) (fun σ ↦ Real.sqrt (v σ))
  rw [Finset.sum_congr rfl fun σ hσ ↦ Real.sq_sqrt (hu_nn σ hσ),
    Finset.sum_congr rfl fun σ hσ ↦ Real.sq_sqrt (hv_nn σ hσ)] at hcs
  have hRc_eq : cauchyTaylorRemainder ιK R_ten K_ord ν rad =
      (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, u σ := rfl
  have hBs_eq : bergmanCurvatureScale ιK R_ten K_ord ν rad =
      cauchyTaylorRemainder ιK R_ten K_ord ν rad + (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ := rfl
  have hRc_nn : 0 ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
    rw [hRc_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hu_nn)
  have hv_avg_le : (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ ≤
      bergmanCurvatureScale ιK R_ten K_ord ν rad := by
    rw [hBs_eq]
    linarith
  have hsq_avg :
      ((Φ.card : ℝ)⁻¹ *
        ∑ σ ∈ Φ, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ^ 2 ≤
      cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        bergmanCurvatureScale ιK R_ten K_ord ν rad := by
    have h1 : (∑ σ ∈ Φ, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ^ 2 ≤
        (∑ σ ∈ Φ, u σ) * (∑ σ ∈ Φ, v σ) :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le 2).trans hcs
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Φ.card : ℝ)⁻¹)
    have hrew : (Φ.card : ℝ)⁻¹ ^ 2 * ((∑ σ ∈ Φ, u σ) * (∑ σ ∈ Φ, v σ)) =
        cauchyTaylorRemainder ιK R_ten K_ord ν rad * ((Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ) := by
      rw [hRc_eq]
      ring
    calc ((Φ.card : ℝ)⁻¹ *
            ∑ σ ∈ Φ, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ^ 2
        = (Φ.card : ℝ)⁻¹ ^ 2 *
            (∑ σ ∈ Φ, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ)) ^ 2 := by ring
      _ ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad * ((Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ) :=
          hrew ▸ h2
      _ ≤ cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad :=
          mul_le_mul_of_nonneg_left hv_avg_le hRc_nn
  have hlhs_nn : 0 ≤ (Φ.card : ℝ)⁻¹ *
      ∑ σ ∈ Φ, Real.sqrt ((K_ord : ℝ) * (ν σ : ℝ)) / (R_ten : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [← Real.sqrt_sq hlhs_nn]
  exact Real.sqrt_le_sqrt hsq_avg

/-! ### 2. Cutoff Stabilization and Subgroup-to-CM Decomposition of `divisorCycleValuationAvg` -/

/-- Left-translation invariance of `normRepCycleSum` under `w ∈ cmInflatedSubgroup ιK`. -/
theorem normRepCycleSum_shift_inv.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    {w : E ≃ₐ[ℚ] E} (hw : w ∈ cmInflatedSubgroup ιK) :
    normRepCycleSum D hD ιK N_cut K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
      normRepCycleSum D hD ιK N_cut K_ord ν := by
  let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hdef : ∀ ν' : (E ≃ₐ[ℚ] E) → ℕ, normRepCycleSum D hD ιK N_cut K_ord ν' =
      (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)⁻¹ * (((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK, ∑ n ∈ Finset.Icc 1 N_cut,
          if n * ν' σ ≤ K_ord then
            normRepCount D hD n *
              ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν' σ : ℝ))
          else 0) := fun _ ↦ rfl
  rw [hdef, hdef]
  refine congrArg _ (congrArg _ ?_)
  refine Finset.sum_bij (fun σ _ ↦ w⁻¹ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact (mem_cmSet ιK _).mpr
      ((cmInflatedSubgroup ιK).mul_mem ((cmInflatedSubgroup ιK).inv_mem hw)
        ((mem_cmSet ιK σ).mp hσ))
  · intro σ₁ _ σ₂ _ heq
    exact mul_left_cancel heq
  · intro τ hτ
    refine ⟨w * τ, (mem_cmSet ιK _).mpr
      ((cmInflatedSubgroup ιK).mul_mem hw ((mem_cmSet ιK τ).mp hτ)), ?_⟩
    exact inv_mul_cancel_left w τ
  · intro _ _
    rfl

/-- Cutoff stabilization of `normRepCycleSum`: once `K_ord ≤ N_cut * ν σ` and `1 ≤ ν σ` across
`cmInflatedSubgroup ιK`, `normRepCycleSum` at `N_cut` equals `normRepCycleSum` at `K_ord`. -/
theorem normRepCycleSum_cutoff_eq.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {N_cut K_ord : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hν_cut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ) :
    normRepCycleSum D hD ιK N_cut K_ord ν = normRepCycleSum D hD ιK K_ord K_ord ν := by
  let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hdef : ∀ N_c : ℕ, normRepCycleSum D hD ιK N_c K_ord ν =
      (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)⁻¹ * (((cmSet ιK).card : ℝ)⁻¹ *
        ∑ σ ∈ cmSet ιK, ∑ n ∈ Finset.Icc 1 N_c,
          if n * ν σ ≤ K_ord then
            normRepCount D hD n *
              ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
          else 0) := fun _ ↦ rfl
  rw [hdef N_cut, hdef K_ord]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun σ hσ ↦ ?_))
  have hσ_mem := (mem_cmSet ιK σ).mp hσ
  have h1 := hν_pos σ hσ_mem
  have hcut := hν_cut σ hσ_mem
  set M := max N_cut K_ord
  have hleft : (∑ n ∈ Finset.Icc 1 N_cut,
      if n * ν σ ≤ K_ord then
        normRepCount D hD n *
          ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
      else 0) =
      ∑ n ∈ Finset.Icc 1 M,
        if n * ν σ ≤ K_ord then
          normRepCount D hD n *
            ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
        else 0 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left N_cut K_ord)) ?_
    intro n hnM hnN
    have hn_gt : N_cut < n := by
      rcases Finset.mem_Icc.mp hnM with ⟨hn1, _⟩
      by_contra hle
      exact hnN (Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_not_lt hle⟩)
    have hnot : ¬ (n * ν σ ≤ K_ord) := by
      intro hle
      have hmul : (N_cut + 1) * ν σ ≤ N_cut * ν σ :=
        (Nat.mul_le_mul_right (ν σ) hn_gt).trans (hle.trans hcut)
      rw [add_mul, one_mul] at hmul
      omega
    rw [ite_eq_right hnot]
  have hright : (∑ n ∈ Finset.Icc 1 K_ord,
      if n * ν σ ≤ K_ord then
        normRepCount D hD n *
          ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
      else 0) =
      ∑ n ∈ Finset.Icc 1 M,
        if n * ν σ ≤ K_ord then
          normRepCount D hD n *
            ((K_ord : ℝ) / (n : ℝ) - (1 + 2 * Real.eulerMascheroniConstant) * (ν σ : ℝ))
        else 0 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right N_cut K_ord)) ?_
    intro n hnM hnK
    have hn_gt : K_ord < n := by
      rcases Finset.mem_Icc.mp hnM with ⟨hn1, _⟩
      by_contra hle
      exact hnK (Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_not_lt hle⟩)
    have hnot : ¬ (n * ν σ ≤ K_ord) := by
      have hge : n ≤ n * ν σ := Nat.le_mul_of_pos_right n h1
      omega
    rw [ite_eq_right hnot]
  exact hleft.trans hright.symm

/-- Cutoff stabilization of `frobeniusRamifiedValSum` for shifts by `w ∈ cmInflatedSubgroup ιK`. -/
theorem frobeniusRamifiedValSum_cutoff_eq.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hdiscr_lt : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (cond : ℕ) {N_cut K_ord : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (_hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hν_cut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ)
    {w : E ≃ₐ[ℚ] E} (hw : w ∈ cmInflatedSubgroup ιK) :
    frobeniusRamifiedValSum ιK cond N_cut K_ord (fun σ ↦ ν (w⁻¹ * σ)) =
      frobeniusRamifiedValSum ιK cond K_ord K_ord (fun σ ↦ ν (w⁻¹ * σ)) := by
  let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  set M := max N_cut K_ord
  have hpartner_mem : ∀ (p i : ℕ) (σ : E ≃ₐ[ℚ] E),
      σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT) →
      w⁻¹ * cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK := fun p i σ hσ ↦ by
    have hnot_cm : σ ∉ cmInflatedSubgroup ιK :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2.2
    have hpart := (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr_lt ιK
      (cmInflatedSubgroup ιK).one_mem σ).mpr hnot_cm
    exact (cmInflatedSubgroup ιK).mul_mem ((cmInflatedSubgroup ιK).inv_mem hw) hpart
  have hvanish_N : ∀ {p i : ℕ}, p.Prime → 1 ≤ i → N_cut < p ^ i →
      ∀ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
      K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) = 0 := by
    intro p i _ _ hgt σ hσ
    have hm := hpartner_mem p i σ hσ
    have hcut := hν_cut _ hm
    have hle : K_ord / p ^ i ≤ ν (w⁻¹ * cmReflexPartner ιK 1 σ) := by
      by_contra hlt
      have hge1 : ν (w⁻¹ * cmReflexPartner ιK 1 σ) + 1 ≤ K_ord / p ^ i := by omega
      have hge2 : N_cut + 1 ≤ p ^ i := hgt
      have hmul : (ν (w⁻¹ * cmReflexPartner ιK 1 σ) + 1) * (N_cut + 1) ≤ K_ord :=
        (Nat.mul_le_mul hge1 hge2).trans (Nat.div_mul_le_self K_ord (p ^ i))
      nlinarith
    omega
  have hvanish_K : ∀ {p i : ℕ}, p.Prime → 1 ≤ i → K_ord < p ^ i →
      ∀ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
        (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
        (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
      K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) = 0 := by
    intro p i _ _ hgt σ _
    rw [Nat.div_eq_of_lt hgt, Nat.zero_sub]
  have hto_M : ∀ (B : ℕ),
      (B = N_cut ∨ B = K_ord) →
      ∑ p ∈ (Finset.range (B + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true),
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ i ∈ Finset.Icc 1 B,
            ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
                (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
                (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
              (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) =
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true),
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          ∑ i ∈ Finset.Icc 1 M,
            ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
                (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
                (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
              (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) := by
    intro B hB_eq
    have hBM : B ≤ M := by
      rcases hB_eq with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hexp_ext : ∀ p ∈ (Finset.range (B + 1)).filter
        (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true),
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          (∑ i ∈ Finset.Icc 1 B,
            ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
                (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
                (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
              (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)) =
        (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
          (∑ i ∈ Finset.Icc 1 M,
            ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
                (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
                (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
              (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)) := by
      intro p hp_flt
      have hp : p.Prime := (Finset.mem_filter.mp hp_flt).2.1
      congr 1
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hBM) fun i hiM hiB ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiM).1
      have hi_gt : B < i := by
        by_contra hle
        exact hiB (Finset.mem_Icc.mpr ⟨hi1, Nat.le_of_not_lt hle⟩)
      have hpow_gt : B < p ^ i := lt_of_le_of_lt (Nat.le_of_lt hi_gt) (Nat.lt_pow_self hp.one_lt)
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      rcases hB_eq with rfl | rfl
      · exact Nat.cast_eq_zero.mpr (hvanish_N hp hi1 hpow_gt σ hσ)
      · exact Nat.cast_eq_zero.mpr (hvanish_K hp hi1 hpow_gt σ hσ)
    rw [Finset.sum_congr rfl hexp_ext]
    refine Finset.sum_subset (Finset.filter_subset_filter _
      (Finset.range_mono (Nat.add_le_add_right hBM 1))) fun p hpM hpB ↦ ?_
    have hp_prop := (Finset.mem_filter.mp hpM).2
    have hp : p.Prime := hp_prop.1
    have hp_gt : B < p := by
      by_contra hle
      exact hpB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prop⟩)
    suffices hzero : ∑ i ∈ Finset.Icc 1 M,
        ∑ σ ∈ @Finset.filter (E ≃ₐ[ℚ] E)
            (fun σ ↦ isPrimePowFrobeniusCoset E p i σ ∧ σ ∉ cmInflatedSubgroup ιK)
            (Classical.decPred _) (@Finset.univ (E ≃ₐ[ℚ] E) instFT),
          (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ) = 0 by
      rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i hiM ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiM).1
    have hpow_gt : B < p ^ i := lt_of_lt_of_le hp_gt (Nat.le_self_pow (Nat.ne_of_gt hi1) p)
    rcases hB_eq with rfl | rfl
    · exact Nat.cast_eq_zero.mpr (hvanish_N hp hi1 hpow_gt σ hσ)
    · exact Nat.cast_eq_zero.mpr (hvanish_K hp hi1 hpow_gt σ hσ)
  exact (hto_M N_cut (Or.inl rfl)).trans (hto_M K_ord (Or.inr rfl)).symm

/-- **Subgroup-to-CM Decomposition of `divisorCycleValuationAvg`**: once `H_sub ≤ cmInflatedSubgroup
ιK`,
`1 ≤ ν σ`, and `K_ord ≤ N_cut * ν σ` across `cmInflatedSubgroup ιK`, `divisorCycleValuationAvg` at
  `N_cut`
equals `normRepCycleSum D hD ιK K_ord K_ord ν + ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν`. -/
theorem divisorCycleValuationAvg_eq_cycleSum_add_ramified.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (cond : ℕ) {N_cut K_ord : ℕ} {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (hν_cut : ∀ σ, σ ∈ cmInflatedSubgroup ιK → K_ord ≤ N_cut * ν σ) :
    divisorCycleValuationAvg D hD ιK H_sub cond N_cut K_ord ν =
      normRepCycleSum D hD ιK K_ord K_ord ν +
        ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hdiscr_lt : NumberField.discr K < 0 := by
    rw [hdiscr]
    exact neg_lt_zero.mpr (Int.natCast_pos.mpr (NeZero.pos D))
  have hH_pos : (0 : ℝ) < ((subSet H_sub).card : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
  have hcm_eq_sub : subSet (cmInflatedSubgroup ιK) = cmSet ιK := rfl
  have hval_u : ∀ u₀ ∈ subSet H_sub,
      divisorCycleValuationSum D hD ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) =
        normRepCycleSum D hD ιK K_ord K_ord ν +
          frobeniusRamifiedValSum ιK cond K_ord K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) -
          ((cmSet ιK).card : ℝ)⁻¹ *
            ∑ w ∈ cmSet ιK,
              frobeniusRamifiedValSum ιK cond K_ord K_ord (fun σ ↦ ν (w⁻¹ * σ)) := by
    intro u₀ hu₀
    have hu₀_cm : u₀ ∈ cmInflatedSubgroup ιK := hH_sub ((mem_subSet H_sub u₀).mp hu₀)
    have hnr : divisorCycleValuationSum D hD ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) =
        normRepCycleSum D hD ιK N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) +
          (frobeniusRamifiedValSum ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) -
            ((cmSet ιK).card : ℝ)⁻¹ *
              ∑ w ∈ cmSet ιK,
                frobeniusRamifiedValSum ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * (w⁻¹ * σ)))) := rfl
    rw [hnr, normRepCycleSum_shift_inv D hD ιK N_cut K_ord ν hu₀_cm,
      normRepCycleSum_cutoff_eq D hD ιK hν_pos hν_cut,
      frobeniusRamifiedValSum_cutoff_eq hdiscr_lt ιK cond hν_pos hν_cut hu₀_cm]
    have hcm_shift :
        (∑ w ∈ cmSet ιK,
          frobeniusRamifiedValSum ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * (w⁻¹ * σ)))) =
        ∑ τ ∈ cmSet ιK,
          frobeniusRamifiedValSum ιK cond K_ord K_ord (fun σ ↦ ν (τ⁻¹ * σ)) := by
      refine Finset.sum_bij (fun w _ ↦ w * u₀) ?_ ?_ ?_ ?_
      · intro w hw
        exact (mem_cmSet ιK _).mpr
          ((cmInflatedSubgroup ιK).mul_mem ((mem_cmSet ιK w).mp hw) hu₀_cm)
      · intro w₁ _ w₂ _ heq
        exact mul_right_cancel heq
      · intro τ hτ
        refine ⟨τ * u₀⁻¹, (mem_cmSet ιK _).mpr
          ((cmInflatedSubgroup ιK).mul_mem ((mem_cmSet ιK τ).mp hτ)
            ((cmInflatedSubgroup ιK).inv_mem hu₀_cm)), ?_⟩
        exact inv_mul_cancel_right τ u₀
      · intro w hw
        have hw_cm : w * u₀ ∈ cmInflatedSubgroup ιK :=
          (cmInflatedSubgroup ιK).mul_mem ((mem_cmSet ιK w).mp hw) hu₀_cm
        have hfun : (fun σ ↦ ν (u₀⁻¹ * (w⁻¹ * σ))) = (fun σ ↦ ν ((w * u₀)⁻¹ * σ)) := by
          funext σ
          rw [mul_inv_rev, mul_assoc]
        rw [hfun]
        exact frobeniusRamifiedValSum_cutoff_eq hdiscr_lt ιK cond hν_pos hν_cut hw_cm
    rw [hcm_shift]
    ring
  have hja : divisorCycleValuationAvg D hD ιK H_sub cond N_cut K_ord ν =
      ((subSet H_sub).card : ℝ)⁻¹ *
        ∑ u₀ ∈ subSet H_sub,
          divisorCycleValuationSum D hD ιK cond N_cut K_ord (fun σ ↦ ν (u₀⁻¹ * σ)) := rfl
  rw [hja, Finset.sum_congr rfl hval_u, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hrd : ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν =
      ((subSet H_sub).card : ℝ)⁻¹ *
          (∑ u₀ ∈ subSet H_sub,
            frobeniusRamifiedValSum ιK cond K_ord K_ord (fun σ ↦ ν (u₀⁻¹ * σ))) -
        ((cmSet ιK).card : ℝ)⁻¹ *
          ∑ w ∈ cmSet ιK,
            frobeniusRamifiedValSum ιK cond K_ord K_ord (fun σ ↦ ν (w⁻¹ * σ)) := rfl
  rw [hrd]
  field_simp [hH_pos.ne']
  ring

/-! ### 3. Ramified Frobenius–Inertia Geometric-Series Bound (`abs_ramifiedSubgroupJetDiff_div_le`)
-/

private lemma nat_sub_diff_le_sqrt_add (x a b : ℕ) :
    |(((x - a : ℕ) : ℝ) - ((x - b : ℕ) : ℝ))| ≤
      Real.sqrt ((x : ℝ) * (a : ℝ)) + Real.sqrt ((x : ℝ) * (b : ℝ)) := by
  have hd_int : (|(((x - a : ℕ) : ℤ) - ((x - b : ℕ) : ℤ))| : ℤ) ≤ (x : ℤ) ∧
      (|(((x - a : ℕ) : ℤ) - ((x - b : ℕ) : ℤ))| : ℤ) ≤ (a : ℤ) + (b : ℤ) := by
    rw [abs_le, abs_le]
    omega
  set δ : ℝ := |(((x - a : ℕ) : ℝ) - ((x - b : ℕ) : ℝ))|
  have hδ_eq : δ = ((|(((x - a : ℕ) : ℤ) - ((x - b : ℕ) : ℤ))| : ℤ) : ℝ) := by
    dsimp only [δ]
    push_cast
    rfl
  have hδ_x : δ ≤ (x : ℝ) := by rw [hδ_eq]; exact_mod_cast hd_int.1
  have hδ_ab : δ ≤ (a : ℝ) + (b : ℝ) := by rw [hδ_eq]; exact_mod_cast hd_int.2
  have hδ_nn : 0 ≤ δ := abs_nonneg _
  have hsq1 : δ ^ 2 ≤ (x : ℝ) * (a : ℝ) + (x : ℝ) * (b : ℝ) := by nlinarith
  have hprod_nn : 0 ≤ Real.sqrt ((x : ℝ) * (a : ℝ)) * Real.sqrt ((x : ℝ) * (b : ℝ)) := by
    positivity
  have hsq2 : (x : ℝ) * (a : ℝ) + (x : ℝ) * (b : ℝ) ≤
      (Real.sqrt ((x : ℝ) * (a : ℝ)) + Real.sqrt ((x : ℝ) * (b : ℝ))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith
  rw [← Real.sqrt_sq hδ_nn]
  exact (Real.sqrt_le_sqrt (hsq1.trans hsq2)).trans_eq (Real.sqrt_sq (by positivity))

private lemma sum_inv_sqrt_pow_le_five_halves {p : ℕ} (hp : p.Prime) (K : ℕ) :
    (∑ i ∈ Finset.Icc 1 K, ((Real.sqrt (p : ℝ))⁻¹) ^ i) ≤ (5 : ℝ) / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
  have hs2_gt : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsp_ge : Real.sqrt 2 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp2
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := by linarith
  set r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hsp_pos
  have hr_le : r ≤ (Real.sqrt 2)⁻¹ := inv_anti₀ (by linarith) hsp_ge
  have hr_lt : r ≤ (5 : ℝ) / 7 :=
    hr_le.trans ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
  have htele : ∀ n : ℕ, (1 - r) * (∑ i ∈ Finset.Icc 1 n, r ^ i) = r - r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih, pow_succ]
      ring
  have h1 := htele K
  have hrK : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le (K + 1)
  nlinarith

private lemma sum_ramified_log_le_rad_log_sq {cond N_lvl K_ord : ℕ}
    (hN_lvl : 1 ≤ N_lvl) (hcond_dvd : cond ∣ 2 * N_lvl) :
    (∑ p ∈ (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true),
        Real.log (p : ℝ)) ≤
      (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 := by
  set S := (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true)
  have h2N_ne : 2 * N_lvl ≠ 0 := by omega
  have hsub_pf : S ⊆ (2 * N_lvl).primeFactors := fun p hpS ↦ by
    rcases (Finset.mem_filter.mp hpS).2 with ⟨hp, hgcd⟩
    have hnot_cop : ¬ Nat.Coprime p cond := fun hcop ↦ by
      rw [hcop.gcd_eq_one] at hgcd; simp at hgcd
    have hdvd_cond : p ∣ cond := (hp.dvd_iff_not_coprime).mpr hnot_cop
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd_cond.trans hcond_dvd, h2N_ne⟩
  have hprod_dvd : (∏ p ∈ S, p) ∣ natRadical (2 * N_lvl) := by
    rw [natRadical_def]
    exact Finset.prod_dvd_prod_of_subset S (2 * N_lvl).primeFactors id hsub_pf
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hpS ↦ (Finset.mem_filter.mp hpS).2.1.pos
  have hrad_pos : 1 ≤ natRadical (2 * N_lvl) := one_le_natRadical _
  have hprod_le : (∏ p ∈ S, p) ≤ 4 * natRadical (2 * N_lvl) :=
    (Nat.le_of_dvd hrad_pos hprod_dvd).trans (by omega)
  have hsum_log : (∑ p ∈ S, Real.log (p : ℝ)) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hpS ↦
      Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hpS).2.1.ne_zero]
  have hlog_nn : 0 ≤ Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * natRadical (2 * N_lvl)))
  calc ∑ p ∈ S, Real.log (p : ℝ)
      = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := hsum_log
    _ ≤ Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)
    _ ≤ (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 := by nlinarith

private lemma inv_mul_inv_card_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (m : ℝ) :
    a⁻¹ * b⁻¹ * (b * m + a * m) = (b / a + 1) * (b⁻¹ * m) := by
  field_simp [ha, hb]

private lemma ramifiedSubgroupJetDiff_raw_le.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr_lt : NumberField.discr K < 0)
    (ιK : K →ₐ[ℚ] E) {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    (cond K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    |ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν| ≤
      ((subSet H_sub).card : ℝ)⁻¹ * ((cmSet ιK).card : ℝ)⁻¹ *
        (5 * (∑ p ∈ (Finset.range (K_ord + 1)).filter
            (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true), Real.log (p : ℝ)) *
          (((cmSet ιK).card : ℝ) * (∑ g ∈ cmSet ιK, Real.sqrt ((K_ord : ℝ) * (ν g : ℝ))) +
            ((subSet H_sub).card : ℝ) *
              (∑ g ∈ cmSet ιK, Real.sqrt ((K_ord : ℝ) * (ν g : ℝ))))) := by
  classical
  set H_fin := subSet H_sub
  set Φ_fin := cmSet ιK
  have hH_pos : (0 : ℝ) < (H_fin.card : ℝ) := Nat.cast_pos.mpr (subSet_pos H_sub)
  have hΦ_pos : (0 : ℝ) < (Φ_fin.card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  set S_ram := (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true)
  set F_pt : (E ≃ₐ[ℚ] E) → ℝ := fun g ↦
    ∑ p ∈ S_ram,
      (2 / (primeInertiaOrder E p : ℝ)) * Real.log (p : ℝ) *
        ∑ i ∈ Finset.Icc 1 K_ord,
          ∑ σ ∈ frobOffCmSet ιK p i,
            (((K_ord / p ^ i - ν (g⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)
  have hdiff_avg : ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν =
      (H_fin.card : ℝ)⁻¹ * (Φ_fin.card : ℝ)⁻¹ *
        ∑ u ∈ H_fin, ∑ w ∈ Φ_fin, (F_pt u - F_pt w) := by
    have hrd : ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν =
        (H_fin.card : ℝ)⁻¹ * (∑ u ∈ H_fin, F_pt u) -
          (Φ_fin.card : ℝ)⁻¹ * ∑ w ∈ Φ_fin, F_pt w := rfl
    rw [hrd]
    have hexp : ∑ u ∈ H_fin, ∑ w ∈ Φ_fin, (F_pt u - F_pt w) =
        (Φ_fin.card : ℝ) * (∑ u ∈ H_fin, F_pt u) -
          (H_fin.card : ℝ) * (∑ w ∈ Φ_fin, F_pt w) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    rw [hexp]
    have hab : ∀ x y : ℝ,
        (H_fin.card : ℝ)⁻¹ * x - (Φ_fin.card : ℝ)⁻¹ * y =
          (H_fin.card : ℝ)⁻¹ * (Φ_fin.card : ℝ)⁻¹ *
            ((Φ_fin.card : ℝ) * x - (H_fin.card : ℝ) * y) := fun x y ↦ by
      field_simp [hH_pos.ne', hΦ_pos.ne']
    exact hab _ _
  set M_sum : ℝ := ∑ g ∈ Φ_fin, Real.sqrt ((K_ord : ℝ) * (ν g : ℝ))
  have hM_nn : 0 ≤ M_sum := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hsub_inj_sum : ∀ τ ∈ cmInflatedSubgroup ιK,
      (∑ u ∈ H_fin, Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * τ) : ℝ))) ≤ M_sum := by
    intro τ hτ
    have himg_sub : H_fin.image (fun u ↦ u⁻¹ * τ) ⊆ Φ_fin := fun g hg ↦ by
      rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
      exact (mem_cmSet ιK _).mpr
        ((cmInflatedSubgroup ιK).mul_mem
          ((cmInflatedSubgroup ιK).inv_mem (hH_sub ((mem_subSet H_sub u).mp hu))) hτ)
    have hinj : (H_fin : Set (E ≃ₐ[ℚ] E)).InjOn (fun u ↦ u⁻¹ * τ) :=
      fun u₁ _ u₂ _ heq ↦ inv_injective (mul_right_cancel heq)
    calc (∑ u ∈ H_fin, Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * τ) : ℝ)))
        = ∑ g ∈ H_fin.image (fun u ↦ u⁻¹ * τ), Real.sqrt ((K_ord : ℝ) * (ν g : ℝ)) :=
          (Finset.sum_image (f := fun g ↦ Real.sqrt ((K_ord : ℝ) * (ν g : ℝ))) hinj).symm
      _ ≤ M_sum :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ Real.sqrt_nonneg _
  have hcm_bij_sum : ∀ τ ∈ cmInflatedSubgroup ιK,
      (∑ w ∈ Φ_fin, Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * τ) : ℝ))) = M_sum := by
    intro τ hτ
    refine Finset.sum_bij (fun w _ ↦ w⁻¹ * τ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro w hw
      exact (mem_cmSet ιK _).mpr
        ((cmInflatedSubgroup ιK).mul_mem
          ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK w).mp hw)) hτ)
    · intro w₁ _ w₂ _ heq
      exact inv_injective (mul_right_cancel heq)
    · intro g hg
      refine ⟨τ * g⁻¹, (mem_cmSet ιK _).mpr
        ((cmInflatedSubgroup ιK).mul_mem hτ
          ((cmInflatedSubgroup ιK).inv_mem ((mem_cmSet ιK g).mp hg))), ?_⟩
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hpair_pt2 : ∀ (u w : E ≃ₐ[ℚ] E),
      |F_pt u - F_pt w| ≤
        ∑ p ∈ S_ram,
          2 * Real.log (p : ℝ) *
            ((primeInertiaOrder E p : ℝ)⁻¹ *
              ∑ i ∈ Finset.Icc 1 K_ord,
                ((Real.sqrt (p : ℝ))⁻¹) ^ i *
                  ∑ σ ∈ frobOffCmSet ιK p i,
                    (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                      Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) := by
    intro u w
    dsimp only [F_pt]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hpS ↦ ?_)
    have hp : p.Prime := (Finset.mem_filter.mp hpS).2.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hlog_nn),
      ← Finset.sum_sub_distrib]
    have hinner :
        |∑ i ∈ Finset.Icc 1 K_ord,
            ((∑ σ ∈ frobOffCmSet ιK p i,
                (((K_ord / p ^ i - ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)) -
              (∑ σ ∈ frobOffCmSet ιK p i,
                (((K_ord / p ^ i - ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℕ)) : ℝ)))| ≤
          ∑ i ∈ Finset.Icc 1 K_ord,
            ((Real.sqrt (p : ℝ))⁻¹) ^ i *
              ∑ σ ∈ frobOffCmSet ιK p i,
                (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                  Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      have h1 := nat_sub_diff_le_sqrt_add (K_ord / p ^ i)
        (ν (u⁻¹ * cmReflexPartner ιK 1 σ)) (ν (w⁻¹ * cmReflexPartner ιK 1 σ))
      have hdiv_le :
          ((K_ord / p ^ i : ℕ) : ℝ) ≤ (K_ord : ℝ) * (((Real.sqrt (p : ℝ))⁻¹) ^ i) ^ 2 := by
        have hsq : (((Real.sqrt (p : ℝ))⁻¹) ^ i) ^ 2 = ((p : ℝ) ^ i)⁻¹ := by
          rw [← pow_mul, inv_pow, mul_comm i 2, pow_mul, Real.sq_sqrt hp_pos.le]
        rw [hsq, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp_pos i), ← Nat.cast_pow]
        exact_mod_cast Nat.div_mul_le_self K_ord (p ^ i)
      have hscale : ∀ m : ℕ,
          Real.sqrt (((K_ord / p ^ i : ℕ) : ℝ) * (m : ℝ)) ≤
            ((Real.sqrt (p : ℝ))⁻¹) ^ i * Real.sqrt ((K_ord : ℝ) * (m : ℝ)) := fun m ↦ by
        calc Real.sqrt (((K_ord / p ^ i : ℕ) : ℝ) * (m : ℝ))
            ≤ Real.sqrt (((K_ord : ℝ) * (((Real.sqrt (p : ℝ))⁻¹) ^ i) ^ 2) * (m : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg m))
          _ = Real.sqrt ((((Real.sqrt (p : ℝ))⁻¹) ^ i) ^ 2 * ((K_ord : ℝ) * (m : ℝ))) := by ring_nf
          _ = ((Real.sqrt (p : ℝ))⁻¹) ^ i * Real.sqrt ((K_ord : ℝ) * (m : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      exact h1.trans ((add_le_add (hscale _) (hscale _)).trans_eq (by ring))
    have hm := mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / (primeInertiaOrder E p : ℝ)) hlog_nn)
    exact hm.trans_eq (by ring)
  have hsum_uw :
      (∑ u ∈ H_fin, ∑ w ∈ Φ_fin, |F_pt u - F_pt w|) ≤
        5 * (∑ p ∈ S_ram, Real.log (p : ℝ)) *
          ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
    have hstep1 :
        (∑ u ∈ H_fin, ∑ w ∈ Φ_fin, |F_pt u - F_pt w|) ≤
          ∑ p ∈ S_ram,
            2 * Real.log (p : ℝ) *
              ((primeInertiaOrder E p : ℝ)⁻¹ *
                ∑ i ∈ Finset.Icc 1 K_ord,
                  ((Real.sqrt (p : ℝ))⁻¹) ^ i *
                    ∑ σ ∈ frobOffCmSet ιK p i,
                      ∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
                        (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                          Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) := by
      calc (∑ u ∈ H_fin, ∑ w ∈ Φ_fin, |F_pt u - F_pt w|)
          ≤ ∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
              ∑ p ∈ S_ram,
                2 * Real.log (p : ℝ) *
                  ((primeInertiaOrder E p : ℝ)⁻¹ *
                    ∑ i ∈ Finset.Icc 1 K_ord,
                      ((Real.sqrt (p : ℝ))⁻¹) ^ i *
                        ∑ σ ∈ frobOffCmSet ιK p i,
                          (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                            Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ hpair_pt2 u w
        _ = _ := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext u
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            congr 2
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext w
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext w
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            exact Finset.sum_comm
    refine hstep1.trans ?_
    have hp_bound : ∀ p ∈ S_ram,
        2 * Real.log (p : ℝ) *
          ((primeInertiaOrder E p : ℝ)⁻¹ *
            ∑ i ∈ Finset.Icc 1 K_ord,
              ((Real.sqrt (p : ℝ))⁻¹) ^ i *
                ∑ σ ∈ frobOffCmSet ιK p i,
                  ∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
                    (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                      Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) ≤
          5 * Real.log (p : ℝ) * ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
      intro p hpS
      have hp : p.Prime := (Finset.mem_filter.mp hpS).2.1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
      have he_pos : (0 : ℝ) < (primeInertiaOrder E p : ℝ) :=
        Nat.cast_pos.mpr (one_le_primeInertiaOrder E hp)
      have hσ_inner : ∀ i ∈ Finset.Icc 1 K_ord, ∀ σ ∈ frobOffCmSet ιK p i,
          (∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
            (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
              Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) ≤
          (Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum := by
        intro i _ σ hσ
        have hnot_cm : σ ∉ cmInflatedSubgroup ιK :=
          (mem_cmSet ιK σ).not.mp ((LocalInertWhittaker.mem_frobOffCmSet ιK σ).mp hσ).2
        have hτ_cm : cmReflexPartner ιK 1 σ ∈ cmInflatedSubgroup ιK :=
          (cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr_lt ιK
            (cmInflatedSubgroup ιK).one_mem σ).mpr hnot_cm
        have h1 : (∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
            (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
              Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) =
            (Φ_fin.card : ℝ) *
              (∑ u ∈ H_fin, Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ))) +
            (H_fin.card : ℝ) *
              (∑ w ∈ Φ_fin, Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ))) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.mul_sum]
        rw [h1, hcm_bij_sum _ hτ_cm]
        exact add_le_add (mul_le_mul_of_nonneg_left (hsub_inj_sum _ hτ_cm) hΦ_pos.le) le_rfl
      have hi_bound : ∀ i ∈ Finset.Icc 1 K_ord,
          ((Real.sqrt (p : ℝ))⁻¹) ^ i *
            (∑ σ ∈ frobOffCmSet ιK p i,
              ∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
                (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                  Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) ≤
          ((Real.sqrt (p : ℝ))⁻¹) ^ i *
            ((primeInertiaOrder E p : ℝ) *
              ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum)) := by
        intro i hi
        have hcard_le : ((frobOffCmSet ιK p i).card : ℝ) ≤ (primeInertiaOrder E p : ℝ) :=
          Nat.cast_le.mpr (LocalInertWhittaker.card_frobOffCmSet_le_primeInertiaOrder ιK hp i)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (∑ σ ∈ frobOffCmSet ιK p i,
                ∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
                  (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                    Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ))))
            ≤ ∑ _σ ∈ frobOffCmSet ιK p i,
                ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) :=
              Finset.sum_le_sum (hσ_inner i hi)
          _ = ((frobOffCmSet ιK p i).card : ℝ) *
                ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (primeInertiaOrder E p : ℝ) *
                ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have hgeom := sum_inv_sqrt_pow_le_five_halves hp K_ord
      have hsum_i :
          (primeInertiaOrder E p : ℝ)⁻¹ *
            (∑ i ∈ Finset.Icc 1 K_ord,
              ((Real.sqrt (p : ℝ))⁻¹) ^ i *
                ∑ σ ∈ frobOffCmSet ιK p i,
                  ∑ u ∈ H_fin, ∑ w ∈ Φ_fin,
                    (Real.sqrt ((K_ord : ℝ) * (ν (u⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)) +
                      Real.sqrt ((K_ord : ℝ) * (ν (w⁻¹ * cmReflexPartner ιK 1 σ) : ℝ)))) ≤
          ((5 : ℝ) / 2) * ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
        calc (primeInertiaOrder E p : ℝ)⁻¹ * _
            ≤ (primeInertiaOrder E p : ℝ)⁻¹ *
                ((∑ i ∈ Finset.Icc 1 K_ord, ((Real.sqrt (p : ℝ))⁻¹) ^ i) *
                  ((primeInertiaOrder E p : ℝ) *
                    ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (Finset.sum_le_sum hi_bound).trans_eq (Finset.sum_mul _ _ _).symm
          _ = (∑ i ∈ Finset.Icc 1 K_ord, ((Real.sqrt (p : ℝ))⁻¹) ^ i) *
                ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
              field_simp [he_pos.ne']
          _ ≤ ((5 : ℝ) / 2) * ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) :=
              mul_le_mul_of_nonneg_right hgeom (by positivity)
      calc 2 * Real.log (p : ℝ) * _
          ≤ 2 * Real.log (p : ℝ) *
              (((5 : ℝ) / 2) * ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum)) :=
            mul_le_mul_of_nonneg_left hsum_i (mul_nonneg (by positivity) hlog_nn)
        _ = 5 * Real.log (p : ℝ) * ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
            ring
    calc (∑ p ∈ S_ram, _)
        ≤ ∑ p ∈ S_ram,
            5 * Real.log (p : ℝ) * ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) :=
          Finset.sum_le_sum hp_bound
      _ = 5 * (∑ p ∈ S_ram, Real.log (p : ℝ)) *
            ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hdiff_avg, abs_mul, abs_of_nonneg (by positivity)]
  have htri : |∑ u ∈ H_fin, ∑ w ∈ Φ_fin, (F_pt u - F_pt w)| ≤
      ∑ u ∈ H_fin, ∑ w ∈ Φ_fin, |F_pt u - F_pt w| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
  exact mul_le_mul_of_nonneg_left (htri.trans hsum_uw) (by positivity)

/-- **Ramified Subgroup Jet Tail Bound**: proves the unconditional
geometric-series
and polydisc Cauchy–Bergman bound on `|ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν| / R_ten`. -/
theorem abs_ramifiedSubgroupJetDiff_div_le.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : NumberField.discr K = -(D : ℤ))
    (ιK : K →ₐ[ℚ] E) (_hunram : IsCMUnramifiedExtension E)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {cond : ℕ} (_h3 : 3 ≤ cond) (archHeight : ℝ)
    (hcond_discr : cond ∣ (NumberField.discr E).natAbs)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (_hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (_hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1)
    {N_lvl : ℕ} (hN_lvl : 1 ≤ N_lvl) (hdisc_dvd : (NumberField.discr E).natAbs ∣ N_lvl) :
    |ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν| / (R_ten : ℝ) ≤
      16 * archColmezQuadScale ιK H_sub archHeight N_lvl *
        Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
          bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hdiscr_lt : NumberField.discr K < 0 := by
    rw [hdiscr]
    exact neg_lt_zero.mpr (Int.natCast_pos.mpr (NeZero.pos D))
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  set H_fin := subSet H_sub
  set Φ_fin := cmSet ιK
  have hH_pos_nat : 1 ≤ H_fin.card := subSet_pos H_sub
  have hH_pos : (0 : ℝ) < (H_fin.card : ℝ) := Nat.cast_pos.mpr hH_pos_nat
  have hΦ_pos : (0 : ℝ) < (Φ_fin.card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  set S_ram := (Finset.range (K_ord + 1)).filter (fun p ↦ p.Prime ∧ (Nat.gcd p cond != 1) = true)
  set M_sum : ℝ := ∑ g ∈ Φ_fin, Real.sqrt ((K_ord : ℝ) * (ν g : ℝ))
  have hM_nn : 0 ≤ M_sum := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hraw := ramifiedSubgroupJetDiff_raw_le hdiscr_lt ιK hH_sub cond K_ord ν
  have hdeg_ratio :
      (H_fin.card : ℝ)⁻¹ * (Φ_fin.card : ℝ)⁻¹ *
          ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum) ≤
        2 * ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) *
          ((Φ_fin.card : ℝ)⁻¹ * M_sum) := by
    have hdesc_eq : descendedCmDegree ιK H_sub = Φ_fin.card / H_fin.card := by
      change Φ_fin.card / max 1 H_fin.card = Φ_fin.card / H_fin.card
      rw [max_eq_right hH_pos_nat]
    have hdiv_lt : Φ_fin.card ≤ H_fin.card * (descendedCmDegree ιK H_sub + 1) := by
      rw [hdesc_eq, mul_add, mul_one]
      have hmod := Nat.div_add_mod Φ_fin.card H_fin.card
      have hlt := Nat.mod_lt Φ_fin.card hH_pos_nat
      omega
    have hcast_le : (Φ_fin.card : ℝ) / (H_fin.card : ℝ) ≤
        ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hH_pos]
      have hc : (Φ_fin.card : ℝ) ≤
          ((H_fin.card * (descendedCmDegree ιK H_sub + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdiv_lt
      push_cast at hc ⊢
      nlinarith
    have h1_le : (1 : ℝ) ≤ ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (descendedCmDegree ιK H_sub)
    rw [inv_mul_inv_card_eq hH_pos.ne' hΦ_pos.ne' M_sum]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcond_dvd : cond ∣ 2 * N_lvl :=
    (hcond_discr.trans hdisc_dvd).trans (dvd_mul_left N_lvl 2)
  have hlog_ram := sum_ramified_log_le_rad_log_sq (K_ord := K_ord) hN_lvl hcond_dvd
  have hlog_ram_nn : 0 ≤ ∑ p ∈ S_ram, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hpS ↦
      Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hpS).2.1.one_lt.le)
  have hscale_le :
      ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) *
          (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 ≤
        archColmezQuadScale ιK H_sub archHeight N_lvl := by
    have hac : archColmezQuadScale ιK H_sub archHeight N_lvl =
        |archHeight| +
          ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) *
            (quadLogDerivScale N_lvl +
              (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 +
              Real.log ((NumberField.discr E).natAbs : ℝ) / (Module.finrank ℚ E : ℝ)) := rfl
    rw [hac]
    have h1 : 0 ≤ |archHeight| := abs_nonneg _
    have h2 : 0 ≤ quadLogDerivScale N_lvl := quadLogDerivScale_nonneg N_lvl
    have h3 : 0 ≤ Real.log ((NumberField.discr E).natAbs : ℝ) / (Module.finrank ℚ E : ℝ) :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
        (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E)))))
        (Nat.cast_nonneg _)
    nlinarith [Nat.cast_nonneg (α := ℝ) (descendedCmDegree ιK H_sub + 1)]
  have havg_div : ((Φ_fin.card : ℝ)⁻¹ * M_sum) / (R_ten : ℝ) =
      (Φ_fin.card : ℝ)⁻¹ *
        ∑ g ∈ Φ_fin, Real.sqrt ((K_ord : ℝ) * (ν g : ℝ)) / (R_ten : ℝ) := by
    rw [mul_div_assoc, Finset.sum_div]
  have hcb := cm_avg_sqrt_mul_div_le_sqrt_cauchy_bergman ιK (K_ord := K_ord) hR ν hrad
  have habs_ram :
      |ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν| ≤
        10 * archColmezQuadScale ιK H_sub archHeight N_lvl *
          ((Φ_fin.card : ℝ)⁻¹ * M_sum) := by
    calc |ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν|
        ≤ (H_fin.card : ℝ)⁻¹ * (Φ_fin.card : ℝ)⁻¹ *
            (5 * (∑ p ∈ S_ram, Real.log (p : ℝ)) *
              ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum)) := hraw
      _ = 5 * (∑ p ∈ S_ram, Real.log (p : ℝ)) *
            ((H_fin.card : ℝ)⁻¹ * (Φ_fin.card : ℝ)⁻¹ *
              ((Φ_fin.card : ℝ) * M_sum + (H_fin.card : ℝ) * M_sum)) := by ring
      _ ≤ 5 * (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 *
            (2 * ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) *
              ((Φ_fin.card : ℝ)⁻¹ * M_sum)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_ram (by norm_num)) hdeg_ratio
            (by positivity) (by positivity)
      _ = 10 * (((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ) *
            (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2) *
            ((Φ_fin.card : ℝ)⁻¹ * M_sum) := by ring
      _ ≤ 10 * archColmezQuadScale ιK H_sub archHeight N_lvl *
            ((Φ_fin.card : ℝ)⁻¹ * M_sum) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hscale_le (by norm_num)) (by positivity)
  have hcol_nn : 0 ≤ archColmezQuadScale ιK H_sub archHeight N_lvl :=
    le_trans (by positivity) hscale_le
  have hrad_nn : 0 ≤ Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
      bergmanCurvatureScale ιK R_ten K_ord ν rad) := Real.sqrt_nonneg _
  calc |ramifiedSubgroupJetDiff ιK H_sub cond K_ord ν| / (R_ten : ℝ)
      ≤ (10 * archColmezQuadScale ιK H_sub archHeight N_lvl *
          ((Φ_fin.card : ℝ)⁻¹ * M_sum)) / (R_ten : ℝ) :=
        div_le_div_of_nonneg_right habs_ram hR_pos.le
    _ = 10 * archColmezQuadScale ιK H_sub archHeight N_lvl *
          (((Φ_fin.card : ℝ)⁻¹ * M_sum) / (R_ten : ℝ)) := by ring
    _ ≤ 10 * archColmezQuadScale ιK H_sub archHeight N_lvl *
          Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
        rw [havg_div]
        exact mul_le_mul_of_nonneg_left hcb (by positivity)
    _ ≤ 16 * archColmezQuadScale ιK H_sub archHeight N_lvl *
          Real.sqrt (cauchyTaylorRemainder ιK R_ten K_ord ν rad *
            bergmanCurvatureScale ιK R_ten K_ord ν rad) := by
        nlinarith

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.RamanujanTailBound
