/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.FaberSchauder.Multivariate
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.PeetreMaximal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic Cell Geometry and Univariate Transfer Kernel for Faber–Schauder Coefficients

This module establishes the local harmonic-analytic estimates connecting periodic Faber–Schauder
hierarchical coefficients (`PaperLib.Analysis.Approximation.FaberSchauder.Multivariate`) of
Littlewood–Paley dyadic blocks to the periodic Peetre maximal operator
(`MixedBesov.PeetreMaximal`):

1. **Partial Second-Difference Stencil Splitting and Peetre Pointwise Bound**:
   Splitting coordinates into low-frequency indices `L = {i | 0 ≤ j i ∧ m i ≤ (j i).toNat}` and
   their complement, iterating two-fold fundamental-theorem-of-calculus integration along `L`, and
   bounding mixed partial derivatives via `peetreMax`.
2. **Unified `closedBall` Dyadic Cell Geometry**:
   `blockRadius1D`, `blockCenter1D`, and `blockCell1D` on `UnitAddCircle`, together with exact Haar
   measure, pairwise disjointness across `PaperLib.FaberSchauder.dyadicIndices`, and Peetre
   localization.
3. **Univariate Transfer Kernel and Per-Block Inner Sequence Norm Estimate**:
   `faberKernel1D` (`faberKernel1D_pos`, `faberKernel1D_mul_rpow_eq`, `faberKernel1D_rpow_le`),
   `exists_trigPoly_cell_stencil_bound`, `exists_faberSeqInnerENorm_trigPoly_le`, and the weighted
   dyadic block bound `exists_faberSeqWeight_mul_inner_mixedDyadicBlock_le`.

## Main definitions

* `PaperLib.UnitAddTorus.blockRadius1D`, `PaperLib.UnitAddTorus.blockCenter1D`,
  `PaperLib.UnitAddTorus.blockCell1D`: univariate closed-ball dyadic cell geometry on
  `UnitAddCircle`.
* `PaperLib.UnitAddTorus.faberKernel1D`: univariate dyadic-to-Faber transfer kernel.

## Main results

* `PaperLib.UnitAddTorus.blockRadius1D_def`, `PaperLib.UnitAddTorus.blockCenter1D_def`,
  `PaperLib.UnitAddTorus.blockCell1D_def`, `PaperLib.UnitAddTorus.mem_blockCell1D`,
  `PaperLib.UnitAddTorus.blockRadius1D_pos`, `PaperLib.UnitAddTorus.blockRadius1D_nonneg`,
  `PaperLib.UnitAddTorus.blockCenter1D_mem_blockCell1D`: basic properties of univariate dyadic
  Peetre cells.
* `PaperLib.UnitAddTorus.faberKernel1D_def`, `PaperLib.UnitAddTorus.faberKernel1D_pos`,
  `PaperLib.UnitAddTorus.faberKernel1D_mul_rpow_eq`,
  `PaperLib.UnitAddTorus.faberKernel1D_rpow_le`: positivity, weight factorization, and geometric
  off-diagonal decay of the univariate transfer kernel.
* `PaperLib.UnitAddTorus.exists_trigPoly_cell_stencil_bound`,
  `PaperLib.UnitAddTorus.exists_faberSeqInnerENorm_trigPoly_le`,
  `PaperLib.UnitAddTorus.exists_faberSeqWeight_mul_inner_mixedDyadicBlock_le`: cell-wise stencil
  bound, unweighted trigonometric-polynomial inner sequence norm bound, and weighted per-block
  Mixed-Besov transfer inequality.

## References

* Hans Triebel, *Bases in Function Spaces, Sampling, Discrepancy, Numerical Integration*,
  EMS Tracts in Mathematics, EMS Press (2010), DOI `10.4171/085`.
* Dinh Dũng, Vladimir Temlyakov, and Tino Ullrich, *Hyperbolic Cross Approximation*,
  Advanced Courses in Mathematics — CRM Barcelona, Birkhäuser (2018),
  DOI `10.1007/978-3-319-92240-9`.
* T. Figiel and T. Wojtaszczyk, *Special Bases in Function Spaces*, in *Handbook of the Geometry
  of Banach Spaces*, Elsevier (2001), DOI `10.1016/s1874-5849(01)80016-4`.
* Jan Vybíral, *Function spaces with dominating mixed smoothness*, Dissertationes Mathematicae
  436 (2006), DOI `10.4064/dm436-0-1`.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set AddCircle
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.UnitAddTorus

open PaperLib
open _root_.UnitAddTorus

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-! ### 1. Partial Second-Difference Stencil Splitting and Peetre Pointwise Bound -/

private def partialSecondDiff {d : ℕ} (L : Finset (Fin d)) (a h : Fin d → ℝ)
    (g : UnitAddTorus (Fin d) → ℂ) : ℂ :=
  (-(1 / 2 : ℂ)) ^ L.card *
    ∑ ℓ ∈ Fintype.piFinset (fun i : Fin d ↦ if i ∈ L then ({0, 1, 2} : Finset ℕ) else {0}),
      (-2 : ℂ) ^ (L.filter fun i ↦ ℓ i = 1).card *
        g (fun i ↦ ((a i + (ℓ i : ℝ) * h i : ℝ) : UnitAddCircle))

private lemma partialSecondDiff_empty {d : ℕ} (a h : Fin d → ℝ) (g : UnitAddTorus (Fin d) → ℂ) :
    partialSecondDiff (∅ : Finset (Fin d)) a h g = g (fun i ↦ ((a i : ℝ) : UnitAddCircle)) := by
  unfold partialSecondDiff
  have hpi : Fintype.piFinset (fun i : Fin d ↦
      if i ∈ (∅ : Finset (Fin d)) then ({0, 1, 2} : Finset ℕ) else {0}) = {fun _ ↦ 0} := by
    ext ℓ; simp only [Fintype.mem_piFinset, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton]
    exact ⟨fun hℓ ↦ funext hℓ, fun hℓ i ↦ by rw [hℓ]⟩
  rw [hpi]; simp

private lemma partialSecondDiff_insert {d : ℕ} {i₀ : Fin d} {s : Finset (Fin d)}
    (hi₀ : i₀ ∉ s) (a h : Fin d → ℝ) (g : UnitAddTorus (Fin d) → ℂ) :
    partialSecondDiff (insert i₀ s) a h g =
      -(1 / 2 : ℂ) * (partialSecondDiff s a h g -
        2 * partialSecondDiff s (Function.update a i₀ (a i₀ + h i₀)) h g +
        partialSecondDiff s (Function.update a i₀ (a i₀ + 2 * h i₀)) h g) := by
  let T (u : Finset (Fin d)) : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ if i ∈ u then ({0, 1, 2} : Finset ℕ) else {0}
  have hbij : ∑ ℓ ∈ T (insert i₀ s), (-2 : ℂ) ^ ((insert i₀ s).filter fun i ↦ ℓ i = 1).card *
        g (fun i ↦ ((a i + (ℓ i : ℝ) * h i : ℝ) : UnitAddCircle)) =
      ∑ r ∈ ({0, 1, 2} : Finset ℕ), (-2 : ℂ) ^ (if r = 1 then 1 else 0) *
        ∑ ℓ' ∈ T s, (-2 : ℂ) ^ (s.filter fun i ↦ ℓ' i = 1).card *
          g (fun i ↦ ((Function.update a i₀ (a i₀ + (r : ℝ) * h i₀) i +
            (ℓ' i : ℝ) * h i : ℝ) : UnitAddCircle)) := by
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ℓ _ ↦ (ℓ i₀, Function.update ℓ i₀ 0)) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; rw [Fintype.mem_piFinset] at hℓ
      refine Finset.mem_product.mpr ⟨by simpa using hℓ i₀, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · have hmem := hℓ i; simp only [Finset.mem_insert, hi, false_or] at hmem
        simpa [Function.update_of_ne hi] using hmem
    · intro ℓ₁ _ ℓ₂ _ heq; obtain ⟨h0, hu⟩ := Prod.mk.inj heq; funext i
      by_cases hi : i = i₀ <;> [subst hi; (have := congr_fun hu i)]
      · exact h0
      · simpa [Function.update_of_ne hi] using this
    · rintro ⟨r, ℓ'⟩ hp; obtain ⟨hr, hℓ'⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset] at hℓ'
      have hℓ'0 : ℓ' i₀ = 0 := by simpa [hi₀] using hℓ' i₀
      refine ⟨Function.update ℓ' i₀ r, Fintype.mem_piFinset.mpr fun i ↦ ?_,
        Prod.ext (by simp) (funext fun x ↦ ?_)⟩
      · by_cases hi : i = i₀
        · subst hi; simpa using hr
        · rw [Function.update_of_ne hi]; simp only [Finset.mem_insert, hi, false_or]; exact hℓ' i
      · by_cases hx : x = i₀
        · subst hx; simp [hℓ'0]
        · simp [Function.update_of_ne hx]
    · intro ℓ _
      have hcard : ((insert i₀ s).filter fun i ↦ ℓ i = 1).card =
          (if ℓ i₀ = 1 then 1 else 0) + (s.filter fun i ↦ Function.update ℓ i₀ 0 i = 1).card := by
        rw [Finset.filter_congr fun i hi ↦ (by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀)] :
          (Function.update ℓ i₀ 0 i = 1) ↔ (ℓ i = 1)), Finset.filter_insert]
        split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp [hi₀])]; skip] <;> omega
      have hpt : (fun i : Fin d ↦ ((a i + (ℓ i : ℝ) * h i : ℝ) : UnitAddCircle)) = fun i ↦
          ((Function.update a i₀ (a i₀ + (ℓ i₀ : ℝ) * h i₀) i +
            (Function.update ℓ i₀ 0 i : ℝ) * h i : ℝ) : UnitAddCircle) := funext fun i ↦ by
        by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [Function.update_of_ne, *]
      rw [hcard, pow_add, hpt]; ring
  unfold partialSecondDiff
  change (-(1 / 2 : ℂ)) ^ (insert i₀ s).card * (∑ ℓ ∈ T (insert i₀ s), _) =
    -(1 / 2 : ℂ) * ((-(1 / 2 : ℂ)) ^ s.card * (∑ ℓ' ∈ T s, _) -
      2 * ((-(1 / 2 : ℂ)) ^ s.card * (∑ ℓ' ∈ T s, _)) +
      (-(1 / 2 : ℂ)) ^ s.card * (∑ ℓ' ∈ T s, _))
  rw [Finset.card_insert_of_notMem hi₀, pow_succ', hbij]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
    pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, Function.update_eq_self,
    pow_one, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma hasDerivAt_partialSecondDiff_mixedTrigDeriv {d : ℕ} (m α : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) {s : Finset (Fin d)} {i₀ : Fin d} (hi₀ : i₀ ∉ s)
    (a h : Fin d → ℝ) (z : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ partialSecondDiff s (Function.update a i₀ r) h (mixedTrigDeriv m α c))
      (partialSecondDiff s (Function.update a i₀ z) h
        (mixedTrigDeriv m (fun i ↦ α i + if i = i₀ then 1 else 0) c)) z := by
  unfold partialSecondDiff
  refine (HasDerivAt.fun_sum fun ℓ hℓ ↦ ?_).const_mul _
  rw [Fintype.mem_piFinset] at hℓ
  have hℓ0 : ℓ i₀ = 0 := by simpa [hi₀] using hℓ i₀
  let w : UnitAddTorus (Fin d) := fun i ↦ ((a i + (ℓ i : ℝ) * h i : ℝ) : UnitAddCircle)
  have hpt (r : ℝ) : (fun i : Fin d ↦ ((Function.update a i₀ r i + (ℓ i : ℝ) * h i : ℝ) :
      UnitAddCircle)) = Function.update w i₀ (r : UnitAddCircle) := funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [w, hℓ0]
    · simp [w, Function.update_of_ne hi]
  simp_rw [hpt]; exact (hasDerivAt_mixedTrigDeriv_update m α c w i₀ z).const_mul _

private lemma norm_secondDiff_le_of_hasDerivAt2 {f f' f'' : ℝ → ℂ} {a₀ h₀ M : ℝ}
    (hh₀ : 0 ≤ h₀) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_cont : Continuous f'') (hbound : ∀ t, 0 ≤ t → t ≤ 2 * h₀ → ‖f'' (a₀ + t)‖ ≤ M) :
    ‖-(1 / 2 : ℂ) * (f a₀ - 2 * f (a₀ + h₀) + f (a₀ + 2 * h₀))‖ ≤ h₀ ^ 2 / 2 * M := by
  have hshift {g g' : ℝ → ℂ} (hg : ∀ x, HasDerivAt g (g' x) x) (c u : ℝ) :
      HasDerivAt (fun x : ℝ ↦ g (c + x)) (g' (c + u)) u := by
    have h := (hg (c + u)).scomp u ((hasDerivAt_id u).const_add c)
    rw [one_smul] at h
    exact h
  have hinner (t : ℝ) : ∫ s in (0 : ℝ)..h₀, f'' (a₀ + t + s) = f' (a₀ + h₀ + t) - f' (a₀ + t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hshift hf' (a₀ + t) s)
      ((hf''_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h₀),
      add_zero, add_right_comm]
  have houter : ∫ t in (0 : ℝ)..h₀, (f' (a₀ + h₀ + t) - f' (a₀ + t)) =
      f (a₀ + 2 * h₀) - 2 * f (a₀ + h₀) + f a₀ := by
    have hf'_cont : Continuous f' := Differentiable.continuous fun x ↦ (hf' x).differentiableAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ f (a₀ + h₀ + t) - f (a₀ + t))
      (f' := fun t ↦ f' (a₀ + h₀ + t) - f' (a₀ + t))
      (fun t _ ↦ (hshift hf (a₀ + h₀) t).sub (hshift hf a₀ t))
      (((hf'_cont.comp (continuous_const.add continuous_id)).sub
        (hf'_cont.comp (continuous_const.add continuous_id))).intervalIntegrable 0 h₀)]
    simp only [add_zero, show a₀ + h₀ + h₀ = a₀ + 2 * h₀ by ring]; ring
  rw [show f a₀ - 2 * f (a₀ + h₀) + f (a₀ + 2 * h₀) =
    ∫ t in (0 : ℝ)..h₀, (f' (a₀ + h₀ + t) - f' (a₀ + t)) by rw [houter]; ring]
  have hnorm_inner (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) h₀) :
      ‖f' (a₀ + h₀ + t) - f' (a₀ + t)‖ ≤ M * h₀ := by
    rw [← hinner t]; rw [uIoc_of_le hh₀] at ht
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun s hs ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hh₀])
    rw [uIoc_of_le hh₀] at hs; rw [add_assoc]
    exact hbound (t + s) (by linarith [ht.1, hs.1]) (by linarith [ht.2, hs.2])
  have hnorm_outer := (intervalIntegral.norm_integral_le_of_norm_le_const hnorm_inner).trans_eq
    (by rw [sub_zero, abs_of_nonneg hh₀])
  rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]; nlinarith

private lemma norm_partialSecondDiff_mixedTrigDeriv_le {d : ℕ} (m : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (L : Finset (Fin d)) :
    ∀ (α : Fin d → ℕ) (a h : Fin d → ℝ) {B : ℝ}, 0 ≤ B → (∀ i ∈ L, 0 ≤ h i) →
      (∀ u : Fin d → ℝ, (∀ i ∈ L, 0 ≤ u i ∧ u i ≤ 2 * h i) → (∀ i ∉ L, u i = 0) →
        ‖mixedTrigDeriv m (fun i ↦ α i + if i ∈ L then 2 else 0) c
          (fun i ↦ ((a i + u i : ℝ) : UnitAddCircle))‖ ≤ B) →
      ‖partialSecondDiff L a h (mixedTrigDeriv m α c)‖ ≤ (∏ i ∈ L, (h i) ^ 2 / 2) * B := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro α a h B _ _ hB; rw [partialSecondDiff_empty, Finset.prod_empty, one_mul]
    simpa using hB 0 (fun _ hi ↦ absurd hi (Finset.notMem_empty _)) (fun _ _ ↦ rfl)
  | insert i₀ s hi₀ ih =>
    intro α a h B hB0 hh hB
    let α₁ : Fin d → ℕ := fun i ↦ α i + if i = i₀ then 1 else 0
    let α₂ : Fin d → ℕ := fun i ↦ α₁ i + if i = i₀ then 1 else 0
    let f : ℝ → ℂ := fun r ↦ partialSecondDiff s (Function.update a i₀ r) h (mixedTrigDeriv m α c)
    let f'' : ℝ → ℂ :=
      fun r ↦ partialSecondDiff s (Function.update a i₀ r) h (mixedTrigDeriv m α₂ c)
    have hbound2 : ∀ t, 0 ≤ t → t ≤ 2 * h i₀ →
        ‖f'' (a i₀ + t)‖ ≤ (∏ i ∈ s, (h i) ^ 2 / 2) * B := fun t ht0 ht2 ↦ by
      refine ih α₂ (Function.update a i₀ (a i₀ + t)) h hB0
        (fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)) fun u hu_in hu_out ↦ ?_
      have hα_eq : (fun i : Fin d ↦ α₂ i + if i ∈ s then 2 else 0) =
          fun i ↦ α i + if i ∈ insert i₀ s then 2 else 0 := funext fun i ↦ by
        dsimp only [α₂, α₁]
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · simp [hi]
      have hpt_eq : (fun i : Fin d ↦ ((Function.update a i₀ (a i₀ + t) i + u i : ℝ) :
          UnitAddCircle)) = fun i ↦ ((a i + Function.update u i₀ t i : ℝ) : UnitAddCircle) :=
        funext fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp [hu_out _ hi₀]
          · simp [Function.update_of_ne hi]
      rw [hα_eq, hpt_eq]
      refine hB (Function.update u i₀ t) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · by_cases heq : i = i₀
        · subst heq; simp [ht0, ht2]
        · rw [Function.update_of_ne heq]; exact hu_in i (Finset.mem_of_mem_insert_of_ne hi heq)
      · rw [Finset.mem_insert, not_or] at hi; rw [Function.update_of_ne hi.1]; exact hu_out i hi.2
    rw [partialSecondDiff_insert hi₀]
    simpa only [f, Function.update_eq_self, Finset.prod_insert hi₀, mul_assoc] using
      norm_secondDiff_le_of_hasDerivAt2 (a₀ := a i₀) (h₀ := h i₀)
        (M := (∏ i ∈ s, (h i) ^ 2 / 2) * B) (hh i₀ (Finset.mem_insert_self i₀ s))
        (fun r ↦ hasDerivAt_partialSecondDiff_mixedTrigDeriv m α c hi₀ a h r)
        (fun r ↦ hasDerivAt_partialSecondDiff_mixedTrigDeriv m α₁ c hi₀ a h r)
        (Differentiable.continuous fun r ↦
          (hasDerivAt_partialSecondDiff_mixedTrigDeriv m α₂ c hi₀ a h r).differentiableAt) hbound2

private lemma exists_norm_partialSecondDiff_le_peetreMax :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {d : ℕ} (m : Fin d → ℕ) (L : Finset (Fin d))
      (a h : Fin d → ℝ), (∀ i ∈ L, 0 ≤ h i) →
      ∀ (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)),
        (∀ i ∈ L, ∀ t : ℝ, 0 ≤ t → t ≤ 2 * h i →
          (2 : ℝ) ^ (m i) * ‖x i - ((a i + t : ℝ) : UnitAddCircle)‖ ≤ 1) →
        (∀ i ∉ L, (2 : ℝ) ^ (m i) * ‖x i - ((a i : ℝ) : UnitAddCircle)‖ ≤ 1) →
        ‖partialSecondDiff L a h (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u)‖ ≤
          K ^ d * (∏ i ∈ L, ((2 : ℝ) ^ (m i) * h i) ^ 2) *
            peetreMax m (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) x := by
  obtain ⟨K₀, hK₀, hderiv⟩ := exists_norm_mixedTrigDeriv_le_peetreMax
  refine ⟨4 * K₀, by linarith, fun {d} m L a h hh c x hxL hxH ↦ ?_⟩
  set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
  have hg_cont : Continuous g := by fun_prop
  set B : ℝ := (4 * K₀) ^ d * (∏ i ∈ L, (2 : ℝ) ^ (2 * m i)) * peetreMax m g x
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (peetreMax_nonneg m hg_cont x)
  have hbound : ∀ u : Fin d → ℝ, (∀ i ∈ L, 0 ≤ u i ∧ u i ≤ 2 * h i) → (∀ i ∉ L, u i = 0) →
      ‖mixedTrigDeriv m (fun i ↦ (0 : Fin d → ℕ) i + if i ∈ L then 2 else 0) c
        (fun i ↦ ((a i + u i : ℝ) : UnitAddCircle))‖ ≤ B := fun u huL huH ↦ by
    have hdb := hderiv m (fun i ↦ (0 : Fin d → ℕ) i + if i ∈ L then 2 else 0)
      (fun i ↦ by simp only [Pi.zero_apply, zero_add]; split_ifs <;> omega) c x
      (fun i ↦ ((a i + u i : ℝ) : UnitAddCircle))
    have hprod2 : ∏ i : Fin d, (2 : ℝ) ^ (((0 : Fin d → ℕ) i + if i ∈ L then 2 else 0) * m i) =
        ∏ i ∈ L, (2 : ℝ) ^ (2 * m i) := by
      simp only [Pi.zero_apply, zero_add]
      rw [← Finset.prod_subset (Finset.subset_univ L) fun i _ hi ↦ by simp [hi]]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have hwt : ∏ i : Fin d, (1 + (2 : ℝ) ^ (m i) *
        ‖x i - ((a i + u i : ℝ) : UnitAddCircle)‖) ^ 2 ≤ (4 : ℝ) ^ d := by
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (4 : ℝ))
        (fun _ _ ↦ by positivity) fun i _ ↦ ?_).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      have h1 : (2 : ℝ) ^ (m i) * ‖x i - ((a i + u i : ℝ) : UnitAddCircle)‖ ≤ 1 := by
        by_cases hi : i ∈ L <;> [exact hxL i hi (u i) (huL i hi).1 (huL i hi).2;
          (rw [huH i hi, add_zero]; exact hxH i hi)]
      nlinarith [pow_le_pow_left₀ (by positivity) (by linarith :
        1 + (2 : ℝ) ^ (m i) * ‖x i - ((a i + u i : ℝ) : UnitAddCircle)‖ ≤ 2) 2]
    rw [hprod2] at hdb; refine hdb.trans ?_
    rw [show B = K₀ ^ d * (∏ i ∈ L, (2 : ℝ) ^ (2 * m i)) * (4 : ℝ) ^ d * peetreMax m g x by
      dsimp only [B]; rw [mul_pow]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwt (by positivity)) (peetreMax_nonneg m hg_cont x)
  have hg0 : partialSecondDiff L a h g = partialSecondDiff L a h (mixedTrigDeriv m 0 c) :=
    congrArg _ (funext fun u ↦ (mixedTrigDeriv_zero_order m c u).symm)
  rw [hg0]
  refine (norm_partialSecondDiff_mixedTrigDeriv_le m c L 0 a h hB0 hh hbound).trans ?_
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (g := fun i ↦ (h i) ^ 2)
    (fun _ _ ↦ by positivity) fun i _ ↦ by linarith [sq_nonneg (h i)]) hB0).trans_eq ?_
  dsimp only [B]; rw [← mul_assoc, mul_left_comm (∏ i ∈ L, (h i) ^ 2), ← Finset.prod_mul_distrib]
  congr 2; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul]; ring

/-- Splitting identity expressing `FaberSchauder.faberCoeff j k (re ∘ g)` as a sum over
high-frequency stencil shifts `s` of `partialSecondDiff` along `L ⊆ {i | 0 ≤ j i}`. -/
private lemma faberCoeff_re_eq_sum_partialSecondDiff {d : ℕ} (j : Fin d → ℤ)
    (k : Fin d → ℕ) {L : Finset (Fin d)} (hL : ∀ i ∈ L, 0 ≤ j i)
    (g : UnitAddTorus (Fin d) → ℂ) :
    FaberSchauder.faberCoeff j k (fun x ↦ (g x).re) =
      (-(1 / 2 : ℝ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i ∧ i ∉ L).card *
        ∑ s ∈ Fintype.piFinset
            (fun i : Fin d ↦ if i ∈ L then ({0} : Finset ℕ) else FaberSchauder.stencilSet1D (j i)),
          (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ i ∉ L ∧ s i = 1).card *
            (partialSecondDiff L
              (fun i ↦ (2 : ℝ) ^ (-((j i).toNat : ℤ)) * ((k i : ℝ) + (s i : ℝ) / 2))
              (fun i ↦ (2 : ℝ) ^ (-((j i).toNat : ℤ)) / 2) g).re := by
  classical
  have hcard_split : (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card =
      (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i ∧ i ∉ L).card + L.card := by
    rw [show (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i) =
        (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i ∧ i ∉ L) ∪ L by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ by by_cases hi : i ∈ L <;> [exact Or.inr hi; exact Or.inl ⟨h, hi⟩],
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun hi ↦ hL i hi)⟩,
      Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_filter.mp hi1).2.2 hi2)]
  rw [FaberSchauder.faberCoeff_def, hcard_split, pow_add, mul_assoc]; congr 1
  simp_rw [partialSecondDiff, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.re_sum, Finset.mul_sum]
  simp_rw [Complex.re_ofReal_mul]; rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun l _ ↦ ((fun i ↦ if i ∈ L then 0 else l i), (fun i ↦ if i ∈ L then l i else 0)))
    ?_ ?_ ?_ ?_
  · intro l hl; rw [FaberSchauder.mem_stencilSet] at hl
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
      by_cases hi : i ∈ L <;> simp [hi, hl i], Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i ∈ L
    · have hli := hl i
      rw [FaberSchauder.stencilSet1D_of_nonneg (hL i hi)] at hli; simpa [hi] using hli
    · simp [hi]
  · intro l₁ _ l₂ _ heq; obtain ⟨h1, h2⟩ := Prod.mk.inj heq; funext i
    by_cases hi : i ∈ L <;>
      [have := congr_fun h2 i; have := congr_fun h1 i] <;> simpa [hi] using this
  · rintro ⟨s, ℓ⟩ hp; obtain ⟨hs, hℓ⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at hs hℓ
    refine ⟨fun i ↦ if i ∈ L then ℓ i else s i, FaberSchauder.mem_stencilSet.mpr fun i ↦ ?_,
      Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
    · by_cases hi : i ∈ L
      · have hℓi := hℓ i; simp only [hi, ↓reduceIte] at hℓi ⊢
        rwa [FaberSchauder.stencilSet1D_of_nonneg (hL i hi)]
      · simpa [hi] using hs i
    · by_cases hi : i ∈ L
      · have hsi : s i = 0 := by simpa [hi] using hs i
        simp [hi, hsi]
      · simp [hi]
    · by_cases hi : i ∈ L
      · simp [hi]
      · have hℓi : ℓ i = 0 := by simpa [hi] using hℓ i
        simp [hi, hℓi]
  · intro l _
    have hc1 : (Finset.univ.filter fun i : Fin d ↦
          i ∉ L ∧ (if i ∈ L then 0 else l i) = 1).card +
        (L.filter fun i : Fin d ↦ (if i ∈ L then l i else 0) = 1).card =
        (Finset.univ.filter fun i : Fin d ↦ l i = 1).card := by
      rw [Finset.filter_congr (s := Finset.univ) fun i _ ↦ (by by_cases hi : i ∈ L <;> simp [hi] :
          (i ∉ L ∧ (if i ∈ L then 0 else l i) = 1) ↔ (i ∉ L ∧ l i = 1)),
        show (L.filter fun i : Fin d ↦ (if i ∈ L then l i else 0) = 1) =
          Finset.univ.filter (fun i : Fin d ↦ i ∈ L ∧ l i = 1) by
          ext i; by_cases hi : i ∈ L <;> simp [hi],
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
          (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
      congr 1; ext i; by_cases hi : i ∈ L <;> simp [hi]
    have hpt : FaberSchauder.samplePoint j k l = fun i : Fin d ↦
        (((2 : ℝ) ^ (-((j i).toNat : ℤ)) *
          ((k i : ℝ) + ((if i ∈ L then 0 else l i : ℕ) : ℝ) / 2) +
          ((if i ∈ L then l i else 0 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-((j i).toNat : ℤ)) / 2) : ℝ) : UnitAddCircle) := by
      ext i; rw [FaberSchauder.samplePoint_def]; congr 1; by_cases hi : i ∈ L <;> simp [hi]; ring
    rw [hpt, ← hc1, pow_add]; ring

/-! ### 2. Unified `closedBall` Dyadic Cell Geometry and Pairwise Disjointness -/

/-- Radius `2 ^ (-(max ji.toNat mi + 2))` of the univariate dyadic Peetre cell on
`UnitAddCircle` associated with Faber level `ji : ℤ` and Littlewood–Paley frequency `mi : ℕ`. -/
def blockRadius1D (ji : ℤ) (mi : ℕ) : ℝ := ((2 : ℝ) ^ (max ji.toNat mi + 2))⁻¹

/-- Definitional unfolding of `PaperLib.UnitAddTorus.blockRadius1D`. -/
theorem blockRadius1D_def (ji : ℤ) (mi : ℕ) :
    blockRadius1D ji mi = ((2 : ℝ) ^ (max ji.toNat mi + 2))⁻¹ := by rfl

/-- Center of the univariate dyadic Peetre cell on `UnitAddCircle` at Faber level `ji : ℤ`,
Littlewood–Paley frequency `mi : ℕ`, spatial index `ki : ℕ`, and stencil shift `si : ℕ`. -/
def blockCenter1D (ji : ℤ) (mi ki si : ℕ) : UnitAddCircle :=
  (((2 : ℝ) ^ (-(ji.toNat : ℤ)) * ((ki : ℝ) + (si : ℝ) / 2) +
    if 0 ≤ ji ∧ mi ≤ ji.toNat then (2 : ℝ) ^ (-(ji.toNat : ℤ)) / 2 else 0 : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.blockCenter1D`. -/
theorem blockCenter1D_def (ji : ℤ) (mi ki si : ℕ) :
    blockCenter1D ji mi ki si =
      (((2 : ℝ) ^ (-(ji.toNat : ℤ)) * ((ki : ℝ) + (si : ℝ) / 2) +
        if 0 ≤ ji ∧ mi ≤ ji.toNat then (2 : ℝ) ^ (-(ji.toNat : ℤ)) / 2 else 0 : ℝ) :
        UnitAddCircle) := by rfl

/-- Closed-ball univariate dyadic Peetre cell on `UnitAddCircle` centered at
`blockCenter1D ji mi ki si` with radius `blockRadius1D ji mi`. -/
def blockCell1D (ji : ℤ) (mi ki si : ℕ) : Set UnitAddCircle :=
  Metric.closedBall (blockCenter1D ji mi ki si) (blockRadius1D ji mi)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.blockCell1D`. -/
theorem blockCell1D_def (ji : ℤ) (mi ki si : ℕ) :
    blockCell1D ji mi ki si =
      Metric.closedBall (blockCenter1D ji mi ki si) (blockRadius1D ji mi) := by rfl

/-- Membership in `blockCell1D` as a closed-ball distance bound on `UnitAddCircle`. -/
@[simp, grind =]
theorem mem_blockCell1D {ji : ℤ} {mi ki si : ℕ} {x : UnitAddCircle} :
    x ∈ blockCell1D ji mi ki si ↔ dist x (blockCenter1D ji mi ki si) ≤ blockRadius1D ji mi := by
  exact Metric.mem_closedBall

/-- Strict positivity of `blockRadius1D`. -/
theorem blockRadius1D_pos (ji : ℤ) (mi : ℕ) : 0 < blockRadius1D ji mi := by
  rw [blockRadius1D_def]; positivity

/-- Nonnegativity of `blockRadius1D`. -/
@[simp]
theorem blockRadius1D_nonneg (ji : ℤ) (mi : ℕ) : 0 ≤ blockRadius1D ji mi :=
  (blockRadius1D_pos ji mi).le

/-- The cell center `blockCenter1D ji mi ki si` always belongs to `blockCell1D ji mi ki si`. -/
theorem blockCenter1D_mem_blockCell1D (ji : ℤ) (mi ki si : ℕ) :
    blockCenter1D ji mi ki si ∈ blockCell1D ji mi ki si :=
  Metric.mem_closedBall_self (blockRadius1D_nonneg ji mi)

private lemma blockRadius1D_lt_half (ji : ℤ) (mi : ℕ) : blockRadius1D ji mi < 1 / 2 := by
  rw [blockRadius1D_def]
  have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (max ji.toNat mi + 2) := by
    rw [pow_add]; nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := max ji.toNat mi)]
  linarith [inv_anti₀ (by positivity : (0 : ℝ) < 4) hge4]

private lemma volume_blockCell1D (ji : ℤ) (mi ki si : ℕ) :
    volume (blockCell1D ji mi ki si) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((2 : ℝ) ^ max ji.toNat mi)⁻¹) := by
  rw [blockCell1D_def, volume_unitAddCircle_closedBall (blockRadius1D_lt_half ji mi)]
  congr 1; rw [blockRadius1D_def, pow_add, mul_inv]; norm_num; ring

private lemma disjoint_blockCell1D_of_ne {ji : ℤ} {mi k₁ k₂ si : ℕ}
    (hk₁ : k₁ < FaberSchauder.dyadicCard ji) (hk₂ : k₂ < FaberSchauder.dyadicCard ji)
    (hne : k₁ ≠ k₂) :
    Disjoint (blockCell1D ji mi k₁ si) (blockCell1D ji mi k₂ si) := by
  rw [Set.disjoint_left]; intro u hu1 hu2
  rw [FaberSchauder.dyadicCard_def] at hk₁ hk₂; set n : ℕ := ji.toNat
  have hdist : dist (blockCenter1D ji mi k₁ si) (blockCenter1D ji mi k₂ si) ≤
      2 * blockRadius1D ji mi := by
    calc dist (blockCenter1D ji mi k₁ si) (blockCenter1D ji mi k₂ si)
        ≤ dist (blockCenter1D ji mi k₁ si) u + dist u (blockCenter1D ji mi k₂ si) :=
          dist_triangle _ u _
      _ ≤ blockRadius1D ji mi + blockRadius1D ji mi := by
          rw [dist_comm _ u]
          exact add_le_add (Metric.mem_closedBall.mp hu1) (Metric.mem_closedBall.mp hu2)
      _ = 2 * blockRadius1D ji mi := (two_mul _).symm
  have h2r_le : 2 * blockRadius1D ji mi ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [blockRadius1D_def]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.add_le_add_right (Nat.le_max_left n mi) 2)))
      zero_le_two).trans_eq (by rw [pow_add, mul_inv]; norm_num; ring)
  set δ : ℝ := ((2 : ℝ) ^ n)⁻¹ * ((k₁ : ℝ) - (k₂ : ℝ))
  have hnorm_le : ‖(δ : UnitAddCircle)‖ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    have hsub : blockCenter1D ji mi k₁ si - blockCenter1D ji mi k₂ si = (δ : UnitAddCircle) := by
      rw [blockCenter1D_def, blockCenter1D_def, ← QuotientAddGroup.mk_sub]; congr 1
      dsimp only [δ]; rw [zpow_neg, zpow_natCast]; ring
    rw [← hsub, ← dist_eq_norm]; exact hdist.trans h2r_le
  let q : ℤ := round δ
  have hq0 : ((q : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨q, by simp⟩
  have habs_q : |δ - (q : ℝ)| = ‖(δ : UnitAddCircle)‖ := by
    rw [show (δ : UnitAddCircle) = ((δ - (q : ℝ) : ℝ) : UnitAddCircle) by
      rw [QuotientAddGroup.mk_sub, hq0, sub_zero]]
    exact ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one]; exact abs_sub_round δ)).symm
  set N : ℕ := 2 ^ n with hN_def
  set z : ℤ := (k₁ : ℤ) - (k₂ : ℤ) - (N : ℤ) * q with hz_def
  have hz_abs : |(z : ℝ)| ≤ 1 / 2 := by
    have hmul : (2 : ℝ) ^ n * |δ - (q : ℝ)| ≤ 1 / 2 := by
      rw [habs_q]
      exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq
        (by rw [mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one])
    rwa [show (z : ℝ) = (2 : ℝ) ^ n * (δ - (q : ℝ)) by
      rw [hz_def, hN_def]; push_cast; rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul], abs_mul, abs_of_pos (pow_pos two_pos n : (0 : ℝ) < (2 : ℝ) ^ n)]
  have hz0 : z = 0 := by
    obtain ⟨hz1, hz2⟩ := abs_le.mp hz_abs
    have h1 : (-1 : ℤ) < z := Int.cast_lt.mp (by push_cast; linarith : ((-1 : ℤ) : ℝ) < (z : ℝ))
    have h2 : z < (1 : ℤ) := Int.cast_lt.mp (by push_cast; linarith : (z : ℝ) < ((1 : ℤ) : ℝ))
    omega
  have hk1N : k₁ < N := hk₁
  have hk2N : k₂ < N := hk₂
  have hk_lt : |(k₁ : ℤ) - (k₂ : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hq_zero : q = 0 := by
    by_contra hq_ne
    have h2 : (N : ℤ) ≤ |(N : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg N) (Int.one_le_abs hq_ne)
    have hk_eq : (k₁ : ℤ) - (k₂ : ℤ) = (N : ℤ) * q := by omega
    rw [hk_eq] at hk_lt; omega
  have hkeq : (k₁ : ℤ) - (k₂ : ℤ) = 0 := by
    rw [hz_def, hq_zero, mul_zero, sub_zero] at hz0; exact hz0
  exact hne (by omega)

private lemma pairwiseDisjoint_blockCell {d : ℕ} (j : Fin d → ℤ) (m s : Fin d → ℕ) :
    (FaberSchauder.dyadicIndices j : Set (Fin d → ℕ)).PairwiseDisjoint
      (fun k ↦ Set.univ.pi fun i : Fin d ↦ blockCell1D (j i) (m i) (k i) (s i)) := by
  intro k₁ hk₁ k₂ hk₂ hne
  obtain ⟨i, hi⟩ : ∃ i : Fin d, k₁ i ≠ k₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ Set.disjoint_left.mp
    (disjoint_blockCell1D_of_ne (FaberSchauder.mem_dyadicIndices.mp hk₁ i)
      (FaberSchauder.mem_dyadicIndices.mp hk₂ i) hi)
    (hx1 i (Set.mem_univ i)) (hx2 i (Set.mem_univ i))

private lemma volume_pi_blockCell {d : ℕ} (j : Fin d → ℤ) (m k s : Fin d → ℕ) :
    volume (Set.univ.pi fun i : Fin d ↦ blockCell1D (j i) (m i) (k i) (s i)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d * ∏ i : Fin d, ((2 : ℝ) ^ max (j i).toNat (m i))⁻¹) := by
  change Measure.pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle)) _ = _
  rw [Measure.pi_pi, Finset.prod_congr rfl fun (i : Fin d) _ ↦
    volume_blockCell1D (j i) (m i) (k i) (s i),
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  congr 1; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma blockCell1D_peetre_low {ji : ℤ} {mi : ℕ} (hji : 0 ≤ ji) (hmi : mi ≤ ji.toNat)
    (ki si : ℕ) {x : UnitAddCircle} (hx : x ∈ blockCell1D ji mi ki si)
    {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * ((2 : ℝ) ^ (-(ji.toNat : ℤ)) / 2)) :
    (2 : ℝ) ^ mi * ‖x - (((2 : ℝ) ^ (-(ji.toNat : ℤ)) * ((ki : ℝ) + (si : ℝ) / 2) + t : ℝ) :
      UnitAddCircle)‖ ≤ 1 := by
  set n : ℕ := ji.toNat
  set a : ℝ := (2 : ℝ) ^ (-(n : ℤ)) * ((ki : ℝ) + (si : ℝ) / 2)
  set h : ℝ := (2 : ℝ) ^ (-(n : ℤ)) / 2
  have hc : blockCenter1D ji mi ki si = ((a + h : ℝ) : UnitAddCircle) := by
    rw [blockCenter1D_def]; simp [show 0 ≤ ji ∧ mi ≤ ji.toNat from ⟨hji, hmi⟩, a, h, n]
  have hdist1 : ‖x - ((a + h : ℝ) : UnitAddCircle)‖ ≤ ((2 : ℝ) ^ (n + 2))⁻¹ := by
    rw [← dist_eq_norm, ← hc, ← show blockRadius1D ji mi = ((2 : ℝ) ^ (n + 2))⁻¹ by
      rw [blockRadius1D_def, Nat.max_eq_left hmi]]
    exact Metric.mem_closedBall.mp hx
  have hh_eq : h = 2 * ((2 : ℝ) ^ (n + 2))⁻¹ := by
    dsimp only [h]; rw [zpow_neg, zpow_natCast, pow_add, mul_inv]; norm_num; ring
  have hh_le : h ≤ 1 / 2 := by
    rw [hh_eq]; linarith [inv_anti₀ (by positivity : (0 : ℝ) < 4)
      (by rw [pow_add]; nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := n)] :
        (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2))]
  have habs_ht : |h - t| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist2 : ‖((a + h : ℝ) : UnitAddCircle) - ((a + t : ℝ) : UnitAddCircle)‖ ≤ h := by
    rw [← QuotientAddGroup.mk_sub, show a + h - (a + t) = h - t by ring,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by rw [abs_one]; exact habs_ht.trans hh_le)]
    exact habs_ht
  have htri : ‖x - ((a + t : ℝ) : UnitAddCircle)‖ ≤ 3 * ((2 : ℝ) ^ (n + 2))⁻¹ := by
    calc ‖x - ((a + t : ℝ) : UnitAddCircle)‖
        = ‖(x - ((a + h : ℝ) : UnitAddCircle)) +
            (((a + h : ℝ) : UnitAddCircle) - ((a + t : ℝ) : UnitAddCircle))‖ := by abel_nf
      _ ≤ ((2 : ℝ) ^ (n + 2))⁻¹ + h := (norm_add_le _ _).trans (add_le_add hdist1 hdist2)
      _ = 3 * ((2 : ℝ) ^ (n + 2))⁻¹ := by rw [hh_eq]; ring
  calc (2 : ℝ) ^ mi * ‖x - ((a + t : ℝ) : UnitAddCircle)‖
      ≤ (2 : ℝ) ^ n * (3 * ((2 : ℝ) ^ (n + 2))⁻¹) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hmi) htri (norm_nonneg _) (by positivity)
    _ = 3 / 4 := by
        have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
        rw [pow_add]; field_simp [hpos]; ring
    _ ≤ 1 := by norm_num

private lemma blockCell1D_peetre_high {ji : ℤ} {mi : ℕ} (hji_min : -1 ≤ ji)
    (hhigh : ¬ (0 ≤ ji ∧ mi ≤ ji.toNat)) (ki si : ℕ)
    {x : UnitAddCircle} (hx : x ∈ blockCell1D ji mi ki si) :
    (2 : ℝ) ^ mi * ‖x - (((2 : ℝ) ^ (-(ji.toNat : ℤ)) * ((ki : ℝ) + (si : ℝ) / 2) : ℝ) :
      UnitAddCircle)‖ ≤ 1 := by
  have hmax : max ji.toNat mi = mi := Nat.max_eq_right <| by
    by_cases h0 : 0 ≤ ji <;> [omega; (rw [show ji = -1 by omega]; simp)]
  have hc : blockCenter1D ji mi ki si =
      (((2 : ℝ) ^ (-(ji.toNat : ℤ)) * ((ki : ℝ) + (si : ℝ) / 2) : ℝ) : UnitAddCircle) := by
    rw [blockCenter1D_def]; simp [hhigh]
  have hdist : ‖x - blockCenter1D ji mi ki si‖ ≤ ((2 : ℝ) ^ (mi + 2))⁻¹ := by
    rw [← dist_eq_norm, ← show blockRadius1D ji mi = ((2 : ℝ) ^ (mi + 2))⁻¹ by
      rw [blockRadius1D_def, hmax]]
    exact Metric.mem_closedBall.mp hx
  rw [← hc]
  calc (2 : ℝ) ^ mi * ‖x - blockCenter1D ji mi ki si‖
      ≤ (2 : ℝ) ^ mi * ((2 : ℝ) ^ (mi + 2))⁻¹ := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = 1 / 4 := by rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity)]; norm_num
    _ ≤ 1 := by norm_num

/-! ### 3. Univariate Transfer Kernel and Per-Block Inner Sequence Norm Estimate -/

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Univariate dyadic-to-Faber transfer kernel $\omega_{r, \alpha}(j_i, m_i)$ governing the
weighted block contribution from Littlewood–Paley frequency `mi : ℕ` to Faber–Schauder level
`ji : ℤ` at smoothness `r : ℝ` and reciprocal integrability `α : ℝ`. -/
def faberKernel1D (r α : ℝ) (ji : ℤ) (mi : ℕ) : ℝ :=
  if ji < 0 then (2 : ℝ) ^ ((r - α) * (1 - (mi : ℝ)))
  else if mi ≤ ji.toNat then (2 : ℝ) ^ (-(2 - r) * ((ji.toNat : ℝ) - (mi : ℝ)))
  else (2 : ℝ) ^ (-(r - α) * ((mi : ℝ) - (ji.toNat : ℝ)))

/-- Definitional unfolding of `PaperLib.UnitAddTorus.faberKernel1D`. -/
theorem faberKernel1D_def (r α : ℝ) (ji : ℤ) (mi : ℕ) :
    faberKernel1D r α ji mi =
      if ji < 0 then (2 : ℝ) ^ ((r - α) * (1 - (mi : ℝ)))
      else if mi ≤ ji.toNat then (2 : ℝ) ^ (-(2 - r) * ((ji.toNat : ℝ) - (mi : ℝ)))
      else (2 : ℝ) ^ (-(r - α) * ((mi : ℝ) - (ji.toNat : ℝ))) := by rfl

/-- Strict positivity of `faberKernel1D`. -/
theorem faberKernel1D_pos (r α : ℝ) (ji : ℤ) (mi : ℕ) :
    0 < faberKernel1D r α ji mi := by
  rw [faberKernel1D_def]; split_ifs <;> positivity

/-- Exact algebraic factorization absorbing the Faber level weight `2 ^ (|ji| * (r - α))` and
cell-stencil scaling into `faberKernel1D r α ji mi * 2 ^ (mi * r)`. -/
theorem faberKernel1D_mul_rpow_eq {r α : ℝ} {ji : ℤ} (hji : -1 ≤ ji) (mi : ℕ) :
    (2 : ℝ) ^ ((ji.natAbs : ℝ) * (r - α)) *
      ((if 0 ≤ ji ∧ mi ≤ ji.toNat then
          (2 : ℝ) ^ (2 * ((mi : ℝ) - (ji.toNat : ℝ))) else 1) *
        (2 : ℝ) ^ (α * ((max ji.toNat mi : ℕ) : ℝ))) =
      faberKernel1D r α ji mi * (2 : ℝ) ^ ((mi : ℝ) * r) := by
  rw [faberKernel1D_def]
  by_cases hneg : ji < 0
  · have hj1 : ji = -1 := by omega
    have hnot : ¬ (0 ≤ ji ∧ mi ≤ ji.toNat) := fun h ↦ absurd h.1 (not_le.mpr hneg)
    rw [ite_eq_left hneg, ite_eq_right hnot, hj1, show (-1 : ℤ).toNat = 0 from rfl, Nat.zero_max]
    simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  · have hnn : 0 ≤ ji := not_lt.mp hneg
    have hnat : (ji.natAbs : ℝ) = (ji.toNat : ℝ) := by
      exact_mod_cast (by omega : ji.natAbs = ji.toNat)
    rw [ite_eq_right hneg, hnat]
    by_cases hle : mi ≤ ji.toNat
    · have hcond : 0 ≤ ji ∧ mi ≤ ji.toNat := ⟨hnn, hle⟩
      rw [ite_eq_left hcond, ite_eq_left hle, Nat.max_eq_left hle,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; ring
    · have hcond : ¬ (0 ≤ ji ∧ mi ≤ ji.toNat) := fun h ↦ hle h.2
      rw [ite_eq_right hcond, ite_eq_right hle, Nat.max_eq_right (Nat.le_of_not_ge hle), one_mul,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; ring

/-- Geometric off-diagonal decay of `(faberKernel1D r α ((u : ℤ) - 1) m) ^ θ` in `|u - m|`
whenever `α < r < 2` and `0 < θ`. -/
theorem faberKernel1D_rpow_le {r α θ : ℝ} (hr₁ : α < r) (hr₂ : r < 2) (hθ : 0 < θ)
    (u m : ℕ) :
    (faberKernel1D r α ((u : ℤ) - 1) m) ^ θ ≤
      (2 : ℝ) ^ ((r - α) * θ) *
        ((2 : ℝ) ^ (-min ((r - α) * θ) ((2 - r) * θ))) ^ Int.natAbs ((u : ℤ) - (m : ℤ)) := by
  set δ₁ : ℝ := (r - α) * θ
  set δ₂ : ℝ := (2 - r) * θ
  set δ : ℝ := min δ₁ δ₂
  have hδ₁ : 0 < δ₁ := mul_pos (sub_pos.mpr hr₁) hθ
  have hδ₂ : 0 < δ₂ := mul_pos (sub_pos.mpr hr₂) hθ
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ δ₂ := min_le_right _ _
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)), ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
  rw [faberKernel1D_def]
  split_ifs with hneg hle
  · have hu0 : u = 0 := by omega
    subst hu0; rw [← Real.rpow_mul zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have habs : (Int.natAbs (((0 : ℕ) : ℤ) - (m : ℤ)) : ℝ) = (m : ℝ) := by simp
    rw [habs]; have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hexp : (r - α) * (1 - (m : ℝ)) * θ = δ₁ - δ₁ * (m : ℝ) := by dsimp only [δ₁]; ring
    rw [hexp]; nlinarith [hm0]
  · have hu_pos : 1 ≤ u := by omega
    have htoNat : (((u : ℤ) - 1).toNat : ℝ) = (u : ℝ) - 1 := by
      rw [show ((u : ℤ) - 1).toNat = u - 1 by omega, Nat.cast_sub hu_pos, Nat.cast_one]
    have hm_le : m ≤ u - 1 := by omega
    have habs : (Int.natAbs ((u : ℤ) - (m : ℤ)) : ℝ) = (u : ℝ) - (m : ℝ) := by
      rw [show Int.natAbs ((u : ℤ) - (m : ℤ)) = u - m by omega, Nat.cast_sub (by omega)]
    rw [← Real.rpow_mul zero_le_two, htoNat, habs]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdiff : (m : ℝ) ≤ (u : ℝ) - 1 := by
      have : (m : ℝ) ≤ (u - 1 : ℕ) := by exact_mod_cast hm_le
      rwa [Nat.cast_sub hu_pos, Nat.cast_one] at this
    have hexp : -(2 - r) * ((u : ℝ) - 1 - (m : ℝ)) * θ = -δ₂ * ((u : ℝ) - 1 - (m : ℝ)) := by
      dsimp only [δ₂]; ring
    rw [hexp]; nlinarith [hδ₂]
  · have hu_pos : 1 ≤ u := by omega
    have htoNat : (((u : ℤ) - 1).toNat : ℝ) = (u : ℝ) - 1 := by
      rw [show ((u : ℤ) - 1).toNat = u - 1 by omega, Nat.cast_sub hu_pos, Nat.cast_one]
    have hu_le : u ≤ m := by omega
    have habs : (Int.natAbs ((u : ℤ) - (m : ℤ)) : ℝ) = (m : ℝ) - (u : ℝ) := by
      rw [show Int.natAbs ((u : ℤ) - (m : ℤ)) = m - u by omega, Nat.cast_sub hu_le]
    rw [← Real.rpow_mul zero_le_two, htoNat, habs]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdiff : (0 : ℝ) ≤ (m : ℝ) - (u : ℝ) := sub_nonneg.mpr (by exact_mod_cast hu_le)
    have hexp : -(r - α) * ((m : ℝ) - ((u : ℝ) - 1)) * θ =
        -δ₁ * ((m : ℝ) - (u : ℝ)) - δ₁ := by dsimp only [δ₁]; ring
    rw [hexp]; nlinarith [hdiff]

/-- Cell-wise stencil decomposition bounding `|faberCoeff j k (re ∘ g)|` for any trigonometric
polynomial `g` supported in `mixedFreqBox m` by at most `3 ^ d` nonnegative terms controlled at
every point of the product cell `∏ i, blockCell1D (j i) (m i) (k i) (s i)` via `peetreMax m g`. -/
theorem exists_trigPoly_cell_stencil_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {d : ℕ} (j : Fin d → ℤ), (∀ i, -1 ≤ j i) →
      ∀ (m : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ),
        ∃ (Hset : Finset (Fin d → ℕ)) (b : (Fin d → ℕ) → (Fin d → ℕ) → ℝ),
          Hset.Nonempty ∧ Hset.card ≤ 3 ^ d ∧ (∀ s k, 0 ≤ b s k) ∧
          (∀ k, |FaberSchauder.faberCoeff j k
              (fun x ↦ (∑ n ∈ mixedFreqBox m, c n * mFourier n x).re)| ≤
            (2 : ℝ) ^ d * ∑ s ∈ Hset, b s k) ∧
          (∀ (s k : Fin d → ℕ) (x : UnitAddTorus (Fin d)),
            x ∈ (Set.univ.pi fun i : Fin d ↦ blockCell1D (j i) (m i) (k i) (s i)) →
            b s k ≤ K ^ d *
              (∏ i : Fin d, if 0 ≤ j i ∧ m i ≤ (j i).toNat then
                (2 : ℝ) ^ (2 * ((m i : ℝ) - ((j i).toNat : ℝ))) else 1) *
              peetreMax m (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) x) := by
  classical
  obtain ⟨K, hK1, hpsd⟩ := exists_norm_partialSecondDiff_le_peetreMax
  refine ⟨K, hK1, fun {d} j hj m c ↦ ?_⟩
  set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
  have hg_cont : Continuous g := by fun_prop
  let pL : Fin d → Prop := fun i ↦ 0 ≤ j i ∧ m i ≤ (j i).toNat
  let L : Finset (Fin d) := Finset.univ.filter pL
  have hL0 : ∀ i ∈ L, 0 ≤ j i := fun i hi ↦ (Finset.mem_filter.mp hi).2.1
  have hLm : ∀ i ∈ L, m i ≤ (j i).toNat := fun i hi ↦ (Finset.mem_filter.mp hi).2.2
  let Hset : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦
    if i ∈ L then ({0} : Finset ℕ) else FaberSchauder.stencilSet1D (j i)
  have h0_mem : (fun _ : Fin d ↦ 0) ∈ Hset := Fintype.mem_piFinset.mpr fun i ↦ by
    by_cases hi : i ∈ L
    · simp [hi]
    · simp only [hi, ↓reduceIte, FaberSchauder.stencilSet1D_def]; split_ifs <;> simp
  have hH_card : Hset.card ≤ 3 ^ d := by
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ 3) (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    by_cases hi : i ∈ L
    · simp [hi]
    · simp only [hi, ↓reduceIte, FaberSchauder.card_stencilSet1D]; split_ifs <;> omega
  let aPt (k s : Fin d → ℕ) (i : Fin d) : ℝ :=
    (2 : ℝ) ^ (-((j i).toNat : ℤ)) * ((k i : ℝ) + (s i : ℝ) / 2)
  let hStep (i : Fin d) : ℝ := (2 : ℝ) ^ (-((j i).toNat : ℤ)) / 2
  refine ⟨Hset, fun s k ↦ |(partialSecondDiff L (aPt k s) hStep g).re|, ⟨_, h0_mem⟩,
    hH_card, fun _ _ ↦ abs_nonneg _, fun k ↦ ?_, fun s k x hx ↦ ?_⟩
  · rw [faberCoeff_re_eq_sum_partialSecondDiff j k hL0 g, abs_mul]
    have h1 : |(-(1 / 2 : ℝ)) ^
        (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i ∧ i ∉ L).card| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two ((Finset.card_filter_le _ _).trans (by simp))) (abs_nonneg _)
  · have hnorm := hpsd m L (aPt k s) hStep (fun _ _ ↦ by dsimp only [hStep]; positivity) c x
      (fun i hi t ht0 ht2 ↦ blockCell1D_peetre_low (hL0 i hi) (hLm i hi) (k i) (s i)
        (hx i (Set.mem_univ i)) ht0 ht2)
      (fun i hi ↦ blockCell1D_peetre_high (hj i)
        (fun hc ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩))
        (k i) (s i) (hx i (Set.mem_univ i)))
    have hprod_le : ∏ i ∈ L, ((2 : ℝ) ^ (m i) * hStep i) ^ 2 ≤
        ∏ i : Fin d, if 0 ≤ j i ∧ m i ≤ (j i).toNat then
          (2 : ℝ) ^ (2 * ((m i : ℝ) - ((j i).toNat : ℝ))) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
      dsimp only [hStep]
      have heq : ((2 : ℝ) ^ (m i) * ((2 : ℝ) ^ (-((j i).toNat : ℤ)) / 2)) ^ 2 =
          (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * ((m i : ℝ) - ((j i).toNat : ℝ))) := by
        rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) (m i),
          ← Real.rpow_natCast (2 : ℝ) (j i).toNat, ← Real.rpow_neg zero_le_two,
          mul_div_assoc', ← Real.rpow_add two_pos, div_pow,
          ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul zero_le_two]
        norm_num; ring_nf
      rw [heq]; nlinarith [Real.rpow_pos_of_pos two_pos (2 * ((m i : ℝ) - ((j i).toNat : ℝ)))]
    exact (Complex.abs_re_le_norm _).trans (hnorm.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by positivity))
        (peetreMax_nonneg m hg_cont x)))

/-- Inner $\ell^p$ Faber–Schauder sequence bound at level `j` for any trigonometric polynomial
supported in `mixedFreqBox m`, valid across the full quasi-Banach range `1 / 2 < p ≤ ⊤`. -/
theorem exists_faberSeqInnerENorm_trigPoly_le {d : ℕ} {p : ℝ≥0∞}
    (hp : (1 / 2 : ℝ≥0∞) < p) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (j : Fin d → ℤ), (∀ i, -1 ≤ j i) →
      ∀ (m : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ),
        FaberSchauder.faberSeqInnerENorm p
          (fun j' k ↦ FaberSchauder.faberCoeff j' k
            (fun x ↦ (∑ n ∈ mixedFreqBox m, c n * mFourier n x).re)) j ≤
          ENNReal.ofReal (C₁ *
            (∏ i : Fin d,
              (if 0 ≤ j i ∧ m i ≤ (j i).toNat then
                  (2 : ℝ) ^ (2 * ((m i : ℝ) - ((j i).toNat : ℝ))) else 1) *
                (2 : ℝ) ^ ((if p = ⊤ then 0 else 1 / p.toReal) *
                  ((max (j i).toNat (m i) : ℕ) : ℝ)))) *
            eLpNorm (fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u) p volume := by
  obtain ⟨K, hK1, hcell⟩ := exists_trigPoly_cell_stencil_bound
  obtain ⟨Cp, hCp, hPeetre⟩ := eLpNorm_peetreMax_le (d := d) hp
  obtain ⟨Cb, hCb, hBernTop⟩ := norm_trigPoly_le_eLpNorm_of_half_lt (d := d) (p := ⊤) (by norm_num)
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set C₁ : ℝ := (6 * K) ^ d * ((6 : ℝ) ^ d) ^ α * max Cp Cb
  refine ⟨C₁, by positivity, fun j hj m c ↦ ?_⟩
  obtain ⟨Hset, b, hH_ne, hH_card, hb_nn, hd_le, hb_cell⟩ := hcell j hj m c
  set g : UnitAddTorus (Fin d) → ℂ := fun u ↦ ∑ n ∈ mixedFreqBox m, c n * mFourier n u
  have hg_cont : Continuous g := by fun_prop
  set PL : ℝ := ∏ i : Fin d,
    if 0 ≤ j i ∧ m i ≤ (j i).toNat then
      (2 : ℝ) ^ (2 * ((m i : ℝ) - ((j i).toNat : ℝ))) else 1
  have hPL_pos : 0 < PL := Finset.prod_pos fun _ _ ↦ by split_ifs <;> positivity
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [FaberSchauder.faberSeqInnerENorm_def, α, ↓reduceIte, zero_mul, Real.rpow_zero,
      mul_one]
    have hg_fin : eLpNorm g ⊤ volume ≠ ⊤ :=
      (memLp_top_of_bound hg_cont.aestronglyMeasurable ‖(⟨g, hg_cont⟩ : C(UnitAddTorus (Fin d), ℂ))‖
        (Eventually.of_forall fun y ↦
          (⟨g, hg_cont⟩ : C(UnitAddTorus (Fin d), ℂ)).norm_coe_le_norm y)).eLpNorm_ne_top
    rw [← ENNReal.ofReal_toReal hg_fin, ← ENNReal.ofReal_mul (by positivity)]
    refine iSup₂_le fun k _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hbs (s : Fin d → ℕ) : b s k ≤ K ^ d * PL * (Cb * (eLpNorm g ⊤ volume).toReal) := by
      let x₀ : UnitAddTorus (Fin d) := fun i ↦ blockCenter1D (j i) (m i) (k i) (s i)
      have hP_x₀ : peetreMax m g x₀ ≤ Cb * (eLpNorm g ⊤ volume).toReal := by
        rw [peetreMax_def]; refine ciSup_le fun y ↦ (div_le_self (norm_nonneg _) ?_).trans
          (by simpa using hBernTop m c y)
        simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
          (f := fun _ ↦ (1 : ℝ)) (g := fun i ↦ (1 + (2 : ℝ) ^ (m i) * ‖x₀ i - y i‖) ^ 2)
          (fun _ _ ↦ zero_le_one) fun i _ ↦ by
            nlinarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) (m i))
              (norm_nonneg (x₀ i - y i))]
      exact (hb_cell s k x₀ fun i _ ↦
        Metric.mem_closedBall_self (by rw [blockRadius1D_def]; positivity)).trans
          (mul_le_mul_of_nonneg_left hP_x₀ (by positivity))
    have hC_ge : (6 * K) ^ d * Cb ≤ C₁ := by
      simp only [C₁, α, ↓reduceIte, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (le_max_right Cp Cb) (by positivity)
    calc |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)|
        ≤ (2 : ℝ) ^ d * ∑ s ∈ Hset, b s k := hd_le k
      _ ≤ (2 : ℝ) ^ d * ∑ _s ∈ Hset, K ^ d * PL * (Cb * (eLpNorm g ⊤ volume).toReal) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hbs s) (by positivity)
      _ ≤ (2 : ℝ) ^ d * ((3 : ℝ) ^ d * (K ^ d * PL * (Cb * (eLpNorm g ⊤ volume).toReal))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hH_card) (by positivity)) (by positivity)
      _ = ((6 * K) ^ d * Cb) * PL * (eLpNorm g ⊤ volume).toReal := by
          rw [← mul_assoc ((2 : ℝ) ^ d), ← mul_pow, show (2 : ℝ) * 3 = 6 by norm_num,
            mul_pow (6 : ℝ) K d]; ring
      _ ≤ C₁ * PL * (eLpNorm g ⊤ volume).toReal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hPL_pos.le)
            ENNReal.toReal_nonneg
  · have hp0 : p ≠ 0 := ne_of_gt (lt_trans (by norm_num) hp)
    set pR : ℝ := p.toReal
    have hpR_pos : 0 < pR := ENNReal.toReal_pos hp0 hp_top
    have hα_eq : α = 1 / pR := by simp [α, hp_top, pR]
    simp only [FaberSchauder.faberSeqInnerENorm_def, hp_top, ↓reduceIte]
    have hM_cont : Continuous (peetreMax m g) := continuous_peetreMax m hg_cont
    have hMp_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦ (peetreMax m g x) ^ pR) :=
      hM_cont.rpow_const fun _ ↦ Or.inr hpR_pos.le
    set vE : ℝ := (1 / 2 : ℝ) ^ d * ∏ i : Fin d, ((2 : ℝ) ^ max (j i).toNat (m i))⁻¹
    have hvE_pos : 0 < vE := by positivity
    have hs_sum (s : Fin d → ℕ) :
        ∑ k ∈ FaberSchauder.dyadicIndices j, (b s k) ^ pR ≤
          vE⁻¹ * ((K ^ d * PL) ^ pR * ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR) := by
      let E (k : Fin d → ℕ) : Set (UnitAddTorus (Fin d)) :=
        Set.univ.pi fun i : Fin d ↦ blockCell1D (j i) (m i) (k i) (s i)
      have hE_meas (k : Fin d → ℕ) : MeasurableSet (E k) :=
        MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_closedBall.measurableSet
      have hk_int (k : Fin d → ℕ) :
          vE * (b s k) ^ pR ≤ (K ^ d * PL) ^ pR * ∫ x in E k, (peetreMax m g x) ^ pR := by
        have hvol := volume_pi_blockCell j m k s
        have hmono := setIntegral_mono_on (μ := volume) (s := E k)
          (f := fun _ ↦ (b s k) ^ pR)
          (g := fun x ↦ (K ^ d * PL) ^ pR * (peetreMax m g x) ^ pR)
          (integrableOn_const (hs := by rw [hvol]; exact ENNReal.ofReal_ne_top))
          ((cont_int hMp_cont).const_mul _).integrableOn (hE_meas k) fun x hx ↦ by
            rw [← Real.mul_rpow (by positivity) (peetreMax_nonneg m hg_cont x)]
            exact Real.rpow_le_rpow (hb_nn s k) (hb_cell s k x hx) hpR_pos.le
        rwa [setIntegral_const, smul_eq_mul, Measure.real, hvol,
          ENNReal.toReal_ofReal hvE_pos.le, integral_const_mul] at hmono
      refine (le_inv_mul_iff₀ hvE_pos).mpr ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ hk_int k).trans ?_
      rw [← Finset.mul_sum, ← integral_biUnion_finset (FaberSchauder.dyadicIndices j)
        (fun k _ ↦ hE_meas k) (pairwiseDisjoint_blockCell j m s)
        (fun _ _ ↦ (cont_int hMp_cont).integrableOn)]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (cont_int hMp_cont)
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _))
        (by positivity)
    have hd_rpow (k : Fin d → ℕ) :
        |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)| ^ pR ≤
          ((6 : ℝ) ^ d) ^ pR * ∑ s ∈ Hset, (b s k) ^ pR := by
      obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := Finset.exists_max_image Hset (fun s ↦ b s k) hH_ne
      have hsum_s : (2 : ℝ) ^ d * ∑ s ∈ Hset, b s k ≤ (6 : ℝ) ^ d * b s₀ k := by
        calc (2 : ℝ) ^ d * ∑ s ∈ Hset, b s k
            ≤ (2 : ℝ) ^ d * ∑ _s ∈ Hset, b s₀ k :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ hs₀_max s hs) (by positivity)
          _ = (2 : ℝ) ^ d * (Hset.card : ℝ) * b s₀ k := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 : ℝ) ^ d * (3 : ℝ) ^ d * b s₀ k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hH_card)
                (by positivity)) (hb_nn s₀ k)
          _ = (6 : ℝ) ^ d * b s₀ k := by rw [← mul_pow]; norm_num
      calc |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)| ^ pR
          ≤ ((6 : ℝ) ^ d * b s₀ k) ^ pR :=
            Real.rpow_le_rpow (abs_nonneg _) ((hd_le k).trans hsum_s) hpR_pos.le
        _ = ((6 : ℝ) ^ d) ^ pR * (b s₀ k) ^ pR := Real.mul_rpow (by positivity) (hb_nn s₀ k)
        _ ≤ ((6 : ℝ) ^ d) ^ pR * ∑ s ∈ Hset, (b s k) ^ pR :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun s _ ↦ Real.rpow_nonneg (hb_nn s k) _) hs₀_mem)
              (by positivity)
    have htot_sum :
        ∑ k ∈ FaberSchauder.dyadicIndices j,
          |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)| ^ pR ≤
          ((6 * K) ^ d * PL) ^ pR * ((6 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ max (j i).toNat (m i)) *
            ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR := by
      have hvE_inv : vE⁻¹ = (2 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ max (j i).toNat (m i) := by
        dsimp only [vE]; rw [mul_inv, ← inv_pow, inv_div, div_one, Finset.prod_inv_distrib]
        simp_rw [inv_inv]
      calc ∑ k ∈ FaberSchauder.dyadicIndices j,
              |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)| ^ pR
          ≤ ∑ k ∈ FaberSchauder.dyadicIndices j, ((6 : ℝ) ^ d) ^ pR * ∑ s ∈ Hset, (b s k) ^ pR :=
            Finset.sum_le_sum fun k _ ↦ hd_rpow k
        _ = ((6 : ℝ) ^ d) ^ pR * ∑ s ∈ Hset, ∑ k ∈ FaberSchauder.dyadicIndices j, (b s k) ^ pR := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((6 : ℝ) ^ d) ^ pR * ∑ _s ∈ Hset,
              vE⁻¹ * ((K ^ d * PL) ^ pR * ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hs_sum s) (by positivity)
        _ ≤ ((6 : ℝ) ^ d) ^ pR * ((3 : ℝ) ^ d * (vE⁻¹ *
              ((K ^ d * PL) ^ pR * ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hH_card)
              (mul_nonneg (by positivity) (mul_nonneg (by positivity)
                (integral_nonneg fun x ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _))))
              (by positivity)
        _ = ((6 * K) ^ d * PL) ^ pR *
              ((6 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ max (j i).toNat (m i)) *
              ∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR := by
            rw [hvE_inv, ← mul_assoc ((3 : ℝ) ^ d), ← mul_assoc ((3 : ℝ) ^ d),
              ← mul_pow (3 : ℝ) 2 d, show (3 : ℝ) * 2 = 6 by norm_num, mul_pow (6 : ℝ) K d,
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
            ring
    have hM_enn : (ENNReal.ofReal (∫ x : UnitAddTorus (Fin d), (peetreMax m g x) ^ pR)) ^
        (1 / pR) = eLpNorm (peetreMax m g) p volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hM_cont.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal (cont_int hMp_cont)
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg (peetreMax_nonneg m hg_cont x) _)]
      congr 1; exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (peetreMax_nonneg m hg_cont x),
          ENNReal.ofReal_rpow_of_nonneg (peetreMax_nonneg m hg_cont x) hpR_pos.le]
    have hsum_enn :
        ∑ k ∈ FaberSchauder.dyadicIndices j,
          (ENNReal.ofReal |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)|) ^ pR =
          ENNReal.ofReal (∑ k ∈ FaberSchauder.dyadicIndices j,
            |FaberSchauder.faberCoeff j k (fun x ↦ (g x).re)| ^ pR) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpR_pos.le
    rw [hsum_enn]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htot_sum)
      (one_div_pos.mpr hpR_pos).le).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpR_pos).le,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpR_pos).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hpR_pos).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hpR_pos).le,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hpR_pos.ne', Real.rpow_one, hM_enn]
    refine (mul_le_mul_right (hPeetre m c) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [← hα_eq, Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity),
      prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ by positivity), Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ ↦ (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm] :
        ((2 : ℝ) ^ max (j i).toNat (m i)) ^ α =
          (2 : ℝ) ^ (α * ((max (j i).toNat (m i) : ℕ) : ℝ)))]
    exact (mul_le_mul_of_nonneg_left (le_max_left Cp Cb) (by positivity)).trans_eq
      (by dsimp only [C₁]; ring)

/-- Weighted per-block transfer inequality bounding `faberSeqWeight * faberSeqInnerENorm` of the
real part of `mixedDyadicBlock φ m f` at Faber level `j` by the tensorized transfer kernel
`∏ i, faberKernel1D r α (j i) (m i)` times `mixedBesovBlockTerm φ r p f m`. -/
theorem exists_faberSeqWeight_mul_inner_mixedDyadicBlock_le {d : ℕ} (φ : ℕ → ℝ → ℝ)
    (r : ℝ) {p : ℝ≥0∞} (hp : (1 / 2 : ℝ≥0∞) < p) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (f : UnitAddTorus (Fin d) → ℝ)
      (j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i}) (m : Fin d → ℕ),
      FaberSchauder.faberSeqWeight d r p j.1 *
        FaberSchauder.faberSeqInnerENorm p
          (fun j' k ↦ FaberSchauder.faberCoeff j' k
            (fun x ↦ (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) x).re)) j.1 ≤
        ENNReal.ofReal
          (C₁ * ∏ i : Fin d,
            faberKernel1D r (if p = ⊤ then 0 else 1 / p.toReal) (j.1 i) (m i)) *
          mixedBesovBlockTerm φ r p f m := by
  obtain ⟨C₁, hC₁, hinner⟩ := exists_faberSeqInnerENorm_trigPoly_le (d := d) hp
  refine ⟨C₁, hC₁, fun f j m ↦ ?_⟩
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  have h1 := hinner j.1 j.2 m (fun n ↦ mFourierCoeff (fun z ↦ (f z : ℂ)) n *
    ∏ i : Fin d, (φ (m i) (n i : ℝ) : ℂ))
  have hg_eq : (fun u : UnitAddTorus (Fin d) ↦ ∑ n ∈ mixedFreqBox m,
      (mFourierCoeff (fun z ↦ (f z : ℂ)) n * ∏ i : Fin d, (φ (m i) (n i : ℝ) : ℂ)) *
        mFourier n u) = mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) :=
    (mixedDyadicBlock_def φ m (fun z ↦ (f z : ℂ))).symm
  have hg_re : (fun x : UnitAddTorus (Fin d) ↦ (∑ n ∈ mixedFreqBox m,
      (mFourierCoeff (fun z ↦ (f z : ℂ)) n * ∏ i : Fin d, (φ (m i) (n i : ℝ) : ℂ)) *
        mFourier n x).re) = fun x ↦ (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) x).re :=
    funext fun x ↦ congrArg Complex.re (congrFun hg_eq x)
  rw [hg_re, hg_eq] at h1
  refine (mul_le_mul_right h1 (FaberSchauder.faberSeqWeight d r p j.1)).trans_eq ?_
  rw [FaberSchauder.faberSeqWeight_def, mixedBesovBlockTerm_def,
    show (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) = α from rfl]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg hC₁.le
      (Finset.prod_nonneg fun _ _ ↦ (faberKernel1D_pos _ _ _ _).le))]
  congr 1; congr 1
  have hw_prod : (2 : ℝ) ^ ((∑ i : Fin d, ((j.1 i).natAbs : ℝ)) * (r - α)) =
      ∏ i : Fin d, (2 : ℝ) ^ (((j.1 i).natAbs : ℝ) * (r - α)) := by
    rw [Finset.sum_mul, Real.rpow_sum_of_pos two_pos]
  have hm_prod : (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r) =
      ∏ i : Fin d, (2 : ℝ) ^ ((m i : ℝ) * r) := by
    rw [Finset.sum_mul, Real.rpow_sum_of_pos two_pos]
  rw [hw_prod, hm_prod, mul_assoc, mul_left_comm _ C₁, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun i _ ↦ faberKernel1D_mul_rpow_eq (j.2 i) (m i),
    Finset.prod_mul_distrib]

end PaperLib.UnitAddTorus
