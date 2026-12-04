/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.SpacetimeSobolev

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity

/-!
# Spatial Whole-Space Sobolev Bilinear Product Algebra

This module establishes the 3D spatial Sobolev bilinear product algebra on
`TauCeti.Wkp (volume : Measure E3) ⊤ 2`:

1. **Higher-Derivative Sup Estimates (`wkp_smooth_norm_iteratedFDeriv_le`)**:
   via Morrey's embedding `TauCeti.Wkp.toZeroAtInfty` (`H²(ℝ³) ↪ C₀(ℝ³)`) and testing against
   fixed multilinear evaluation maps, every smooth representative `f ∈ C^∞(ℝ³)` of
   `u : Wkp volume ⊤ 2 m` satisfies pointwise bounds `‖D^a f(x)‖ ≤ C_sob * ‖u‖` for `a + 2 ≤ m`.
2. **Continuous Bilinear Product (`wkpMul`)**:
   whenever `k ≤ m₀`, `k ≤ m₁`, and `k + 3 ≤ m₀ + m₁`, every pair of derivative indices in the
   Leibniz expansion satisfies `i + 2 ≤ m₀ ∨ (n - i) + 2 ≤ m₁`, yielding a continuous bilinear map
   `wkpMul : Wkp volume ⊤ 2 m₀ →L[ℝ] Wkp volume ⊤ 2 m₁ →L[ℝ] Wkp volume ⊤ 2 k` preserving
   almost-everywhere pointwise values, `Wkp.lowerOrderIter`, and vanishing on exterior open sets
   `extComplOpens ⊤ (isClosed_closedBall (x := 0) (ε := R))`.

## Main declarations

* `HyperbolicWave.wkp_smooth_norm_iteratedFDeriv_le`
* `HyperbolicWave.wkpMulBound`
* `HyperbolicWave.wkpMul`
* `HyperbolicWave.norm_wkpMul_le`
* `HyperbolicWave.value_wkpMul_ae`
* `HyperbolicWave.lowerOrderIter_wkpMul_left`
* `HyperbolicWave.lowerOrderIter_wkpMul_right`
* `HyperbolicWave.restrictL_extCompl_wkpMul_left`
* `HyperbolicWave.restrictL_extCompl_wkpMul_right`

## Source correspondence

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), §6.3.
* M. E. Taylor, *Partial Differential Equations III* (Springer, 2011), Ch. 13, Prop. 3.7.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma wkp_value_sub {m : ℕ} (u v : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) :
    TauCeti.Wkp.value m (u - v) = TauCeti.Wkp.value m u - TauCeti.Wkp.value m v := by
  rw [← TauCeti.Wkp.valueL_apply m (u - v), map_sub, TauCeti.Wkp.valueL_apply,
    TauCeti.Wkp.valueL_apply]

/-! ### 1. Sup bounds on lower derivatives and smooth-representative `Wkp` products -/

private noncomputable def evalMultilinearL {a : ℕ} (v : Fin a → E3) :
    (E3 [×a]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i : Fin a, ‖v i‖)
    fun T ↦ (T.le_opNorm v).trans_eq (mul_comm _ _)

private lemma norm_evalMultilinearL_le {a : ℕ} (v : Fin a → E3) :
    ‖evalMultilinearL v‖ ≤ ∏ i : Fin a, ‖v i‖ :=
  LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _

/-- Pointwise `C^a` bound from `W^{m,2}(ℝ³)` when `a + 2 ≤ m`. -/
theorem wkp_smooth_norm_iteratedFDeriv_le {m a : ℕ} (ham : a + 2 ≤ m)
    (u : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hu : (TauCeti.Wkp.value m u : E3 → ℝ) =ᵐ[volume] f) (x : E3) :
    ‖iteratedFDeriv ℝ a f x‖ ≤
      3 * ‖TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2)
        TauCeti.SpacetimeSobolev.finrank_E3_lt_four‖ * ‖u‖ := by
  let emb := TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2)
    TauCeti.SpacetimeSobolev.finrank_E3_lt_four
  have hC0 : 0 ≤ ‖emb‖ := norm_nonneg emb
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  let c : ℝ := ∏ j : Fin a, ‖v j‖
  have hc : 0 ≤ c := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  let g : E3 → ℝ := (evalMultilinearL v) ∘ (iteratedFDeriv ℝ a f)
  have hf_iter : ContDiff ℝ ∞ (iteratedFDeriv ℝ a f) :=
    hf.iteratedFDeriv_right (m := ∞) (i := a) (by simp)
  have hg : ContDiff ℝ ∞ g := (evalMultilinearL v).contDiff.comp hf_iter
  have hu_nu : (TauCeti.Wkp.value m u : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
      ((⊤ : Opens E3) : Set E3)] f := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu
  have hmem_f := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u
    (hf.of_le (by simp)).contDiffOn hu_nu
  have hlp_f := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m u
    (hf.of_le (by simp)).contDiffOn hu_nu
  have hpt : ∀ i ≤ 2, ∀ y : E3,
      ‖iteratedFDeriv ℝ i g y‖ ≤ c * ‖iteratedFDeriv ℝ (i + a) f y‖ := fun i _ y ↦ by
    have h1 := (evalMultilinearL v).norm_iteratedFDeriv_comp_left
      (f := iteratedFDeriv ℝ a f) (x := y) (n := i) hf_iter.contDiffAt (by simp)
    have h2 : ‖evalMultilinearL v‖ * ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ a f) y‖ =
        ‖evalMultilinearL v‖ * ‖iteratedFDeriv ℝ (i + a) f y‖ := by
      rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right (norm_evalMultilinearL_le v) (norm_nonneg _))
  have hmem_g : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i g) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun i hi ↦ by
    have hia : i + a ≤ m := by omega
    have hcont : Continuous (iteratedFDeriv ℝ i g) := hg.continuous_iteratedFDeriv (by simp)
    have hmaj : MemLp (fun y ↦ c * ‖iteratedFDeriv ℝ (i + a) f y‖) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
      (hmem_f (i + a) hia).norm.const_mul c
    refine MemLp.of_le hmaj hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))]
    exact hpt i hi y
  have hlp_g : ∀ i ≤ 2, lpNorm (iteratedFDeriv ℝ i g) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) ≤ c * ‖u‖ := fun i hi ↦ by
    have hia : i + a ≤ m := by omega
    have hcont_ia : Continuous (iteratedFDeriv ℝ (i + a) f) :=
      hf.continuous_iteratedFDeriv (by simp)
    have hmaj : MemLp (fun y ↦ c * ‖iteratedFDeriv ℝ (i + a) f y‖) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
      (hmem_f (i + a) hia).norm.const_mul c
    refine (lpNorm_mono_real hmaj (hpt i hi)).trans ?_
    have hsmul : (fun y ↦ c * ‖iteratedFDeriv ℝ (i + a) f y‖) =
        c • fun y ↦ ‖iteratedFDeriv ℝ (i + a) f y‖ := rfl
    rw [hsmul, lpNorm_const_smul, lpNorm_norm hcont_ia.aestronglyMeasurable,
      Real.nnNorm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hlp_f (i + a) hia) hc
  obtain ⟨w, hw_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
    (Omega := (⊤ : Opens E3)) (p := 2) 2 (hg.of_le (by simp)).contDiffOn hmem_g
  have hw_norm : ‖w‖ ≤ 3 * (c * ‖u‖) := by
    have hsum := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 w
      (hg.of_le (by simp)).contDiffOn hw_ae
    refine hsum.trans ?_
    calc ∑ i ∈ Finset.range 3,
          lpNorm (iteratedFDeriv ℝ i g) 2
            ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))
        ≤ ∑ _ ∈ Finset.range 3, c * ‖u‖ := Finset.sum_le_sum fun i hi ↦
          hlp_g i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = 3 * (c * ‖u‖) := by simp
  have hae_emb : (emb w : E3 → ℝ) =ᵐ[volume] g := by
    refine (TauCeti.Wkp.value_ae_eq_toZeroAtInfty TauCeti.SpacetimeSobolev.finrank_E3_lt_four w
      ).symm.trans ?_
    simpa only [Opens.coe_top, Measure.restrict_univ] using hw_ae
  have heq_all : (emb w : E3 → ℝ) = g :=
    (emb w).continuous.ae_eq_iff_eq volume hg.continuous |>.mp hae_emb
  have hgx : |g x| ≤ ‖emb w‖ := by
    rw [← congrFun heq_all x, ← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (emb w).toBCF x
  calc ‖iteratedFDeriv ℝ a f x v‖
      = |g x| := Real.norm_eq_abs _
    _ ≤ ‖emb w‖ := hgx
    _ ≤ ‖emb‖ * ‖w‖ := emb.le_opNorm w
    _ ≤ ‖emb‖ * (3 * (c * ‖u‖)) := mul_le_mul_of_nonneg_left hw_norm hC0
    _ = 3 * ‖emb‖ * ‖u‖ * ∏ i : Fin a, ‖v i‖ := by dsimp only [c]; ring

/-- Strictly positive spatial Sobolev multiplication constant at target order `k`. -/
def wkpMulBound (k : ℕ) : ℝ :=
  2 ^ (k + 1) * (3 * ‖TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2)
    TauCeti.SpacetimeSobolev.finrank_E3_lt_four‖) + 1

/-- Definitional unfolding of `HyperbolicWave.wkpMulBound`. -/
theorem wkpMulBound_def (k : ℕ) :
    wkpMulBound k =
      2 ^ (k + 1) * (3 * ‖TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2)
        TauCeti.SpacetimeSobolev.finrank_E3_lt_four‖) + 1 := (rfl)

/-- `wkpMulBound k` is strictly positive for every `k : ℕ`. -/
theorem wkpMulBound_pos (k : ℕ) : 0 < wkpMulBound k := by
  rw [wkpMulBound_def]
  positivity

private lemma geom_two_sum_le (k : ℕ) : ∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℝ) ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    linarith

private theorem exists_wkp_mul_of_contDiff {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) {f₀ f₁ : E3 → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (hf₁ : ContDiff ℝ ∞ f₁) (hu₀ : (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) =ᵐ[volume] f₀)
    (hu₁ : (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) =ᵐ[volume] f₁) :
    ∃ w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k,
      ‖w‖ ≤ wkpMulBound k * ‖u₀‖ * ‖u₁‖ ∧
      (TauCeti.Wkp.value k w : E3 → ℝ) =ᵐ[volume] fun x ↦ f₀ x * f₁ x := by
  let C_sob : ℝ := 3 * ‖TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2)
    TauCeti.SpacetimeSobolev.finrank_E3_lt_four‖
  have hCsob : 0 ≤ C_sob := by positivity
  have hu₀_nu : (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
      ((⊤ : Opens E3) : Set E3)] f₀ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu₀
  have hu₁_nu : (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
      ((⊤ : Opens E3) : Set E3)] f₁ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu₁
  have hmem₀ := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m₀ u₀
    (hf₀.of_le (by simp)).contDiffOn hu₀_nu
  have hmem₁ := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m₁ u₁
    (hf₁.of_le (by simp)).contDiffOn hu₁_nu
  have hlp₀ := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m₀ u₀
    (hf₀.of_le (by simp)).contDiffOn hu₀_nu
  have hlp₁ := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m₁ u₁
    (hf₁.of_le (by simp)).contDiffOn hu₁_nu
  let f : E3 → ℝ := fun x ↦ f₀ x * f₁ x
  have hf : ContDiff ℝ ∞ f := hf₀.mul hf₁
  have hterm_bnd : ∀ n ≤ k, ∀ i ≤ n,
      MemLp (fun x ↦ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖) 2
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) ∧
        lpNorm (fun x ↦ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖) 2
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) ≤
          (n.choose i : ℝ) * C_sob * ‖u₀‖ * ‖u₁‖ := by
    intro n hn i hi
    have hsplit : i + 2 ≤ m₀ ∨ (n - i) + 2 ≤ m₁ := by omega
    rcases hsplit with hi₀ | hi₁
    · have hpt_i : ∀ x : E3, ‖(n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖‖ ≤
          ((n.choose i : ℝ) * C_sob * ‖u₀‖) * ‖iteratedFDeriv ℝ (n - i) f₁ x‖ := fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hsup := wkp_smooth_norm_iteratedFDeriv_le hi₀ u₀ hf₀ hu₀ x
        have hh1 : (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ ≤
            (n.choose i : ℝ) * (C_sob * ‖u₀‖) :=
          mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)).trans_eq (by ring)
      have hmaj : MemLp (fun x ↦ ((n.choose i : ℝ) * C_sob * ‖u₀‖) *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖) 2
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
        (hmem₁ (n - i) (by omega)).norm.const_mul ((n.choose i : ℝ) * C_sob * ‖u₀‖)
      have hcont : Continuous (fun x ↦ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖) :=
        ((continuous_const.mul (hf₀.continuous_iteratedFDeriv (by simp)).norm).mul
          (hf₁.continuous_iteratedFDeriv (by simp)).norm)
      refine ⟨MemLp.of_le hmaj hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (hpt_i x).trans (Real.le_norm_self _)), ?_⟩
      refine (lpNorm_mono_real hmaj hpt_i).trans ?_
      have hc : 0 ≤ (n.choose i : ℝ) * C_sob * ‖u₀‖ := by positivity
      have hsmul : (fun x ↦ ((n.choose i : ℝ) * C_sob * ‖u₀‖) * ‖iteratedFDeriv ℝ (n - i) f₁ x‖) =
          ((n.choose i : ℝ) * C_sob * ‖u₀‖) • fun x ↦ ‖iteratedFDeriv ℝ (n - i) f₁ x‖ := rfl
      rw [hsmul, lpNorm_const_smul, lpNorm_norm
        (hf₁.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable,
        Real.nnNorm_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left (hlp₁ (n - i) (by omega)) hc).trans_eq (by ring)
    · have hpt_i : ∀ x : E3, ‖(n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖‖ ≤
          ((n.choose i : ℝ) * C_sob * ‖u₁‖) * ‖iteratedFDeriv ℝ i f₀ x‖ := fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hsup := wkp_smooth_norm_iteratedFDeriv_le hi₁ u₁ hf₁ hu₁ x
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ * ‖iteratedFDeriv ℝ (n - i) f₁ x‖
            ≤ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ * (C_sob * ‖u₁‖) :=
              mul_le_mul_of_nonneg_left hsup (by positivity)
          _ = ((n.choose i : ℝ) * C_sob * ‖u₁‖) * ‖iteratedFDeriv ℝ i f₀ x‖ := by ring
      have hmaj : MemLp (fun x ↦ ((n.choose i : ℝ) * C_sob * ‖u₁‖) *
          ‖iteratedFDeriv ℝ i f₀ x‖) 2
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
        (hmem₀ i (by omega)).norm.const_mul ((n.choose i : ℝ) * C_sob * ‖u₁‖)
      have hcont : Continuous (fun x ↦ (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ *
          ‖iteratedFDeriv ℝ (n - i) f₁ x‖) :=
        ((continuous_const.mul (hf₀.continuous_iteratedFDeriv (by simp)).norm).mul
          (hf₁.continuous_iteratedFDeriv (by simp)).norm)
      refine ⟨MemLp.of_le hmaj hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (hpt_i x).trans (Real.le_norm_self _)), ?_⟩
      refine (lpNorm_mono_real hmaj hpt_i).trans ?_
      have hc : 0 ≤ (n.choose i : ℝ) * C_sob * ‖u₁‖ := by positivity
      have hsmul : (fun x ↦ ((n.choose i : ℝ) * C_sob * ‖u₁‖) * ‖iteratedFDeriv ℝ i f₀ x‖) =
          ((n.choose i : ℝ) * C_sob * ‖u₁‖) • fun x ↦ ‖iteratedFDeriv ℝ i f₀ x‖ := rfl
      rw [hsmul, lpNorm_const_smul, lpNorm_norm
        (hf₀.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable,
        Real.nnNorm_of_nonneg hc]
      exact (mul_le_mul_of_nonneg_left (hlp₀ i (by omega)) hc).trans_eq (by ring)
  have hmem_f : ∀ n ≤ k, MemLp (iteratedFDeriv ℝ n f) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun n hn ↦ by
    let b : ℕ → E3 → ℝ := fun i x ↦
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ * ‖iteratedFDeriv ℝ (n - i) f₁ x‖
    have hbm : ∀ i ∈ Finset.range (n + 1), MemLp (b i) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun i hi ↦
      (hterm_bnd n hn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1
    have hsum_mem := memLp_finsetSum' (Finset.range (n + 1)) hbm
    have hcont : Continuous (iteratedFDeriv ℝ n f) := hf.continuous_iteratedFDeriv (by simp)
    refine MemLp.of_le hsum_mem hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hmul := norm_iteratedFDeriv_mul_le hf₀ hf₁ x (n := n) (by simp)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), b i x :=
      Finset.sum_nonneg fun i _ ↦ by dsimp only [b]; positivity
    simpa only [Finset.sum_apply, Real.norm_of_nonneg hsum_nn] using hmul
  have hlp_f : ∀ n ≤ k, lpNorm (iteratedFDeriv ℝ n f) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) ≤
      (2 : ℝ) ^ n * C_sob * ‖u₀‖ * ‖u₁‖ := fun n hn ↦ by
    let b : ℕ → E3 → ℝ := fun i x ↦
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₀ x‖ * ‖iteratedFDeriv ℝ (n - i) f₁ x‖
    have hbm : ∀ i ∈ Finset.range (n + 1), MemLp (b i) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun i hi ↦
      (hterm_bnd n hn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1
    have hsum_mem := memLp_finsetSum' (Finset.range (n + 1)) hbm
    have hpt : ∀ x : E3, ‖iteratedFDeriv ℝ n f x‖ ≤ (∑ i ∈ Finset.range (n + 1), b i) x :=
      fun x ↦ by
        simpa only [Finset.sum_apply] using norm_iteratedFDeriv_mul_le hf₀ hf₁ x (n := n) (by simp)
    refine (lpNorm_mono_real hsum_mem hpt).trans ?_
    refine (lpNorm_sum_le hbm one_le_two).trans ?_
    calc ∑ i ∈ Finset.range (n + 1),
          lpNorm (b i) 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_sob * ‖u₀‖ * ‖u₁‖ :=
          Finset.sum_le_sum fun i hi ↦
            (hterm_bnd n hn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (C_sob * ‖u₀‖ * ‖u₁‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (2 : ℝ) ^ n * C_sob * ‖u₀‖ * ‖u₁‖ := by
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  obtain ⟨w, hw_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
    (Omega := (⊤ : Opens E3)) (p := 2) k (hf.of_le (by simp)).contDiffOn hmem_f
  refine ⟨w, ?_, by simpa only [Opens.coe_top, Measure.restrict_univ] using hw_ae⟩
  have hsum_le := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k w
    (hf.of_le (by simp)).contDiffOn hw_ae
  have h1 : (2 : ℝ) ^ (k + 1) * C_sob ≤ wkpMulBound k := by rw [wkpMulBound_def]; linarith
  calc ‖w‖
      ≤ ∑ n ∈ Finset.range (k + 1),
          lpNorm (iteratedFDeriv ℝ n f) 2
            ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := hsum_le
    _ ≤ ∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n * C_sob * ‖u₀‖ * ‖u₁‖ :=
        Finset.sum_le_sum fun n hn ↦ hlp_f n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    _ = (∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n) * (C_sob * ‖u₀‖ * ‖u₁‖) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ (2 : ℝ) ^ (k + 1) * (C_sob * ‖u₀‖ * ‖u₁‖) :=
        mul_le_mul_of_nonneg_right (geom_two_sum_le k) (by positivity)
    _ = ((2 : ℝ) ^ (k + 1) * C_sob) * (‖u₀‖ * ‖u₁‖) := by ring
    _ ≤ wkpMulBound k * (‖u₀‖ * ‖u₁‖) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg u₀) (norm_nonneg u₁))
    _ = wkpMulBound k * ‖u₀‖ * ‖u₁‖ := by ring

/-! ### 2. General `Wkp` bilinear multiplication via smooth density -/

private theorem exists_wkpMul_aux {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (hm₀ : 2 ≤ m₀)
    (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    ∃ w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k,
      ‖w‖ ≤ wkpMulBound k * ‖u₀‖ * ‖u₁‖ ∧
      (TauCeti.Wkp.value k w : E3 → ℝ) =ᵐ[volume]
        fun x ↦ (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) x *
          (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x := by
  obtain ⟨v₀, f₀, hf₀, hv₀_ae, hv₀_tend⟩ :=
    TauCeti.Wkp.exists_contDiff_approximation (mu := volume) (p := 2) (by norm_num) m₀ u₀
  obtain ⟨v₁, f₁, hf₁, hv₁_ae, hv₁_tend⟩ :=
    TauCeti.Wkp.exists_contDiff_approximation (mu := volume) (p := 2) (by norm_num) m₁ u₁
  have hv₀_ae' : ∀ n, (TauCeti.Wkp.value m₀ (v₀ n) : E3 → ℝ) =ᵐ[volume] f₀ n := fun n ↦ by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hv₀_ae n
  have hv₁_ae' : ∀ n, (TauCeti.Wkp.value m₁ (v₁ n) : E3 → ℝ) =ᵐ[volume] f₁ n := fun n ↦ by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hv₁_ae n
  have hstep : ∀ n : ℕ, ∃ w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k,
      ‖w‖ ≤ wkpMulBound k * ‖v₀ n‖ * ‖v₁ n‖ ∧
      (TauCeti.Wkp.value k w : E3 → ℝ) =ᵐ[volume] fun x ↦ f₀ n x * f₁ n x := fun n ↦
    exists_wkp_mul_of_contDiff hk₀ hk₁ hsum (v₀ n) (v₁ n) (hf₀ n) (hf₁ n)
      (hv₀_ae' n) (hv₁_ae' n)
  let w : ℕ → TauCeti.Wkp (volume : Measure E3) ⊤ 2 k := fun n ↦ (hstep n).choose
  have hw_bnd : ∀ n, ‖w n‖ ≤ wkpMulBound k * ‖v₀ n‖ * ‖v₁ n‖ := fun n ↦ (hstep n).choose_spec.1
  have hw_ae : ∀ n, (TauCeti.Wkp.value k (w n) : E3 → ℝ) =ᵐ[volume] fun x ↦ f₀ n x * f₁ n x :=
    fun n ↦ (hstep n).choose_spec.2
  have hdiff_le : ∀ m n : ℕ, ‖w m - w n‖ ≤
      wkpMulBound k * ‖v₀ m - v₀ n‖ * ‖v₁ m‖ + wkpMulBound k * ‖v₀ n‖ * ‖v₁ m - v₁ n‖ := by
    intro m n
    have hae_d0 : (TauCeti.Wkp.value m₀ (v₀ m - v₀ n) : E3 → ℝ) =ᵐ[volume] f₀ m - f₀ n := by
      rw [wkp_value_sub]
      have hcoe := Lp.coeFn_sub (TauCeti.Wkp.value m₀ (v₀ m)) (TauCeti.Wkp.value m₀ (v₀ n))
      simp only [Opens.coe_top, Measure.restrict_univ] at hcoe
      filter_upwards [hcoe, hv₀_ae' m, hv₀_ae' n] with x hx hxm hxn
      rw [hx, Pi.sub_apply, hxm, hxn]; rfl
    have hae_d1 : (TauCeti.Wkp.value m₁ (v₁ m - v₁ n) : E3 → ℝ) =ᵐ[volume] f₁ m - f₁ n := by
      rw [wkp_value_sub]
      have hcoe := Lp.coeFn_sub (TauCeti.Wkp.value m₁ (v₁ m)) (TauCeti.Wkp.value m₁ (v₁ n))
      simp only [Opens.coe_top, Measure.restrict_univ] at hcoe
      filter_upwards [hcoe, hv₁_ae' m, hv₁_ae' n] with x hx hxm hxn
      rw [hx, Pi.sub_apply, hxm, hxn]; rfl
    obtain ⟨w_a, hwa_n, hwa_ae⟩ := exists_wkp_mul_of_contDiff hk₀ hk₁ hsum (v₀ m - v₀ n) (v₁ m)
      ((hf₀ m).sub (hf₀ n)) (hf₁ m) hae_d0 (hv₁_ae' m)
    obtain ⟨w_b, hwb_n, hwb_ae⟩ := exists_wkp_mul_of_contDiff hk₀ hk₁ hsum (v₀ n) (v₁ m - v₁ n)
      (hf₀ n) ((hf₁ m).sub (hf₁ n)) (hv₀_ae' n) hae_d1
    have hweq : w m - w n = w_a + w_b := by
      refine TauCeti.Wkp.ext k (Lp.ext ?_)
      rw [wkp_value_sub, TauCeti.Wkp.value_add]
      have h1 := Lp.coeFn_sub (TauCeti.Wkp.value k (w m)) (TauCeti.Wkp.value k (w n))
      have h2 := Lp.coeFn_add (TauCeti.Wkp.value k w_a) (TauCeti.Wkp.value k w_b)
      simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2 ⊢
      filter_upwards [h1, h2, hw_ae m, hw_ae n, hwa_ae, hwb_ae] with x hx1 hx2 hm hn ha hb
      rw [hx1, hx2, Pi.sub_apply, Pi.add_apply, hm, hn, ha, hb]
      ring
    rw [hweq]
    exact (norm_add_le w_a w_b).trans (add_le_add hwa_n hwb_n)
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc₀ := Metric.cauchySeq_iff.mp hv₀_tend.cauchySeq
    have hc₁ := Metric.cauchySeq_iff.mp hv₁_tend.cauchySeq
    obtain ⟨B₀', hB₀'⟩ := hv₀_tend.cauchySeq.isBounded_range.exists_norm_le
    obtain ⟨B₁', hB₁'⟩ := hv₁_tend.cauchySeq.isBounded_range.exists_norm_le
    let B₀ : ℝ := max B₀' 1
    let B₁ : ℝ := max B₁' 1
    have hB₀ : 0 < B₀ := by positivity
    have hB₁ : 0 < B₁ := by positivity
    have hvn₀ : ∀ n, ‖v₀ n‖ ≤ B₀ := fun n ↦ (hB₀' _ ⟨n, rfl⟩).trans (le_max_left _ _)
    have hvn₁ : ∀ n, ‖v₁ n‖ ≤ B₁ := fun n ↦ (hB₁' _ ⟨n, rfl⟩).trans (le_max_left _ _)
    have hK := wkpMulBound_pos k
    let δ₀ : ℝ := ε / (2 * (wkpMulBound k * B₁ + 1))
    let δ₁ : ℝ := ε / (2 * (wkpMulBound k * B₀ + 1))
    obtain ⟨N₀, hN₀⟩ := hc₀ δ₀ (by positivity)
    obtain ⟨N₁, hN₁⟩ := hc₁ δ₁ (by positivity)
    refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
    have hd0 : ‖v₀ m - v₀ n‖ < δ₀ := by
      rw [← dist_eq_norm]
      exact hN₀ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have hd1 : ‖v₁ m - v₁ n‖ < δ₁ := by
      rw [← dist_eq_norm]
      exact hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    have ht1 : wkpMulBound k * ‖v₀ m - v₀ n‖ * ‖v₁ m‖ < ε / 2 := by
      have h1 : wkpMulBound k * ‖v₀ m - v₀ n‖ * ‖v₁ m‖ ≤
          wkpMulBound k * B₁ * ‖v₀ m - v₀ n‖ := by
        calc wkpMulBound k * ‖v₀ m - v₀ n‖ * ‖v₁ m‖
            = wkpMulBound k * ‖v₁ m‖ * ‖v₀ m - v₀ n‖ := by ring
          _ ≤ wkpMulBound k * B₁ * ‖v₀ m - v₀ n‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvn₁ m) hK.le)
                (norm_nonneg _)
      have h2 : wkpMulBound k * B₁ * ‖v₀ m - v₀ n‖ < (wkpMulBound k * B₁ + 1) * δ₀ :=
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hd0 (by positivity))
      have h3 : (wkpMulBound k * B₁ + 1) * δ₀ = ε / 2 := by dsimp only [δ₀]; field_simp
      exact (h1.trans_lt h2).trans_eq h3
    have ht2 : wkpMulBound k * ‖v₀ n‖ * ‖v₁ m - v₁ n‖ < ε / 2 := by
      have h1 : wkpMulBound k * ‖v₀ n‖ * ‖v₁ m - v₁ n‖ ≤
          wkpMulBound k * B₀ * ‖v₁ m - v₁ n‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvn₀ n) hK.le) (norm_nonneg _)
      have h2 : wkpMulBound k * B₀ * ‖v₁ m - v₁ n‖ < (wkpMulBound k * B₀ + 1) * δ₁ :=
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hd1 (by positivity))
      have h3 : (wkpMulBound k * B₀ + 1) * δ₁ = ε / 2 := by dsimp only [δ₁]; field_simp
      exact (h1.trans_lt h2).trans_eq h3
    rw [dist_eq_norm]
    exact (hdiff_le m n).trans_lt ((add_lt_add ht1 ht2).trans_eq (add_halves ε))
  obtain ⟨wlim, hw_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hnorm_lim : ‖wlim‖ ≤ wkpMulBound k * ‖u₀‖ * ‖u₁‖ :=
    le_of_tendsto_of_tendsto hw_tend.norm
      ((tendsto_const_nhds.mul hv₀_tend.norm).mul hv₁_tend.norm)
      (Eventually.of_forall hw_bnd)
  let emb := TauCeti.Wkp.toZeroAtInfty (E := E3) (k := 2)
    TauCeti.SpacetimeSobolev.finrank_E3_lt_four
  let g₀ : ZeroAtInftyContinuousMap E3 ℝ := emb (TauCeti.Wkp.lowerOrderIter hm₀ u₀)
  let g₀n : ℕ → ZeroAtInftyContinuousMap E3 ℝ :=
    fun n ↦ emb (TauCeti.Wkp.lowerOrderIter hm₀ (v₀ n))
  have hg₀_tend : Tendsto g₀n atTop (𝓝 g₀) := by
    have h1 : Tendsto (fun n ↦ TauCeti.Wkp.lowerOrderIter hm₀ (v₀ n)) atTop
        (𝓝 (TauCeti.Wkp.lowerOrderIter hm₀ u₀)) := by
      have hL := ((TauCeti.Wkp.lowerOrderIterL 2 hm₀).continuous.tendsto u₀).comp hv₀_tend
      have h2 : (fun n ↦ TauCeti.Wkp.lowerOrderIterL 2 hm₀ (v₀ n)) =
          fun n ↦ TauCeti.Wkp.lowerOrderIter hm₀ (v₀ n) :=
        funext fun n ↦ TauCeti.Wkp.lowerOrderIterL_apply hm₀ (v₀ n)
      dsimp only [Function.comp_def] at hL
      rw [h2, TauCeti.Wkp.lowerOrderIterL_apply] at hL
      exact hL
    exact (emb.continuous.tendsto _).comp h1
  have hf₀_eq : ∀ n x, f₀ n x = g₀n n x := fun n x ↦ by
    have hae : ((g₀n n).toContinuousMap : E3 → ℝ) =ᵐ[volume] f₀ n := by
      refine (TauCeti.Wkp.value_ae_eq_toZeroAtInfty TauCeti.SpacetimeSobolev.finrank_E3_lt_four
        (TauCeti.Wkp.lowerOrderIter hm₀ (v₀ n))).symm.trans ?_
      rw [TauCeti.Wkp.value_lowerOrderIter hm₀ (v₀ n)]
      exact hv₀_ae' n
    exact (congrFun (((g₀n n).continuous.ae_eq_iff_eq volume (hf₀ n).continuous).mp hae) x).symm
  have hG_mem : MemLp (fun x ↦ g₀ x * (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x) 2
      ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := by
    have hinf : MemLp (fun x ↦ g₀ x) ∞
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
      memLp_top_of_bound g₀.continuous.aestronglyMeasurable ‖g₀‖ (Eventually.of_forall fun x ↦ by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm g₀.toBCF x)
    exact hinf.mul (Lp.memLp (TauCeti.Wkp.value m₁ u₁))
  let Glim : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := hG_mem.toLp _
  have hval_tend1 : Tendsto (fun n ↦ TauCeti.Wkp.value k (w n)) atTop
      (𝓝 (TauCeti.Wkp.value k wlim)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL k).continuous.tendsto wlim).comp hw_tend
  have hval_tend2 : Tendsto (fun n ↦ TauCeti.Wkp.value k (w n)) atTop (𝓝 Glim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ha_mem : ∀ n : ℕ, MemLp (fun x ↦ (g₀n n x - g₀ x) *
        (TauCeti.Wkp.value m₁ (v₁ n) : E3 → ℝ) x) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun n ↦ by
      have hinf : MemLp (fun x ↦ g₀n n x - g₀ x) ∞
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
        memLp_top_of_bound ((g₀n n).continuous.sub g₀.continuous).aestronglyMeasurable
          ‖g₀n n - g₀‖ (Eventually.of_forall fun x ↦ by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact BoundedContinuousFunction.norm_coe_le_norm (g₀n n - g₀).toBCF x)
      exact hinf.mul (Lp.memLp (TauCeti.Wkp.value m₁ (v₁ n)))
    have hb_mem : ∀ n : ℕ, MemLp (fun x ↦ g₀ x *
        (TauCeti.Wkp.value m₁ (v₁ n) - TauCeti.Wkp.value m₁ u₁ :
          Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) x) 2
        ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) := fun n ↦ by
      have hinf : MemLp (fun x ↦ g₀ x) ∞
          ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
        memLp_top_of_bound g₀.continuous.aestronglyMeasurable ‖g₀‖ (Eventually.of_forall fun x ↦ by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm g₀.toBCF x)
      exact hinf.mul (Lp.memLp _)
    have hnorm_le : ∀ n, ‖TauCeti.Wkp.value k (w n) - Glim‖ ≤
        ‖g₀n n - g₀‖ * ‖TauCeti.Wkp.value m₁ (v₁ n)‖ +
          ‖g₀‖ * ‖TauCeti.Wkp.value m₁ (v₁ n) - TauCeti.Wkp.value m₁ u₁‖ := by
      intro n
      let aL : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
        (ha_mem n).toLp _
      let bL : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
        (hb_mem n).toLp _
      have heq_Lp : TauCeti.Wkp.value k (w n) - Glim = aL + bL := by
        apply Lp.ext
        have hs := Lp.coeFn_sub (TauCeti.Wkp.value k (w n)) Glim
        have ha := Lp.coeFn_add aL bL
        have hsub₁ := Lp.coeFn_sub (TauCeti.Wkp.value m₁ (v₁ n)) (TauCeti.Wkp.value m₁ u₁)
        have hwa' : (TauCeti.Wkp.value k (w n) : E3 → ℝ) =ᵐ[(volume : Measure E3).restrict
            ((⊤ : Opens E3) : Set E3)] fun x ↦ f₀ n x * f₁ n x := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using hw_ae n
        filter_upwards [hs, ha, (ha_mem n).coeFn_toLp, (hb_mem n).coeFn_toLp, hG_mem.coeFn_toLp,
          hwa', hv₁_ae n, hsub₁] with x hxs hxa hxaL hxbL hxG hxwn hxv1 hxs1
        rw [hxs, Pi.sub_apply, hxa, Pi.add_apply, hxaL, hxbL, hxG, hxwn, hf₀_eq n x, hxs1,
          Pi.sub_apply, hxv1]
        ring
      have hna : ‖aL‖ ≤ ‖g₀n n - g₀‖ * ‖TauCeti.Wkp.value m₁ (v₁ n)‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [(ha_mem n).coeFn_toLp] with x hx
        rw [hx, norm_mul]
        have hg1 : ‖g₀n n x - g₀ x‖ ≤ ‖g₀n n - g₀‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm (g₀n n - g₀).toBCF x
        exact mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)
      have hnb : ‖bL‖ ≤ ‖g₀‖ * ‖TauCeti.Wkp.value m₁ (v₁ n) - TauCeti.Wkp.value m₁ u₁‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [(hb_mem n).coeFn_toLp] with x hx
        rw [hx, norm_mul]
        have hg2 : ‖g₀ x‖ ≤ ‖g₀‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm g₀.toBCF x
        exact mul_le_mul_of_nonneg_right hg2 (norm_nonneg _)
      rw [heq_Lp]
      exact (norm_add_le aL bL).trans (add_le_add hna hnb)
    have htend_rhs : Tendsto (fun n ↦
        ‖g₀n n - g₀‖ * ‖TauCeti.Wkp.value m₁ (v₁ n)‖ +
          ‖g₀‖ * ‖TauCeti.Wkp.value m₁ (v₁ n) - TauCeti.Wkp.value m₁ u₁‖)
        atTop (𝓝 0) := by
      have hg_zero : Tendsto (fun n ↦ ‖g₀n n - g₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hg₀_tend
      have hv₁_val : Tendsto (fun n ↦ TauCeti.Wkp.value m₁ (v₁ n)) atTop
          (𝓝 (TauCeti.Wkp.value m₁ u₁)) := by
        simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
          ((TauCeti.Wkp.valueL m₁).continuous.tendsto u₁).comp hv₁_tend
      have hv₁_sub : Tendsto (fun n ↦ ‖TauCeti.Wkp.value m₁ (v₁ n) - TauCeti.Wkp.value m₁ u₁‖)
          atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hv₁_val
      have hsum_0 : (0 : ℝ) * ‖TauCeti.Wkp.value m₁ u₁‖ + ‖g₀‖ * 0 = 0 := by ring
      exact hsum_0 ▸ (hg_zero.mul hv₁_val.norm).add (tendsto_const_nhds.mul hv₁_sub)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le htend_rhs
  have heq_G : TauCeti.Wkp.value k wlim = Glim := tendsto_nhds_unique hval_tend1 hval_tend2
  refine ⟨wlim, hnorm_lim, ?_⟩
  have hae_g₀ : (g₀ : E3 → ℝ) =ᵐ[volume] (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) := by
    have hv := (TauCeti.Wkp.value_ae_eq_toZeroAtInfty TauCeti.SpacetimeSobolev.finrank_E3_lt_four
      (TauCeti.Wkp.lowerOrderIter hm₀ u₀)).symm
    rwa [TauCeti.Wkp.value_lowerOrderIter hm₀ u₀] at hv
  have h1 : (TauCeti.Wkp.value k wlim : E3 → ℝ) =ᵐ[volume] (Glim : E3 → ℝ) :=
    Eventually.of_forall fun x ↦ by rw [heq_G]
  have h2 : (Glim : E3 → ℝ) =ᵐ[volume]
      fun x ↦ g₀ x * (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hG_mem.coeFn_toLp
  filter_upwards [h1, h2, hae_g₀] with x hx1 hx2 hxg
  rw [hx1, hx2, hxg]

private theorem exists_wkpMul {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    ∃ w : TauCeti.Wkp (volume : Measure E3) ⊤ 2 k,
      ‖w‖ ≤ wkpMulBound k * ‖u₀‖ * ‖u₁‖ ∧
      (TauCeti.Wkp.value k w : E3 → ℝ) =ᵐ[volume]
        fun x ↦ (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) x *
          (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x := by
  have hm : 2 ≤ m₀ ∨ 2 ≤ m₁ := by omega
  rcases hm with hm₀ | hm₁
  · exact exists_wkpMul_aux hk₀ hk₁ hsum hm₀ u₀ u₁
  · obtain ⟨w, hw_n, hw_ae⟩ := exists_wkpMul_aux hk₁ hk₀ (by omega) hm₁ u₁ u₀
    refine ⟨w, hw_n.trans_eq (by ring), hw_ae.mono fun x hx ↦ hx.trans (mul_comm _ _)⟩

private noncomputable def wkpMulFun {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 k :=
  (exists_wkpMul hk₀ hk₁ hsum u₀ u₁).choose

private lemma norm_wkpMulFun_le {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    ‖wkpMulFun hk₀ hk₁ hsum u₀ u₁‖ ≤ wkpMulBound k * ‖u₀‖ * ‖u₁‖ :=
  (exists_wkpMul hk₀ hk₁ hsum u₀ u₁).choose_spec.1

private lemma value_wkpMulFun_ae {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀ u₁) : E3 → ℝ) =ᵐ[volume]
      fun x ↦ (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) x *
        (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x :=
  (exists_wkpMul hk₀ hk₁ hsum u₀ u₁).choose_spec.2

private noncomputable def wkpMulRightMap {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁ →ₗ[ℝ]
      TauCeti.Wkp (volume : Measure E3) ⊤ 2 k where
  toFun := wkpMulFun hk₀ hk₁ hsum u₀
  map_add' u₁ u₁' := by
    apply TauCeti.Wkp.ext k
    rw [TauCeti.Wkp.value_add]
    apply Lp.ext
    have ha1 := Lp.coeFn_add (TauCeti.Wkp.value m₁ u₁) (TauCeti.Wkp.value m₁ u₁')
    have ha2 := Lp.coeFn_add (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀ u₁))
      (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀ u₁'))
    simp only [Opens.coe_top, Measure.restrict_univ] at ha1 ha2 ⊢
    filter_upwards [value_wkpMulFun_ae hk₀ hk₁ hsum u₀ (u₁ + u₁'),
      value_wkpMulFun_ae hk₀ hk₁ hsum u₀ u₁, value_wkpMulFun_ae hk₀ hk₁ hsum u₀ u₁',
      ha1, ha2] with x hx1 hx2 hx3 h1 h2
    rw [hx1, h2, Pi.add_apply, hx2, hx3, TauCeti.Wkp.value_add, h1, Pi.add_apply, mul_add]
  map_smul' c u₁ := by
    apply TauCeti.Wkp.ext k
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    apply Lp.ext
    have hs1 := Lp.coeFn_smul c (TauCeti.Wkp.value m₁ u₁)
    have hs2 := Lp.coeFn_smul c (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀ u₁))
    simp only [Opens.coe_top, Measure.restrict_univ] at hs1 hs2 ⊢
    filter_upwards [value_wkpMulFun_ae hk₀ hk₁ hsum u₀ (c • u₁),
      value_wkpMulFun_ae hk₀ hk₁ hsum u₀ u₁, hs1, hs2] with x hx1 hx2 h1 h2
    rw [hx1, h2, Pi.smul_apply, smul_eq_mul, hx2, TauCeti.Wkp.value_smul, h1,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma wkpMulRightMap_apply {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    wkpMulRightMap hk₀ hk₁ hsum u₀ u₁ = wkpMulFun hk₀ hk₁ hsum u₀ u₁ := (rfl)

private noncomputable def wkpMulLinearMap {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀ →ₗ[ℝ]
      TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁ →ₗ[ℝ]
      TauCeti.Wkp (volume : Measure E3) ⊤ 2 k where
  toFun := wkpMulRightMap hk₀ hk₁ hsum
  map_add' u₀ u₀' := by
    ext1 u₁
    apply TauCeti.Wkp.ext k
    rw [LinearMap.add_apply, TauCeti.Wkp.value_add, wkpMulRightMap_apply, wkpMulRightMap_apply,
      wkpMulRightMap_apply]
    apply Lp.ext
    have ha1 := Lp.coeFn_add (TauCeti.Wkp.value m₀ u₀) (TauCeti.Wkp.value m₀ u₀')
    have ha2 := Lp.coeFn_add (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀ u₁))
      (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀' u₁))
    simp only [Opens.coe_top, Measure.restrict_univ] at ha1 ha2 ⊢
    filter_upwards [value_wkpMulFun_ae hk₀ hk₁ hsum (u₀ + u₀') u₁,
      value_wkpMulFun_ae hk₀ hk₁ hsum u₀ u₁, value_wkpMulFun_ae hk₀ hk₁ hsum u₀' u₁,
      ha1, ha2] with x hx1 hx2 hx3 h1 h2
    rw [hx1, h2, Pi.add_apply, hx2, hx3, TauCeti.Wkp.value_add, h1, Pi.add_apply, add_mul]
  map_smul' c u₀ := by
    ext1 u₁
    apply TauCeti.Wkp.ext k
    rw [LinearMap.smul_apply, RingHom.id_apply, TauCeti.Wkp.value_smul, wkpMulRightMap_apply,
      wkpMulRightMap_apply]
    apply Lp.ext
    have hs1 := Lp.coeFn_smul c (TauCeti.Wkp.value m₀ u₀)
    have hs2 := Lp.coeFn_smul c (TauCeti.Wkp.value k (wkpMulFun hk₀ hk₁ hsum u₀ u₁))
    simp only [Opens.coe_top, Measure.restrict_univ] at hs1 hs2 ⊢
    filter_upwards [value_wkpMulFun_ae hk₀ hk₁ hsum (c • u₀) u₁,
      value_wkpMulFun_ae hk₀ hk₁ hsum u₀ u₁, hs1, hs2] with x hx1 hx2 h1 h2
    rw [hx1, h2, Pi.smul_apply, smul_eq_mul, hx2, TauCeti.Wkp.value_smul, h1,
      Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Continuous bilinear spatial Sobolev product
`W^{m₀,2}(ℝ³) × W^{m₁,2}(ℝ³) → W^{k,2}(ℝ³)` for `k ≤ m₀`, `k ≤ m₁`, and `k + 3 ≤ m₀ + m₁`. -/
def wkpMul {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁) (hsum : k + 3 ≤ m₀ + m₁) :
    TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀ →L[ℝ]
      TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁ →L[ℝ]
      TauCeti.Wkp (volume : Measure E3) ⊤ 2 k :=
  LinearMap.mkContinuous₂ (wkpMulLinearMap hk₀ hk₁ hsum) (wkpMulBound k)
    (norm_wkpMulFun_le hk₀ hk₁ hsum)

/-- Operator-norm bound `‖wkpMul hk₀ hk₁ hsum‖ ≤ wkpMulBound k`. -/
theorem norm_wkpMul_le {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁) (hsum : k + 3 ≤ m₀ + m₁) :
    ‖wkpMul hk₀ hk₁ hsum‖ ≤ wkpMulBound k :=
  LinearMap.mkContinuous₂_norm_le _ (wkpMulBound_pos k).le _

/-- Almost-everywhere pointwise value identity for `wkpMul`. -/
theorem value_wkpMul_ae {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    (TauCeti.Wkp.value k (wkpMul hk₀ hk₁ hsum u₀ u₁) : E3 → ℝ) =ᵐ[volume]
      fun x ↦ (TauCeti.Wkp.value m₀ u₀ : E3 → ℝ) x *
        (TauCeti.Wkp.value m₁ u₁ : E3 → ℝ) x :=
  value_wkpMulFun_ae hk₀ hk₁ hsum u₀ u₁

/-- Lowering target order after `wkpMul` matches lowering the left factor. -/
theorem lowerOrderIter_wkpMul_left {m₀ m₀' m₁ k k' : ℕ} (hk : k' ≤ k) (hm₀ : m₀' ≤ m₀)
    (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁) (hsum : k + 3 ≤ m₀ + m₁)
    (hk₀' : k' ≤ m₀') (hk₁' : k' ≤ m₁) (hsum' : k' + 3 ≤ m₀' + m₁)
    (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    TauCeti.Wkp.lowerOrderIter hk (wkpMul hk₀ hk₁ hsum u₀ u₁) =
      wkpMul hk₀' hk₁' hsum' (TauCeti.Wkp.lowerOrderIter hm₀ u₀) u₁ := by
  apply TauCeti.Wkp.ext k'; apply Lp.ext
  have h1 := value_wkpMul_ae hk₀ hk₁ hsum u₀ u₁
  have h2 := value_wkpMul_ae hk₀' hk₁' hsum' (TauCeti.Wkp.lowerOrderIter hm₀ u₀) u₁
  rw [TauCeti.Wkp.value_lowerOrderIter] at h2 ⊢
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans h2.symm

/-- Lowering target order after `wkpMul` matches lowering the right factor. -/
theorem lowerOrderIter_wkpMul_right {m₀ m₁ m₁' k k' : ℕ} (hk : k' ≤ k) (hm₁ : m₁' ≤ m₁)
    (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁) (hsum : k + 3 ≤ m₀ + m₁)
    (hk₀' : k' ≤ m₀) (hk₁' : k' ≤ m₁') (hsum' : k' + 3 ≤ m₀ + m₁')
    (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁) :
    TauCeti.Wkp.lowerOrderIter hk (wkpMul hk₀ hk₁ hsum u₀ u₁) =
      wkpMul hk₀' hk₁' hsum' u₀ (TauCeti.Wkp.lowerOrderIter hm₁ u₁) := by
  apply TauCeti.Wkp.ext k'; apply Lp.ext
  have h1 := value_wkpMul_ae hk₀ hk₁ hsum u₀ u₁
  have h2 := value_wkpMul_ae hk₀' hk₁' hsum' u₀ (TauCeti.Wkp.lowerOrderIter hm₁ u₁)
  rw [TauCeti.Wkp.value_lowerOrderIter] at h2 ⊢
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans h2.symm

/-- Exterior vanishing of the left factor transfers to `wkpMul`. -/
theorem restrictL_extCompl_wkpMul_left {R : ℝ} {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁)
    (hu₀ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m₀ u₀ = 0) :
    TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) k (wkpMul hk₀ hk₁ hsum u₀ u₁) =
      0 := by
  let W := TauCeti.extComplOpens (⊤ : Opens E3) (isClosed_closedBall (x := (0 : E3)) (ε := R))
  let hle := TauCeti.extComplOpens_le (⊤ : Opens E3)
    (isClosed_closedBall (x := (0 : E3)) (ε := R))
  apply TauCeti.Wkp.ext k; rw [← TauCeti.Wkp.valueL_apply k 0, map_zero]; apply Lp.ext
  have hu₀_val : TauCeti.Wkp.value m₀ (TauCeti.Wkp.restrictL hle m₀ u₀) = 0 := by
    rw [hu₀, ← TauCeti.Wkp.valueL_apply, map_zero]
  have hval_ae := TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle m₀ u₀
  have hzeroW : ((0 : Lp ℝ 2 ((volume : Measure E3).restrict (W : Set E3))) : E3 → ℝ) =ᵐ[
      (volume : Measure E3).restrict (W : Set E3)] 0 :=
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3))
  filter_upwards [TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle k
      (wkpMul hk₀ hk₁ hsum u₀ u₁),
    ae_restrict_of_ae (value_wkpMul_ae hk₀ hk₁ hsum u₀ u₁), hval_ae, hzeroW]
    with x hx1 hx2 hx3 hx0
  rw [hx1, hx2, ← hx3, hu₀_val, hx0, Pi.zero_apply, zero_mul]

/-- Exterior vanishing of the right factor transfers to `wkpMul`. -/
theorem restrictL_extCompl_wkpMul_right {R : ℝ} {m₀ m₁ k : ℕ} (hk₀ : k ≤ m₀) (hk₁ : k ≤ m₁)
    (hsum : k + 3 ≤ m₀ + m₁) (u₀ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₀)
    (u₁ : TauCeti.Wkp (volume : Measure E3) ⊤ 2 m₁)
    (hu₁ : TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) m₁ u₁ = 0) :
    TauCeti.Wkp.restrictL (mu := volume) (p := 2)
      (TauCeti.extComplOpens_le (⊤ : Opens E3)
        (isClosed_closedBall (x := (0 : E3)) (ε := R))) k (wkpMul hk₀ hk₁ hsum u₀ u₁) =
      0 := by
  let W := TauCeti.extComplOpens (⊤ : Opens E3) (isClosed_closedBall (x := (0 : E3)) (ε := R))
  let hle := TauCeti.extComplOpens_le (⊤ : Opens E3)
    (isClosed_closedBall (x := (0 : E3)) (ε := R))
  apply TauCeti.Wkp.ext k; rw [← TauCeti.Wkp.valueL_apply k 0, map_zero]; apply Lp.ext
  have hu₁_val : TauCeti.Wkp.value m₁ (TauCeti.Wkp.restrictL hle m₁ u₁) = 0 := by
    rw [hu₁, ← TauCeti.Wkp.valueL_apply, map_zero]
  have hval_ae := TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle m₁ u₁
  have hzeroW : ((0 : Lp ℝ 2 ((volume : Measure E3).restrict (W : Set E3))) : E3 → ℝ) =ᵐ[
      (volume : Measure E3).restrict (W : Set E3)] 0 :=
    Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3))
  filter_upwards [TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) hle k
      (wkpMul hk₀ hk₁ hsum u₀ u₁),
    ae_restrict_of_ae (value_wkpMul_ae hk₀ hk₁ hsum u₀ u₁), hval_ae, hzeroW]
    with x hx1 hx2 hx3 hx0
  rw [hx1, hx2, ← hx3, hu₁_val, hx0, Pi.zero_apply, mul_zero]

end HyperbolicWave

end
