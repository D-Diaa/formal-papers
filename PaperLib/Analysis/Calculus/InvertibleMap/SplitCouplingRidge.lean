/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.InvertibleMap.SplitCouplingLinear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Split Affine Coupling Ridge Steps and Three-Layer Coordinate Approximation

Realizes coordinatewise monotone `Real.arctan` diffeomorphisms and single-neuron `arctan`
ridge steps (via affine shear conjugation) on `Fin (d₁ + d₂) → ℝ` using
`PaperLib.Analysis.SplitAffineCouplingGen`:

1. **1D monotone arctan diffeomorphism** (`PaperLib.Analysis.arctanStepHomeomorph`):
   for `|α| ≤ 1 / 2` and `b : ℝ`, `u ↦ u + α * Real.arctan (u + b)` defines a self-homeomorphism
   of `ℝ` with `2`-Lipschitz inverse (`PaperLib.Analysis.arctanStepHomeomorph_lip_inv`) and
   quadratic Taylor remainder `|α| * (v - u)^2`
   (`PaperLib.Analysis.arctanStepHomeomorph_taylor_bound`).
2. **Three-layer coordinate approximation**
   (`PaperLib.Analysis.splitAffineCouplingGen_coordArctan_approx`):
   using one scratch coordinate `p` in the complementary block (`1 ≤ d₁`, `1 ≤ d₂`), a
   three-layer composition $L_3 \circ L_2 \circ L_1$ in `SplitAffineCouplingGen d₁ d₂` uniformly
   approximates `coordUpdateHomeomorph k (arctanStepHomeomorph α b hα)` and its inverse on compact
   balls.
3. **Single-neuron ridge steps** (`PaperLib.Analysis.coordLinearShearEquiv`,
   `PaperLib.Analysis.splitAffineCouplingGen_coordLinearShear`,
   `PaperLib.Analysis.ridgeStepHomeomorph`,
   `PaperLib.Analysis.splitAffineCouplingGen_ridgeStep_approx`):
   conjugating by an affine shear with `w k ≠ 0` yields
   `x ↦ x + (c * Real.arctan (∑ i, w i * x i + b)) • Pi.single k 1` as a compactly approximable
   `SplitAffineCouplingGen` limit in both forward and inverse directions.

## Main declarations

* `PaperLib.Analysis.arctanStepHomeomorph`, `PaperLib.Analysis.arctanStepHomeomorph_apply`,
  `PaperLib.Analysis.arctanStepHomeomorph_lip_inv`,
  `PaperLib.Analysis.arctanStepHomeomorph_taylor_bound`
* `PaperLib.Analysis.coordUpdateHomeomorph`,
  `PaperLib.Analysis.splitAffineCouplingGen_coordArctan_approx`
* `PaperLib.Analysis.coordLinearShearEquiv`,
  `PaperLib.Analysis.splitAffineCouplingGen_coordLinearShear`
* `PaperLib.Analysis.ridgeStepHomeomorph`, `PaperLib.Analysis.ridgeStepHomeomorph_apply`,
  `PaperLib.Analysis.ridgeStepHomeomorph_apply_ne`,
  `PaperLib.Analysis.ridgeStepHomeomorph_symm_apply_ne`,
  `PaperLib.Analysis.norm_ridgeStepHomeomorph_sub_le`,
  `PaperLib.Analysis.norm_ridgeStepHomeomorph_symm_sub_le`,
  `PaperLib.Analysis.splitAffineCouplingGen_ridgeStep_approx`
-/

public section

open Metric Set
open scoped BigOperators Pointwise

namespace PaperLib.Analysis

/-! ### 1. Monotone 1D Arctan Diffeomorphism and Remainder Bounds -/

private noncomputable def arctanStepFun (α b u : ℝ) : ℝ :=
  u + α * Real.arctan (u + b)

private noncomputable def arctanStepDeriv (α b u : ℝ) : ℝ :=
  1 + α / (1 + (u + b) ^ 2)

private lemma hasDerivAt_arctanStepFun (α b u : ℝ) :
    HasDerivAt (arctanStepFun α b) (arctanStepDeriv α b u) u := by
  have harc : HasDerivAt (fun x : ℝ ↦ Real.arctan (x + b)) (1 / (1 + (u + b) ^ 2)) u := by
    simpa [mul_one] using ((hasDerivAt_id u).add_const b).arctan
  have hsum : HasDerivAt (arctanStepFun α b) (1 + α * (1 / (1 + (u + b) ^ 2))) u :=
    (hasDerivAt_id u).add (harc.const_mul α)
  have hval : (1 : ℝ) + α * (1 / (1 + (u + b) ^ 2)) = arctanStepDeriv α b u := by
    simp only [arctanStepDeriv]; ring
  rwa [hval] at hsum

private lemma continuous_arctanStepFun (α b : ℝ) : Continuous (arctanStepFun α b) :=
  continuous_id.add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.add continuous_const)))

private lemma continuous_arctanStepDeriv (α b : ℝ) : Continuous (arctanStepDeriv α b) := by
  refine continuous_const.add (continuous_const.div ?_ fun u ↦ by positivity)
  exact continuous_const.add ((continuous_id.add continuous_const).pow 2)

private lemma arctanStepDeriv_bounds {α : ℝ} (hα : |α| ≤ 1 / 2) (b u : ℝ) :
    1 / 2 ≤ arctanStepDeriv α b u ∧ arctanStepDeriv α b u ≤ 3 / 2 := by
  have hden : 1 ≤ 1 + (u + b) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have habs : |α / (1 + (u + b) ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + (u + b) ^ 2)]
    exact (div_le_self (abs_nonneg α) hden).trans hα
  have hle := abs_le.mp habs
  simp only [arctanStepDeriv]
  constructor <;> linarith

private lemma arctanStepFun_strictMono {α b : ℝ} (hα : |α| ≤ 1 / 2) :
    StrictMono (arctanStepFun α b) := by
  intro u₁ u₂ hu
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (arctanStepFun α b) (arctanStepDeriv α b) hu
    (continuous_arctanStepFun α b).continuousOn (fun x _ ↦ hasDerivAt_arctanStepFun α b x)
  have hpos : 0 < arctanStepDeriv α b ξ := by linarith [(arctanStepDeriv_bounds hα b ξ).1]
  rw [hξ, lt_div_iff₀ (sub_pos.mpr hu), zero_mul] at hpos
  linarith

private lemma arctanStepFun_coercive {α : ℝ} (b : ℝ) (hα : |α| ≤ 1 / 2) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) :
    (u₂ - u₁) / 2 ≤ arctanStepFun α b u₂ - arctanStepFun α b u₁ := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (arctanStepFun α b) (arctanStepDeriv α b) hlt
      (continuous_arctanStepFun α b).continuousOn (fun x _ ↦ hasDerivAt_arctanStepFun α b x)
    have hlow : 1 / 2 ≤ arctanStepDeriv α b ξ := (arctanStepDeriv_bounds hα b ξ).1
    rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at hlow
    linarith

private lemma arctanStepFun_surjective (α b : ℝ) : Function.Surjective (arctanStepFun α b) := by
  intro y
  let C : ℝ := |α| * (Real.pi / 2) + 1
  have hbound : ∀ u : ℝ, |α * Real.arctan (u + b)| ≤ |α| * (Real.pi / 2) := by
    intro u
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    exact abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan (u + b)).le, (Real.arctan_lt_pi_div_two (u + b)).le⟩
  have hy₁ : arctanStepFun α b (y - C) ≤ y := by
    have h := (abs_le.mp (hbound (y - C))).2
    simp only [arctanStepFun, C]
    linarith
  have hy₂ : y ≤ arctanStepFun α b (y + C) := by
    have h := (abs_le.mp (hbound (y + C))).1
    simp only [arctanStepFun, C]
    linarith
  have hle : y - C ≤ y + C := by
    have hC : 0 ≤ C := by positivity
    linarith
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc hle (continuous_arctanStepFun α b).continuousOn
    ⟨hy₁, hy₂⟩
  exact ⟨u, hu⟩

/-- Monotone 1D self-homeomorphism `u ↦ u + α * Real.arctan (u + b)` on `ℝ` for `|α| ≤ 1 / 2`. -/
noncomputable def arctanStepHomeomorph (α b : ℝ) (hα : |α| ≤ 1 / 2) : ℝ ≃ₜ ℝ :=
  ((arctanStepFun_strictMono hα).orderIsoOfSurjective (arctanStepFun α b)
    (arctanStepFun_surjective α b)).toHomeomorph

@[simp]
theorem arctanStepHomeomorph_apply (α b : ℝ) (hα : |α| ≤ 1 / 2) (u : ℝ) :
    arctanStepHomeomorph α b hα u = u + α * Real.arctan (u + b) := by
  rfl

/-- The inverse of `arctanStepHomeomorph α b hα` is globally `2`-Lipschitz. -/
theorem arctanStepHomeomorph_lip_inv (α b : ℝ) (hα : |α| ≤ 1 / 2) (y₁ y₂ : ℝ) :
    |(arctanStepHomeomorph α b hα).symm y₁ - (arctanStepHomeomorph α b hα).symm y₂| ≤
      2 * |y₁ - y₂| := by
  set u₁ := (arctanStepHomeomorph α b hα).symm y₁
  set u₂ := (arctanStepHomeomorph α b hα).symm y₂
  have hy₁ : arctanStepFun α b u₁ = y₁ := (arctanStepHomeomorph α b hα).apply_symm_apply y₁
  have hy₂ : arctanStepFun α b u₂ = y₂ := (arctanStepHomeomorph α b hα).apply_symm_apply y₂
  rcases le_total u₁ u₂ with h12 | h21
  · have hc := arctanStepFun_coercive b hα h12
    rw [hy₁, hy₂] at hc
    have hy12 : 0 ≤ y₂ - y₁ := by linarith
    rw [abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr h12), abs_sub_comm y₁ y₂,
      abs_of_nonneg hy12]
    linarith
  · have hc := arctanStepFun_coercive b hα h21
    rw [hy₁, hy₂] at hc
    have hy21 : 0 ≤ y₁ - y₂ := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonneg hy21]
    linarith

private lemma arctan_deriv_lipschitz (s t : ℝ) :
    |1 / (1 + s ^ 2) - 1 / (1 + t ^ 2)| ≤ |s - t| := by
  have hs_pos : 0 < 1 + s ^ 2 := by positivity
  have ht_pos : 0 < 1 + t ^ 2 := by positivity
  have heq : 1 / (1 + s ^ 2) - 1 / (1 + t ^ 2) =
      (t - s) * ((t + s) / ((1 + s ^ 2) * (1 + t ^ 2))) := by
    field_simp
    ring
  rw [heq, abs_mul, abs_sub_comm t s]
  have h1 : 2 * |s| ≤ 1 + s ^ 2 := by
    have hsq : 0 ≤ (1 - |s|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs s]
  have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
    have hsq : 0 ≤ (1 - |t|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs t]
  have hfrac : |(t + s) / ((1 + s ^ 2) * (1 + t ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hs_pos ht_pos)]
    rw [div_le_one (mul_pos hs_pos ht_pos)]
    have hts : |t + s| ≤ |t| + |s| := abs_add_le t s
    have hprod1 : |t| ≤ (1 + s ^ 2) * (1 + t ^ 2) / 2 := by
      have : 2 * |t| ≤ (1 + s ^ 2) * (1 + t ^ 2) := by
        calc 2 * |t| ≤ 1 + t ^ 2 := h2
          _ = 1 * (1 + t ^ 2) := (one_mul _).symm
          _ ≤ (1 + s ^ 2) * (1 + t ^ 2) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg s)) ht_pos.le
      linarith
    have hprod2 : |s| ≤ (1 + s ^ 2) * (1 + t ^ 2) / 2 := by
      have : 2 * |s| ≤ (1 + s ^ 2) * (1 + t ^ 2) := by
        calc 2 * |s| ≤ 1 + s ^ 2 := h1
          _ = (1 + s ^ 2) * 1 := (mul_one _).symm
          _ ≤ (1 + s ^ 2) * (1 + t ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg t)) hs_pos.le
      linarith
    linarith
  exact mul_le_of_le_one_right (abs_nonneg _) hfrac

/-- Quadratic Taylor remainder bound for `arctanStepHomeomorph`. -/
theorem arctanStepHomeomorph_taylor_bound (α b : ℝ) (hα : |α| ≤ 1 / 2) (u v : ℝ) :
    |arctanStepHomeomorph α b hα v -
        (arctanStepHomeomorph α b hα u + (1 + α / (1 + (u + b) ^ 2)) * (v - u))| ≤
      |α| * (v - u) ^ 2 := by
  let ψ : ℝ → ℝ := fun x ↦ arctanStepFun α b x - (1 + α / (1 + (u + b) ^ 2)) * x
  let ψ' : ℝ → ℝ := fun x ↦ arctanStepDeriv α b x - (1 + α / (1 + (u + b) ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦
    (hasDerivAt_arctanStepFun α b x).sub (by simpa using (hasDerivAt_id x).const_mul _)
  have hψ_cont : Continuous ψ :=
    (continuous_arctanStepFun α b).sub (continuous_const.mul continuous_id)
  have htarget : arctanStepHomeomorph α b hα v -
      (arctanStepHomeomorph α b hα u + (1 + α / (1 + (u + b) ^ 2)) * (v - u)) = ψ v - ψ u := by
    simp only [arctanStepHomeomorph_apply, ψ, arctanStepFun]
    ring
  rw [htarget]
  have hbound_deriv : ∀ ξ : ℝ, |ξ - u| ≤ |v - u| → |ψ' ξ| ≤ |α| * |v - u| := by
    intro ξ hξ
    have hdiff : ψ' ξ = α * (1 / (1 + (ξ + b) ^ 2) - 1 / (1 + (u + b) ^ 2)) := by
      simp only [ψ', arctanStepDeriv]
      ring
    rw [hdiff, abs_mul]
    have hlip := arctan_deriv_lipschitz (ξ + b) (u + b)
    have heq : (ξ + b) - (u + b) = ξ - u := by ring
    rw [heq] at hlip
    exact mul_le_mul_of_nonneg_left (hlip.trans hξ) (abs_nonneg α)
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope ψ ψ' huv hψ_cont.continuousOn
      (fun x _ ↦ hderiv x)
    have heq : ψ v - ψ u = ψ' ξ * (v - u) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
    have hξu : |ξ - u| ≤ |v - u| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hξmem.1.le), abs_of_nonneg (sub_nonneg.mpr huv.le)]
      linarith [hξmem.2]
    rw [heq, abs_mul]
    calc |ψ' ξ| * |v - u| ≤ (|α| * |v - u|) * |v - u| :=
          mul_le_mul_of_nonneg_right (hbound_deriv ξ hξu) (abs_nonneg _)
      _ = |α| * (v - u) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · simp
  · obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope ψ ψ' hvu hψ_cont.continuousOn
      (fun x _ ↦ hderiv x)
    have heq : ψ v - ψ u = ψ' ξ * (v - u) := by
      rw [← neg_sub (ψ u) (ψ v), hξ]
      have hne : u - v ≠ 0 := sub_ne_zero.mpr hvu.ne'
      field_simp
      ring
    have hξu : |ξ - u| ≤ |v - u| := by
      rw [abs_sub_comm ξ u, abs_of_nonneg (sub_nonneg.mpr hξmem.2.le),
        abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu.le)]
      linarith [hξmem.1]
    rw [heq, abs_mul]
    calc |ψ' ξ| * |v - u| ≤ (|α| * |v - u|) * |v - u| :=
          mul_le_mul_of_nonneg_right (hbound_deriv ξ hξu) (abs_nonneg _)
      _ = |α| * (v - u) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-! ### 2. Three-Layer Coordinate Approximation -/

/-- Homeomorphism updating coordinate `k` of `Fin n → ℝ` by a 1D homeomorphism `g : ℝ ≃ₜ ℝ`. -/
def coordUpdateHomeomorph {n : ℕ} (k : Fin n) (g : ℝ ≃ₜ ℝ) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun x := Function.update x k (g (x k))
  invFun y := Function.update y k (g.symm (y k))
  left_inv x := by
    ext i
    by_cases hi : i = k <;> simp [hi]
  right_inv y := by
    ext i
    by_cases hi : i = k <;> simp [hi]
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases hi : i = k
    · subst hi
      have heq : (fun x : Fin n → ℝ ↦ Function.update x i (g (x i)) i) = fun x ↦ g (x i) :=
        funext fun x ↦ Function.update_self i (g (x i)) x
      rw [heq]
      exact g.continuous.comp (continuous_apply i)
    · have heq : (fun x : Fin n → ℝ ↦ Function.update x k (g (x k)) i) = fun x ↦ x i :=
        funext fun x ↦ Function.update_of_ne hi (g (x k)) x
      rw [heq]
      exact continuous_apply i
  continuous_invFun := continuous_pi fun i ↦ by
    by_cases hi : i = k
    · subst hi
      have heq : (fun y : Fin n → ℝ ↦ Function.update y i (g.symm (y i)) i) =
          fun y ↦ g.symm (y i) :=
        funext fun y ↦ Function.update_self i (g.symm (y i)) y
      rw [heq]
      exact g.symm.continuous.comp (continuous_apply i)
    · have heq : (fun y : Fin n → ℝ ↦ Function.update y k (g.symm (y k)) i) = fun y ↦ y i :=
        funext fun y ↦ Function.update_of_ne hi (g.symm (y k)) y
      rw [heq]
      exact continuous_apply i

@[simp]
theorem coordUpdateHomeomorph_apply {n : ℕ} (k : Fin n) (g : ℝ ≃ₜ ℝ) (x : Fin n → ℝ) :
    coordUpdateHomeomorph k g x = Function.update x k (g (x k)) := by
  rfl

@[simp]
theorem coordUpdateHomeomorph_symm_apply {n : ℕ} (k : Fin n) (g : ℝ ≃ₜ ℝ) (y : Fin n → ℝ) :
    (coordUpdateHomeomorph k g).symm y = Function.update y k (g.symm (y k)) := by
  rfl

private lemma splitAffineCouplingGen_coordLayer {d₁ d₂ : ℕ}
    (k p : Fin (d₁ + d₂)) (hkp : k.val < d₁ ↔ d₁ ≤ p.val)
    (sFun tFun : ℝ → ℝ) (hs_pos : ∀ u, 0 < sFun u)
    (hcs : Continuous sFun) (hct : Continuous tFun) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        (∀ x, H x = Function.update x k (sFun (x p) * x k + tFun (x p))) ∧
        (∀ y, H.symm y =
          Function.update y k ((sFun (y p))⁻¹ * (y k - tFun (y p)))) := by
  have hne : k ≠ p := by
    intro h
    subst h
    omega
  by_cases hk : k.val < d₁
  · have hp : d₁ ≤ p.val := hkp.mp hk
    let k₁ : Fin d₁ := ⟨k.val, hk⟩
    let pSwap : Fin (d₂ + d₁) := blockSwapEquiv d₁ d₂ p
    have hpSwap : pSwap.val < d₂ := by
      have hp' : p = Fin.natAdd d₁ ⟨p.val - d₁, by omega⟩ := by ext; simp [hp]
      dsimp only [pSwap]
      rw [hp', blockSwapEquiv_natAdd]
      simp
      omega
    let s : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ :=
      fun y r ↦ if r = Fin.natAdd d₂ k₁ then Real.log (sFun (y pSwap)) else 0
    let t : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ :=
      fun y r ↦ if r = Fin.natAdd d₂ k₁ then tFun (y pSwap) else 0
    have hs : DependsOnlyOnPrefix d₂ s := fun y₁ y₂ hy ↦ funext fun r ↦ by
      simp only [s, hy pSwap hpSwap]
    have ht : DependsOnlyOnPrefix d₂ t := fun y₁ y₂ hy ↦ funext fun r ↦ by
      simp only [t, hy pSwap hpSwap]
    have hcs' : Continuous s := continuous_pi fun r ↦ by
      by_cases hr : r = Fin.natAdd d₂ k₁
      · rw [show (fun y ↦ s y r) = fun y ↦ Real.log (sFun (y pSwap)) from
          funext fun y ↦ by simp [s, hr]]
        exact Continuous.log (hcs.comp (continuous_apply pSwap)) fun y ↦ (hs_pos _).ne'
      · rw [show (fun y ↦ s y r) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp [s, hr]]
        exact continuous_const
    have hct' : Continuous t := continuous_pi fun r ↦ by
      by_cases hr : r = Fin.natAdd d₂ k₁
      · rw [show (fun y ↦ t y r) = fun y ↦ tFun (y pSwap) from funext fun y ↦ by simp [t, hr]]
        exact hct.comp (continuous_apply pSwap)
      · rw [show (fun y ↦ t y r) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp [t, hr]]
        exact continuous_const
    let H := suffixAffineCouplingHomeomorph d₁ d₂ s t hs ht hcs' hct'
    have hfwd : ∀ x, H x = Function.update x k (sFun (x p) * x k + tFun (x p)) := by
      intro x
      ext i
      by_cases hi : i = k
      · subst hi
        have hk_eq : i = Fin.castAdd d₂ k₁ := by ext; rfl
        rw [hk_eq, Function.update_self]
        dsimp only [H]
        rw [suffixAffineCouplingHomeomorph_apply_castAdd]
        simp only [s, t, ite_true, blockSwapHomeomorph_apply, pSwap, Equiv.symm_apply_apply]
        rw [Real.exp_log (hs_pos _), mul_comm, ← hk_eq]
      · rw [Function.update_of_ne hi]
        by_cases hid : i.val < d₁
        · let i₁ : Fin d₁ := ⟨i.val, hid⟩
          have hi_eq : i = Fin.castAdd d₂ i₁ := by ext; rfl
          have hne_idx : Fin.natAdd d₂ i₁ ≠ Fin.natAdd d₂ k₁ := fun h ↦
            hi (Fin.ext (by have := congrArg Fin.val h; simpa [i₁, k₁] using this))
          dsimp only [H]
          rw [hi_eq, suffixAffineCouplingHomeomorph_apply_castAdd]
          simp [s, t, hne_idx, ← hi_eq]
        · let i₂ : Fin d₂ := ⟨i.val - d₁, by omega⟩
          have hi_eq : i = Fin.natAdd d₁ i₂ := by ext; simp [i₂]; omega
          dsimp only [H]
          rw [hi_eq, suffixAffineCouplingHomeomorph_apply_natAdd, ← hi_eq]
    refine ⟨H, SplitAffineCouplingGen.right _ _ _ _ _ _, hfwd, fun y ↦ ?_⟩
    apply H.injective
    rw [H.apply_symm_apply, hfwd]
    ext i
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self]
      have hne0 : sFun (y p) ≠ 0 := (hs_pos _).ne'
      field_simp
      ring
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  · have hdk : d₁ ≤ k.val := Nat.le_of_not_lt hk
    have hp : p.val < d₁ := by
      by_contra hnot
      exact hk (hkp.mpr (Nat.le_of_not_lt hnot))
    let s : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ :=
      fun x r ↦ if r = k then Real.log (sFun (x p)) else 0
    let t : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ :=
      fun x r ↦ if r = k then tFun (x p) else 0
    have hs : DependsOnlyOnPrefix d₁ s := fun x₁ x₂ hx ↦ funext fun r ↦ by simp only [s, hx p hp]
    have ht : DependsOnlyOnPrefix d₁ t := fun x₁ x₂ hx ↦ funext fun r ↦ by simp only [t, hx p hp]
    have hcs' : Continuous s := continuous_pi fun r ↦ by
      by_cases hr : r = k
      · rw [show (fun x ↦ s x r) = fun x ↦ Real.log (sFun (x p)) from
          funext fun x ↦ by simp [s, hr]]
        exact Continuous.log (hcs.comp (continuous_apply p)) fun x ↦ (hs_pos _).ne'
      · rw [show (fun x ↦ s x r) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by simp [s, hr]]
        exact continuous_const
    have hct' : Continuous t := continuous_pi fun r ↦ by
      by_cases hr : r = k
      · rw [show (fun x ↦ t x r) = fun x ↦ tFun (x p) from funext fun x ↦ by simp [t, hr]]
        exact hct.comp (continuous_apply p)
      · rw [show (fun x ↦ t x r) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by simp [t, hr]]
        exact continuous_const
    let H := affineCouplingHomeomorph d₁ s t hs ht hcs' hct'
    have hfwd : ∀ x, H x = Function.update x k (sFun (x p) * x k + tFun (x p)) := by
      intro x
      ext i
      by_cases hi : i = k
      · subst hi
        rw [Function.update_self]
        dsimp only [H]
        rw [affineCouplingHomeomorph_apply, affineCouplingForward_of_le hdk]
        simp [s, t, Real.exp_log (hs_pos _), mul_comm]
      · rw [Function.update_of_ne hi]
        dsimp only [H]
        rw [affineCouplingHomeomorph_apply]
        by_cases hid : i.val < d₁
        · rw [affineCouplingForward_of_lt hid]
        · rw [affineCouplingForward_of_le (Nat.le_of_not_lt hid)]
          simp [s, t, hi]
    refine ⟨H, SplitAffineCouplingGen.left _ _ _ _ _ _, hfwd, fun y ↦ ?_⟩
    apply H.injective
    rw [H.apply_symm_apply, hfwd]
    ext i
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self, Function.update_of_ne hne.symm, Function.update_self]
      have hne0 : sFun (y p) ≠ 0 := (hs_pos _).ne'
      field_simp
      ring
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- Three-layer realization of `coordUpdateHomeomorph k (arctanStepHomeomorph α b hα)` on
compact balls in `Fin (d₁ + d₂) → ℝ` (`1 ≤ d₁`, `1 ≤ d₂`). -/
theorem splitAffineCouplingGen_coordArctan_approx {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (k : Fin (d₁ + d₂)) (α b : ℝ) (hα : |α| ≤ 1 / 2) {R : ℝ} (hR : 0 ≤ R) {η : ℝ}
    (hη : 0 < η) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        (∀ x ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) R,
          ‖H x - coordUpdateHomeomorph k (arctanStepHomeomorph α b hα) x‖ < η) ∧
        (∀ y ∈ Metric.closedBall (0 : Fin (d₁ + d₂) → ℝ) R,
          ‖H.symm y - (coordUpdateHomeomorph k (arctanStepHomeomorph α b hα)).symm y‖ < η) := by
  let g := arctanStepHomeomorph α b hα
  let p : Fin (d₁ + d₂) :=
    if hk : k.val < d₁ then Fin.natAdd d₁ ⟨0, by omega⟩ else Fin.castAdd d₂ ⟨0, by omega⟩
  have hkp : k.val < d₁ ↔ d₁ ≤ p.val := by
    by_cases hk : k.val < d₁
    · simp [p, hk]
    · simp [p, hk]
      omega
  have hpk : p.val < d₁ ↔ d₁ ≤ k.val := by omega
  have hne : k ≠ p := fun h ↦ by omega
  let ε : ℝ := min 1 (η / (2 * (|α| + 1) * (R + 1) ^ 2 + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (by positivity))
  have hε_le : ε ≤ 1 := min_le_left _ _
  have hε_bound : 2 * |α| * ε * R ^ 2 < η := by
    have hdenom : 0 < 2 * (|α| + 1) * (R + 1) ^ 2 + 1 := by positivity
    have hcoef : 2 * |α| * R ^ 2 < 2 * (|α| + 1) * (R + 1) ^ 2 + 1 := by
      have h1 : |α| ≤ |α| + 1 := le_add_of_nonneg_right zero_le_one
      have h2 : R ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
      nlinarith
    have hε2 : ε ≤ η / (2 * (|α| + 1) * (R + 1) ^ 2 + 1) := min_le_right _ _
    calc 2 * |α| * ε * R ^ 2 = (2 * |α| * R ^ 2) * ε := by ring
      _ ≤ (2 * |α| * R ^ 2) * (η / (2 * (|α| + 1) * (R + 1) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hε2 (by positivity)
      _ < (2 * (|α| + 1) * (R + 1) ^ 2 + 1) * (η / (2 * (|α| + 1) * (R + 1) ^ 2 + 1)) :=
          mul_lt_mul_of_pos_right hcoef (div_pos hη hdenom)
      _ = η := mul_div_cancel₀ η hdenom.ne'
  obtain ⟨L₁, hL₁, hL₁_fwd, hL₁_inv⟩ := splitAffineCouplingGen_coordLayer p k hpk
    (fun _ ↦ ε) (fun u ↦ u) (fun _ ↦ hε_pos) continuous_const continuous_id
  obtain ⟨L₂, hL₂, hL₂_fwd, hL₂_inv⟩ := splitAffineCouplingGen_coordLayer k p hkp
    (arctanStepDeriv α b) (fun u ↦ g u - arctanStepDeriv α b u * u)
    (fun u ↦ by linarith [(arctanStepDeriv_bounds hα b u).1])
    (continuous_arctanStepDeriv α b)
    (g.continuous.sub ((continuous_arctanStepDeriv α b).mul continuous_id))
  obtain ⟨L₃, hL₃, hL₃_fwd, hL₃_inv⟩ := splitAffineCouplingGen_coordLayer p k hpk
    (fun _ ↦ ε⁻¹) (fun u ↦ -(ε⁻¹ * g.symm u)) (fun _ ↦ inv_pos.mpr hε_pos)
    continuous_const (continuous_const.mul g.symm.continuous).neg
  refine ⟨L₁.trans (L₂.trans L₃),
    SplitAffineCouplingGen.trans hL₁ (SplitAffineCouplingGen.trans hL₂ hL₃), ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hxp : |x p| ≤ R := (norm_le_pi_norm x p).trans hx
    let u := ε * x p + x k
    have hx1 : L₁ x = Function.update x p u := hL₁_fwd x
    have hx1_k : L₁ x k = x k := by rw [hx1, Function.update_of_ne hne]
    have hx1_p : L₁ x p = u := by rw [hx1, Function.update_self]
    have hx2 : L₂ (L₁ x) = Function.update (L₁ x) k
        (arctanStepDeriv α b u * x k + (g u - arctanStepDeriv α b u * u)) := by
      rw [hL₂_fwd, hx1_p, hx1_k]
    let yk := arctanStepDeriv α b u * x k + (g u - arctanStepDeriv α b u * u)
    have hx2_k : L₂ (L₁ x) k = yk := by rw [hx2, Function.update_self]
    have hx2_p : L₂ (L₁ x) p = u := by rw [hx2, Function.update_of_ne hne.symm, hx1_p]
    have hxk_err : |yk - g (x k)| ≤ |α| * ε ^ 2 * (x p) ^ 2 := by
      have hdiff : yk - g (x k) =
          -(g (x k) - (g u + arctanStepDeriv α b u * (x k - u))) := by
        simp only [yk]; ring
      rw [hdiff, abs_neg]
      have htb := arctanStepHomeomorph_taylor_bound α b hα u (x k)
      have hxu : (x k - u) ^ 2 = ε ^ 2 * (x p) ^ 2 := by
        simp only [u]; ring
      simpa only [g, arctanStepDeriv, hxu, mul_assoc] using htb
    have hxp_err : |L₃ (L₂ (L₁ x)) p - x p| ≤ 2 * |α| * ε * (x p) ^ 2 := by
      rw [hL₃_fwd, Function.update_self, hx2_p, hx2_k]
      have hid : ε⁻¹ * u + -(ε⁻¹ * g.symm yk) - x p =
          ε⁻¹ * (g.symm (g (x k)) - g.symm yk) := by
        rw [g.symm_apply_apply]
        simp only [u]
        field_simp [hε_pos.ne']
        ring
      rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hε_pos)]
      have hlip := arctanStepHomeomorph_lip_inv α b hα (g (x k)) yk
      rw [abs_sub_comm (g (x k)) yk] at hlip
      calc ε⁻¹ * |g.symm (g (x k)) - g.symm yk| ≤ ε⁻¹ * (2 * |yk - g (x k)|) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hε_pos.le)
        _ ≤ ε⁻¹ * (2 * (|α| * ε ^ 2 * (x p) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxk_err zero_le_two)
              (inv_nonneg.mpr hε_pos.le)
        _ = 2 * |α| * ε * (x p) ^ 2 := by field_simp [hε_pos.ne']
    rw [pi_norm_lt_iff hη]
    intro i
    simp only [Pi.sub_apply, Homeomorph.trans_apply, coordUpdateHomeomorph_apply]
    by_cases hik : i = k
    · subst hik
      rw [hL₃_fwd, Function.update_of_ne hne, hx2_k, Function.update_self]
      have hsq : |α| * ε ^ 2 * (x p) ^ 2 ≤ 2 * |α| * ε * R ^ 2 := by
        have h1 : ε ^ 2 ≤ ε := by nlinarith
        have h2 : (x p) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs (x p)]
          exact pow_le_pow_left₀ (abs_nonneg _) hxp 2
        have h3 : |α| * ε ^ 2 ≤ 2 * |α| * ε := by nlinarith [abs_nonneg α]
        exact mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
      exact (hxk_err.trans hsq).trans_lt hε_bound
    · by_cases hip : i = p
      · subst hip
        rw [Function.update_of_ne hne.symm]
        have hsq : 2 * |α| * ε * (x p) ^ 2 ≤ 2 * |α| * ε * R ^ 2 := by
          have h2 : (x p) ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs (x p)]
            exact pow_le_pow_left₀ (abs_nonneg _) hxp 2
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        exact (hxp_err.trans hsq).trans_lt hε_bound
      · rw [hL₃_fwd, Function.update_of_ne hip, hx2, Function.update_of_ne hik, hx1,
          Function.update_of_ne hip, Function.update_of_ne hik, sub_self, norm_zero]
        exact hη
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hyp : |y p| ≤ R := (norm_le_pi_norm y p).trans hy
    let w := g.symm (y k)
    let u := ε * y p + w
    have hy3 : L₃.symm y = Function.update y p u := by
      rw [hL₃_inv]
      ext i
      by_cases hi : i = p
      · subst hi
        simp only [Function.update_self, u, w]
        field_simp [hε_pos.ne']
        ring
      · simp [hi]
    have hy3_k : L₃.symm y k = y k := by rw [hy3, Function.update_of_ne hne]
    have hy3_p : L₃.symm y p = u := by rw [hy3, Function.update_self]
    let x'k := (arctanStepDeriv α b u)⁻¹ * (y k - (g u - arctanStepDeriv α b u * u))
    have hy2 : L₂.symm (L₃.symm y) = Function.update (L₃.symm y) k x'k := by
      rw [hL₂_inv, hy3_p, hy3_k]
    have hy2_k : L₂.symm (L₃.symm y) k = x'k := by rw [hy2, Function.update_self]
    have hy2_p : L₂.symm (L₃.symm y) p = u := by rw [hy2, Function.update_of_ne hne.symm, hy3_p]
    have hxk_err : |x'k - w| ≤ 2 * |α| * ε ^ 2 * (y p) ^ 2 := by
      have hgw : g w = y k := g.apply_symm_apply (y k)
      have hden_pos : 1 / 2 ≤ arctanStepDeriv α b u := (arctanStepDeriv_bounds hα b u).1
      have hden_ne : arctanStepDeriv α b u ≠ 0 := by linarith
      have hdiff : x'k - w =
          (arctanStepDeriv α b u)⁻¹ * (g w - (g u + arctanStepDeriv α b u * (w - u))) := by
        simp only [x'k, hgw]
        field_simp [hden_ne]
        ring
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
      have hinv : (arctanStepDeriv α b u)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) zero_lt_two]
        linarith
      have htb := arctanStepHomeomorph_taylor_bound α b hα u w
      have hwu : (w - u) ^ 2 = ε ^ 2 * (y p) ^ 2 := by
        simp only [u]; ring
      calc (arctanStepDeriv α b u)⁻¹ * |g w - (g u + arctanStepDeriv α b u * (w - u))|
          ≤ 2 * (|α| * (w - u) ^ 2) :=
            mul_le_mul hinv (by simpa only [g, arctanStepDeriv] using htb)
              (abs_nonneg _) zero_le_two
        _ = 2 * |α| * ε ^ 2 * (y p) ^ 2 := by rw [hwu]; ring
    have hyp_err : |L₁.symm (L₂.symm (L₃.symm y)) p - y p| ≤ 2 * |α| * ε * (y p) ^ 2 := by
      rw [hL₁_inv, Function.update_self, hy2_p, hy2_k]
      have hdiff : ε⁻¹ * (u - x'k) - y p = ε⁻¹ * (w - x'k) := by
        simp only [u]
        field_simp [hε_pos.ne']
        ring
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hε_pos), abs_sub_comm w x'k]
      calc ε⁻¹ * |x'k - w| ≤ ε⁻¹ * (2 * |α| * ε ^ 2 * (y p) ^ 2) :=
            mul_le_mul_of_nonneg_left hxk_err (inv_nonneg.mpr hε_pos.le)
        _ = 2 * |α| * ε * (y p) ^ 2 := by field_simp [hε_pos.ne']
    rw [pi_norm_lt_iff hη]
    intro i
    simp only [Pi.sub_apply, Homeomorph.symm_trans_apply, coordUpdateHomeomorph_symm_apply]
    by_cases hik : i = k
    · subst hik
      rw [hL₁_inv, Function.update_of_ne hne, hy2_k, Function.update_self]
      have hsq : 2 * |α| * ε ^ 2 * (y p) ^ 2 ≤ 2 * |α| * ε * R ^ 2 := by
        have h1 : ε ^ 2 ≤ ε := by nlinarith
        have h2 : (y p) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs (y p)]
          exact pow_le_pow_left₀ (abs_nonneg _) hyp 2
        have h3 : 2 * |α| * ε ^ 2 ≤ 2 * |α| * ε := by nlinarith [abs_nonneg α]
        exact mul_le_mul h3 h2 (sq_nonneg _) (by positivity)
      exact (hxk_err.trans hsq).trans_lt hε_bound
    · by_cases hip : i = p
      · subst hip
        rw [Function.update_of_ne hne.symm]
        have hsq : 2 * |α| * ε * (y p) ^ 2 ≤ 2 * |α| * ε * R ^ 2 := by
          have h2 : (y p) ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs (y p)]
            exact pow_le_pow_left₀ (abs_nonneg _) hyp 2
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        exact (hyp_err.trans hsq).trans_lt hε_bound
      · rw [hL₁_inv, Function.update_of_ne hip, hy2, Function.update_of_ne hik, hy3,
          Function.update_of_ne hip, Function.update_of_ne hik, sub_self, norm_zero]
        exact hη

/-! ### 3. Affine Shear Conjugation and Single-Neuron Ridge Steps -/

/-- Linear shear automorphism on `Fin n → ℝ` replacing coordinate `k` by `∑ i, w i * x i`
when `w k ≠ 0`, while keeping all other coordinates fixed. -/
noncomputable def coordLinearShearEquiv {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toFun x j := if j = k then ∑ i, w i * x i else x j
  invFun u j :=
    if j = k then (w k)⁻¹ * (u k - ∑ i ∈ Finset.univ.erase k, w i * u i) else u j
  map_add' x y := funext fun j ↦ by
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp [hj]
  map_smul' r x := funext fun j ↦ by
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · simp [hj]
  left_inv x := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj
      simp only [↓reduceIte]
      have hsplit : ∑ i, w i * x i = w j * x j + ∑ i ∈ Finset.univ.erase j, w i * x i := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ w i * x i) (Finset.mem_univ j)]
      have hcongr : ∑ i ∈ Finset.univ.erase j, w i * (if i = j then ∑ r, w r * x r else x i) =
          ∑ i ∈ Finset.univ.erase j, w i * x i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hcongr, hsplit]
      field_simp
      ring
    · simp [hj]
  right_inv u := funext fun j ↦ by
    by_cases hj : j = k
    · subst hj
      simp only [↓reduceIte]
      have hsplit : ∑ i, w i *
            (if i = j then (w j)⁻¹ * (u j - ∑ r ∈ Finset.univ.erase j, w r * u r) else u i) =
          w j * ((w j)⁻¹ * (u j - ∑ r ∈ Finset.univ.erase j, w r * u r)) +
            ∑ i ∈ Finset.univ.erase j, w i * u i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [hsplit]
      field_simp
      ring
    · simp [hj]
  continuous_toFun := continuous_pi fun j ↦ by
    by_cases hj : j = k
    · rw [show (fun x : Fin n → ℝ ↦ if j = k then ∑ i, w i * x i else x j) =
          fun x ↦ ∑ i, w i * x i from funext fun x ↦ by simp [hj]]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    · rw [show (fun x : Fin n → ℝ ↦ if j = k then ∑ i, w i * x i else x j) =
          fun x ↦ x j from funext fun x ↦ by simp [hj]]
      exact continuous_apply j
  continuous_invFun := continuous_pi fun j ↦ by
    by_cases hj : j = k
    · rw [show (fun u : Fin n → ℝ ↦ if j = k then
            (w k)⁻¹ * (u k - ∑ i ∈ Finset.univ.erase k, w i * u i) else u j) =
          fun u ↦ (w k)⁻¹ * (u k - ∑ i ∈ Finset.univ.erase k, w i * u i) from
          funext fun u ↦ by simp [hj]]
      refine continuous_const.mul ((continuous_apply k).sub ?_)
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    · rw [show (fun u : Fin n → ℝ ↦ if j = k then
            (w k)⁻¹ * (u k - ∑ i ∈ Finset.univ.erase k, w i * u i) else u j) =
          fun u ↦ u j from funext fun u ↦ by simp [hj]]
      exact continuous_apply j

@[simp]
theorem coordLinearShearEquiv_apply_same {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (x : Fin n → ℝ) :
    coordLinearShearEquiv k w hw x k = ∑ i, w i * x i := by
  simp [coordLinearShearEquiv]

/-- Off-target coordinates `j ≠ k` are fixed by `coordLinearShearEquiv k w hw`. -/
theorem coordLinearShearEquiv_apply_ne {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    {j : Fin n} (hjk : j ≠ k) (x : Fin n → ℝ) :
    coordLinearShearEquiv k w hw x j = x j := by
  simp [coordLinearShearEquiv, hjk]

/-- Whenever `1 ≤ d₁`, `1 ≤ d₂`, and `0 < w k`, `coordLinearShearEquiv k w hw.ne'` belongs to
`SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_coordLinearShear {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (k : Fin (d₁ + d₂)) (w : Fin (d₁ + d₂) → ℝ) (hw : 0 < w k) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = coordLinearShearEquiv k w hw.ne' x := by
  let D : Fin (d₁ + d₂) → ℝ := Function.update (fun _ ↦ 1) k (w k)
  have hD : ∀ i, 0 < D i := fun i ↦ by
    by_cases hi : i = k
    · subst hi; simp [D, hw]
    · simp [D, hi]
  obtain ⟨H₀, hH₀, heq₀⟩ := splitAffineCouplingGen_posDiagonal d₁ d₂ hD
  have hfold : ∀ (L : List (Fin (d₁ + d₂))),
      L.Nodup → (∀ j ∈ L, j ≠ k) →
      ∃ H_L : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
        SplitAffineCouplingGen d₁ d₂ H_L ∧
          ∀ x r, H_L x r =
            if r = k then x k + (L.map fun j ↦ w j * x j).sum else x r := by
    intro L hnodup hne
    induction L with
    | nil =>
      refine ⟨Homeomorph.refl _, SplitAffineCouplingGen.refl, fun x r ↦ ?_⟩
      by_cases hr : r = k <;> simp [hr]
    | cons j js ih =>
      obtain ⟨H_js, hH_js, heq_js⟩ := ih hnodup.of_cons (fun j' hj' ↦ hne j' (by simp [hj']))
      have hkj : k ≠ j := (hne j (by simp)).symm
      obtain ⟨H_j, hH_j, heq_j⟩ := splitAffineCouplingGen_transvection hd₁ hd₂ ⟨k, j, hkj, w j⟩
      refine ⟨H_js.trans H_j, SplitAffineCouplingGen.trans hH_js hH_j, fun x r ↦ ?_⟩
      rw [Homeomorph.trans_apply, heq_j, Matrix.TransvectionStruct.toMatrix_mk]
      simp only [Matrix.transvection, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply,
        Matrix.single, Matrix.of_apply, dotProduct]
      have hmul : ∀ v : Fin (d₁ + d₂) → ℝ,
          (∑ i, ((if r = i then (1 : ℝ) else 0) + if k = r ∧ j = i then w j else 0) * v i) =
            v r + if r = k then w j * v j else 0 := by
        intro v
        have hsum :
            (∑ i, ((if r = i then (1 : ℝ) else 0) +
                if k = r ∧ j = i then w j else 0) * v i) =
              (∑ i, if r = i then v i else 0) +
                ∑ i, if k = r ∧ j = i then w j * v i else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsum]
        have h1 : (∑ i, if r = i then v i else 0) = v r := by simp [Finset.mem_univ]
        rw [h1]
        congr 1
        by_cases hrk : r = k
        · subst hrk
          simp [Finset.mem_univ]
        · have hfalse : ∀ i, ¬(k = r ∧ j = i) := fun i h ↦ hrk h.1.symm
          simp [hfalse, hrk]
      have hj_val : H_js x j = x j := by simp [heq_js x j, hkj.symm]
      rw [hmul, heq_js x r, hj_val]
      by_cases hrk : r = k
      · subst hrk
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        ring
      · simp [hrk]
  let L := (Finset.univ.erase k).toList
  obtain ⟨H_L, hH_L, heq_L⟩ := hfold L (Finset.nodup_toList _) (fun j hj ↦ by
    rw [Finset.mem_toList, Finset.mem_erase] at hj
    exact hj.1)
  refine ⟨H₀.trans H_L, SplitAffineCouplingGen.trans hH₀ hH_L, fun x ↦ funext fun r ↦ ?_⟩
  rw [Homeomorph.trans_apply, heq_L]
  by_cases hrk : r = k
  · subst hrk
    simp only [↓reduceIte]
    rw [heq₀, coordLinearShearEquiv_apply_same]
    have hD_r : D r = w r := by simp [D]
    rw [hD_r]
    have hmap : (L.map fun j ↦ w j * H₀ x j).sum = ∑ j ∈ Finset.univ.erase r, w j * x j := by
      have hcongr : (L.map fun j ↦ w j * H₀ x j) = L.map fun j ↦ w j * x j :=
        List.map_congr_left fun j hj ↦ by
          rw [Finset.mem_toList, Finset.mem_erase] at hj
          rw [heq₀]
          simp [D, hj.1]
      rw [hcongr]
      change ((Finset.univ.erase r).toList.map fun j ↦ w j * x j).sum = _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hmap]
    exact Finset.add_sum_erase Finset.univ (fun i ↦ w i * x i) (Finset.mem_univ r)
  · simp only [hrk, ↓reduceIte]
    rw [heq₀, coordLinearShearEquiv_apply_ne k w hw.ne' hrk]
    simp [D, hrk]

/-- Exact single-neuron `Real.arctan` ridge homeomorphism
`x ↦ x + (c * Real.arctan (∑ i, w i * x i + b)) • Pi.single k 1` when `w k ≠ 0` and
`|c * w k| ≤ 1 / 2`. -/
noncomputable def ridgeStepHomeomorph {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  let S := coordLinearShearEquiv k w hw
  S.toHomeomorph.trans ((coordUpdateHomeomorph k (arctanStepHomeomorph (c * w k) b hcw)).trans
    S.symm.toHomeomorph)

@[simp]
theorem ridgeStepHomeomorph_apply {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2) (x : Fin n → ℝ) :
    ridgeStepHomeomorph k w hw b c hcw x =
      x + (c * Real.arctan ((∑ i, w i * x i) + b)) • Pi.single k 1 := by
  let S := coordLinearShearEquiv k w hw
  have hgoal : S.symm (coordUpdateHomeomorph k (arctanStepHomeomorph (c * w k) b hcw) (S x)) =
      x + (c * Real.arctan ((∑ i, w i * x i) + b)) • Pi.single k 1 := by
    apply S.injective
    rw [S.apply_symm_apply]
    ext j
    by_cases hjk : j = k
    · subst hjk
      rw [coordUpdateHomeomorph_apply, Function.update_self, arctanStepHomeomorph_apply,
        coordLinearShearEquiv_apply_same, coordLinearShearEquiv_apply_same]
      have hsum :
          ∑ i, w i * (x + (c * Real.arctan (∑ r, w r * x r + b)) •
              (Pi.single j (1 : ℝ) : Fin n → ℝ)) i =
          (∑ i, w i * x i) + (c * w j) * Real.arctan (∑ r, w r * x r + b) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        have hsing : ∀ i, w i * (c * Real.arctan (∑ r, w r * x r + b) *
              (Pi.single j (1 : ℝ) : Fin n → ℝ) i) =
            if i = j then (c * w j) * Real.arctan (∑ r, w r * x r + b) else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
        simp [hsing]
      rw [hsum]
    · rw [coordUpdateHomeomorph_apply, Function.update_of_ne hjk,
        coordLinearShearEquiv_apply_ne k w hw hjk, coordLinearShearEquiv_apply_ne k w hw hjk]
      simp [hjk]
  exact hgoal

/-- Coordinates `j ≠ k` are fixed by `ridgeStepHomeomorph k w hw b c hcw`. -/
theorem ridgeStepHomeomorph_apply_ne {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2) {j : Fin n} (hjk : j ≠ k) (x : Fin n → ℝ) :
    ridgeStepHomeomorph k w hw b c hcw x j = x j := by
  rw [ridgeStepHomeomorph_apply]
  simp [hjk]

/-- Coordinates `j ≠ k` are fixed by `(ridgeStepHomeomorph k w hw b c hcw).symm`. -/
theorem ridgeStepHomeomorph_symm_apply_ne {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2) {j : Fin n} (hjk : j ≠ k) (y : Fin n → ℝ) :
    (ridgeStepHomeomorph k w hw b c hcw).symm y j = y j := by
  have h := ridgeStepHomeomorph_apply_ne k w hw b c hcw hjk
    ((ridgeStepHomeomorph k w hw b c hcw).symm y)
  rw [(ridgeStepHomeomorph k w hw b c hcw).apply_symm_apply] at h
  exact h.symm

/-- Global forward shift bound for `ridgeStepHomeomorph`. -/
theorem norm_ridgeStepHomeomorph_sub_le {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2) (x : Fin n → ℝ) :
    ‖ridgeStepHomeomorph k w hw b c hcw x - x‖ ≤ |c| * (Real.pi / 2) := by
  rw [ridgeStepHomeomorph_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul]
  have hpi : ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hi : i = k <;> simp [hi]
  have harc : |Real.arctan ((∑ i, w i * x i) + b)| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  calc |c| * |Real.arctan ((∑ i, w i * x i) + b)| * ‖(Pi.single k (1 : ℝ) : Fin n → ℝ)‖
      ≤ |c| * (Real.pi / 2) * 1 := by
        refine mul_le_mul ?_ hpi (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left harc (abs_nonneg c)
    _ = |c| * (Real.pi / 2) := mul_one _

/-- Global inverse shift bound for `ridgeStepHomeomorph`. -/
theorem norm_ridgeStepHomeomorph_symm_sub_le {n : ℕ} (k : Fin n) (w : Fin n → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2) (y : Fin n → ℝ) :
    ‖(ridgeStepHomeomorph k w hw b c hcw).symm y - y‖ ≤ |c| * (Real.pi / 2) := by
  let x := (ridgeStepHomeomorph k w hw b c hcw).symm y
  have hy : ridgeStepHomeomorph k w hw b c hcw x = y :=
    (ridgeStepHomeomorph k w hw b c hcw).apply_symm_apply y
  calc ‖x - y‖ = ‖x - ridgeStepHomeomorph k w hw b c hcw x‖ := by rw [hy]
    _ = ‖ridgeStepHomeomorph k w hw b c hcw x - x‖ := norm_sub_rev _ _
    _ ≤ |c| * (Real.pi / 2) := norm_ridgeStepHomeomorph_sub_le k w hw b c hcw x

/-- Any `ridgeStepHomeomorph` (`w k ≠ 0`, `|c * w k| ≤ 1 / 2`) is uniformly approximated in both
forward and inverse directions on compact sets by `SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_ridgeStep_approx {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (k : Fin (d₁ + d₂)) (w : Fin (d₁ + d₂) → ℝ) (hw : w k ≠ 0)
    (b c : ℝ) (hcw : |c * w k| ≤ 1 / 2)
    {K₁ K₂ : Set (Fin (d₁ + d₂) → ℝ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        (∀ x ∈ K₁, ‖H x - ridgeStepHomeomorph k w hw b c hcw x‖ < η) ∧
        (∀ y ∈ K₂, ‖H.symm y - (ridgeStepHomeomorph k w hw b c hcw).symm y‖ < η) := by
  have hpos_case : ∀ (w' : Fin (d₁ + d₂) → ℝ) (hw' : 0 < w' k) (b' c' : ℝ)
      (hcw' : |c' * w' k| ≤ 1 / 2),
      ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
        SplitAffineCouplingGen d₁ d₂ H ∧
          (∀ x ∈ K₁, ‖H x - ridgeStepHomeomorph k w' hw'.ne' b' c' hcw' x‖ < η) ∧
          (∀ y ∈ K₂, ‖H.symm y - (ridgeStepHomeomorph k w' hw'.ne' b' c' hcw').symm y‖ < η) := by
    intro w' hw' b' c' hcw'
    let S := coordLinearShearEquiv k w' hw'.ne'
    obtain ⟨HS, hHS, heqS⟩ := splitAffineCouplingGen_coordLinearShear hd₁ hd₂ k w' hw'
    have hHS_symm : SplitAffineCouplingGen d₁ d₂ HS.symm := hHS.symm
    let C₁ : Set (Fin (d₁ + d₂) → ℝ) := S '' K₁
    let C₂ : Set (Fin (d₁ + d₂) → ℝ) := S '' K₂
    have hC₁ : IsCompact C₁ := hK₁.image S.continuous
    have hC₂ : IsCompact C₂ := hK₂.image S.continuous
    obtain ⟨R₁, hR₁⟩ := hC₁.isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := hC₂.isBounded.subset_closedBall 0
    let R : ℝ := max (max R₁ R₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hsub₁ : C₁ ⊆ Metric.closedBall 0 R :=
      hR₁.trans (Metric.closedBall_subset_closedBall ((le_max_left R₁ R₂).trans (le_max_left _ _)))
    have hsub₂ : C₂ ⊆ Metric.closedBall 0 R :=
      hR₂.trans (Metric.closedBall_subset_closedBall ((le_max_right R₁ R₂).trans (le_max_left _ _)))
    let M_inv : ℝ := ‖(S.symm : (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin (d₁ + d₂) → ℝ))‖ + 1
    have hM_pos : 0 < M_inv := by positivity
    obtain ⟨HM, hHM, hHM_fwd, hHM_inv⟩ :=
      splitAffineCouplingGen_coordArctan_approx hd₁ hd₂ k (c' * w' k) b' hcw' hR (div_pos hη hM_pos)
    refine ⟨HS.trans (HM.trans HS.symm),
      SplitAffineCouplingGen.trans hHS (SplitAffineCouplingGen.trans hHM hHS_symm), ?_, ?_⟩
    · intro x hx
      have hSx_eq : HS x = S x := heqS x
      have hSinv_eq : ∀ z, HS.symm z = S.symm z := fun z ↦ by
        apply HS.injective
        rw [HS.apply_symm_apply, heqS, S.apply_symm_apply]
      have hSx_mem : S x ∈ Metric.closedBall 0 R := hsub₁ ⟨x, hx, rfl⟩
      have hdiff : (HS.trans (HM.trans HS.symm)) x -
            ridgeStepHomeomorph k w' hw'.ne' b' c' hcw' x =
          S.symm (HM (S x) -
            coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw') (S x)) := by
        have hstep : ridgeStepHomeomorph k w' hw'.ne' b' c' hcw' x =
            S.symm (coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw') (S x)) := rfl
        rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hSx_eq, hSinv_eq, hstep,
          ← map_sub S.symm]
      rw [hdiff]
      have hnorm := S.symm.toContinuousLinearMap.le_opNorm
        (HM (S x) - coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw') (S x))
      have hlt := hHM_fwd (S x) hSx_mem
      calc ‖S.symm (HM (S x) -
              coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw') (S x))‖
          ≤ ‖(S.symm : (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin (d₁ + d₂) → ℝ))‖ *
              ‖HM (S x) -
                coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw') (S x)‖ := hnorm
        _ ≤ M_inv * ‖HM (S x) -
              coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw') (S x)‖ :=
            mul_le_mul_of_nonneg_right (by simp [M_inv]) (norm_nonneg _)
        _ < M_inv * (η / M_inv) := mul_lt_mul_of_pos_left hlt hM_pos
        _ = η := mul_div_cancel₀ η hM_pos.ne'
    · intro y hy
      have hSy_eq : HS y = S y := heqS y
      have hSinv_eq : ∀ z, HS.symm z = S.symm z := fun z ↦ by
        apply HS.injective
        rw [HS.apply_symm_apply, heqS, S.apply_symm_apply]
      have hSy_mem : S y ∈ Metric.closedBall 0 R := hsub₂ ⟨y, hy, rfl⟩
      have hdiff : (HS.trans (HM.trans HS.symm)).symm y -
            (ridgeStepHomeomorph k w' hw'.ne' b' c' hcw').symm y =
          S.symm (HM.symm (S y) -
            (coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw')).symm (S y)) := by
        have hstep : (ridgeStepHomeomorph k w' hw'.ne' b' c' hcw').symm y =
            S.symm ((coordUpdateHomeomorph k
              (arctanStepHomeomorph (c' * w' k) b' hcw')).symm (S y)) := rfl
        rw [Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
          hSy_eq, hSinv_eq, hstep, ← map_sub S.symm]
      rw [hdiff]
      have hnorm := S.symm.toContinuousLinearMap.le_opNorm
        (HM.symm (S y) -
          (coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw')).symm (S y))
      have hlt := hHM_inv (S y) hSy_mem
      calc ‖S.symm (HM.symm (S y) -
              (coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw')).symm (S y))‖
          ≤ ‖(S.symm : (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin (d₁ + d₂) → ℝ))‖ *
              ‖HM.symm (S y) -
                (coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw')).symm
                  (S y)‖ := hnorm
        _ ≤ M_inv * ‖HM.symm (S y) -
              (coordUpdateHomeomorph k (arctanStepHomeomorph (c' * w' k) b' hcw')).symm (S y)‖ :=
            mul_le_mul_of_nonneg_right (by simp [M_inv]) (norm_nonneg _)
        _ < M_inv * (η / M_inv) := mul_lt_mul_of_pos_left hlt hM_pos
        _ = η := mul_div_cancel₀ η hM_pos.ne'
  rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
  · have hw'_pos : 0 < (-w) k := by simp [hw_neg]
    have hcw' : |(-c) * (-w) k| ≤ 1 / 2 := by simpa [neg_mul_neg] using hcw
    obtain ⟨H, hH, hfwd, hinv⟩ := hpos_case (-w) hw'_pos (-b) (-c) hcw'
    have heq_step : ridgeStepHomeomorph k (-w) hw'_pos.ne' (-b) (-c) hcw' =
        ridgeStepHomeomorph k w hw b c hcw := by
      ext x i
      simp only [ridgeStepHomeomorph_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib]
      have harc : Real.arctan (-(∑ r, w r * x r) + -b) = -Real.arctan ((∑ r, w r * x r) + b) := by
        rw [show -(∑ r, w r * x r) + -b = -((∑ r, w r * x r) + b) by ring, Real.arctan_neg]
      rw [harc]
      ring
    refine ⟨H, hH, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · simpa [heq_step] using hfwd x hx
    · simpa [heq_step] using hinv y hy
  · exact hpos_case w hw_pos b c hcw

end PaperLib.Analysis
