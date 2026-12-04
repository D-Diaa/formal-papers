/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniformly Convex Sets and Power-Uniform Convexity

Coordinate-free theory of uniformly convex subsets `C` of real seminormed spaces `E` with
modulus function `γ : ℝ → ℝ`, together with `(α, q)`-power-uniform convexity (`α > 0`, `q ≥ 2`):

- General definition `Optimization.IsUniformlyConvexSet`, characterization lemmas
  (`Optimization.isUniformlyConvexSet_def`, `Optimization.isUniformlyConvexSet_iff`), monotonicity
  with respect to the modulus (`Optimization.IsUniformlyConvexSet.mono_modulus`), and
  convexity (`Optimization.IsUniformlyConvexSet.convex`).
- Power-uniform convexity `Optimization.IsPowerUniformlyConvexSet` with lower modulus
  `r ↦ α * r ^ q`, projection to uniform convexity
  (`Optimization.IsPowerUniformlyConvexSet.isUniformlyConvexSet`), monotonicity in `α`
  (`Optimization.IsPowerUniformlyConvexSet.mono_alpha`), and convexity
  (`Optimization.IsPowerUniformlyConvexSet.convex`).
- Quadratic `(1 / (4 * R), 2)`-uniform convexity of closed balls `Metric.closedBall c R` (`R > 0`)
  in arbitrary real inner product spaces (`Optimization.isPowerUniformlyConvexSet_closedBall`),
  established via the inner-product parallelogram identity and `√(1 - t) ≤ 1 - t / 2`.
- Explicit `(α, p)`-uniform convexity of the `ℓ_p` unit ball in `EuclideanSpace ℝ (Fin d)` for all
  `d : ℕ` and `p ≥ 2` (`Optimization.isPowerUniformlyConvexSet_lpUnitBall`), proved via Clarkson's
  inequality, Bernoulli's inequality `(1 - t) ^ (1 / p) ≤ 1 - t / p`, and Hölder/Jensen bounds.
- Concrete positive and negative witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`
  (`Optimization.isPowerUniformlyConvexSet_closedBall_real`,
  `Optimization.not_isUniformlyConvexSet_unitSquare`).

## Main declarations

- **Uniformly convex sets**: `Optimization.IsUniformlyConvexSet`,
  `Optimization.isUniformlyConvexSet_def`, `Optimization.isUniformlyConvexSet_iff`,
  `Optimization.IsUniformlyConvexSet.isClosed`, `Optimization.IsUniformlyConvexSet.monotoneOn`,
  `Optimization.IsUniformlyConvexSet.nonneg`, `Optimization.IsUniformlyConvexSet.mem_combo`,
  `Optimization.IsUniformlyConvexSet.mono_modulus`, `Optimization.IsUniformlyConvexSet.convex`.
- **Power-uniformly convex sets**: `Optimization.IsPowerUniformlyConvexSet`,
  `Optimization.isPowerUniformlyConvexSet_def`, `Optimization.isPowerUniformlyConvexSet_iff`,
  `Optimization.IsPowerUniformlyConvexSet.pos_alpha`,
  `Optimization.IsPowerUniformlyConvexSet.two_le_exponent`,
  `Optimization.IsPowerUniformlyConvexSet.isUniformlyConvexSet`,
  `Optimization.IsPowerUniformlyConvexSet.mono_alpha`,
  `Optimization.IsPowerUniformlyConvexSet.convex`.
- **Canonical geometric examples & sharpness witnesses**:
  `Optimization.isPowerUniformlyConvexSet_closedBall`,
  `Optimization.isPowerUniformlyConvexSet_lpUnitBall`,
  `Optimization.isPowerUniformlyConvexSet_closedBall_real`,
  `Optimization.not_isUniformlyConvexSet_unitSquare`.
-/

noncomputable section

open Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### Uniformly convex sets and power-uniform convexity -/

section Basic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `C : Set E` of a real seminormed space is *uniformly convex* with modulus
`γ : ℝ → ℝ` if `C` is closed, `γ` is monotone and nonnegative on `[0, ∞)`, and for every
`x, y ∈ C`, `η ∈ [0, 1]`, and unit vector `z : E` (`‖z‖ = 1`), the perturbed convex combination
`η • x + (1 - η) • y + (η * (1 - η) * γ ‖x - y‖) • z` belongs to `C`. -/
@[expose] public def IsUniformlyConvexSet (C : Set E) (γ : ℝ → ℝ) : Prop :=
  IsClosed C ∧ MonotoneOn γ (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ γ r) ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ z : E, ‖z‖ = 1 →
      η • x + (1 - η) • y + (η * (1 - η) * γ ‖x - y‖) • z ∈ C

/-- Definitional unfolding of `IsUniformlyConvexSet`. -/
public theorem isUniformlyConvexSet_def {C : Set E} {γ : ℝ → ℝ} :
    IsUniformlyConvexSet C γ ↔
      IsClosed C ∧ MonotoneOn γ (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ γ r) ∧
        ∀ x ∈ C, ∀ y ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ z : E, ‖z‖ = 1 →
          η • x + (1 - η) • y + (η * (1 - η) * γ ‖x - y‖) • z ∈ C :=
  Iff.rfl

/-- Characterization of `IsUniformlyConvexSet`. -/
public theorem isUniformlyConvexSet_iff {C : Set E} {γ : ℝ → ℝ} :
    IsUniformlyConvexSet C γ ↔
      IsClosed C ∧ MonotoneOn γ (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ γ r) ∧
        ∀ x ∈ C, ∀ y ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ z : E, ‖z‖ = 1 →
          η • x + (1 - η) • y + (η * (1 - η) * γ ‖x - y‖) • z ∈ C :=
  Iff.rfl

public theorem IsUniformlyConvexSet.isClosed {C : Set E} {γ : ℝ → ℝ}
    (h : IsUniformlyConvexSet C γ) : IsClosed C :=
  h.1

public theorem IsUniformlyConvexSet.monotoneOn {C : Set E} {γ : ℝ → ℝ}
    (h : IsUniformlyConvexSet C γ) : MonotoneOn γ (Set.Ici 0) :=
  h.2.1

public theorem IsUniformlyConvexSet.nonneg {C : Set E} {γ : ℝ → ℝ}
    (h : IsUniformlyConvexSet C γ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r :=
  h.2.2.1 r hr

public theorem IsUniformlyConvexSet.mem_combo {C : Set E} {γ : ℝ → ℝ}
    (h : IsUniformlyConvexSet C γ) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) {z : E} (hz : ‖z‖ = 1) :
    η • x + (1 - η) • y + (η * (1 - η) * γ ‖x - y‖) • z ∈ C :=
  h.2.2.2 x hx y hy η hη z hz

/-- Every uniformly convex set is convex. -/
public theorem IsUniformlyConvexSet.convex {C : Set E} {γ : ℝ → ℝ}
    (h : IsUniformlyConvexSet C γ) : Convex ℝ C := by
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  rw [hb_eq]
  set w : E := a • x + (1 - a) • y
  by_cases hz_ex : ∃ z : E, ‖z‖ = 1
  · obtain ⟨z, hz⟩ := hz_ex
    set r : ℝ := a * (1 - a) * γ ‖x - y‖
    have hr_nonneg : 0 ≤ r :=
      mul_nonneg (mul_nonneg ha (by linarith)) (h.nonneg (norm_nonneg _))
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · have hw := h.mem_combo hx hy ha_mem hz
      simpa [w, r, ← hr0] using hw
    · have hu : w + r • z ∈ C := h.mem_combo hx hy ha_mem hz
      have hv : w - r • z ∈ C := by
        have hnz : ‖-z‖ = 1 := by rw [norm_neg, hz]
        have hv' := h.mem_combo hx hy ha_mem hnz
        rwa [smul_neg, ← sub_eq_add_neg] at hv'
      have huv_norm : ‖w + r • z - (w - r • z)‖ = 2 * r := by
        have hdiff : (w + r • z) - (w - r • z) = (2 * r) • z := by module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), hz, mul_one]
      set c : ℝ := γ (2 * r)
      let g : ℝ → ℝ := fun η ↦ (2 * η - 1) * r + η * (1 - η) * c
      have hg_cont : Continuous g := by fun_prop
      have hg0 : g 0 ≤ 0 := by simp [g]; linarith
      have hg1 : 0 ≤ g 1 := by simp [g]; linarith
      obtain ⟨η, hη, hgη⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hg_cont.continuousOn
        ⟨hg0, hg1⟩
      have hmem := h.mem_combo hu hv hη hz
      have hcomb : η • (w + r • z) + (1 - η) • (w - r • z) +
          (η * (1 - η) * γ ‖(w + r • z) - (w - r • z)‖) • z = w + (g η) • z := by
        rw [huv_norm]
        simp only [g, c]
        module
      rw [hcomb, hgη, zero_smul, add_zero] at hmem
      exact hmem
  · have hnorm_zero : ∀ v : E, ‖v‖ = 0 := by
      intro v
      by_contra hv
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      refine hz_ex ⟨‖v‖⁻¹ • v, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hdist : dist w x = 0 := by rw [dist_eq_norm, hnorm_zero]
    rw [← h.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    exact ⟨x, hx, by linarith⟩

/-- Decreasing a uniformly convex set's modulus on `[0, ∞)` preserves uniform convexity. -/
theorem IsUniformlyConvexSet.mono_modulus {C : Set E} {γ γ' : ℝ → ℝ}
    (h : IsUniformlyConvexSet C γ) (hmono : MonotoneOn γ' (Set.Ici 0))
    (hnonneg : ∀ r ≥ 0, 0 ≤ γ' r) (hle : ∀ r ≥ 0, γ' r ≤ γ r) :
    IsUniformlyConvexSet C γ' := by
  refine ⟨h.isClosed, hmono, hnonneg, fun x hx y hy η hη z hz ↦ ?_⟩
  set w : E := η • x + (1 - η) • y
  set r : ℝ := ‖x - y‖
  have hr : 0 ≤ r := norm_nonneg _
  have hw0 : w ∈ C := h.convex hx hy hη.1 (sub_nonneg.mpr hη.2) (add_sub_cancel η 1)
  have hw1 : w + (η * (1 - η) * γ r) • z ∈ C := h.mem_combo hx hy hη hz
  rcases eq_or_lt_of_le (hnonneg r hr) with hγ0 | hγ_pos
  · simpa [w, r, ← hγ0] using hw0
  · have hγ_pos' : 0 < γ r := lt_of_lt_of_le hγ_pos (hle r hr)
    set t : ℝ := γ' r / γ r
    have ht0 : 0 ≤ t := div_nonneg hγ_pos.le hγ_pos'.le
    have ht1 : t ≤ 1 := (div_le_one hγ_pos').mpr (hle r hr)
    have hconv := h.convex hw1 hw0 ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    have hlin : t • (w + (η * (1 - η) * γ r) • z) + (1 - t) • w =
        w + (η * (1 - η) * γ' r) • z := by
      have ht_mul : t * γ r = γ' r := div_mul_cancel₀ _ hγ_pos'.ne'
      calc
        t • (w + (η * (1 - η) * γ r) • z) + (1 - t) • w
            = (t + (1 - t)) • w + (η * (1 - η) * (t * γ r)) • z := by module
        _ = w + (η * (1 - η) * γ' r) • z := by rw [add_sub_cancel, one_smul, ht_mul]
    rwa [hlin] at hconv

/-- A subset `C : Set E` is `(α, q)`-power-uniformly convex if `0 < α`, `2 ≤ q`, and `C` is
uniformly convex with some modulus `γ` dominating `r ↦ α * r ^ q` on `[0, ∞)`. -/
def IsPowerUniformlyConvexSet (C : Set E) (α q : ℝ) : Prop :=
  0 < α ∧ 2 ≤ q ∧ ∃ γ : ℝ → ℝ, IsUniformlyConvexSet C γ ∧ ∀ r ≥ 0, α * r ^ q ≤ γ r

/-- Definitional unfolding of `IsPowerUniformlyConvexSet`. -/
theorem isPowerUniformlyConvexSet_def {C : Set E} {α q : ℝ} :
    IsPowerUniformlyConvexSet C α q ↔
      0 < α ∧ 2 ≤ q ∧ ∃ γ : ℝ → ℝ, IsUniformlyConvexSet C γ ∧ ∀ r ≥ 0, α * r ^ q ≤ γ r :=
  Iff.rfl

/-- Simplification characterization of `IsPowerUniformlyConvexSet`. -/
@[simp, grind =]
theorem isPowerUniformlyConvexSet_iff {C : Set E} {α q : ℝ} :
    IsPowerUniformlyConvexSet C α q ↔
      0 < α ∧ 2 ≤ q ∧ ∃ γ : ℝ → ℝ, IsUniformlyConvexSet C γ ∧ ∀ r ≥ 0, α * r ^ q ≤ γ r :=
  Iff.rfl

theorem IsPowerUniformlyConvexSet.pos_alpha {C : Set E} {α q : ℝ}
    (h : IsPowerUniformlyConvexSet C α q) : 0 < α :=
  h.1

theorem IsPowerUniformlyConvexSet.two_le_exponent {C : Set E} {α q : ℝ}
    (h : IsPowerUniformlyConvexSet C α q) : 2 ≤ q :=
  h.2.1

/-- Extracting uniform convexity with modulus `r ↦ α * r ^ q` from `(α, q)`-power-uniform
convexity. -/
theorem IsPowerUniformlyConvexSet.isUniformlyConvexSet {C : Set E} {α q : ℝ}
    (h : IsPowerUniformlyConvexSet C α q) :
    IsUniformlyConvexSet C (fun r ↦ α * r ^ q) := by
  obtain ⟨hα, hq, γ, hγ, hbound⟩ := h
  refine hγ.mono_modulus ?_ ?_ hbound
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr₁ hr₁₂ (by linarith)) hα.le
  · intro r hr
    exact mul_nonneg hα.le (Real.rpow_nonneg hr q)

/-- Monotonicity of `IsPowerUniformlyConvexSet` in the lower-bound constant `α > 0`. -/
theorem IsPowerUniformlyConvexSet.mono_alpha {C : Set E} {α α' q : ℝ}
    (h : IsPowerUniformlyConvexSet C α q) (hα' : 0 < α') (hle : α' ≤ α) :
    IsPowerUniformlyConvexSet C α' q := by
  obtain ⟨_, hq, γ, hγ, hbound⟩ := h
  refine ⟨hα', hq, γ, hγ, fun r hr ↦ ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr q)) (hbound r hr)

/-- Every power-uniformly convex set is convex. -/
theorem IsPowerUniformlyConvexSet.convex {C : Set E} {α q : ℝ}
    (h : IsPowerUniformlyConvexSet C α q) : Convex ℝ C :=
  h.isUniformlyConvexSet.convex

end Basic

/-! ### Closed balls in real inner product spaces -/

section InnerProductBall

private lemma inner_norm_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (η : ℝ) :
    ‖η • u + (1 - η) • v‖ ^ 2 =
      η * ‖u‖ ^ 2 + (1 - η) * ‖v‖ ^ 2 - η * (1 - η) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [RCLike.conj_to_real]
  ring

private lemma sqrt_one_sub_le {t : ℝ} (ht1 : t ≤ 1) :
    Real.sqrt (1 - t) ≤ 1 - t / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have hsq : 0 ≤ (t / 2) ^ 2 := sq_nonneg _
  linarith [show (1 - t / 2) ^ 2 = 1 - t + (t / 2) ^ 2 by ring]

/-- In any real inner product space `E`, every closed ball `Metric.closedBall c R` of radius
`R > 0` is `(1 / (4 * R), 2)`-power-uniformly convex. -/
theorem isPowerUniformlyConvexSet_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) {R : ℝ} (hR : 0 < R) :
    IsPowerUniformlyConvexSet (Metric.closedBall c R) (1 / (4 * R)) 2 := by
  set α : ℝ := 1 / (4 * R)
  have hα : 0 < α := by positivity
  refine ⟨hα, le_rfl, fun r ↦ α * r ^ (2 : ℝ), ?_, fun r _ ↦ le_rfl⟩
  refine ⟨Metric.isClosed_closedBall, ?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp only
    rw [Real.rpow_two, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rwa [abs_of_nonneg hr₁, abs_of_nonneg hr₂])) hα.le
  · intro r _
    exact mul_nonneg hα.le (Real.rpow_nonneg (by positivity) _)
  · intro x hx y hy η hη z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy ⊢
    set u : E := x - c
    set v : E := y - c
    have huv : u - v = x - y := by simp only [u, v]; abel
    have hshift : η • x + (1 - η) • y + (η * (1 - η) * (α * ‖x - y‖ ^ (2 : ℝ))) • z - c =
        (η • u + (1 - η) • v) + (η * (1 - η) * (α * ‖u - v‖ ^ 2)) • z := by
      rw [huv, Real.rpow_two]
      simp only [u, v]
      module
    rw [hshift]
    set s : ℝ := η * (1 - η) * (α * ‖u - v‖ ^ 2)
    have hs_nonneg : 0 ≤ s :=
      mul_nonneg (mul_nonneg hη.1 (sub_nonneg.mpr hη.2)) (mul_nonneg hα.le (sq_nonneg _))
    have htri : ‖(η • u + (1 - η) • v) + s • z‖ ≤ ‖η • u + (1 - η) • v‖ + s := by
      calc
        ‖(η • u + (1 - η) • v) + s • z‖
            ≤ ‖η • u + (1 - η) • v‖ + ‖s • z‖ := norm_add_le _ _
        _ = ‖η • u + (1 - η) • v‖ + s := by
            rw [norm_smul, Real.norm_of_nonneg hs_nonneg, hz, mul_one]
    have hsq_bound : ‖η • u + (1 - η) • v‖ ^ 2 ≤ R ^ 2 - η * (1 - η) * ‖u - v‖ ^ 2 := by
      rw [inner_norm_combo_sq]
      have hu2 : ‖u‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg hR.le])
      have hv2 : ‖v‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg hR.le])
      nlinarith [hη.1, sub_nonneg.mpr hη.2]
    set t : ℝ := η * (1 - η) * ‖u - v‖ ^ 2 / R ^ 2
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have ht1 : t ≤ 1 := by
      rw [div_le_one hR2]
      linarith [sq_nonneg ‖η • u + (1 - η) • v‖]
    have hnorm_combo : ‖η • u + (1 - η) • v‖ ≤ R * Real.sqrt (1 - t) := by
      have h1 : ‖η • u + (1 - η) • v‖ ^ 2 ≤ (R * Real.sqrt (1 - t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1)]
        have hRt : R ^ 2 * (1 - t) = R ^ 2 - η * (1 - η) * ‖u - v‖ ^ 2 := by
          simp only [t]
          field_simp [hR2.ne']
        linarith
      nlinarith [norm_nonneg (η • u + (1 - η) • v),
        mul_nonneg hR.le (Real.sqrt_nonneg (1 - t))]
    have hsqrt : R * Real.sqrt (1 - t) ≤ R * (1 - t / 2) :=
      mul_le_mul_of_nonneg_left (sqrt_one_sub_le ht1) hR.le
    have hcancel : R * (1 - t / 2) + s = R - η * (1 - η) * ‖u - v‖ ^ 2 / (4 * R) := by
      simp only [t, s, α]
      field_simp [hR.ne']
      ring
    have hnonneg_tail : 0 ≤ η * (1 - η) * ‖u - v‖ ^ 2 / (4 * R) :=
      div_nonneg (mul_nonneg (mul_nonneg hη.1 (sub_nonneg.mpr hη.2)) (sq_nonneg _)) (by positivity)
    linarith

end InnerProductBall

/-! ### `ℓ_p` unit balls in `EuclideanSpace ℝ (Fin d)` -/

section LpUnitBall

private lemma rpow_two_mul_half {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    (x ^ (2 : ℝ)) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_mul hx]
  ring_nf

private lemma rpow_le_self_of_nonneg_le_one {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq : 1 ≤ q) :
    x ^ q ≤ x := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [Real.zero_rpow hq0.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hq

private lemma add_rpow_le_rpow_add_of_one_le {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : 1 ≤ q) : u ^ q + v ^ q ≤ (u + v) ^ q := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hq0.ne']
  · have hu_le : u / (u + v) ≤ 1 := (div_le_one huv_pos).mpr (by linarith)
    have hv_le : v / (u + v) ≤ 1 := (div_le_one huv_pos).mpr (by linarith)
    have hu_pow : (u / (u + v)) ^ q ≤ u / (u + v) :=
      rpow_le_self_of_nonneg_le_one (div_nonneg hu huv_pos.le) hu_le hq
    have hv_pow : (v / (u + v)) ^ q ≤ v / (u + v) :=
      rpow_le_self_of_nonneg_le_one (div_nonneg hv huv_pos.le) hv_le hq
    rw [Real.div_rpow hu huv_pos.le] at hu_pow
    rw [Real.div_rpow hv huv_pos.le] at hv_pow
    have hsum : (u ^ q + v ^ q) / (u + v) ^ q ≤ 1 := by
      calc
        (u ^ q + v ^ q) / (u + v) ^ q = u ^ q / (u + v) ^ q + v ^ q / (u + v) ^ q :=
          add_div _ _ _
        _ ≤ u / (u + v) + v / (u + v) := add_le_add hu_pow hv_pow
        _ = (u + v) / (u + v) := (add_div _ _ _).symm
        _ = 1 := div_self huv_pos.ne'
    exact (div_le_one (Real.rpow_pos_of_pos huv_pos q)).mp hsum

private lemma rpow_sum_convex {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz0 : ∀ i ∈ s, 0 ≤ z i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ s, w i * z i) ^ q ≤ ∑ i ∈ s, w i * z i ^ q := by
  have hq0 : 0 < q := by linarith
  set S : ℝ := ∑ i ∈ s, w i * z i
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (hz0 i hi)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i * z i ^ q :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (Real.rpow_nonneg (hz0 i hi) q)
    rw [← hS0, Real.zero_rpow hq0.ne']
    exact hsum_nonneg
  · have ha : 0 ≤ 1 / q := div_nonneg zero_le_one hq0.le
    have hb : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq0).mpr hq)
    have hterm : ∀ i ∈ s, w i * (z i / S) ≤
        (1 / q) * (w i * (z i / S) ^ q) + (1 - 1 / q) * w i := by
      intro i hi
      have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb
        (Real.rpow_nonneg (div_nonneg (hz0 i hi) hS_pos.le) q) zero_le_one
        (add_sub_cancel (1 / q) 1)
      rw [← Real.rpow_mul (div_nonneg (hz0 i hi) hS_pos.le),
        mul_one_div_cancel hq0.ne', Real.rpow_one, Real.one_rpow, mul_one] at hgm
      have hmul := mul_le_mul_of_nonneg_left hgm (hw0 i hi)
      linarith [show w i * ((1 / q) * (z i / S) ^ q + (1 - 1 / q) * 1) =
        (1 / q) * (w i * (z i / S) ^ q) + (1 - 1 / q) * w i by ring]
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ i ∈ s, w i * (z i / S) = 1 := by
      have : ∀ i ∈ s, w i * (z i / S) = (w i * z i) / S := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_div, div_self hS_pos.ne']
    have hrhs : ∑ i ∈ s, ((1 / q) * (w i * (z i / S) ^ q) + (1 - 1 / q) * w i) =
        (1 / q) * ((∑ i ∈ s, w i * z i ^ q) / S ^ q) + (1 - 1 / q) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
      have : ∀ i ∈ s, w i * (z i / S) ^ q = (w i * z i ^ q) / S ^ q := by
        intro i hi
        rw [Real.div_rpow (hz0 i hi) hS_pos.le]
        ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_div]
    rw [hlhs, hrhs] at hsum
    have hdiv : 1 ≤ (∑ i ∈ s, w i * z i ^ q) / S ^ q := by
      have : 1 / q ≤ (1 / q) * ((∑ i ∈ s, w i * z i ^ q) / S ^ q) := by linarith
      exact (mul_le_mul_iff_of_pos_left (div_pos zero_lt_one hq0)).mp
        (by simpa [mul_one] using this)
    exact (one_le_div (Real.rpow_pos_of_pos hS_pos q)).mp hdiv

private lemma rpow_arith_mean2 {w₁ w₂ x₁ x₂ q : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hq : 1 ≤ q) :
    (w₁ * x₁ + w₂ * x₂) ^ q ≤ w₁ * x₁ ^ q + w₂ * x₂ ^ q := by
  let w : Fin 2 → ℝ := ![w₁, w₂]
  let z : Fin 2 → ℝ := ![x₁, x₂]
  have h := rpow_sum_convex Finset.univ w z
    (fun i _ ↦ by fin_cases i <;> simpa [w])
    (by simp [w, Fin.sum_univ_two, hw])
    (fun i _ ↦ by fin_cases i <;> simpa [z]) hq
  simpa [w, z, Fin.sum_univ_two] using h

private lemma rpow_add_le_two_rpow {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 1 ≤ q) :
    (u + v) ^ q ≤ (2 : ℝ) ^ (q - 1) * (u ^ q + v ^ q) := by
  have hmean := rpow_arith_mean2
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num) hu hv hq
  have huv : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 := by ring
  rw [huv, Real.div_rpow (add_nonneg hu hv) (by norm_num)] at hmean
  have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    have : (1 : ℝ) + (q - 1) = q := by ring
    conv_lhs => rw [← this, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hmul := mul_le_mul_of_nonneg_left hmean h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne', h2q] at hmul
  linarith [show 2 * (2 : ℝ) ^ (q - 1) * ((1 / 2 : ℝ) * u ^ q + (1 / 2 : ℝ) * v ^ q) =
    (2 : ℝ) ^ (q - 1) * (u ^ q + v ^ q) by ring]

private lemma scalar_clarkson_ge_two (a b : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    |a + b| ^ p + |a - b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hq : 1 ≤ p / 2 := by linarith
  have hu : 0 ≤ |a + b| ^ (2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hv : 0 ≤ |a - b| ^ (2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have h1 : |a + b| ^ p + |a - b| ^ p ≤ (|a + b| ^ (2 : ℝ) + |a - b| ^ (2 : ℝ)) ^ (p / 2) := by
    rw [← rpow_two_mul_half (abs_nonneg (a + b)) p, ← rpow_two_mul_half (abs_nonneg (a - b)) p]
    exact add_rpow_le_rpow_add_of_one_le hu hv hq
  have hpara : |a + b| ^ (2 : ℝ) + |a - b| ^ (2 : ℝ) =
      2 * (|a| ^ (2 : ℝ) + |b| ^ (2 : ℝ)) := by
    simp only [Real.rpow_two, sq_abs]
    ring
  have h2 : (|a + b| ^ (2 : ℝ) + |a - b| ^ (2 : ℝ)) ^ (p / 2) ≤
      (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    rw [hpara, Real.mul_rpow (by norm_num)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
    have h3 := rpow_add_le_two_rpow (Real.rpow_nonneg (abs_nonneg a) (2 : ℝ))
      (Real.rpow_nonneg (abs_nonneg b) (2 : ℝ)) hq
    rw [rpow_two_mul_half (abs_nonneg a) p, rpow_two_mul_half (abs_nonneg b) p] at h3
    have hmul := mul_le_mul_of_nonneg_left h3
      (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (p / 2))
    have h2pow : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2 - 1) = (2 : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    calc
      (2 : ℝ) ^ (p / 2) * (|a| ^ (2 : ℝ) + |b| ^ (2 : ℝ)) ^ (p / 2)
          ≤ (2 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (p / 2 - 1) * (|a| ^ p + |b| ^ p)) := hmul
      _ = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by rw [← mul_assoc, h2pow]
  exact le_trans h1 h2

private lemma scalar_clarkson_combo_half (a b : ℝ) {p : ℝ} (hp : 2 ≤ p)
    {η : ℝ} (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    |η * a + (1 - η) * b| ^ p + η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p ≤
      η * |a| ^ p + (1 - η) * |b| ^ p := by
  have hp1 : 1 ≤ p := by linarith
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    have : (1 : ℝ) + (p - 1) = p := by ring
    conv_lhs => rw [← this, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hcombo : η * a + (1 - η) * b = (2 * η) * ((a + b) / 2) + (1 - 2 * η) * b := by ring
  have htri : |η * a + (1 - η) * b| ≤ (2 * η) * |(a + b) / 2| + (1 - 2 * η) * |b| := by
    rw [hcombo]
    calc
      |(2 * η) * ((a + b) / 2) + (1 - 2 * η) * b|
          ≤ |(2 * η) * ((a + b) / 2)| + |(1 - 2 * η) * b| := abs_add_le _ _
      _ = (2 * η) * |(a + b) / 2| + (1 - 2 * η) * |b| := by
          rw [abs_mul (2 * η), abs_mul (1 - 2 * η),
            abs_of_nonneg (show 0 ≤ 2 * η by linarith),
            abs_of_nonneg (show 0 ≤ 1 - 2 * η by linarith)]
  have hpow1 : |η * a + (1 - η) * b| ^ p ≤
      ((2 * η) * |(a + b) / 2| + (1 - 2 * η) * |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
  have hmean := rpow_arith_mean2
    (show (0 : ℝ) ≤ 2 * η by linarith) (show (0 : ℝ) ≤ 1 - 2 * η by linarith)
    (by ring) (abs_nonneg ((a + b) / 2)) (abs_nonneg b) hp1
  have hmid : |(a + b) / 2| ^ p = |a + b| ^ p / (2 * (2 : ℝ) ^ (p - 1)) := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
      Real.div_rpow (abs_nonneg _) (by norm_num), h2p]
  have hcl := scalar_clarkson_ge_two a b hp
  have hmid_le : (2 * η) * |(a + b) / 2| ^ p ≤
      η * (|a| ^ p + |b| ^ p) - η * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p := by
    rw [hmid]
    have hdiv : |a + b| ^ p / (2 * (2 : ℝ) ^ (p - 1)) ≤
        (|a| ^ p + |b| ^ p) / 2 - |a - b| ^ p / (2 * (2 : ℝ) ^ (p - 1)) := by
      rw [le_sub_iff_add_le, ← add_div]
      calc
        (|a + b| ^ p + |a - b| ^ p) / (2 * (2 : ℝ) ^ (p - 1))
            ≤ ((2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p)) / (2 * (2 : ℝ) ^ (p - 1)) :=
              div_le_div_of_nonneg_right hcl (by positivity)
        _ = (|a| ^ p + |b| ^ p) / 2 := by field_simp [h2pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 * η by linarith)
    calc
      (2 * η) * (|a + b| ^ p / (2 * (2 : ℝ) ^ (p - 1)))
          ≤ (2 * η) * ((|a| ^ p + |b| ^ p) / 2 - |a - b| ^ p / (2 * (2 : ℝ) ^ (p - 1))) := hmul
      _ = η * (|a| ^ p + |b| ^ p) - η * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p := by
          field_simp [h2pos.ne']
  have hrem : η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p ≤
      η * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p := by
    have hnonneg : 0 ≤ η * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p :=
      mul_nonneg (mul_nonneg hη0 (by positivity)) (Real.rpow_nonneg (abs_nonneg _) p)
    nlinarith
  linarith

private lemma scalar_clarkson_combo (a b : ℝ) {p : ℝ} (hp : 2 ≤ p)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    |η * a + (1 - η) * b| ^ p + η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p ≤
      η * |a| ^ p + (1 - η) * |b| ^ p := by
  rcases le_or_gt η (1 / 2) with hle | hgt
  · exact scalar_clarkson_combo_half a b hp hη.1 hle
  · have hsym := scalar_clarkson_combo_half b a hp (sub_nonneg.mpr hη.2) (by linarith)
    have h1 : (1 - η) * b + (1 - (1 - η)) * a = η * a + (1 - η) * b := by ring
    have h2 : |b - a| = |a - b| := abs_sub_comm b a
    have h3 : (1 - η) * (1 - (1 - η)) * (1 / (2 : ℝ) ^ (p - 1)) * |b - a| ^ p =
        η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) * |a - b| ^ p := by
      rw [h2]; ring
    have h4 : (1 - η) * |b| ^ p + (1 - (1 - η)) * |a| ^ p =
        η * |a| ^ p + (1 - η) * |b| ^ p := by ring
    rwa [h1, h3, h4] at hsym

private lemma bernoulli_one_sub_rpow {t p : ℝ} (ht1 : t ≤ 1) (hp : 1 ≤ p) :
    (1 - t) ^ (1 / p) ≤ 1 - t / p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hw2 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (sub_nonneg.mpr ht1) zero_le_one (add_sub_cancel (1 / p) 1)
  rw [Real.one_rpow, mul_one] at hgm
  linarith [show (1 / p) * (1 - t) + (1 - 1 / p) * 1 = 1 - t / p by ring]

private lemma lp_norm_rpow_le_holder {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 2 ≤ p) :
    (max 1 (d : ℝ)) ^ (-(p / 2 - 1)) * ‖v‖ ^ p ≤ ∑ i : Fin d, |v i| ^ p := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0, Real.zero_rpow hp0.ne']
  · have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hmax : max 1 (d : ℝ) = (d : ℝ) := max_eq_right hd_ge1
    rw [hmax]
    have hmean := rpow_sum_convex (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ) / (d : ℝ)) (fun i ↦ |v i| ^ (2 : ℝ))
      (fun _ _ ↦ div_nonneg zero_le_one hd_pos.le)
      (by simp [Finset.sum_const, Finset.card_univ, mul_inv_cancel₀ hd_pos.ne'])
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (show 1 ≤ p / 2 by linarith)
    have hsum_sq : ∑ i : Fin d, |v i| ^ (2 : ℝ) = ‖v‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two, EuclideanSpace.norm_sq_eq]
      simp
    have hfactor : ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * |v i| ^ (2 : ℝ) =
        ‖v‖ ^ (2 : ℝ) / (d : ℝ) := by
      rw [← Finset.mul_sum, hsum_sq]
      ring
    have hrhs : ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * (|v i| ^ (2 : ℝ)) ^ (p / 2) =
        (∑ i : Fin d, |v i| ^ p) / (d : ℝ) := by
      simp_rw [rpow_two_mul_half (abs_nonneg _) p, ← Finset.mul_sum]
      ring
    rw [hfactor, hrhs, Real.div_rpow (Real.rpow_nonneg (norm_nonneg v) _) hd_pos.le,
      rpow_two_mul_half (norm_nonneg v) p] at hmean
    have hmul := mul_le_mul_of_nonneg_right hmean hd_pos.le
    rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
    have hpow_eq : (d : ℝ) ^ (-(p / 2 - 1)) * ‖v‖ ^ p = ‖v‖ ^ p / (d : ℝ) ^ (p / 2) * (d : ℝ) := by
      have hexp : -(p / 2 - 1) = (1 : ℝ) - p / 2 := by ring
      rw [hexp, Real.rpow_sub hd_pos, Real.rpow_one]
      ring
    linarith

private lemma unit_l2_lp_sum_le_one {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ = 1)
    {p : ℝ} (hp : 2 ≤ p) : ∑ i : Fin d, |z i| ^ p ≤ 1 := by
  have hsq : ∑ i : Fin d, |z i| ^ (2 : ℝ) = 1 := by
    have := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow] at this
    simpa [Real.rpow_two] using this.symm
  have hle1 : ∀ i : Fin d, |z i| ≤ 1 := by
    intro i
    have hi_sq : |z i| ^ (2 : ℝ) ≤ 1 := by
      rw [← hsq]
      exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    rw [Real.rpow_two] at hi_sq
    nlinarith [abs_nonneg (z i)]
  calc
    ∑ i : Fin d, |z i| ^ p
        ≤ ∑ i : Fin d, |z i| ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← rpow_two_mul_half (abs_nonneg _) p]
          exact rpow_le_self_of_nonneg_le_one
            (Real.rpow_nonneg (abs_nonneg _) _)
            (by rw [Real.rpow_two]; nlinarith [hle1 i, abs_nonneg (z i)])
            (show 1 ≤ p / 2 by linarith)
    _ = 1 := hsq

private lemma lp_triangle_rpow_le {d : ℕ} (w z : Fin d → ℝ) {s p : ℝ}
    (hs : 0 ≤ s) (hp : 1 ≤ p) :
    (∑ i : Fin d, |w i + s * z i| ^ p) ^ (1 / p) ≤
      (∑ i : Fin d, |w i| ^ p) ^ (1 / p) + s * (∑ i : Fin d, |z i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  let pE : ENNReal := ENNReal.ofReal p
  have hpE_one : 1 ≤ pE := ENNReal.one_le_ofReal.mpr hp
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp0.le
  have : Fact (1 ≤ pE) := ⟨hpE_one⟩
  let wp : PiLp pE (fun _ : Fin d ↦ ℝ) := WithLp.toLp pE w
  let zp : PiLp pE (fun _ : Fin d ↦ ℝ) := WithLp.toLp pE z
  have hnorm : ‖wp + s • zp‖ ≤ ‖wp‖ + ‖s • zp‖ := norm_add_le wp (s • zp)
  rw [norm_smul, Real.norm_of_nonneg hs] at hnorm
  rw [PiLp.norm_eq_sum (hpE_toReal.symm ▸ hp0), PiLp.norm_eq_sum (hpE_toReal.symm ▸ hp0),
    PiLp.norm_eq_sum (hpE_toReal.symm ▸ hp0), hpE_toReal] at hnorm
  simpa [wp, zp] using hnorm

/-- In `EuclideanSpace ℝ (Fin d)` for any `d : ℕ` and `p ≥ 2`, the `ℓ_p` unit ball
`{x | ∑ i : Fin d, |x i| ^ p ≤ 1}` is `(α, p)`-power-uniformly convex with explicit constant
`α = 1 / (p * (2 : ℝ) ^ (p - 1) * (max 1 (d : ℝ)) ^ (p / 2 - 1))`. -/
theorem isPowerUniformlyConvexSet_lpUnitBall (d : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    IsPowerUniformlyConvexSet {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, |x i| ^ p ≤ 1}
      (1 / (p * (2 : ℝ) ^ (p - 1) * (max 1 (d : ℝ)) ^ (p / 2 - 1))) p := by
  set D : ℝ := max 1 (d : ℝ)
  set α : ℝ := 1 / (p * (2 : ℝ) ^ (p - 1) * D ^ (p / 2 - 1))
  have hp0 : 0 < p := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 (d : ℝ))
  have h2_pos : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hDpow_pos : 0 < D ^ (p / 2 - 1) := Real.rpow_pos_of_pos hD_pos _
  have hα : 0 < α := by positivity
  refine ⟨hα, hp, fun r ↦ α * r ^ p, ?_, fun r _ ↦ le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, |x i| ^ p := by
      fun_prop
    exact isClosed_le hcont continuous_const
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₁ hr₁₂ hp0.le) hα.le
  · intro r hr
    exact mul_nonneg hα.le (Real.rpow_nonneg hr p)
  · intro x hx y hy η hη z hz
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    set s : ℝ := η * (1 - η) * (α * ‖x - y‖ ^ p)
    have hη_prod : 0 ≤ η * (1 - η) := mul_nonneg hη.1 (sub_nonneg.mpr hη.2)
    have hs_nonneg : 0 ≤ s :=
      mul_nonneg hη_prod (mul_nonneg hα.le (Real.rpow_nonneg (norm_nonneg _) p))
    have hps_le : p * s ≤ η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) * ∑ i : Fin d, |x i - y i| ^ p := by
      have hhold := lp_norm_rpow_le_holder (x - y) hp
      have hps_eq : p * s = η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) *
          (D ^ (-(p / 2 - 1)) * ‖x - y‖ ^ p) := by
        rw [Real.rpow_neg hD_pos.le]
        simp only [s, α]
        field_simp [hp0.ne', h2_pos.ne', hDpow_pos.ne']
      rw [hps_eq]
      exact mul_le_mul_of_nonneg_left hhold (mul_nonneg hη_prod (by positivity))
    set w : EuclideanSpace ℝ (Fin d) := η • x + (1 - η) • y
    have hsum_w : ∑ i : Fin d, |w i| ^ p + p * s ≤ 1 := by
      have hcl_sum : ∑ i : Fin d, |w i| ^ p +
          η * (1 - η) * (1 / (2 : ℝ) ^ (p - 1)) * ∑ i : Fin d, |x i - y i| ^ p ≤
            η * ∑ i : Fin d, |x i| ^ p + (1 - η) * ∑ i : Fin d, |y i| ^ p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [w] using scalar_clarkson_combo (x i) (y i) hp hη
      have hxy_le : η * ∑ i : Fin d, |x i| ^ p + (1 - η) * ∑ i : Fin d, |y i| ^ p ≤ 1 := by
        nlinarith [hη.1, sub_nonneg.mpr hη.2]
      linarith
    have hsum_w_nonneg : 0 ≤ ∑ i : Fin d, |w i| ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hps_le_one : p * s ≤ 1 := by linarith
    have hw_rpow : (∑ i : Fin d, |w i| ^ p) ^ (1 / p) ≤ 1 - s := by
      calc
        (∑ i : Fin d, |w i| ^ p) ^ (1 / p)
            ≤ (1 - p * s) ^ (1 / p) :=
              Real.rpow_le_rpow hsum_w_nonneg (by linarith) (div_nonneg zero_le_one hp0.le)
        _ ≤ 1 - (p * s) / p := bernoulli_one_sub_rpow hps_le_one (by linarith)
        _ = 1 - s := by rw [mul_div_cancel_left₀ _ hp0.ne']
    have hz_rpow : (∑ i : Fin d, |z i| ^ p) ^ (1 / p) ≤ 1 := by
      calc
        (∑ i : Fin d, |z i| ^ p) ^ (1 / p)
            ≤ (1 : ℝ) ^ (1 / p) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
                (unit_l2_lp_sum_le_one hz hp) (div_nonneg zero_le_one hp0.le)
        _ = 1 := Real.one_rpow _
    have htri := lp_triangle_rpow_le (fun i ↦ w i) (fun i ↦ z i)
      (p := p) (hs := hs_nonneg) (hp := by linarith)
    have hnorm_le_one : (∑ i : Fin d, |w i + s * z i| ^ p) ^ (1 / p) ≤ 1 := by
      calc
        (∑ i : Fin d, |w i + s * z i| ^ p) ^ (1 / p)
            ≤ (∑ i : Fin d, |w i| ^ p) ^ (1 / p) + s * (∑ i : Fin d, |z i| ^ p) ^ (1 / p) := htri
        _ ≤ (1 - s) + s * 1 := add_le_add hw_rpow (mul_le_mul_of_nonneg_left hz_rpow hs_nonneg)
        _ = 1 := by ring
    have hfinal : ∑ i : Fin d, |w i + s * z i| ^ p ≤ 1 := by
      have hp_nonneg : 0 ≤ ∑ i : Fin d, |w i + s * z i| ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      calc
        ∑ i : Fin d, |w i + s * z i| ^ p
            = ((∑ i : Fin d, |w i + s * z i| ^ p) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hp_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
        _ ≤ (1 : ℝ) ^ p :=
              Real.rpow_le_rpow (Real.rpow_nonneg hp_nonneg _) hnorm_le_one hp0.le
        _ = 1 := Real.one_rpow p
    simpa [w, s] using hfinal

end LpUnitBall

/-! ### Sharpness and concrete witnesses -/

section Witnesses

/-- On `ℝ`, every closed interval `Metric.closedBall c R` (`R > 0`) is `(1 / (4 * R), 2)`-power-
uniformly convex. -/
theorem isPowerUniformlyConvexSet_closedBall_real (c : ℝ) {R : ℝ} (hR : 0 < R) :
    IsPowerUniformlyConvexSet (Metric.closedBall c R) (1 / (4 * R)) 2 :=
  isPowerUniformlyConvexSet_closedBall c hR

/-- The unit square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)` fails uniform convexity for every
modulus `γ` satisfying `γ 2 > 0`. -/
theorem not_isUniformlyConvexSet_unitSquare {γ : ℝ → ℝ} (hγ : 0 < γ 2) :
    ¬ IsUniformlyConvexSet
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} γ := by
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
    simp [x]
  have hy : y ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
    simp [y]
  have hz : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [z, Fin.sum_univ_two]
    nlinarith [norm_nonneg z]
  have hxy : ‖x - y‖ = 2 := by
    have hsq : ‖x - y‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, y, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (x - y)]
  have hmem := h.mem_combo hx hy (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) hz
  rw [hxy] at hmem
  have hcoord := hmem.1
  have hw0 : ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y +
      ((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) * γ 2) • z) 0 = 1 + (1 / 4 : ℝ) * γ 2 := by
    simp [x, y, z]
    norm_num
  rw [hw0, abs_of_pos (by linarith)] at hcoord
  linarith

end Witnesses

end Optimization
