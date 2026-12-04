/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Stability

import Mathlib.NumberTheory.ZetaValues

/-!
# Weak Class $\mathcal{L}$ Comparison Functions and $\mathcal{K}_\infty \leftrightarrow \mathcal{L}$
  Bridges

Reusable comparison-function theory extending `ODE.IsClassK`, `ODE.IsClassKInf`, and
`Dynamics.invClassKInf` to weak (nonincreasing) class $\mathcal{L}$ functions and bidirectional
comparison-function conversions:

1. **Weak class $\mathcal{L}$ functions (`ODE.IsWeakClassL`)**: continuous nonnegative functions
   $\sigma : [0, \infty) \to [0, \infty)$ that are antitone (monotone nonincreasing) on
   $[0, \infty)$ and satisfy $\lim_{s \to \infty} \sigma(s) = 0$, with `_def`/`_iff` APIs,
   projection lemmas, scaling and addition closure, composition with `ODE.IsClassK`, canonical
   rational and exponential families, and separation from `ODE.IsClassK`.
2. **Reciprocal $\mathcal{K}_\infty \to \mathcal{L}$ conversion (`ODE.weakClassLOfClassKInfDiv`)**:
   for $\alpha \in \mathcal{K}_\infty$ and $E \ge 0$, $s \mapsto \alpha^{-1}(E / \max(s, 1))$
   belongs to weak class $\mathcal{L}$ and satisfies $\alpha(\sigma(P)) = E / P$ for all $P \ge 1$.
3. **Quadratic-inverse $\mathcal{L} \to \mathcal{K}_\infty$ majorant
   (`ODE.exists_isClassKInf_of_isWeakClassL`)**: for every $\sigma$ of weak class $\mathcal{L}$,
   inverting $\tilde{\sigma}(s) = \sigma(s) + 1/s$ on $(0, \infty)$ and setting
   $\alpha(y) = (\tilde{\sigma}^{-1}(y))^{-2}$ yields $\alpha \in \mathcal{K}_\infty$ with
   $\alpha(\sigma(s)) < 1 / s^2$ for all $s > 0$ and
   $\sum_{P=1}^N \alpha(\sigma(P)) \le \pi^2 / 6$ for all $N \in \mathbb{N}$.

## Main declarations

- `ODE.IsWeakClassL`, `ODE.isWeakClassL_def`, `ODE.isWeakClassL_iff`,
  `ODE.IsWeakClassL.continuousOn`, `ODE.IsWeakClassL.nonneg`, `ODE.IsWeakClassL.antitoneOn`,
  `ODE.IsWeakClassL.tendsto_atTop`, `ODE.IsWeakClassL.const_mul`, `ODE.IsWeakClassL.add`,
  `ODE.IsClassK.comp_weakClassL`, `ODE.isWeakClassL_zero`, `ODE.isWeakClassL_div_add_one`,
  `ODE.isWeakClassL_mul_exp_neg`, `ODE.exists_isWeakClassL_not_isClassK`.
- `ODE.weakClassLOfClassKInfDiv`, `ODE.weakClassLOfClassKInfDiv_def`,
  `ODE.weakClassLOfClassKInfDiv_apply`, `ODE.isWeakClassL_weakClassLOfClassKInfDiv`,
  `ODE.apply_weakClassLOfClassKInfDiv_nat`, `ODE.weakClassLOfClassKInfDiv_pos`.
- `ODE.exists_isClassKInf_of_isWeakClassL`.
-/

public section

open Filter Metric Set Topology

namespace ODE

/-! ### 1. Weak class $\mathcal{L}$ comparison functions -/

section WeakClassL

/-- Weak (monotone nonincreasing) class $\mathcal{L}$: continuous and nonnegative on `[0, ∞)`,
antitone on `[0, ∞)`, and converging to `0` as `s → +∞`. -/
@[expose] def IsWeakClassL (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ σ s) ∧
    AntitoneOn σ (Ici 0) ∧ Tendsto σ atTop (𝓝 0)

/-- Definitional equality for `ODE.IsWeakClassL`. -/
theorem isWeakClassL_def (σ : ℝ → ℝ) :
    IsWeakClassL σ =
      (ContinuousOn σ (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ σ s) ∧
        AntitoneOn σ (Ici 0) ∧ Tendsto σ atTop (𝓝 0)) :=
  rfl

/-- Logical characterization of `ODE.IsWeakClassL`. -/
@[simp, grind =]
theorem isWeakClassL_iff {σ : ℝ → ℝ} :
    IsWeakClassL σ ↔
      ContinuousOn σ (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ σ s) ∧
        AntitoneOn σ (Ici 0) ∧ Tendsto σ atTop (𝓝 0) :=
  Iff.rfl

namespace IsWeakClassL

variable {σ σ₁ σ₂ : ℝ → ℝ}

/-- Continuity on `[0, ∞)` of a weak class-$\mathcal{L}$ function. -/
theorem continuousOn (h : IsWeakClassL σ) : ContinuousOn σ (Ici 0) := h.1

/-- Nonnegativity on `[0, ∞)` of a weak class-$\mathcal{L}$ function. -/
theorem nonneg (h : IsWeakClassL σ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ σ s := h.2.1 s hs

/-- Monotone non-increase on `[0, ∞)` of a weak class-$\mathcal{L}$ function. -/
theorem antitoneOn (h : IsWeakClassL σ) : AntitoneOn σ (Ici 0) := h.2.2.1

/-- Decay to `0` at `+∞` of a weak class-$\mathcal{L}$ function. -/
theorem tendsto_atTop (h : IsWeakClassL σ) : Tendsto σ atTop (𝓝 0) := h.2.2.2

/-- Weak class $\mathcal{L}$ is closed under nonnegative scalar multiplication. -/
theorem const_mul (h : IsWeakClassL σ) {c : ℝ} (hc : 0 ≤ c) :
    IsWeakClassL (fun s ↦ c * σ s) :=
  ⟨continuousOn_const.mul h.continuousOn,
    fun s hs ↦ mul_nonneg hc (h.nonneg hs),
    fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (h.antitoneOn ha hb hab) hc,
    by simpa only [mul_zero] using h.tendsto_atTop.const_mul c⟩

/-- Weak class $\mathcal{L}$ is closed under pointwise addition. -/
theorem add (h₁ : IsWeakClassL σ₁) (h₂ : IsWeakClassL σ₂) :
    IsWeakClassL (fun s ↦ σ₁ s + σ₂ s) :=
  ⟨h₁.continuousOn.add h₂.continuousOn,
    fun s hs ↦ add_nonneg (h₁.nonneg hs) (h₂.nonneg hs),
    fun _ ha _ hb hab ↦ add_le_add (h₁.antitoneOn ha hb hab) (h₂.antitoneOn ha hb hab),
    by simpa only [add_zero] using h₁.tendsto_atTop.add h₂.tendsto_atTop⟩

end IsWeakClassL

/-- Postcomposing a weak class-$\mathcal{L}$ function with a class-$\mathcal{K}$ function yields a
weak class-$\mathcal{L}$ function. -/
theorem IsClassK.comp_weakClassL {α σ : ℝ → ℝ} (hα : IsClassK α) (hσ : IsWeakClassL σ) :
    IsWeakClassL (α ∘ σ) := by
  refine ⟨hα.continuousOn.comp hσ.continuousOn fun s hs ↦ hσ.nonneg hs,
    fun s hs ↦ hα.nonneg (hσ.nonneg hs),
    fun _ ha _ hb hab ↦ hα.monotoneOn (hσ.nonneg hb) (hσ.nonneg ha) (hσ.antitoneOn ha hb hab),
    ?_⟩
  have hlim : Tendsto σ atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ.tendsto_atTop
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; exact hσ.nonneg hs)
  simpa only [Function.comp_def, hα.map_zero] using (hα.continuousOn 0 le_rfl).tendsto.comp hlim

/-- The identically zero function belongs to weak class $\mathcal{L}$. -/
theorem isWeakClassL_zero : IsWeakClassL (fun _ : ℝ ↦ 0) :=
  ⟨continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds⟩

/-- Rational decay functions `s ↦ c / (s + 1)` (`0 ≤ c`) belong to weak class $\mathcal{L}$. -/
theorem isWeakClassL_div_add_one {c : ℝ} (hc : 0 ≤ c) :
    IsWeakClassL (fun s : ℝ ↦ c / (s + 1)) := by
  refine ⟨continuousOn_const.div (continuousOn_id.add continuousOn_const) fun s hs ↦ ?_,
    fun s hs ↦ div_nonneg hc (by linarith),
    fun a ha b _ hab ↦ ?_,
    ?_⟩
  · exact ne_of_gt (by linarith [mem_Ici.mp hs])
  · have ha0 : 0 ≤ a := mem_Ici.mp ha
    exact div_le_div_of_nonneg_left hc (by linarith) (by linarith)
  · have hlim : Tendsto (fun s : ℝ ↦ s + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlim).const_mul c

/-- Exponentially decaying functions `s ↦ c * exp (-a * s)` (`0 ≤ c`, `0 < a`) belong to
weak class $\mathcal{L}$. -/
theorem isWeakClassL_mul_exp_neg {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    IsWeakClassL (fun s : ℝ ↦ c * Real.exp (-a * s)) := by
  refine ⟨continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun s _ ↦ mul_nonneg hc (Real.exp_pos _).le,
    fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc,
    ?_⟩
  have hneg : Tendsto (fun s : ℝ ↦ -a * s) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul c

/-- Non-vacuity and strict separation: `s ↦ 1 / (s + 1)` is a nontrivial weak class-$\mathcal{L}$
function that does not belong to class $\mathcal{K}$. -/
theorem exists_isWeakClassL_not_isClassK :
    ∃ σ : ℝ → ℝ, IsWeakClassL σ ∧ ¬ IsClassK σ := by
  refine ⟨fun s : ℝ ↦ 1 / (s + 1), isWeakClassL_div_add_one zero_le_one, fun hK ↦ ?_⟩
  have h0 := hK.map_zero
  norm_num at h0

end WeakClassL

/-! ### 2. Bidirectional $\mathcal{K}_\infty \leftrightarrow \mathcal{L}$ conversions -/

section Bridges

/-- Reciprocal scaling `s ↦ α⁻¹(E / max s 1)` associated with `α ∈ \mathcal{K}_\infty` and
`E ≥ 0`. -/
@[expose] noncomputable def weakClassLOfClassKInfDiv (α : ℝ → ℝ) (hα : IsClassKInf α)
    (E s : ℝ) : ℝ :=
  Dynamics.invClassKInf α hα (E / max s 1)

/-- Definitional equality for `ODE.weakClassLOfClassKInfDiv`. -/
theorem weakClassLOfClassKInfDiv_def (α : ℝ → ℝ) (hα : IsClassKInf α) (E : ℝ) :
    weakClassLOfClassKInfDiv α hα E = fun s ↦ Dynamics.invClassKInf α hα (E / max s 1) :=
  rfl

/-- Pointwise evaluation of `ODE.weakClassLOfClassKInfDiv`. -/
@[simp, grind =]
lemma weakClassLOfClassKInfDiv_apply (α : ℝ → ℝ) (hα : IsClassKInf α) (E s : ℝ) :
    weakClassLOfClassKInfDiv α hα E s = Dynamics.invClassKInf α hα (E / max s 1) :=
  rfl

/-- For any `α ∈ \mathcal{K}_\infty` and `E ≥ 0`, `ODE.weakClassLOfClassKInfDiv α hα E` belongs
to weak class $\mathcal{L}$. -/
theorem isWeakClassL_weakClassLOfClassKInfDiv {α : ℝ → ℝ} (hα : IsClassKInf α)
    {E : ℝ} (hE : 0 ≤ E) :
    IsWeakClassL (weakClassLOfClassKInfDiv α hα E) := by
  have hinv := Dynamics.isClassKInf_invClassKInf hα
  let g : ℝ → ℝ := fun s ↦ E / max s 1
  have hg_nonneg : ∀ s : ℝ, 0 ≤ g s := fun s ↦
    div_nonneg hE (le_trans zero_le_one (le_max_right s 1))
  have hg_cont : Continuous g :=
    continuous_const.div (continuous_id.max continuous_const) fun s ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right s 1))
  have hg_anti : Antitone g := fun a b hab ↦
    div_le_div_of_nonneg_left hE (lt_of_lt_of_le zero_lt_one (le_max_right a 1))
      (max_le_max hab le_rfl)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hmax : Tendsto (fun s : ℝ ↦ max s 1) atTop atTop :=
      tendsto_atTop_mono (fun s ↦ le_max_left s 1) tendsto_id
    simpa [g, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hmax).const_mul E
  refine ⟨hinv.isClassK.continuousOn.comp hg_cont.continuousOn fun s _ ↦ hg_nonneg s,
    fun s _ ↦ hinv.isClassK.nonneg (hg_nonneg s),
    fun a _ b _ hab ↦ hinv.isClassK.monotoneOn (hg_nonneg b) (hg_nonneg a) (hg_anti hab),
    ?_⟩
  have hlim : Tendsto g atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg_lim
      (Eventually.of_forall hg_nonneg)
  change Tendsto (fun s ↦ Dynamics.invClassKInf α hα (g s)) atTop (𝓝 0)
  simpa only [Function.comp_def, hinv.isClassK.map_zero] using
    (hinv.isClassK.continuousOn 0 le_rfl).tendsto.comp hlim

/-- For positive integers `P ≥ 1`, `α (weakClassLOfClassKInfDiv α hα E P) = E / P`. -/
theorem apply_weakClassLOfClassKInfDiv_nat {α : ℝ → ℝ} (hα : IsClassKInf α)
    {E : ℝ} (hE : 0 ≤ E) {P : ℕ} (hP : 0 < P) :
    α (weakClassLOfClassKInfDiv α hα E P) = E / P := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hdiv : 0 ≤ E / (P : ℝ) := div_nonneg hE (by positivity)
  rw [weakClassLOfClassKInfDiv_apply, max_eq_left hP1, Dynamics.apply_invClassKInf hα hdiv]

/-- When `E > 0`, `ODE.weakClassLOfClassKInfDiv α hα E s` is strictly positive everywhere. -/
theorem weakClassLOfClassKInfDiv_pos {α : ℝ → ℝ} (hα : IsClassKInf α)
    {E : ℝ} (hE : 0 < E) (s : ℝ) :
    0 < weakClassLOfClassKInfDiv α hα E s := by
  have hinv := Dynamics.isClassKInf_invClassKInf hα
  have hdiv : 0 < E / max s 1 := div_pos hE (lt_of_lt_of_le zero_lt_one (le_max_right s 1))
  exact hinv.isClassK.pos hdiv

private lemma exists_inv_shift_of_isWeakClassL {σ : ℝ → ℝ} (hσ : IsWeakClassL σ) :
    ∃ σInv : ℝ → ℝ,
      (∀ {y : ℝ}, 0 < y → 0 < σInv y) ∧
      (∀ {y : ℝ}, 0 < y → σ (σInv y) + 1 / σInv y = y) ∧
      (∀ {s : ℝ}, 0 < s → σInv (σ s + 1 / s) = s) ∧
      StrictAntiOn σInv (Ioi 0) ∧
      ContinuousOn σInv (Ioi 0) ∧
      Tendsto σInv (𝓝[>] 0) atTop ∧
      Tendsto σInv atTop (𝓝 0) := by
  classical
  let σTilde : ℝ → ℝ := fun s ↦ σ s + 1 / s
  have hpos : ∀ {s : ℝ}, 0 < s → 0 < σTilde s := fun hs ↦
    add_pos_of_nonneg_of_pos (hσ.nonneg hs.le) (one_div_pos.mpr hs)
  have hcont : ContinuousOn σTilde (Ioi 0) :=
    (hσ.continuousOn.mono Ioi_subset_Ici_self).add
      (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx)
  have hanti : StrictAntiOn σTilde (Ioi 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦
    add_lt_add_of_le_of_lt (hσ.antitoneOn hs₁.le hs₂.le hlt.le)
      (one_div_lt_one_div_of_lt hs₁ hlt)
  have hzero : Tendsto σTilde atTop (𝓝 0) := by
    simpa [σTilde, one_div] using hσ.tendsto_atTop.add tendsto_inv_atTop_zero
  have hexists : ∀ {y : ℝ}, 0 < y → ∃ s ∈ Ioi (0 : ℝ), σTilde s = y := by
    intro y hy
    let a : ℝ := 1 / (y + 1)
    have ha : 0 < a := by positivity
    have hay : y < σTilde a := by
      have h1a : 1 / a = y + 1 := one_div_one_div (y + 1)
      linarith [hσ.nonneg ha.le, show σTilde a = σ a + 1 / a from rfl]
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hzero.eventually (Iio_mem_nhds hy))
    let b : ℝ := max a R
    have hab : a ≤ b := le_max_left a R
    have hby : σTilde b < y := hR b (le_max_right a R)
    have hcont_ab : ContinuousOn σTilde (Icc a b) :=
      hcont.mono fun x hx ↦ lt_of_lt_of_le ha hx.1
    obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc' hab hcont_ab ⟨hby.le, hay.le⟩
    exact ⟨s, lt_of_lt_of_le ha hs.1, hsy⟩
  let σInv : ℝ → ℝ := fun y ↦ if 0 < y then Function.invFunOn σTilde (Ioi 0) y else 0
  have hmem : ∀ {y : ℝ}, 0 < y → 0 < σInv y := fun hy ↦ by
    simpa [σInv, hy] using Function.invFunOn_mem (hexists hy)
  have hright : ∀ {y : ℝ}, 0 < y → σTilde (σInv y) = y := fun hy ↦ by
    simpa [σInv, hy] using Function.invFunOn_eq (hexists hy)
  have hleft : ∀ {s : ℝ}, 0 < s → σInv (σTilde s) = s := fun hs ↦
    hanti.injOn (hmem (hpos hs)) hs (hright (hpos hs))
  have hinv_anti : StrictAntiOn σInv (Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hnot
    have hle : σInv y₁ ≤ σInv y₂ := not_lt.mp hnot
    have hge : σTilde (σInv y₂) ≤ σTilde (σInv y₁) :=
      hanti.antitoneOn (hmem hy₁) (hmem hy₂) hle
    rw [hright hy₁, hright hy₂] at hge
    linarith
  have hinv_cont : ContinuousOn σInv (Ioi 0) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let s₀ : ℝ := σInv y₀
    have hs₀ : 0 < s₀ := hmem hy₀
    let a : ℝ := max (s₀ / 2) (s₀ - ε / 2)
    let b : ℝ := s₀ + ε / 2
    have ha : 0 < a := lt_of_lt_of_le (half_pos hs₀) (le_max_left _ _)
    have has₀ : a < s₀ := max_lt (half_lt_self hs₀) (by linarith)
    have hs₀b : s₀ < b := by dsimp [b]; linarith
    have hb : 0 < b := hs₀.trans hs₀b
    have hyb : σTilde b < y₀ := by
      simpa [s₀, hright hy₀] using hanti hs₀ hb hs₀b
    have hya : y₀ < σTilde a := by
      simpa [s₀, hright hy₀] using hanti ha hs₀ has₀
    refine ⟨min (y₀ - σTilde b) (σTilde a - y₀),
      lt_min (sub_pos.mpr hyb) (sub_pos.mpr hya), fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hy_lo : σTilde b < y := by linarith [min_le_left (y₀ - σTilde b) (σTilde a - y₀)]
    have hy_hi : y < σTilde a := by linarith [min_le_right (y₀ - σTilde b) (σTilde a - y₀)]
    have hlt_a : a < σInv y := by
      simpa [hleft ha] using hinv_anti hy (hpos ha) hy_hi
    have hlt_b : σInv y < b := by
      simpa [hleft hb] using hinv_anti (hpos hb) hy hy_lo
    have ha_ge : s₀ - ε / 2 ≤ a := le_max_right _ _
    rw [Real.dist_eq, abs_lt]
    change -ε < σInv y - s₀ ∧ σInv y - s₀ < ε
    exact ⟨by linarith, by dsimp [b] at hlt_b; linarith⟩
  have hinv_top : Tendsto σInv (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let s₀ : ℝ := max M 1
    have hs₀ : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine eventually_nhdsWithin_iff.mpr ?_
    rw [Metric.eventually_nhds_iff]
    refine ⟨σTilde s₀, hpos hs₀, fun y hy_ball hy_pos ↦ ?_⟩
    have hy_lt : y < σTilde s₀ := by
      have h1 : |y - 0| < σTilde s₀ := by simpa [Real.dist_eq] using hy_ball
      rwa [sub_zero, abs_of_nonneg (le_of_lt hy_pos)] at h1
    have hlt : s₀ < σInv y := by
      simpa [hleft hs₀] using hinv_anti hy_pos (hpos hs₀) hy_lt
    exact (le_max_left M 1).trans hlt.le
  have hinv_zero : Tendsto σInv atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    refine ⟨σTilde (ε / 2), fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := lt_of_lt_of_le (hpos hε2) hy
    have hle : σInv y ≤ ε / 2 := by
      simpa [hleft hε2] using hinv_anti.antitoneOn (hpos hε2) hy_pos hy
    rw [Real.dist_eq, sub_zero, abs_of_pos (hmem hy_pos)]
    linarith
  exact ⟨σInv, hmem, hright, hleft, hinv_anti, hinv_cont, hinv_top, hinv_zero⟩

/-- Quadratic-inverse $\mathcal{K}_\infty$ majorant for a weak class-$\mathcal{L}$ function:
for every weak class-$\mathcal{L}$ function `σ`, there exists `α ∈ \mathcal{K}_\infty` such that
`α (σ s) < 1 / s ^ 2` for all `s > 0`, and consequently `∑ P ∈ Finset.Icc 1 N, α (σ P) ≤ π ^ 2 / 6`
for every `N : ℕ`. -/
theorem exists_isClassKInf_of_isWeakClassL {σ : ℝ → ℝ} (hσ : IsWeakClassL σ) :
    ∃ α : ℝ → ℝ, IsClassKInf α ∧
      (∀ s : ℝ, 0 < s → α (σ s) < 1 / s ^ 2) ∧
      (∀ N : ℕ, ∑ P ∈ Finset.Icc 1 N, α (σ P) ≤ Real.pi ^ 2 / 6) := by
  obtain ⟨σInv, hmem, _, hleft, hinv_anti, hinv_cont, hinv_top, hinv_zero⟩ :=
    exists_inv_shift_of_isWeakClassL hσ
  let α : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else 1 / (σInv y) ^ 2
  have hα_zero : α 0 = 0 := by simp [α]
  have hα_pos_eq : ∀ {y : ℝ}, 0 < y → α y = 1 / (σInv y) ^ 2 := fun hy ↦ by
    simp [α, not_le.mpr hy]
  have hα_mono : StrictMonoOn α (Ici 0) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    rcases eq_or_lt_of_le hy₁ with rfl | hy₁_pos
    · rw [hα_zero, hα_pos_eq hlt]
      exact one_div_pos.mpr (sq_pos_of_pos (hmem hlt))
    · have hy₂_pos : 0 < y₂ := hy₁_pos.trans hlt
      rw [hα_pos_eq hy₁_pos, hα_pos_eq hy₂_pos]
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos (hmem hy₂_pos))
        (sq_lt_sq' (by linarith [hmem hy₂_pos, hmem hy₁_pos]) (hinv_anti hy₁_pos hy₂_pos hlt))
  have hα_cont : ContinuousOn α (Ici 0) := by
    intro y₀ hy₀
    rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
    · have hgt : Tendsto α (𝓝[>] 0) (𝓝 0) := by
        have hsq_top : Tendsto (fun y ↦ (σInv y) ^ 2) (𝓝[>] 0) atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hinv_top
        have hinv_sq : Tendsto (fun y ↦ 1 / (σInv y) ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq_top
        refine hinv_sq.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hα_pos_eq hy).symm
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hgt ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy_pos
      · simpa using hε
      · simpa only [hα_zero] using hball hy_pos hdist
    · have hcont_ioi : ContinuousOn (fun y ↦ 1 / (σInv y) ^ 2) (Ioi 0) :=
        continuousOn_const.div (hinv_cont.pow 2) fun y hy ↦ pow_ne_zero 2 (ne_of_gt (hmem hy))
      have hcat : ContinuousAt (fun y ↦ 1 / (σInv y) ^ 2) y₀ :=
        hcont_ioi.continuousAt (isOpen_Ioi.mem_nhds hy₀_pos)
      have hcat_α : ContinuousAt α y₀ := by
        refine hcat.congr ?_
        filter_upwards [isOpen_Ioi.mem_nhds hy₀_pos] with y hy
        exact (hα_pos_eq hy).symm
      exact hcat_α.continuousWithinAt
  have hα_top : Tendsto α atTop atTop := by
    have hsq_gt : Tendsto (fun y ↦ (σInv y) ^ 2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using (continuous_pow 2).continuousAt.tendsto.comp hinv_zero
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact sq_pos_of_pos (hmem hy)
    have hinv_top' : Tendsto (fun y ↦ 1 / (σInv y) ^ 2) atTop atTop := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsq_gt
    refine hinv_top'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (hα_pos_eq hy).symm
  have hα_kinf : IsClassKInf α := ⟨⟨hα_cont, hα_zero, hα_mono⟩, hα_top⟩
  have hα_lt : ∀ s : ℝ, 0 < s → α (σ s) < 1 / s ^ 2 := by
    intro s hs
    have h1 : σ s < σ s + 1 / s := lt_add_of_pos_right (σ s) (one_div_pos.mpr hs)
    have hlt := hα_mono (hσ.nonneg hs.le) (le_trans (hσ.nonneg hs.le) h1.le) h1
    have hpos_st : 0 < σ s + 1 / s :=
      add_pos_of_nonneg_of_pos (hσ.nonneg hs.le) (one_div_pos.mpr hs)
    rwa [hα_pos_eq hpos_st, hleft hs] at hlt
  have hα_sum : ∀ N : ℕ, ∑ P ∈ Finset.Icc 1 N, α (σ P) ≤ Real.pi ^ 2 / 6 := by
    intro N
    calc
      ∑ P ∈ Finset.Icc 1 N, α (σ P)
          ≤ ∑ P ∈ Finset.Icc 1 N, (1 : ℝ) / (P : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            have hP_pos : (0 : ℝ) < P := by exact_mod_cast (Finset.mem_Icc.mp hP).1
            exact (hα_lt P hP_pos).le
      _ ≤ Real.pi ^ 2 / 6 :=
            sum_le_hasSum (Finset.Icc 1 N) (fun n _ ↦ by positivity) hasSum_zeta_two
  exact ⟨α, hα_kinf, hα_lt, hα_sum⟩

end Bridges

end ODE
