/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AlmostPeriodic.ImpulsiveSequence
public import PaperLib.Analysis.AlmostPeriodic.PiecewiseLeftCont
public import PaperLib.Analysis.Real.DiniDeriv

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Impulsive Halanay-Type Delay Differential Inequalities

This module develops piecewise left-continuity on half-lines `[a, ∞)`, existence of a positive
exponential decay rate for the impulsive Halanay characteristic inequality, the repaired impulsive
Halanay-type delay differential inequality with sharp half-open product index `T₀ ≤ t_k < u` (both
in upper-right Dini derivative and classical right-derivative forms), and concrete endpoint
counterexamples showing that the classical index `T₀ < t_k ≤ u` fails at both endpoints for
left-continuous solutions.

## Main declarations

* `ODE.IsPiecewiseLeftContOn` (`_def`, `_iff`, `.continuousOn_Ioc_inter_Ici`, `.exists_rightLim`,
  `.mono`, `.of_isPiecewiseLeftCont`, `ODE.IsPiecewiseLeftCont.isPiecewiseLeftContOn`,
  `.continuousAt_of_notMem_range`, `.continuousWithinAt_Iic`, `.bddAbove_Icc`,
  `ODE.bddAbove_Icc_of_isPiecewiseLeftContOn`): piecewise left-continuity on `[a, ∞)` along an
  impulsive time sequence `t : ℤ → ℝ` and boundedness above on compact subintervals.
* `ODE.exists_impulsive_halanay_rate`: existence of `lam > 0` satisfying
  `lam ≤ R - S * Mγ * Real.exp (lam * τ)` whenever `0 < S`, `0 ≤ τ`, `0 < Mγ`, and `S * Mγ < R`.
* `ODE.impulsive_halanay`, `ODE.impulsive_halanay_of_hasDerivWithinAt`: exponential decay bound
  with sharp product over `{k | T₀ ≤ t k ∧ t k < u}` for nonnegative piecewise left-continuous
  functions on `[T₀ - τ, ∞)` satisfying jump conditions `y(t_k⁺) - y(t_k) ≤ γ_k y(t_k)`,
  separation `τ ≤ t_k - t_{k-1}`, and the Halanay upper-right Dini inequality off `{t_k}`.
* `ODE.not_impulsive_halanay_strict_lower`, `ODE.not_impulsive_halanay_le_upper`: explicit
  counterexamples demonstrating failure of the classical product index `T₀ < t_k ≤ u` at `u > t_0`
  with `T₀ = t_0`, `γ_0 > 0` and at `u = t_1 > T₀` with `γ_1 < 0`.
-/

public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Piecewise Left-Continuity on Half-Lines -/

section PiecewiseLeftContOn

/-- A function `y : ℝ → ℝ` is **piecewise left-continuous on `[a, ∞)`** along `t : ℤ → ℝ` if for
every `k : ℤ`, `y` is continuous on `(t k, t (k + 1)] ∩ [a, ∞)` and admits a finite right-hand
limit at `t k` whenever `a ≤ t k`. -/
@[expose] def IsPiecewiseLeftContOn (t : ℤ → ℝ) (a : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, ContinuousOn y (Ioc (t k) (t (k + 1)) ∩ Ici a) ∧
    (a ≤ t k → ∃ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r))

/-- Definitional unfolding of `ODE.IsPiecewiseLeftContOn`. -/
theorem isPiecewiseLeftContOn_def (t : ℤ → ℝ) (a : ℝ) (y : ℝ → ℝ) :
    IsPiecewiseLeftContOn t a y =
      (∀ k : ℤ, ContinuousOn y (Ioc (t k) (t (k + 1)) ∩ Ici a) ∧
        (a ≤ t k → ∃ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r))) :=
  rfl

/-- Characterization of `ODE.IsPiecewiseLeftContOn`. -/
@[grind =] theorem isPiecewiseLeftContOn_iff {t : ℤ → ℝ} {a : ℝ} {y : ℝ → ℝ} :
    IsPiecewiseLeftContOn t a y ↔
      ∀ k : ℤ, ContinuousOn y (Ioc (t k) (t (k + 1)) ∩ Ici a) ∧
        (a ≤ t k → ∃ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r)) :=
  Iff.rfl

/-- Continuity on `(t k, t (k + 1)] ∩ [a, ∞)` for a function piecewise left-continuous on `[a, ∞)`.
-/
theorem IsPiecewiseLeftContOn.continuousOn_Ioc_inter_Ici {t : ℤ → ℝ} {a : ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftContOn t a y) (k : ℤ) :
    ContinuousOn y (Ioc (t k) (t (k + 1)) ∩ Ici a) :=
  (hy k).1

/-- Existence of the right-hand limit at `t k` when `a ≤ t k`. -/
theorem IsPiecewiseLeftContOn.exists_rightLim {t : ℤ → ℝ} {a : ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftContOn t a y) {k : ℤ} (hk : a ≤ t k) :
    ∃ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r) :=
  (hy k).2 hk

/-- Piecewise left-continuity on `[a, ∞)` restricts to `[b, ∞)` whenever `a ≤ b`. -/
theorem IsPiecewiseLeftContOn.mono {t : ℤ → ℝ} {a b : ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftContOn t a y) (hab : a ≤ b) :
    IsPiecewiseLeftContOn t b y :=
  fun k ↦ ⟨(hy.continuousOn_Ioc_inter_Ici k).mono
    (inter_subset_inter_right _ (Ici_subset_Ici.mpr hab)),
    fun hk ↦ hy.exists_rightLim (hab.trans hk)⟩

/-- Any globally piecewise left-continuous function is piecewise left-continuous on `[a, ∞)`. -/
theorem IsPiecewiseLeftContOn.of_isPiecewiseLeftCont {t : ℤ → ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftCont t y) (a : ℝ) :
    IsPiecewiseLeftContOn t a y :=
  fun k ↦ ⟨(hy.continuousOn_Ioc k).mono inter_subset_left, fun _ ↦ hy.exists_rightLim k⟩

/-- Dot-notation projection from `ODE.IsPiecewiseLeftCont` to `ODE.IsPiecewiseLeftContOn`. -/
theorem IsPiecewiseLeftCont.isPiecewiseLeftContOn {t : ℤ → ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftCont t y) (a : ℝ) :
    IsPiecewiseLeftContOn t a y :=
  .of_isPiecewiseLeftCont hy a

private lemma tendsto_rightLimAt_of_isPiecewiseLeftContOn {t : ℤ → ℝ} {a : ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftContOn t a y) {k : ℤ} (hk : a ≤ t k) :
    Tendsto y (𝓝[>] (t k)) (𝓝 (rightLimAt t y k)) :=
  tendsto_nhds_limUnder (hy.exists_rightLim hk)

/-- A function piecewise left-continuous on `[a, ∞)` is continuous at every `u > a` outside
`Set.range t`. -/
theorem IsPiecewiseLeftContOn.continuousAt_of_notMem_range {t : ℤ → ℝ} {a u : ℝ} {y : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hy : IsPiecewiseLeftContOn t a y)
    (hau : a < u) (hu : u ∉ range t) :
    ContinuousAt y u := by
  let n := impulseIndex t u
  have h1 : max a (t n) < u := max_lt hau (t_impulseIndex_lt ht u)
  have h2 : u < t (n + 1) := lt_of_le_of_ne (le_t_impulseIndex_succ ht u) fun h ↦ hu ⟨n + 1, h.symm⟩
  have hsub : Ioo (max a (t n)) (t (n + 1)) ⊆ Ioc (t n) (t (n + 1)) ∩ Ici a := fun x hx ↦
    ⟨⟨(le_max_right a (t n)).trans_lt hx.1, hx.2.le⟩, (le_max_left a (t n)).trans hx.1.le⟩
  exact ((hy.continuousOn_Ioc_inter_Ici n).mono hsub u ⟨h1, h2⟩).continuousAt
    (Ioo_mem_nhds h1 h2)

/-- A function piecewise left-continuous on `[a, ∞)` is left-continuous at every `u > a`. -/
theorem IsPiecewiseLeftContOn.continuousWithinAt_Iic {t : ℤ → ℝ} {a u : ℝ} {y : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hy : IsPiecewiseLeftContOn t a y) (hau : a < u) :
    ContinuousWithinAt y (Iic u) u := by
  let n := impulseIndex t u
  have h1 : max a (t n) < u := max_lt hau (t_impulseIndex_lt ht u)
  have h2 : u ≤ t (n + 1) := le_t_impulseIndex_succ ht u
  have hsub : Ioc (max a (t n)) u ⊆ Ioc (t n) (t (n + 1)) ∩ Ici a := fun x hx ↦
    ⟨⟨(le_max_right a (t n)).trans_lt hx.1, hx.2.trans h2⟩, (le_max_left a (t n)).trans hx.1.le⟩
  have hcont : ContinuousWithinAt y (Iic u ∩ Ioi (max a (t n))) u := by
    rw [Iic_inter_Ioi]
    exact ((hy.continuousOn_Ioc_inter_Ici n).mono hsub) u ⟨h1, le_rfl⟩
  exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Ioi_mem_nhds h1))).1 hcont

private lemma continuousOn_Icc_extension_rightLim {a b r : ℝ} {y : ℝ → ℝ}
    (hy : ContinuousOn y (Ioc a b)) (hr : Tendsto y (𝓝[>] a) (𝓝 r)) :
    ContinuousOn (fun x ↦ if x = a then r else y x) (Icc a b) := by
  let g : ℝ → ℝ := fun x ↦ if x = a then r else y x
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · have hga : g a = r := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hev : g =ᶠ[𝓝[>] a] y := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : a < z)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hz.ne'
    have hgtend : Tendsto g (𝓝[>] a) (𝓝 (g a)) := by
      rw [hga]
      exact hr.congr' hev.symm
    have hci : ContinuousWithinAt g (Ici a) a := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.1 hgtend ε hε
      refine ⟨δ, hδ, fun z (hza : a ≤ z) hzδ ↦ ?_⟩
      rcases eq_or_lt_of_le hza with rfl | haz
      · simpa using hε
      · exact hdist haz hzδ
    exact hci.mono_left (nhdsWithin_mono a Icc_subset_Ici_self)
  · have hgx : g x = y x := ite_eq_right_iff.mpr fun h ↦ absurd h hax.ne'
    have hev : g =ᶠ[𝓝[Icc a b] x] y := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hax)] with z (hz : a < z)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hz.ne'
    have hyx : ContinuousWithinAt y (Icc a b) x := by
      have hmem : Ioc a b ∈ 𝓝[Icc a b] x :=
        mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, hax, fun z hz ↦ ⟨hz.1, hz.2.2⟩⟩
      exact (hy x ⟨hax, hx.2⟩).mono_left (nhdsWithin_le_iff.2 hmem)
    change Tendsto g (𝓝[Icc a b] x) (𝓝 (g x))
    rw [hgx]
    exact hyx.congr' hev.symm

private lemma bddAbove_image_Ioc_inter_Icc {t : ℤ → ℝ} {a b c : ℝ} {y : ℝ → ℝ}
    (hy : IsPiecewiseLeftContOn t a y) (hab : a ≤ b) (k : ℤ) :
    BddAbove (y '' (Ioc (t k) (t (k + 1)) ∩ Icc b c)) := by
  let β := min (t (k + 1)) c
  by_cases htb : t k < b
  · have hsub : Ioc (t k) (t (k + 1)) ∩ Icc b c ⊆ Icc b β := fun x hx ↦
      ⟨hx.2.1, le_min hx.1.2 hx.2.2⟩
    have hsub' : Icc b β ⊆ Ioc (t k) (t (k + 1)) ∩ Ici a := fun x hx ↦
      ⟨⟨htb.trans_le hx.1, hx.2.trans (min_le_left _ _)⟩, hab.trans hx.1⟩
    have hcomp : IsCompact (y '' Icc b β) :=
      isCompact_Icc.image_of_continuousOn ((hy.continuousOn_Ioc_inter_Ici k).mono hsub')
    exact hcomp.bddAbove.mono (image_mono hsub)
  · push Not at htb
    by_cases htβ : t k < β
    · have hatk : a ≤ t k := hab.trans htb
      obtain ⟨r, hr⟩ := hy.exists_rightLim hatk
      have hsub' : Ioc (t k) β ⊆ Ioc (t k) (t (k + 1)) ∩ Ici a := fun x hx ↦
        ⟨⟨hx.1, hx.2.trans (min_le_left _ _)⟩, hatk.trans hx.1.le⟩
      have hcont := continuousOn_Icc_extension_rightLim
        ((hy.continuousOn_Ioc_inter_Ici k).mono hsub') hr
      have hcomp : IsCompact ((fun x ↦ if x = t k then r else y x) '' Icc (t k) β) :=
        isCompact_Icc.image_of_continuousOn hcont
      refine hcomp.bddAbove.mono ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, ⟨hx.1.1.le, le_min hx.1.2 hx.2.2⟩, ?_⟩
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.1.ne'
    · push Not at htβ
      have hemp : Ioc (t k) (t (k + 1)) ∩ Icc b c = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, h1b⟩ _ h3
        have : x ≤ β := le_min h1b h3
        linarith
      rw [hemp, image_empty]
      exact bddAbove_empty

/-- A function piecewise left-continuous on `[a, ∞)` is bounded above on every closed interval
`[b, c]` with `a ≤ b`. -/
theorem IsPiecewiseLeftContOn.bddAbove_Icc {t : ℤ → ℝ} {a b c : ℝ} {y : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hy : IsPiecewiseLeftContOn t a y) (hab : a ≤ b) :
    BddAbove (y '' Icc b c) := by
  let K := Finset.Icc (impulseIndex t b) (impulseIndex t c)
  have hcov : y '' Icc b c ⊆ ⋃ k ∈ K, y '' (Ioc (t k) (t (k + 1)) ∩ Icc b c) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion₂.2 ⟨impulseIndex t x, ?_, ?_⟩
    · exact Finset.mem_Icc.2 ⟨impulseIndex_mono ht hx.1, impulseIndex_mono ht hx.2⟩
    · exact ⟨x, ⟨impulseIndex_spec ht x, hx⟩, rfl⟩
  exact (K.finite_toSet.bddAbove_biUnion.2 fun k _ ↦
    bddAbove_image_Ioc_inter_Icc hy hab k).mono hcov

/-- Stand-alone form of `ODE.IsPiecewiseLeftContOn.bddAbove_Icc`. -/
theorem bddAbove_Icc_of_isPiecewiseLeftContOn {t : ℤ → ℝ} {a b c : ℝ} {y : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hy : IsPiecewiseLeftContOn t a y) (hab : a ≤ b) :
    BddAbove (y '' Icc b c) :=
  hy.bddAbove_Icc ht hab

end PiecewiseLeftContOn

/-! ### Characteristic Decay Rate Existence -/

section RateExistence

/-- Existence of a strictly positive decay rate `lam > 0` satisfying the impulsive Halanay
characteristic inequality `lam ≤ R - S * Mγ * Real.exp (lam * τ)` whenever `0 < S`, `0 ≤ τ`,
`0 < Mγ`, and `S * Mγ < R`. -/
theorem exists_impulsive_halanay_rate {R S τ Mγ : ℝ}
    (hS : 0 < S) (hτ : 0 ≤ τ) (hMγ : 0 < Mγ) (hSR : S * Mγ < R) :
    ∃ lam > 0, lam ≤ R - S * Mγ * Real.exp (lam * τ) := by
  let D := R - S * Mγ
  have hD : 0 < D := sub_pos.mpr hSR
  let r := min (min (1 / (2 * (τ + 1))) (D / 2)) (D / (4 * S * Mγ * (τ + 1)))
  have hrpos : 0 < r := lt_min
    (lt_min (by positivity) (by positivity))
    (div_pos hD (by positivity))
  have hr_le_1 : r ≤ 1 / (2 * (τ + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_D2 : r ≤ D / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_D4 : r ≤ D / (4 * S * Mγ * (τ + 1)) := min_le_right _ _
  let x := r * τ
  have hx_nonneg : 0 ≤ x := mul_nonneg hrpos.le hτ
  have hx_half : x ≤ 1 / 2 := by
    have h1 : r * τ ≤ r * (τ + 1) := mul_le_mul_of_nonneg_left (by linarith) hrpos.le
    have h2 : r * (τ + 1) ≤ 1 / (2 * (τ + 1)) * (τ + 1) :=
      mul_le_mul_of_nonneg_right hr_le_1 (by positivity)
    have h3 : 1 / (2 * (τ + 1)) * (τ + 1) = 1 / 2 := by
      field_simp [show τ + 1 ≠ 0 by positivity]
    linarith
  have hexp_le : Real.exp x ≤ 1 + 2 * x := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : 0 < 1 + 2 * x := by positivity
    have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have h4 : Real.exp x ≤ (1 - x) * (1 + 2 * x) * Real.exp x :=
      le_mul_of_one_le_left (Real.exp_pos x).le h3
    have h5 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    have h6 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add]
      simp
    calc Real.exp x ≤ (1 - x) * (1 + 2 * x) * Real.exp x := h4
      _ = (1 + 2 * x) * ((1 - x) * Real.exp x) := by ring
      _ ≤ (1 + 2 * x) * 1 := mul_le_mul_of_nonneg_left (h5.trans_eq h6) h2.le
      _ = 1 + 2 * x := mul_one _
  have hSM_exp : S * Mγ * Real.exp x ≤ S * Mγ + D / 2 := by
    have h1 : S * Mγ * Real.exp x ≤ S * Mγ * (1 + 2 * x) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hS.le hMγ.le)
    have h2 : S * Mγ * (1 + 2 * x) = S * Mγ + 2 * S * Mγ * (r * τ) := by
      dsimp [x]
      ring
    have h3 : 2 * S * Mγ * (r * τ) ≤ 2 * S * Mγ * (r * (τ + 1)) := by
      have : r * τ ≤ r * (τ + 1) := mul_le_mul_of_nonneg_left (by linarith) hrpos.le
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h4 : 2 * S * Mγ * (r * (τ + 1)) ≤ D / 2 := by
      have h4a := mul_le_mul_of_nonneg_right hr_le_D4 (show 0 ≤ 2 * S * Mγ * (τ + 1) by positivity)
      have h4b : D / (4 * S * Mγ * (τ + 1)) * (2 * S * Mγ * (τ + 1)) = D / 2 := by
        field_simp [show S ≠ 0 by positivity, show Mγ ≠ 0 by positivity,
          show τ + 1 ≠ 0 by positivity]
        ring
      linarith
    linarith
  refine ⟨r, hrpos, ?_⟩
  dsimp [x, D] at hSM_exp hr_le_D2 ⊢
  linarith

end RateExistence

/-! ### Impulsive Halanay Delay Differential Inequality -/

section ImpulsiveHalanay

private noncomputable def impulseIndexFinset (t : ℤ → ℝ) (T₀ u : ℝ) : Finset ℤ :=
  (Finset.Icc (impulseIndex t T₀ - 1) (impulseIndex t u)).filter (fun k ↦ T₀ ≤ t k ∧ t k < u)

private lemma mem_impulseIndexFinset_iff {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {T₀ u : ℝ} {k : ℤ} :
    k ∈ impulseIndexFinset t T₀ u ↔ T₀ ≤ t k ∧ t k < u := by
  simp only [impulseIndexFinset, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hTk, hku⟩
  have h1 : impulseIndex t T₀ < k :=
    ht.strictMono.lt_iff_lt.mp ((t_impulseIndex_lt ht T₀).trans_le hTk)
  have h2 : k < impulseIndex t u + 1 :=
    ht.strictMono.lt_iff_lt.mp (hku.trans_le (le_t_impulseIndex_succ ht u))
  omega

private noncomputable def impulseJumpProd (t : ℤ → ℝ) (γ : ℤ → ℝ) (T₀ u : ℝ) : ℝ :=
  ∏ k ∈ impulseIndexFinset t T₀ u, (γ k + 1)

private lemma impulseJumpProd_pos {t : ℤ → ℝ} {γ : ℤ → ℝ} {T₀ u : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k) :
    0 < impulseJumpProd t γ T₀ u := by
  refine Finset.prod_pos fun k hk ↦ ?_
  have hTk : T₀ ≤ t k := ((mem_impulseIndexFinset_iff ht).1 hk).1
  linarith [hγ k hTk]

private lemma impulseJumpProd_eq_one_of_le_succ {t : ℤ → ℝ} {γ : ℤ → ℝ} {T₀ u : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hu : u ≤ t (impulseIndex t T₀ + 1)) :
    impulseJumpProd t γ T₀ u = 1 := by
  have hemp : impulseIndexFinset t T₀ u = ∅ := by
    ext k
    simp only [mem_impulseIndexFinset_iff ht, Finset.notMem_empty, iff_false, not_and]
    intro hTk hku
    have h1 : impulseIndex t T₀ < k :=
      ht.strictMono.lt_iff_lt.mp ((t_impulseIndex_lt ht T₀).trans_le hTk)
    have h2 : k < impulseIndex t T₀ + 1 :=
      ht.strictMono.lt_iff_lt.mp (hku.trans_le hu)
    omega
  simp [impulseJumpProd, hemp]

private lemma impulseJumpProd_eq_mul_of_Ioc {t : ℤ → ℝ} {γ : ℤ → ℝ} {T₀ u : ℝ} {n : ℤ}
    (ht : IsImpulsiveTimeSeq t) (hTn : T₀ ≤ t n) (hu : u ∈ Ioc (t n) (t (n + 1))) :
    impulseJumpProd t γ T₀ u = (γ n + 1) * impulseJumpProd t γ T₀ (t n) := by
  have hnot : n ∉ impulseIndexFinset t T₀ (t n) := by
    rw [mem_impulseIndexFinset_iff ht]
    exact fun h ↦ lt_irrefl _ h.2
  have hins : impulseIndexFinset t T₀ u = insert n (impulseIndexFinset t T₀ (t n)) := by
    ext k
    rw [Finset.mem_insert, mem_impulseIndexFinset_iff ht, mem_impulseIndexFinset_iff ht]
    constructor
    · rintro ⟨hTk, hku⟩
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · exact Or.inr ⟨hTk, ht.strictMono hlt⟩
      · exact Or.inl rfl
      · have hle : t (n + 1) ≤ t k := ht.strictMono.monotone (by omega)
        linarith [hu.2]
    · rintro (rfl | ⟨hTk, hkn⟩)
      · exact ⟨hTn, hu.1⟩
      · exact ⟨hTk, hkn.trans hu.1⟩
  rw [impulseJumpProd, hins, Finset.prod_insert hnot]
  rfl

private lemma impulseJumpProd_le_Mγ_mul_of_sub_le_τ {t : ℤ → ℝ} {γ : ℤ → ℝ} {T₀ u τ Mγ : ℝ}
    (ht : IsImpulsiveTimeSeq t) (huτ : u - T₀ ≤ τ)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hMγ : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hMγ1 : 1 ≤ Mγ) (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1)) :
    1 ≤ Mγ * impulseJumpProd t γ T₀ u := by
  let F := impulseIndexFinset t T₀ u
  have hcard : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h1 := (mem_impulseIndexFinset_iff ht).1 hk₁
      have h2 := (mem_impulseIndexFinset_iff ht).1 hk₂
      have hk12 : t k₁ ≤ t (k₂ - 1) := ht.strictMono.monotone (by omega)
      have hsep2 := hsep k₂ h2.1
      linarith
    · rfl
    · have h1 := (mem_impulseIndexFinset_iff ht).1 hk₁
      have h2 := (mem_impulseIndexFinset_iff ht).1 hk₂
      have hk21 : t k₂ ≤ t (k₁ - 1) := ht.strictMono.monotone (by omega)
      have hsep1 := hsep k₁ h1.1
      linarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    dsimp [F] at h0
    simp only [impulseJumpProd, h0, Finset.prod_empty, mul_one]
    exact hMγ1
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    dsimp [F] at hk
    have hkmem : k ∈ impulseIndexFinset t T₀ u := hk ▸ Finset.mem_singleton_self k
    have hTk : T₀ ≤ t k := ((mem_impulseIndexFinset_iff ht).1 hkmem).1
    have hpos : 0 < γ k + 1 := by linarith [hγ k hTk]
    have hinv : (γ k + 1)⁻¹ ≤ Mγ := (le_max_left _ _).trans (hMγ k hTk)
    have hprod : impulseJumpProd t γ T₀ u = γ k + 1 := by simp [impulseJumpProd, hk]
    rw [hprod]
    calc (1 : ℝ) = (γ k + 1)⁻¹ * (γ k + 1) := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ Mγ * (γ k + 1) := mul_le_mul_of_nonneg_right hinv hpos.le

private lemma impulseJumpProd_le_Mγ_mul_of_sub_le_τ' {t : ℤ → ℝ} {γ : ℤ → ℝ} {T₀ s u τ Mγ : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hsu : s ≤ u) (hsuτ : u - s ≤ τ)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hMγ : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hMγ1 : 1 ≤ Mγ) (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1)) :
    impulseJumpProd t γ T₀ s ≤ Mγ * impulseJumpProd t γ T₀ u := by
  let Fs := impulseIndexFinset t T₀ s
  let Fu := impulseIndexFinset t T₀ u
  have hsub : Fs ⊆ Fu := by
    intro k hk
    rw [mem_impulseIndexFinset_iff ht]
    have h1 := (mem_impulseIndexFinset_iff ht).1 hk
    exact ⟨h1.1, h1.2.trans_le hsu⟩
  have hdiff_card : (Fu \ Fs).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    rw [Finset.mem_sdiff, mem_impulseIndexFinset_iff ht,
      mem_impulseIndexFinset_iff ht] at hk₁ hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hsk₁ : s ≤ t k₁ := by
        by_contra hlt'
        exact hk₁.2 ⟨hk₁.1.1, not_le.mp hlt'⟩
      have hk12 : t k₁ ≤ t (k₂ - 1) := ht.strictMono.monotone (by omega)
      have hsep2 := hsep k₂ hk₂.1.1
      linarith
    · rfl
    · have hsk₂ : s ≤ t k₂ := by
        by_contra hlt'
        exact hk₂.2 ⟨hk₂.1.1, not_le.mp hlt'⟩
      have hk21 : t k₂ ≤ t (k₁ - 1) := ht.strictMono.monotone (by omega)
      have hsep1 := hsep k₁ hk₁.1.1
      linarith
  have hsplit : impulseJumpProd t γ T₀ u =
      impulseJumpProd t γ T₀ s * ∏ k ∈ Fu \ Fs, (γ k + 1) := by
    rw [impulseJumpProd, impulseJumpProd, ← Finset.prod_sdiff hsub, mul_comm]
  rw [hsplit]
  have hPs_pos : 0 < impulseJumpProd t γ T₀ s := impulseJumpProd_pos ht hγ
  suffices h1 : 1 ≤ Mγ * ∏ k ∈ Fu \ Fs, (γ k + 1) by
    calc impulseJumpProd t γ T₀ s
        = impulseJumpProd t γ T₀ s * 1 := (mul_one _).symm
      _ ≤ impulseJumpProd t γ T₀ s * (Mγ * ∏ k ∈ Fu \ Fs, (γ k + 1)) :=
        mul_le_mul_of_nonneg_left h1 hPs_pos.le
      _ = Mγ * (impulseJumpProd t γ T₀ s * ∏ k ∈ Fu \ Fs, (γ k + 1)) := by ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff_card with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    simp [h0, hMγ1]
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    have hk' : k ∈ Fu \ Fs := hk ▸ Finset.mem_singleton_self k
    have hTk : T₀ ≤ t k := ((mem_impulseIndexFinset_iff ht).1 (Finset.mem_sdiff.1 hk').1).1
    have hpos : 0 < γ k + 1 := by linarith [hγ k hTk]
    have hinv : (γ k + 1)⁻¹ ≤ Mγ := (le_max_left _ _).trans (hMγ k hTk)
    rw [hk, Finset.prod_singleton]
    calc (1 : ℝ) = (γ k + 1)⁻¹ * (γ k + 1) := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ Mγ * (γ k + 1) := mul_le_mul_of_nonneg_right hinv hpos.le

private lemma sSup_delay_le_barrier {t : ℤ → ℝ} {γ : ℤ → ℝ} {y : ℝ → ℝ}
    {T₀ τ Mγ C lam' u : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hτ : 0 ≤ τ)
    (hy_plc : IsPiecewiseLeftContOn t (T₀ - τ) y)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hMγ : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hMγ1 : 1 ≤ Mγ) (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1))
    (hC : sSup (y '' Icc (T₀ - τ) T₀) < C) (hCpos : 0 < C)
    (hlam' : 0 < lam') (hu : T₀ ≤ u)
    (hind : ∀ v ∈ Icc T₀ u,
      y v ≤ C * impulseJumpProd t γ T₀ v * Real.exp (-lam' * (v - T₀))) :
    sSup (y '' Icc (u - τ) u) ≤
      Mγ * Real.exp (lam' * τ) *
        (C * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀))) := by
  have hub_bdd : BddAbove (y '' Icc (u - τ) u) :=
    hy_plc.bddAbove_Icc ht (by linarith)
  refine csSup_le ⟨y u, u, ⟨by linarith, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases hsT : s ≤ T₀
  · have hs0 : s ∈ Icc (T₀ - τ) T₀ := ⟨by linarith [hs.1], hsT⟩
    have hys : y s ≤ sSup (y '' Icc (T₀ - τ) T₀) :=
      le_csSup (hy_plc.bddAbove_Icc ht le_rfl) ⟨s, hs0, rfl⟩
    have huτ : u - T₀ ≤ τ := by linarith [hs.1]
    have hp := impulseJumpProd_le_Mγ_mul_of_sub_le_τ ht huτ hγ hMγ hMγ1 hsep
    have hexp : 1 ≤ Real.exp (lam' * τ) * Real.exp (-lam' * (u - T₀)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc y s ≤ C := (hys.trans_lt hC).le
      _ = C * 1 * 1 := by ring
      _ ≤ C * (Mγ * impulseJumpProd t γ T₀ u) *
            (Real.exp (lam' * τ) * Real.exp (-lam' * (u - T₀))) := by
          have hPpos : 0 < impulseJumpProd t γ T₀ u := impulseJumpProd_pos ht hγ
          have hMpos : 0 < Mγ := zero_lt_one.trans_le hMγ1
          gcongr
      _ = Mγ * Real.exp (lam' * τ) *
            (C * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀))) := by ring
  · push Not at hsT
    have hys := hind s ⟨hsT.le, hs.2⟩
    have hsuτ : u - s ≤ τ := by linarith [hs.1]
    have hp := impulseJumpProd_le_Mγ_mul_of_sub_le_τ' ht hs.2 hsuτ hγ hMγ hMγ1 hsep
    have hexp : Real.exp (-lam' * (s - T₀)) ≤
        Real.exp (lam' * τ) * Real.exp (-lam' * (u - T₀)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc y s ≤ C * impulseJumpProd t γ T₀ s * Real.exp (-lam' * (s - T₀)) := hys
      _ ≤ C * (Mγ * impulseJumpProd t γ T₀ u) *
            (Real.exp (lam' * τ) * Real.exp (-lam' * (u - T₀))) := by
          have hPs_pos : 0 < impulseJumpProd t γ T₀ s := impulseJumpProd_pos ht hγ
          have hMpos : 0 < Mγ := zero_lt_one.trans_le hMγ1
          have hPu_pos : 0 < impulseJumpProd t γ T₀ u := impulseJumpProd_pos ht hγ
          have hCM_nonneg : 0 ≤ C * (Mγ * impulseJumpProd t γ T₀ u) := by positivity
          gcongr
      _ = Mγ * Real.exp (lam' * τ) *
            (C * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀))) := by ring

private lemma exists_interior_dini_lower_of_crossing {w : ℝ → ℝ} {a b ε : ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hwa : w a < 0)
    (hx₁ : ∃ x₁ ∈ Ioc a b, 0 ≤ w x₁) (hε : 0 < ε) :
    ∃ c ∈ Ioo a b, (∀ v ∈ Ico a c, w v < 0) ∧ w c < 0 ∧
      -(ε : EReal) ≤ Real.upperRightDini w c := by
  let S_cross : Set ℝ := Icc a b ∩ w ⁻¹' Ici 0
  have hS_closed : IsClosed S_cross :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨x₁, hx₁Ioc, hx₁ge⟩ := hx₁
  have hS_ne : S_cross.Nonempty := ⟨x₁, ⟨hx₁Ioc.1.le, hx₁Ioc.2⟩, hx₁ge⟩
  let xStar := sInf S_cross
  have hS_bddBelow : BddBelow S_cross := ⟨a, fun _ hz ↦ hz.1.1⟩
  have hxStar_mem : xStar ∈ S_cross := hS_closed.csInf_mem hS_ne hS_bddBelow
  have haxStar : a < xStar := lt_of_le_of_ne hxStar_mem.1.1 fun h ↦
    not_lt_of_ge hxStar_mem.2 (h ▸ hwa)
  have hxStar_le_b : xStar ≤ b := hxStar_mem.1.2
  have hw_lt_before : ∀ v ∈ Ico a xStar, w v < 0 := by
    intro v hv
    by_contra! hge
    have hvmem : v ∈ S_cross := ⟨⟨hv.1, hv.2.le.trans hxStar_le_b⟩, hge⟩
    exact not_lt_of_ge (csInf_le hS_bddBelow hvmem) hv.2
  have hwxStar : w xStar = 0 := by
    refine le_antisymm ?_ hxStar_mem.2
    have hmem : Icc a b ∈ 𝓝[<] xStar := mem_nhdsWithin.2
      ⟨Ioi a, isOpen_Ioi, haxStar, fun _ hz ↦ ⟨le_of_lt hz.1, (le_of_lt hz.2).trans hxStar_le_b⟩⟩
    have htend : Tendsto w (𝓝[<] xStar) (𝓝 (w xStar)) :=
      (hw_cont xStar hxStar_mem.1).mono_left (nhdsWithin_le_iff.2 hmem)
    exact le_of_tendsto htend
      (by filter_upwards [Ico_mem_nhdsLT haxStar] with v hv using (hw_lt_before v hv).le)
  let φ : ℝ → ℝ := fun v ↦ w v + ε * v
  have hφ_cont : ContinuousOn φ (Icc a xStar) :=
    (hw_cont.mono (Icc_subset_Icc_right hxStar_le_b)).add
      (continuousOn_const.mul continuousOn_id)
  have hφ_lt : φ a < φ xStar := by
    dsimp [φ]
    rw [hwxStar]
    nlinarith
  let η : ℝ := (φ a + φ xStar) / 2
  have hη1 : φ a < η := by dsimp [η]; linarith
  have hη2 : η < φ xStar := by dsimp [η]; linarith
  let K : Set ℝ := Icc a xStar ∩ φ ⁻¹' Iic η
  have hK_closed : IsClosed K := hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hK_bddAbove : BddAbove K := ⟨xStar, fun _ hz ↦ hz.1.2⟩
  let c := sSup K
  have hc_mem : c ∈ K :=
    hK_closed.csSup_mem ⟨a, left_mem_Icc.2 haxStar.le, hη1.le⟩ hK_bddAbove
  have hcxStar : c < xStar := lt_of_le_of_ne hc_mem.1.2 fun h ↦
    not_lt_of_ge hc_mem.2 (h ▸ hη2)
  have hφ_gt : ∀ v ∈ Ioc c xStar, η < φ v := by
    intro v hv
    by_contra! hle
    have hvmem : v ∈ K := ⟨⟨hc_mem.1.1.trans hv.1.le, hv.2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hK_bddAbove hvmem) hv.1
  have hφc_le : φ c ≤ η := hc_mem.2
  have hac : a < c := by
    refine lt_of_le_of_ne hc_mem.1.1 fun h ↦ ?_
    have haxStar' : a < xStar := h ▸ hcxStar
    have hφ_gt' : ∀ v ∈ Ioc a xStar, η < φ v := h ▸ hφ_gt
    have htend : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) :=
      ((hφ_cont a (left_mem_Icc.2 haxStar'.le)).mono Ioc_subset_Icc_self).mono_left
        (nhdsWithin_le_iff.2 (Ioc_mem_nhdsGT haxStar'))
    have hge : η ≤ φ a := ge_of_tendsto htend
      (by filter_upwards [Ioc_mem_nhdsGT haxStar'] with v hv using (hφ_gt' v hv).le)
    linarith
  refine ⟨c, ⟨hac, hcxStar.trans_le hxStar_le_b⟩,
    fun v hv ↦ hw_lt_before v ⟨hv.1, hv.2.trans hcxStar⟩,
    hw_lt_before c ⟨hac.le, hcxStar⟩, ?_⟩
  have hφ_dini : (0 : EReal) ≤ Real.upperRightDini φ c := by
    have hliminf : (0 : EReal) ≤ Real.lowerRightDini φ c := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [Ioc_mem_nhdsGT hcxStar] with v hv
      have hpos : 0 < slope φ c v := by
        rw [slope_def_field]
        exact div_pos (sub_pos.mpr (hφc_le.trans_lt (hφ_gt v hv))) (sub_pos.mpr hv.1)
      exact EReal.coe_nonneg.mpr hpos.le
    exact hliminf.trans (Real.lowerRightDini_le_upperRightDini φ c)
  have hlin : Real.upperRightDini φ c = Real.upperRightDini w c + (ε : EReal) := by
    have heq : φ = fun v ↦ w v + (ε * v + 0) := by ext v; ring
    rw [heq, Real.upperRightDini_add_linear]
  rw [hlin] at hφ_dini
  cases hd : Real.upperRightDini w c with
  | bot =>
    rw [hd] at hφ_dini
    simp at hφ_dini
  | top =>
    exact le_top
  | coe r =>
    rw [hd, ← EReal.coe_add, EReal.coe_nonneg] at hφ_dini
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith

private lemma step_interval_strict_lt {t : ℤ → ℝ} {γ : ℤ → ℝ} {y : ℝ → ℝ}
    {T₀ R S τ Mγ C lam' a b P_ab r : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hR : 0 < R) (hS : 0 < S) (hτ : 0 ≤ τ)
    (hy_plc : IsPiecewiseLeftContOn t (T₀ - τ) y)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hMγ : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hMγ1 : 1 ≤ Mγ) (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1))
    (hdini : ∀ u : ℝ, T₀ ≤ u → (∀ k : ℤ, u ≠ t k) →
      Real.upperRightDini y u ≤ ((-R * y u + S * sSup (y '' Icc (u - τ) u) : ℝ) : EReal))
    (hC : sSup (y '' Icc (T₀ - τ) T₀) < C) (hCpos : 0 < C)
    (hlam' : 0 < lam')
    (hδ₀ : 0 < R - S * Mγ * Real.exp (lam' * τ) - lam')
    (hTa : T₀ ≤ a)
    (hnoimp : ∀ k : ℤ, ∀ x ∈ Ioo a b, x ≠ t k)
    (hcont_ab : ContinuousOn y (Ioc a b))
    (hr_tend : Tendsto y (𝓝[>] a) (𝓝 r))
    (hr_lt : r < C * P_ab * Real.exp (-lam' * (a - T₀)))
    (hP_pos : 0 < P_ab)
    (hP_eq : ∀ x ∈ Ioc a b, impulseJumpProd t γ T₀ x = P_ab)
    (hprev : ∀ v ∈ Icc T₀ a,
      y v < C * impulseJumpProd t γ T₀ v * Real.exp (-lam' * (v - T₀))) :
    ∀ x ∈ Ioc a b, y x < C * impulseJumpProd t γ T₀ x * Real.exp (-lam' * (x - T₀)) := by
  let U_right : ℝ → ℝ := fun x ↦ C * P_ab * Real.exp (-lam' * (x - T₀))
  let g : ℝ → ℝ := fun x ↦ if x = a then r else y x
  let w : ℝ → ℝ := fun x ↦ Real.exp (R * x) * (g x - U_right x)
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_Icc_extension_rightLim hcont_ab hr_tend
  have hU_cont : Continuous U_right := by fun_prop
  have hw_cont : ContinuousOn w (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).mul (hg_cont.sub hU_cont.continuousOn)
  have hwa : w a < 0 := by
    have hga : g a = r := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    dsimp [w]
    rw [hga]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hr_lt)
  by_contra! hnot
  obtain ⟨x₁, hx₁Ioc, hx₁ge⟩ := hnot
  have hx₁_U : U_right x₁ ≤ g x₁ := by
    have hg1 : g x₁ = y x₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hx₁Ioc.1.ne'
    have hU1 : U_right x₁ = C * impulseJumpProd t γ T₀ x₁ * Real.exp (-lam' * (x₁ - T₀)) := by
      dsimp [U_right]
      rw [hP_eq x₁ hx₁Ioc]
    linarith
  let δ₀ : ℝ := R - S * Mγ * Real.exp (lam' * τ) - lam'
  let ε : ℝ := (1 / 4) * Real.exp (R * a) * δ₀ * U_right b
  have hε : 0 < ε := by
    have : 0 < U_right b := by dsimp [U_right]; positivity
    positivity
  obtain ⟨c, hc_Ioo, hw_lt_before, hwc_neg, hc_dini_ge⟩ :=
    exists_interior_dini_lower_of_crossing hw_cont hwa
      ⟨x₁, hx₁Ioc, mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hx₁_U)⟩ hε
  have hgc : g c = y c := ite_eq_right_iff.mpr fun h ↦ absurd h hc_Ioo.1.ne'
  have hyc_lt : y c < U_right c := by
    have hprod : Real.exp (R * c) * (y c - U_right c) < 0 := by
      simpa [w, hgc] using hwc_neg
    linarith [neg_of_mul_neg_right hprod (Real.exp_pos (R * c)).le]
  have hind_c : ∀ v ∈ Icc T₀ c,
      y v ≤ C * impulseJumpProd t γ T₀ v * Real.exp (-lam' * (v - T₀)) := by
    intro v hv
    rcases le_or_gt v a with hva | hav
    · exact (hprev v ⟨hv.1, hva⟩).le
    · have hv_Ioc : v ∈ Ioc a b := ⟨hav, hv.2.trans hc_Ioo.2.le⟩
      have hgv : g v = y v := ite_eq_right_iff.mpr fun h ↦ absurd h hav.ne'
      have hwv : w v < 0 := by
        rcases eq_or_lt_of_le hv.2 with rfl | hvc
        · exact hwc_neg
        · exact hw_lt_before v ⟨hav.le, hvc⟩
      have hprod : Real.exp (R * v) * (y v - U_right v) < 0 := by
        simpa [w, hgv] using hwv
      have hyU : y v < U_right v := by
        linarith [neg_of_mul_neg_right hprod (Real.exp_pos (R * v)).le]
      have hUv : U_right v = C * impulseJumpProd t γ T₀ v * Real.exp (-lam' * (v - T₀)) := by
        dsimp [U_right]
        rw [hP_eq v hv_Ioc]
      linarith
  have hsup_c := sSup_delay_le_barrier ht hτ hy_plc hγ hMγ hMγ1 hsep hC hCpos hlam'
    (hTa.trans hc_Ioo.1.le) hind_c
  have hUc_eq : C * impulseJumpProd t γ T₀ c * Real.exp (-lam' * (c - T₀)) = U_right c := by
    dsimp [U_right]
    rw [hP_eq c ⟨hc_Ioo.1, hc_Ioo.2.le⟩]
  rw [hUc_eq] at hsup_c
  let B : ℝ := -R * y c + S * sSup (y '' Icc (c - τ) c)
  have hdini_c : Real.upperRightDini y c ≤ (B : EReal) :=
    hdini c (hTa.trans hc_Ioo.1.le) (fun k ↦ hnoimp k c hc_Ioo)
  have hUc_pos : 0 < U_right c := by dsimp [U_right]; positivity
  let η₁ : ℝ := (1 / 2) * δ₀ * U_right c
  have hη₁_pos : 0 < η₁ := by positivity
  have hslope_y : ∀ᶠ x in 𝓝[>] c, slope y c x < B + η₁ := by
    have hlt : Real.upperRightDini y c < ((B + η₁ : ℝ) : EReal) :=
      hdini_c.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)] with x hx
    exact EReal.coe_lt_coe_iff.mp hx
  have hderiv_exp : HasDerivAt (fun x ↦ Real.exp (R * x)) (R * Real.exp (R * c)) c := by
    simpa [mul_comm] using ((hasDerivAt_id c).const_mul R).exp
  have hderiv_U : HasDerivAt U_right (-lam' * U_right c) c := by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-lam' * (x - T₀)))
        (-lam' * Real.exp (-lam' * (c - T₀))) c := by
      have hlin : HasDerivAt (fun x ↦ -lam' * (x - T₀)) (-lam') c := by
        simpa using ((hasDerivAt_id c).sub_const T₀).const_mul (-lam')
      simpa [mul_comm] using hlin.exp
    convert h1.const_mul (C * P_ab) using 1
    dsimp [U_right]
    ring
  let ψ : ℝ → ℝ := fun x ↦
    Real.exp (R * x) * (B + η₁) + (y c - U_right c) * slope (fun z ↦ Real.exp (R * z)) c x -
      Real.exp (R * x) * slope U_right c x
  let L : ℝ := Real.exp (R * c) * (B + η₁) + (y c - U_right c) * (R * Real.exp (R * c)) -
    Real.exp (R * c) * (-lam' * U_right c)
  have hψ_tend : Tendsto ψ (𝓝[>] c) (𝓝 L) := by
    have h1 : Tendsto (fun x ↦ Real.exp (R * x)) (𝓝[>] c) (𝓝 (Real.exp (R * c))) :=
      (hderiv_exp.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (slope (fun z ↦ Real.exp (R * z)) c) (𝓝[>] c) (𝓝 (R * Real.exp (R * c))) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_exp).mono_left
        (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
          ⟨univ, isOpen_univ, mem_univ c, fun _ hz ↦ hz.2.ne'⟩))
    have h3 : Tendsto (slope U_right c) (𝓝[>] c) (𝓝 (-lam' * U_right c)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_U).mono_left
        (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
          ⟨univ, isOpen_univ, mem_univ c, fun _ hz ↦ hz.2.ne'⟩))
    exact (h1.mul tendsto_const_nhds).add (tendsto_const_nhds.mul h2) |>.sub (h1.mul h3)
  have hB_le : B ≤ -R * y c + S * Mγ * Real.exp (lam' * τ) * U_right c := by
    dsimp [B]
    have hS_sup := mul_le_mul_of_nonneg_left hsup_c hS.le
    linarith [show S * (Mγ * Real.exp (lam' * τ) * U_right c) =
      S * Mγ * Real.exp (lam' * τ) * U_right c by ring]
  have hexp_pos : 0 < Real.exp (R * c) := Real.exp_pos _
  have hL_le : L ≤ -(1 / 2) * Real.exp (R * c) * δ₀ * U_right c := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hB_le η₁) hexp_pos.le
    have hid : Real.exp (R * c) * (-R * y c + S * Mγ * Real.exp (lam' * τ) * U_right c + η₁) +
        (y c - U_right c) * (R * Real.exp (R * c)) - Real.exp (R * c) * (-lam' * U_right c) =
        -(1 / 2) * Real.exp (R * c) * δ₀ * U_right c := by
      dsimp [η₁, δ₀]
      ring
    dsimp [L]
    linarith
  let M_neg : ℝ := -(3 / 8) * Real.exp (R * c) * δ₀ * U_right c
  have hlim_lt : L < M_neg := by
    have h4 : 0 < Real.exp (R * c) * δ₀ * U_right c := by positivity
    dsimp [M_neg]
    linarith
  have hw_slope_lt : ∀ᶠ x in 𝓝[>] c, slope w c x < M_neg := by
    have hIoo : Ioo a b ∈ 𝓝[>] c := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hc_Ioo)
    filter_upwards [hIoo, hslope_y, hψ_tend (Iio_mem_nhds hlim_lt), self_mem_nhdsWithin] with
      x hxIoo hsy hψx (hcx : c < x)
    have hgx : g x = y x := ite_eq_right_iff.mpr fun h ↦ absurd h hxIoo.1.ne'
    have hsub : x - c ≠ 0 := sub_ne_zero.mpr hcx.ne'
    have hsl : slope w c x = Real.exp (R * x) * slope y c x +
        (y c - U_right c) * slope (fun z ↦ Real.exp (R * z)) c x -
        Real.exp (R * x) * slope U_right c x := by
      dsimp [w]
      rw [slope_def_field, hgc, hgx, slope_def_field, slope_def_field, slope_def_field]
      field_simp [hsub]
      ring
    have hle : slope w c x ≤ ψ x := by
      rw [hsl]
      dsimp [ψ]
      have := mul_le_mul_of_nonneg_left hsy.le (Real.exp_pos (R * x)).le
      linarith
    exact hle.trans_lt hψx
  have hwdini_le : Real.upperRightDini w c ≤ (M_neg : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hw_slope_lt] with x hx
    exact EReal.coe_le_coe_iff.mpr hx.le
  have hM_lt_ε : (M_neg : EReal) < (-ε : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
    have h1 : Real.exp (R * a) ≤ Real.exp (R * c) :=
      Real.exp_le_exp.mpr (by nlinarith [hc_Ioo.1])
    have h2 : U_right b ≤ U_right c := by
      dsimp [U_right]
      have : Real.exp (-lam' * (b - T₀)) ≤ Real.exp (-lam' * (c - T₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [hc_Ioo.2])
      gcongr
    have h3 : ε ≤ (1 / 4) * Real.exp (R * c) * δ₀ * U_right c := by
      dsimp [ε]
      gcongr
    have h4 : 0 < Real.exp (R * c) * δ₀ * U_right c := by positivity
    dsimp [M_neg]
    linarith
  exact not_lt_of_ge (hc_dini_ge.trans hwdini_le) hM_lt_ε

private lemma impulsive_halanay_strict_of_lt {t : ℤ → ℝ} {γ : ℤ → ℝ} {y : ℝ → ℝ}
    {T₀ R S τ Mγ lam lam' C u : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hR : 0 < R) (hS : 0 < S) (hτ : 0 ≤ τ)
    (hy_nonneg : ∀ s : ℝ, T₀ - τ ≤ s → 0 ≤ y s)
    (hy_plc : IsPiecewiseLeftContOn t (T₀ - τ) y)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hjump : ∀ k : ℤ, T₀ ≤ t k → ∀ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r) →
      r - y (t k) ≤ γ k * y (t k))
    (hMγ_bound : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hdini : ∀ v : ℝ, T₀ ≤ v → (∀ k : ℤ, v ≠ t k) →
      Real.upperRightDini y v ≤ ((-R * y v + S * sSup (y '' Icc (v - τ) v) : ℝ) : EReal))
    (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1))
    (hlam : lam ≤ R - S * Mγ * Real.exp (lam * τ))
    (hlam'_pos : 0 < lam') (hlam'_lt : lam' < lam)
    (hC : sSup (y '' Icc (T₀ - τ) T₀) < C)
    (hu : T₀ ≤ u) :
    y u < C * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀)) := by
  have hY₀_nonneg : 0 ≤ sSup (y '' Icc (T₀ - τ) T₀) := by
    have hmem : y T₀ ∈ y '' Icc (T₀ - τ) T₀ := ⟨T₀, ⟨by linarith, le_rfl⟩, rfl⟩
    exact (hy_nonneg T₀ (by linarith)).trans (le_csSup (hy_plc.bddAbove_Icc ht le_rfl) hmem)
  have hCpos : 0 < C := hY₀_nonneg.trans_lt hC
  obtain ⟨k_top, hk_top⟩ := (tendsto_atTop_atTop.mp ht.tendsto_atTop) T₀
  have hTk_top : T₀ ≤ t k_top := hk_top k_top le_rfl
  have hMγ1 : 1 ≤ Mγ := (le_max_right _ _).trans (hMγ_bound k_top hTk_top)
  have hMγ_pos : 0 < Mγ := zero_lt_one.trans_le hMγ1
  have hδ₀ : 0 < R - S * Mγ * Real.exp (lam' * τ) - lam' := by
    have hexp : Real.exp (lam' * τ) ≤ Real.exp (lam * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam'_lt.le hτ)
    have hSM : S * Mγ * Real.exp (lam' * τ) ≤ S * Mγ * Real.exp (lam * τ) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hS.le hMγ_pos.le)
    linarith
  let n₀ := impulseIndex t T₀
  have hn₀ : t n₀ < T₀ ∧ T₀ ≤ t (n₀ + 1) := impulseIndex_spec ht T₀
  have hyT₀ : y T₀ < C * impulseJumpProd t γ T₀ T₀ * Real.exp (-lam' * (T₀ - T₀)) := by
    rw [impulseJumpProd_eq_one_of_le_succ ht hn₀.2]
    have hmem : y T₀ ∈ y '' Icc (T₀ - τ) T₀ := ⟨T₀, ⟨by linarith, le_rfl⟩, rfl⟩
    have hle : y T₀ ≤ sSup (y '' Icc (T₀ - τ) T₀) :=
      le_csSup (hy_plc.bddAbove_Icc ht le_rfl) hmem
    simpa using hle.trans_lt hC
  have hind : ∀ m : ℕ, ∀ v ∈ Icc T₀ (t (n₀ + (m : ℤ) + 1)),
      y v < C * impulseJumpProd t γ T₀ v * Real.exp (-lam' * (v - T₀)) := by
    intro m
    induction m with
    | zero =>
      intro v hv
      simp only [Nat.cast_zero, add_zero] at hv ⊢
      rcases eq_or_lt_of_le hv.1 with rfl | hTv
      · exact hyT₀
      · have hT_lt : T₀ < t (n₀ + 1) := hTv.trans_le hv.2
        have hnoimp : ∀ k : ℤ, ∀ x ∈ Ioo T₀ (t (n₀ + 1)), x ≠ t k := by
          intro k x hx hxk
          rw [hxk] at hx
          have h1 : n₀ < k := ht.strictMono.lt_iff_lt.mp (hn₀.1.trans hx.1)
          have h2 : k < n₀ + 1 := ht.strictMono.lt_iff_lt.mp hx.2
          omega
        have hsub : Icc T₀ (t (n₀ + 1)) ⊆ Ioc (t n₀) (t (n₀ + 1)) ∩ Ici (T₀ - τ) := fun x hx ↦
          ⟨⟨hn₀.1.trans_le hx.1, hx.2⟩, show T₀ - τ ≤ x by linarith [hx.1, hτ]⟩
        have hcont_Icc : ContinuousOn y (Icc T₀ (t (n₀ + 1))) :=
          (hy_plc.continuousOn_Ioc_inter_Ici n₀).mono hsub
        have hr_tend : Tendsto y (𝓝[>] T₀) (𝓝 (y T₀)) :=
          (hcont_Icc T₀ (left_mem_Icc.2 hT_lt.le)).mono_left
            (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
              ⟨Iio (t (n₀ + 1)), isOpen_Iio, hT_lt, fun _ hz ↦ ⟨le_of_lt hz.2, le_of_lt hz.1⟩⟩))
        have hr_lt : y T₀ < C * (1 : ℝ) * Real.exp (-lam' * (T₀ - T₀)) := by
          have := hyT₀
          rwa [impulseJumpProd_eq_one_of_le_succ ht hn₀.2] at this
        exact step_interval_strict_lt ht hR hS hτ hy_plc hγ hMγ_bound hMγ1 hsep hdini hC hCpos
          hlam'_pos hδ₀ le_rfl hnoimp (hcont_Icc.mono Ioc_subset_Icc_self) hr_tend hr_lt
          zero_lt_one (fun _ hx ↦ impulseJumpProd_eq_one_of_le_succ ht hx.2)
          (fun w hw ↦ by
            have hweq : w = T₀ := le_antisymm hw.2 hw.1
            rwa [hweq]) v ⟨hTv, hv.2⟩
    | succ m ih =>
      intro v hv
      let k := n₀ + (m : ℤ) + 1
      have hk_eq : n₀ + ((m + 1 : ℕ) : ℤ) + 1 = k + 1 := by omega
      rw [hk_eq] at hv
      have hTk : T₀ ≤ t k := hn₀.2.trans (ht.strictMono.monotone (by omega))
      rcases le_or_gt v (t k) with hvk | hkv
      · exact ih v ⟨hv.1, hvk⟩
      · have hnoimp : ∀ j : ℤ, ∀ x ∈ Ioo (t k) (t (k + 1)), x ≠ t j := by
          intro j x hx hxj
          rw [hxj] at hx
          have h1 : k < j := ht.strictMono.lt_iff_lt.mp hx.1
          have h2 : j < k + 1 := ht.strictMono.lt_iff_lt.mp hx.2
          omega
        have hsub : Ioc (t k) (t (k + 1)) ⊆ Ioc (t k) (t (k + 1)) ∩ Ici (T₀ - τ) := fun x hx ↦
          ⟨hx, show T₀ - τ ≤ x by linarith [hx.1, hTk, hτ]⟩
        have hcont_ab : ContinuousOn y (Ioc (t k) (t (k + 1))) :=
          (hy_plc.continuousOn_Ioc_inter_Ici k).mono hsub
        have hatk : T₀ - τ ≤ t k := by linarith
        let r := rightLimAt t y k
        have hr_tend : Tendsto y (𝓝[>] (t k)) (𝓝 r) :=
          tendsto_rightLimAt_of_isPiecewiseLeftContOn hy_plc hatk
        have hjump_k : r - y (t k) ≤ γ k * y (t k) := hjump k hTk r hr_tend
        have hγ_pos : 0 < γ k + 1 := by linarith [hγ k hTk]
        have hytk_lt : y (t k) < C * impulseJumpProd t γ T₀ (t k) * Real.exp (-lam' * (t k - T₀)) :=
          ih (t k) ⟨hTk, le_rfl⟩
        have hr_lt : r < C * ((γ k + 1) * impulseJumpProd t γ T₀ (t k)) *
            Real.exp (-lam' * (t k - T₀)) := by
          have hr_le : r ≤ (γ k + 1) * y (t k) := by linarith
          calc r ≤ (γ k + 1) * y (t k) := hr_le
            _ < (γ k + 1) * (C * impulseJumpProd t γ T₀ (t k) * Real.exp (-lam' * (t k - T₀))) :=
                mul_lt_mul_of_pos_left hytk_lt hγ_pos
            _ = C * ((γ k + 1) * impulseJumpProd t γ T₀ (t k)) *
                  Real.exp (-lam' * (t k - T₀)) := by ring
        have hP_pos : 0 < (γ k + 1) * impulseJumpProd t γ T₀ (t k) :=
          mul_pos hγ_pos (impulseJumpProd_pos ht hγ)
        exact step_interval_strict_lt ht hR hS hτ hy_plc hγ hMγ_bound hMγ1 hsep hdini hC hCpos
          hlam'_pos hδ₀ hTk hnoimp hcont_ab hr_tend hr_lt hP_pos
          (fun x hx ↦ impulseJumpProd_eq_mul_of_Ioc ht hTk hx) ih v ⟨hkv, hv.2⟩
  let n₁ := impulseIndex t u
  have hn₀₁ : n₀ ≤ n₁ := impulseIndex_mono ht hu
  let m := (n₁ - n₀).toNat
  have hm_eq : n₀ + (m : ℤ) + 1 = n₁ + 1 := by omega
  have hu_mem : u ∈ Icc T₀ (t (n₀ + (m : ℤ) + 1)) := by
    rw [hm_eq]
    exact ⟨hu, le_t_impulseIndex_succ ht u⟩
  exact hind m u hu_mem

/-- **Repaired Impulsive Halanay-Type Delay Differential Inequality**: if `y` is nonnegative and
piecewise left-continuous on `[T₀ - τ, ∞)` along an impulsive time sequence `t : ℤ → ℝ`, satisfies
the jump condition `r - y (t k) ≤ γ k * y (t k)` at every right limit `r` for `t k ≥ T₀`,
inter-impulse separation `τ ≤ t k - t (k - 1)` for `t k ≥ T₀`, and the Halanay upper-right Dini
inequality `Real.upperRightDini y u ≤ -R * y u + S * sSup (y '' Set.Icc (u - τ) u)` away from
`Set.range t`, then for every decay rate `lam > 0` satisfying
`lam ≤ R - S * Mγ * Real.exp (lam * τ)` and all `u ≥ T₀`,
`y u ≤ sSup (y '' Set.Icc (T₀ - τ) T₀) * (∏_{T₀ ≤ t_k < u} (γ k + 1)) * Real.exp (-lam * (u - T₀))`.
-/
theorem impulsive_halanay {t : ℤ → ℝ} {γ : ℤ → ℝ} {y : ℝ → ℝ}
    {T₀ R S τ Mγ lam u : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hR : 0 < R) (hS : 0 < S) (hτ : 0 ≤ τ)
    (hy_nonneg : ∀ s : ℝ, T₀ - τ ≤ s → 0 ≤ y s)
    (hy_plc : IsPiecewiseLeftContOn t (T₀ - τ) y)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hjump : ∀ k : ℤ, T₀ ≤ t k → ∀ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r) →
      r - y (t k) ≤ γ k * y (t k))
    (hMγ_bound : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hdini : ∀ v : ℝ, T₀ ≤ v → (∀ k : ℤ, v ≠ t k) →
      Real.upperRightDini y v ≤ ((-R * y v + S * sSup (y '' Icc (v - τ) v) : ℝ) : EReal))
    (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1))
    (hlam_pos : 0 < lam)
    (hlam : lam ≤ R - S * Mγ * Real.exp (lam * τ))
    (hu : T₀ ≤ u) :
    y u ≤ sSup (y '' Icc (T₀ - τ) T₀) *
      (∏ k ∈ (Finset.Icc (impulseIndex t T₀ - 1) (impulseIndex t u)).filter
        (fun k ↦ T₀ ≤ t k ∧ t k < u), (γ k + 1)) *
      Real.exp (-lam * (u - T₀)) := by
  let Y₀ := sSup (y '' Icc (T₀ - τ) T₀)
  suffices h : y u ≤ Y₀ * impulseJumpProd t γ T₀ u * Real.exp (-lam * (u - T₀)) from h
  have h_all : ∀ lam' ∈ Ioo 0 lam,
      y u ≤ Y₀ * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀)) := by
    intro lam' hlam'
    have htendC : Tendsto (fun C : ℝ ↦ C * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀)))
        (𝓝[>] Y₀) (𝓝 (Y₀ * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀)))) := by
      have hcont : Continuous
          (fun C : ℝ ↦ C * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀))) := by
        fun_prop
      exact (hcont.tendsto Y₀).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htendC ?_
    filter_upwards [self_mem_nhdsWithin] with C (hC : Y₀ < C)
    exact (impulsive_halanay_strict_of_lt ht hR hS hτ hy_nonneg hy_plc hγ hjump hMγ_bound
      hdini hsep hlam hlam'.1 hlam'.2 hC hu).le
  have htend_lam : Tendsto
      (fun lam' : ℝ ↦ Y₀ * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀)))
      (𝓝[<] lam) (𝓝 (Y₀ * impulseJumpProd t γ T₀ u * Real.exp (-lam * (u - T₀)))) := by
    have hcont : Continuous
        (fun lam' : ℝ ↦ Y₀ * impulseJumpProd t γ T₀ u * Real.exp (-lam' * (u - T₀))) := by
      fun_prop
    exact (hcont.tendsto lam).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend_lam ?_
  filter_upwards [Ioo_mem_nhdsLT hlam_pos] with lam' hlam'
  exact h_all lam' hlam'

/-- Corollary of `ODE.impulsive_halanay` when `y` admits a classical right-hand derivative off
`Set.range t`. -/
theorem impulsive_halanay_of_hasDerivWithinAt {t : ℤ → ℝ} {γ : ℤ → ℝ} {y : ℝ → ℝ}
    {T₀ R S τ Mγ lam u : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hR : 0 < R) (hS : 0 < S) (hτ : 0 ≤ τ)
    (hy_nonneg : ∀ s : ℝ, T₀ - τ ≤ s → 0 ≤ y s)
    (hy_plc : IsPiecewiseLeftContOn t (T₀ - τ) y)
    (hγ : ∀ k : ℤ, T₀ ≤ t k → -1 < γ k)
    (hjump : ∀ k : ℤ, T₀ ≤ t k → ∀ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r) →
      r - y (t k) ≤ γ k * y (t k))
    (hMγ_bound : ∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ)
    (hderiv : ∀ v : ℝ, T₀ ≤ v → (∀ k : ℤ, v ≠ t k) →
      ∃ d : ℝ, HasDerivWithinAt y d (Ioi v) v ∧
        d ≤ -R * y v + S * sSup (y '' Icc (v - τ) v))
    (hsep : ∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1))
    (hlam_pos : 0 < lam)
    (hlam : lam ≤ R - S * Mγ * Real.exp (lam * τ))
    (hu : T₀ ≤ u) :
    y u ≤ sSup (y '' Icc (T₀ - τ) T₀) *
      (∏ k ∈ (Finset.Icc (impulseIndex t T₀ - 1) (impulseIndex t u)).filter
        (fun k ↦ T₀ ≤ t k ∧ t k < u), (γ k + 1)) *
      Real.exp (-lam * (u - T₀)) := by
  refine impulsive_halanay ht hR hS hτ hy_nonneg hy_plc hγ hjump hMγ_bound ?_ hsep hlam_pos hlam hu
  intro v hv hvt
  obtain ⟨d, hd, hdle⟩ := hderiv v hv hvt
  have hdiff : Ioi v \ {v} = Ioi v := by
    ext z
    simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact fun h ↦ h.ne'
  have hd' : Tendsto (slope y v) (𝓝[>] v) (𝓝 d) := by
    have h0 := hasDerivWithinAt_iff_tendsto_slope.mp hd
    rwa [hdiff] at h0
  have htend : Tendsto (fun x ↦ ((slope y v x : ℝ) : EReal)) (𝓝[>] v) (𝓝 (d : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp hd'
  rw [Real.upperRightDini_def, htend.limsup_eq]
  exact EReal.coe_le_coe_iff.mpr hdle

end ImpulsiveHalanay

/-! ### Endpoint Sharpness Counterexamples -/

section EndpointSharpness

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Lower-endpoint sharpness counterexample**: replacing the lower endpoint condition `T₀ ≤ t k`
in the product index by strict `T₀ < t k` fails when `T₀ = t 0 = 0`, `γ 0 = 1 > 0`, and
`u = 1 / 2 > 0`. -/
theorem not_impulsive_halanay_strict_lower :
    ∃ (t : ℤ → ℝ) (γ : ℤ → ℝ) (y : ℝ → ℝ) (T₀ R S τ Mγ lam u : ℝ),
      IsImpulsiveTimeSeq t ∧ 0 < R ∧ 0 < S ∧ 0 ≤ τ ∧
      (∀ s : ℝ, T₀ - τ ≤ s → 0 ≤ y s) ∧
      IsPiecewiseLeftContOn t (T₀ - τ) y ∧
      (∀ k : ℤ, T₀ ≤ t k → -1 < γ k) ∧
      (∀ k : ℤ, T₀ ≤ t k → ∀ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r) →
        r - y (t k) ≤ γ k * y (t k)) ∧
      (∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ) ∧
      S * Mγ < R ∧
      (∀ v : ℝ, T₀ ≤ v → (∀ k : ℤ, v ≠ t k) →
        Real.upperRightDini y v ≤ ((-R * y v + S * sSup (y '' Icc (v - τ) v) : ℝ) : EReal)) ∧
      (∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1)) ∧
      0 < lam ∧ lam ≤ R - S * Mγ * Real.exp (lam * τ) ∧ T₀ ≤ u ∧
      ¬ (y u ≤ sSup (y '' Icc (T₀ - τ) T₀) *
        (∏ k ∈ (Finset.Icc (impulseIndex t T₀ - 1) (impulseIndex t u + 1)).filter
          (fun k ↦ T₀ < t k ∧ t k ≤ u), (γ k + 1)) *
        Real.exp (-lam * (u - T₀))) := by
  let t : ℤ → ℝ := fun k ↦ (k : ℝ)
  let γ : ℤ → ℝ := fun _ ↦ 1
  let y : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else 2 * Real.exp (-x)
  refine ⟨t, γ, y, 0, 3 / 2, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2,
    isImpulsiveTimeSeq_intCast, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    by norm_num, ?_, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · intro s _
    dsimp [y]
    split_ifs <;> positivity
  · intro k
    refine ⟨?_, fun _ ↦ ?_⟩
    · by_cases hk : k < 0
      · have heq : EqOn y (fun _ ↦ 1) (Ioc (t k) (t (k + 1)) ∩ Ici (0 - 1 / 2)) := by
          intro x hx
          have hk1 : (k + 1 : ℤ) ≤ 0 := by omega
          have hx0 : x ≤ 0 := by
            have hle := hx.1.2
            dsimp [t] at hle
            exact hle.trans (by exact_mod_cast hk1)
          exact ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
        exact continuousOn_const.congr heq
      · have heq : EqOn y (fun x ↦ 2 * Real.exp (-x))
            (Ioc (t k) (t (k + 1)) ∩ Ici (0 - 1 / 2)) := by
          intro x hx
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk)
          have hx0 : ¬ x ≤ 0 := not_le.mpr (hk0.trans_lt hx.1.1)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hx0
        exact (Continuous.continuousOn (by fun_prop)).congr heq
    · by_cases hk : k < 0
      · refine ⟨1, ?_⟩
        have hk0 : (k : ℝ) < 0 := by exact_mod_cast hk
        have hev : y =ᶠ[𝓝[>] (t k)] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioo_mem_nhdsGT hk0] with x hx
          exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2.le h
        exact tendsto_const_nhds.congr' hev.symm
      · refine ⟨2 * Real.exp (-(k : ℝ)), ?_⟩
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk)
        have hev : y =ᶠ[𝓝[>] (t k)] fun x ↦ 2 * Real.exp (-x) := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : (k : ℝ) < x)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hk0.trans_lt hx))
        have hcont : Continuous (fun x : ℝ ↦ 2 * Real.exp (-x)) := by fun_prop
        exact ((hcont.tendsto (k : ℝ)).mono_left nhdsWithin_le_nhds).congr' hev.symm
  · intro _ _; norm_num [γ]
  · intro k hk r hr
    dsimp [t] at hk
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk
    rcases eq_or_lt_of_le hk0 with rfl | hkpos
    · have hev : y =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦ 2 * Real.exp (-x) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : (0 : ℝ) < x)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)
      have htend : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 2) := by
        have hcont : Continuous (fun x : ℝ ↦ 2 * Real.exp (-x)) := by fun_prop
        simpa using ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hev.symm
      dsimp [t] at hr
      rw [Int.cast_zero] at hr
      have hr2 : r = 2 := tendsto_nhds_unique hr htend
      have hy0 : y 0 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      dsimp [t, γ] at *
      rw [Int.cast_zero, hr2, hy0]
      norm_num
    · have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      have hev : y =ᶠ[𝓝[>] (t k)] fun x ↦ 2 * Real.exp (-x) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : (k : ℝ) < x)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hk_real.trans hx))
      have htend : Tendsto y (𝓝[>] (t k)) (𝓝 (2 * Real.exp (-(k : ℝ)))) := by
        have hcont : Continuous (fun x : ℝ ↦ 2 * Real.exp (-x)) := by fun_prop
        exact ((hcont.tendsto (k : ℝ)).mono_left nhdsWithin_le_nhds).congr' hev.symm
      have hreq : r = 2 * Real.exp (-(k : ℝ)) := tendsto_nhds_unique hr htend
      have hyk : y (t k) = 2 * Real.exp (-(k : ℝ)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk_real)
      rw [hreq, hyk]
      norm_num [γ]
      positivity
  · intro _ _; norm_num [γ]
  · intro v hv hvt
    have hv_ne0 : v ≠ 0 := by simpa [t] using hvt 0
    have hv_pos : 0 < v := lt_of_le_of_ne hv hv_ne0.symm
    have hyv : y v = 2 * Real.exp (-v) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv_pos)
    have hderiv : HasDerivAt y (-y v) v := by
      have hev : y =ᶠ[𝓝 v] fun x ↦ 2 * Real.exp (-x) := by
        filter_upwards [Ioi_mem_nhds hv_pos] with x hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)
      have hd : HasDerivAt (fun x ↦ 2 * Real.exp (-x)) (-2 * Real.exp (-v)) v := by
        simpa [mul_comm] using ((hasDerivAt_id v).neg.exp).const_mul 2
      rw [hyv]
      convert hd.congr_of_eventuallyEq hev using 1
      ring
    have htend : Tendsto (fun x ↦ ((slope y v x : ℝ) : EReal)) (𝓝[>] v)
        (𝓝 ((-y v : ℝ) : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
        ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
            ⟨univ, isOpen_univ, mem_univ v, fun _ hz ↦ hz.2.ne'⟩)))
    rw [Real.upperRightDini_def, htend.limsup_eq, EReal.coe_le_coe_iff]
    have hbdd : BddAbove (y '' Icc (v - 1 / 2) v) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      dsimp [y]
      split_ifs with hs
      · norm_num
      · push Not at hs
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
    have hy_le_sup : y v ≤ sSup (y '' Icc (v - 1 / 2) v) :=
      le_csSup hbdd ⟨v, ⟨by linarith, le_rfl⟩, rfl⟩
    calc -y v = -(3 / 2 : ℝ) * y v + (1 / 2 : ℝ) * y v := by ring
      _ ≤ -(3 / 2 : ℝ) * y v + (1 / 2 : ℝ) * sSup (y '' Icc (v - 1 / 2) v) := by gcongr
  · intro k _
    dsimp [t]
    push_cast
    linarith
  · have h1 : Real.exp (1 / 2 * (1 / 2 : ℝ)) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h2 := exp_half_lt_two
    linarith
  · have hsup : sSup (y '' Icc (0 - 1 / 2 : ℝ) 0) = 1 := by
      have himg : y '' Icc (0 - 1 / 2 : ℝ) 0 = {1} := by
        ext z
        simp only [mem_image, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨s, ⟨_, hs0⟩, rfl⟩
          dsimp [y]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hs0 h
        · rintro rfl
          refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
          dsimp [y]
          exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      rw [himg, csSup_singleton]
    have hemp : (Finset.Icc (impulseIndex t 0 - 1) (impulseIndex t (1 / 2) + 1)).filter
        (fun k ↦ (0 : ℝ) < t k ∧ t k ≤ 1 / 2) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro _ hk0 hk1
      dsimp [t] at hk0 hk1
      have hk_pos : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk0
        omega
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith
    rw [hsup, hemp, Finset.prod_empty]
    have hy_half : y (1 / 2) = 2 * Real.exp (-(1 / 2 : ℝ)) :=
      ite_eq_right_iff.mpr (by norm_num)
    rw [hy_half]
    simp only [sub_zero, one_mul, mul_one, not_le]
    have h1 : Real.exp (-(1 / 2) * (1 / 2 : ℝ)) =
        Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]
      norm_num
    have h2 : Real.exp (1 / 4 : ℝ) < 2 :=
      (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans_lt exp_half_lt_two
    rw [h1]
    exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)

/-- **Upper-endpoint sharpness counterexample**: replacing the upper endpoint condition `t k < u`
in the product index by non-strict `t k ≤ u` fails when `T₀ = 1 / 2`, `u = t 1 = 1`, and
`γ 1 = -1 / 2 < 0`. -/
theorem not_impulsive_halanay_le_upper :
    ∃ (t : ℤ → ℝ) (γ : ℤ → ℝ) (y : ℝ → ℝ) (T₀ R S τ Mγ lam u : ℝ),
      IsImpulsiveTimeSeq t ∧ 0 < R ∧ 0 < S ∧ 0 ≤ τ ∧
      (∀ s : ℝ, T₀ - τ ≤ s → 0 ≤ y s) ∧
      IsPiecewiseLeftContOn t (T₀ - τ) y ∧
      (∀ k : ℤ, T₀ ≤ t k → -1 < γ k) ∧
      (∀ k : ℤ, T₀ ≤ t k → ∀ r : ℝ, Tendsto y (𝓝[>] (t k)) (𝓝 r) →
        r - y (t k) ≤ γ k * y (t k)) ∧
      (∀ k : ℤ, T₀ ≤ t k → max ((γ k + 1)⁻¹) 1 ≤ Mγ) ∧
      S * Mγ < R ∧
      (∀ v : ℝ, T₀ ≤ v → (∀ k : ℤ, v ≠ t k) →
        Real.upperRightDini y v ≤ ((-R * y v + S * sSup (y '' Icc (v - τ) v) : ℝ) : EReal)) ∧
      (∀ k : ℤ, T₀ ≤ t k → τ ≤ t k - t (k - 1)) ∧
      0 < lam ∧ lam ≤ R - S * Mγ * Real.exp (lam * τ) ∧ T₀ ≤ u ∧
      ¬ (y u ≤ sSup (y '' Icc (T₀ - τ) T₀) *
        (∏ k ∈ (Finset.Icc (impulseIndex t T₀ - 1) (impulseIndex t u + 1)).filter
          (fun k ↦ T₀ < t k ∧ t k ≤ u), (γ k + 1)) *
        Real.exp (-lam * (u - T₀))) := by
  let t : ℤ → ℝ := fun k ↦ (k : ℝ)
  let γ : ℤ → ℝ := fun k ↦ if k = 1 then -(1 / 2) else 0
  let y : ℝ → ℝ := fun x ↦
    if x ≤ 1 then Real.exp (-(1 / 4) * (x - 1 / 2))
    else (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2))
  refine ⟨t, γ, y, 1 / 2, 11 / 32, 3 / 32, 1 / 2, 2, 1 / 32, 1,
    isImpulsiveTimeSeq_intCast, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    by norm_num, ?_, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · intro s _
    dsimp [y]
    split_ifs <;> positivity
  · intro k
    refine ⟨?_, fun _ ↦ ?_⟩
    · by_cases hk : k < 1
      · have heq : EqOn y (fun x ↦ Real.exp (-(1 / 4) * (x - 1 / 2)))
            (Ioc (t k) (t (k + 1)) ∩ Ici (1 / 2 - 1 / 2)) := by
          intro x hx
          have hk1 : (k + 1 : ℤ) ≤ 1 := by omega
          have hx1 : x ≤ 1 := by
            have hle := hx.1.2
            dsimp [t] at hle
            exact hle.trans (by exact_mod_cast hk1)
          exact ite_eq_left_iff.mpr fun h ↦ absurd hx1 h
        exact (Continuous.continuousOn (by fun_prop)).congr heq
      · have heq : EqOn y (fun x ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2)))
            (Ioc (t k) (t (k + 1)) ∩ Ici (1 / 2 - 1 / 2)) := by
          intro x hx
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk)
          have hx1 : ¬ x ≤ 1 := not_le.mpr (hk1.trans_lt hx.1.1)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hx1
        exact (Continuous.continuousOn (by fun_prop)).congr heq
    · by_cases hk : k < 1
      · refine ⟨Real.exp (-(1 / 4) * ((k : ℝ) - 1 / 2)), ?_⟩
        have hk1 : (k : ℝ) < 1 := by exact_mod_cast hk
        have hev : y =ᶠ[𝓝[>] (t k)] fun x ↦ Real.exp (-(1 / 4) * (x - 1 / 2)) := by
          filter_upwards [Ioo_mem_nhdsGT hk1] with x hx
          exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2.le h
        have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(1 / 4) * (x - 1 / 2))) := by fun_prop
        exact ((hcont.tendsto (k : ℝ)).mono_left nhdsWithin_le_nhds).congr' hev.symm
      · refine ⟨(1 / 2) * Real.exp (-(1 / 4) * ((k : ℝ) - 1 / 2)), ?_⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk)
        have hev : y =ᶠ[𝓝[>] (t k)] fun x ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2)) := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : (k : ℝ) < x)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hk1.trans_lt hx))
        have hcont : Continuous (fun x : ℝ ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2))) := by
          fun_prop
        exact ((hcont.tendsto (k : ℝ)).mono_left nhdsWithin_le_nhds).congr' hev.symm
  · intro k _
    dsimp [γ]
    split_ifs <;> norm_num
  · intro k hk r hr
    have hk1_int : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
      omega
    rcases eq_or_lt_of_le hk1_int with rfl | hkgt
    · have hev : y =ᶠ[𝓝[>] (1 : ℝ)] fun x ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2)) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : (1 : ℝ) < x)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)
      have htend : Tendsto y (𝓝[>] (1 : ℝ)) (𝓝 ((1 / 2) * Real.exp (-(1 / 8 : ℝ)))) := by
        have hcont : Continuous (fun x : ℝ ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2))) := by
          fun_prop
        convert ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).congr' hev.symm using 2
        norm_num
      dsimp [t] at hr
      rw [Int.cast_one] at hr
      have hreq : r = (1 / 2) * Real.exp (-(1 / 8 : ℝ)) := tendsto_nhds_unique hr htend
      have hy1 : y 1 = Real.exp (-(1 / 8 : ℝ)) := by
        dsimp [y]
        rw [ite_eq_left_iff.mpr (by norm_num)]
        norm_num
      have hγ1 : γ 1 = -(1 / 2) := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      dsimp [t]
      rw [Int.cast_one, hreq, hy1, hγ1]
      linarith
    · have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hkgt
      have hev : y =ᶠ[𝓝[>] (t k)] fun x ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2)) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : (k : ℝ) < x)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hk_real.trans hx))
      have htend : Tendsto y (𝓝[>] (t k))
          (𝓝 ((1 / 2) * Real.exp (-(1 / 4) * ((k : ℝ) - 1 / 2)))) := by
        have hcont : Continuous (fun x : ℝ ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2))) := by
          fun_prop
        exact ((hcont.tendsto (k : ℝ)).mono_left nhdsWithin_le_nhds).congr' hev.symm
      have hreq : r = (1 / 2) * Real.exp (-(1 / 4) * ((k : ℝ) - 1 / 2)) :=
        tendsto_nhds_unique hr htend
      have hyk : y (t k) = (1 / 2) * Real.exp (-(1 / 4) * ((k : ℝ) - 1 / 2)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk_real)
      have hγk : γ k = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hkgt)
      rw [hreq, hyk, hγk]
      norm_num
  · intro k _
    dsimp [γ]
    split_ifs <;> norm_num
  · intro v hv hvt
    have hv_ne1 : v ≠ 1 := by simpa [t] using hvt 1
    have hderiv : HasDerivAt y (-(1 / 4) * y v) v := by
      rcases lt_or_gt_of_ne hv_ne1 with hvlt | hvgt
      · have hev : y =ᶠ[𝓝 v] fun x ↦ Real.exp (-(1 / 4) * (x - 1 / 2)) := by
          filter_upwards [Iio_mem_nhds hvlt] with x hx
          exact ite_eq_left_iff.mpr fun h ↦ absurd hx.le h
        have hd : HasDerivAt (fun x ↦ Real.exp (-(1 / 4) * (x - 1 / 2)))
            (-(1 / 4) * Real.exp (-(1 / 4) * (v - 1 / 2))) v := by
          have hlin : HasDerivAt (fun x ↦ -(1 / 4) * (x - 1 / 2)) (-(1 / 4)) v := by
            simpa using ((hasDerivAt_id v).sub_const (1 / 2 : ℝ)).const_mul (-(1 / 4 : ℝ))
          simpa [mul_comm] using hlin.exp
        have hyv : y v = Real.exp (-(1 / 4) * (v - 1 / 2)) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hvlt.le h
        rw [hyv]
        exact hd.congr_of_eventuallyEq hev
      · have hev : y =ᶠ[𝓝 v] fun x ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2)) := by
          filter_upwards [Ioi_mem_nhds hvgt] with x hx
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)
        have hd : HasDerivAt (fun x ↦ (1 / 2) * Real.exp (-(1 / 4) * (x - 1 / 2)))
            (-(1 / 2) * ((1 / 4) * Real.exp (-(1 / 4) * (v - 1 / 2)))) v := by
          have hlin : HasDerivAt (fun x ↦ -(1 / 4) * (x - 1 / 2)) (-(1 / 4)) v := by
            simpa using ((hasDerivAt_id v).sub_const (1 / 2 : ℝ)).const_mul (-(1 / 4 : ℝ))
          have hmul := (by simpa [mul_comm] using hlin.exp :
            HasDerivAt (fun x ↦ Real.exp (-(1 / 4) * (x - 1 / 2)))
              (-(1 / 4) * Real.exp (-(1 / 4) * (v - 1 / 2))) v).const_mul (1 / 2 : ℝ)
          convert hmul using 1
          ring
        have hyv : y v = (1 / 2) * Real.exp (-(1 / 4) * (v - 1 / 2)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hvgt)
        rw [hyv]
        convert hd.congr_of_eventuallyEq hev using 1
        ring
    have htend : Tendsto (fun x ↦ ((slope y v x : ℝ) : EReal)) (𝓝[>] v)
        (𝓝 ((-(1 / 4) * y v : ℝ) : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
        ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
            ⟨univ, isOpen_univ, mem_univ v, fun _ hz ↦ hz.2.ne'⟩)))
    rw [Real.upperRightDini_def, htend.limsup_eq, EReal.coe_le_coe_iff]
    have hbdd : BddAbove (y '' Icc (v - 1 / 2) v) := by
      refine ⟨Real.exp (1 / 8), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : 0 ≤ s := by linarith [hs.1]
      dsimp [y]
      split_ifs
      · exact Real.exp_le_exp.mpr (by linarith)
      · have : Real.exp (-(1 / 4) * (s - 1 / 2)) ≤ Real.exp (1 / 8) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-(1 / 4) * (s - 1 / 2))]
    have hy_le_sup : y v ≤ sSup (y '' Icc (v - 1 / 2) v) :=
      le_csSup hbdd ⟨v, ⟨by linarith, le_rfl⟩, rfl⟩
    calc -(1 / 4) * y v = -(11 / 32) * y v + (3 / 32) * y v := by ring
      _ ≤ -(11 / 32) * y v + (3 / 32) * sSup (y '' Icc (v - 1 / 2) v) := by gcongr
  · intro k _
    dsimp [t]
    push_cast
    linarith
  · have hexp_quarter : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
      by_contra hge
      push Not at hge
      have hsq : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) = Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      have h1 : (3 / 2 : ℝ) * (3 / 2) ≤ (3 / 2) * Real.exp (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hge (by norm_num)
      have h2 : (3 / 2 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hge (Real.exp_nonneg _)
      have h3 : (3 / 2 : ℝ) * (3 / 2) < 2 :=
        (h1.trans (h2.trans_eq hsq)).trans_lt exp_half_lt_two
      exact absurd h3 (by norm_num)
    have hexp_lt : Real.exp ((1 / 32 : ℝ) * (1 / 2 : ℝ)) < 3 / 2 := by
      have hle : Real.exp ((1 / 32 : ℝ) * (1 / 2 : ℝ)) ≤ Real.exp (1 / 4 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      exact lt_of_le_of_lt hle hexp_quarter
    linarith
  · have hsup : sSup (y '' Icc (1 / 2 - 1 / 2 : ℝ) (1 / 2)) = Real.exp (1 / 8) := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨y 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        have hs1 : s ≤ 1 := by linarith [hs.2]
        dsimp [y]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs1 h)]
        exact Real.exp_le_exp.mpr (by linarith [hs.1])
      · have hbdd : BddAbove (y '' Icc (1 / 2 - 1 / 2 : ℝ) (1 / 2)) := by
          refine ⟨Real.exp (1 / 8), ?_⟩
          rintro _ ⟨s, hs, rfl⟩
          dsimp [y]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show s ≤ 1 by linarith [hs.2]) h)]
          exact Real.exp_le_exp.mpr (by linarith [hs.1])
        have hy0 : y 0 = Real.exp (1 / 8) := by
          dsimp [y]
          rw [ite_eq_left_iff.mpr (by norm_num)]
          norm_num
        rw [← hy0]
        exact le_csSup hbdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hfilt : (Finset.Icc (impulseIndex t (1 / 2) - 1) (impulseIndex t 1 + 1)).filter
        (fun k ↦ (1 / 2 : ℝ) < t k ∧ t k ≤ 1) = {1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hk0, hk1⟩
        dsimp [t] at hk0 hk1
        have hk_ge1 : (1 : ℤ) ≤ k := by
          have : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
          omega
        have hk_le1 : k ≤ 1 := by exact_mod_cast hk1
        omega
      · rintro rfl
        have hi1 : impulseIndex t (1 / 2) = 0 := by
          rw [impulseIndex_eq_iff isImpulsiveTimeSeq_intCast]
          dsimp [t]
          norm_num
        have hi2 : impulseIndex t 1 = 0 := by
          have h1eq : (1 : ℝ) = t 1 := by simp [t]
          rw [h1eq, impulseIndex_t_eq isImpulsiveTimeSeq_intCast 1]
          norm_num
        rw [hi1, hi2]
        refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
        · dsimp [t]; norm_num
        · dsimp [t]; norm_num
    rw [hsup, hfilt, Finset.prod_singleton]
    have hy1 : y 1 = Real.exp (-(1 / 8 : ℝ)) := by
      dsimp [y]
      rw [ite_eq_left_iff.mpr (by norm_num)]
      norm_num
    have hγ1 : γ 1 + 1 = 1 / 2 := by norm_num [γ]
    rw [hy1, hγ1, not_le]
    have hexp_quarter : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
      by_contra hge
      push Not at hge
      have hsq : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) = Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      have h1 : (3 / 2 : ℝ) * (3 / 2) ≤ (3 / 2) * Real.exp (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hge (by norm_num)
      have h2 : (3 / 2 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hge (Real.exp_nonneg _)
      have h3 : (3 / 2 : ℝ) * (3 / 2) < 2 :=
        (h1.trans (h2.trans_eq hsq)).trans_lt exp_half_lt_two
      exact absurd h3 (by norm_num)
    have hexp_rhs :
        Real.exp (1 / 8 : ℝ) * (1 / 2) * Real.exp (-(1 / 32) * (1 - 1 / 2 : ℝ)) < 3 / 4 := by
      have h1 : Real.exp (1 / 8 : ℝ) < 3 / 2 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by norm_num)) hexp_quarter
      have h2 : Real.exp (-(1 / 32) * (1 - 1 / 2 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by norm_num)
      have h3 : Real.exp (1 / 8 : ℝ) * (1 / 2) * Real.exp (-(1 / 32) * (1 - 1 / 2 : ℝ)) ≤
          Real.exp (1 / 8 : ℝ) * (1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hhigh : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    linarith

end EndpointSharpness

end ODE
