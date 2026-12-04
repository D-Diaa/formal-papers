/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AlmostPeriodic.Bohr
public import PaperLib.Analysis.AlmostPeriodic.ImpulsiveSequence

/-!
# Piecewise Left-Continuous Almost-Periodic Functions and Sawtooth Lifting

This module develops the space `PLC(ℝ, ℝ)` of piecewise left-continuous functions with jumps along
an impulsive time sequence `t : ℤ → ℝ`, almost-periodic `PLC` functions, completeness under uniform
convergence and Banach fixed-point existence on closed bounded `PLC` subsets, the continuous Bohr
almost-periodic sawtooth lift, the Samoilenko–Perestyuk common almost-period theorems coupling `PLC`
functions, uniform-in-`x` Bohr families, Bohr functions, and almost-periodic sequences, and
concrete positive and negative witnesses.

## Main declarations

* Piecewise left-continuous functions: `ODE.IsPiecewiseLeftCont` (`_def`, `_iff`,
  `.continuousOn_Ioc`, `.exists_rightLim`, `.continuousAt_of_notMem_range`,
  `.continuousWithinAt_Iic`, `.measurable`, `.of_continuous`, `_const`, `.add`, `.sub`, `.neg`,
  `.smul`, `.mul`, `.abs`), `ODE.rightLimAt` (`_def`, `ODE.tendsto_rightLimAt`,
  `ODE.rightLimAt_eq_of_tendsto`, `ODE.rightLimAt_const`, `ODE.rightLimAt_add`,
  `ODE.rightLimAt_sub`, `ODE.rightLimAt_smul`).
* Almost-periodic `PLC` functions: `ODE.IsAlmostPeriodicPLC` (`_def`, `_iff`, `_const`,
  `ODE.IsBohrAlmostPeriodic.isAlmostPeriodicPLC`, `.isBounded_range`, `.bddAbove_range`,
  `.bddBelow_range`, `.jump_bdd`).
* Completeness and fixed point: `ODE.isPiecewiseLeftCont_of_tendstoUniformly`,
  `ODE.tendsto_rightLimAt_of_tendstoUniformly`, `ODE.isAlmostPeriodicPLC_of_tendstoUniformly`,
  `ODE.existsUnique_fixedPoint_of_contracting_isAlmostPeriodicPLC`.
* Sawtooth lifting and common almost periods: `ODE.sawtoothLift` (`_def`,
  `ODE.sawtoothLift_eq_of_Ioc`, `ODE.sawtoothLift_eq_self_of_not_in_ramp`,
  `ODE.sawtoothLift_t_eq`), `ODE.continuous_sawtoothLift`, `ODE.isBohrAlmostPeriodic_sawtoothLift`,
  `ODE.exists_common_almostPeriod_plc_uniform_seq`, `ODE.exists_common_almostPeriod_plc_bohr_seq`.
* Concrete witnesses: `ODE.evenOddStep` (`_def`), `ODE.isAlmostPeriodicPLC_evenOddStep`,
  `ODE.not_continuous_evenOddStep`, `ODE.isPiecewiseLeftCont_indicator_Ioi`,
  `ODE.not_isAlmostPeriodicPLC_indicator_Ioi`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Private Helpers -/

private lemma abs_sub_le_three (a b c d : ℝ) :
    |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  simpa only [Real.norm_eq_abs] using
    (norm_sub_le_norm_sub_add_norm_sub a c d).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub a b c) le_rfl)

private lemma abs_max_ramp_sub_le {δ₀ a b : ℝ} (hδ₀ : 0 < δ₀) :
    |max (0 : ℝ) (1 - a / δ₀) - max (0 : ℝ) (1 - b / δ₀)| ≤ |a - b| / δ₀ := by
  have h1 : |max (0 : ℝ) (1 - a / δ₀) - max (0 : ℝ) (1 - b / δ₀)| ≤
      |(1 - a / δ₀) - (1 - b / δ₀)| := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    exact abs_max_sub_max_le_abs (1 - a / δ₀) (1 - b / δ₀) (0 : ℝ)
  have h2 : (1 - a / δ₀) - (1 - b / δ₀) = -(a - b) / δ₀ := by ring
  rwa [h2, abs_div, abs_neg, abs_of_pos hδ₀] at h1

private lemma sep_of_mem_Ioo_impulse {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) {n : ℤ} {v ε : ℝ}
    (hε : 0 < ε) (hl : t n + ε < v) (hr : v < t (n + 1) - ε) (k : ℤ) : ε < |v - t k| := by
  rcases le_or_gt k n with hkn | hkn
  · have := ht.strictMono.monotone hkn; rw [abs_of_pos (by linarith)]; linarith
  · have : t (n + 1) ≤ t k := ht.strictMono.monotone (by omega)
    rw [abs_of_neg (by linarith)]; linarith

private lemma exists_nearby_sep_impulse {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) {ε : ℝ}
    (hε : 0 < ε) (h4 : 4 * ε ≤ impulseGapInf t) (u : ℝ) :
    ∃ v ∈ Ioc (t (impulseIndex t u)) (t (impulseIndex t u + 1)),
      |u - v| ≤ 2 * ε ∧ ∀ k : ℤ, ε < |v - t k| := by
  set n := impulseIndex t u
  have hu : t n < u ∧ u ≤ t (n + 1) := impulseIndex_spec ht u
  have hgap : impulseGapInf t ≤ t (n + 1) - t n := impulseGapInf_le ht n
  by_cases hl : u ≤ t n + 2 * ε
  · refine ⟨t n + 2 * ε, ⟨by linarith, by linarith⟩,
      by rw [abs_of_nonpos (by linarith)]; linarith [hu.1],
      sep_of_mem_Ioo_impulse ht hε (n := n) (by linarith) (by linarith)⟩
  · by_cases hr : t (n + 1) - 2 * ε ≤ u
    · refine ⟨t (n + 1) - 2 * ε, ⟨by linarith, by linarith⟩,
        by rw [abs_of_nonneg (by linarith)]; linarith [hu.2],
        sep_of_mem_Ioo_impulse ht hε (n := n) (by linarith) (by linarith)⟩
    · exact ⟨u, hu, by rw [sub_self, abs_zero]; positivity,
        sep_of_mem_Ioo_impulse ht hε (n := n) (by linarith) (by linarith)⟩

/-! ### Piecewise Left-Continuous Functions and Right Limits -/

section PiecewiseLeftCont

/-- A function `φ : ℝ → ℝ` is **piecewise left-continuous** along `t : ℤ → ℝ` if it is continuous
on each half-open interval `(t k, t (k + 1)]` and admits a finite right-hand limit at every `t k`.
-/
def IsPiecewiseLeftCont (t : ℤ → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, ContinuousOn φ (Ioc (t k) (t (k + 1))) ∧ ∃ r : ℝ, Tendsto φ (𝓝[>] (t k)) (𝓝 r)

/-- Definitional unfolding of `ODE.IsPiecewiseLeftCont`. -/
theorem isPiecewiseLeftCont_def (t : ℤ → ℝ) (φ : ℝ → ℝ) :
    IsPiecewiseLeftCont t φ =
      (∀ k : ℤ, ContinuousOn φ (Ioc (t k) (t (k + 1))) ∧ ∃ r : ℝ, Tendsto φ (𝓝[>] (t k)) (𝓝 r)) :=
  rfl

/-- Characterization of `ODE.IsPiecewiseLeftCont`. -/
@[grind =] theorem isPiecewiseLeftCont_iff {t : ℤ → ℝ} {φ : ℝ → ℝ} :
    IsPiecewiseLeftCont t φ ↔
      ∀ k : ℤ, ContinuousOn φ (Ioc (t k) (t (k + 1))) ∧ ∃ r : ℝ, Tendsto φ (𝓝[>] (t k)) (𝓝 r) :=
  Iff.rfl

/-- Continuity on the `k`-th half-open interval `(t k, t (k + 1)]`. -/
theorem IsPiecewiseLeftCont.continuousOn_Ioc {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (k : ℤ) : ContinuousOn φ (Ioc (t k) (t (k + 1))) :=
  (hφ k).1

/-- Existence of the right-hand limit at `t k`. -/
theorem IsPiecewiseLeftCont.exists_rightLim {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (k : ℤ) : ∃ r : ℝ, Tendsto φ (𝓝[>] (t k)) (𝓝 r) :=
  (hφ k).2

/-- A piecewise left-continuous function is continuous at every point outside `Set.range t`. -/
theorem IsPiecewiseLeftCont.continuousAt_of_notMem_range {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ) {u : ℝ} (hu : u ∉ range t) :
    ContinuousAt φ u := by
  let n := impulseIndex t u
  have h1 : t n < u := t_impulseIndex_lt ht u
  have h2 : u < t (n + 1) := lt_of_le_of_ne (le_t_impulseIndex_succ ht u) fun h ↦ hu ⟨n + 1, h.symm⟩
  exact (hφ.continuousOn_Ioc n u ⟨h1, h2.le⟩).continuousAt
    (mem_nhds_iff.2 ⟨Ioo (t n) (t (n + 1)), Ioo_subset_Ioc_self, isOpen_Ioo, h1, h2⟩)

/-- A piecewise left-continuous function is left-continuous at every point `u : ℝ`. -/
theorem IsPiecewiseLeftCont.continuousWithinAt_Iic {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ) (u : ℝ) :
    ContinuousWithinAt φ (Iic u) u := by
  let n := impulseIndex t u
  have h1 : t n < u := t_impulseIndex_lt ht u
  have h2 : u ≤ t (n + 1) := le_t_impulseIndex_succ ht u
  exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Ioi_mem_nhds h1))).1
    ((hφ.continuousOn_Ioc n u ⟨h1, h2⟩).mono fun _ hx ↦ ⟨hx.2, hx.1.trans h2⟩)

/-- Right-hand limit `φ(t k⁺)` of `φ` at the impulse time `t k`. -/
noncomputable def rightLimAt (t : ℤ → ℝ) (φ : ℝ → ℝ) (k : ℤ) : ℝ :=
  limUnder (𝓝[>] (t k)) φ

/-- Definitional unfolding of `ODE.rightLimAt`. -/
theorem rightLimAt_def (t : ℤ → ℝ) (φ : ℝ → ℝ) (k : ℤ) :
    rightLimAt t φ k = limUnder (𝓝[>] (t k)) φ := rfl

/-- Convergence of `φ` from the right at `t k` to `ODE.rightLimAt t φ k`. -/
theorem tendsto_rightLimAt {t : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : IsPiecewiseLeftCont t φ) (k : ℤ) :
    Tendsto φ (𝓝[>] (t k)) (𝓝 (rightLimAt t φ k)) :=
  tendsto_nhds_limUnder (hφ.exists_rightLim k)

/-- Identification of `ODE.rightLimAt t φ k` from any right-hand limit witness. -/
theorem rightLimAt_eq_of_tendsto {t : ℤ → ℝ} {φ : ℝ → ℝ} {k : ℤ} {r : ℝ}
    (hr : Tendsto φ (𝓝[>] (t k)) (𝓝 r)) : rightLimAt t φ k = r :=
  hr.limUnder_eq

/-- The right-hand limit of a constant function is that constant. -/
@[simp] theorem rightLimAt_const (t : ℤ → ℝ) (c : ℝ) (k : ℤ) :
    rightLimAt t (fun _ ↦ c) k = c :=
  rightLimAt_eq_of_tendsto tendsto_const_nhds

/-- Additivity of right-hand limits for piecewise left-continuous functions. -/
theorem rightLimAt_add {t : ℤ → ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (hψ : IsPiecewiseLeftCont t ψ) (k : ℤ) :
    rightLimAt t (φ + ψ) k = rightLimAt t φ k + rightLimAt t ψ k :=
  rightLimAt_eq_of_tendsto ((tendsto_rightLimAt hφ k).add (tendsto_rightLimAt hψ k))

/-- Subtractivity of right-hand limits for piecewise left-continuous functions. -/
theorem rightLimAt_sub {t : ℤ → ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (hψ : IsPiecewiseLeftCont t ψ) (k : ℤ) :
    rightLimAt t (φ - ψ) k = rightLimAt t φ k - rightLimAt t ψ k :=
  rightLimAt_eq_of_tendsto ((tendsto_rightLimAt hφ k).sub (tendsto_rightLimAt hψ k))

/-- Scalar homogeneity of right-hand limits for piecewise left-continuous functions. -/
theorem rightLimAt_smul {t : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : IsPiecewiseLeftCont t φ) (c : ℝ) (k : ℤ) :
    rightLimAt t (c • φ) k = c * rightLimAt t φ k :=
  rightLimAt_eq_of_tendsto (tendsto_const_nhds.mul (tendsto_rightLimAt hφ k))

/-- Every piecewise left-continuous function along an impulsive time sequence is Borel measurable.
-/
theorem IsPiecewiseLeftCont.measurable {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ) : Measurable φ := by
  intro A hA
  have hcov : φ ⁻¹' A = ⋃ k : ℤ, (φ ⁻¹' A ∩ Ioc (t k) (t (k + 1))) := by
    ext u; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hu ↦ ⟨impulseIndex t u, hu, t_impulseIndex_lt ht u, le_t_impulseIndex_succ ht u⟩,
      fun ⟨_, hu, _⟩ ↦ hu⟩
  rw [hcov]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hcont : Continuous ((Ioc (t k) (t (k + 1))).domRestrict φ) :=
    continuousOn_iff_continuous_domRestrict.1 (hφ.continuousOn_Ioc k)
  have himg := (MeasurableEmbedding.subtype_coe (measurableSet_Ioc (a := t k) (b := t (k + 1))))
    |>.measurableSet_image.2 (hcont.measurable hA)
  convert himg using 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
    exists_eq_right, domRestrict_apply]
  tauto

/-- Every continuous function on `ℝ` is piecewise left-continuous along any `t`. -/
theorem IsPiecewiseLeftCont.of_continuous {t : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsPiecewiseLeftCont t φ :=
  fun k ↦ ⟨hφ.continuousOn, φ (t k), hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- Constant functions are piecewise left-continuous along any `t`. -/
@[simp] theorem isPiecewiseLeftCont_const (t : ℤ → ℝ) (c : ℝ) :
    IsPiecewiseLeftCont t (fun _ ↦ c) :=
  .of_continuous continuous_const

/-- Pointwise sum preserves piecewise left-continuity. -/
theorem IsPiecewiseLeftCont.add {t : ℤ → ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (hψ : IsPiecewiseLeftCont t ψ) :
    IsPiecewiseLeftCont t (φ + ψ) :=
  fun k ↦ ⟨(hφ k).1.add (hψ k).1, rightLimAt t φ k + rightLimAt t ψ k,
    (tendsto_rightLimAt hφ k).add (tendsto_rightLimAt hψ k)⟩

/-- Pointwise negation preserves piecewise left-continuity. -/
theorem IsPiecewiseLeftCont.neg {t : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : IsPiecewiseLeftCont t φ) :
    IsPiecewiseLeftCont t (-φ) :=
  fun k ↦ ⟨(hφ k).1.neg, -rightLimAt t φ k, (tendsto_rightLimAt hφ k).neg⟩

/-- Pointwise difference preserves piecewise left-continuity. -/
theorem IsPiecewiseLeftCont.sub {t : ℤ → ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (hψ : IsPiecewiseLeftCont t ψ) :
    IsPiecewiseLeftCont t (φ - ψ) :=
  fun k ↦ ⟨(hφ k).1.sub (hψ k).1, rightLimAt t φ k - rightLimAt t ψ k,
    (tendsto_rightLimAt hφ k).sub (tendsto_rightLimAt hψ k)⟩

/-- Scalar multiplication preserves piecewise left-continuity. -/
theorem IsPiecewiseLeftCont.smul {t : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : IsPiecewiseLeftCont t φ) (c : ℝ) :
    IsPiecewiseLeftCont t (c • φ) :=
  fun k ↦ ⟨continuousOn_const.mul (hφ k).1, c * rightLimAt t φ k,
    tendsto_const_nhds.mul (tendsto_rightLimAt hφ k)⟩

/-- Pointwise product preserves piecewise left-continuity. -/
theorem IsPiecewiseLeftCont.mul {t : ℤ → ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsPiecewiseLeftCont t φ) (hψ : IsPiecewiseLeftCont t ψ) :
    IsPiecewiseLeftCont t (φ * ψ) :=
  fun k ↦ ⟨(hφ k).1.mul (hψ k).1, rightLimAt t φ k * rightLimAt t ψ k,
    (tendsto_rightLimAt hφ k).mul (tendsto_rightLimAt hψ k)⟩

/-- Pointwise absolute value preserves piecewise left-continuity. -/
theorem IsPiecewiseLeftCont.abs {t : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : IsPiecewiseLeftCont t φ) :
    IsPiecewiseLeftCont t (fun u ↦ |φ u|) :=
  fun k ↦ ⟨(hφ k).1.abs, |rightLimAt t φ k|, (tendsto_rightLimAt hφ k).abs⟩

end PiecewiseLeftCont

/-! ### Almost-Periodic `PLC` Functions and Boundedness -/

section AlmostPeriodicPLC

/-- A function `φ : ℝ → ℝ` is **almost-periodic in `PLC(ℝ, ℝ)`** along `t : ℤ → ℝ` if it is
piecewise left-continuous, `{t (k + j) - t k}` is uniformly almost periodic, `φ` is uniformly
equicontinuous across the intervals `(t k, t (k + 1)]`, and for every `ε > 0` the `ε`-almost
periods off the `ε`-neighborhoods of `t` are relatively dense in `ℝ`. -/
def IsAlmostPeriodicPLC (t : ℤ → ℝ) (φ : ℝ → ℝ) : Prop :=
  IsPiecewiseLeftCont t φ ∧
    IsUniformlyAlmostPeriodicDiffs t ∧
    (∀ ε > 0, ∃ δ > 0, ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
      |x - y| < δ → |φ x - φ y| < ε) ∧
    (∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ ω ∈ Icc a (a + L),
      ∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε)

/-- Definitional unfolding of `ODE.IsAlmostPeriodicPLC`. -/
theorem isAlmostPeriodicPLC_def (t : ℤ → ℝ) (φ : ℝ → ℝ) :
    IsAlmostPeriodicPLC t φ =
      (IsPiecewiseLeftCont t φ ∧ IsUniformlyAlmostPeriodicDiffs t ∧
        (∀ ε > 0, ∃ δ > 0, ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
          |x - y| < δ → |φ x - φ y| < ε) ∧
        (∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ ω ∈ Icc a (a + L),
          ∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε)) := rfl

/-- Characterization of `ODE.IsAlmostPeriodicPLC`. -/
@[grind =] theorem isAlmostPeriodicPLC_iff {t : ℤ → ℝ} {φ : ℝ → ℝ} :
    IsAlmostPeriodicPLC t φ ↔
      IsPiecewiseLeftCont t φ ∧ IsUniformlyAlmostPeriodicDiffs t ∧
        (∀ ε > 0, ∃ δ > 0, ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
          |x - y| < δ → |φ x - φ y| < ε) ∧
        (∀ ε > 0, ∃ L > 0, ∀ a : ℝ, ∃ ω ∈ Icc a (a + L),
          ∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε) := Iff.rfl

/-- Constant functions are almost-periodic in `PLC(ℝ, ℝ)` whenever `t` has uniformly almost
periodic differences. -/
theorem isAlmostPeriodicPLC_const {t : ℤ → ℝ} (huap : IsUniformlyAlmostPeriodicDiffs t) (c : ℝ) :
    IsAlmostPeriodicPLC t (fun _ ↦ c) :=
  ⟨isPiecewiseLeftCont_const t c, huap,
    fun _ hε ↦ ⟨1, one_pos, fun _ _ _ _ _ _ ↦ by simpa using hε⟩,
    fun _ hε ↦ ⟨1, one_pos, fun a ↦ ⟨a, ⟨le_rfl, by linarith⟩, fun _ _ ↦ by simpa using hε⟩⟩⟩

/-- Every Bohr almost-periodic function `φ : ℝ → ℝ` is almost-periodic in `PLC(ℝ, ℝ)` along any
sequence `t` with uniformly almost periodic differences. -/
theorem IsBohrAlmostPeriodic.isAlmostPeriodicPLC {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (hφ : IsBohrAlmostPeriodic φ) (huap : IsUniformlyAlmostPeriodicDiffs t) :
    IsAlmostPeriodicPLC t φ := by
  obtain ⟨hc, hrel⟩ := isBohrAlmostPeriodic_iff_lt.1 hφ
  have huc := Metric.uniformContinuous_iff.1 hφ.uniformContinuous
  refine ⟨.of_continuous hc, huap, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδf⟩ := huc ε hε
    exact ⟨δ, hδ, fun _ _ _ _ _ hxy ↦ by
      simpa only [Real.dist_eq] using hδf (by simpa only [Real.dist_eq] using hxy)⟩
  · obtain ⟨L, hL, h⟩ := hrel ε hε
    exact ⟨L, hL, fun a ↦ let ⟨ω, hω, hd⟩ := h a; ⟨ω, hω, fun u _ ↦ by
      simpa only [Real.norm_eq_abs] using hd u⟩⟩

private lemma bddOn_Ioc_of_isPiecewiseLeftCont {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ) (k : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ioc (t k) (t (k + 1)), |φ u| ≤ M := by
  have htk : t k < t (k + 1) := ht.strictMono (lt_add_one k)
  obtain ⟨r, hr⟩ := hφ.exists_rightLim k
  obtain ⟨α, hα, hαr⟩ := Metric.tendsto_nhdsWithin_nhds.1 hr 1 one_pos
  let c : ℝ := min (t k + α / 2) (t (k + 1))
  have htc : t k < c := lt_min (by linarith) htk
  have hsub : Icc c (t (k + 1)) ⊆ Ioc (t k) (t (k + 1)) :=
    fun x hx ↦ ⟨lt_of_lt_of_le htc hx.1, hx.2⟩
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1
    ((isCompact_Icc.image_of_continuousOn ((hφ.continuousOn_Ioc k).mono hsub)).isBounded)
  refine ⟨max (|r| + 1) (max M₂ 0), le_trans (le_max_right M₂ 0) (le_max_right _ _), fun u hu ↦ ?_⟩
  by_cases huc : u ≤ c
  · have hdist : dist u (t k) < α := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)]
      linarith [min_le_left (t k + α / 2) (t (k + 1))]
    have h1 : |φ u - r| < 1 := by simpa only [Real.dist_eq] using hαr hu.1 hdist
    have h2 : |φ u| ≤ |r| + 1 := by linarith [abs_sub_abs_le_abs_sub (φ u) r]
    exact h2.trans (le_max_left _ _)
  · have h2 : |φ u| ≤ M₂ := by
      simpa only [Real.norm_eq_abs] using hM₂ (φ u) ⟨u, ⟨le_of_not_ge huc, hu.2⟩, rfl⟩
    exact h2.trans ((le_max_left M₂ 0).trans (le_max_right _ _))

private lemma bddOn_Icc_of_isPiecewiseLeftCont {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc a b, |φ u| ≤ M := by
  classical
  obtain ⟨k₁, hk₁⟩ := (tendsto_atBot_atBot.1 ht.tendsto_atBot) (a - 1)
  obtain ⟨k₂, hk₂⟩ := (tendsto_atTop_atTop.1 ht.tendsto_atTop) b
  have htk₁ : t k₁ < a := lt_of_le_of_lt (hk₁ k₁ le_rfl) (by linarith)
  have htk₂ : b ≤ t k₂ := hk₂ k₂ le_rfl
  choose M _ hMb using fun k ↦ bddOn_Ioc_of_isPiecewiseLeftCont ht hφ k
  let S : Finset ℤ := Finset.Ico k₁ k₂
  let M₀ : ℝ := S.fold max 0 M
  refine ⟨M₀, (Finset.le_fold_max 0).2 (Or.inl le_rfl), fun u hu ↦ ?_⟩
  let k := impulseIndex t u
  have hk_spec := impulseIndex_spec ht u
  have hk1 : k₁ ≤ k := by
    by_contra hlt; push Not at hlt
    linarith [ht.strictMono.monotone (show k + 1 ≤ k₁ by omega), hu.1, hk_spec.2]
  have hk2 : k < k₂ := by
    by_contra hge; push Not at hge
    linarith [ht.strictMono.monotone hge, hu.2, hk_spec.1]
  exact (hMb k u hk_spec).trans
    ((Finset.le_fold_max (M k)).2 (Or.inr ⟨k, Finset.mem_Ico.2 ⟨hk1, hk2⟩, le_rfl⟩))

/-- Every almost-periodic `PLC` function along an impulsive time sequence has bounded range. -/
theorem IsAlmostPeriodicPLC.isBounded_range {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ) :
    Bornology.IsBounded (range φ) := by
  obtain ⟨hplc, _, huc, hap⟩ := isAlmostPeriodicPLC_iff.1 hφ
  obtain ⟨δ, hδ, hδ_uc⟩ := huc 1 one_pos
  let ε₀ : ℝ := min (impulseGapInf t / 4) (δ / 3)
  have hε₀ : 0 < ε₀ := lt_min (by linarith [impulseGapInf_pos ht]) (by positivity)
  have hε₀_η : 4 * ε₀ ≤ impulseGapInf t := by linarith [min_le_left (impulseGapInf t / 4) (δ / 3)]
  have hε₀_δ : 2 * ε₀ < δ := by linarith [min_le_right (impulseGapInf t / 4) (δ / 3)]
  obtain ⟨L, _, hrel⟩ := hap ε₀ hε₀
  obtain ⟨M₀, _, hM₀⟩ := bddOn_Icc_of_isPiecewiseLeftCont ht hplc 0 L
  refine isBounded_iff_forall_norm_le.2 ⟨M₀ + 1 + ε₀, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, hv_Ioc, huv, hv_sep⟩ := exists_nearby_sep_impulse ht hε₀ hε₀_η u
  have hφuv : |φ u - φ v| < 1 :=
    hδ_uc (impulseIndex t u) u (impulseIndex_spec ht u) v hv_Ioc (huv.trans_lt hε₀_δ)
  obtain ⟨ω, hω, hω_ap⟩ := hrel (-v)
  have hφvω : |φ (v + ω) - φ v| < ε₀ := hω_ap v hv_sep
  have hM : |φ (v + ω)| ≤ M₀ := hM₀ (v + ω) ⟨by linarith [hω.1], by linarith [hω.2]⟩
  rw [Real.norm_eq_abs]
  have htri : |φ u| ≤ |φ u - φ v| + |φ v - φ (v + ω)| + |φ (v + ω)| := by
    simpa only [sub_zero] using abs_sub_le_three (φ u) (φ v) (φ (v + ω)) 0
  rw [abs_sub_comm (φ v) (φ (v + ω))] at htri; linarith

/-- Every almost-periodic `PLC` function is bounded above on `ℝ`. -/
theorem IsAlmostPeriodicPLC.bddAbove_range {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ) : BddAbove (range φ) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hφ.isBounded_range ht)
  refine ⟨M, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h := hM (φ u) ⟨u, rfl⟩; rw [Real.norm_eq_abs] at h
  exact (le_abs_self (φ u)).trans h

/-- Every almost-periodic `PLC` function is bounded below on `ℝ`. -/
theorem IsAlmostPeriodicPLC.bddBelow_range {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ) : BddBelow (range φ) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hφ.isBounded_range ht)
  refine ⟨-M, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h := hM (φ u) ⟨u, rfl⟩; rw [Real.norm_eq_abs] at h
  linarith [(abs_le.1 h).1]

/-- The jump sizes `|φ(t k⁺) - φ(t k)|` of an almost-periodic `PLC` function are uniformly bounded.
-/
theorem IsAlmostPeriodicPLC.jump_bdd {t : ℤ → ℝ} {φ : ℝ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ) :
    ∃ M : ℝ, ∀ k : ℤ, |rightLimAt t φ k - φ (t k)| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hφ.isBounded_range ht)
  have hbound : ∀ u : ℝ, |φ u| ≤ M := fun u ↦ by
    simpa only [Real.norm_eq_abs] using hM (φ u) ⟨u, rfl⟩
  refine ⟨2 * M, fun k ↦ ?_⟩
  have hr : |rightLimAt t φ k| ≤ M :=
    le_of_tendsto (tendsto_rightLimAt hφ.1 k).abs (Eventually.of_forall hbound)
  exact (abs_sub _ _).trans (by linarith [hbound (t k)])

end AlmostPeriodicPLC

/-! ### Completeness under Uniform Convergence and Contraction Fixed Point -/

section CompletenessAndFixedPoint

private lemma tendsto_rightLimAt_aux {t : ℤ → ℝ} {φn : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hunif : TendstoUniformly φn φ atTop) (hplc : ∀ n : ℕ, IsPiecewiseLeftCont t (φn n))
    (k : ℤ) :
    ∃ r₀ : ℝ, Tendsto φ (𝓝[>] (t k)) (𝓝 r₀) ∧
      Tendsto (fun n ↦ rightLimAt t (φn n) k) atTop (𝓝 r₀) := by
  have hcauchy : CauchySeq (fun n ↦ rightLimAt t (φn n) k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hunif (ε / 4) (by positivity))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : ∀ u : ℝ, |φn m u - φn n u| ≤ ε / 2 := fun u ↦ by
      have h1 : |φ u - φn m u| < ε / 4 := by simpa only [Real.dist_eq] using hN m hm u
      have h2 : |φ u - φn n u| < ε / 4 := by simpa only [Real.dist_eq] using hN n hn u
      calc |φn m u - φn n u| = |(φ u - φn n u) - (φ u - φn m u)| := by ring_nf
        _ ≤ |φ u - φn n u| + |φ u - φn m u| := abs_sub _ _
        _ ≤ ε / 2 := by linarith
    have hle : |rightLimAt t (φn m) k - rightLimAt t (φn n) k| ≤ ε / 2 :=
      le_of_tendsto ((tendsto_rightLimAt (hplc m) k).sub (tendsto_rightLimAt (hplc n) k)).abs
        (Eventually.of_forall hdiff)
    rw [Real.dist_eq]; linarith
  obtain ⟨r₀, hr₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨r₀, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hr₀⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hr₀ (ε / 3) (by positivity)
  let n := max N₁ N₂
  have h1 : ∀ u : ℝ, |φ u - φn n u| < ε / 3 := fun u ↦ by
    simpa only [Real.dist_eq] using hN₁ n (le_max_left _ _) u
  have h2 : |rightLimAt t (φn n) k - r₀| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₂ n (le_max_right _ _)
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_rightLimAt (hplc n) k) (ε / 3) (by positivity)]
    with u hu
  have h3 : |φn n u - rightLimAt t (φn n) k| < ε / 3 := by simpa only [Real.dist_eq] using hu
  rw [Real.dist_eq]
  exact (abs_sub_le_three (φ u) (φn n u) (rightLimAt t (φn n) k) r₀).trans_lt (by linarith [h1 u])

/-- A uniform limit on `ℝ` of piecewise left-continuous functions is piecewise left-continuous. -/
theorem isPiecewiseLeftCont_of_tendstoUniformly {t : ℤ → ℝ} {φn : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hunif : TendstoUniformly φn φ atTop) (hplc : ∀ n : ℕ, IsPiecewiseLeftCont t (φn n)) :
    IsPiecewiseLeftCont t φ := fun k ↦ by
  refine ⟨(hunif.tendstoUniformlyOn (s := Ioc (t k) (t (k + 1)))).continuousOn
    (Eventually.of_forall fun n ↦ (hplc n).continuousOn_Ioc k).frequently, ?_⟩
  obtain ⟨r₀, hr₀, _⟩ := tendsto_rightLimAt_aux hunif hplc k
  exact ⟨r₀, hr₀⟩

/-- Uniform convergence on `ℝ` of piecewise left-continuous functions preserves right-hand limits.
-/
theorem tendsto_rightLimAt_of_tendstoUniformly {t : ℤ → ℝ} {φn : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hunif : TendstoUniformly φn φ atTop) (hplc : ∀ n : ℕ, IsPiecewiseLeftCont t (φn n))
    (k : ℤ) : Tendsto (fun n ↦ rightLimAt t (φn n) k) atTop (𝓝 (rightLimAt t φ k)) := by
  obtain ⟨r₀, hr₀, hlim⟩ := tendsto_rightLimAt_aux hunif hplc k
  rwa [rightLimAt_eq_of_tendsto hr₀]

/-- A uniform limit on `ℝ` of almost-periodic `PLC` functions is almost-periodic in `PLC(ℝ, ℝ)`. -/
theorem isAlmostPeriodicPLC_of_tendstoUniformly {t : ℤ → ℝ} {φn : ℕ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hunif : TendstoUniformly φn φ atTop) (hap : ∀ n : ℕ, IsAlmostPeriodicPLC t (φn n)) :
    IsAlmostPeriodicPLC t φ := by
  refine ⟨isPiecewiseLeftCont_of_tendstoUniformly hunif fun n ↦ (hap n).1, (hap 0).2.1,
    fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).exists
    obtain ⟨δ, hδ, huc⟩ := (hap n).2.2.1 (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun k x hx y hy hxy ↦ ?_⟩
    have h1 : |φ x - φn n x| < ε / 3 := by simpa only [Real.dist_eq] using hn x
    have h2 : |φn n x - φn n y| < ε / 3 := huc k x hx y hy hxy
    have h3 : |φn n y - φ y| < ε / 3 := by simpa only [Real.dist_eq, abs_sub_comm] using hn y
    exact (abs_sub_le_three (φ x) (φn n x) (φn n y) (φ y)).trans_lt (by linarith)
  · obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif (ε / 3) (by positivity)).exists
    obtain ⟨L, hL, hrel⟩ := (hap n).2.2.2 (ε / 3) (by positivity)
    refine ⟨L, hL, fun a ↦ let ⟨ω, hω, hω_ap⟩ := hrel a; ⟨ω, hω, fun u hsep ↦ ?_⟩⟩
    have h1 : |φ (u + ω) - φn n (u + ω)| < ε / 3 := by simpa only [Real.dist_eq] using hn (u + ω)
    have h2 : |φn n (u + ω) - φn n u| < ε / 3 := hω_ap u fun k ↦ lt_trans (by linarith) (hsep k)
    have h3 : |φn n u - φ u| < ε / 3 := by simpa only [Real.dist_eq, abs_sub_comm] using hn u
    exact (abs_sub_le_three (φ (u + ω)) (φn n (u + ω)) (φn n u) (φ u)).trans_lt (by linarith)

/-- **Banach fixed-point theorem on closed bounded almost-periodic `PLC` subsets.** Any
sup-norm contraction `F` preserving `{φ | IsAlmostPeriodicPLC t φ ∧ ∀ u, M₂ ≤ φ u ∧ φ u ≤ M₁}`
with `M₂ ≤ M₁` admits a unique fixed point in that set. -/
theorem existsUnique_fixedPoint_of_contracting_isAlmostPeriodicPLC
    {t : ℤ → ℝ} (huap : IsUniformlyAlmostPeriodicDiffs t)
    {M₂ M₁ q : ℝ} (hM : M₂ ≤ M₁) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {F : (ℝ → ℝ) → (ℝ → ℝ)}
    (hmaps : ∀ φ : ℝ → ℝ, IsAlmostPeriodicPLC t φ → (∀ u : ℝ, M₂ ≤ φ u ∧ φ u ≤ M₁) →
      IsAlmostPeriodicPLC t (F φ) ∧ ∀ u : ℝ, M₂ ≤ F φ u ∧ F φ u ≤ M₁)
    (hcontr : ∀ φ ψ : ℝ → ℝ, IsAlmostPeriodicPLC t φ → (∀ u : ℝ, M₂ ≤ φ u ∧ φ u ≤ M₁) →
      IsAlmostPeriodicPLC t ψ → (∀ u : ℝ, M₂ ≤ ψ u ∧ ψ u ≤ M₁) →
      ∀ u : ℝ, |F φ u - F ψ u| ≤ q * sSup (range fun s ↦ |φ s - ψ s|)) :
    ∃! φ : ℝ → ℝ, IsAlmostPeriodicPLC t φ ∧ (∀ u : ℝ, M₂ ≤ φ u ∧ φ u ≤ M₁) ∧ F φ = φ := by
  let iter : ℕ → ℝ → ℝ := fun n ↦ F^[n] (fun _ ↦ M₂)
  have hmem : ∀ n : ℕ, IsAlmostPeriodicPLC t (iter n) ∧ ∀ u : ℝ, M₂ ≤ iter n u ∧ iter n u ≤ M₁ := by
    intro n; induction n with
    | zero => exact ⟨isAlmostPeriodicPLC_const huap M₂, fun _ ↦ ⟨le_rfl, hM⟩⟩
    | succ n ih => simpa only [iter, Function.iterate_succ_apply'] using hmaps (iter n) ih.1 ih.2
  have hstep : ∀ n : ℕ, ∀ u : ℝ, |iter (n + 1) u - iter n u| ≤ q ^ n * (M₁ - M₂) := by
    intro n; induction n with
    | zero =>
      intro u; have h1 := (hmem 1).2 u
      simp only [pow_zero, one_mul, iter, Function.iterate_zero, id_eq] at h1 ⊢
      rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.2]
    | succ n ih =>
      intro u
      have hsup : sSup (range fun s ↦ |iter (n + 1) s - iter n s|) ≤ q ^ n * (M₁ - M₂) :=
        csSup_le ⟨|iter (n + 1) 0 - iter n 0|, 0, rfl⟩ (by rintro _ ⟨s, rfl⟩; exact ih s)
      have hle := hcontr (iter (n + 1)) (iter n) (hmem (n + 1)).1 (hmem (n + 1)).2
        (hmem n).1 (hmem n).2 u
      have hF1 : F (iter (n + 1)) u = iter (n + 2) u := by
        simp only [iter, Function.iterate_succ_apply']
      have hF0 : F (iter n) u = iter (n + 1) u := by simp only [iter, Function.iterate_succ_apply']
      rw [hF1, hF0] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left hsup hq0).trans_eq (by rw [pow_succ']; ring))
  have hdiff : ∀ {m n : ℕ}, m ≤ n → ∀ u : ℝ,
      |iter n u - iter m u| ≤ (M₁ - M₂) * q ^ m / (1 - q) := by
    intro m n hmn u
    have hsum : ∀ k : ℕ, |iter (m + k) u - iter m u| ≤
        (M₁ - M₂) * ∑ j ∈ Finset.range k, q ^ (m + j) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have htri : |iter (m + (k + 1)) u - iter m u| ≤
            |iter (m + k) u - iter m u| + |iter (m + k + 1) u - iter (m + k) u| := by
          rw [show m + (k + 1) = m + k + 1 by omega,
            show iter (m + k + 1) u - iter m u =
              (iter (m + k) u - iter m u) + (iter (m + k + 1) u - iter (m + k) u) by ring]
          exact abs_add_le _ _
        linarith [hstep (m + k) u]
    have hk := hsum (n - m); rw [show m + (n - m) = n by omega] at hk
    have hgeom : ∑ j ∈ Finset.range (n - m), q ^ (m + j) ≤ q ^ m / (1 - q) := by
      rw [show ∑ j ∈ Finset.range (n - m), q ^ (m + j) = q ^ m * ∑ j ∈ Finset.range (n - m), q ^ j
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add q m j,
        geom_sum_eq hq1.ne, show (q ^ (n - m) - 1) / (q - 1) = (1 - q ^ (n - m)) / (1 - q) by
          rw [← neg_div_neg_eq]; congr 1 <;> ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq0 (n - m)])
          (pow_nonneg hq0 m)).trans_eq (mul_one _)) (sub_pos.2 hq1).le
    exact hk.trans ((mul_le_mul_of_nonneg_left hgeom (sub_nonneg.2 hM)).trans_eq
      (mul_div_assoc _ _ _).symm)
  have htend_geom : Tendsto (fun m : ℕ ↦ (M₁ - M₂) * q ^ m / (1 - q)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (M₁ - M₂)).div_const (1 - q)
  have hpt_cauchy : ∀ u : ℝ, CauchySeq (fun n ↦ iter n u) := fun u ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htend_geom.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    rcases le_total m n with hle | hle
    · rw [abs_sub_comm]; exact (hdiff hle u).trans_lt (hN m hm)
    · exact (hdiff hle u).trans_lt (hN n hn)
  choose φ hφ_lim using fun u ↦ cauchySeq_tendsto_of_complete (hpt_cauchy u)
  have hunif : TendstoUniformly iter φ atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htend_geom.eventually (gt_mem_nhds (half_pos hε)))
    refine eventually_atTop.2 ⟨N, fun m hm u ↦ ?_⟩
    have hle : |φ u - iter m u| ≤ (M₁ - M₂) * q ^ m / (1 - q) :=
      le_of_tendsto ((hφ_lim u).sub tendsto_const_nhds).abs
        (eventually_atTop.2 ⟨m, fun n hn ↦ hdiff hn u⟩)
    rw [Real.dist_eq]; linarith [hN m hm]
  have hφ_ap : IsAlmostPeriodicPLC t φ :=
    isAlmostPeriodicPLC_of_tendstoUniformly hunif fun n ↦ (hmem n).1
  have hφ_bd : ∀ u : ℝ, M₂ ≤ φ u ∧ φ u ≤ M₁ := fun u ↦
    ⟨ge_of_tendsto (hφ_lim u) (Eventually.of_forall fun n ↦ ((hmem n).2 u).1),
     le_of_tendsto (hφ_lim u) (Eventually.of_forall fun n ↦ ((hmem n).2 u).2)⟩
  have hfix : F φ = φ := by
    funext u; refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (half_pos hε))
    have h1 : |F φ u - iter (N + 1) u| ≤ q * (ε / 2) := by
      have hsup : sSup (range fun s ↦ |φ s - iter N s|) ≤ ε / 2 :=
        csSup_le ⟨|φ 0 - iter N 0|, 0, rfl⟩ (by
          rintro _ ⟨s, rfl⟩
          exact (show |φ s - iter N s| < ε / 2 by simpa only [Real.dist_eq] using hN N le_rfl s).le)
      have hle := hcontr φ (iter N) hφ_ap hφ_bd (hmem N).1 (hmem N).2 u
      have hFN : F (iter N) u = iter (N + 1) u := by simp only [iter, Function.iterate_succ_apply']
      rw [hFN] at hle; exact hle.trans (mul_le_mul_of_nonneg_left hsup hq0)
    have h2 : |iter (N + 1) u - φ u| < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hN (N + 1) (Nat.le_succ N) u
    rw [Real.dist_eq]; nlinarith [abs_sub_le (F φ u) (iter (N + 1) u) (φ u)]
  refine ⟨φ, ⟨hφ_ap, hφ_bd, hfix⟩, fun ψ ⟨hψ_ap, hψ_bd, hψ_fix⟩ ↦ ?_⟩
  let S : ℝ := sSup (range fun s ↦ |ψ s - φ s|)
  have hbdd : BddAbove (range fun s ↦ |ψ s - φ s|) := ⟨M₁ - M₂, by
    rintro _ ⟨s, rfl⟩; rw [abs_le]
    constructor <;> linarith [(hψ_bd s).1, (hψ_bd s).2, (hφ_bd s).1, (hφ_bd s).2]⟩
  have hS_le : S ≤ q * S := csSup_le ⟨|ψ 0 - φ 0|, 0, rfl⟩ (by
    rintro _ ⟨u, rfl⟩; rw [← hψ_fix, ← hfix]; exact hcontr ψ φ hψ_ap hψ_bd hφ_ap hφ_bd u)
  have hS0 : S = 0 :=
    le_antisymm (by nlinarith) ((abs_nonneg (ψ 0 - φ 0)).trans (le_csSup hbdd ⟨0, rfl⟩))
  funext u; exact sub_eq_zero.1 (abs_nonpos_iff.1 (hS0 ▸ le_csSup hbdd ⟨u, rfl⟩))

end CompletenessAndFixedPoint

/-! ### Sawtooth Jump-Removal Lift and Common Almost-Period Theorems -/

section SawtoothAndCommon

/-- **Sawtooth jump-removal lift** of `φ : ℝ → ℝ` with ramp width `δ₀ > 0`: on each half-open
interval `(t n, t (n + 1)]`, subtracts the piecewise-linear jump ramp
`(φ(t n⁺) - φ(t n)) * max 0 (1 - (u - t n) / δ₀)` supported on `(t n, t n + δ₀]`. -/
noncomputable def sawtoothLift (t : ℤ → ℝ) (φ : ℝ → ℝ) (δ₀ : ℝ) (u : ℝ) : ℝ :=
  let n := impulseIndex t u
  φ u - (rightLimAt t φ n - φ (t n)) * max 0 (1 - (u - t n) / δ₀)

/-- Definitional unfolding of `ODE.sawtoothLift`. -/
theorem sawtoothLift_def (t : ℤ → ℝ) (φ : ℝ → ℝ) (δ₀ u : ℝ) :
    sawtoothLift t φ δ₀ u =
      φ u - (rightLimAt t φ (impulseIndex t u) - φ (t (impulseIndex t u))) *
        max 0 (1 - (u - t (impulseIndex t u)) / δ₀) := rfl

/-- Explicit formula for `ODE.sawtoothLift` on `(t n, t (n + 1)]`. -/
theorem sawtoothLift_eq_of_Ioc {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (φ : ℝ → ℝ) (δ₀ : ℝ)
    {n : ℤ} {u : ℝ} (hu : u ∈ Ioc (t n) (t (n + 1))) :
    sawtoothLift t φ δ₀ u = φ u - (rightLimAt t φ n - φ (t n)) * max 0 (1 - (u - t n) / δ₀) := by
  rw [sawtoothLift_def, impulseIndex_of_Ioc ht hu]

/-- Outside the ramp supports `(t k, t k + δ₀]`, `ODE.sawtoothLift` agrees with `φ`. -/
theorem sawtoothLift_eq_self_of_not_in_ramp {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (φ : ℝ → ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {u : ℝ} (hu : ∀ k : ℤ, u ∉ Ioc (t k) (t k + δ₀)) :
    sawtoothLift t φ δ₀ u = φ u := by
  let n := impulseIndex t u
  have h2 : t n + δ₀ < u := lt_of_not_ge fun hle ↦ hu n ⟨t_impulseIndex_lt ht u, hle⟩
  have hmax : max 0 (1 - (u - t n) / δ₀) = 0 :=
    max_eq_left (by linarith [(one_lt_div hδ₀).2 (show δ₀ < u - t n by linarith)])
  rw [sawtoothLift_def, hmax, mul_zero, sub_zero]

/-- At every impulse time `t k`, `ODE.sawtoothLift t φ δ₀ (t k) = φ (t k)` when
`0 < δ₀ < impulseGapInf t / 2`. -/
theorem sawtoothLift_t_eq {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (φ : ℝ → ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < impulseGapInf t / 2) (k : ℤ) :
    sawtoothLift t φ δ₀ (t k) = φ (t k) := by
  refine sawtoothLift_eq_self_of_not_in_ramp ht φ hδ₀ fun m hm ↦ ?_
  have hmk : m < k := ht.strictMono.lt_iff_lt.1 hm.1
  have h1 := mul_impulseGapInf_le_sub ht (k := m) (n := k) (le_of_lt hmk)
  have h2 : (1 : ℝ) ≤ (k : ℝ) - m := by exact_mod_cast (show (1 : ℤ) ≤ k - m by omega)
  nlinarith [impulseGapInf_pos ht, hm.2]

private lemma abs_sawtoothLift_sub_self_le {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t) (φ : ℝ → ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (u : ℝ) :
    |sawtoothLift t φ δ₀ u - φ u| ≤
      |rightLimAt t φ (impulseIndex t u) - φ (t (impulseIndex t u))| := by
  rw [sawtoothLift_def, sub_sub_cancel_left, abs_neg, abs_mul]
  have hr : |max (0 : ℝ) (1 - (u - t (impulseIndex t u)) / δ₀)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by
      linarith [div_nonneg (sub_pos.2 (t_impulseIndex_lt ht u)).le hδ₀.le])
  exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans_eq (mul_one _)

/-- The sawtooth lift of any piecewise left-continuous function with ramp width
`0 < δ₀ < impulseGapInf t / 2` is continuous on `ℝ`. -/
theorem continuous_sawtoothLift {t : ℤ → ℝ} {φ : ℝ → ℝ} {δ₀ : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ)
    (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < impulseGapInf t / 2) :
    Continuous (sawtoothLift t φ δ₀) := by
  rw [continuous_iff_continuousAt]; intro u
  by_cases hu : u ∈ range t
  · obtain ⟨k, rfl⟩ := hu
    have hleft : Tendsto (sawtoothLift t φ δ₀) (𝓝[≤] (t k)) (𝓝 (sawtoothLift t φ δ₀ (t k))) := by
      rw [sawtoothLift_t_eq ht φ hδ₀ hδ₀_lt k]
      have hgap : impulseGapInf t ≤ t k - t (k - 1) := by
        simpa only [sub_add_cancel] using impulseGapInf_le ht (k - 1)
      refine (hφ.continuousWithinAt_Iic ht (t k)).tendsto.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show t (k - 1) + δ₀ < t k by linarith)),
        self_mem_nhdsWithin] with v hv1 hv2
      have hv1' : t (k - 1) + δ₀ < v := hv1; have hv2' : v ≤ t k := hv2
      have hIoc : v ∈ Ioc (t (k - 1)) (t (k - 1 + 1)) := by
        rw [sub_add_cancel]; exact ⟨by linarith, hv2'⟩
      rw [sawtoothLift_eq_of_Ioc ht φ δ₀ hIoc, max_eq_left (by
        have : 1 < (v - t (k - 1)) / δ₀ := (one_lt_div hδ₀).2 (by linarith); linarith),
        mul_zero, sub_zero]
    have hright : Tendsto (sawtoothLift t φ δ₀) (𝓝[>] (t k)) (𝓝 (sawtoothLift t φ δ₀ (t k))) := by
      rw [sawtoothLift_t_eq ht φ hδ₀ hδ₀_lt k]
      have hcont_ramp : Tendsto (fun v : ℝ ↦ max 0 (1 - (v - t k) / δ₀)) (𝓝[>] (t k)) (𝓝 1) := by
        have hc : Continuous (fun v : ℝ ↦ max (0 : ℝ) (1 - (v - t k) / δ₀)) :=
          continuous_const.max
            (continuous_const.sub ((continuous_id.sub continuous_const).div_const δ₀))
        have hct : Tendsto (fun v : ℝ ↦ max (0 : ℝ) (1 - (v - t k) / δ₀)) (𝓝[>] (t k))
            (𝓝 (max (0 : ℝ) (1 - (t k - t k) / δ₀))) :=
          (hc.continuousAt (x := t k)).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [sub_self, zero_div, sub_zero, max_eq_right zero_le_one] using hct
      have hlim : Tendsto (fun v : ℝ ↦ φ v - (rightLimAt t φ k - φ (t k)) *
          max 0 (1 - (v - t k) / δ₀)) (𝓝[>] (t k)) (𝓝 (φ (t k))) := by
        simpa only [mul_one, sub_sub_cancel] using (tendsto_rightLimAt hφ k).sub
          ((tendsto_const_nhds (x := rightLimAt t φ k - φ (t k))).mul hcont_ramp)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (ht.strictMono (lt_add_one k)))] with v hv1 hv2
      exact (sawtoothLift_eq_of_Ioc ht φ δ₀ ⟨hv1, hv2.le⟩).symm
    rw [ContinuousAt, show 𝓝 (t k) = 𝓝[≤] (t k) ⊔ 𝓝[>] (t k) by
      rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]]
    exact hleft.sup hright
  · let n := impulseIndex t u
    have h1 : t n < u := t_impulseIndex_lt ht u
    have h2 : u < t (n + 1) :=
      lt_of_le_of_ne (le_t_impulseIndex_succ ht u) fun h ↦ hu ⟨n + 1, h.symm⟩
    have hc_ramp : ContinuousAt (fun v : ℝ ↦ φ v - (rightLimAt t φ n - φ (t n)) *
        max 0 (1 - (v - t n) / δ₀)) u :=
      (hφ.continuousAt_of_notMem_range ht hu).sub (continuousAt_const.mul
        (continuous_const.max (continuous_const.sub
          ((continuous_id.sub continuous_const).div_const δ₀))).continuousAt)
    refine hc_ramp.congr ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨h1, h2⟩] with v hv
    exact (sawtoothLift_eq_of_Ioc ht φ δ₀ ⟨hv.1, hv.2.le⟩).symm

private lemma uniformContinuous_sawtoothLift {t : ℤ → ℝ} {φ : ℝ → ℝ} {δ₀ : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ)
    (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < impulseGapInf t / 2) :
    UniformContinuous (sawtoothLift t φ δ₀) := by
  obtain ⟨M_J, hMJ⟩ := hφ.jump_bdd ht
  have hMJ_nn : 0 ≤ M_J := (abs_nonneg _).trans (hMJ 0)
  have hcont_ψ := continuous_sawtoothLift ht hφ.1 hδ₀ hδ₀_lt
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := hφ.2.2.1 (ε / 6) (by positivity)
  let δ₂ : ℝ := ε * δ₀ / (6 * (M_J + 1))
  let δ : ℝ := min (min δ₁ δ₂) (impulseGapInf t / 2)
  have hδ : 0 < δ :=
    lt_min (lt_min hδ₁ (div_pos (mul_pos hε hδ₀) (by positivity))) (half_pos (impulseGapInf_pos ht))
  have hpiece : ∀ k : ℤ, ∀ x ∈ Icc (t k) (t (k + 1)), ∀ y ∈ Icc (t k) (t (k + 1)),
      |x - y| < δ → |sawtoothLift t φ δ₀ x - sawtoothLift t φ δ₀ y| ≤ ε / 3 := by
    intro k x hx y hy hxy
    have hIoc : ∀ a ∈ Ioc (t k) (t (k + 1)), ∀ b ∈ Ioc (t k) (t (k + 1)),
        |a - b| < δ → |sawtoothLift t φ δ₀ a - sawtoothLift t φ δ₀ b| < ε / 3 := by
      intro a ha b hb hab
      rw [sawtoothLift_eq_of_Ioc ht φ δ₀ ha, sawtoothLift_eq_of_Ioc ht φ δ₀ hb]
      have h1 : |φ a - φ b| < ε / 6 :=
        hδ₁_uc k a ha b hb (hab.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hramp : |max (0 : ℝ) (1 - (a - t k) / δ₀) - max (0 : ℝ) (1 - (b - t k) / δ₀)| ≤
          |a - b| / δ₀ := by
        simpa only [sub_sub_sub_cancel_right] using
          abs_max_ramp_sub_le (a := a - t k) (b := b - t k) hδ₀
      have h2 : |rightLimAt t φ k - φ (t k)| *
          |max (0 : ℝ) (1 - (a - t k) / δ₀) - max (0 : ℝ) (1 - (b - t k) / δ₀)| < ε / 6 := by
        have hab2 : |a - b| < δ₂ := hab.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        calc |rightLimAt t φ k - φ (t k)| *
              |max (0 : ℝ) (1 - (a - t k) / δ₀) - max (0 : ℝ) (1 - (b - t k) / δ₀)|
            ≤ (M_J + 1) * (|a - b| / δ₀) := (mul_le_mul (hMJ k) hramp (abs_nonneg _) hMJ_nn).trans
              (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (abs_nonneg _) hδ₀.le))
          _ < (M_J + 1) * (δ₂ / δ₀) :=
              mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hab2 hδ₀) (by positivity)
          _ = ε / 6 := by dsimp only [δ₂]; field_simp
      rw [show (φ a - (rightLimAt t φ k - φ (t k)) * max 0 (1 - (a - t k) / δ₀)) -
          (φ b - (rightLimAt t φ k - φ (t k)) * max 0 (1 - (b - t k) / δ₀)) =
          (φ a - φ b) - (rightLimAt t φ k - φ (t k)) *
            (max 0 (1 - (a - t k) / δ₀) - max 0 (1 - (b - t k) / δ₀)) by ring]
      exact ((abs_sub _ _).trans (by rw [abs_mul])).trans_lt (by linarith)
    have hIoc_left : ∀ b ∈ Ioc (t k) (t (k + 1)), b - t k < δ →
        |sawtoothLift t φ δ₀ (t k) - sawtoothLift t φ δ₀ b| ≤ ε / 3 := by
      intro b hb hbt
      have hlim : Tendsto (fun a ↦ |sawtoothLift t φ δ₀ a - sawtoothLift t φ δ₀ b|)
          (𝓝[>] (t k)) (𝓝 |sawtoothLift t φ δ₀ (t k) - sawtoothLift t φ δ₀ b|) :=
        ((hcont_ψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).abs
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb.1)] with a ha1 ha2
      have ha1' : t k < a := ha1; have ha2' : a < b := ha2
      exact (hIoc a ⟨ha1', ha2'.le.trans hb.2⟩ b hb
        (by rw [abs_of_neg (sub_neg.2 ha2')]; linarith)).le
    rcases eq_or_lt_of_le hx.1 with rfl | hxt <;> rcases eq_or_lt_of_le hy.1 with rfl | hyt
    · simp only [sub_self, abs_zero]; positivity
    · exact hIoc_left y ⟨hyt, hy.2⟩ (by rw [abs_of_neg (sub_neg.2 hyt)] at hxy; linarith)
    · rw [abs_sub_comm]
      exact hIoc_left x ⟨hxt, hx.2⟩ (by rw [abs_of_pos (sub_pos.2 hxt)] at hxy; linarith)
    · exact (hIoc x ⟨hxt, hx.2⟩ y ⟨hyt, hy.2⟩ hxy).le
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩; rw [Real.dist_eq] at hxy ⊢
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm]; exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  set kx := impulseIndex t x; set ky := impulseIndex t y
  have hkx : t kx < x ∧ x ≤ t (kx + 1) := impulseIndex_spec ht x
  have hky : t ky < y ∧ y ≤ t (ky + 1) := impulseIndex_spec ht y
  have hk_step : ky ≤ kx + 1 := by
    by_contra hgt; push Not at hgt
    have h1 := mul_impulseGapInf_le_sub ht (k := kx + 1) (n := ky) (by omega)
    have hcast : (1 : ℝ) ≤ (ky : ℝ) - ((kx + 1 : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ ky - (kx + 1) by omega)
    have hxy_lt : y - x < impulseGapInf t / 2 := by
      have : |x - y| = y - x := by rw [abs_of_nonpos (by linarith)]; ring
      linarith [min_le_right (min δ₁ δ₂) (impulseGapInf t / 2)]
    nlinarith [hkx.2, hky.1, impulseGapInf_pos ht]
  have hk_le : kx ≤ ky := impulseIndex_mono ht hle
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · rw [← hkeq] at hky; linarith [hpiece kx x ⟨hkx.1.le, hkx.2⟩ y ⟨hky.1.le, hky.2⟩ hxy]
  · have hkeq : ky = kx + 1 := by omega
    rw [hkeq] at hky
    have hxy' : y - x < δ := by rw [abs_of_nonpos (by linarith)] at hxy; linarith
    have h1 := hpiece kx x ⟨hkx.1.le, hkx.2⟩ (t (kx + 1))
      ⟨(ht.strictMono (lt_add_one kx)).le, le_rfl⟩
      (by rw [abs_of_nonpos (by linarith [hkx.2])]; linarith [hky.1])
    have h2 := hpiece (kx + 1) (t (kx + 1)) ⟨le_rfl, (ht.strictMono (lt_add_one (kx + 1))).le⟩
      y ⟨hky.1.le, hky.2⟩ (by rw [abs_of_nonpos (by linarith [hky.1])]; linarith [hkx.2])
    exact (abs_sub_le _ (sawtoothLift t φ δ₀ (t (kx + 1))) _).trans_lt (by linarith)

private lemma side_approx_of_uc {t : ℤ → ℝ} {φ : ℝ → ℝ} {η₁ r_uc : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ)
    (hφ_uc : ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
      |x - y| < r_uc → |φ x - φ y| < η₁) (m : ℤ) :
    (∀ {a : ℝ}, t m - r_uc < a → a < t m → t (m - 1) < a → |φ a - φ (t m)| < η₁) ∧
      (∀ {b : ℝ}, t m < b → b < t m + r_uc → b ≤ t (m + 1) → |φ b - rightLimAt t φ m| ≤ η₁) := by
  refine ⟨fun {a} ha1 ha2 ha3 ↦ ?_, fun {b} hb1 hb2 hb3 ↦ ?_⟩
  · have hI1 : a ∈ Ioc (t (m - 1)) (t (m - 1 + 1)) := by rw [sub_add_cancel]; exact ⟨ha3, ha2.le⟩
    have hI2 : t m ∈ Ioc (t (m - 1)) (t (m - 1 + 1)) := by
      rw [sub_add_cancel]; exact ⟨ht.strictMono (by omega), le_rfl⟩
    exact hφ_uc (m - 1) a hI1 (t m) hI2 (by rw [abs_of_neg (sub_neg.2 ha2)]; linarith)
  · have hlim : Tendsto (fun y ↦ |φ b - φ y|) (𝓝[>] (t m)) (𝓝 |φ b - rightLimAt t φ m|) :=
      (tendsto_const_nhds.sub (tendsto_rightLimAt hφ m)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb1)] with y hy1 hy2
    have hy1' : t m < y := hy1; have hy2' : y < b := hy2
    exact (hφ_uc m b ⟨hb1, hb3⟩ y ⟨hy1', hy2'.le.trans hb3⟩
      (by rw [abs_of_pos (sub_pos.2 hy2')]; linarith)).le

private lemma jump_close_of_shift {t : ℤ → ℝ} {φ : ℝ → ℝ} {ε_p η₁ r_uc ω : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ)
    (hφ_uc : ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
      |x - y| < r_uc → |φ x - φ y| < η₁)
    (hε_p : 0 < ε_p) (h8r : 8 * ε_p < r_uc) (h16g : 16 * ε_p < impulseGapInf t)
    (hω : ∀ u : ℝ, (∀ k : ℤ, ε_p < |u - t k|) → |φ (u + ω) - φ u| < ε_p)
    {k j : ℤ} (hkj : |t k + ω - t j| ≤ 3 * ε_p) :
    |(rightLimAt t φ j - φ (t j)) - (rightLimAt t φ k - φ (t k))| ≤ 4 * η₁ + 2 * ε_p := by
  obtain ⟨hk_l, hk_r⟩ := side_approx_of_uc ht hφ hφ_uc k
  obtain ⟨hj_l, hj_r⟩ := side_approx_of_uc ht hφ hφ_uc j
  let x₁ : ℝ := t k - 4 * ε_p; let x₂ : ℝ := t k + 4 * ε_p
  have hgk_l : impulseGapInf t ≤ t k - t (k - 1) := by
    simpa only [sub_add_cancel] using impulseGapInf_le ht (k - 1)
  have hgk_r := impulseGapInf_le ht k; have hgj_r := impulseGapInf_le ht j
  have hgj_l : impulseGapInf t ≤ t j - t (j - 1) := by
    simpa only [sub_add_cancel] using impulseGapInf_le ht (j - 1)
  obtain ⟨hl, hr⟩ := abs_le.1 hkj
  have hx₁_k := hk_l (a := x₁) (by linarith) (by linarith) (by linarith)
  have hx₂_k := hk_r (b := x₂) (by linarith) (by linarith) (by linarith)
  have hx₁_j := hj_l (a := x₁ + ω) (by linarith) (by linarith) (by linarith)
  have hx₂_j := hj_r (b := x₂ + ω) (by linarith) (by linarith) (by linarith)
  have hω₁ : |φ (x₁ + ω) - φ x₁| < ε_p := hω x₁ (by
    refine sep_of_mem_Ioo_impulse ht hε_p (n := k - 1) (by linarith) ?_
    rw [sub_add_cancel]; linarith)
  have hω₂ : |φ (x₂ + ω) - φ x₂| < ε_p := hω x₂
    (sep_of_mem_Ioo_impulse ht hε_p (n := k) (by linarith) (by linarith))
  have hL : |φ (t j) - φ (t k)| ≤ 2 * η₁ + ε_p := by
    have htri := abs_sub_le_three (φ (t j)) (φ (x₁ + ω)) (φ x₁) (φ (t k))
    rw [abs_sub_comm (φ (t j)) (φ (x₁ + ω))] at htri; linarith
  have hR : |rightLimAt t φ j - rightLimAt t φ k| ≤ 2 * η₁ + ε_p := by
    have htri := abs_sub_le_three (rightLimAt t φ j) (φ (x₂ + ω)) (φ x₂) (rightLimAt t φ k)
    rw [abs_sub_comm (rightLimAt t φ j) (φ (x₂ + ω))] at htri; linarith
  rw [show (rightLimAt t φ j - φ (t j)) - (rightLimAt t φ k - φ (t k)) =
    (rightLimAt t φ j - rightLimAt t φ k) - (φ (t j) - φ (t k)) by ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma exists_shift_jump_match_fwd {t : ℤ → ℝ} {φ : ℝ → ℝ} {ε_p η₁ r_uc ω : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ)
    (hφ_uc : ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
      |x - y| < r_uc → |φ x - φ y| < η₁)
    (hε_p : 0 < ε_p) (hε_η : ε_p < η₁) (h8r : 8 * ε_p < r_uc) (h16g : 16 * ε_p < impulseGapInf t)
    (hω : ∀ u : ℝ, (∀ k : ℤ, ε_p < |u - t k|) → |φ (u + ω) - φ u| < ε_p)
    (k : ℤ) (hbig : 5 * η₁ < |rightLimAt t φ k - φ (t k)|) :
    ∃ j : ℤ, |t k + ω - t j| ≤ 2 * ε_p := by
  obtain ⟨hk_l, hk_r⟩ := side_approx_of_uc ht hφ hφ_uc k
  let x₁ : ℝ := t k - 2 * ε_p; let x₂ : ℝ := t k + 2 * ε_p
  have hgk_l : impulseGapInf t ≤ t k - t (k - 1) := by
    simpa only [sub_add_cancel] using impulseGapInf_le ht (k - 1)
  have hgk_r := impulseGapInf_le ht k
  have hx₁_k := hk_l (a := x₁) (by linarith) (by linarith) (by linarith)
  have hx₂_k := hk_r (b := x₂) (by linarith) (by linarith) (by linarith)
  have hω₁ : |φ (x₁ + ω) - φ x₁| < ε_p := hω x₁ (by
    refine sep_of_mem_Ioo_impulse ht hε_p (n := k - 1) (by linarith) ?_
    rw [sub_add_cancel]; linarith)
  have hω₂ : |φ (x₂ + ω) - φ x₂| < ε_p := hω x₂
    (sep_of_mem_Ioo_impulse ht hε_p (n := k) (by linarith) (by linarith))
  have hdiff : η₁ < |φ (x₂ + ω) - φ (x₁ + ω)| := by
    have ha := abs_sub_le_three (rightLimAt t φ k) (φ x₂) (φ (x₂ + ω)) (φ (t k))
    have hb := abs_sub_le_three (φ (x₂ + ω)) (φ (x₁ + ω)) (φ x₁) (φ (t k))
    rw [abs_sub_comm (rightLimAt t φ k) (φ x₂), abs_sub_comm (φ x₂) (φ (x₂ + ω))] at ha; linarith
  set j₁ := impulseIndex t (x₁ + ω); set j₂ := impulseIndex t (x₂ + ω)
  have hj₁ : t j₁ < x₁ + ω ∧ x₁ + ω ≤ t (j₁ + 1) := impulseIndex_spec ht (x₁ + ω)
  have hj₂ : t j₂ < x₂ + ω ∧ x₂ + ω ≤ t (j₂ + 1) := impulseIndex_spec ht (x₂ + ω)
  have hne : j₁ ≠ j₂ := fun heq ↦ by
    rw [← heq] at hj₂
    have hd : |(x₂ + ω) - (x₁ + ω)| < r_uc := by
      rw [show (x₂ + ω) - (x₁ + ω) = 4 * ε_p by dsimp only [x₁, x₂]; ring,
        abs_of_pos (by positivity)]; linarith
    linarith [hφ_uc j₁ (x₂ + ω) hj₂ (x₁ + ω) hj₁ hd]
  have hj_lt : j₁ < j₂ :=
    lt_of_le_of_ne (impulseIndex_mono ht (by dsimp only [x₁, x₂]; linarith)) hne
  refine ⟨j₁ + 1, abs_le.2 ⟨?_, by linarith [hj₁.2]⟩⟩
  linarith [ht.strictMono.monotone (show j₁ + 1 ≤ j₂ by omega), hj₂.1]

private lemma exists_shift_jump_match_bwd {t : ℤ → ℝ} {φ : ℝ → ℝ} {ε_p η₁ r_uc ω : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsPiecewiseLeftCont t φ)
    (hφ_uc : ∀ k : ℤ, ∀ x ∈ Ioc (t k) (t (k + 1)), ∀ y ∈ Ioc (t k) (t (k + 1)),
      |x - y| < r_uc → |φ x - φ y| < η₁)
    (hε_p : 0 < ε_p) (hε_η : ε_p < η₁) (h8r : 8 * ε_p < r_uc) (h16g : 16 * ε_p < impulseGapInf t)
    (hω : ∀ u : ℝ, (∀ k : ℤ, ε_p < |u - t k|) → |φ (u + ω) - φ u| < ε_p)
    (j : ℤ) (hbig : 5 * η₁ < |rightLimAt t φ j - φ (t j)|) :
    ∃ k : ℤ, |t k + ω - t j| ≤ 3 * ε_p := by
  by_contra hno; push Not at hno
  let y₁ : ℝ := t j - ω - 2 * ε_p; let y₂ : ℝ := t j - ω + 2 * ε_p
  have h2ε : 0 < 2 * ε_p := by positivity
  have hsep₁ : ∀ m : ℤ, ε_p < |y₁ - t m| := fun m ↦ by
    have htri : |t m + ω - t j| ≤ |y₁ - t m| + 2 * ε_p := by
      rw [show t m + ω - t j = -(y₁ - t m) - 2 * ε_p by dsimp only [y₁]; ring]
      exact (abs_sub _ _).trans (by rw [abs_neg, abs_of_pos h2ε])
    linarith [hno m]
  have hsep₂ : ∀ m : ℤ, ε_p < |y₂ - t m| := fun m ↦ by
    have htri : |t m + ω - t j| ≤ |y₂ - t m| + 2 * ε_p := by
      rw [show t m + ω - t j = -(y₂ - t m) + 2 * ε_p by dsimp only [y₂]; ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos h2ε])
    linarith [hno m]
  have hsame : impulseIndex t y₁ = impulseIndex t y₂ := by
    by_contra hne
    have hlt : impulseIndex t y₁ < impulseIndex t y₂ :=
      lt_of_le_of_ne (impulseIndex_mono ht (by dsimp only [y₁, y₂]; linarith)) hne
    let m := impulseIndex t y₁ + 1
    have h1 := le_t_impulseIndex_succ ht y₁; have h3 := t_impulseIndex_lt ht y₂
    have h2 : t m ≤ t (impulseIndex t y₂) := ht.strictMono.monotone (by omega)
    have habs : |t m + ω - t j| ≤ 2 * ε_p := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [hno m]
  have hy_close : |φ y₂ - φ y₁| < η₁ := by
    have h1 := impulseIndex_spec ht y₁; have h2 := impulseIndex_spec ht y₂; rw [← hsame] at h2
    exact hφ_uc (impulseIndex t y₁) y₂ h2 y₁ h1 (by
      rw [show y₂ - y₁ = 4 * ε_p by dsimp only [y₁, y₂]; ring, abs_of_pos (by positivity)]
      linarith)
  have hω₁ : |φ (t j - 2 * ε_p) - φ y₁| < ε_p := by
    simpa only [show y₁ + ω = t j - 2 * ε_p by dsimp only [y₁]; ring] using hω y₁ hsep₁
  have hω₂ : |φ (t j + 2 * ε_p) - φ y₂| < ε_p := by
    simpa only [show y₂ + ω = t j + 2 * ε_p by dsimp only [y₂]; ring] using hω y₂ hsep₂
  obtain ⟨hj_l, hj_r⟩ := side_approx_of_uc ht hφ hφ_uc j
  have hgj_l : impulseGapInf t ≤ t j - t (j - 1) := by
    simpa only [sub_add_cancel] using impulseGapInf_le ht (j - 1)
  have hgj_r := impulseGapInf_le ht j
  have hjl := hj_l (a := t j - 2 * ε_p) (by linarith) (by linarith) (by linarith)
  have hjr := hj_r (b := t j + 2 * ε_p) (by linarith) (by linarith) (by linarith)
  have ha := abs_sub_le_three (rightLimAt t φ j) (φ (t j + 2 * ε_p)) (φ y₂) (φ (t j))
  have hb := abs_sub_le_three (φ y₂) (φ y₁) (φ (t j - 2 * ε_p)) (φ (t j))
  rw [abs_sub_comm (rightLimAt t φ j) (φ (t j + 2 * ε_p))] at ha
  rw [abs_sub_comm (φ y₁) (φ (t j - 2 * ε_p))] at hb; linarith

/-- **Bohr almost-periodicity of the sawtooth lift.** For any almost-periodic `PLC` function `φ`
along an impulsive time sequence `t` and any ramp width `0 < δ₀ < impulseGapInf t / 2`, the
continuous sawtooth lift `ODE.sawtoothLift t φ δ₀` is Bohr almost-periodic. -/
theorem isBohrAlmostPeriodic_sawtoothLift {t : ℤ → ℝ} {φ : ℝ → ℝ} {δ₀ : ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ)
    (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < impulseGapInf t / 2) :
    IsBohrAlmostPeriodic (sawtoothLift t φ δ₀) := by
  have hcont_ψ := continuous_sawtoothLift ht hφ.1 hδ₀ hδ₀_lt
  have huc_ψ := Metric.uniformContinuous_iff.1 (uniformContinuous_sawtoothLift ht hφ hδ₀ hδ₀_lt)
  obtain ⟨M_J, hMJ⟩ := hφ.jump_bdd ht
  have hMJ_nn : 0 ≤ M_J := (abs_nonneg _).trans (hMJ 0)
  refine isBohrAlmostPeriodic_iff.2 ⟨hcont_ψ, fun ε hε ↦ ?_⟩
  let η₁ : ℝ := ε / 24; have hη₁ : 0 < η₁ := by positivity
  obtain ⟨r_uc, hr_uc, hφ_uc⟩ := hφ.2.2.1 η₁ hη₁
  obtain ⟨r_ψ, hr_ψ, hψ_uc⟩ := huc_ψ (ε / 12) (by positivity)
  let ε_ramp : ℝ := ε * δ₀ / (24 * (M_J + 1))
  have hε_ramp : 0 < ε_ramp := div_pos (mul_pos hε hδ₀) (by positivity)
  let ε_p : ℝ := min (min (min (r_uc / 9) (r_ψ / 12)) (min (ε_ramp / 4) (η₁ / 2)))
    (min (δ₀ / 12) ((impulseGapInf t - 2 * δ₀) / 24))
  have hε_p : 0 < ε_p := by
    have hrem : 0 < impulseGapInf t - 2 * δ₀ := by linarith
    positivity
  have h8r : 8 * ε_p < r_uc := by
    have : ε_p ≤ r_uc / 9 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have h11rψ : 11 * ε_p < r_ψ := by
    have : ε_p ≤ r_ψ / 12 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have h3ramp : 3 * ε_p < ε_ramp := by
    have : ε_p ≤ ε_ramp / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hε_η : ε_p < η₁ := by
    have : ε_p ≤ η₁ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have h12δ₀ : 12 * ε_p ≤ δ₀ := by
    have : ε_p ≤ δ₀ / 12 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h24rem : 24 * ε_p ≤ impulseGapInf t - 2 * δ₀ := by
    have : ε_p ≤ (impulseGapInf t - 2 * δ₀) / 24 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have h16g : 16 * ε_p < impulseGapInf t := by linarith
  have hη₁_eq : 24 * η₁ = ε := by dsimp only [η₁]; ring
  obtain ⟨L, hL, hrel⟩ := hφ.2.2.2 ε_p hε_p
  refine ⟨L, hL, fun a ↦ ?_⟩
  obtain ⟨ω, hω, hω_ap⟩ := hrel a
  refine ⟨ω, hω, fun u ↦ ?_⟩; rw [Real.norm_eq_abs]
  have hmatched : ∀ k j : ℤ, |t k + ω - t j| ≤ 3 * ε_p →
      ∀ v ∈ Icc (t k - 5 * ε_p) (t k + δ₀ + 5 * ε_p),
        |sawtoothLift t φ δ₀ (v + ω) - sawtoothLift t φ δ₀ v| ≤ ε := by
    intro k j hkj v hv
    have hΔ := jump_close_of_shift ht hφ.1 hφ_uc hε_p h8r h16g hω_ap hkj
    obtain ⟨hl, hr⟩ := abs_le.1 hkj
    have hgk_r := impulseGapInf_le ht k; have hgj_r := impulseGapInf_le ht j
    let w : ℝ := max (t k + 5 * ε_p) (min v (t k + δ₀))
    have hvw : |v - w| ≤ 10 * ε_p := by
      dsimp only [w]
      rcases le_or_gt v (t k + 5 * ε_p) with h1 | h1
      · rw [min_eq_left (by linarith), max_eq_left h1, abs_of_nonpos (by linarith)]; linarith [hv.1]
      · rcases le_or_gt v (t k + δ₀) with h2 | h2
        · rw [min_eq_left h2, max_eq_right h1.le, sub_self, abs_zero]; positivity
        · rw [min_eq_right h2.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          linarith [hv.2]
    have hvw_ψ : |sawtoothLift t φ δ₀ v - sawtoothLift t φ δ₀ w| < ε / 12 := by
      simpa only [Real.dist_eq] using hψ_uc (by rw [Real.dist_eq]; linarith)
    have hvw_ωψ : |sawtoothLift t φ δ₀ (v + ω) - sawtoothLift t φ δ₀ (w + ω)| < ε / 12 := by
      simpa only [Real.dist_eq] using
        hψ_uc (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; linarith)
    have hw_lo : t k + 5 * ε_p ≤ w := le_max_left _ _
    have hw_hi : w ≤ t k + δ₀ := max_le (by linarith) (min_le_right _ _)
    have hw_Ioc : w ∈ Ioc (t k) (t (k + 1)) := ⟨by linarith, by linarith⟩
    have hwω_Ioc : w + ω ∈ Ioc (t j) (t (j + 1)) := ⟨by linarith, by linarith⟩
    have hφ_w : |φ (w + ω) - φ w| < ε_p :=
      hω_ap w (sep_of_mem_Ioo_impulse ht hε_p (n := k) (by linarith) (by linarith))
    have hramp_w : |max (0 : ℝ) (1 - (w + ω - t j) / δ₀) - max (0 : ℝ) (1 - (w - t k) / δ₀)| ≤
        3 * ε_p / δ₀ := by
      have h1 := abs_max_ramp_sub_le (a := w + ω - t j) (b := w - t k) hδ₀
      rw [show (w + ω - t j) - (w - t k) = t k + ω - t j by ring] at h1
      exact h1.trans (div_le_div_of_nonneg_right hkj hδ₀.le)
    have hramp_le1 : |max (0 : ℝ) (1 - (w + ω - t j) / δ₀)| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [div_nonneg (show 0 ≤ w + ω - t j by linarith) hδ₀.le])
    have hψ_w : |sawtoothLift t φ δ₀ (w + ω) - sawtoothLift t φ δ₀ w| ≤ ε / 2 := by
      rw [sawtoothLift_eq_of_Ioc ht φ δ₀ hwω_Ioc, sawtoothLift_eq_of_Ioc ht φ δ₀ hw_Ioc]
      set Δj := rightLimAt t φ j - φ (t j); set Δk := rightLimAt t φ k - φ (t k)
      set rj := max (0 : ℝ) (1 - (w + ω - t j) / δ₀); set rk := max (0 : ℝ) (1 - (w - t k) / δ₀)
      rw [show (φ (w + ω) - Δj * rj) - (φ w - Δk * rk) =
        (φ (w + ω) - φ w) - ((Δj - Δk) * rj + Δk * (rj - rk)) by ring]
      have hterm1 : |(Δj - Δk) * rj| ≤ 4 * η₁ + 2 * ε_p := by
        rw [abs_mul]
        exact (mul_le_mul hΔ hramp_le1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hterm2 : |Δk * (rj - rk)| ≤ ε / 24 := by
        rw [abs_mul]
        calc |Δk| * |rj - rk| ≤ (M_J + 1) * (ε_ramp / δ₀) :=
              (mul_le_mul (hMJ k) hramp_w (abs_nonneg _) hMJ_nn).trans (mul_le_mul (by linarith)
                (div_le_div_of_nonneg_right h3ramp.le hδ₀.le) (div_nonneg (by positivity) hδ₀.le)
                (by positivity))
          _ = ε / 24 := by dsimp only [ε_ramp]; field_simp
      exact ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans (by linarith)
    have htri := abs_sub_le_three (sawtoothLift t φ δ₀ (v + ω)) (sawtoothLift t φ δ₀ (w + ω))
      (sawtoothLift t φ δ₀ w) (sawtoothLift t φ δ₀ v)
    rw [abs_sub_comm (sawtoothLift t φ δ₀ w) (sawtoothLift t φ δ₀ v)] at htri; linarith
  by_cases hbig_u : ∃ k : ℤ, 5 * η₁ < |rightLimAt t φ k - φ (t k)| ∧
      u ∈ Icc (t k - 5 * ε_p) (t k + δ₀ + 5 * ε_p)
  · obtain ⟨k, hbig, hu⟩ := hbig_u
    obtain ⟨j, hkj⟩ := exists_shift_jump_match_fwd ht hφ.1 hφ_uc hε_p hε_η h8r h16g hω_ap k hbig
    exact hmatched k j (by linarith) u hu
  · by_cases hbig_uω : ∃ j : ℤ, 5 * η₁ < |rightLimAt t φ j - φ (t j)| ∧
        u + ω ∈ Icc (t j - 2 * ε_p) (t j + δ₀ + 2 * ε_p)
    · obtain ⟨j, hbig_j, huω⟩ := hbig_uω
      obtain ⟨k, hkj⟩ :=
        exists_shift_jump_match_bwd ht hφ.1 hφ_uc hε_p hε_η h8r h16g hω_ap j hbig_j
      obtain ⟨hl, hr⟩ := abs_le.1 hkj
      exact hmatched k j hkj u ⟨by linarith [huω.1], by linarith [huω.2]⟩
    · obtain ⟨v, _, huv, hv_sep⟩ := exists_nearby_sep_impulse ht hε_p (by linarith) u
      rw [abs_sub_comm] at huv
      have hvu_ψ : |sawtoothLift t φ δ₀ v - sawtoothLift t φ δ₀ u| < ε / 12 := by
        simpa only [Real.dist_eq] using hψ_uc (by rw [Real.dist_eq]; linarith)
      have hvu_ωψ : |sawtoothLift t φ δ₀ (v + ω) - sawtoothLift t φ δ₀ (u + ω)| < ε / 12 := by
        simpa only [Real.dist_eq] using
          hψ_uc (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; linarith)
      have hφ_v : |φ (v + ω) - φ v| < ε_p := hω_ap v hv_sep
      have hsmall : ∀ {x y : ℝ} {r : ℝ}, |x - y| ≤ r →
          (¬ ∃ m : ℤ, 5 * η₁ < |rightLimAt t φ m - φ (t m)| ∧
            y ∈ Icc (t m - r) (t m + δ₀ + r)) →
          |sawtoothLift t φ δ₀ x - φ x| ≤ 5 * η₁ := fun {x y r} hxy hno ↦ by
        let kx := impulseIndex t x
        by_cases hin : x ≤ t kx + δ₀
        · obtain ⟨hl, hr⟩ := abs_le.1 hxy
          have hsm : |rightLimAt t φ kx - φ (t kx)| ≤ 5 * η₁ :=
            le_of_not_gt fun hb ↦ hno ⟨kx, hb, by linarith [t_impulseIndex_lt ht x], by linarith⟩
          exact (abs_sawtoothLift_sub_self_le ht φ hδ₀ x).trans hsm
        · rw [sawtoothLift_def, max_eq_left (by
            have : 1 < (x - t kx) / δ₀ := (one_lt_div hδ₀).2 (by linarith); linarith),
            mul_zero, sub_zero, sub_self, abs_zero]; positivity
      have hψ_v : |sawtoothLift t φ δ₀ v - φ v| ≤ 5 * η₁ := hsmall (by linarith) hbig_u
      have hψ_vω : |sawtoothLift t φ δ₀ (v + ω) - φ (v + ω)| ≤ 5 * η₁ :=
        hsmall (by simpa only [add_sub_add_right_eq_sub] using huv) hbig_uω
      have hψ_diff : |sawtoothLift t φ δ₀ (v + ω) - sawtoothLift t φ δ₀ v| ≤ 10 * η₁ + ε_p := by
        have htri := abs_sub_le_three (sawtoothLift t φ δ₀ (v + ω)) (φ (v + ω)) (φ v)
          (sawtoothLift t φ δ₀ v)
        rw [abs_sub_comm (φ v) (sawtoothLift t φ δ₀ v)] at htri; linarith
      have htri := abs_sub_le_three (sawtoothLift t φ δ₀ (u + ω)) (sawtoothLift t φ δ₀ (v + ω))
        (sawtoothLift t φ δ₀ v) (sawtoothLift t φ δ₀ u)
      rw [abs_sub_comm (sawtoothLift t φ δ₀ (u + ω)) (sawtoothLift t φ δ₀ (v + ω))] at htri
      linarith

/-- **Samoilenko–Perestyuk common almost-period theorem** coupling an almost-periodic `PLC`
function `φ`, finitely many uniformly-in-`x` Bohr almost-periodic families `f : Fin m → ℝ → ℝ → ℝ`
on a compact set `M`, finitely many Bohr almost-periodic functions `g : Fin r → ℝ → ℝ`, and two
almost-periodic sequences `γ, δ : ℤ → ℝ` along an impulsive time sequence `t : ℤ → ℝ`. -/
theorem exists_common_almostPeriod_plc_uniform_seq {m r : ℕ} {t : ℤ → ℝ} {φ : ℝ → ℝ}
    {f : Fin m → ℝ → ℝ → ℝ} {M : Set ℝ} {g : Fin r → ℝ → ℝ} {γ δ : ℤ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ)
    (hf : ∀ i : Fin m, IsBohrAlmostPeriodicUniformOn (f i) M) (hM : IsCompact M)
    (hg : ∀ j : Fin r, IsBohrAlmostPeriodic (g j))
    (hγ : IsAlmostPeriodicSeq γ) (hδ : IsAlmostPeriodicSeq δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ε₁ : ℝ) (L : ℝ) (N : ℕ) (Ω : Set ℝ) (P : Set ℤ),
      ε₁ ∈ Ioo 0 ε ∧ 0 < L ∧ 0 < N ∧
      (∀ a : ℝ, ∃ ω ∈ Ω, ω ∈ Icc a (a + L)) ∧
      (∀ a : ℤ, ∃ p ∈ P, p ∈ Icc a (a + N)) ∧
      (∀ ω ∈ Ω, ∃ p ∈ P,
        (∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε) ∧
        (∀ i : Fin m, ∀ u : ℝ, ∀ x ∈ M, |f i (u + ω) x - f i u x| < ε) ∧
        (∀ j : Fin r, ∀ u : ℝ, |g j (u + ω) - g j u| < ε) ∧
        (∀ k : ℤ, |γ (k + p) - γ k| < ε ∧ |δ (k + p) - δ k| < ε ∧
          |(t (k + p) - t k) - ω| < ε₁)) ∧
      (∀ p ∈ P, ∃ ω ∈ Ω,
        (∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε) ∧
        (∀ i : Fin m, ∀ u : ℝ, ∀ x ∈ M, |f i (u + ω) x - f i u x| < ε) ∧
        (∀ j : Fin r, ∀ u : ℝ, |g j (u + ω) - g j u| < ε) ∧
        (∀ k : ℤ, |γ (k + p) - γ k| < ε ∧ |δ (k + p) - δ k| < ε ∧
          |(t (k + p) - t k) - ω| < ε₁)) := by
  obtain ⟨c, hc, _, _, hd_ap_raw⟩ :=
    ht.exists_drift_sub_linear_of_isUniformlyAlmostPeriodicDiffs hφ.2.1
  let d : ℤ → ℝ := fun k ↦ t k - c * (k : ℝ)
  have hd_ap : IsAlmostPeriodicSeq d := isAlmostPeriodicSeq_iff.2 fun ε' hε' ↦ by
    obtain ⟨N', hN', hrel⟩ := hd_ap_raw ε' hε'
    exact ⟨N', hN', fun a ↦ let ⟨q, hq, hbd⟩ := hrel a; ⟨q, hq, fun k ↦ by
      simpa only [Real.norm_eq_abs, d, Int.cast_add] using hbd k⟩⟩
  let δ₀ : ℝ := min (ε / 2) (impulseGapInf t / 4)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hε) (div_pos (impulseGapInf_pos ht) (by norm_num))
  have hδ₀_lt : δ₀ < impulseGapInf t / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [impulseGapInf_pos ht])
  have hδ₀_ε : δ₀ ≤ ε / 2 := min_le_left _ _
  let ε₁ : ℝ := δ₀ / 2
  have hε₁_eq : 2 * ε₁ = δ₀ := by dsimp only [ε₁]; ring
  have hε₁_mem : ε₁ ∈ Ioo 0 ε := ⟨half_pos hδ₀, by linarith⟩
  let ψ : ℝ → ℝ := sawtoothLift t φ δ₀
  let G : ℝ → ℝ × (Fin r → ℝ) := fun u ↦ (ψ u, fun j ↦ g j u)
  let Z : ℤ → ℝ × ℝ × ℝ := fun k ↦ (γ k, δ k, d k)
  obtain ⟨N, hN, hrel⟩ := exists_common_almostPeriod_bohr_seq hc
    ((isBohrAlmostPeriodic_sawtoothLift ht hφ hδ₀ hδ₀_lt).prod (IsBohrAlmostPeriodic.pi hg))
    hf hM (hγ.prod (hδ.prod hd_ap)) hε₁_mem.1
  let P : Set ℤ := {p : ℤ |
    (∀ u : ℝ, ‖G (u + c * p) - G u‖ < ε₁) ∧
    (∀ i : Fin m, ∀ u : ℝ, ∀ x ∈ M, |f i (u + c * p) x - f i u x| < ε₁) ∧
    (∀ k : ℤ, ‖Z (k + p) - Z k‖ < ε₁)}
  let Ω : Set ℝ := (fun p : ℤ ↦ c * (p : ℝ)) '' P
  have hpair : ∀ p ∈ P,
      (∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + c * p) - φ u| < ε) ∧
      (∀ i : Fin m, ∀ u : ℝ, ∀ x ∈ M, |f i (u + c * p) x - f i u x| < ε) ∧
      (∀ j : Fin r, ∀ u : ℝ, |g j (u + c * p) - g j u| < ε) ∧
      (∀ k : ℤ, |γ (k + p) - γ k| < ε ∧ |δ (k + p) - δ k| < ε ∧
        |(t (k + p) - t k) - c * p| < ε₁) := by
    intro p ⟨hpG, hpf, hpZ⟩
    have hψ_p : ∀ u : ℝ, |ψ (u + c * p) - ψ u| < ε₁ := fun u ↦ by
      have h1 : ‖(G (u + c * p) - G u).1‖ < ε₁ :=
        (norm_fst_le (G (u + c * p) - G u)).trans_lt (hpG u)
      simpa only [Prod.fst_sub, Real.norm_eq_abs, G] using h1
    have hg_p : ∀ j : Fin r, ∀ u : ℝ, |g j (u + c * p) - g j u| < ε := fun j u ↦ by
      have h1 := (norm_le_pi_norm ((fun j ↦ g j (u + c * p)) - (fun j ↦ g j u)) j).trans_lt
        ((norm_snd_le (G (u + c * p) - G u)).trans_lt (hpG u))
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using h1.trans hε₁_mem.2
    have hZ_p : ∀ k : ℤ, |γ (k + p) - γ k| < ε ∧ |δ (k + p) - δ k| < ε ∧
        |(t (k + p) - t k) - c * p| < ε₁ := fun k ↦ by
      have hγk : |γ (k + p) - γ k| < ε₁ := by
        have h1 : ‖(Z (k + p) - Z k).1‖ < ε₁ := (norm_fst_le (Z (k + p) - Z k)).trans_lt (hpZ k)
        simpa only [Prod.fst_sub, Real.norm_eq_abs, Z] using h1
      have h23 : ‖(δ (k + p) - δ k, d (k + p) - d k)‖ < ε₁ :=
        (norm_snd_le (Z (k + p) - Z k)).trans_lt (hpZ k)
      have hδk : |δ (k + p) - δ k| < ε₁ := by
        simpa only [Real.norm_eq_abs] using (norm_fst_le _).trans_lt h23
      have hdk : |d (k + p) - d k| < ε₁ := by
        simpa only [Real.norm_eq_abs] using (norm_snd_le _).trans_lt h23
      have hdk_eq : d (k + p) - d k = (t (k + p) - t k) - c * p := by
        dsimp only [d]; push_cast; ring
      exact ⟨hγk.trans hε₁_mem.2, hδk.trans hε₁_mem.2, hdk_eq ▸ hdk⟩
    refine ⟨fun u hsep ↦ ?_, fun i u x hx ↦ (hpf i u x hx).trans hε₁_mem.2, hg_p, hZ_p⟩
    have hnot_u : ∀ k : ℤ, u ∉ Ioc (t k) (t k + δ₀) := fun k hk ↦ by
      have h1 := hsep k; rw [abs_of_pos (sub_pos.2 hk.1)] at h1; linarith [hk.2]
    have hnot_uω : ∀ j : ℤ, u + c * p ∉ Ioc (t j) (t j + δ₀) := fun j hj ↦ by
      have hdiff_j := (hZ_p (j - p)).2.2; rw [show j - p + p = j by omega] at hdiff_j
      obtain ⟨hl, hr⟩ := abs_lt.1 hdiff_j; have hsep_j := hsep (j - p)
      rcases le_or_gt (t (j - p)) u with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hsep_j; linarith [hj.2]
      · rw [abs_of_neg (sub_neg.2 hlt)] at hsep_j; linarith [hj.1]
    have h1 := sawtoothLift_eq_self_of_not_in_ramp ht φ hδ₀ hnot_u
    have h2 := sawtoothLift_eq_self_of_not_in_ramp ht φ hδ₀ hnot_uω
    change ψ u = φ u at h1; change ψ (u + c * p) = φ (u + c * p) at h2
    rw [← h1, ← h2]; exact (hψ_p u).trans hε₁_mem.2
  refine ⟨ε₁, c * ((N : ℝ) + 1), N, Ω, P, hε₁_mem, mul_pos hc (by positivity), hN,
    fun a ↦ ?_, fun a ↦ let ⟨p, hpIcc, hpG, hpf, hpZ⟩ := hrel a; ⟨p, ⟨hpG, hpf, hpZ⟩, hpIcc⟩,
    fun ω ⟨p, hpP, hω_eq⟩ ↦ ⟨p, hpP, hω_eq ▸ hpair p hpP⟩,
    fun p hpP ↦ ⟨c * p, ⟨p, hpP, rfl⟩, hpair p hpP⟩⟩
  let a₀ : ℤ := ⌈a / c⌉
  obtain ⟨p, hpIcc, hpG, hpf, hpZ⟩ := hrel a₀
  refine ⟨c * (p : ℝ), ⟨p, ⟨hpG, hpf, hpZ⟩, rfl⟩, ?_, ?_⟩
  · have h2 : (a₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpIcc.1
    linarith [(div_le_iff₀ hc).1 ((Int.le_ceil (a / c)).trans h2)]
  · have h1 : (a₀ : ℝ) < a / c + 1 := Int.ceil_lt_add_one (a / c)
    have h2 : (p : ℝ) ≤ (a₀ : ℝ) + (N : ℝ) := by exact_mod_cast hpIcc.2
    calc c * (p : ℝ) ≤ c * (a / c + ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = a + c * ((N : ℝ) + 1) := by field_simp

/-- **Samoilenko–Perestyuk common almost-period theorem (Bohr specialization)** coupling an
almost-periodic `PLC` function `φ`, finitely many Bohr almost-periodic functions
`g : Fin r → ℝ → ℝ`, and two almost-periodic sequences `γ, δ : ℤ → ℝ`. -/
theorem exists_common_almostPeriod_plc_bohr_seq {r : ℕ} {t : ℤ → ℝ} {φ : ℝ → ℝ}
    {g : Fin r → ℝ → ℝ} {γ δ : ℤ → ℝ}
    (ht : IsImpulsiveTimeSeq t) (hφ : IsAlmostPeriodicPLC t φ)
    (hg : ∀ j : Fin r, IsBohrAlmostPeriodic (g j))
    (hγ : IsAlmostPeriodicSeq γ) (hδ : IsAlmostPeriodicSeq δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ε₁ : ℝ) (L : ℝ) (N : ℕ) (Ω : Set ℝ) (P : Set ℤ),
      ε₁ ∈ Ioo 0 ε ∧ 0 < L ∧ 0 < N ∧
      (∀ a : ℝ, ∃ ω ∈ Ω, ω ∈ Icc a (a + L)) ∧
      (∀ a : ℤ, ∃ p ∈ P, p ∈ Icc a (a + N)) ∧
      (∀ ω ∈ Ω, ∃ p ∈ P,
        (∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε) ∧
        (∀ j : Fin r, ∀ u : ℝ, |g j (u + ω) - g j u| < ε) ∧
        (∀ k : ℤ, |γ (k + p) - γ k| < ε ∧ |δ (k + p) - δ k| < ε ∧
          |(t (k + p) - t k) - ω| < ε₁)) ∧
      (∀ p ∈ P, ∃ ω ∈ Ω,
        (∀ u : ℝ, (∀ k : ℤ, ε < |u - t k|) → |φ (u + ω) - φ u| < ε) ∧
        (∀ j : Fin r, ∀ u : ℝ, |g j (u + ω) - g j u| < ε) ∧
        (∀ k : ℤ, |γ (k + p) - γ k| < ε ∧ |δ (k + p) - δ k| < ε ∧
          |(t (k + p) - t k) - ω| < ε₁)) := by
  obtain ⟨ε₁, L, N, Ω, P, hε₁, hL, hN, hΩ, hP, hfwd, hbwd⟩ :=
    exists_common_almostPeriod_plc_uniform_seq (m := 0) (f := Fin.elim0) (M := Icc (0 : ℝ) 1)
      ht hφ (fun i ↦ i.elim0) isCompact_Icc hg hγ hδ hε
  exact ⟨ε₁, L, N, Ω, P, hε₁, hL, hN, hΩ, hP,
    fun ω hω ↦ let ⟨p, hp, h1, _, h3, h4⟩ := hfwd ω hω; ⟨p, hp, h1, h3, h4⟩,
    fun p hp ↦ let ⟨ω, hω, h1, _, h3, h4⟩ := hbwd p hp; ⟨ω, hω, h1, h3, h4⟩⟩

end SawtoothAndCommon

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Alternating `2`-periodic piecewise left-continuous step function equal to `1` on
`(2k, 2k + 1]` and `0` on `(2k + 1, 2k + 2]`. -/
noncomputable def evenOddStep (u : ℝ) : ℝ :=
  if Even (impulseIndex (fun k : ℤ ↦ (k : ℝ)) u) then 1 else 0

/-- Definitional unfolding of `ODE.evenOddStep`. -/
theorem evenOddStep_def (u : ℝ) :
    evenOddStep u = if Even (impulseIndex (fun k : ℤ ↦ (k : ℝ)) u) then 1 else 0 := rfl

private lemma evenOddStep_eq_of_Ioc {k : ℤ} {u : ℝ} (hu : u ∈ Ioc (k : ℝ) ((k + 1 : ℤ) : ℝ)) :
    evenOddStep u = if Even k then 1 else 0 := by
  rw [evenOddStep_def, impulseIndex_of_Ioc isImpulsiveTimeSeq_intCast hu]

/-- `ODE.evenOddStep` is genuinely discontinuous (it jumps at `0`). -/
theorem not_continuous_evenOddStep : ¬ Continuous evenOddStep := fun hc ↦ by
  have h0 : evenOddStep 0 = 0 := by
    have hmem : (0 : ℝ) ∈ Ioc ((-1 : ℤ) : ℝ) (((-1 : ℤ) + 1 : ℤ) : ℝ) := by norm_num
    have hodd : ¬ Even (-1 : ℤ) := by decide
    simp [evenOddStep_eq_of_Ioc hmem, hodd]
  have hlim : Tendsto evenOddStep (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hct : Tendsto evenOddStep (𝓝[>] (0 : ℝ)) (𝓝 (evenOddStep 0)) :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at hct
  have hev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), evenOddStep u = 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with u hu1 hu2
    have hmem : u ∈ Ioc ((0 : ℤ) : ℝ) (((0 : ℤ) + 1 : ℤ) : ℝ) := by
      simp only [Int.cast_zero, zero_add, Int.cast_one]; exact ⟨hu1, hu2.le⟩
    simp [evenOddStep_eq_of_Ioc hmem]
  have h1 : Tendsto evenOddStep (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hlim
  norm_num at h01

/-- `ODE.evenOddStep` is a genuinely discontinuous almost-periodic `PLC` function along `t k = k`.
-/
theorem isAlmostPeriodicPLC_evenOddStep :
    IsAlmostPeriodicPLC (fun k : ℤ ↦ (k : ℝ)) evenOddStep := by
  have hplc : IsPiecewiseLeftCont (fun k : ℤ ↦ (k : ℝ)) evenOddStep := fun k ↦ by
    refine ⟨continuousOn_const.congr fun u hu ↦ evenOddStep_eq_of_Ioc hu,
      if Even k then 1 else 0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (k : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith))]
      with u hu1 hu2
    exact (evenOddStep_eq_of_Ioc ⟨hu1, hu2.le⟩).symm
  refine ⟨hplc, isUniformlyAlmostPeriodicDiffs_intCast,
    fun ε hε ↦ ⟨1, one_pos, fun k x hx y hy _ ↦ ?_⟩, fun ε hε ↦ ⟨2, two_pos, fun a ↦ ?_⟩⟩
  · rw [evenOddStep_eq_of_Ioc hx, evenOddStep_eq_of_Ioc hy, sub_self, abs_zero]; exact hε
  · let m : ℤ := ⌈a / 2⌉
    refine ⟨2 * (m : ℝ), ⟨by linarith [(div_le_iff₀ two_pos).1 (Int.le_ceil (a / 2))],
      by linarith [Int.ceil_lt_add_one (a / 2)]⟩, fun u _ ↦ ?_⟩
    set n := impulseIndex (fun k : ℤ ↦ (k : ℝ)) u
    have hn : (n : ℝ) < u ∧ u ≤ ((n + 1 : ℤ) : ℝ) := impulseIndex_spec isImpulsiveTimeSeq_intCast u
    have hshift : u + 2 * (m : ℝ) ∈ Ioc ((n + 2 * m : ℤ) : ℝ) (((n + 2 * m) + 1 : ℤ) : ℝ) := by
      push_cast at hn ⊢; exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
    have hev : Even (n + 2 * m) ↔ Even n := by
      rw [Int.even_add]
      exact ⟨fun h ↦ h.mpr ⟨m, by ring⟩, fun h ↦ ⟨fun _ ↦ ⟨m, by ring⟩, fun _ ↦ h⟩⟩
    rw [evenOddStep_eq_of_Ioc hshift, evenOddStep_eq_of_Ioc hn]
    simp only [hev, sub_self, abs_zero]; exact hε

/-- The indicator `Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ 1)` is piecewise left-continuous along
`t k = k`. -/
theorem isPiecewiseLeftCont_indicator_Ioi :
    IsPiecewiseLeftCont (fun k : ℤ ↦ (k : ℝ)) (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
  intro k
  by_cases hk : 0 ≤ k
  · have heq : ∀ u ∈ Ioc (k : ℝ) ((k + 1 : ℤ) : ℝ),
        Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u = 1 := fun u hu ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact Set.indicator_of_mem (lt_of_le_of_lt hk0 hu.1) _
    refine ⟨continuousOn_const.congr heq, 1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (k : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith))]
      with u hu1 hu2
    exact (heq u ⟨hu1, hu2.le⟩).symm
  · have heq : ∀ u ∈ Ioc (k : ℝ) ((k + 1 : ℤ) : ℝ),
        Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) u = 0 := fun u hu ↦ by
      have h0 : ((k + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
      exact Set.indicator_of_notMem (not_lt.2 (hu.2.trans h0)) _
    refine ⟨continuousOn_const.congr heq, 0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (k : ℝ) < ((k + 1 : ℤ) : ℝ) by push_cast; linarith))]
      with u hu1 hu2
    exact (heq u ⟨hu1, hu2.le⟩).symm

/-- Negative witness: `Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ 1)` is piecewise left-continuous
along `t k = k`, yet is not almost-periodic in `PLC(ℝ, ℝ)`. -/
theorem not_isAlmostPeriodicPLC_indicator_Ioi :
    ¬ IsAlmostPeriodicPLC (fun k : ℤ ↦ (k : ℝ))
      (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))) := fun hap ↦ by
  obtain ⟨_, _, hrel⟩ := hap.2.2.2 (1 / 4) (by norm_num)
  obtain ⟨ω, hω, hω_ap⟩ := hrel 1
  have h1 := hω_ap (-1 / 2) fun k ↦ by
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_neg (by linarith)]; linarith
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_pos (by linarith)]; linarith
  rw [Set.indicator_of_mem (show (0 : ℝ) < -1 / 2 + ω by linarith [hω.1]),
    Set.indicator_of_notMem (show ¬ (0 : ℝ) < (-1 / 2 : ℝ) by norm_num)] at h1
  norm_num at h1

end Witnesses

end ODE
