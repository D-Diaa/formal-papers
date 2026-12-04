/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Essential Lower Semicontinuity and Symmetric Truncations

Essential lower-semicontinuous regularizations `essLiminfOn` relative to subsets
$\Omega \subseteq \mathbb{R}^N$, the predicate `IsEssLowerSemicontinuousOn`, and symmetric
truncations `symmTrunc` (on $\mathbb{R}$) and `symmTruncEReal` (on $[-\infty, +\infty]$) used in
the theory of renormalized $p$-Laplace solutions.

## Main declarations

* `TauCeti.PDE.essLiminfOn`, `TauCeti.PDE.essLiminfOn_def`,
  `TauCeti.PDE.lowerSemicontinuous_essLiminfOn`, `TauCeti.PDE.measurable_essLiminfOn`,
  `TauCeti.PDE.essLiminfOn_congr_ae`, `TauCeti.PDE.essLiminfOn_mono`,
  `TauCeti.PDE.essLiminfOn_nonneg_of_ae`, `TauCeti.PDE.essLiminfOn_const`.
* `TauCeti.PDE.IsEssLowerSemicontinuousOn`, `TauCeti.PDE.isEssLowerSemicontinuousOn_iff`,
  `TauCeti.PDE.isEssLowerSemicontinuousOn_of_continuousOn`,
  `TauCeti.PDE.isEssLowerSemicontinuousOn_const`, `TauCeti.PDE.isEssLowerSemicontinuousOn_zero`,
  `TauCeti.PDE.not_isEssLowerSemicontinuousOn_singleton_indicator`.
* `TauCeti.PDE.symmTrunc`, `TauCeti.PDE.symmTrunc_def`, `TauCeti.PDE.symmTrunc_zero_right`,
  `TauCeti.PDE.symmTrunc_eq_self`, `TauCeti.PDE.symmTrunc_of_le_neg`,
  `TauCeti.PDE.symmTrunc_of_le`, `TauCeti.PDE.symmTrunc_mono`, `TauCeti.PDE.symmTrunc_neg`,
  `TauCeti.PDE.abs_symmTrunc_le`, `TauCeti.PDE.continuous_symmTrunc`.
* `TauCeti.PDE.symmTruncEReal`, `TauCeti.PDE.symmTruncEReal_bot`,
  `TauCeti.PDE.symmTruncEReal_top`, `TauCeti.PDE.symmTruncEReal_coe`,
  `TauCeti.PDE.symmTruncEReal_zero_right`, `TauCeti.PDE.symmTruncEReal_mono`,
  `TauCeti.PDE.symmTruncEReal_neg`, `TauCeti.PDE.abs_symmTruncEReal_le`,
  `TauCeti.PDE.continuous_symmTruncEReal`, `TauCeti.PDE.measurable_symmTruncEReal`,
  `TauCeti.PDE.forall_symmTruncEReal_nat_eq_iff`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TauCeti.PDE

/-! ### Essential Lower Semicontinuity and Symmetric Truncations -/

section EssentialLowerSemicontinuity

variable {N : ℕ}

/-- Essential lower-semicontinuous regularization of $u : \mathbb{R}^N \to [-\infty, +\infty]$
relative to $\Omega \subseteq \mathbb{R}^N$. -/
def essLiminfOn (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal) (x : EuclideanSpace ℝ (Fin N)) : EReal :=
  sSup {a : EReal | ∃ r : ℝ, 0 < r ∧ ∀ᵐ y ∂(volume.restrict (Metric.ball x r ∩ Ω)), a ≤ u y}

/-- Definitional unfolding of `essLiminfOn`. -/
theorem essLiminfOn_def (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal) (x : EuclideanSpace ℝ (Fin N)) :
    essLiminfOn Ω u x = sSup {a : EReal | ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂(volume.restrict (Metric.ball x r ∩ Ω)), a ≤ u y} := by rfl

/-- Lower semicontinuity of `essLiminfOn Ω u` on $\mathbb{R}^N$. -/
theorem lowerSemicontinuous_essLiminfOn (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal) : LowerSemicontinuous (essLiminfOn Ω u) := by
  intro x b hb
  rcases lt_sSup_iff.mp (essLiminfOn_def Ω u x ▸ hb) with ⟨a, ⟨r, hr, ha⟩, hba⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with x' hx'
  have hsub : Metric.ball x' (r / 2) ∩ Ω ⊆ Metric.ball x r ∩ Ω := fun y ⟨hy, hyΩ⟩ ↦ by
    refine ⟨Metric.mem_ball.mpr ?_, hyΩ⟩
    linarith [Metric.mem_ball.mp hx', Metric.mem_ball.mp hy, dist_triangle y x' x]
  exact hba.trans_le (le_sSup ⟨r / 2, half_pos hr, ae_mono (Measure.restrict_mono hsub le_rfl) ha⟩)

/-- Borel measurability of `essLiminfOn Ω u` on $\mathbb{R}^N$. -/
@[fun_prop] theorem measurable_essLiminfOn (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal) : Measurable (essLiminfOn Ω u) :=
  (lowerSemicontinuous_essLiminfOn Ω u).measurable

/-- Predicate asserting that $u$ coincides on $\Omega$ with `essLiminfOn Ω u`. -/
def IsEssLowerSemicontinuousOn (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → EReal) : Prop :=
  ∀ x ∈ Ω, u x = essLiminfOn Ω u x

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {u u₁ u₂ : EuclideanSpace ℝ (Fin N) → EReal}

/-- Pointwise characterization of essential lower semicontinuity on $\Omega$. -/
@[grind =] theorem isEssLowerSemicontinuousOn_iff :
    IsEssLowerSemicontinuousOn Ω u ↔ ∀ x ∈ Ω, u x = essLiminfOn Ω u x := by rfl

/-- Invariance of `essLiminfOn` under $dx|_\Omega$-almost-everywhere equality. -/
theorem essLiminfOn_congr_ae (h : u₁ =ᵐ[volume.restrict Ω] u₂) (x : EuclideanSpace ℝ (Fin N)) :
    essLiminfOn Ω u₁ x = essLiminfOn Ω u₂ x := by
  refine congrArg sSup (Set.ext fun a ↦ exists_congr fun r ↦ and_congr_right fun _ ↦ ?_)
  have hs : u₁ =ᵐ[volume.restrict (Metric.ball x r ∩ Ω)] u₂ :=
    ae_mono (Measure.restrict_mono (s := Metric.ball x r ∩ Ω) inter_subset_right le_rfl) h
  exact ⟨fun ha ↦ (ha.and hs).mono fun _ ⟨hl, he⟩ ↦ he ▸ hl,
    fun ha ↦ (ha.and hs.symm).mono fun _ ⟨hl, he⟩ ↦ he ▸ hl⟩

/-- Pointwise monotonicity of `essLiminfOn` on measurable $\Omega$. -/
theorem essLiminfOn_mono (hΩ : MeasurableSet Ω) (hle : ∀ y ∈ Ω, u₁ y ≤ u₂ y)
    (x : EuclideanSpace ℝ (Fin N)) : essLiminfOn Ω u₁ x ≤ essLiminfOn Ω u₂ x :=
  sSup_le_sSup fun a ⟨r, hr, ha⟩ ↦ ⟨r, hr, by
    filter_upwards [ha, ae_restrict_mem (measurableSet_ball.inter hΩ)] with y hy ⟨_, hyΩ⟩
    exact hy.trans (hle y hyΩ)⟩

/-- Nonnegativity of `essLiminfOn` for $dx|_\Omega$-almost-everywhere nonnegative $u$. -/
theorem essLiminfOn_nonneg_of_ae (hu : ∀ᵐ y ∂(volume.restrict Ω), 0 ≤ u y)
    (x : EuclideanSpace ℝ (Fin N)) : (0 : EReal) ≤ essLiminfOn Ω u x :=
  le_sSup ⟨1, one_pos, ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hu⟩

/-- Every continuous function on an open set $\Omega$ is essentially lower semicontinuous. -/
theorem isEssLowerSemicontinuousOn_of_continuousOn (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) :
    IsEssLowerSemicontinuousOn Ω u := by
  intro x hx
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
    (sSup_le fun a ⟨r, hr, ha⟩ ↦ le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_)
  · rcases Metric.mem_nhds_iff.mp ((hu.isOpen_inter_preimage hΩ isOpen_Ioi).mem_nhds ⟨hx, ha⟩) with
      ⟨r, hr, hball⟩
    refine le_sSup ⟨r, hr, ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter hΩ.measurableSet)] with y ⟨hyr, _⟩
    exact (hball hyr).2.le
  · let U := Metric.ball x r ∩ (Ω ∩ u ⁻¹' Iio b)
    have hUo : IsOpen U := Metric.isOpen_ball.inter (hu.isOpen_inter_preimage hΩ isOpen_Iio)
    have hpos : 0 < volume U := hUo.measure_pos volume ⟨x, Metric.mem_ball_self hr, hx, hb⟩
    have : (ae (volume.restrict U)).NeBot :=
      ae_neBot.mpr fun h0 ↦ hpos.ne' (by simpa using congrArg (· univ) h0)
    rcases ((ae_restrict_mem hUo.measurableSet).and (ae_mono (Measure.restrict_mono
      (show U ⊆ Metric.ball x r ∩ Ω from fun _ hy ↦ ⟨hy.1, hy.2.1⟩) le_rfl) ha)).exists with
      ⟨y, hyU, hay⟩
    exact hay.trans hyU.2.2.le

/-- Every constant function is essentially lower semicontinuous on every open set $\Omega$. -/
theorem isEssLowerSemicontinuousOn_const (hΩ : IsOpen Ω) (c : EReal) :
    IsEssLowerSemicontinuousOn Ω (fun _ ↦ c) :=
  isEssLowerSemicontinuousOn_of_continuousOn hΩ continuousOn_const

/-- Evaluation of `essLiminfOn` on a constant function at any point of an open set $\Omega$. -/
theorem essLiminfOn_const (hΩ : IsOpen Ω) (c : EReal) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) : essLiminfOn Ω (fun _ ↦ c) x = c :=
  (isEssLowerSemicontinuousOn_const hΩ c x hx).symm

/-- The zero function is essentially lower semicontinuous on every open set $\Omega$. -/
theorem isEssLowerSemicontinuousOn_zero (hΩ : IsOpen Ω) : IsEssLowerSemicontinuousOn Ω 0 :=
  isEssLowerSemicontinuousOn_of_continuousOn hΩ continuousOn_const

/-- For $N \ge 1$ and $x_0 \in \Omega$ open, $\mathbf{1}_{\{x_0\}}$ is not essentially l.s.c. -/
theorem not_isEssLowerSemicontinuousOn_singleton_indicator [NeZero N] (hΩ : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω) :
    ¬ IsEssLowerSemicontinuousOn Ω
      (indicator ({x₀} : Set (EuclideanSpace ℝ (Fin N))) fun _ ↦ (1 : EReal)) := by
  intro h
  have hae : (indicator ({x₀} : Set (EuclideanSpace ℝ (Fin N))) fun _ ↦ (1 : EReal)) =ᵐ[
      volume.restrict Ω] (0 : EuclideanSpace ℝ (Fin N) → EReal) := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hΩ.measurableSet]
    exact measure_mono_null (fun y ⟨hy, _⟩ ↦ by_contra fun hyx ↦ hy (indicator_of_notMem hyx _))
      (measure_singleton x₀)
  have heq := (h x₀ hx₀).trans ((essLiminfOn_congr_ae hae x₀).trans
    (isEssLowerSemicontinuousOn_zero hΩ x₀ hx₀).symm)
  rw [indicator_of_mem (mem_singleton x₀), Pi.zero_apply] at heq
  exact one_ne_zero heq

/-- Symmetric truncation $T_k(t) = \max(-k, \min(k, t))$ of a real number $t$ at height $k$. -/
def symmTrunc (k t : ℝ) : ℝ := max (-k) (min k t)

/-- Definitional unfolding of `symmTrunc`. -/
theorem symmTrunc_def (k t : ℝ) : symmTrunc k t = max (-k) (min k t) := by rfl

/-- Symmetric truncation at nonnegative height $k$ fixes $0$. -/
@[simp] theorem symmTrunc_zero_right {k : ℝ} (hk : 0 ≤ k) : symmTrunc k 0 = 0 := by
  rw [symmTrunc_def, min_eq_right hk, max_eq_right (neg_nonpos.mpr hk)]

/-- Inside $[-k, k]$, the symmetric truncation acts as the identity. -/
theorem symmTrunc_eq_self {k t : ℝ} (h : |t| ≤ k) : symmTrunc k t = t := by
  rw [abs_le] at h
  rw [symmTrunc_def, min_eq_right h.2, max_eq_right h.1]

/-- Below $-k$, the symmetric truncation at height $k \ge 0$ clamps to $-k$. -/
theorem symmTrunc_of_le_neg {k t : ℝ} (hk : 0 ≤ k) (ht : t ≤ -k) : symmTrunc k t = -k := by
  rw [symmTrunc_def, min_eq_right (by linarith), max_eq_left ht]

/-- Above $k$, the symmetric truncation at height $k \ge 0$ clamps to $k$. -/
theorem symmTrunc_of_le {k t : ℝ} (hk : 0 ≤ k) (ht : k ≤ t) : symmTrunc k t = k := by
  rw [symmTrunc_def, min_eq_left ht, max_eq_right (by linarith)]

/-- Monotonicity of `symmTrunc k` on $\mathbb{R}$. -/
theorem symmTrunc_mono (k : ℝ) : Monotone (symmTrunc k) := fun _ _ h ↦
  max_le_max_left (-k) (min_le_min_left k h)

/-- Oddness of `symmTrunc k` for $k \ge 0$. -/
theorem symmTrunc_neg {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : symmTrunc k (-t) = -symmTrunc k t := by
  rcases le_total t (-k) with h1 | h1
  · rw [symmTrunc_of_le_neg hk h1, symmTrunc_of_le hk (by linarith), neg_neg]
  · rcases le_total t k with h2 | h2
    · rw [symmTrunc_eq_self (abs_le.mpr ⟨h1, h2⟩),
        symmTrunc_eq_self (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rw [symmTrunc_of_le hk h2, symmTrunc_of_le_neg hk (by linarith)]

/-- Pointwise bound $|T_k(t)| \le k$ for $k \ge 0$. -/
theorem abs_symmTrunc_le {k : ℝ} (hk : 0 ≤ k) (t : ℝ) : |symmTrunc k t| ≤ k := by
  rw [symmTrunc_def, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Continuity of `symmTrunc k` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_symmTrunc (k : ℝ) : Continuous (symmTrunc k) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Symmetric truncation $T_k : [-\infty, +\infty] \to \mathbb{R}$ sending $\pm\infty$ to $\pm k$.
-/
def symmTruncEReal (k : ℝ) : EReal → ℝ
  | ⊥ => -k
  | ⊤ => k
  | (t : ℝ) => symmTrunc k t

/-- Evaluation of `symmTruncEReal` at $-\infty$. -/
@[simp, grind =] theorem symmTruncEReal_bot (k : ℝ) : symmTruncEReal k ⊥ = -k := by rfl

/-- Evaluation of `symmTruncEReal` at $+\infty$. -/
@[simp, grind =] theorem symmTruncEReal_top (k : ℝ) : symmTruncEReal k ⊤ = k := by rfl

/-- Evaluation of `symmTruncEReal` on a finite real coercion. -/
@[simp, grind =] theorem symmTruncEReal_coe (k t : ℝ) :
    symmTruncEReal k (t : EReal) = symmTrunc k t := by rfl

/-- Extended-real symmetric truncation at nonnegative height $k$ fixes $0$. -/
@[simp] theorem symmTruncEReal_zero_right {k : ℝ} (hk : 0 ≤ k) : symmTruncEReal k 0 = 0 :=
  symmTrunc_zero_right hk

/-- Pointwise bound $|T_k(z)| \le k$ on $[-\infty, +\infty]$ for $k \ge 0$. -/
theorem abs_symmTruncEReal_le {k : ℝ} (hk : 0 ≤ k) (z : EReal) : |symmTruncEReal k z| ≤ k := by
  cases z with
  | bot => simp [abs_of_nonneg hk]
  | top => simp [abs_of_nonneg hk]
  | coe t => exact abs_symmTrunc_le hk t

/-- Monotonicity of `symmTruncEReal k` on $[-\infty, +\infty]$ for $k \ge 0$. -/
theorem symmTruncEReal_mono {k : ℝ} (hk : 0 ≤ k) : Monotone (symmTruncEReal k) := by
  intro z₁ z₂ h
  cases z₁ with
  | bot => exact (abs_le.mp (abs_symmTruncEReal_le hk z₂)).1
  | top =>
    rw [top_le_iff.mp h]
  | coe t₁ =>
    cases z₂ with
    | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe t₁))
    | top => exact (abs_le.mp (abs_symmTrunc_le hk t₁)).2
    | coe t₂ => exact symmTrunc_mono k (EReal.coe_le_coe_iff.mp h)

/-- Oddness of `symmTruncEReal k` on $[-\infty, +\infty]$ for $k \ge 0$. -/
theorem symmTruncEReal_neg {k : ℝ} (hk : 0 ≤ k) (z : EReal) :
    symmTruncEReal k (-z) = -symmTruncEReal k z := by
  cases z with
  | bot => simp
  | top => simp
  | coe t => exact symmTrunc_neg hk t

/-- Continuity of `symmTruncEReal k` on $[-\infty, +\infty]$ for $k \ge 0$. -/
theorem continuous_symmTruncEReal {k : ℝ} (hk : 0 ≤ k) : Continuous (symmTruncEReal k) := by
  rw [continuous_iff_continuousAt]; intro z; cases z with
  | bot =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_nhds (EReal.bot_lt_coe (-k))] with w hw
    cases w with
    | bot => rfl
    | top => exact absurd (mem_Iio.mp hw) (not_lt_of_ge le_top)
    | coe t =>
      have ht : t < -k := EReal.coe_lt_coe_iff.mp hw
      rw [symmTruncEReal_bot, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
        max_eq_left ht.le]
  | top =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds (EReal.coe_lt_top k)] with w hw
    cases w with
    | bot => exact absurd (mem_Ioi.mp hw) (not_lt_of_ge bot_le)
    | top => rfl
    | coe t =>
      have ht : k < t := EReal.coe_lt_coe_iff.mp hw
      rw [symmTruncEReal_top, symmTruncEReal_coe, symmTrunc_def, min_eq_left ht.le,
        max_eq_right (by linarith)]
  | coe t =>
    have hcont : Tendsto (fun w : EReal ↦ symmTrunc k w.toReal) (𝓝 (t : EReal))
        (𝓝 (symmTrunc k t)) :=
      ((continuous_symmTrunc k).continuousAt.tendsto).comp
        (by simpa using EReal.tendsto_toReal (EReal.coe_ne_top t) (EReal.coe_ne_bot t))
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (sub_one_lt t))
      (EReal.coe_lt_coe_iff.mpr (lt_add_one t))] with w hw
    cases w with
    | bot => exact absurd hw.1 (not_lt_of_ge bot_le)
    | top => exact absurd hw.2 (not_lt_of_ge le_top)
    | coe s => simp

/-- Borel measurability of `symmTruncEReal k` on $[-\infty, +\infty]$ for $k \ge 0$. -/
@[fun_prop] theorem measurable_symmTruncEReal {k : ℝ} (hk : 0 ≤ k) :
    Measurable (symmTruncEReal k) :=
  (continuous_symmTruncEReal hk).measurable

private lemma le_of_forall_symmTruncEReal_nat_le {z₁ z₂ : EReal}
    (h : ∀ n : ℕ, symmTruncEReal ((n : ℝ) + 1) z₁ ≤ symmTruncEReal ((n : ℝ) + 1) z₂) : z₁ ≤ z₂ := by
  by_contra! hlt
  rcases EReal.lt_iff_exists_real_btwn.mp hlt with ⟨r₁, hz₂, hrz₁⟩
  rcases EReal.lt_iff_exists_real_btwn.mp hz₂ with ⟨r₂, hz₂r₂, hr₂r₁⟩
  rcases exists_nat_gt (max |r₁| |r₂|) with ⟨n, hn⟩
  have h₂ : symmTruncEReal ((n : ℝ) + 1) z₂ ≤ r₂ := by
    cases z₂ with
    | bot => rw [symmTruncEReal_bot]; linarith [neg_abs_le r₂, (le_max_right |r₁| |r₂|).trans_lt hn]
    | top => exact (not_top_lt hz₂r₂).elim
    | coe s =>
      rw [symmTruncEReal_coe, symmTrunc_def]
      exact max_le (by linarith [neg_abs_le r₂, (le_max_right |r₁| |r₂|).trans_lt hn])
        ((min_le_right _ _).trans (EReal.coe_lt_coe_iff.mp hz₂r₂).le)
  have h₁ : r₁ ≤ symmTruncEReal ((n : ℝ) + 1) z₁ := by
    cases z₁ with
    | bot => exact (not_lt_bot hrz₁).elim
    | top => rw [symmTruncEReal_top]; linarith [le_abs_self r₁, (le_max_left |r₁| |r₂|).trans_lt hn]
    | coe s =>
      rw [symmTruncEReal_coe, symmTrunc_def]
      exact (le_min (by linarith [le_abs_self r₁, (le_max_left |r₁| |r₂|).trans_lt hn])
        (EReal.coe_lt_coe_iff.mp hrz₁).le).trans (le_max_right _ _)
  linarith [h n, EReal.coe_lt_coe_iff.mp hr₂r₁]

/-- Point separation of extended reals by integer-height symmetric truncations. -/
theorem forall_symmTruncEReal_nat_eq_iff {z₁ z₂ : EReal} :
    (∀ n : ℕ, symmTruncEReal ((n : ℝ) + 1) z₁ = symmTruncEReal ((n : ℝ) + 1) z₂) ↔ z₁ = z₂ :=
  ⟨fun h ↦ le_antisymm (le_of_forall_symmTruncEReal_nat_le fun n ↦ (h n).le)
    (le_of_forall_symmTruncEReal_nat_le fun n ↦ (h n).ge), fun h _ ↦ congrArg _ h⟩

end EssentialLowerSemicontinuity

end TauCeti.PDE
