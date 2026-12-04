/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sequential Weak-$*$ Compactness in `L^∞(μ)`

On a `σ`-finite separable measure space `(α, μ)`, the Banach space `L¹(μ)` is separable
(`MeasureTheory.Lp.SecondCountableTopology`) and its continuous dual is isometrically identified
with `L^∞(μ)` via `MeasureTheory.Lp.dualOneEquivSigmaFinite`. By the sequential Banach--Alaoglu
theorem (`WeakDual.isSeqCompact_closedBall`), every norm-bounded sequence in `L^∞(μ)` admits a
weak-$*$ convergent subsequence against all test functions in `L¹(μ)`, with limit bounded in norm by
the same constant.

We also supply the unbundled variant for sequences of almost-everywhere bounded measurable
functions, order-preservation lemmas showing that almost-everywhere lower and upper bounds pass to
weak-$*$ limits on `σ`-finite spaces, and concrete witnesses under standard Lean axioms on
`(ℝ, volume)`.

## Main results

* `PaperLib.MeasureTheory.Lp.exists_subseq_weakStar_Lp_infty`: sequential Banach--Alaoglu in
  `L^∞(μ)` tested against `L¹(μ)` on `σ`-finite separable measure spaces.
* `PaperLib.MeasureTheory.Lp.exists_subseq_weakStar_Lp_infty_integrable`: sequential
  Banach--Alaoglu in `L^∞(μ)` tested against arbitrary `Integrable` functions.
* `PaperLib.MeasureTheory.Lp.exists_subseq_weakStar_of_ae_norm_le_sigmaFinite`: unbundled
  sequential weak-$*$ compactness for sequences of `μ`-a.e. bounded `AEStronglyMeasurable`
  functions.
* `PaperLib.MeasureTheory.Lp.le_ae_of_tendsto_weakStar_real`,
  `PaperLib.MeasureTheory.Lp.ae_le_of_tendsto_weakStar_real`: preservation of `μ`-a.e. lower and
  upper bounds under weak-$*$ convergence of real functions on `σ`-finite measure spaces.
* `PaperLib.MeasureTheory.Lp.le_ae_of_tendsto_weakStar_Lp_infty`,
  `PaperLib.MeasureTheory.Lp.ae_le_of_tendsto_weakStar_Lp_infty`: `Lp ℝ ∞ μ` versions of weak-$*$
  order preservation.
* `PaperLib.MeasureTheory.Lp.exists_subseq_weakStar_real_bounds`: combined sequential weak-$*$
  compactness preserving uniform almost-everywhere interval bounds `a ≤ u n x ≤ b`.
* `PaperLib.MeasureTheory.Lp.lpInfty_weakStar_sliding_indicator_volume`,
  `PaperLib.MeasureTheory.Lp.not_weakStar_subseq_unbounded_Lp_infty_volume`: concrete
  non-finite-measure sliding-indicator witness and unbounded sharpness counterexample on
  `(ℝ, volume)`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (`doi:10.1007/978-0-387-70914-7`).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991 (`ISBN 0-07-054236-8`).
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007 (`doi:10.1007/978-3-540-34514-5`).
-/

public noncomputable section

open Filter Set Topology MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace PaperLib.MeasureTheory.Lp

private lemma tendsto_integral_mul_integrable_of_Lp_one {α 𝕜 : Type*} [RCLike 𝕜]
    {mα : MeasurableSpace α} {μ : Measure α} {ι : Type*} {l : Filter ι}
    {g : ι → Lp 𝕜 ∞ μ} {g₀ : Lp 𝕜 ∞ μ}
    (hlim : ∀ f : Lp 𝕜 1 μ,
      Tendsto (fun k ↦ ∫ x, g k x * f x ∂μ) l (𝓝 (∫ x, g₀ x * f x ∂μ)))
    {ψ : α → 𝕜} (hψ : Integrable ψ μ) :
    Tendsto (fun k ↦ ∫ x, g k x * ψ x ∂μ) l (𝓝 (∫ x, g₀ x * ψ x ∂μ)) := by
  have hmem : MemLp ψ 1 μ := memLp_one_iff_integrable.mpr hψ
  let f : Lp 𝕜 1 μ := hmem.toLp ψ
  have heq (h : Lp 𝕜 ∞ μ) : ∫ x, h x * f x ∂μ = ∫ x, h x * ψ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
  simpa only [heq] using hlim f

section SequentialBanachAlaoglu

variable {α 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {μ : Measure α}

/-- **Sequential Banach--Alaoglu theorem in `L^∞(μ)`**: on a `σ`-finite separable measure space,
every sequence `(g n)` in `L^∞(μ)` with `∀ n, ‖g n‖ ≤ C` admits a subsequence converging weak-$*$
to some `g₀ ∈ L^∞(μ)` with `‖g₀‖ ≤ C` against every `f ∈ L¹(μ)`. -/
theorem exists_subseq_weakStar_Lp_infty [SigmaFinite μ] [IsSeparable μ]
    {g : ℕ → Lp 𝕜 ∞ μ} {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) :
    ∃ g₀ : Lp 𝕜 ∞ μ, ‖g₀‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : Lp 𝕜 1 μ,
        Tendsto (fun k ↦ ∫ x, g (φ k) x * f x ∂μ) atTop (𝓝 (∫ x, g₀ x * f x ∂μ)) := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let e := dualOneEquivSigmaFinite 𝕜 μ
  let Φ : ℕ → WeakDual 𝕜 (Lp 𝕜 1 μ) := fun n ↦ StrongDual.toWeakDual (e (g n))
  have hΦ_mem : ∀ n, Φ n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 (Lp 𝕜 1 μ)) C := fun n ↦ by
    simpa [Φ, e.norm_map] using hg n
  obtain ⟨ψ₀, hψ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall 𝕜 (Lp 𝕜 1 μ) 0 C) hΦ_mem
  let g₀ : Lp 𝕜 ∞ μ := e.symm (WeakDual.toStrongDual ψ₀)
  refine ⟨g₀, ?_, φ, hφ_mono, fun f ↦ ?_⟩
  · simpa [g₀, e.symm.norm_map] using hψ₀_mem
  · have heval := (WeakDual.eval_continuous f).tendsto ψ₀ |>.comp hφ_lim
    refine heval.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
    · exact dualOneEquivSigmaFinite_apply (g (φ k)) f
    · exact congrArg 𝓝
        (integral_dualOneEquivSigmaFinite_symm_mul (WeakDual.toStrongDual ψ₀) f).symm

/-- **Sequential Banach--Alaoglu theorem in `L^∞(μ)`** tested against arbitrary `Integrable`
functions `ψ : α → 𝕜`. -/
theorem exists_subseq_weakStar_Lp_infty_integrable [SigmaFinite μ] [IsSeparable μ]
    {g : ℕ → Lp 𝕜 ∞ μ} {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) :
    ∃ g₀ : Lp 𝕜 ∞ μ, ‖g₀‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ψ : α → 𝕜, Integrable ψ μ →
        Tendsto (fun k ↦ ∫ x, g (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, g₀ x * ψ x ∂μ)) := by
  obtain ⟨g₀, hg₀, φ, hφ, hlim⟩ := exists_subseq_weakStar_Lp_infty hg
  exact ⟨g₀, hg₀, φ, hφ, fun _ hψ ↦ tendsto_integral_mul_integrable_of_Lp_one hlim hψ⟩

/-- Unbundled sequential weak-$*$ compactness in `L^∞(μ)` for sequences of `μ`-a.e. bounded
`AEStronglyMeasurable` functions on a `σ`-finite separable measure space. -/
theorem exists_subseq_weakStar_of_ae_norm_le_sigmaFinite [SigmaFinite μ] [IsSeparable μ]
    {u : ℕ → α → 𝕜} {C : ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_bound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C) :
    ∃ u₀ : α → 𝕜, AEStronglyMeasurable u₀ μ ∧ (∀ᵐ x ∂μ, ‖u₀ x‖ ≤ C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : α → 𝕜, Integrable ψ μ →
        Tendsto (fun k ↦ ∫ x, u (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, u₀ x * ψ x ∂μ)) := by
  by_cases hμ : μ = 0
  · refine ⟨0, aestronglyMeasurable_zero, ?_, id, strictMono_id, fun ψ _ ↦ ?_⟩
    · simp [hμ]
    · simp [hμ]
  · have : (ae μ).NeBot := ae_neBot.mpr hμ
    obtain ⟨x₀, hx₀⟩ := (hu_bound 0).exists
    have hC : 0 ≤ C := (norm_nonneg (u 0 x₀)).trans hx₀
    have hu_mem : ∀ n, MemLp (u n) ∞ μ := fun n ↦
      memLp_top_of_bound (hu_meas n) C (hu_bound n)
    let g : ℕ → Lp 𝕜 ∞ μ := fun n ↦ (hu_mem n).toLp (u n)
    have hg_norm : ∀ n, ‖g n‖ ≤ C := fun n ↦ by
      refine norm_top_le_of_ae_bound hC ?_
      filter_upwards [(hu_mem n).coeFn_toLp, hu_bound n] with x hgx hux
      rw [hgx]
      exact hux
    obtain ⟨g₀, hg₀_norm, φ, hφ_mono, hφ_lim⟩ :=
      exists_subseq_weakStar_Lp_infty_integrable hg_norm
    refine ⟨g₀, Lp.aestronglyMeasurable g₀, ?_, φ, hφ_mono, fun ψ hψ ↦ ?_⟩
    · filter_upwards [ae_norm_le_norm_top g₀] with x hx
      exact hx.trans hg₀_norm
    · have hint_eq : ∀ k, ∫ x, g (φ k) x * ψ x ∂μ = ∫ x, u (φ k) x * ψ x ∂μ := fun k ↦ by
        refine integral_congr_ae ?_
        filter_upwards [(hu_mem (φ k)).coeFn_toLp] with x hx
        rw [hx]
      simpa only [hint_eq] using hφ_lim ψ hψ

end SequentialBanachAlaoglu

section OrderPreservation

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Preservation of almost-everywhere lower bounds under weak-$*$ convergence of real functions
on a `σ`-finite measure space. -/
theorem le_ae_of_tendsto_weakStar_real [SigmaFinite μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → α → ℝ} {u₀ : α → ℝ} {a : ℝ}
    (hu_int : ∀ k s, MeasurableSet s → μ s < ∞ → IntegrableOn (u k) s μ)
    (hu₀_int : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn u₀ s μ)
    (ha : ∀ᶠ k in l, ∀ᵐ x ∂μ, a ≤ u k x)
    (hlim : ∀ ψ : α → ℝ, Integrable ψ μ →
      Tendsto (fun k ↦ ∫ x, u k x * ψ x ∂μ) l (𝓝 (∫ x, u₀ x * ψ x ∂μ))) :
    ∀ᵐ x ∂μ, a ≤ u₀ x := by
  suffices hnonneg : 0 ≤ᵐ[μ] fun x ↦ u₀ x - a from
    hnonneg.mono fun x hx ↦ sub_nonneg.mp hx
  refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun s hs hμs ↦ (hu₀_int s hs hμs).sub (integrableOn_const hμs.ne)) fun s hs hμs ↦ ?_
  let ψ : α → ℝ := s.indicator fun _ ↦ 1
  have hψ : Integrable ψ μ := (integrable_indicator_iff hs).mpr (integrableOn_const hμs.ne)
  have hint_eq : ∀ f : α → ℝ, ∫ x, f x * ψ x ∂μ = ∫ x in s, f x ∂μ := fun f ↦ by
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [ψ, hx]
  have hle_ev : ∀ᶠ k in l, ∫ _ in s, a ∂μ ≤ ∫ x, u k x * ψ x ∂μ := by
    filter_upwards [ha] with k hk
    rw [hint_eq (u k)]
    refine setIntegral_mono_ae_restrict (integrableOn_const hμs.ne) (hu_int k s hs hμs) ?_
    exact ae_restrict_of_ae hk
  have hle : ∫ _ in s, a ∂μ ≤ ∫ x in s, u₀ x ∂μ := by
    rw [← hint_eq u₀]
    exact ge_of_tendsto (hlim ψ hψ) hle_ev
  rw [integral_sub (hu₀_int s hs hμs) (integrableOn_const hμs.ne), sub_nonneg]
  exact hle

/-- Preservation of almost-everywhere upper bounds under weak-$*$ convergence of real functions
on a `σ`-finite measure space. -/
theorem ae_le_of_tendsto_weakStar_real [SigmaFinite μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → α → ℝ} {u₀ : α → ℝ} {b : ℝ}
    (hu_int : ∀ k s, MeasurableSet s → μ s < ∞ → IntegrableOn (u k) s μ)
    (hu₀_int : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn u₀ s μ)
    (hb : ∀ᶠ k in l, ∀ᵐ x ∂μ, u k x ≤ b)
    (hlim : ∀ ψ : α → ℝ, Integrable ψ μ →
      Tendsto (fun k ↦ ∫ x, u k x * ψ x ∂μ) l (𝓝 (∫ x, u₀ x * ψ x ∂μ))) :
    ∀ᵐ x ∂μ, u₀ x ≤ b := by
  have hneg : ∀ᵐ x ∂μ, -b ≤ -u₀ x := by
    refine le_ae_of_tendsto_weakStar_real (l := l) (u := fun k x ↦ -u k x) (u₀ := -u₀)
      (fun k s hs hμs ↦ (hu_int k s hs hμs).neg) (fun s hs hμs ↦ (hu₀_int s hs hμs).neg)
      ?_ fun ψ hψ ↦ ?_
    · filter_upwards [hb] with k hk
      exact hk.mono fun x hx ↦ neg_le_neg hx
    · have h := (hlim ψ hψ).neg
      simpa only [Pi.neg_apply, neg_mul, integral_neg] using h
  exact hneg.mono fun x hx ↦ neg_le_neg_iff.mp hx

private lemma integrableOn_of_memLp_top {f : α → ℝ} (hf : MemLp f ∞ μ)
    {s : Set α} (hμs : μ s < ∞) : IntegrableOn f s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
  exact (hf.restrict s).integrable le_top

/-- Preservation of almost-everywhere lower bounds under weak-$*$ convergence in `Lp ℝ ∞ μ`. -/
theorem le_ae_of_tendsto_weakStar_Lp_infty [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    [l.NeBot] {g : ι → Lp ℝ ∞ μ} {g₀ : Lp ℝ ∞ μ} {a : ℝ}
    (ha : ∀ᶠ k in l, ∀ᵐ x ∂μ, a ≤ g k x)
    (hlim : ∀ f : Lp ℝ 1 μ,
      Tendsto (fun k ↦ ∫ x, g k x * f x ∂μ) l (𝓝 (∫ x, g₀ x * f x ∂μ))) :
    ∀ᵐ x ∂μ, a ≤ g₀ x :=
  le_ae_of_tendsto_weakStar_real (u := fun k ↦ (g k : α → ℝ)) (u₀ := (g₀ : α → ℝ))
    (fun k _ _ hμs ↦ integrableOn_of_memLp_top (Lp.memLp (g k)) hμs)
    (fun _ _ hμs ↦ integrableOn_of_memLp_top (Lp.memLp g₀) hμs) ha
    fun _ hψ ↦ tendsto_integral_mul_integrable_of_Lp_one hlim hψ

/-- Preservation of almost-everywhere upper bounds under weak-$*$ convergence in `Lp ℝ ∞ μ`. -/
theorem ae_le_of_tendsto_weakStar_Lp_infty [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    [l.NeBot] {g : ι → Lp ℝ ∞ μ} {g₀ : Lp ℝ ∞ μ} {b : ℝ}
    (hb : ∀ᶠ k in l, ∀ᵐ x ∂μ, g k x ≤ b)
    (hlim : ∀ f : Lp ℝ 1 μ,
      Tendsto (fun k ↦ ∫ x, g k x * f x ∂μ) l (𝓝 (∫ x, g₀ x * f x ∂μ))) :
    ∀ᵐ x ∂μ, g₀ x ≤ b :=
  ae_le_of_tendsto_weakStar_real (u := fun k ↦ (g k : α → ℝ)) (u₀ := (g₀ : α → ℝ))
    (fun k _ _ hμs ↦ integrableOn_of_memLp_top (Lp.memLp (g k)) hμs)
    (fun _ _ hμs ↦ integrableOn_of_memLp_top (Lp.memLp g₀) hμs) hb
    fun _ hψ ↦ tendsto_integral_mul_integrable_of_Lp_one hlim hψ

/-- Sequential weak-$*$ compactness in `L^∞(μ)` for real-valued sequences respecting uniform
almost-everywhere bounds `a ≤ u n x ≤ b`. -/
theorem exists_subseq_weakStar_real_bounds [SigmaFinite μ] [IsSeparable μ]
    {u : ℕ → α → ℝ} {a b : ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (ha : ∀ n, ∀ᵐ x ∂μ, a ≤ u n x)
    (hb : ∀ n, ∀ᵐ x ∂μ, u n x ≤ b) :
    ∃ u₀ : α → ℝ, AEStronglyMeasurable u₀ μ ∧
      (∀ᵐ x ∂μ, a ≤ u₀ x) ∧ (∀ᵐ x ∂μ, u₀ x ≤ b) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : α → ℝ, Integrable ψ μ →
        Tendsto (fun k ↦ ∫ x, u (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, u₀ x * ψ x ∂μ)) := by
  by_cases hμ : μ = 0
  · refine ⟨0, aestronglyMeasurable_zero, ?_, ?_, id, strictMono_id, fun ψ _ ↦ ?_⟩
    · simp [hμ]
    · simp [hμ]
    · simp [hμ]
  · let C : ℝ := max |a| |b|
    have hu_bound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ C := fun n ↦ by
      filter_upwards [ha n, hb n] with x hax hbx
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a |>.trans hax),
        hbx.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    obtain ⟨u₀, hu₀_meas, hu₀_bound, φ, hφ_mono, hφ_lim⟩ :=
      exists_subseq_weakStar_of_ae_norm_le_sigmaFinite hu_meas hu_bound
    have hu_int : ∀ k s, MeasurableSet s → μ s < ∞ → IntegrableOn (u (φ k)) s μ :=
      fun k _ _ hμs ↦
        integrableOn_of_memLp_top (memLp_top_of_bound (hu_meas (φ k)) C (hu_bound (φ k))) hμs
    have hu₀_int : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn u₀ s μ := fun _ _ hμs ↦
      integrableOn_of_memLp_top (memLp_top_of_bound hu₀_meas C hu₀_bound) hμs
    have ha₀ : ∀ᵐ x ∂μ, a ≤ u₀ x :=
      le_ae_of_tendsto_weakStar_real hu_int hu₀_int
        (Eventually.of_forall fun k ↦ ha (φ k)) hφ_lim
    have hb₀ : ∀ᵐ x ∂μ, u₀ x ≤ b :=
      ae_le_of_tendsto_weakStar_real hu_int hu₀_int
        (Eventually.of_forall fun k ↦ hb (φ k)) hφ_lim
    exact ⟨u₀, hu₀_meas, ha₀, hb₀, φ, hφ_mono, hφ_lim⟩

end OrderPreservation

section Witnesses

private lemma norm_indicatorConstLp_volume_one {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : (volume : Measure ℝ) s ≠ ⊤) (hμ0 : (volume : Measure ℝ).restrict s ≠ 0) :
    ‖indicatorConstLp ∞ hs hμs (1 : ℝ)‖ = 1 := by
  rw [Lp.norm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_const (c := (1 : ℝ)) ENNReal.top_ne_zero hμ0]
  simp

private lemma norm_sub_sliding_indicator_volume_eq_one {m n : ℕ} (hmn : m ≠ n) :
    let μ : Measure ℝ := volume
    let ind : ℕ → Lp ℝ ∞ μ := fun k ↦
      indicatorConstLp ∞ (measurableSet_Ico (a := (k : ℝ)) (b := (k : ℝ) + 1))
        measure_Ico_lt_top.ne (1 : ℝ)
    ‖ind m - ind n‖ = 1 := by
  intro μ ind
  have hdisj : Disjoint (Ico (m : ℝ) ((m : ℝ) + 1)) (Ico (n : ℝ) ((n : ℝ) + 1)) := by
    rw [Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hxm.2, hxn.1]
    · have hle : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hxn.2, hxm.1]
  have hle : ‖ind m - ind n‖ ≤ 1 := by
    refine norm_top_le_of_ae_bound zero_le_one ?_
    filter_upwards [Lp.coeFn_sub (ind m) (ind n),
      indicatorConstLp_coeFn (p := ∞)
        (hs := measurableSet_Ico (a := (m : ℝ)) (b := (m : ℝ) + 1))
        (hμs := measure_Ico_lt_top.ne) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := ∞)
        (hs := measurableSet_Ico (a := (n : ℝ)) (b := (n : ℝ) + 1))
        (hμs := measure_Ico_lt_top.ne) (c := (1 : ℝ))] with x hsub hm hn
    rw [hsub, Pi.sub_apply, hm, hn]
    by_cases hxm : x ∈ Ico (m : ℝ) ((m : ℝ) + 1)
    · have hxn : x ∉ Ico (n : ℝ) ((n : ℝ) + 1) := Set.disjoint_left.mp hdisj hxm
      simp [hxm, hxn]
    · by_cases hxn : x ∈ Ico (n : ℝ) ((n : ℝ) + 1) <;> simp [hxm, hxn]
  have hge : 1 ≤ ‖ind m - ind n‖ := by
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ x ∂μ, ‖(ind m - ind n) x‖ < 1 := by
      filter_upwards [ae_norm_le_norm_top (ind m - ind n)] with x hx
      exact hx.trans_lt hlt
    have hbad : ∀ᵐ x ∂μ, x ∉ Ico (m : ℝ) ((m : ℝ) + 1) := by
      filter_upwards [hae, Lp.coeFn_sub (ind m) (ind n),
        indicatorConstLp_coeFn (p := ∞)
          (hs := measurableSet_Ico (a := (m : ℝ)) (b := (m : ℝ) + 1))
          (hμs := measure_Ico_lt_top.ne) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := ∞)
          (hs := measurableSet_Ico (a := (n : ℝ)) (b := (n : ℝ) + 1))
          (hμs := measure_Ico_lt_top.ne) (c := (1 : ℝ))] with x hx hsub hm hn hxm
      have hxn : x ∉ Ico (n : ℝ) ((n : ℝ) + 1) := Set.disjoint_left.mp hdisj hxm
      rw [hsub, Pi.sub_apply, hm, hn] at hx
      simp [hxm, hxn] at hx
    have hnull : μ (Ico (m : ℝ) ((m : ℝ) + 1)) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hbad
    simp [μ] at hnull
  exact le_antisymm hle hge

/-- Concrete non-finite-measure witness on `(ℝ, volume)`: the sliding indicator sequence
`1_{[n, n + 1)}` in `L^∞(volume)` has constant norm `1`, pairwise distance `1` (hence no
norm-convergent subsequence), and converges weak-$*$ to `0` against every `ψ ∈ L¹(volume)`. -/
theorem lpInfty_weakStar_sliding_indicator_volume :
    let μ : Measure ℝ := volume
    let u : ℕ → Lp ℝ ∞ μ := fun n ↦
      indicatorConstLp ∞ (measurableSet_Ico (a := (n : ℝ)) (b := (n : ℝ) + 1))
        measure_Ico_lt_top.ne (1 : ℝ)
    (∀ n, ‖u n‖ = 1) ∧
    (∀ ⦃m n⦄, m ≠ n → ‖u m - u n‖ = 1) ∧
    (¬ ∃ (g₀ : Lp ℝ ∞ μ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 g₀)) ∧
    (∀ ψ : ℝ → ℝ, Integrable ψ μ →
      Tendsto (fun n ↦ ∫ x, u n x * ψ x ∂μ) atTop (𝓝 0)) := by
  intro μ u
  -- Step 1: Constant unit norm and unit pairwise separation.
  have hnorm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    refine norm_indicatorConstLp_volume_one measurableSet_Ico measure_Ico_lt_top.ne fun h ↦ ?_
    have h0 := congrArg (fun m : Measure ℝ ↦ m univ) h
    simp at h0
  have hdist : ∀ ⦃m n⦄, m ≠ n → ‖u m - u n‖ = 1 :=
    fun _ _ hmn ↦ norm_sub_sliding_indicator_volume_eq_one hmn
  -- Step 2: No norm-convergent subsequence via pairwise distance `1`.
  have hno_norm : ¬ ∃ (g₀ : Lp ℝ ∞ μ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 g₀) := by
    rintro ⟨g₀, φ, hφ, hlim⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
    have h1 : ‖u (φ (N + 1)) - u (φ N)‖ < 1 := by
      simpa only [Function.comp_def, Lp.dist_eq_norm, neg_add_eq_sub] using
        hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [hdist (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)).symm)] at h1
    exact lt_irrefl 1 h1
  -- Step 3: Weak-* convergence to `0` by dominated convergence.
  refine ⟨hnorm, hdist, hno_norm, fun ψ hψ ↦ ?_⟩
  have hae_all : ∀ᵐ x ∂μ, ∀ n,
      u n x = (Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x :=
    ae_all_iff.mpr fun n ↦ indicatorConstLp_coeFn
  have hlim_dct : Tendsto (fun n ↦ ∫ x, u n x * ψ x ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖)
      (fun n ↦ (Lp.aestronglyMeasurable (u n)).mul hψ.aestronglyMeasurable) hψ.norm
      (fun n ↦ ?_) ?_
    · filter_upwards [indicatorConstLp_coeFn (p := ∞)
        (hs := measurableSet_Ico (a := (n : ℝ)) (b := (n : ℝ) + 1))
        (hμs := measure_Ico_lt_top.ne) (c := (1 : ℝ))] with x hx
      rw [hx, norm_mul]
      by_cases hxn : x ∈ Ico (n : ℝ) ((n : ℝ) + 1) <;> simp [hxn]
    · filter_upwards [hae_all] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt x
      filter_upwards [eventually_ge_atTop N] with n hn
      have hxn : x ∉ Ico (n : ℝ) ((n : ℝ) + 1) := fun hmem ↦
        not_lt_of_ge ((Nat.cast_le.mpr hn).trans hmem.1) hN
      simp [hx n, hxn]
  simpa using hlim_dct

/-- Sharpness counterexample on `(ℝ, volume)`: the unbounded sequence
`v n = (n + 1) · 1_{(0, 1]}` violates uniform `L^∞` boundedness and admits no subsequence
converging against the integrable test function `1_{(0, 1]}`. -/
theorem not_weakStar_subseq_unbounded_Lp_infty_volume :
    let μ : Measure ℝ := volume
    let v : ℕ → Lp ℝ ∞ μ := fun n ↦
      ((n : ℝ) + 1) •
        indicatorConstLp ∞ (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
          measure_Ioc_lt_top.ne (1 : ℝ)
    let ψ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun _ ↦ 1
    Integrable ψ μ ∧
    (∀ C : ℝ, ∃ n, C < ‖v n‖) ∧
    Tendsto (fun n ↦ ∫ x, v n x * ψ x ∂μ) atTop atTop ∧
    (¬ ∃ (g₀ : Lp ℝ ∞ μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ ∫ x, v (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, g₀ x * ψ x ∂μ))) := by
  intro μ v ψ
  let ind : Lp ℝ ∞ μ :=
    indicatorConstLp ∞ (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
      measure_Ioc_lt_top.ne (1 : ℝ)
  have hψ : Integrable ψ μ :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have hnorm_ind : ‖ind‖ = 1 := by
    refine norm_indicatorConstLp_volume_one measurableSet_Ioc measure_Ioc_lt_top.ne fun h ↦ ?_
    have h0 := congrArg (fun m : Measure ℝ ↦ m univ) h
    simp at h0
  have hnorm_v : ∀ n, ‖v n‖ = (n : ℝ) + 1 := fun n ↦ by
    change ‖((n : ℝ) + 1) • ind‖ = (n : ℝ) + 1
    rw [norm_smul, hnorm_ind, mul_one, Real.norm_of_nonneg (by positivity)]
  have hunbounded : ∀ C : ℝ, ∃ n, C < ‖v n‖ := fun C ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact ⟨n, by rw [hnorm_v n]; linarith⟩
  have hint_v : ∀ n, ∫ x, v n x * ψ x ∂μ = (n : ℝ) + 1 := fun n ↦ by
    have hae : (fun x ↦ v n x * ψ x) =ᵐ[μ]
        (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (n : ℝ) + 1) := by
      filter_upwards [Lp.coeFn_smul ((n : ℝ) + 1) ind,
        indicatorConstLp_coeFn (p := ∞) (hs := measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
          (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ))] with x hsmul hind
      dsimp only [v]
      rw [hsmul, Pi.smul_apply, hind]
      by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [ψ, hx]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, setIntegral_const,
      smul_eq_mul, mul_comm]
    simp [μ]
  have htop : Tendsto (fun n ↦ ∫ x, v n x * ψ x ∂μ) atTop atTop := by
    simp_rw [hint_v]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hno_subseq : ¬ ∃ (g₀ : Lp ℝ ∞ μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ ∫ x, v (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, g₀ x * ψ x ∂μ)) := by
    rintro ⟨g₀, φ, hφ, hlim⟩
    exact not_tendsto_nhds_of_tendsto_atTop (htop.comp hφ.tendsto_atTop) _ hlim
  exact ⟨hψ, hunbounded, htop, hno_subseq⟩

end Witnesses

end PaperLib.MeasureTheory.Lp

end
