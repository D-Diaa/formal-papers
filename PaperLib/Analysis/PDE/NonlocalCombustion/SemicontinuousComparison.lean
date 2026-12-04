module

public import PaperLib.Analysis.PDE.NonlocalCombustion.Comparison
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuous Parabolic Comparison and Algebraic Power-Tail Majorants

## Mathematical Overview

For nonlocal parabolic reaction-diffusion equations
\[
  \partial_t u(t, x) = \mathcal{D}_J[u(t, \cdot)](x) + f(u(t, x)),
\]
solutions starting from discontinuous step data $u_0 = \mathbf{1}_{(-\infty, 0]}$ are not jointly
continuous at $(0, 0)$, and for integrable jump kernels $J \in L^1(\mathbb{R})$ they retain a
standing spatial jump at $x = 0$ for all $t \ge 0$. However, the upper-semicontinuous and
lower-semicontinuous envelopes remain bounded and spatially Lebesgue measurable, allowing the
whole-space comparison principle to hold without joint continuity.

This module proves:
1. **Semicontinuous parabolic subsolutions, supersolutions, and whole-space comparison** on
   $[t_0, T] \times \mathbb{R}$ and $[t_0, \infty) \times \mathbb{R}$ via Weierstrass's maximum
   theorem for upper-semicontinuous functions (`UpperSemicontinuousOn.exists_isMaxOn`) and the
   logarithmic spatial barrier $\phi(x) = \log(2 + x^2)$.
2. **Smooth step-plus-power majorant**
   $\Phi_s(x) = \frac{2}{1 + e^x} + (1 + x^2)^{-s}$ dominating $\mathbf{1}_{(-\infty, 0]}$ with
   proportional nonlocal operator bound $|\mathcal{D}_J[\Phi_s](x)| \le C_\Phi \Phi_s(x)$ across
   all $x \in \mathbb{R}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace PaperLib.NonlocalCombustion

/-! ### 1. Semicontinuous Parabolic Subsolutions, Supersolutions, and Comparison -/

section SemicontinuousComparison

/-- Upper-semicontinuous nonlocal parabolic subsolution predicate on `[t₀, T] × ℝ`. -/
def IsNonlocalUSCSubsolutionOn (J f : ℝ → ℝ) (t₀ T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
    (∀ t ∈ Icc t₀ T, AEStronglyMeasurable (u t) volume) ∧
    (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
    ∀ t ∈ Ioc t₀ T, ∀ x,
      DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧
          derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ L + f (u t x))

/-- Definitional expansion of `IsNonlocalUSCSubsolutionOn`. -/
theorem isNonlocalUSCSubsolutionOn_def (J f : ℝ → ℝ) (t₀ T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalUSCSubsolutionOn J f t₀ T u =
      (UpperSemicontinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
        (∀ t ∈ Icc t₀ T, AEStronglyMeasurable (u t) volume) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧
              derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ L + f (u t x))) := by rfl

/-- Characterization of `IsNonlocalUSCSubsolutionOn`. -/
@[grind =]
theorem isNonlocalUSCSubsolutionOn_iff {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalUSCSubsolutionOn J f t₀ T u ↔
      UpperSemicontinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
        (∀ t ∈ Icc t₀ T, AEStronglyMeasurable (u t) volume) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧
              derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ L + f (u t x)) := by rfl

/-- Lower-semicontinuous nonlocal parabolic supersolution predicate on `[t₀, T] × ℝ`. -/
def IsNonlocalLSCSupersolutionOn (J f : ℝ → ℝ) (t₀ T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) ∧
    (∀ t ∈ Icc t₀ T, AEStronglyMeasurable (v t) volume) ∧
    (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
    ∀ t ∈ Ioc t₀ T, ∀ x,
      DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t ∧
        (∃ L, HasNonlocalDiffOp J (v t) x L ∧
          L + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t)

/-- Definitional expansion of `IsNonlocalLSCSupersolutionOn`. -/
theorem isNonlocalLSCSupersolutionOn_def (J f : ℝ → ℝ) (t₀ T : ℝ) (v : ℝ → ℝ → ℝ) :
    IsNonlocalLSCSupersolutionOn J f t₀ T v =
      (LowerSemicontinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) ∧
        (∀ t ∈ Icc t₀ T, AEStronglyMeasurable (v t) volume) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧
              L + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t)) := by rfl

/-- Characterization of `IsNonlocalLSCSupersolutionOn`. -/
@[grind =]
theorem isNonlocalLSCSupersolutionOn_iff {J f : ℝ → ℝ} {t₀ T : ℝ} {v : ℝ → ℝ → ℝ} :
    IsNonlocalLSCSupersolutionOn J f t₀ T v ↔
      LowerSemicontinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) ∧
        (∀ t ∈ Icc t₀ T, AEStronglyMeasurable (v t) volume) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧
              L + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t) := by rfl

/-- Upper-semicontinuous nonlocal parabolic subsolution predicate on `[t₀, ∞) × ℝ`. -/
def IsNonlocalUSCSubsolutionIci (J f : ℝ → ℝ) (t₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
    (∀ t ∈ Ici t₀, AEStronglyMeasurable (u t) volume) ∧
    (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
    ∀ t ∈ Ioi t₀, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x))

/-- Definitional expansion of `IsNonlocalUSCSubsolutionIci`. -/
theorem isNonlocalUSCSubsolutionIci_def (J f : ℝ → ℝ) (t₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalUSCSubsolutionIci J f t₀ u =
      (UpperSemicontinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
        (∀ t ∈ Ici t₀, AEStronglyMeasurable (u t) volume) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x))) := by
  rfl

/-- Characterization of `IsNonlocalUSCSubsolutionIci`. -/
@[grind =]
theorem isNonlocalUSCSubsolutionIci_iff {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalUSCSubsolutionIci J f t₀ u ↔
      UpperSemicontinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
        (∀ t ∈ Ici t₀, AEStronglyMeasurable (u t) volume) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x)) := by
  rfl

/-- Lower-semicontinuous nonlocal parabolic supersolution predicate on `[t₀, ∞) × ℝ`. -/
def IsNonlocalLSCSupersolutionIci (J f : ℝ → ℝ) (t₀ : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) ∧
    (∀ t ∈ Ici t₀, AEStronglyMeasurable (v t) volume) ∧
    (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
    ∀ t ∈ Ioi t₀, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t)

/-- Definitional expansion of `IsNonlocalLSCSupersolutionIci`. -/
theorem isNonlocalLSCSupersolutionIci_def (J f : ℝ → ℝ) (t₀ : ℝ) (v : ℝ → ℝ → ℝ) :
    IsNonlocalLSCSupersolutionIci J f t₀ v =
      (LowerSemicontinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) ∧
        (∀ t ∈ Ici t₀, AEStronglyMeasurable (v t) volume) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t)) := by
  rfl

/-- Characterization of `IsNonlocalLSCSupersolutionIci`. -/
@[grind =]
theorem isNonlocalLSCSupersolutionIci_iff {J f : ℝ → ℝ} {t₀ : ℝ} {v : ℝ → ℝ → ℝ} :
    IsNonlocalLSCSupersolutionIci J f t₀ v ↔
      LowerSemicontinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) ∧
        (∀ t ∈ Ici t₀, AEStronglyMeasurable (v t) volume) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t) := by
  rfl

/-- Every classical subsolution on `[t₀, T] × ℝ` is an upper-semicontinuous subsolution. -/
theorem IsNonlocalSubsolutionOn.isNonlocalUSCSubsolutionOn {J f : ℝ → ℝ} {t₀ T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionOn J f t₀ T u) :
    IsNonlocalUSCSubsolutionOn J f t₀ T u := by
  obtain ⟨hc, hb, hd⟩ := isNonlocalSubsolutionOn_iff.mp hu
  exact ⟨hc.upperSemicontinuousOn, fun _ ht ↦ (hu.continuous_space ht).aestronglyMeasurable, hb, hd⟩

/-- Every classical supersolution on `[t₀, T] × ℝ` is a lower-semicontinuous supersolution. -/
theorem IsNonlocalSupersolutionOn.isNonlocalLSCSupersolutionOn {J f : ℝ → ℝ} {t₀ T : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionOn J f t₀ T v) :
    IsNonlocalLSCSupersolutionOn J f t₀ T v := by
  obtain ⟨hc, hb, hd⟩ := isNonlocalSupersolutionOn_iff.mp hv
  exact ⟨hc.lowerSemicontinuousOn, fun _ ht ↦ (hv.continuous_space ht).aestronglyMeasurable, hb, hd⟩

/-- Every classical subsolution on `[t₀, ∞) × ℝ` is an upper-semicontinuous subsolution. -/
theorem IsNonlocalSubsolutionIci.isNonlocalUSCSubsolutionIci {J f : ℝ → ℝ} {t₀ : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionIci J f t₀ u) :
    IsNonlocalUSCSubsolutionIci J f t₀ u := by
  obtain ⟨hc, hb, hd⟩ := isNonlocalSubsolutionIci_iff.mp hu
  exact ⟨hc.upperSemicontinuousOn, fun _ ht ↦ (hu.continuous_space ht).aestronglyMeasurable, hb, hd⟩

/-- Every classical supersolution on `[t₀, ∞) × ℝ` is a lower-semicontinuous supersolution. -/
theorem IsNonlocalSupersolutionIci.isNonlocalLSCSupersolutionIci {J f : ℝ → ℝ} {t₀ : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionIci J f t₀ v) :
    IsNonlocalLSCSupersolutionIci J f t₀ v := by
  obtain ⟨hc, hb, hd⟩ := isNonlocalSupersolutionIci_iff.mp hv
  exact ⟨hc.lowerSemicontinuousOn, fun _ ht ↦ (hv.continuous_space ht).aestronglyMeasurable, hb, hd⟩

/-- Restriction of `IsNonlocalUSCSubsolutionIci` to `[t₀, T] × ℝ`. -/
theorem IsNonlocalUSCSubsolutionIci.isNonlocalUSCSubsolutionOn {J f : ℝ → ℝ} {t₀ : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalUSCSubsolutionIci J f t₀ u) (T : ℝ) :
    IsNonlocalUSCSubsolutionOn J f t₀ T u := by
  obtain ⟨husc, hm, hb, hd_ici⟩ := isNonlocalUSCSubsolutionIci_iff.mp hu
  refine ⟨husc.mono fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩, fun t ht ↦ hm t ht.1, hb T, ?_⟩
  intro t ht x
  obtain ⟨hd, L, hL, hle⟩ := hd_ici t ht.1 x
  have huq := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩
  exact ⟨hd.differentiableWithinAt, L, hL, (hd.derivWithin huq).symm ▸ hle⟩

/-- Restriction of `IsNonlocalLSCSupersolutionIci` to `[t₀, T] × ℝ`. -/
theorem IsNonlocalLSCSupersolutionIci.isNonlocalLSCSupersolutionOn {J f : ℝ → ℝ} {t₀ : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalLSCSupersolutionIci J f t₀ v) (T : ℝ) :
    IsNonlocalLSCSupersolutionOn J f t₀ T v := by
  obtain ⟨hlsc, hm, hb, hd_ici⟩ := isNonlocalLSCSupersolutionIci_iff.mp hv
  refine ⟨hlsc.mono fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩, fun t ht ↦ hm t ht.1, hb T, ?_⟩
  intro t ht x
  obtain ⟨hd, L, hL, hge⟩ := hd_ici t ht.1 x
  have huq := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩
  exact ⟨hd.differentiableWithinAt, L, hL, (hd.derivWithin huq).symm ▸ hge⟩

/-- Monotonicity of `IsNonlocalLSCSupersolutionIci` with respect to the starting time `t₁ ≤ t₂`. -/
theorem IsNonlocalLSCSupersolutionIci.mono_Ici {J f : ℝ → ℝ} {t₁ t₂ : ℝ} {v : ℝ → ℝ → ℝ}
    (ht : t₁ ≤ t₂) (hv : IsNonlocalLSCSupersolutionIci J f t₁ v) :
    IsNonlocalLSCSupersolutionIci J f t₂ v := by
  obtain ⟨hlsc, hm, hb, hd⟩ := isNonlocalLSCSupersolutionIci_iff.mp hv
  exact ⟨hlsc.mono fun _ hp ↦ ⟨ht.trans hp.1, mem_univ _⟩,
    fun t htm ↦ hm t (ht.trans htm),
    fun T ↦ let ⟨M, hM⟩ := hb T; ⟨M, fun t htm x ↦ hM t ⟨ht.trans htm.1, htm.2⟩ x⟩,
    fun t htm x ↦ hd t (lt_of_le_of_lt ht htm) x⟩

private lemma upperSemicontinuousOn_neg_of_lower {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} {s : Set α} (hg : LowerSemicontinuousOn g s) :
    UpperSemicontinuousOn (fun z ↦ -g z) s := by
  intro x hx
  refine upperSemicontinuousWithinAt_iff.mpr fun y hy ↦ ?_
  have hlt : -y < g x := by linarith
  filter_upwards [lowerSemicontinuousWithinAt_iff.mp (hg x hx) (-y) hlt] with z hz
  linarith

private lemma upperSemicontinuousOn_pos_mul {α : Type*} [TopologicalSpace α]
    {φ g : α → ℝ} {s : Set α} (hφ : ContinuousOn φ s) (hφ_pos : ∀ x ∈ s, 0 < φ x)
    (hg : UpperSemicontinuousOn g s) :
    UpperSemicontinuousOn (fun z ↦ φ z * g z) s := by
  intro x hx
  refine upperSemicontinuousWithinAt_iff.mpr fun y hy ↦ ?_
  have hpx : 0 < φ x := hφ_pos x hx
  have hgx_lt : g x < y / φ x := (lt_div_iff₀' hpx).mpr hy
  let c : ℝ := (g x + y / φ x) / 2
  have hgc : g x < c := by dsimp [c]; linarith
  have hpc : φ x * c < y := by
    have hcy : c < y / φ x := by dsimp [c]; linarith
    exact (lt_div_iff₀' hpx).mp hcy
  have h1 : ∀ᶠ z in 𝓝[s] x, 0 < φ z :=
    (hφ x hx).eventually (Ioi_mem_nhds hpx)
  have h2 : ∀ᶠ z in 𝓝[s] x, φ z * c < y :=
    ((hφ x hx).mul continuousWithinAt_const).eventually (Iio_mem_nhds hpc)
  have h3 : ∀ᶠ z in 𝓝[s] x, g z < c :=
    upperSemicontinuousWithinAt_iff.mp (hg x hx) c hgc
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  exact (mul_lt_mul_of_pos_left hz3 hz1).trans hz2

private lemma nonneg_of_isMaxOn_Icc_of_hasDerivWithinAt {g : ℝ → ℝ} {t₀ t_star T g' : ℝ}
    (ht₀ : t₀ < t_star) (hT : t_star ≤ T)
    (hmax : ∀ τ ∈ Icc t₀ T, g τ ≤ g t_star)
    (hg : HasDerivWithinAt g g' (Icc t₀ T) t_star) :
    0 ≤ g' := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hg
  have hsub : Ico t₀ t_star ⊆ Icc t₀ T \ {t_star} := fun _ hτ ↦
    ⟨⟨hτ.1, hτ.2.le.trans hT⟩, hτ.2.ne⟩
  have htend : Tendsto (slope g t_star) (𝓝[<] t_star) (𝓝 g') :=
    hslope.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT ht₀) hsub))
  refine ge_of_tendsto htend ?_
  filter_upwards [Ico_mem_nhdsLT ht₀] with τ hτ
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax τ ⟨hτ.1, hτ.2.le.trans hT⟩))
    (sub_neg.mpr hτ.2).le

private lemma eventually_integrableOn_diff_mul_J_of_meas_bdd {s J₀ J₁ R₀ : ℝ} {J u : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (x : ℝ)
    (hmeas : AEStronglyMeasurable u volume) (hbdd : ∃ M, ∀ y, |u y| ≤ M) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | δ ≤ |z|} volume := by
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact integrableOn_diff_mul_J_tail_Ici (hJ.integrableOn_abs_ge_of_pos hs hδ) hmeas hbdd

private lemma hasNonlocalDiffOp_usc_comparison_aux {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {x_star E ε c₀ Lu Lv Lφ : ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hu_m : AEStronglyMeasurable u₀ volume) (hv_m : AEStronglyMeasurable v₀ volume)
    (hu_b : ∃ Mu, ∀ y, |u₀ y| ≤ Mu) (hv_b : ∃ Mv, ∀ y, |v₀ y| ≤ Mv)
    (hLu : HasNonlocalDiffOp J u₀ x_star Lu) (hLv : HasNonlocalDiffOp J v₀ x_star Lv)
    (hLφ : HasNonlocalDiffOp J nonlocalLogBarrier x_star Lφ) :
    HasNonlocalDiffOp J (fun y ↦ E * (u₀ y - v₀ y) - ε * nonlocalLogBarrier y - c₀)
      x_star (E * (Lu - Lv) - ε * Lφ) := by
  obtain ⟨Mu, hMu⟩ := hu_b
  obtain ⟨Mv, hMv⟩ := hv_b
  have hu_int := eventually_integrableOn_diff_mul_J_of_meas_bdd hJ hs x_star hu_m ⟨Mu, hMu⟩
  have hv_int := eventually_integrableOn_diff_mul_J_of_meas_bdd hJ hs x_star hv_m ⟨Mv, hMv⟩
  have hE_op := (hLu.sub hLv hu_int hv_int).const_mul E
  have hε_op := hLφ.const_mul ε
  have hE_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun z ↦ ((E * (u₀ (x_star + z) - v₀ (x_star + z))) -
        E * (u₀ x_star - v₀ x_star)) * J z) {z | δ ≤ |z|} volume :=
    eventually_integrableOn_diff_mul_J_of_meas_bdd hJ hs x_star
      (u := fun y ↦ E * (u₀ y - v₀ y)) ((hu_m.sub hv_m).const_mul E)
      ⟨|E| * (Mu + Mv), fun y ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hMu y) (hMv y))) (abs_nonneg E)⟩
  have hε_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun z ↦ (ε * nonlocalLogBarrier (x_star + z) -
        ε * nonlocalLogBarrier x_star) * J z) {z | δ ≤ |z|} volume := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((integrableOn_nonlocalLogBarrier_diff_mul_J hJ hs x_star hδ).const_mul ε).congr
      (ae_of_all _ fun z ↦ by ring)
  have hsub := (hE_op.sub hε_op hE_int hε_int).add_const (-c₀)
  have heq : (fun y ↦ E * (u₀ y - v₀ y) - ε * nonlocalLogBarrier y + -c₀) =
      fun y ↦ E * (u₀ y - v₀ y) - ε * nonlocalLogBarrier y - c₀ := by ext y; ring
  rwa [heq] at hsub

/-- Whole-space semicontinuous nonlocal parabolic comparison principle on `[t₀, T] × ℝ` under a
one-sided Lipschitz growth condition on `f`. -/
theorem nonlocal_parabolic_usc_lsc_comparison_Icc_of_oneSided {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T L : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (hL : 0 ≤ L)
    (hu : IsNonlocalUSCSubsolutionOn J f t₀ T u)
    (hv : IsNonlocalLSCSupersolutionOn J f t₀ T v)
    (hf : ∀ t ∈ Ioc t₀ T, ∀ x, v t x < u t x → f (u t x) - f (v t x) ≤ L * (u t x - v t x))
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := by
  obtain ⟨hu_usc, hu_meas, ⟨Mu, hMu⟩, hu_pde⟩ := isNonlocalUSCSubsolutionOn_iff.mp hu
  obtain ⟨hv_lsc, hv_meas, ⟨Mv, hMv⟩, hv_pde⟩ := isNonlocalLSCSupersolutionOn_iff.mp hv
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, x₁, hgt₁⟩ := hcon
  let M : ℝ := max (Mu + Mv) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiff_le : ∀ t ∈ Icc t₀ T, ∀ x, u t x - v t x ≤ M := fun t ht x ↦ by
    have h1 := (abs_le.mp (hMu t ht x)).2
    have h2 := (abs_le.mp (hMv t ht x)).1
    exact (by linarith : u t x - v t x ≤ Mu + Mv).trans (le_max_left _ _)
  obtain ⟨Cφ, hCφ_pos, hφ_op⟩ := exists_hasNonlocalDiffOp_nonlocalLogBarrier_le hJ hs
  let lam : ℝ := L + 1
  let A : ℝ := Real.exp (-lam * (t₁ - t₀)) * (u t₁ x₁ - v t₁ x₁)
  have hA_pos : 0 < A := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt₁)
  let B : ℝ := nonlocalLogBarrier x₁ + Cφ * (t₁ - t₀)
  have hB_nn : 0 ≤ B := add_nonneg (nonlocalLogBarrier_nonneg x₁)
    (mul_nonneg hCφ_pos.le (sub_nonneg.mpr ht₁.1))
  let ε : ℝ := A / (2 * (B + 1))
  have hε_pos : 0 < ε := div_pos hA_pos (by positivity)
  let w : ℝ → ℝ → ℝ := fun t x ↦
    Real.exp (-lam * (t - t₀)) * (u t x - v t x) - ε * nonlocalLogBarrier x - ε * Cφ * (t - t₀)
  have hw1_pos : 0 < w t₁ x₁ := by
    have hεB : ε * B < A := by
      have hB_lt : B / (2 * (B + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      calc
        ε * B = A * (B / (2 * (B + 1))) := by dsimp only [ε]; ring
        _ < A * 1 := mul_lt_mul_of_pos_left hB_lt hA_pos
        _ = A := mul_one A
    have _heq : w t₁ x₁ = A - ε * B := by dsimp only [w, A, B]; ring
    linarith
  have hw_le_M : ∀ t ∈ Icc t₀ T, ∀ x, w t x ≤ M - ε * nonlocalLogBarrier x := fun t ht x ↦ by
    have hexp_le : Real.exp (-lam * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht.1))
    have hprod_le : Real.exp (-lam * (t - t₀)) * (u t x - v t x) ≤ M := by
      rcases le_total (u t x - v t x) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans hM_pos.le
      · calc
          Real.exp (-lam * (t - t₀)) * (u t x - v t x) ≤ 1 * (u t x - v t x) :=
            mul_le_mul_of_nonneg_right hexp_le hpos
          _ ≤ M := by linarith [hdiff_le t ht x]
    have htail_nn : 0 ≤ ε * Cφ * (t - t₀) :=
      mul_nonneg (mul_nonneg hε_pos.le hCφ_pos.le) (sub_nonneg.mpr ht.1)
    dsimp only [w]; linarith
  obtain ⟨K, _, hK⟩ := exists_ge_nonlocalLogBarrier (M / ε + 1)
  let R : ℝ := max K (|x₁| + 1)
  have hx₁_mem : x₁ ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_right K (|x₁| + 1)])
  have hw_out : ∀ t ∈ Icc t₀ T, ∀ x, x ∉ Icc (-R) R → w t x < 0 := fun t ht x hx ↦ by
    have hRx : R < |x| := by by_contra hle; exact hx (abs_le.mp (not_lt.mp hle))
    have hφx : M / ε + 1 ≤ nonlocalLogBarrier x := hK x ((le_max_left K (|x₁| + 1)).trans hRx.le)
    have hεφ : M + ε ≤ ε * nonlocalLogBarrier x := by
      calc
        M + ε = ε * (M / ε + 1) := by field_simp
        _ ≤ ε * nonlocalLogBarrier x := mul_le_mul_of_nonneg_left hφx hε_pos.le
    linarith [hw_le_M t ht x]
  have hw_usc : UpperSemicontinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ univ) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * (p.1 - t₀))) := by fun_prop
    have hdiff_usc : UpperSemicontinuousOn
        (fun p : ℝ × ℝ ↦ Function.uncurry u p + -Function.uncurry v p) (Icc t₀ T ×ˢ univ) :=
      hu_usc.add (upperSemicontinuousOn_neg_of_lower hv_lsc)
    have hprod_usc := upperSemicontinuousOn_pos_mul h1.continuousOn
      (fun p _ ↦ Real.exp_pos _) hdiff_usc
    have hpen : Continuous (fun p : ℝ × ℝ ↦
        -(ε * nonlocalLogBarrier p.2 + ε * Cφ * (p.1 - t₀))) :=
      ((continuous_const.mul (contDiff_nonlocalLogBarrier.continuous.comp continuous_snd)).add
        (by fun_prop)).neg
    have hfull := hprod_usc.add hpen.continuousOn.upperSemicontinuousOn
    have heq : Function.uncurry w = fun p : ℝ × ℝ ↦
        Real.exp (-lam * (p.1 - t₀)) * (Function.uncurry u p + -Function.uncurry v p) +
          -(ε * nonlocalLogBarrier p.2 + ε * Cφ * (p.1 - t₀)) := by
      ext p; dsimp [Function.uncurry, w]; ring
    rwa [heq]
  let _S : Set (ℝ × ℝ) := Icc t₀ T ×ˢ Icc (-R) R
  obtain ⟨⟨t_star, x_star⟩, hmem_S, hmax_S⟩ := UpperSemicontinuousOn.exists_isMaxOn
    ⟨(t₁, x₁), mk_mem_prod ht₁ hx₁_mem⟩ (isCompact_Icc.prod isCompact_Icc)
    (hw_usc.mono fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  have hmax_all : ∀ t ∈ Icc t₀ T, ∀ x, w t x ≤ w t_star x_star := fun t ht x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · exact hmax_S (mk_mem_prod ht hx)
    · exact (hw_out t ht x hx).le.trans (hw1_pos.le.trans (hmax_S (mk_mem_prod ht₁ hx₁_mem)))
  have hw_star_pos : 0 < w t_star x_star := hw1_pos.trans_le (hmax_S (mk_mem_prod ht₁ hx₁_mem))
  have ht_star_ne : t_star ≠ t₀ := by
    intro heq
    have h0 : w t_star x_star ≤ 0 := by
      rw [heq]; dsimp only [w]
      have h1 := sub_nonpos.mpr (hinit x_star)
      have h2 := mul_nonneg hε_pos.le (nonlocalLogBarrier_nonneg x_star)
      simp only [sub_self, mul_zero, Real.exp_zero, one_mul]; linarith
    linarith
  have ht_star_Ioc : t_star ∈ Ioc t₀ T :=
    ⟨lt_of_le_of_ne hmem_S.1.1 ht_star_ne.symm, hmem_S.1.2⟩
  have huv_gt : v t_star x_star < u t_star x_star := by
    have h1 := mul_nonneg hε_pos.le (nonlocalLogBarrier_nonneg x_star)
    have h2 := mul_nonneg (mul_nonneg hε_pos.le hCφ_pos.le) (sub_nonneg.mpr hmem_S.1.1)
    have h3 : 0 < Real.exp (-lam * (t_star - t₀)) * (u t_star x_star - v t_star x_star) := by
      dsimp only [w] at hw_star_pos; linarith
    have h4 : 0 < u t_star x_star - v t_star x_star :=
      (mul_pos_iff.mp h3).elim (fun h ↦ h.2) (fun h ↦ ((Real.exp_pos _).not_ge h.1.le).elim)
    linarith
  let E : ℝ := Real.exp (-lam * (t_star - t₀))
  have hE_pos : 0 < E := Real.exp_pos _
  let du : ℝ := derivWithin (fun τ ↦ u τ x_star) (Icc t₀ T) t_star
  let dv : ℝ := derivWithin (fun τ ↦ v τ x_star) (Icc t₀ T) t_star
  obtain ⟨hdu_diff, Lu, hLu_op, hLu_ineq⟩ := hu_pde t_star ht_star_Ioc x_star
  obtain ⟨hdv_diff, Lv, hLv_op, hLv_ineq⟩ := hv_pde t_star ht_star_Ioc x_star
  have hw_time_deriv : HasDerivWithinAt (fun τ ↦ w τ x_star)
      (-lam * E * (u t_star x_star - v t_star x_star) + E * (du - dv) - ε * Cφ)
      (Icc t₀ T) t_star := by
    have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (-lam * (τ - t₀))) (-lam * E)
        (Icc t₀ T) t_star := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * (τ - t₀)) (-lam) t_star := by
        simpa using ((hasDerivAt_id t_star).sub_const t₀).const_mul (-lam)
      convert (hlin.exp).hasDerivWithinAt (s := Icc t₀ T) using 1
      dsimp only [E]; ring
    have huv_d : HasDerivWithinAt (fun τ ↦ u τ x_star - v τ x_star) (du - dv)
        (Icc t₀ T) t_star := hdu_diff.hasDerivWithinAt.sub hdv_diff.hasDerivWithinAt
    have hdrift_d : HasDerivWithinAt (fun τ : ℝ ↦ ε * Cφ * (τ - t₀)) (ε * Cφ)
        (Icc t₀ T) t_star := by
      simpa using (((hasDerivAt_id t_star).sub_const t₀).const_mul (ε * Cφ)).hasDerivWithinAt
    convert ((hexp_d.mul huv_d).sub (hasDerivWithinAt_const _ _ _)).sub hdrift_d using 1
    dsimp only [E, du, dv]; ring
  have htime_nonneg := nonneg_of_isMaxOn_Icc_of_hasDerivWithinAt ht_star_Ioc.1 ht_star_Ioc.2
    (fun τ hτ ↦ hmax_all τ hτ x_star) hw_time_deriv
  obtain ⟨Lφ, hLφ_op, hLφ_abs⟩ := hφ_op x_star
  have hw_op : HasNonlocalDiffOp J (w t_star) x_star (E * (Lu - Lv) - ε * Lφ) :=
    hasNonlocalDiffOp_usc_comparison_aux hJ hs (hu_meas t_star hmem_S.1)
      (hv_meas t_star hmem_S.1) ⟨Mu, hMu t_star hmem_S.1⟩ ⟨Mv, hMv t_star hmem_S.1⟩
      hLu_op hLv_op hLφ_op
  have hEL_le : E * (Lu - Lv) ≤ ε * Cφ := by
    have h0 := hw_op.nonpos_of_isMax hJ.nonneg (fun y ↦ hmax_all t_star hmem_S.1 y)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hLφ_abs).2 hε_pos.le
    linarith
  have hdt_bound : du - dv ≤ (Lu - Lv) + L * (u t_star x_star - v t_star x_star) := by
    have hf_bound := hf t_star ht_star_Ioc x_star huv_gt
    dsimp only [du, dv]; linarith
  have hEdt_bound : E * (du - dv) ≤ E * (Lu - Lv) + L * E * (u t_star x_star - v t_star x_star) :=
    (mul_le_mul_of_nonneg_left hdt_bound hE_pos.le).trans_eq (by ring)
  have hpos_term : 0 < E * (u t_star x_star - v t_star x_star) :=
    mul_pos hE_pos (sub_pos.mpr huv_gt)
  dsimp only [lam] at htime_nonneg
  linarith

/-- Whole-space semicontinuous nonlocal parabolic comparison principle on `[t₀, T] × ℝ` for any
reaction `f` that is Lipschitz on every bounded interval. -/
theorem nonlocal_parabolic_usc_lsc_comparison_Icc {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalUSCSubsolutionOn J f t₀ T u)
    (hv : IsNonlocalLSCSupersolutionOn J f t₀ T v)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := by
  obtain ⟨_, _, ⟨Mu, hMu⟩, _⟩ := isNonlocalUSCSubsolutionOn_iff.mp hu
  obtain ⟨_, _, ⟨Mv, hMv⟩, _⟩ := isNonlocalLSCSupersolutionOn_iff.mp hv
  obtain ⟨K, hK⟩ := hf (-max Mu Mv) (max Mu Mv)
  refine nonlocal_parabolic_usc_lsc_comparison_Icc_of_oneSided hJ hs K.coe_nonneg hu hv ?_ hinit
  intro t ht x hgt
  have hmem_t : t ∈ Icc t₀ T := ⟨ht.1.le, ht.2⟩
  have hle := hK.le_add_mul
    (abs_le.mp ((hMu t hmem_t x).trans (le_max_left Mu Mv)))
    (abs_le.mp ((hMv t hmem_t x).trans (le_max_right Mu Mv)))
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hle
  linarith

/-- Whole-space semicontinuous nonlocal parabolic comparison principle on `[t₀, ∞) × ℝ` for any
reaction `f` that is Lipschitz on every bounded interval. -/
theorem nonlocal_parabolic_usc_lsc_comparison_Ici {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalUSCSubsolutionIci J f t₀ u)
    (hv : IsNonlocalLSCSupersolutionIci J f t₀ v)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ≥ t₀, ∀ x, u t x ≤ v t x := fun t ht x ↦
  nonlocal_parabolic_usc_lsc_comparison_Icc hJ hs hf
    (hu.isNonlocalUSCSubsolutionOn t) (hv.isNonlocalLSCSupersolutionOn t) hinit t ⟨ht, le_rfl⟩ x

end SemicontinuousComparison

/-! ### 2. Smooth Step-Plus-Power Majorant and Proportional Operator Bound -/

section TailMajorant

/-- Smooth algebraic step-plus-power majorant
`Φ_s(x) = 2 / (1 + exp x) + (1 + x ^ 2) ^ (-s)` dominating `1_{(-∞, 0]}` with `O((1 + x^2)^(-s))`
decay as `x → +∞`. -/
def nonlocalCauchyTailMajorant (s x : ℝ) : ℝ :=
  2 / (1 + Real.exp x) + (1 + x ^ 2) ^ (-s)

/-- Definitional formula for `nonlocalCauchyTailMajorant`. -/
theorem nonlocalCauchyTailMajorant_def (s x : ℝ) :
    nonlocalCauchyTailMajorant s x = 2 / (1 + Real.exp x) + (1 + x ^ 2) ^ (-s) := by rfl

/-- Evaluation of `nonlocalCauchyTailMajorant s` at the origin `x = 0`. -/
@[simp, grind =]
theorem nonlocalCauchyTailMajorant_zero (s : ℝ) :
    nonlocalCauchyTailMajorant s 0 = 2 := by
  rw [nonlocalCauchyTailMajorant_def, Real.exp_zero]
  norm_num

/-- Smoothness (`ContDiff ℝ 2`) of `nonlocalCauchyTailMajorant s`. -/
theorem contDiff_nonlocalCauchyTailMajorant (s : ℝ) :
    ContDiff ℝ 2 (nonlocalCauchyTailMajorant s) := by
  change ContDiff ℝ 2 (fun x : ℝ ↦ 2 / (1 + Real.exp x) + (1 + x ^ 2) ^ (-s))
  have h1 : ContDiff ℝ 2 (fun x : ℝ ↦ 2 / (1 + Real.exp x)) :=
    contDiff_const.div (contDiff_const.add Real.contDiff_exp) fun x ↦ by positivity
  have h2 : ContDiff ℝ 2 (fun x : ℝ ↦ (1 + x ^ 2) ^ (-s)) :=
    (contDiff_const.add (contDiff_id.pow 2)).rpow contDiff_const fun x ↦ by positivity
  exact h1.add h2

/-- Pointwise bounds on `nonlocalCauchyTailMajorant s`: strict positivity, dominance over the
Heaviside step `Set.indicator (Iic 0) 1`, global upper bound `3`, and `5 * (1 + x ^ 2) ^ (-s)`
right-tail bound for `0 ≤ x` and `0 ≤ s ≤ 1`. -/
theorem nonlocalCauchyTailMajorant_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ℝ) :
    (1 + x ^ 2) ^ (-s) < nonlocalCauchyTailMajorant s x ∧
      Set.indicator (Iic (0 : ℝ)) 1 x ≤ nonlocalCauchyTailMajorant s x ∧
      nonlocalCauchyTailMajorant s x ≤ 3 ∧
      (0 ≤ x → nonlocalCauchyTailMajorant s x ≤ 5 * (1 + x ^ 2) ^ (-s)) := by
  have h1x : 1 ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
  have hp_pos : 0 < (1 + x ^ 2) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  have hp_le1 : (1 + x ^ 2) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
  have hexp_pos : 0 < 2 / (1 + Real.exp x) := by positivity
  have hexp_le2 : 2 / (1 + Real.exp x) ≤ 2 :=
    div_le_self zero_le_two (by linarith [Real.exp_pos x])
  refine ⟨by rw [nonlocalCauchyTailMajorant_def]; linarith, ?_,
    by rw [nonlocalCauchyTailMajorant_def]; linarith, fun hx ↦ ?_⟩
  · rw [nonlocalCauchyTailMajorant_def]
    by_cases hx0 : x ∈ Iic (0 : ℝ)
    · rw [indicator_of_mem hx0, Pi.one_apply]
      have hexp1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0
      have hge1 : 1 ≤ 2 / (1 + Real.exp x) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · rw [indicator_of_notMem hx0]; linarith
  · rw [nonlocalCauchyTailMajorant_def]
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hden : (1 + x ^ 2) / 2 ≤ 1 + Real.exp x := by linarith
    have hdiv_frac : 2 / (1 + Real.exp x) ≤ 4 / (1 + x ^ 2) := by
      calc
        2 / (1 + Real.exp x) ≤ 2 / ((1 + x ^ 2) / 2) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) hden
        _ = 4 / (1 + x ^ 2) := by field_simp; ring
    have hdiv : 2 / (1 + Real.exp x) ≤ 4 * (1 + x ^ 2) ^ (-1 : ℝ) := by
      rwa [Real.rpow_neg_one, ← div_eq_mul_inv]
    have hrpow : (1 + x ^ 2) ^ (-1 : ℝ) ≤ (1 + x ^ 2) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le h1x (by linarith)
    linarith [mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 4)]

private lemma abs_deriv2_logisticMajorant_le (y : ℝ) :
    |deriv (deriv (fun w : ℝ ↦ 2 / (1 + Real.exp w))) y| ≤ 2 / (1 + Real.exp y) := by
  let g : ℝ → ℝ := fun w ↦ 2 / (1 + Real.exp w)
  have hd1 : ∀ w, HasDerivAt g (-2 * Real.exp w / (1 + Real.exp w) ^ 2) w := fun w ↦ by
    have hden : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp z) (Real.exp w) w := by
      simpa using (Real.hasDerivAt_exp w).const_add 1
    convert (hasDerivAt_const w (2 : ℝ)).div hden (by positivity) using 1
    ring
  have hd1_eq : deriv g = fun w ↦ -2 * Real.exp w / (1 + Real.exp w) ^ 2 :=
    funext fun w ↦ (hd1 w).deriv
  have hd2 : HasDerivAt (deriv g)
      (2 * Real.exp y * (Real.exp y - 1) / (1 + Real.exp y) ^ 3) y := by
    rw [hd1_eq]
    have hnum : HasDerivAt (fun w : ℝ ↦ -2 * Real.exp w) (-2 * Real.exp y) y :=
      (Real.hasDerivAt_exp y).const_mul (-2)
    have hden1 : HasDerivAt (fun w : ℝ ↦ 1 + Real.exp w) (Real.exp y) y := by
      simpa using (Real.hasDerivAt_exp y).const_add 1
    have hden2 : HasDerivAt (fun w : ℝ ↦ (1 + Real.exp w) ^ 2)
        (2 * (1 + Real.exp y) * Real.exp y) y := by
      convert hden1.pow 2 using 1; ring
    convert hnum.div hden2 (by positivity) using 1
    have hpos : 1 + Real.exp y ≠ 0 := by positivity
    field_simp [hpos]; ring
  change |deriv (deriv g) y| ≤ 2 / (1 + Real.exp y)
  rw [hd2.deriv, abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two,
    abs_of_pos (Real.exp_pos y), abs_of_pos (by positivity : 0 < (1 + Real.exp y) ^ 3)]
  have habs : |Real.exp y - 1| ≤ 1 + Real.exp y :=
    abs_le.mpr ⟨by linarith [Real.exp_pos y], by linarith [Real.exp_pos y]⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    2 * Real.exp y * |Real.exp y - 1| * (1 + Real.exp y)
        ≤ 2 * (1 + Real.exp y) * (1 + Real.exp y) * (1 + Real.exp y) := by
          gcongr; linarith [Real.exp_pos y]
    _ = 2 * (1 + Real.exp y) ^ 3 := by ring

private lemma abs_deriv2_inv_one_add_sq_rpow_le {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 1 / 2) (y : ℝ) :
    |deriv (deriv (fun w : ℝ ↦ (1 + w ^ 2) ^ (-s))) y| ≤ 4 * (1 + y ^ 2) ^ (-s) := by
  let f₂ : ℝ → ℝ := fun w ↦ (1 + w ^ 2) ^ (-s)
  have hf₂_d1 : ∀ w, HasDerivAt f₂ (-2 * s * w * (1 + w ^ 2) ^ (-s - 1)) w := fun w ↦ by
    have hb : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * w) w :=
      ((hasDerivAt_const w 1).fun_add (hasDerivAt_pow 2 w)).congr_deriv (by ring)
    exact (hb.rpow_const (p := -s) (Or.inl (by positivity))).congr_deriv (by ring)
  have hf₂_d1_eq : deriv f₂ = fun w ↦ -2 * s * w * (1 + w ^ 2) ^ (-s - 1) :=
    funext fun w ↦ (hf₂_d1 w).deriv
  have hf₂_d2 : HasDerivAt (deriv f₂)
      (-2 * s * (1 + y ^ 2) ^ (-s - 1) +
        4 * s * (s + 1) * y ^ 2 * (1 + y ^ 2) ^ (-s - 2)) y := by
    rw [hf₂_d1_eq]
    have hb : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * y) y :=
      ((hasDerivAt_const y 1).fun_add (hasDerivAt_pow 2 y)).congr_deriv (by ring)
    have hp := hb.rpow_const (p := -s - 1) (Or.inl (by positivity))
    refine (((hasDerivAt_id y).const_mul (-2 * s)).fun_mul hp).congr_deriv ?_
    rw [show -s - 1 - 1 = -s - 2 by ring]; dsimp only [id]; ring
  change |deriv (deriv f₂) y| ≤ 4 * (1 + y ^ 2) ^ (-s)
  rw [hf₂_d2.deriv]
  have h1y : 1 ≤ 1 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
  have h1y_pos : 0 < 1 + y ^ 2 := by positivity
  have hp1 : (1 + y ^ 2) ^ (-s - 1) ≤ (1 + y ^ 2) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le h1y (by linarith)
  have hsq_le : y ^ 2 * (1 + y ^ 2) ^ (-s - 2) ≤ (1 + y ^ 2) ^ (-s) := by
    have hle1 : y ^ 2 * (1 + y ^ 2) ^ (-s - 2) ≤ (1 + y ^ 2) * (1 + y ^ 2) ^ (-s - 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1y_pos.le _)
    have heq1 : (1 + y ^ 2) * (1 + y ^ 2) ^ (-s - 2) = (1 + y ^ 2) ^ (-s - 1) := by
      calc
        (1 + y ^ 2) * (1 + y ^ 2) ^ (-s - 2)
            = (1 + y ^ 2) ^ (1 : ℝ) * (1 + y ^ 2) ^ (-s - 2) := by rw [Real.rpow_one]
        _ = (1 + y ^ 2) ^ (1 + (-s - 2)) := (Real.rpow_add h1y_pos _ _).symm
        _ = (1 + y ^ 2) ^ (-s - 1) := by congr 1; ring
    exact (hle1.trans_eq heq1).trans hp1
  have h1 : |-2 * s * (1 + y ^ 2) ^ (-s - 1)| ≤ 1 * (1 + y ^ 2) ^ (-s) := by
    rw [abs_mul, show (-2 : ℝ) * s = -(2 * s) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * s), abs_of_pos (Real.rpow_pos_of_pos h1y_pos _)]
    exact mul_le_mul (by linarith) hp1 (Real.rpow_nonneg h1y_pos.le _) zero_le_one
  have h2 : |4 * s * (s + 1) * y ^ 2 * (1 + y ^ 2) ^ (-s - 2)| ≤ 3 * (1 + y ^ 2) ^ (-s) := by
    rw [show 4 * s * (s + 1) * y ^ 2 * (1 + y ^ 2) ^ (-s - 2) =
        (4 * s * (s + 1)) * (y ^ 2 * (1 + y ^ 2) ^ (-s - 2)) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 4 * s * (s + 1)),
      abs_of_nonneg (mul_nonneg (sq_nonneg y) (Real.rpow_nonneg h1y_pos.le _))]
    exact mul_le_mul (by nlinarith : 4 * s * (s + 1) ≤ 3) hsq_le
      (mul_nonneg (sq_nonneg y) (Real.rpow_nonneg h1y_pos.le _)) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith)

/-- Proportional nonlocal operator bound `|D_J[Φ_s](x)| ≤ C_Φ * Φ_s(x)` for
`nonlocalCauchyTailMajorant s` under any `IsNonlocalJumpKernel s J₀ J₁ R₀ J` with `0 < s`. -/
theorem exists_hasNonlocalDiffOp_nonlocalCauchyTailMajorant_le {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) :
    ∃ C_Φ > 0, ∀ x : ℝ, ∃ L,
      HasNonlocalDiffOp J (nonlocalCauchyTailMajorant s) x L ∧
        |L| ≤ C_Φ * nonlocalCauchyTailMajorant s x := by
  have hs2 : s ≤ 1 / 2 := hJ.s_le_half
  have hs1 : s ≤ 1 := by linarith
  let C_Φ : ℝ := 30 * J₁ + 39 * J₀ / s
  have hC_pos : 0 < C_Φ := by
    dsimp [C_Φ]
    exact add_pos (mul_pos (by norm_num) hJ.J₁_pos)
      (div_pos (mul_pos (by norm_num) hJ.J₀_pos) hs)
  refine ⟨C_Φ, hC_pos, fun x ↦ ?_⟩
  let Φ : ℝ → ℝ := nonlocalCauchyTailMajorant s
  have hbdd : ∃ M, ∀ y, |Φ y| ≤ M :=
    ⟨3, fun y ↦ abs_le.mpr
      ⟨by linarith [(nonlocalCauchyTailMajorant_bounds hs.le hs1 y).1,
        Real.rpow_pos_of_pos (by positivity : 0 < 1 + y ^ 2) (-s)],
       (nonlocalCauchyTailMajorant_bounds hs.le hs1 y).2.2.1⟩⟩
  have hhas := hasNonlocalDiffOp_of_contDiff_two hJ.symm one_pos hJ.integrableOn_mul_sq
    (hJ.integrableOn_abs_ge hs le_rfl) (contDiff_nonlocalCauchyTailMajorant s) hbdd (x := x)
  refine ⟨_, hhas, ?_⟩
  let g₁ : ℝ → ℝ := fun w ↦ 2 / (1 + Real.exp w)
  let g₂ : ℝ → ℝ := fun w ↦ (1 + w ^ 2) ^ (-s)
  have hg₁_c2 : ContDiff ℝ 2 g₁ :=
    contDiff_const.div (contDiff_const.add Real.contDiff_exp) fun w ↦ by positivity
  have hg₂_c2 : ContDiff ℝ 2 g₂ :=
    (contDiff_const.add (contDiff_id.pow 2)).rpow contDiff_const fun w ↦ by positivity
  have hd2_add : ∀ y, deriv (deriv Φ) y = deriv (deriv g₁) y + deriv (deriv g₂) y := fun y ↦ by
    have hd1 : deriv Φ = fun w ↦ deriv g₁ w + deriv g₂ w := by
      ext w
      exact (((hg₁_c2.differentiable (by norm_num) w).hasDerivAt).add
        ((hg₂_c2.differentiable (by norm_num) w).hasDerivAt)).deriv
    rw [hd1]
    exact (((hg₁_c2.differentiable_deriv_two y).hasDerivAt).add
      ((hg₂_c2.differentiable_deriv_two y).hasDerivAt)).deriv
  have hΦ_ge_fifth : ∀ w ≤ 2, (1 / 5 : ℝ) ≤ Φ w := fun w hw ↦ by
    rcases le_or_gt w 0 with hw0 | hw0
    · have h : Set.indicator (Iic (0 : ℝ)) 1 w ≤ Φ w :=
        (nonlocalCauchyTailMajorant_bounds hs.le hs1 w).2.1
      rw [indicator_of_mem hw0, Pi.one_apply] at h; linarith
    · have hw2 : 1 + w ^ 2 ≤ 5 := by nlinarith
      have hp : (5 : ℝ) ^ (-s) ≤ (1 + w ^ 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hw2 (by linarith)
      have h5 : (1 / 5 : ℝ) ≤ (5 : ℝ) ^ (-s) := by
        rw [one_div, ← Real.rpow_neg_one (5 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlo : (1 + w ^ 2) ^ (-s) < Φ w := (nonlocalCauchyTailMajorant_bounds hs.le hs1 w).1
      linarith
  have hcmp_rpow : ∀ y, |y - x| ≤ 1 → (1 + y ^ 2) ^ (-s) ≤ 3 * (1 + x ^ 2) ^ (-s) :=
      fun y hyx ↦ by
    have hξ2 : (y - x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hyx
    have hx_le : 1 + x ^ 2 ≤ 3 * (1 + y ^ 2) := by
      have _hx_eq : x = y - (y - x) := by ring
      nlinarith [sq_nonneg (y + (y - x)), sq_nonneg y]
    have hpow_le : (1 + y ^ 2) ^ (-s) ≤ ((1 + x ^ 2) / 3) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h3s : (3 : ℝ) ^ s ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (Real.rpow_one 3)
    have hsplit : ((1 + x ^ 2) / 3) ^ (-s) = (3 : ℝ) ^ s * (1 + x ^ 2) ^ (-s) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one (3 : ℝ), ← Real.rpow_mul (by norm_num), neg_one_mul, neg_neg, mul_comm]
    exact (hpow_le.trans_eq hsplit).trans
      (mul_le_mul_of_nonneg_right h3s (Real.rpow_nonneg (by positivity) _))
  have hd2_bound : ∀ ξ ∈ Icc (-1 : ℝ) 1, |deriv (deriv Φ) (x + ξ)| ≤ 30 * Φ x := by
    intro ξ hξ
    let y : ℝ := x + ξ
    have h1 : |deriv (deriv g₁) y| ≤ 2 / (1 + Real.exp y) := abs_deriv2_logisticMajorant_le y
    have h2 : |deriv (deriv g₂) y| ≤ 4 * (1 + y ^ 2) ^ (-s) :=
      abs_deriv2_inv_one_add_sq_rpow_le hs hs2 y
    rw [hd2_add y]
    rcases le_or_gt x 2 with hx2 | hx2
    · have hg₁_le2 : 2 / (1 + Real.exp y) ≤ 2 :=
        div_le_self zero_le_two (by linarith [Real.exp_pos y])
      have hg₂_le1 : (1 + y ^ 2) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg y)) (by linarith)
      have htot : |deriv (deriv g₁) y + deriv (deriv g₂) y| ≤ 6 :=
        (abs_add_le _ _).trans (by linarith)
      exact htot.trans (by linarith [hΦ_ge_fifth x hx2])
    · have hy_nn : 0 ≤ y := by dsimp [y]; linarith [hξ.1]
      have hq := Real.quadratic_le_exp_of_nonneg hy_nn
      have hg₁_rpow : 2 / (1 + Real.exp y) ≤ 4 * (1 + y ^ 2) ^ (-s) := by
        have hden : (1 + y ^ 2) / 2 ≤ 1 + Real.exp y := by linarith
        have hdiv_frac : 2 / (1 + Real.exp y) ≤ 4 / (1 + y ^ 2) :=
          (div_le_div_of_nonneg_left zero_le_two (by positivity) hden).trans_eq
            (by field_simp; ring)
        have hdiv : 2 / (1 + Real.exp y) ≤ 4 * (1 + y ^ 2) ^ (-1 : ℝ) := by
          rwa [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact hdiv.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg y)) (by linarith))
          (by norm_num))
      have hyx : |y - x| ≤ 1 := by dsimp [y]; simpa using abs_le.mpr hξ
      have hcmp := hcmp_rpow y hyx
      have hΦx : (1 + x ^ 2) ^ (-s) < Φ x := (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).1
      calc
        |deriv (deriv g₁) y + deriv (deriv g₂) y|
            ≤ |deriv (deriv g₁) y| + |deriv (deriv g₂) y| := abs_add_le _ _
        _ ≤ 4 * (1 + y ^ 2) ^ (-s) + 4 * (1 + y ^ 2) ^ (-s) :=
            add_le_add (h1.trans hg₁_rpow) h2
        _ = 8 * (1 + y ^ 2) ^ (-s) := by ring
        _ ≤ 8 * (3 * (1 + x ^ 2) ^ (-s)) := mul_le_mul_of_nonneg_left hcmp (by norm_num)
        _ ≤ 30 * Φ x := by
            linarith [Real.rpow_pos_of_pos (by positivity : 0 < 1 + x ^ 2) (-s)]
  let g_in : ℝ → ℝ := fun z ↦ (Φ (x + z) - Φ x - deriv Φ x * z) * J z
  let h_out : ℝ → ℝ := fun z ↦ (Φ (x + z) - Φ x) * J z
  have hg_int : IntegrableOn g_in (Icc (-1 : ℝ) 1) volume :=
    integrableOn_taylor_mul_J hJ.integrableOn_mul_sq (contDiff_nonlocalCauchyTailMajorant s)
  have hh_int : IntegrableOn h_out {z : ℝ | 1 < |z|} volume :=
    integrableOn_diff_mul_J_tail (hJ.integrableOn_abs_ge hs le_rfl)
      (contDiff_nonlocalCauchyTailMajorant s).continuous.aestronglyMeasurable hbdd
  have hnear_le : |∫ z in Icc (-1 : ℝ) 1, g_in z| ≤ 30 * J₁ * Φ x := by
    have hΦ_pos : 0 < Φ x := lt_trans (Real.rpow_pos_of_pos (by positivity) _)
      (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).1
    have hmono : ∫ z in Icc (-1 : ℝ) 1, ‖g_in z‖ ≤
        ∫ z in Icc (-1 : ℝ) 1, (15 * Φ x) * (J z * z ^ 2) := by
      refine setIntegral_mono_on hg_int.norm (hJ.integrableOn_mul_sq.const_mul (15 * Φ x))
        measurableSet_Icc fun z hz ↦ ?_
      have htay := abs_taylor_second_le_of_abs_deriv2_le (contDiff_nonlocalCauchyTailMajorant s)
        hd2_bound hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
      calc
        |Φ (x + z) - Φ x - deriv Φ x * z| * J z
            ≤ ((30 * Φ x / 2) * z ^ 2) * J z := mul_le_mul_of_nonneg_right htay (hJ.nonneg z)
        _ = (15 * Φ x) * (J z * z ^ 2) := by ring
    calc
      |∫ z in Icc (-1 : ℝ) 1, g_in z| = ‖∫ z in Icc (-1 : ℝ) 1, g_in z‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in Icc (-1 : ℝ) 1, ‖g_in z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in Icc (-1 : ℝ) 1, (15 * Φ x) * (J z * z ^ 2) := hmono
      _ = (15 * Φ x) * ∫ z in Icc (-1 : ℝ) 1, J z * z ^ 2 := integral_const_mul _ _
      _ ≤ (15 * Φ x) * (2 * J₁) :=
          mul_le_mul_of_nonneg_left hJ.integral_mul_sq_le (by positivity)
      _ = 30 * J₁ * Φ x := by ring
  have hJ_out : IntegrableOn J {z : ℝ | 1 < |z|} volume :=
    (hJ.integrableOn_abs_ge hs le_rfl).mono_set fun z (hz : 1 < |z|) ↦ hz.le
  have hJ_int_one : ∫ z in {z : ℝ | 1 < |z|}, J z ≤ J₀ / s := by
    have h1 := setIntegral_mono_set (hJ.integrableOn_abs_ge hs le_rfl) (ae_of_all _ hJ.nonneg)
      (EventuallySubset.of_subset
        (show {z : ℝ | 1 < |z|} ⊆ {z : ℝ | 1 ≤ |z|} from fun z (hz : 1 < |z|) ↦ hz.le))
    have h2 := hJ.integral_abs_ge_le hs le_rfl
    rw [Real.one_rpow, mul_one] at h2
    exact h1.trans h2
  have hfar_le : |∫ z in {z : ℝ | 1 < |z|}, h_out z| ≤ (39 * J₀ / s) * Φ x := by
    have hΦ_pos : 0 < Φ x := lt_trans (Real.rpow_pos_of_pos (by positivity) _)
      (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).1
    rcases le_or_gt x 2 with hx2 | hx2
    · have hnorm_le : ∫ z in {z : ℝ | 1 < |z|}, ‖h_out z‖ ≤ ∫ z in {z : ℝ | 1 < |z|}, 3 * J z := by
        refine setIntegral_mono_on hh_int.norm (hJ_out.const_mul 3)
          (measurableSet_Ioi.preimage continuous_abs.measurable) fun z _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
        have hb1 : Φ (x + z) ≤ 3 := (nonlocalCauchyTailMajorant_bounds hs.le hs1 (x + z)).2.2.1
        have hb2 : Φ x ≤ 3 := (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).2.2.1
        have hp1 : 0 < Φ (x + z) := lt_trans (Real.rpow_pos_of_pos (by positivity) _)
          (nonlocalCauchyTailMajorant_bounds hs.le hs1 (x + z)).1
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (hJ.nonneg z)
      have h1 : |∫ z in {z : ℝ | 1 < |z|}, h_out z| ≤ 3 * (J₀ / s) := by
        rw [← Real.norm_eq_abs]
        calc
          ‖∫ z in {z : ℝ | 1 < |z|}, h_out z‖ ≤ ∫ z in {z : ℝ | 1 < |z|}, ‖h_out z‖ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ z in {z : ℝ | 1 < |z|}, 3 * J z := hnorm_le
          _ = 3 * ∫ z in {z : ℝ | 1 < |z|}, J z := integral_const_mul _ _
          _ ≤ 3 * (J₀ / s) := mul_le_mul_of_nonneg_left hJ_int_one (by norm_num)
      have h5 := hΦ_ge_fifth x hx2
      have hJ0s : 0 ≤ J₀ / s := div_nonneg hJ.J₀_pos.le hs.le
      calc
        |∫ z in {z : ℝ | 1 < |z|}, h_out z| ≤ 3 * (J₀ / s) := h1
        _ = 15 * (J₀ / s) * (1 / 5) := by ring
        _ ≤ 39 * (J₀ / s) * Φ x := by nlinarith
        _ = (39 * J₀ / s) * Φ x := by ring
    · let A₁ : Set ℝ := {z : ℝ | 1 < |z| ∧ |z| < x / 2}
      let A₂ : Set ℝ := {z : ℝ | x / 2 ≤ |z|}
      have hA₁_m : MeasurableSet A₁ :=
        (measurableSet_Ioi.preimage continuous_abs.measurable).inter
          (measurableSet_Iio.preimage continuous_abs.measurable)
      have hA₂_m : MeasurableSet A₂ := measurableSet_Ici.preimage continuous_abs.measurable
      have hunion : {z : ℝ | 1 < |z|} = A₁ ∪ A₂ := by
        ext z; simp only [A₁, A₂, mem_ofPred_eq, mem_union]
        exact ⟨fun h ↦ (lt_or_ge |z| (x / 2)).imp (fun hlt ↦ ⟨h, hlt⟩) id,
          fun h ↦ h.elim And.left fun hge ↦ (by linarith : 1 < x / 2).trans_le hge⟩
      have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
      have hh_A₁ : IntegrableOn h_out A₁ volume :=
        hh_int.mono_set (by rw [hunion]; exact subset_union_left)
      have hh_A₂ : IntegrableOn h_out A₂ volume :=
        hh_int.mono_set (by rw [hunion]; exact subset_union_right)
      have h_split : ∫ z in {z : ℝ | 1 < |z|}, ‖h_out z‖ =
          (∫ z in A₁, ‖h_out z‖) + ∫ z in A₂, ‖h_out z‖ := by
        rw [hunion, setIntegral_union hdisj hA₂_m hh_A₁.norm hh_A₂.norm]
      have hA₁_le : ∫ z in A₁, ‖h_out z‖ ≤ (15 * Φ x) * (J₀ / s) := by
        have hm : ∫ z in A₁, ‖h_out z‖ ≤ ∫ z in A₁, (15 * Φ x) * J z := by
          refine setIntegral_mono_on hh_A₁.norm
            ((hJ_out.mono_set (fun z (hz : z ∈ A₁) ↦ hz.1)).const_mul (15 * Φ x)) hA₁_m
            fun z hz ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
          have hxz_pos : x / 2 ≤ x + z := by linarith [(abs_lt.mp hz.2).1]
          have hΦ_xz : Φ (x + z) ≤ 5 * (1 + (x + z) ^ 2) ^ (-s) :=
            (nonlocalCauchyTailMajorant_bounds hs.le hs1 (x + z)).2.2.2 (by linarith)
          have hsq4 : (1 + x ^ 2) / 4 ≤ 1 + (x + z) ^ 2 := by
            have h1 : (x / 2) ^ 2 ≤ (x + z) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hxz_pos 2
            linarith
          have hr4 : (1 + (x + z) ^ 2) ^ (-s) ≤ 3 * (1 + x ^ 2) ^ (-s) := by
            have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hsq4 (by linarith : -s ≤ 0)
            have h4s : (4 : ℝ) ^ s ≤ 3 := by
              calc
                (4 : ℝ) ^ s ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
                _ = 2 := by
                  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
                    ← Real.rpow_mul zero_le_two, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
                _ ≤ 3 := by norm_num
            have hsp : ((1 + x ^ 2) / 4) ^ (-s) = (4 : ℝ) ^ s * (1 + x ^ 2) ^ (-s) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_neg_one (4 : ℝ), ← Real.rpow_mul (by norm_num),
                neg_one_mul, neg_neg, mul_comm]
            exact (hp.trans_eq hsp).trans
              (mul_le_mul_of_nonneg_right h4s (Real.rpow_nonneg (by positivity) _))
          have hΦ_x_hi : Φ x ≤ 5 * (1 + x ^ 2) ^ (-s) :=
            (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).2.2.2 (by linarith)
          have hΦ_x_lo : (1 + x ^ 2) ^ (-s) < Φ x :=
            (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).1
          have hp_xz : 0 < Φ (x + z) := lt_trans (Real.rpow_pos_of_pos (by positivity) _)
            (nonlocalCauchyTailMajorant_bounds hs.le hs1 (x + z)).1
          have hdiff : |Φ (x + z) - Φ x| ≤ 15 * Φ x :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_right hdiff (hJ.nonneg z)
        have hsubA : ∫ z in A₁, J z ≤ J₀ / s :=
          (setIntegral_mono_set hJ_out (ae_of_all _ hJ.nonneg)
            (EventuallySubset.of_subset fun _ (hz : _ ∈ A₁) ↦ hz.1)).trans
            hJ_int_one
        calc
          ∫ z in A₁, ‖h_out z‖ ≤ ∫ z in A₁, (15 * Φ x) * J z := hm
          _ = (15 * Φ x) * ∫ z in A₁, J z := integral_const_mul _ _
          _ ≤ (15 * Φ x) * (J₀ / s) := mul_le_mul_of_nonneg_left hsubA (by positivity)
      have hA₂_le : ∫ z in A₂, ‖h_out z‖ ≤ (24 * Φ x) * (J₀ / s) := by
        have hx2_one : 1 ≤ x / 2 := by linarith
        have hm : ∫ z in A₂, ‖h_out z‖ ≤ ∫ z in A₂, 3 * J z := by
          refine setIntegral_mono_on hh_A₂.norm
            ((hJ.integrableOn_abs_ge hs hx2_one).const_mul 3) hA₂_m fun z _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
          have hb1 : Φ (x + z) ≤ 3 := (nonlocalCauchyTailMajorant_bounds hs.le hs1 (x + z)).2.2.1
          have hb2 : Φ x ≤ 3 := (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).2.2.1
          have hp1 : 0 < Φ (x + z) := lt_trans (Real.rpow_pos_of_pos (by positivity) _)
            (nonlocalCauchyTailMajorant_bounds hs.le hs1 (x + z)).1
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (hJ.nonneg z)
        have htail_x2 := hJ.integral_abs_ge_le hs hx2_one
        have hrpow_cmp : 1 / (x / 2) ^ (2 * s) ≤ 8 * Φ x := by
          have h1x : 1 + x ^ 2 ≤ 2 * x ^ 2 := by nlinarith
          have hp1 : (2 * x ^ 2) ^ (-s) ≤ (1 + x ^ 2) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1x (by linarith)
          have hp2 : (2 * x ^ 2) ^ (-s) = (2 : ℝ) ^ (-s) / x ^ (2 * s) := by
            rw [Real.mul_rpow zero_le_two (sq_nonneg x), ← Real.rpow_natCast x 2,
              ← Real.rpow_mul (by linarith : 0 ≤ x), Nat.cast_ofNat,
              show (2 : ℝ) * (-s) = -(2 * s) by ring, Real.rpow_neg (by linarith : 0 ≤ x),
              div_eq_mul_inv]
          have hdiv2 : 1 / (x / 2) ^ (2 * s) = (2 : ℝ) ^ (2 * s) / x ^ (2 * s) := by
            rw [Real.div_rpow (by linarith) zero_le_two, one_div, inv_div, div_eq_mul_inv]
          have h8 : (2 : ℝ) ^ (2 * s) ≤ 8 * (2 : ℝ) ^ (-s) := by
            have h3s : (2 : ℝ) ^ (3 * s) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have hmul : (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ (3 * s) * (2 : ℝ) ^ (-s) := by
              rw [← Real.rpow_add two_pos, show 3 * s + -s = 2 * s by ring]
            rw [hmul]
            exact mul_le_mul_of_nonneg_right (h3s.trans_eq (by norm_num))
              (Real.rpow_nonneg zero_le_two _)
          have hΦ_lo : (1 + x ^ 2) ^ (-s) < Φ x :=
            (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).1
          rw [hdiv2]
          calc
            (2 : ℝ) ^ (2 * s) / x ^ (2 * s) ≤ (8 * (2 : ℝ) ^ (-s)) / x ^ (2 * s) :=
              div_le_div_of_nonneg_right h8 (Real.rpow_nonneg (by linarith) _)
            _ = 8 * ((2 : ℝ) ^ (-s) / x ^ (2 * s)) := by ring
            _ ≤ 8 * (1 + x ^ 2) ^ (-s) :=
              mul_le_mul_of_nonneg_left (hp2 ▸ hp1) (by norm_num)
            _ ≤ 8 * Φ x := mul_le_mul_of_nonneg_left hΦ_lo.le (by norm_num)
        calc
          ∫ z in A₂, ‖h_out z‖ ≤ ∫ z in A₂, 3 * J z := hm
          _ = 3 * ∫ z in A₂, J z := integral_const_mul _ _
          _ ≤ 3 * (J₀ / (s * (x / 2) ^ (2 * s))) :=
              mul_le_mul_of_nonneg_left htail_x2 (by norm_num)
          _ = 3 * (J₀ / s) * (1 / (x / 2) ^ (2 * s)) := by ring
          _ ≤ 3 * (J₀ / s) * (8 * Φ x) :=
              mul_le_mul_of_nonneg_left hrpow_cmp (mul_nonneg (by norm_num)
                (div_nonneg hJ.J₀_pos.le hs.le))
          _ = (24 * Φ x) * (J₀ / s) := by ring
      rw [← Real.norm_eq_abs]
      calc
        ‖∫ z in {z : ℝ | 1 < |z|}, h_out z‖ ≤ ∫ z in {z : ℝ | 1 < |z|}, ‖h_out z‖ :=
          norm_integral_le_integral_norm _
        _ = (∫ z in A₁, ‖h_out z‖) + ∫ z in A₂, ‖h_out z‖ := h_split
        _ ≤ (15 * Φ x) * (J₀ / s) + (24 * Φ x) * (J₀ / s) := add_le_add hA₁_le hA₂_le
        _ = (39 * J₀ / s) * Φ x := by ring
  refine (abs_add_le _ _).trans ?_
  calc
    |∫ z in Icc (-1 : ℝ) 1, g_in z| + |∫ z in {z : ℝ | 1 < |z|}, h_out z|
        ≤ 30 * J₁ * Φ x + (39 * J₀ / s) * Φ x := add_le_add hnear_le hfar_le
    _ = C_Φ * Φ x := by dsimp [C_Φ]; ring

end TailMajorant

end PaperLib.NonlocalCombustion
