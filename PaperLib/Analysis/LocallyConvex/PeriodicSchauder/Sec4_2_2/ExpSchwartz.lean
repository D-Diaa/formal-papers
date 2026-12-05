/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Schauder Bases and $\mathcal{S}_E(\mathbb{R}_{>0})$

This module provides:
1. General Schauder basis predicates (`IsBiorthogonalSystem`, `IsUnconditionalSchauderBasis`,
   `IsAbsoluteSchauderBasis`), continuous linear equivalence invariance (`map_equiv`), and
   strong-dual transpose equivalences (`StrongDual.precompCLE`,
   `IsUnconditionalSchauderBasis.map_strongDualEquiv`).
2. The exponentially decaying Schwartz space `ExpSchwartzPosReal` ($\mathcal{S}_E(\mathbb{R}_{>0})$)
   in logarithmic coordinates, its Fréchet and barrelled locally convex structure, multiplicative
   dilations `dilateCLM`, difference operator `diffOpCLM`, closed embedding `ofLogSupportedInCLM`
   from `𝓓_{L}(ℝ, ℂ)`, continuous inclusion `toSchwartzLogCLM` into `𝓢(ℝ, ℂ)`, and the entire
   Mellin transform `mellin` with positive-real integral representation, dilation/difference
   equivariance, and rapid decay along the imaginary axis.

## Main declarations

- `PeriodicSchauder.Sec4_2_2.IsBiorthogonalSystem`,
  `PeriodicSchauder.Sec4_2_2.IsUnconditionalSchauderBasis`,
  `PeriodicSchauder.Sec4_2_2.IsAbsoluteSchauderBasis`,
  `PeriodicSchauder.Sec4_2_2.StrongDual.precompCLE`,
  `PeriodicSchauder.Sec4_2_2.IsUnconditionalSchauderBasis.map_equiv`,
  `PeriodicSchauder.Sec4_2_2.IsAbsoluteSchauderBasis.map_equiv`,
  `PeriodicSchauder.Sec4_2_2.IsUnconditionalSchauderBasis.map_strongDualEquiv`
- `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.evalPos`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.seminorm`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.withSeminorms`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.dilateCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.seminorm_dilateCLM_le`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.diffOpCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.ofLogSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.range_ofLogSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.isClosedEmbedding_ofLogSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.toSchwartzLogCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.injective_toSchwartzLogCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.seminorm_toSchwartzLogCLM_le`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.mellin`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.mellin_eq_posReal_integral`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.differentiable_mellin`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.mellin_dilateCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.mellin_diffOpCLM`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.norm_mellin_imagAxis_le`,
  `PeriodicSchauder.Sec4_2_2.ExpSchwartzPosReal.mellin_imagAxis_rapid_decay`
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators BoundedContinuousFunction ContDiff Distributions ENNReal NNReal
  SchwartzMap TopologicalSpace

namespace PeriodicSchauder.Sec4_2_2

/-! ### 1. General Schauder basis predicates and strong-dual transpose equivalences -/

section SchauderBasis

/-- A pair `(e, a)` of vectors `e : ι → E` and continuous functionals `a : ι → StrongDual 𝕜 E`
is a **biorthogonal system** if `a i (e j) = 1` when `i = j` and `0` otherwise. -/
@[nolint defsWithUnderscore]
def IsBiorthogonalSystem {𝕜 E ι : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    (e : ι → E) (a : ι → StrongDual 𝕜 E) : Prop :=
  ∀ i j : ι, a i (e j) = @ite _ (i = j) (Classical.dec _) 1 0

/-- A pair `(e, a)` is an **unconditional Schauder basis** of `E` if `(e, a)` is biorthogonal and
every `x : E` is the unconditional sum `∑' i, a i x • e i`. -/
@[nolint defsWithUnderscore]
def IsUnconditionalSchauderBasis {𝕜 E ι : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    (e : ι → E) (a : ι → StrongDual 𝕜 E) : Prop :=
  IsBiorthogonalSystem e a ∧ ∀ x : E, HasSum (fun i ↦ a i x • e i) x

/-- A pair `(e, a)` is an **absolute Schauder basis** of `E` if it is an unconditional Schauder
basis and for every continuous seminorm `p` on `E` and every `x : E`,
`∑' i, ‖a i x‖ * p (e i) < ∞`. -/
@[nolint defsWithUnderscore]
def IsAbsoluteSchauderBasis {𝕜 E ι : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (e : ι → E) (a : ι → StrongDual 𝕜 E) : Prop :=
  IsUnconditionalSchauderBasis e a ∧
    ∀ p : Seminorm 𝕜 E, Continuous p → ∀ x : E, Summable (fun i ↦ ‖a i x‖ * p (e i))

/-- Characterize `IsBiorthogonalSystem` with any `DecidableEq ι` instance. -/
theorem isBiorthogonalSystem_iff {𝕜 E ι : Type*} [DecidableEq ι] [Semiring 𝕜]
    [TopologicalSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    {e : ι → E} {a : ι → StrongDual 𝕜 E} :
    IsBiorthogonalSystem e a ↔ ∀ i j : ι, a i (e j) = if i = j then 1 else 0 := by
  refine forall₂_congr fun i j ↦ ?_; by_cases h : i = j <;> simp [h]

/-- Invariance of an unconditional Schauder basis under a continuous linear equivalence. -/
theorem IsUnconditionalSchauderBasis.map_equiv {𝕜 E F ι : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    {b : ι → E} {c : ι → StrongDual 𝕜 E}
    (h : IsUnconditionalSchauderBasis b c) (e : E ≃L[𝕜] F) :
    IsUnconditionalSchauderBasis
      (fun i ↦ e (b i)) (fun i ↦ (c i).comp e.symm.toContinuousLinearMap) := by
  refine ⟨fun i j ↦ ?_, fun y ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using h.1 i j
  · simpa only [ContinuousLinearEquiv.coe_coe, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.comp_apply] using e.toContinuousLinearMap.hasSum (h.2 (e.symm y))

/-- Invariance of an absolute Schauder basis under a continuous linear equivalence. -/
theorem IsAbsoluteSchauderBasis.map_equiv {𝕜 E F ι : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {b : ι → E} {c : ι → StrongDual 𝕜 E}
    (h : IsAbsoluteSchauderBasis b c) (e : E ≃L[𝕜] F) :
    IsAbsoluteSchauderBasis
      (fun i ↦ e (b i)) (fun i ↦ (c i).comp e.symm.toContinuousLinearMap) :=
  ⟨h.1.map_equiv e, fun p hp y ↦ by
    have hsum := h.2 (p.comp e.toLinearMap) (hp.comp e.continuous) (e.symm y)
    exact hsum.congr fun _ ↦ rfl⟩

/-- Strong-dual transpose equivalence `e^* : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E` induced by a
continuous linear equivalence `e : E ≃L[𝕜] F`. -/
@[nolint defsWithUnderscore]
def StrongDual.precompCLE {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E where
  toLinearEquiv :=
    { toFun := ContinuousLinearMap.precomp 𝕜 e.toContinuousLinearMap
      invFun := ContinuousLinearMap.precomp 𝕜 e.symm.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl
      left_inv := fun _ ↦ by ext y; simp
      right_inv := fun _ ↦ by ext x; simp }
  continuous_toFun := (ContinuousLinearMap.precomp 𝕜 e.toContinuousLinearMap).continuous
  continuous_invFun := (ContinuousLinearMap.precomp 𝕜 e.symm.toContinuousLinearMap).continuous

@[simp]
theorem StrongDual.precompCLE_apply {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (u : StrongDual 𝕜 F) :
    StrongDual.precompCLE e u = u.comp e.toContinuousLinearMap := rfl

@[simp]
theorem StrongDual.precompCLE_symm_apply {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (u : StrongDual 𝕜 E) :
    (StrongDual.precompCLE e).symm u = u.comp e.symm.toContinuousLinearMap := rfl

/-- Transport of an unconditional Schauder basis on `StrongDual 𝕜 F` along the strong-dual
transpose equivalence `StrongDual.precompCLE e`. -/
theorem IsUnconditionalSchauderBasis.map_strongDualEquiv {𝕜 E F ι : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {b : ι → StrongDual 𝕜 F} {c : ι → StrongDual 𝕜 (StrongDual 𝕜 F)}
    (h : IsUnconditionalSchauderBasis b c) (e : E ≃L[𝕜] F) :
    IsUnconditionalSchauderBasis
      (fun i ↦ (b i).comp e.toContinuousLinearMap)
      (fun i ↦ (c i).comp (StrongDual.precompCLE e).symm.toContinuousLinearMap) :=
  h.map_equiv (StrongDual.precompCLE e)

end SchauderBasis

/-! ### 2. Shared analytic helpers for completeness, smooth series, and summability -/

section Helpers

/-- Smoothness and derivative identification from uniform convergence of all iterated derivatives
on `ℝ`. -/
theorem contDiff_of_tendsto_iteratedDeriv {u : ℕ → ℝ → ℂ}
    (hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n)) {g : ℕ → ℝ →ᵇ ℂ}
    (hlim : ∀ k : ℕ, TendstoUniformlyOn (fun n x ↦ iteratedDeriv k (u n) x) (g k) atTop Set.univ) :
    ContDiff ℝ (⊤ : ℕ∞) (g 0) ∧ ∀ k : ℕ, iteratedDeriv k (g 0) = g k := by
  have hderiv : ∀ k x, HasDerivAt (g k) (g (k + 1) x) x := fun k x ↦
    hasDerivAt_of_tendstoUniformlyOn isOpen_univ (hlim (k + 1)) (.of_forall fun n y _ ↦ by
      rw [iteratedDeriv_succ]
      have hcd : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (u n) := (hu n).of_le (by simp)
      exact (hcd.differentiable_iteratedDeriv k
        (by exact_mod_cast Nat.lt_succ_self k) y).hasDerivAt)
      (fun y _ ↦ (hlim k).tendsto_at (mem_univ y)) (mem_univ x)
  have hiter : ∀ k : ℕ, iteratedDeriv k (g 0) = g k := fun k ↦ by
    induction k with
    | zero => ext x; simp
    | succ k ih => ext x; rw [iteratedDeriv_succ, ih]; exact (hderiv k x).deriv
  have hstep : ∀ n k : ℕ, ContDiff ℝ n (g k) := fun n ↦ by
    induction n with
    | zero => intro k; exact contDiff_zero.2 (g k).continuous
    | succ n ih =>
      intro k
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hderiv k x).differentiableAt, by simp, ?_⟩
      rw [show deriv (g k) = g (k + 1) from funext fun x ↦ (hderiv k x).deriv]
      exact ih (k + 1)
  exact ⟨contDiff_infty.2 fun n ↦ hstep n 0, hiter⟩

/-- Smoothness and termwise differentiation of a shift series `u ↦ ∑' i, F (u + c i)` under local
uniform summable bounds on all derivatives. -/
theorem contDiff_tsum_shift {ι : Type*} {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (c : ι → ℝ)
    (hbd : ∀ (j : ℕ) (R : ℝ), 0 ≤ R →
      ∃ b : ι → ℝ, Summable b ∧ ∀ i u, |u| ≤ R → ‖iteratedDeriv j F (u + c i)‖ ≤ b i) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ ∑' i, F (u + c i)) ∧
      ∀ j u, iteratedDeriv j (fun v ↦ ∑' i, F (v + c i)) u =
        ∑' i, iteratedDeriv j F (u + c i) := by
  have hd : ∀ j x, HasDerivAt (fun v ↦ ∑' i, iteratedDeriv j F (v + c i))
      (∑' i, iteratedDeriv (j + 1) F (x + c i)) x := fun j x ↦ by
    obtain ⟨b₁, hb₁, hle₁⟩ := hbd (j + 1) (|x| + 1) (by positivity)
    obtain ⟨b₀, hb₀, hle₀⟩ := hbd j |x| (abs_nonneg x)
    refine hasDerivAt_tsum_of_isPreconnected hb₁ Metric.isOpen_ball (convex_ball x 1).isPreconnected
      (fun i y _ ↦ ?_) (fun i y hy ↦ hle₁ i y ?_) (Metric.mem_ball_self zero_lt_one)
      (Summable.of_norm_bounded hb₀ fun i ↦ hle₀ i x le_rfl) (Metric.mem_ball_self zero_lt_one)
    · have hcd : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) F := hF.of_le (by simp)
      have h1 : HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F (y + c i)) (y + c i) := by
        rw [iteratedDeriv_succ]
        exact (hcd.differentiable_iteratedDeriv j
          (by exact_mod_cast Nat.lt_succ_self j) _).hasDerivAt
      have hadd : HasDerivAt (fun v : ℝ ↦ v + c i) 1 y := by
        simpa using (hasDerivAt_id y).add_const (c i)
      simpa [Function.comp_def, one_smul] using h1.scomp y hadd
    · rw [Metric.mem_ball, Real.dist_eq] at hy
      linarith [abs_sub_abs_le_abs_sub y x]
  have hiter : ∀ j u, iteratedDeriv j (fun v ↦ ∑' i, F (v + c i)) u =
      ∑' i, iteratedDeriv j F (u + c i) := fun j ↦ by
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [iteratedDeriv_succ, show iteratedDeriv j _ = _ from funext ih]
      exact (hd j u).deriv
  have hstep : ∀ n j : ℕ, ContDiff ℝ n (fun u ↦ ∑' i, iteratedDeriv j F (u + c i)) := fun n ↦ by
    induction n with
    | zero => intro j; exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦
        (hd j x).continuousAt)
    | succ n ih =>
      intro j
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hd j x).differentiableAt, by simp, ?_⟩
      rw [show deriv _ = _ from funext fun x ↦ (hd j x).deriv]
      exact ih (j + 1)
  exact ⟨contDiff_infty.2 fun n ↦ by simpa using hstep n 0, hiter⟩

/-- Uniform convergence on `Set.univ` from convergence in `ℝ →ᵇ ℂ`. -/
theorem tendstoUniformlyOn_of_tendsto_bcf {F : ℕ → ℝ →ᵇ ℂ} {G : ℝ →ᵇ ℂ}
    (h : Tendsto F atTop (𝓝 G)) :
    TendstoUniformlyOn (fun n x ↦ F n x) G atTop Set.univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
  exact Filter.eventually_atTop.2 ⟨N, fun n hn x _ ↦ by
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist x (f := F n) (g := G)).trans_lt (hN n hn)⟩

/-- Summability of `(1 + m^2)⁻¹` over `ℤ`. -/
theorem summable_inv_one_add_sq_int : Summable (fun m : ℤ ↦ ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by
    have hp := Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)
    have h0 : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.1 hn]
    refine (hp.add h0).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]; exact inv_anti₀ (by positivity) (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa [neg_sq] using hnat⟩

/-- Tail convergence of a summable real series over finite-set complements. -/
theorem tendsto_tail_compl {ι : Type*} {f : ι → ℝ} (hf : Summable f) :
    Tendsto (fun s : Finset ι ↦ ∑' i : ↑((s : Set ι)ᶜ), f i.1) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := ∑' i : ι, f i)).sub hf.hasSum
  rw [sub_self] at h1
  exact h1.congr fun s ↦ by linarith [hf.sum_add_tsum_compl (s := s)]

private lemma integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp u) (Iic 0) volume := by
    simpa [one_mul] using integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hneg.congr_fun (fun u hu ↦ by simp [abs_of_nonpos hu]) measurableSet_Iic,
    hpos.congr_fun (fun u hu ↦ by simp [abs_of_pos hu]) measurableSet_Ioi⟩

private lemma integral_exp_neg_abs : ∫ u : ℝ, Real.exp (-|u|) = 2 := by
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_exp_neg_abs.integrableOn integrable_exp_neg_abs.integrableOn]
  have h1 : ∫ u in Iic (0 : ℝ), Real.exp (-|u|) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun u : ℝ ↦ Real.exp (1 * u))
      (fun u hu ↦ by simp [abs_of_nonpos hu]), integral_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0]
    norm_num
  have h2 : ∫ u in Ioi (0 : ℝ), Real.exp (-|u|) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u))
      (fun u hu ↦ by simp [abs_of_pos hu]), integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0]
    norm_num
  linarith

end Helpers

/-! ### 3. Exponentially decaying Schwartz space $\mathcal{S}_E(\mathbb{R}_{>0})$ -/

section ExpSchwartzPosRealSection

/-- The exponentially decaying Schwartz space $\mathcal{S}_E(\mathbb{R}_{>0})$ in logarithmic
coordinates: smooth `logFun : ℝ → ℂ` with `exp(N |u|) ‖iteratedDeriv k logFun u‖` bounded for all
`k, N : ℕ`. -/
@[ext, nolint defsWithUnderscore]
structure ExpSchwartzPosReal where
  /-- The logarithmic pullback $F(u) = f(e^u)$. -/
  logFun : ℝ → ℂ
  /-- Infinite smoothness of `logFun` on `ℝ`. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) logFun
  /-- Exponential decay of every derivative of `logFun`. -/
  decay' : ∀ k N : ℕ, ∃ C : ℝ, ∀ u : ℝ,
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k logFun u‖ ≤ C

attribute [nolint defsWithUnderscore] ExpSchwartzPosReal.logFun

namespace ExpSchwartzPosReal

/-- Evaluation of `f : ExpSchwartzPosReal` on $\mathbb{R}_{>0}$ (extended by `0` on `t ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def evalPos (f : ExpSchwartzPosReal) (t : ℝ) : ℂ :=
  if 0 < t then f.logFun (Real.log t) else 0

@[simp]
lemma evalPos_of_pos (f : ExpSchwartzPosReal) {t : ℝ} (ht : 0 < t) :
    f.evalPos t = f.logFun (Real.log t) := by simp [evalPos, ht]

lemma smooth (f : ExpSchwartzPosReal) (k : ℕ) : ContDiff ℝ k f.logFun :=
  f.smooth'.of_le (mod_cast le_top)

/-- Weighted `k`-th derivative `u ↦ exp(N |u|) * f^{(k)}(u)` in `ℝ →ᵇ ℂ`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedDerivBCF (k N : ℕ) (f : ExpSchwartzPosReal) : ℝ →ᵇ ℂ :=
  let hC := f.decay' k N
  BoundedContinuousFunction.mkOfBound
    ⟨fun u ↦ (Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logFun u,
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).mul
        ((f.smooth k).continuous_iteratedDeriv k le_rfl)⟩
    (2 * max hC.choose 0) fun u v ↦ by
      have hpt : ∀ w, ‖(Real.exp ((N : ℝ) * |w|) : ℂ) * iteratedDeriv k f.logFun w‖ ≤
          max hC.choose 0 := fun w ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hC.choose_spec w).trans (le_max_left _ _)
      rw [dist_eq_norm]
      calc ‖(Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logFun u -
              (Real.exp ((N : ℝ) * |v|) : ℂ) * iteratedDeriv k f.logFun v‖
          ≤ ‖(Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logFun u‖ +
              ‖(Real.exp ((N : ℝ) * |v|) : ℂ) * iteratedDeriv k f.logFun v‖ := norm_sub_le _ _
        _ ≤ max hC.choose 0 + max hC.choose 0 := add_le_add (hpt u) (hpt v)
        _ = 2 * max hC.choose 0 := by ring

@[simp]
lemma weightedDerivBCF_apply (k N : ℕ) (f : ExpSchwartzPosReal) (u : ℝ) :
    weightedDerivBCF k N f u = (Real.exp ((N : ℝ) * |u|) : ℂ) * iteratedDeriv k f.logFun u := rfl

@[nolint defsWithUnderscore]
instance : Zero ExpSchwartzPosReal where
  zero := ⟨0, contDiff_const, fun _ _ ↦ ⟨0, fun _ ↦ by simp⟩⟩

@[nolint defsWithUnderscore]
instance : Add ExpSchwartzPosReal where
  add f g :=
    ⟨f.logFun + g.logFun, f.smooth'.add g.smooth', fun k N ↦ by
      obtain ⟨C₁, h₁⟩ := f.decay' k N; obtain ⟨C₂, h₂⟩ := g.decay' k N
      refine ⟨C₁ + C₂, fun u ↦ ?_⟩
      rw [iteratedDeriv_add (𝕜 := ℝ) (n := k) (f.smooth k).contDiffAt (g.smooth k).contDiffAt]
      calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logFun u + iteratedDeriv k g.logFun u‖
          ≤ Real.exp ((N : ℝ) * |u|) *
              (‖iteratedDeriv k f.logFun u‖ + ‖iteratedDeriv k g.logFun u‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
        _ ≤ C₁ + C₂ := by rw [mul_add]; exact add_le_add (h₁ u) (h₂ u)⟩

@[nolint defsWithUnderscore]
instance : Neg ExpSchwartzPosReal where
  neg f := ⟨-f.logFun, f.smooth'.neg, fun k N ↦ by
    obtain ⟨C, h⟩ := f.decay' k N
    exact ⟨C, fun u ↦ by rw [iteratedDeriv_neg, norm_neg]; exact h u⟩⟩

@[nolint defsWithUnderscore]
instance : Sub ExpSchwartzPosReal where sub f g := f + (-g)

@[nolint defsWithUnderscore]
instance : SMul ℂ ExpSchwartzPosReal where
  smul c f := ⟨c • f.logFun, f.smooth'.const_smul c, fun k N ↦ by
    obtain ⟨C, h⟩ := f.decay' k N
    refine ⟨‖c‖ * C, fun u ↦ ?_⟩
    rw [iteratedDeriv_const_smul_field, norm_smul]
    calc Real.exp ((N : ℝ) * |u|) * (‖c‖ * ‖iteratedDeriv k f.logFun u‖)
        = ‖c‖ * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logFun u‖) := by ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (h u) (norm_nonneg c)⟩

@[nolint defsWithUnderscore]
instance : SMul ℝ ExpSchwartzPosReal where smul r f := (r : ℂ) • f

@[simp] lemma logFun_zero : (0 : ExpSchwartzPosReal).logFun = 0 := rfl

@[simp] lemma logFun_add (f g : ExpSchwartzPosReal) : (f + g).logFun = f.logFun + g.logFun := rfl

@[simp] lemma logFun_neg (f : ExpSchwartzPosReal) : (-f).logFun = -f.logFun := rfl

@[simp] lemma logFun_sub (f g : ExpSchwartzPosReal) : (f - g).logFun = f.logFun - g.logFun := by
  change f.logFun + -g.logFun = f.logFun - g.logFun; rw [sub_eq_add_neg]

@[simp] lemma logFun_smul (c : ℂ) (f : ExpSchwartzPosReal) :
    (c • f).logFun = c • f.logFun := rfl

@[simp] lemma logFun_real_smul (r : ℝ) (f : ExpSchwartzPosReal) :
    (r • f).logFun = r • f.logFun := by
  ext u; change (r : ℂ) * f.logFun u = r • f.logFun u; rw [Complex.real_smul]

@[nolint defsWithUnderscore]
instance : AddCommGroup ExpSchwartzPosReal where
  add_assoc _ _ _ := by ext u; simp [add_assoc]
  zero_add _ := by ext u; simp
  add_zero _ := by ext u; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext u; simp
  add_comm _ _ := by ext u; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

@[nolint defsWithUnderscore]
instance : Module ℂ ExpSchwartzPosReal where
  one_smul _ := by ext u; simp
  mul_smul _ _ _ := by ext u; simp [mul_assoc]
  smul_zero _ := by ext u; simp
  smul_add _ _ _ := by ext u; simp [mul_add]
  add_smul _ _ _ := by ext u; simp [add_mul]
  zero_smul _ := by ext u; simp

@[nolint defsWithUnderscore]
instance : Module ℝ ExpSchwartzPosReal where
  one_smul _ := by ext u; simp
  mul_smul _ _ _ := by ext u; simp [mul_assoc]
  smul_zero _ := by ext u; simp
  smul_add _ _ _ := by ext u; simp [smul_add]
  add_smul _ _ _ := by ext u; simp [add_mul, Complex.real_smul]
  zero_smul _ := by ext u; simp

@[nolint defsWithUnderscore]
instance : IsScalarTower ℝ ℂ ExpSchwartzPosReal where
  smul_assoc _ _ _ := by ext u; simp [Complex.real_smul, mul_assoc]

@[nolint defsWithUnderscore]
instance : SMulCommClass ℝ ℂ ExpSchwartzPosReal where
  smul_comm _ _ _ := by ext u; simp [Complex.real_smul]; ring

/-- Weighted derivative linear map `ExpSchwartzPosReal →ₗ[ℂ] (ℝ →ᵇ ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedDerivLM (k N : ℕ) : ExpSchwartzPosReal →ₗ[ℂ] (ℝ →ᵇ ℂ) where
  toFun := weightedDerivBCF k N
  map_add' f g := by
    ext u
    simp only [weightedDerivBCF_apply, logFun_add, FunLike.coe_add, Pi.add_apply]
    rw [iteratedDeriv_add (𝕜 := ℝ) (n := k) (f.smooth k).contDiffAt (g.smooth k).contDiffAt,
      mul_add]
  map_smul' c f := by
    ext u
    simp only [weightedDerivBCF_apply, logFun_smul, RingHom.id_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring

/-- Generating `(k, N)`-th `ℂ`-seminorm on `ExpSchwartzPosReal`:
`seminorm k N f = sup_{u ∈ ℝ} exp(N |u|) ‖f^{(k)}(u)‖`. -/
@[nolint defsWithUnderscore]
noncomputable def seminorm (k N : ℕ) : Seminorm ℂ ExpSchwartzPosReal :=
  (normSeminorm ℂ (ℝ →ᵇ ℂ)).comp (weightedDerivLM k N)

lemma seminorm_apply (k N : ℕ) (f : ExpSchwartzPosReal) :
    seminorm k N f = ‖weightedDerivBCF k N f‖ := rfl

lemma le_seminorm (k N : ℕ) (f : ExpSchwartzPosReal) (u : ℝ) :
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logFun u‖ ≤ seminorm k N f := by
  rw [seminorm_apply]
  have h := (weightedDerivBCF k N f).norm_coe_le_norm u
  simpa only [weightedDerivBCF_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] using h

lemma seminorm_le_bound (k N : ℕ) (f : ExpSchwartzPosReal) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℝ, Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logFun u‖ ≤ C) :
    seminorm k N f ≤ C := by
  rw [seminorm_apply, BoundedContinuousFunction.norm_le hC]
  intro u
  simpa only [weightedDerivBCF_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] using h u

/-- Product linear embedding defining the Fréchet uniformity on `ExpSchwartzPosReal`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedDerivPiLM : ExpSchwartzPosReal →ₗ[ℂ] (ℕ × ℕ → (ℝ →ᵇ ℂ)) where
  toFun f p := weightedDerivBCF p.1 p.2 f
  map_add' f g := funext fun p ↦ (weightedDerivLM p.1 p.2).map_add f g
  map_smul' c f := funext fun p ↦ (weightedDerivLM p.1 p.2).map_smul c f

@[nolint defsWithUnderscore]
noncomputable instance : UniformSpace ExpSchwartzPosReal :=
  UniformSpace.comap weightedDerivPiLM inferInstance

@[nolint defsWithUnderscore]
instance : IsUniformAddGroup ExpSchwartzPosReal :=
  IsUniformAddGroup.comap weightedDerivPiLM.toAddMonoidHom

/-- The topology of `ExpSchwartzPosReal` is generated by `fun p : ℕ × ℕ ↦ seminorm p.1 p.2`. -/
theorem withSeminorms : WithSeminorms (fun p : ℕ × ℕ ↦ seminorm p.1 p.2) := by
  have hpi := withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ × ℕ ↦ ℝ →ᵇ ℂ)
    fun _ ↦ norm_withSeminorms ℂ _
  have hind := weightedDerivPiLM.withSeminorms_induced
    (hpi.congr_equiv (Equiv.sigmaPUnit (ℕ × ℕ)).symm)
  convert hind using 1; ext ⟨k, N⟩ f; rfl

@[nolint defsWithUnderscore]
instance instContinuousSMulComplex : ContinuousSMul ℂ ExpSchwartzPosReal :=
  withSeminorms.continuousSMul

@[nolint defsWithUnderscore]
instance instContinuousSMulReal : ContinuousSMul ℝ ExpSchwartzPosReal :=
  IsScalarTower.continuousSMul ℂ

@[nolint defsWithUnderscore]
instance instLocallyConvexSpace : LocallyConvexSpace ℝ ExpSchwartzPosReal :=
  withSeminorms.toLocallyConvexSpace

@[nolint defsWithUnderscore]
instance instT2Space : T2Space ExpSchwartzPosReal :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h ↦ by
    ext u; simpa [weightedDerivPiLM] using congrArg (fun F : ℝ →ᵇ ℂ ↦ F u) (congrFun h (0, 0))⟩

@[nolint defsWithUnderscore]
instance instCompleteSpace : CompleteSpace ExpSchwartzPosReal := by
  have hclosed : IsClosed (Set.range weightedDerivPiLM) := by
    refine IsSeqClosed.isClosed fun seq g hmem hlim ↦ ?_
    choose u hu using hmem
    have hlim' : ∀ k N : ℕ, Tendsto (fun n ↦ weightedDerivBCF k N (u n)) atTop (𝓝 (g (k, N))) :=
      fun k N ↦ ((continuous_apply (k, N)).continuousAt.tendsto.comp hlim).congr fun n ↦ by
        simp [← hu n, weightedDerivPiLM]
    have hunif : ∀ k : ℕ, TendstoUniformlyOn (fun n x ↦ iteratedDeriv k (u n).logFun x)
        (g (k, 0)) atTop Set.univ := fun k ↦ by
      simpa using tendstoUniformlyOn_of_tendsto_bcf (hlim' k 0)
    obtain ⟨hsmooth, hiter⟩ := contDiff_of_tendsto_iteratedDeriv (fun n ↦ (u n).smooth') hunif
    have hrel : ∀ (k N : ℕ) (x : ℝ),
        (Real.exp ((N : ℝ) * |x|) : ℂ) * g (k, 0) x = g (k, N) x := fun k N x ↦
      tendsto_nhds_unique
        (tendsto_const_nhds.mul ((hunif k).tendsto_at (mem_univ x)))
        ((tendstoUniformlyOn_of_tendsto_bcf (hlim' k N)).tendsto_at (mem_univ x))
    refine ⟨⟨g (0, 0), hsmooth, fun k N ↦ ⟨‖g (k, N)‖, fun x ↦ ?_⟩⟩,
      funext fun ⟨k, N⟩ ↦ by
        ext x; change (Real.exp ((N : ℝ) * |x|) : ℂ) * iteratedDeriv k (g (0, 0)) x = g (k, N) x
        rw [hiter k, hrel k N x]⟩
    rw [hiter k]
    have hx := (g (k, N)).norm_coe_le_norm x
    rwa [← hrel k N x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hx
  exact (completeSpace_iff_isComplete_range (IsUniformInducing.mk (f := weightedDerivPiLM) rfl)).2
    hclosed.isComplete

@[nolint defsWithUnderscore]
instance instIsFrechetSpace : IsFrechetSpace ℂ ExpSchwartzPosReal :=
  IsFrechetSpace.of_withSeminorms withSeminorms

@[nolint defsWithUnderscore]
instance instBarrelledSpace : BarrelledSpace ℂ ExpSchwartzPosReal :=
  IsFrechetSpace.barrelledSpace

/-- Euler differential operator `f ↦ (u ↦ f'(u))` on `ExpSchwartzPosReal`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerDeriv (f : ExpSchwartzPosReal) : ExpSchwartzPosReal where
  logFun := deriv f.logFun
  smooth' := (contDiff_infty_iff_deriv.1 f.smooth').2
  decay' k N :=
    let ⟨C, hC⟩ := f.decay' (k + 1) N
    ⟨C, fun u ↦ by rw [← iteratedDeriv_succ']; exact hC u⟩

@[simp]
lemma logFun_eulerDeriv (f : ExpSchwartzPosReal) : (eulerDeriv f).logFun = deriv f.logFun := rfl

lemma logFun_iterate_eulerDeriv (k : ℕ) (f : ExpSchwartzPosReal) :
    (eulerDeriv^[k] f).logFun = iteratedDeriv k f.logFun := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', logFun_eulerDeriv, ih, iteratedDeriv_succ]

private lemma dilate_pointwise_le (a : ℝ) (k N : ℕ) (f : ExpSchwartzPosReal) (u : ℝ) :
    Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k (fun v ↦ f.logFun (v + Real.log a)) u‖ ≤
      Real.exp ((N : ℝ) * |Real.log a|) * seminorm k N f := by
  rw [congrFun (iteratedDeriv_comp_add_const k f.logFun (Real.log a)) u]
  have htri : |u| ≤ |u + Real.log a| + |Real.log a| := by
    simpa [add_sub_cancel_right] using abs_sub_le (u + Real.log a) 0 (Real.log a)
  have hexp : Real.exp ((N : ℝ) * |u|) ≤
      Real.exp ((N : ℝ) * |Real.log a|) * Real.exp ((N : ℝ) * |u + Real.log a|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  calc Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k f.logFun (u + Real.log a)‖
      ≤ (Real.exp ((N : ℝ) * |Real.log a|) * Real.exp ((N : ℝ) * |u + Real.log a|)) *
          ‖iteratedDeriv k f.logFun (u + Real.log a)‖ := by gcongr
    _ = Real.exp ((N : ℝ) * |Real.log a|) * (Real.exp ((N : ℝ) * |u + Real.log a|) *
          ‖iteratedDeriv k f.logFun (u + Real.log a)‖) := by ring
    _ ≤ Real.exp ((N : ℝ) * |Real.log a|) * seminorm k N f := by gcongr; exact le_seminorm k N f _

/-- Multiplicative dilation `(T_a f)(t) = f(a t)` (`logFun u = f.logFun (u + log a)`). -/
@[nolint defsWithUnderscore]
noncomputable def dilateCLM (a : ℝ) (_ha : 0 < a) :
    ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := fun f ↦ ⟨fun u ↦ f.logFun (u + Real.log a),
        f.smooth'.comp (contDiff_id.add contDiff_const),
        fun k N ↦ ⟨Real.exp ((N : ℝ) * |Real.log a|) * seminorm k N f,
          by exact dilate_pointwise_le a k N f⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨k, N⟩ ↦
      ⟨{(k, N)}, ⟨Real.exp ((N : ℝ) * |Real.log a|), (Real.exp_pos _).le⟩, fun f ↦ by
        rw [Seminorm.comp_apply, Finset.sup_singleton]
        exact seminorm_le_bound k N (L f) (by positivity) (dilate_pointwise_le a k N f)⟩ }

@[simp]
lemma logFun_dilateCLM (a : ℝ) (ha : 0 < a) (f : ExpSchwartzPosReal) (u : ℝ) :
    (dilateCLM a ha f).logFun u = f.logFun (u + Real.log a) := rfl

/-- Quantitative seminorm bound for multiplicative dilation:
`‖T_a f‖_{k, N} ≤ exp(N * |log a|) * ‖f‖_{k, N}`. -/
theorem seminorm_dilateCLM_le (a : ℝ) (ha : 0 < a) (k N : ℕ) (f : ExpSchwartzPosReal) :
    seminorm k N (dilateCLM a ha f) ≤ Real.exp ((N : ℝ) * |Real.log a|) * seminorm k N f :=
  seminorm_le_bound k N (dilateCLM a ha f) (by positivity) (dilate_pointwise_le a k N f)

/-- Multiplicative difference operator `I - T_γ` on `ExpSchwartzPosReal` for `γ > 1`. -/
@[nolint defsWithUnderscore]
noncomputable def diffOpCLM (γ : ℝ) (hγ : 1 < γ) :
    ExpSchwartzPosReal →L[ℂ] ExpSchwartzPosReal :=
  ContinuousLinearMap.id ℂ ExpSchwartzPosReal - dilateCLM γ (zero_lt_one.trans hγ)

@[simp]
lemma logFun_diffOpCLM (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) (u : ℝ) :
    (diffOpCLM γ hγ f).logFun u = f.logFun u - f.logFun (u + Real.log γ) := rfl

theorem diffOpCLM_apply (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) :
    diffOpCLM γ hγ f = f - dilateCLM γ (zero_lt_one.trans hγ) f := rfl

/-- Continuous inclusion of smooth functions supported in `L : TopologicalSpace.Compacts ℝ` into
`ExpSchwartzPosReal` in logarithmic coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def ofLogSupportedInCLM (L : TopologicalSpace.Compacts ℝ) :
    𝓓_{L}(ℝ, ℂ) →L[ℂ] ExpSchwartzPosReal :=
  have hR : ∃ R : ℝ, 0 ≤ R ∧ (L : Set ℝ) ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := L.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _,
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let R : ℝ := hR.choose
  have hRL : (L : Set ℝ) ⊆ Metric.closedBall 0 R := hR.choose_spec.2
  have hbd : ∀ (k N : ℕ) (φ : 𝓓_{L}(ℝ, ℂ)) (u : ℝ),
      Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv k φ u‖ ≤
        Real.exp ((N : ℝ) * R) * N[ℂ]_{L, k} φ := fun k N φ u ↦ by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
    by_cases hu : u ∈ (L : Set ℝ)
    · have habs : |u| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hRL hu
      calc Real.exp ((N : ℝ) * |u|) * ‖iteratedFDeriv ℝ k φ u‖
          ≤ Real.exp ((N : ℝ) * R) * ‖iteratedFDeriv ℝ k φ u‖ :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg N)))
              (norm_nonneg _)
        _ ≤ Real.exp ((N : ℝ) * R) * N[ℂ]_{L, k} φ :=
            mul_le_mul_of_nonneg_left
              (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ)
              (Real.exp_pos _).le
    · have hz : iteratedFDeriv ℝ k (φ : ℝ → ℂ) u = 0 := φ.iteratedFDeriv_zero_on_compl hu
      rw [hz, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)
  let fLM : 𝓓_{L}(ℝ, ℂ) →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := fun φ ↦ ⟨φ, φ.contDiff, fun k N ↦ ⟨Real.exp ((N : ℝ) * R) * N[ℂ]_{L, k} φ,
        hbd k N φ⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := fLM
    cont := WithSeminorms.continuous_of_isBounded
      (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ L) withSeminorms fLM fun ⟨k, N⟩ ↦
      ⟨{k}, ⟨Real.exp ((N : ℝ) * R), (Real.exp_pos _).le⟩, fun φ ↦ by
        rw [Seminorm.comp_apply, Finset.sup_singleton]
        exact seminorm_le_bound k N (fLM φ) (by positivity) (hbd k N φ)⟩ }

@[simp]
lemma logFun_ofLogSupportedInCLM (L : TopologicalSpace.Compacts ℝ) (φ : 𝓓_{L}(ℝ, ℂ)) :
    (ofLogSupportedInCLM L φ).logFun = φ := rfl

/-- Characterization of the range of `ofLogSupportedInCLM L` as the intersection of pointwise
vanishing loci outside `L`. -/
theorem range_ofLogSupportedInCLM (L : TopologicalSpace.Compacts ℝ) :
    Set.range (ofLogSupportedInCLM L) =
      ⋂ u ∈ (L : Set ℝ)ᶜ, {f : ExpSchwartzPosReal | f.logFun u = 0} := by
  ext f; simp only [mem_range, mem_iInter, mem_ofPred_eq]
  exact ⟨fun ⟨φ, hφ⟩ u hu ↦ hφ ▸ φ.zero_on_compl hu,
    fun hf ↦ ⟨⟨f.logFun, f.smooth', fun u hu ↦ hf u hu⟩, rfl⟩⟩

/-- `ofLogSupportedInCLM L` is a closed topological embedding of `𝓓_{L}(ℝ, ℂ)` into
`ExpSchwartzPosReal`. -/
theorem isClosedEmbedding_ofLogSupportedInCLM (L : TopologicalSpace.Compacts ℝ) :
    Topology.IsClosedEmbedding (ofLogSupportedInCLM L) := by
  have hinj : Function.Injective (ofLogSupportedInCLM L) := fun _ _ h ↦
    ContDiffMapSupportedIn.ext fun u ↦ congrFun (congrArg ExpSchwartzPosReal.logFun h) u
  have hsem : ∀ (k : ℕ) (φ : 𝓓_{L}(ℝ, ℂ)), N[ℂ]_{L, k} φ ≤ seminorm k 0 (ofLogSupportedInCLM L φ) :=
    fun k φ ↦ (φ.seminorm_top_le_iff ℂ (apply_nonneg _ _) k).2 fun u _ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      simpa using le_seminorm k 0 (ofLogSupportedInCLM L φ) u
  have hind : Topology.IsInducing (ofLogSupportedInCLM L) := by
    refine (IsTopologicalAddGroup.isInducing_iff_nhds_zero (f := ofLogSupportedInCLM L)).2 ?_
    refine le_antisymm (ofLogSupportedInCLM L).continuous.continuousAt.tendsto.le_comap ?_
    intro U hU
    obtain ⟨⟨s, r⟩, hr, hsub⟩ :=
      (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ L).hasBasis_zero_ball.mem_iff.1 hU
    rw [Filter.mem_comap]
    refine ⟨⋂ k ∈ s, (seminorm k 0).ball 0 r,
      (Filter.biInter_mem s.finite_toSet).2 (fun k _ ↦ by
        have ht := (withSeminorms.continuous_seminorm (k, 0)).continuousAt
          (x := (0 : ExpSchwartzPosReal)).tendsto
        rw [map_zero] at ht
        exact Filter.mem_of_superset (ht (Iio_mem_nhds hr)) fun _ h ↦ by
          simpa [Seminorm.mem_ball_zero] using h),
      fun φ hφ ↦ hsub ?_⟩
    simp only [Seminorm.mem_ball_zero] at hφ ⊢
    exact Seminorm.finset_sup_apply_lt hr fun k hk ↦
      (hsem k φ).trans_lt (by simpa [Seminorm.mem_ball_zero] using Set.mem_iInter₂.1 hφ k hk)
  have hclosed : IsClosed (Set.range (ofLogSupportedInCLM L)) := by
    rw [range_ofLogSupportedInCLM L]
    refine isClosed_biInter fun u _ ↦ isClosed_eq ?_ continuous_const
    have hev : Continuous (fun f : ExpSchwartzPosReal ↦ weightedDerivBCF 0 0 f u) := by
      have h00 : Continuous (fun f : ExpSchwartzPosReal ↦ weightedDerivBCF 0 0 f) :=
        (continuous_apply (0, 0)).comp
          ((IsUniformInducing.mk (f := weightedDerivPiLM) rfl).uniformContinuous.continuous)
      exact continuous_eval.comp (h00.prodMk continuous_const)
    simpa using hev
  exact ⟨⟨hind, hinj⟩, hclosed⟩

private lemma toSchwartzLog_pointwise_le (m k : ℕ) (f : ExpSchwartzPosReal) (u : ℝ) :
    ‖u‖ ^ m * ‖iteratedFDeriv ℝ k f.logFun u‖ ≤ (Nat.factorial m : ℝ) * seminorm k 1 f := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hexp : |u| ^ m ≤ (Nat.factorial m : ℝ) * Real.exp ((1 : ℕ) * |u|) := by
    have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) m
    rw [div_le_iff₀ (by positivity)] at h; simpa [mul_comm] using h
  calc |u| ^ m * ‖iteratedDeriv k f.logFun u‖
      ≤ ((Nat.factorial m : ℝ) * Real.exp ((1 : ℕ) * |u|)) *
          ‖iteratedDeriv k f.logFun u‖ := by gcongr
    _ = (Nat.factorial m : ℝ) * (Real.exp ((1 : ℕ) * |u|) *
          ‖iteratedDeriv k f.logFun u‖) := by ring
    _ ≤ (Nat.factorial m : ℝ) * seminorm k 1 f := by gcongr; exact le_seminorm k 1 f u

/-- Continuous inclusion `ExpSchwartzPosReal →L[ℂ] 𝓢(ℝ, ℂ)` in logarithmic coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def toSchwartzLogCLM : ExpSchwartzPosReal →L[ℂ] 𝓢(ℝ, ℂ) :=
  let fLM : ExpSchwartzPosReal →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun := fun f ↦ ⟨f.logFun, f.smooth',
        fun m k ↦ ⟨(Nat.factorial m : ℝ) * seminorm k 1 f,
          by exact toSchwartzLog_pointwise_le m k f⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := fLM
    cont := WithSeminorms.continuous_of_isBounded withSeminorms (schwartz_withSeminorms ℂ ℝ ℂ)
      fLM fun ⟨m, k⟩ ↦ ⟨{(k, 1)}, ⟨(Nat.factorial m : ℝ), by positivity⟩, fun f ↦ by
        rw [Seminorm.comp_apply, Finset.sup_singleton]
        exact SchwartzMap.seminorm_le_bound ℂ m k (fLM f) (by positivity)
          (toSchwartzLog_pointwise_le m k f)⟩ }

@[simp]
lemma toSchwartzLogCLM_apply (f : ExpSchwartzPosReal) (u : ℝ) :
    toSchwartzLogCLM f u = f.logFun u := rfl

/-- Injectivity of the logarithmic pullback inclusion `toSchwartzLogCLM`. -/
theorem injective_toSchwartzLogCLM : Function.Injective toSchwartzLogCLM := fun _ _ h ↦
  ExpSchwartzPosReal.ext (funext fun u ↦ DFunLike.congr_fun h u)

/-- Quantitative Schwartz seminorm bound for `toSchwartzLogCLM`:
`SchwartzMap.seminorm ℂ m k (toSchwartzLogCLM f) ≤ m! * ‖f‖_{k, 1}`. -/
theorem seminorm_toSchwartzLogCLM_le (m k : ℕ) (f : ExpSchwartzPosReal) :
    SchwartzMap.seminorm ℂ m k (toSchwartzLogCLM f) ≤ (Nat.factorial m : ℝ) * seminorm k 1 f :=
  SchwartzMap.seminorm_le_bound ℂ m k (toSchwartzLogCLM f) (by positivity)
    (toSchwartzLog_pointwise_le m k f)

/-! ### 4. Entire Mellin transform on `ExpSchwartzPosReal` -/

/-- The entire Mellin transform of `f : ExpSchwartzPosReal`, defined by
`∫ u : ℝ, f.logFun u * Complex.exp (s * u)`. -/
@[nolint defsWithUnderscore]
noncomputable def mellin (f : ExpSchwartzPosReal) (s : ℂ) : ℂ :=
  ∫ u : ℝ, f.logFun u * Complex.exp (s * (u : ℂ))

theorem mellin_def (f : ExpSchwartzPosReal) (s : ℂ) :
    f.mellin s = ∫ u : ℝ, f.logFun u * Complex.exp (s * (u : ℂ)) := rfl

/-- Integrability of `u ↦ f.logFun u * exp (s * u)` on `ℝ` for every `s : ℂ`. -/
theorem integrable_logFun_mul_exp (f : ExpSchwartzPosReal) (s : ℂ) :
    Integrable (fun u : ℝ ↦ f.logFun u * Complex.exp (s * (u : ℂ))) volume := by
  let N : ℕ := Nat.ceil |s.re| + 1
  have hcont : Continuous (fun u : ℝ ↦ f.logFun u * Complex.exp (s * (u : ℂ))) :=
    (f.smooth 0).continuous.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (integrable_exp_neg_abs.const_mul (seminorm 0 N f)).mono' hcont.aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (s * (u : ℂ)).re = s.re * u by simp]
  have hN : |s.re| + 1 ≤ (N : ℝ) := by push_cast [N]; linarith [Nat.le_ceil |s.re|]
  have hexp : Real.exp (s.re * u) ≤ Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have h1 : s.re * u ≤ |s.re| * |u| := (le_abs_self _).trans_eq (abs_mul _ _)
    have h2 : (|s.re| + 1) * |u| ≤ (N : ℝ) * |u| := mul_le_mul_of_nonneg_right hN (abs_nonneg u)
    linarith
  calc ‖f.logFun u‖ * Real.exp (s.re * u)
      ≤ ‖f.logFun u‖ * (Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|)) := by gcongr
    _ = Real.exp (-|u|) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv 0 f.logFun u‖) := by
        rw [iteratedDeriv_zero]; ring
    _ ≤ Real.exp (-|u|) * seminorm 0 N f := by gcongr; exact le_seminorm 0 N f u
    _ = seminorm 0 N f * Real.exp (-|u|) := mul_comm _ _

/-- Positive-real integral identity for `ExpSchwartzPosReal.mellin`. -/
theorem mellin_eq_posReal_integral (f : ExpSchwartzPosReal) (s : ℂ) :
    f.mellin s = ∫ t in Set.Ioi (0 : ℝ), f.evalPos t * (t : ℂ) ^ (s - 1) := by
  rw [mellin, ← MeasureTheory.integral_comp_exp]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [evalPos_of_pos f (Real.exp_pos u), Real.log_exp, Complex.real_smul]
  have hexp : (Real.exp u : ℂ) * (Real.exp u : ℂ) ^ (s - 1) = Complex.exp (s * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; ring
  calc f.logFun u * Complex.exp (s * (u : ℂ))
      = f.logFun u * ((Real.exp u : ℂ) * (Real.exp u : ℂ) ^ (s - 1)) := by rw [hexp]
    _ = (Real.exp u : ℂ) * (f.logFun u * (Real.exp u : ℂ) ^ (s - 1)) := by ring

/-- The Mellin transform of every `f : ExpSchwartzPosReal` is entire holomorphic on `ℂ`. -/
theorem differentiable_mellin (f : ExpSchwartzPosReal) : Differentiable ℂ (mellin f) := by
  intro s₀
  let N : ℕ := Nat.ceil (|s₀.re| + 1) + 2
  have hN : |s₀.re| + 3 ≤ (N : ℝ) := by push_cast [N]; linarith [Nat.le_ceil (|s₀.re| + 1)]
  let F : ℂ → ℝ → ℂ := fun s u ↦ f.logFun u * Complex.exp (s * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s u ↦ f.logFun u * ((u : ℂ) * Complex.exp (s * (u : ℂ)))
  have hcontF : ∀ s, Continuous (F s) := fun s ↦
    (f.smooth 0).continuous.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcontF' : Continuous (F' s₀) :=
    (f.smooth 0).continuous.mul (Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun u ↦ seminorm 0 N f * Real.exp (-|u|)) (Metric.ball_mem_nhds s₀ zero_lt_one)
    (.of_forall fun s ↦ (hcontF s).aestronglyMeasurable) (integrable_logFun_mul_exp f s₀)
    hcontF'.aestronglyMeasurable (.of_forall fun u s hs ↦ ?_)
    (integrable_exp_neg_abs.const_mul (seminorm 0 N f))
    (.of_forall fun u s _ ↦ ?_)).2.differentiableAt
  · rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hsre : |s.re| ≤ |s₀.re| + 1 := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      linarith [abs_sub_abs_le_abs_sub s.re s₀.re]
    have habs_u : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
    have hexp : Real.exp |u| * Real.exp (s.re * u) ≤
        Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have h1 : s.re * u ≤ |s.re| * |u| := (le_abs_self _).trans_eq (abs_mul _ _)
      have h2 : |s.re| * |u| ≤ (|s₀.re| + 1) * |u| := mul_le_mul_of_nonneg_right hsre (abs_nonneg u)
      have h3 : (|s₀.re| + 3) * |u| ≤ (N : ℝ) * |u| := mul_le_mul_of_nonneg_right hN (abs_nonneg u)
      linarith
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      show (s * (u : ℂ)).re = s.re * u by simp]
    calc ‖f.logFun u‖ * (|u| * Real.exp (s.re * u))
        ≤ ‖f.logFun u‖ * (Real.exp |u| * Real.exp (s.re * u)) := by gcongr
      _ ≤ ‖f.logFun u‖ * (Real.exp (-|u|) * Real.exp ((N : ℝ) * |u|)) := by gcongr
      _ = Real.exp (-|u|) * (Real.exp ((N : ℝ) * |u|) * ‖iteratedDeriv 0 f.logFun u‖) := by
          rw [iteratedDeriv_zero]; ring
      _ ≤ Real.exp (-|u|) * seminorm 0 N f := by gcongr; exact le_seminorm 0 N f u
      _ = seminorm 0 N f * Real.exp (-|u|) := mul_comm _ _
  · have h1 : HasDerivAt (fun z : ℂ ↦ z * (u : ℂ)) (u : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (u : ℂ)
    simpa [F, F', mul_comm] using h1.cexp.const_mul (f.logFun u)

/-- Dilation equivariance: `mellin (dilateCLM a ha f) s = a ^ (-s) * mellin f s`. -/
theorem mellin_dilateCLM (a : ℝ) (ha : 0 < a) (f : ExpSchwartzPosReal) (s : ℂ) :
    mellin (dilateCLM a ha f) s = (a : ℂ) ^ (-s) * mellin f s := by
  simp only [mellin, logFun_dilateCLM]
  have hshift : ∫ u : ℝ, f.logFun (u + Real.log a) * Complex.exp (s * (u : ℂ)) =
      ∫ v : ℝ, f.logFun v * Complex.exp (s * ((v : ℂ) - (Real.log a : ℂ))) := by
    rw [show (fun u : ℝ ↦ f.logFun (u + Real.log a) * Complex.exp (s * (u : ℂ))) =
        fun u : ℝ ↦ f.logFun (u + Real.log a) *
          Complex.exp (s * (((u + Real.log a : ℝ) : ℂ) - (Real.log a : ℂ))) by
      ext u; push_cast; simp]
    exact integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun v : ℝ ↦ f.logFun v * Complex.exp (s * ((v : ℂ) - (Real.log a : ℂ)))) (Real.log a)
  rw [hshift]
  have hcpow : (a : ℂ) ^ (-s) = Complex.exp (-s * (Real.log a : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ha.ne'),
      ← Complex.ofReal_log ha.le]; congr 1; ring
  rw [hcpow, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  rw [show Complex.exp (-s * (Real.log a : ℂ)) * (f.logFun v * Complex.exp (s * (v : ℂ))) =
      f.logFun v * (Complex.exp (-s * (Real.log a : ℂ)) * Complex.exp (s * (v : ℂ))) by ring,
    ← Complex.exp_add]
  congr 2; ring

/-- Mellin transform of the multiplicative difference operator `diffOpCLM γ hγ`. -/
theorem mellin_diffOpCLM (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) (s : ℂ) :
    mellin (diffOpCLM γ hγ f) s = (1 - (γ : ℂ) ^ (-s)) * mellin f s := by
  have hsub : mellin (diffOpCLM γ hγ f) s =
      mellin f s - mellin (dilateCLM γ (zero_lt_one.trans hγ) f) s := by
    simp only [mellin, logFun_diffOpCLM, sub_mul]
    have h2 : Integrable
        (fun u : ℝ ↦ f.logFun (u + Real.log γ) * Complex.exp (s * (u : ℂ))) volume :=
      integrable_logFun_mul_exp (dilateCLM γ (zero_lt_one.trans hγ) f) s
    exact integral_sub (integrable_logFun_mul_exp f s) h2
  rw [hsub, mellin_dilateCLM]; ring

/-- Integration by parts for the Mellin transform: `mellin (eulerDeriv f) s = -s * mellin f s`. -/
theorem mellin_eulerDeriv (f : ExpSchwartzPosReal) (s : ℂ) :
    mellin (eulerDeriv f) s = -s * mellin f s := by
  have h1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ f.logFun v * Complex.exp (s * (v : ℂ)))
      (deriv f.logFun u * Complex.exp (s * (u : ℂ)) +
        s * (f.logFun u * Complex.exp (s * (u : ℂ)))) u := fun u ↦ by
    have hf := ((f.smooth 1).differentiable one_ne_zero u).hasDerivAt
    have he : HasDerivAt (fun v : ℝ ↦ Complex.exp (s * (v : ℂ)))
        (s * Complex.exp (s * (u : ℂ))) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ s * (v : ℂ)) s u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul s
      simpa [mul_comm] using hlin.cexp
    convert hf.mul he using 1; ring
  have hint1 : Integrable (fun u : ℝ ↦ deriv f.logFun u * Complex.exp (s * (u : ℂ))) volume :=
    integrable_logFun_mul_exp (eulerDeriv f) s
  have hint2 := (integrable_logFun_mul_exp f s).const_mul s
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable h1 (hint1.add hint2)
    (integrable_logFun_mul_exp f s)
  rw [integral_add hint1 hint2, integral_const_mul] at hzero
  rw [mellin, mellin, logFun_eulerDeriv, neg_mul]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Quantitative rapid-decay bound on the imaginary axis:
`|y| ^ k * ‖mellin f (I * y)‖ ≤ 2 * ‖f‖_{k, 1}`. -/
theorem norm_mellin_imagAxis_le (f : ExpSchwartzPosReal) (k : ℕ) (y : ℝ) :
    |y| ^ k * ‖mellin f (Complex.I * (y : ℂ))‖ ≤ 2 * seminorm k 1 f := by
  have hiter : ∀ j : ℕ, mellin (eulerDeriv^[j] f) (Complex.I * (y : ℂ)) =
      (-(Complex.I * (y : ℂ))) ^ j * mellin f (Complex.I * (y : ℂ)) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', mellin_eulerDeriv, ih, pow_succ]; ring
  have hnorm : |y| ^ k * ‖mellin f (Complex.I * (y : ℂ))‖ =
      ‖mellin (eulerDeriv^[k] f) (Complex.I * (y : ℂ))‖ := by
    rw [hiter k, norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, mellin]
  calc ‖∫ u : ℝ, (eulerDeriv^[k] f).logFun u * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))‖
      ≤ ∫ u : ℝ, ‖(eulerDeriv^[k] f).logFun u * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, seminorm k 1 f * Real.exp (-|u|) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_exp_neg_abs.const_mul _) (.of_forall fun u ↦ ?_)
        dsimp only
        have hre : (Complex.I * (y : ℂ) * (u : ℂ)).re = 0 := by
          rw [mul_assoc, Complex.I_mul_re]; norm_cast; simp
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, logFun_iterate_eulerDeriv]
        have h1 : Real.exp |u| * ‖iteratedDeriv k f.logFun u‖ ≤ seminorm k 1 f := by
          simpa using le_seminorm k 1 f u
        calc ‖iteratedDeriv k f.logFun u‖
            = (Real.exp |u| * ‖iteratedDeriv k f.logFun u‖) * Real.exp (-|u|) := by
              rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ seminorm k 1 f * Real.exp (-|u|) := by gcongr
    _ = 2 * seminorm k 1 f := by rw [integral_const_mul, integral_exp_neg_abs]; ring

/-- Rapid decay of the Mellin transform along the imaginary axis `y ↦ mellin f (I * y)`. -/
theorem mellin_imagAxis_rapid_decay (f : ExpSchwartzPosReal) :
    ∀ k : ℕ, ∃ C : ℝ, ∀ y : ℝ, |y| ^ k * ‖mellin f (Complex.I * (y : ℂ))‖ ≤ C := fun k ↦
  ⟨2 * seminorm k 1 f, norm_mellin_imagAxis_le f k⟩

end ExpSchwartzPosReal

end ExpSchwartzPosRealSection

end PeriodicSchauder.Sec4_2_2
