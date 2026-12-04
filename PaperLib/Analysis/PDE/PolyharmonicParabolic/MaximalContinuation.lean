/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolyharmonicParabolic.MildExistence

import PaperLib.Analysis.PDE.PolyharmonicParabolic.ClassicalUniqueness
import PaperLib.Analysis.PDE.PolyharmonicParabolic.DuhamelRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Classical Regularity, Maximal Continuation, and Blow-Up Alternative

Develops global uniqueness on overlapping intervals, local classical `BUC^{2m}` regularity of mild
solutions, and maximal classical continuation with the `L^∞` blow-up alternative for the
semilinear polyharmonic parabolic Cauchy problem
$$
  \partial_t u = -(-\Delta)^m u + f(u), \qquad u(x, 0) = u_0(x),
$$
on a finite-dimensional real inner product space `E`, for `m ≥ 1`, locally Lipschitz nonlinearities
`f : ℝ → ℝ`, and `BUC^{2m}` initial data `u₀ : E → ℝ`, unconditionally under standard Lean axioms.

## Main results

* `PaperLib.PolyharmonicParabolic.classicalPolyharmonic_unique`: uniqueness of classical bounded
  solutions on their common existence interval `[0, T₁) ∩ [0, T₂)`.
* `PaperLib.PolyharmonicParabolic.exists_local_classicalPolyharmonicSol`: local existence on
  `E × [0, δ]` (`δ = localMildHorizon E m hm f B`) of a classical `BUC^{2m}` solution solving the
  PDE pointwise on `E × (0, δ)`.
* `PaperLib.PolyharmonicParabolic.exists_maximal_classicalPolyharmonicSol`: existence of a maximal
  existence horizon `Tmax ∈ (0, ∞]` and classical bounded solution on `E × [0, Tmax)` satisfying the
  `L^∞` blow-up alternative `sup_x |u(x, t)| → +∞` as `t → T⁻` whenever `Tmax = T < ∞`.

## References

* S. D. Èĭdelʹman, *Parabolic Systems*, North-Holland, Amsterdam, 1969, Chapter IV.
* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapters 4 and 7.
* [A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*][lunardi1995],
  Birkhäuser, Basel, 1995, Chapter 7.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Global Uniqueness on Overlapping Intervals -/

section GlobalUniqueness

/-- **Uniqueness on overlapping time intervals** for classical bounded solutions of the semilinear
polyharmonic parabolic Cauchy problem `∂_t u = -(-1)^m Δ^m u + f(u)` on `E`: any two classical
bounded solutions sharing the same initial datum `u₀` coincide on `[0, T₁) ∩ [0, T₂)`. -/
theorem classicalPolyharmonic_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {u₀ : E → ℝ} {T₁ T₂ : WithTop ℝ} {u₁ u₂ : E → ℝ → ℝ}
    (h₁ : (0 : WithTop ℝ) < T₁ ∧
      (∀ x : E, u₁ x 0 = u₀ x) ∧
      (∀ T' : ℝ, 0 ≤ T' → (T' : WithTop ℝ) < T₁ →
        ContinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Set.Icc 0 T') ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T', ∀ j ≤ 2 * m, ∀ x : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ u₁ z t) x‖ ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ →
        ContDiff ℝ (2 * m) (fun z ↦ u₁ z t) ∧
        (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u₁ z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u₁ z t))) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T₁ →
        DifferentiableAt ℝ (u₁ x) t ∧
        deriv (u₁ x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₁ z t) x) +
            f (u₁ x t)))
    (h₂ : (0 : WithTop ℝ) < T₂ ∧
      (∀ x : E, u₂ x 0 = u₀ x) ∧
      (∀ T' : ℝ, 0 ≤ T' → (T' : WithTop ℝ) < T₂ →
        ContinuousOn (Function.uncurry u₂) (Set.univ ×ˢ Set.Icc 0 T') ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T', ∀ j ≤ 2 * m, ∀ x : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ u₂ z t) x‖ ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₂ →
        ContDiff ℝ (2 * m) (fun z ↦ u₂ z t) ∧
        (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u₂ z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u₂ z t))) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T₂ →
        DifferentiableAt ℝ (u₂ x) t ∧
        deriv (u₂ x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u₂ z t) x) +
            f (u₂ x t))) :
    ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ → ∀ x : E, u₁ x t = u₂ x t := by
  intro t ht0 ht1 ht2 x
  rcases h₁ with ⟨_, h1_init, h1_reg, h1_buc, h1_pde⟩
  rcases h₂ with ⟨_, h2_init, h2_reg, h2_buc, h2_pde⟩
  obtain ⟨h1_cont, h1_bdd⟩ := h1_reg t ht0 ht1
  obtain ⟨h2_cont, h2_bdd⟩ := h2_reg t ht0 ht2
  exact classicalPolyharmonic_unique_on_Icc hm hf ht0 h1_init h2_init h1_cont h2_cont h1_bdd h2_bdd
    (fun s hs ↦ (h1_buc s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt ht1)).1)
    (fun s hs ↦ (h2_buc s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt ht2)).1)
    (fun y s hs ↦ h1_pde y s hs.1 ((WithTop.coe_lt_coe.mpr hs.2).trans ht1))
    (fun y s hs ↦ h2_pde y s hs.1 ((WithTop.coe_lt_coe.mpr hs.2).trans ht2))
    t (Set.right_mem_Icc.mpr ht0) x

end GlobalUniqueness

/-! ### 2. Local Classical Regularity of Mild Solutions -/

section LocalClassical

private lemma continuous_of_locallyLipschitz {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨L, hL, hLip⟩ := hf (|x| + 1) (by positivity)
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : |y - x| < 1 := hy.trans_le (min_le_left _ _)
  have hy2 : |y - x| < ε / (L + 1) := hy.trans_le (min_le_right _ _)
  have hax : |x| ≤ |x| + 1 := le_add_of_nonneg_right zero_le_one
  have hay : |y| ≤ |x| + 1 := by
    calc |y| = |(y - x) + x| := by ring_nf
      _ ≤ |y - x| + |x| := abs_add_le _ _
      _ ≤ 1 + |x| := add_le_add hy1.le le_rfl
      _ = |x| + 1 := add_comm _ _
  calc |f y - f x| ≤ L * |y - x| := hLip y x hay hax
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy2.le hL
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < L + 1)]
      nlinarith

private lemma uniformContinuous_of_contDiff_fderiv_bdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 1 g) {M₁ : ℝ}
    (hM₁ : ∀ x : E, ‖iteratedFDeriv ℝ 1 g x‖ ≤ M₁) :
    UniformContinuous g := by
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hlip : ∀ x y : E, ‖g y - g x‖ ≤ M₁ * ‖y - x‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ by simpa only [norm_iteratedFDeriv_one] using hM₁ z)
      (Set.mem_univ x) (Set.mem_univ y)
  exact (LipschitzWith.of_dist_le_mul (K := (⟨M₁, hM₁_nn⟩ : NNReal)) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖g x - g y‖ ≤ M₁ * ‖x - y‖
    exact hlip y x).uniformContinuous

private lemma intervalIntegrable_polyharmonicFlow_duhamel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM_nn : 0 ≤ M_G) (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T₀) (x : E) :
    IntervalIntegrable
      (fun s : ℝ ↦ polyharmonicFlow m hm (fun y ↦ G y s) (t - s) x) volume 0 t := by
  have hi := intervalIntegrable_polyharmonicDuhamelForcing hm hG_cont ⟨M_G, hM_nn, hM⟩ ht x
  refine hi.congr_ae ?_
  rw [Set.uIoc_of_le ht.1.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs_mem hst
  have hlt : s < t := hs_mem.2.lt_of_ne hst
  rw [dite_eq_left hlt, polyharmonicFlow_of_pos hm _ (sub_pos.mpr hlt) x]

private lemma duhamel_lipschitz_uniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {G : E → ℝ → ℝ} {T₀ M_G : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 T₀))
    (hM_nn : 0 ≤ M_G) (hM : ∀ s ∈ Set.Icc 0 T₀, ∀ y : E, |G y s| ≤ M_G) :
    ∃ L_D : ℝ, 0 ≤ L_D ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ x y : E,
      |polyharmonicDuhamel m hm G t x - polyharmonicDuhamel m hm G t y| ≤ L_D * ‖x - y‖ := by
  let K₁ : ℝ := ∫ z : E, ‖iteratedFDeriv ℝ 1 (polyharmonicKernel E hm zero_lt_one) z‖
  let α : ℝ := -(1 : ℝ) / (2 * m)
  have h2m_pos : (0 : ℝ) < 2 * m := by positivity
  have h2m_ge : (2 : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 2 ≤ 2 * m)
  have hα : -1 < α := by
    change -1 < -(1 : ℝ) / (2 * m)
    rw [lt_div_iff₀ h2m_pos]
    linarith
  have h1α : 0 < α + 1 := by linarith
  let C_T : ℝ := max T₀ 0 ^ (α + 1) / (α + 1)
  refine ⟨K₁ * M_G * C_T, by positivity, fun t ht x y ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp only [polyharmonicDuhamel_zero, sub_self, abs_zero]
    positivity
  · have hi_x := intervalIntegrable_polyharmonicFlow_duhamel hm hG_cont hM_nn hM ⟨ht_pos, ht.2⟩ x
    have hi_y := intervalIntegrable_polyharmonicFlow_duhamel hm hG_cont hM_nn hM ⟨ht_pos, ht.2⟩ y
    rw [polyharmonicDuhamel_def, polyharmonicDuhamel_def, ← intervalIntegral.integral_sub hi_x hi_y,
      ← Real.norm_eq_abs]
    have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ α) volume 0 t := by
      have h := (intervalIntegral.intervalIntegrable_rpow' hα (a := t - t) (b :=
        t - 0)).comp_sub_left t
      simpa only [sub_self, sub_zero] using h.symm
    have hmono :
        ∫ s in (0 : ℝ)..t, ‖polyharmonicFlow m hm (fun z ↦ G z s) (t - s) x -
            polyharmonicFlow m hm (fun z ↦ G z s) (t - s) y‖ ≤
          ∫ s in (0 : ℝ)..t, (K₁ * M_G * ‖x - y‖) * (t - s) ^ α := by
      rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp (hi_x.sub hi_y).norm)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
          (hrpow_int.const_mul _)) ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_Icc : s ∈ Set.Icc 0 T₀ := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hg_cont : Continuous (fun z : E ↦ G z s) :=
        hG_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
          ⟨Set.mem_univ _, hs_Icc⟩
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hcd : ContDiff ℝ ∞ (polyharmonicFlow m hm (fun z ↦ G z s) (t - s)) :=
        contDiff_polyharmonicFlow hm hg_cont.aestronglyMeasurable (hM s hs_Icc) hts
      have hdiff : Differentiable ℝ (polyharmonicFlow m hm (fun z ↦ G z s) (t - s)) :=
        (hcd.of_le (by simp)).differentiable one_ne_zero
      have hMVT := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
        (fun z _ ↦ by
          rw [← norm_iteratedFDeriv_one]
          have hbd := norm_iteratedFDeriv_polyharmonicFlow_le hm hg_cont.aestronglyMeasurable
            (hM s hs_Icc) hts 1 z
          simpa only [Nat.cast_one, α, K₁] using hbd)
        (Set.mem_univ y) (Set.mem_univ x)
      rw [Real.norm_eq_abs]
      refine hMVT.trans_eq ?_
      ring
    have heval : ∫ s in (0 : ℝ)..t, (t - s) ^ α = t ^ (α + 1) / (α + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ α) t, sub_self, sub_zero,
        integral_rpow (Or.inl hα), Real.zero_rpow h1α.ne', sub_zero]
    refine ((intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans hmono).trans ?_
    rw [intervalIntegral.integral_const_mul, heval]
    have hpow_le : t ^ (α + 1) ≤ max T₀ 0 ^ (α + 1) :=
      Real.rpow_le_rpow ht_pos.le (ht.2.trans (le_max_left T₀ 0)) h1α.le
    calc (K₁ * M_G * ‖x - y‖) * (t ^ (α + 1) / (α + 1))
        = (K₁ * M_G * (t ^ (α + 1) / (α + 1))) * ‖x - y‖ := by ring
      _ ≤ (K₁ * M_G * C_T) * ‖x - y‖ := by
          dsimp only [C_T]
          gcongr

private lemma iteratedLaplacian_add_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {g₁ g₂ : E → ℝ} {x : E}
    (hg₁ : ContDiff ℝ (2 * m) g₁) (hg₂ : ContDiff ℝ (2 * m) g₂) :
    InnerProductSpace.iteratedLaplacian m (g₁ + g₂) x =
      InnerProductSpace.iteratedLaplacian m g₁ x +
        InnerProductSpace.iteratedLaplacian m g₂ x := by
  have hc₁ : ContDiffAt ℝ (2 * m : ℕ) g₁ x := hg₁.contDiffAt
  have hc₂ : ContDiffAt ℝ (2 * m : ℕ) g₂ x := hg₂.contDiffAt
  have hc12 : ContDiffAt ℝ (2 * m : ℕ) (g₁ + g₂) x := (hg₁.add hg₂).contDiffAt
  rw [iteratedLaplacian_eq_iteratedLaplacianCLM hc12,
    iteratedLaplacian_eq_iteratedLaplacianCLM hc₁,
    iteratedLaplacian_eq_iteratedLaplacianCLM hc₂,
    iteratedFDeriv_add_apply hc₁ hc₂, ContinuousLinearMap.map_add]

/-- **Local classical `BUC^{2m}` regularity** of the mild solution constructed by
`exists_local_mildPolyharmonicSol`: whenever `u₀ ∈ BUC^{2m}(E)` with `|u₀ x| ≤ B`, there exists a
solution on `E × [0, δ]` (`δ = localMildHorizon E m hm f B`) that is jointly continuous, uniformly
bounded in all spatial derivatives up to order `2m`, has jointly continuous `(-Δ)^m u`, lies in
`BUC^{2m}(E)` at every time slice `t ∈ [0, δ]`, and solves `∂_t u = -(-1)^m Δ^m u + f(u)`
classically on `E × (0, δ)`. -/
theorem exists_local_classicalPolyharmonicSol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {B : ℝ} {u₀ : E → ℝ}
    (hu₀_B : ∀ x : E, |u₀ x| ≤ B)
    (hu₀_cd : ContDiff ℝ (2 * m) u₀)
    (hu₀_bd : ∀ j ≤ 2 * m, ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j u₀ x‖ ≤ M)
    (hu₀_uc : UniformContinuous (iteratedFDeriv ℝ (2 * m) u₀)) :
    let δ := localMildHorizon E m hm f B
    ∃ u : E → ℝ → ℝ,
      (∀ x : E, u x 0 = u₀ x) ∧
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 δ) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 δ, ∀ j ≤ 2 * m, ∀ x : E,
        ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
      ContinuousOn
        (fun p : E × ℝ ↦
          (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z p.2) p.1)
        (Set.univ ×ˢ Set.Icc 0 δ) ∧
      (∀ t ∈ Set.Icc 0 δ,
        ContDiff ℝ (2 * m) (fun z ↦ u z t) ∧
        (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u z t))) ∧
      (∀ x : E, ∀ t ∈ Set.Ioo 0 δ,
        DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x) +
            f (u x t)) := by
  intro δ
  have h1_le_2m : 1 ≤ 2 * m := by omega
  obtain ⟨M₁, hM₁⟩ := hu₀_bd 1 h1_le_2m
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hu₀_cd1 : ContDiff ℝ 1 u₀ := hu₀_cd.of_le (by exact_mod_cast h1_le_2m)
  have hu₀_uc0 : UniformContinuous u₀ := uniformContinuous_of_contDiff_fderiv_bdd hu₀_cd1 hM₁
  obtain ⟨u, hu_cont, _, hu_R, _, hu_init, hu_eq⟩ :=
    exists_local_mildPolyharmonicSol hm hf hu₀_B hu₀_uc0
  let G : E → ℝ → ℝ := fun y s ↦ f (u y s)
  have hu_duh : ∀ t ∈ Set.Icc 0 δ, (fun z : E ↦ u z t) =
      polyharmonicFlow m hm u₀ t + polyharmonicDuhamel m hm G t := fun t ht ↦ by
    ext x
    exact (hu_eq t ht x).trans (by rw [Pi.add_apply, polyharmonicDuhamel_def])
  have hf_cont : Continuous f := continuous_of_locallyLipschitz hf
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 δ) :=
    hf_cont.comp_continuousOn hu_cont
  let R : ℝ := localMildRadius E m hm B
  have hR_pos : 0 < R := localMildRadius_pos hm B
  obtain ⟨L_f, hLf_nn, hLf⟩ := hf R hR_pos.le
  let M_G : ℝ := |f 0| + L_f * R
  have hMG_nn : 0 ≤ M_G := by positivity
  have hMG : ∀ s ∈ Set.Icc 0 δ, ∀ y : E, |G y s| ≤ M_G := fun s hs y ↦ by
    have hys : |u y s| ≤ R := hu_R s hs y
    have hdiff : |f (u y s) - f 0| ≤ L_f * R := by
      calc |f (u y s) - f 0| ≤ L_f * |u y s - 0| := hLf _ 0 hys (by simpa using hR_pos.le)
        _ = L_f * |u y s| := by simp
        _ ≤ L_f * R := mul_le_mul_of_nonneg_left hys hLf_nn
    dsimp only [G]
    calc |f (u y s)| = |f 0 + (f (u y s) - f 0)| := by ring_nf
      _ ≤ |f 0| + |f (u y s) - f 0| := abs_add_le _ _
      _ ≤ M_G := by linarith
  have hG_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc 0 δ, ∀ y : E, |G y s| ≤ M := ⟨M_G, hMG_nn, hMG⟩
  let C₁ : ℝ := ∫ z : E, |polyharmonicKernel E hm zero_lt_one z|
  have hlin_lip : ∀ t ∈ Set.Icc 0 δ, ∀ x y : E,
      |polyharmonicFlow m hm u₀ t x - polyharmonicFlow m hm u₀ t y| ≤
        (C₁ * M₁) * ‖x - y‖ := fun t ht x y ↦ by
    have hcd : ContDiff ℝ 1 (polyharmonicFlow m hm u₀ t) :=
      (contDiff_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd ht.1).of_le
        (by exact_mod_cast h1_le_2m)
    have hdiff : Differentiable ℝ (polyharmonicFlow m hm u₀ t) := hcd.differentiable one_ne_zero
    have hMVT := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ by
        rw [← norm_iteratedFDeriv_one]
        exact norm_iteratedFDeriv_polyharmonicFlow_le_of_contDiff hm hu₀_cd hu₀_bd h1_le_2m
          hM₁ ht.1 z)
      (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs, C₁] using hMVT
  obtain ⟨L_D, hLD_nn, hD_lip⟩ := duhamel_lipschitz_uniform hm hG_cont hMG_nn hMG
  have hG_lip : ∃ L_G : ℝ, 0 ≤ L_G ∧
    ∀ s ∈ Set.Icc 0 δ, ∀ x y : E, |G x s - G y s| ≤ L_G * ‖x - y‖ := by
    refine ⟨L_f * (C₁ * M₁ + L_D), by positivity, fun s hs x y ↦ ?_⟩
    have hu_diff : |u x s - u y s| ≤ (C₁ * M₁ + L_D) * ‖x - y‖ := by
      have h1 := hlin_lip s hs x y
      have h2 := hD_lip s hs x y
      rw [hu_eq s hs x, hu_eq s hs y, ← polyharmonicDuhamel_def, ← polyharmonicDuhamel_def]
      calc |(polyharmonicFlow m hm u₀ s x + polyharmonicDuhamel m hm G s x) -
              (polyharmonicFlow m hm u₀ s y + polyharmonicDuhamel m hm G s y)|
          = |(polyharmonicFlow m hm u₀ s x - polyharmonicFlow m hm u₀ s y) +
              (polyharmonicDuhamel m hm G s x - polyharmonicDuhamel m hm G s y)| := by ring_nf
        _ ≤ |polyharmonicFlow m hm u₀ s x - polyharmonicFlow m hm u₀ s y| +
              |polyharmonicDuhamel m hm G s x - polyharmonicDuhamel m hm G s y| := abs_add_le _ _
        _ ≤ (C₁ * M₁) * ‖x - y‖ + L_D * ‖x - y‖ := add_le_add h1 h2
        _ = (C₁ * M₁ + L_D) * ‖x - y‖ := by ring
    calc |G x s - G y s| ≤ L_f * |u x s - u y s| := hLf (u x s) (u y s) (hu_R s hs x) (hu_R s hs y)
      _ ≤ L_f * ((C₁ * M₁ + L_D) * ‖x - y‖) := mul_le_mul_of_nonneg_left hu_diff hLf_nn
      _ = L_f * (C₁ * M₁ + L_D) * ‖x - y‖ := by ring
  obtain ⟨M_D, hMD_nn, hD_bd⟩ := norm_iteratedFDeriv_polyharmonicDuhamel_le hm hG_cont hG_bdd hG_lip
  classical
  let B_j : ℕ → ℝ := fun j ↦
    if hj : j ≤ 2 * m then max (Classical.choose (hu₀_bd j hj)) 0 else 0
  have hB_j_nn : ∀ j : ℕ, 0 ≤ B_j j := fun j ↦ by
    dsimp only [B_j]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  let M₀ : ℝ := ∑ j ∈ Finset.range (2 * m + 1), B_j j
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ hB_j_nn j
  have hM₀ : ∀ j ≤ 2 * m, ∀ x : E, ‖iteratedFDeriv ℝ j u₀ x‖ ≤ M₀ := fun j hj x ↦ by
    have hmem : j ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hle : ‖iteratedFDeriv ℝ j u₀ x‖ ≤ B_j j := by
      dsimp only [B_j]
      rw [dite_eq_left hj]
      exact (Classical.choose_spec (hu₀_bd j hj) x).trans (le_max_left _ _)
    exact hle.trans (Finset.single_le_sum (fun i _ ↦ hB_j_nn i) hmem)
  have hu_cd_all : ∀ t ∈ Set.Icc 0 δ, ContDiff ℝ (2 * m) (fun z ↦ u z t) := fun t ht ↦ by
    rw [hu_duh t ht]
    exact (contDiff_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd ht.1).add
      (contDiff_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip ht)
  have hu_bd_all : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 δ, ∀ j ≤ 2 * m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M := by
    refine ⟨C₁ * M₀ + M_D, by positivity, fun t ht j hj x ↦ ?_⟩
    rw [hu_duh t ht]
    have hcd1 : ContDiffAt ℝ (j : ℕ) (polyharmonicFlow m hm u₀ t) x :=
      ((contDiff_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd ht.1).of_le
        (by exact_mod_cast hj)).contDiffAt
    have hcd2 : ContDiffAt ℝ (j : ℕ) (polyharmonicDuhamel m hm G t) x :=
      ((contDiff_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip ht).of_le
        (by exact_mod_cast hj)).contDiffAt
    rw [iteratedFDeriv_add_apply hcd1 hcd2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hD_bd t ht j hj x))
    exact norm_iteratedFDeriv_polyharmonicFlow_le_of_contDiff hm hu₀_cd hu₀_bd hj (hM₀ j hj) ht.1 x
  refine ⟨u, hu_init, hu_cont, hu_bd_all, ?_, ?_, ?_⟩
  · have hflow_lap : ContinuousOn
        (fun p : E × ℝ ↦
          InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm u₀ p.2) p.1)
        (Set.univ ×ˢ Set.Icc 0 δ) :=
      (continuousOn_iteratedLaplacian_polyharmonicFlow_of_buc hm hu₀_cd hu₀_bd hu₀_uc).mono
        (Set.prod_mono_right fun _ ht ↦ ht.1)
    have hduh_lap : ContinuousOn
        (fun p : E × ℝ ↦
          InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G p.2) p.1)
        (Set.univ ×ˢ Set.Icc 0 δ) :=
      continuousOn_iteratedLaplacian_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip
    refine ((continuousOn_const (c := (-1 : ℝ) ^ m)).mul (hflow_lap.add hduh_lap)).congr
      fun p hp ↦ ?_
    have hcd1 := contDiff_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd hp.2.1
    have hcd2 := contDiff_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip hp.2
    rw [show (fun z ↦ u z p.2) = polyharmonicFlow m hm u₀ p.2 + polyharmonicDuhamel m hm G p.2
      from hu_duh p.2 hp.2, iteratedLaplacian_add_of_contDiff hcd1 hcd2]
    rfl
  · intro t ht
    refine ⟨hu_cd_all t ht, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨M, _, hM⟩ := hu_bd_all
      exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM t ht j hj x⟩
    · rw [hu_duh t ht]
      have hcd1 := contDiff_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd ht.1
      have hcd2 := contDiff_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip ht
      rw [iteratedFDeriv_add hcd1 hcd2]
      exact (uniformContinuous_iteratedFDeriv_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd
        hu₀_uc ht.1).add (uniformContinuous_iteratedFDeriv_polyharmonicDuhamel hm hG_cont hG_bdd
        hG_lip ht)
  · intro x t ht
    have ht_Icc : t ∈ Set.Icc 0 δ := ⟨ht.1.le, ht.2.le⟩
    have hd_flow := hasDerivAt_polyharmonicFlow hm hu₀_cd.continuous.aestronglyMeasurable
      hu₀_B ht.1 x
    have hd_duh := hasDerivAt_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip ht x
    have hd_sum : HasDerivAt (u x)
        ((-((-1 : ℝ) ^ m *
            InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm u₀ t) x)) +
          (-((-1 : ℝ) ^ m *
            InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x) +
            G x t)) t := by
      refine (hd_flow.add hd_duh).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      dsimp only [Pi.add_apply]
      rw [hu_eq τ ⟨hτ.1.le, hτ.2.le⟩ x, polyharmonicDuhamel_def]
    have hcd1 := contDiff_polyharmonicFlow_of_contDiff hm hu₀_cd hu₀_bd ht.1.le
    have hcd2 := contDiff_polyharmonicDuhamel hm hG_cont hG_bdd hG_lip ht_Icc
    have hΔ_eq : InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x =
        InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm u₀ t) x +
          InnerProductSpace.iteratedLaplacian m (polyharmonicDuhamel m hm G t) x := by
      rw [hu_duh t ht_Icc]
      exact iteratedLaplacian_add_of_contDiff hcd1 hcd2
    refine ⟨hd_sum.differentiableAt, ?_⟩
    rw [hd_sum.deriv, hΔ_eq]
    dsimp only [G]
    ring

end LocalClassical

/-! ### 3. Maximal Classical Continuation and Blow-Up Alternative -/

section MaximalContinuation

private def IsClassicalSolOnOpen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (f : ℝ → ℝ) (u₀ : E → ℝ) (T : ℝ)
    (u : E → ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ x : E, u x 0 = u₀ x) ∧
    (∀ T₁ : ℝ, 0 ≤ T₁ → T₁ < T →
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x : E,
        ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
      ContinuousOn
        (fun p : E × ℝ ↦
          (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z p.2) p.1)
        (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
    (∀ t : ℝ, 0 ≤ t → t < T →
      ContDiff ℝ (2 * m) (fun z ↦ u z t) ∧
      (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖)) ∧
      UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u z t))) ∧
    (∀ x : E, ∀ t : ℝ, 0 < t → t < T →
      DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t =
        -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x) + f (u x t))

private lemma isClassicalSolOnOpen_unique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {u₀ : E → ℝ} {T₁ T₂ : ℝ} {u₁ u₂ : E → ℝ → ℝ}
    (h₁ : IsClassicalSolOnOpen m f u₀ T₁ u₁) (h₂ : IsClassicalSolOnOpen m f u₀ T₂ u₂) :
    ∀ t : ℝ, 0 ≤ t → t < T₁ → t < T₂ → ∀ x : E, u₁ x t = u₂ x t := by
  intro t ht0 ht1 ht2 x
  refine classicalPolyharmonic_unique hm hf
    ⟨WithTop.coe_pos.mpr h₁.1, h₁.2.1,
      fun T' h0 hT' ↦ ⟨(h₁.2.2.1 T' h0 (WithTop.coe_lt_coe.mp hT')).1,
        (h₁.2.2.1 T' h0 (WithTop.coe_lt_coe.mp hT')).2.1⟩,
      fun s hs0 hsT ↦ h₁.2.2.2.1 s hs0 (WithTop.coe_lt_coe.mp hsT),
      fun y s hs0 hsT ↦ h₁.2.2.2.2 y s hs0 (WithTop.coe_lt_coe.mp hsT)⟩
    ⟨WithTop.coe_pos.mpr h₂.1, h₂.2.1,
      fun T' h0 hT' ↦ ⟨(h₂.2.2.1 T' h0 (WithTop.coe_lt_coe.mp hT')).1,
        (h₂.2.2.1 T' h0 (WithTop.coe_lt_coe.mp hT')).2.1⟩,
      fun s hs0 hsT ↦ h₂.2.2.2.1 s hs0 (WithTop.coe_lt_coe.mp hsT),
      fun y s hs0 hsT ↦ h₂.2.2.2.2 y s hs0 (WithTop.coe_lt_coe.mp hsT)⟩
    t ht0 (WithTop.coe_lt_coe.mpr ht1) (WithTop.coe_lt_coe.mpr ht2) x

private lemma exists_glued_classicalSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {u₀ : E → ℝ} {Tmax : WithTop ℝ} (hTmax : (0 : WithTop ℝ) < Tmax)
    {Tseq : ℕ → ℝ} {vseq : ℕ → E → ℝ → ℝ}
    (hv : ∀ n : ℕ, IsClassicalSolOnOpen m f u₀ (Tseq n) (vseq n))
    (hcof : ∀ t : ℝ, (t : WithTop ℝ) < Tmax → ∃ n : ℕ, t < Tseq n) :
    ∃ u : E → ℝ → ℝ,
      (0 : WithTop ℝ) < Tmax ∧
      (∀ x : E, u x 0 = u₀ x) ∧
      (∀ T₁ : ℝ, 0 ≤ T₁ → (T₁ : WithTop ℝ) < Tmax →
        ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
        ContinuousOn
          (fun p : E × ℝ ↦
            (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z p.2) p.1)
          (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax →
        ContDiff ℝ (2 * m) (fun z ↦ u z t) ∧
        (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u z t))) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < Tmax →
        DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x) +
            f (u x t)) := by
  classical
  let u : E → ℝ → ℝ := fun x t ↦
    if h : ∃ n : ℕ, 0 ≤ t ∧ t < Tseq n then vseq (Nat.find h) x t else u₀ x
  have hu_eq : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t < Tseq n → ∀ x : E, u x t = vseq n x t := by
    intro n t ht0 htn x
    have hex : ∃ k : ℕ, 0 ≤ t ∧ t < Tseq k := ⟨n, ht0, htn⟩
    dsimp only [u]
    rw [dite_eq_left hex]
    exact isClassicalSolOnOpen_unique hm hf (hv (Nat.find hex)) (hv n) t ht0
      (Nat.find_spec hex).2 htn x
  refine ⟨u, hTmax, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := hcof 0 hTmax
    rw [hu_eq n le_rfl hn x, (hv n).2.1 x]
  · intro T₁ hT₁_0 hT₁_T
    obtain ⟨n, hn⟩ := hcof T₁ hT₁_T
    obtain ⟨hcont, hbdd, hlap⟩ := (hv n).2.2.1 T₁ hT₁_0 hn
    have heq_slice : ∀ t ∈ Set.Icc 0 T₁, (fun z : E ↦ u z t) = fun z : E ↦ vseq n z t :=
      fun t ht ↦ funext fun z ↦ hu_eq n ht.1 (ht.2.trans_lt hn) z
    refine ⟨hcont.congr fun p hp ↦ hu_eq n hp.2.1 (hp.2.2.trans_lt hn) p.1, ?_,
      hlap.congr fun p hp ↦ by rw [heq_slice p.2 hp.2]⟩
    rcases hbdd with ⟨M, hM0, hM⟩
    exact ⟨M, hM0, fun t ht j hj x ↦ by rw [heq_slice t ht]; exact hM t ht j hj x⟩
  · intro t ht0 htT
    obtain ⟨n, hn⟩ := hcof t htT
    have heq_slice : (fun z : E ↦ u z t) = fun z : E ↦ vseq n z t :=
      funext fun z ↦ hu_eq n ht0 hn z
    rw [heq_slice]
    exact (hv n).2.2.2.1 t ht0 hn
  · intro x t ht0 htT
    obtain ⟨n, hn⟩ := hcof t htT
    have hnhds : Set.Ioo 0 (Tseq n) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht0, hn⟩
    have hev : u x =ᶠ[𝓝 t] vseq n x := by
      filter_upwards [hnhds] with τ hτ
      exact hu_eq n hτ.1.le hτ.2 x
    have heq_slice : (fun z : E ↦ u z t) = fun z : E ↦ vseq n z t :=
      funext fun z ↦ hu_eq n ht0.le hn z
    obtain ⟨hdiff, hpde⟩ := (hv n).2.2.2.2 x t ht0 hn
    refine ⟨hdiff.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.deriv_eq, hpde, heq_slice, hu_eq n ht0.le hn x]

private lemma hasDerivWithinAt_Ici_zero_of_continuousWithinAt {g g' : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hg_cont : ContinuousOn g (Set.Icc 0 δ))
    (hg_deriv : ∀ s ∈ Set.Ioo 0 δ, HasDerivAt g (g' s) s)
    (hg'_cont : ContinuousWithinAt g' (Set.Ici 0) 0) :
    HasDerivWithinAt g (g' 0) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIci_diff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h0, hne⟩ ↦ lt_of_le_of_ne h0 (Ne.symm hne), fun h0 ↦ ⟨h0.le, h0.ne'⟩⟩
  rw [hIci_diff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp hg'_cont ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun {h} hh hdist ↦ ?_⟩
  have hh_pos : 0 < h := hh
  have hh_lt : h < min δ η := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hh_pos] using hdist
  have hh_δ : h < δ := hh_lt.trans_le (min_le_left _ _)
  have hh_η : h < η := hh_lt.trans_le (min_le_right _ _)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hh_pos
    (hg_cont.mono (Set.Icc_subset_Icc_right hh_δ.le))
    (fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans hh_δ⟩)
  have hc_lt_η : dist c 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans hh_η
  have hslope_eq : slope g 0 h = g' c := by
    rw [slope_def_field, ← hslope]
  rw [hslope_eq]
  exact hη hc.1.le hc_lt_η

private lemma isClassicalSolOnOpen_extend {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {u₀ : E → ℝ} {Tstar : ℝ} {u : E → ℝ → ℝ}
    (hu_sol :
      (∀ x : E, u x 0 = u₀ x) ∧
      (∀ T₁ : ℝ, 0 ≤ T₁ → T₁ < Tstar →
        ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
        ContinuousOn
          (fun p : E × ℝ ↦
            (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z p.2) p.1)
          (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
      (∀ t : ℝ, 0 ≤ t → t < Tstar →
        ContDiff ℝ (2 * m) (fun z ↦ u z t) ∧
        (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u z t))) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → t < Tstar →
        DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x) +
            f (u x t)))
    {t₀ B : ℝ} (ht₀_nn : 0 ≤ t₀) (ht₀_lt : t₀ < Tstar) (hB : ∀ x : E, |u x t₀| ≤ B) :
    ∃ v : E → ℝ → ℝ,
      IsClassicalSolOnOpen m f u₀ (t₀ + localMildHorizon E m hm f B) v := by
  rcases hu_sol with ⟨hu_init, hu_reg, hu_buc, hu_pde⟩
  obtain ⟨hw_cd, _, hw_uc⟩ := hu_buc t₀ ht₀_nn ht₀_lt
  obtain ⟨M_u₀, _, hM_u₀⟩ := (hu_reg t₀ ht₀_nn ht₀_lt).2.1
  have hu_t₀_bd : ∀ j ≤ 2 * m, ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j (fun z ↦ u z t₀) x‖ ≤ M :=
    fun j hj ↦ ⟨M_u₀, fun x ↦ hM_u₀ t₀ (Set.right_mem_Icc.mpr ht₀_nn) j hj x⟩
  let δ := localMildHorizon E m hm f B
  have hδ_pos : 0 < δ := localMildHorizon_pos hm f B
  obtain ⟨w, hw_init, hw_cont, ⟨M_w, _, hMw⟩, hw_lap_cont, hw_buc, hw_pde⟩ :=
    exists_local_classicalPolyharmonicSol hm hf hB hw_cd hu_t₀_bd hw_uc
  let u_ext : E → ℝ → ℝ := fun x t ↦ if t ≤ t₀ then u x t else w x (t - t₀)
  have heq_left : ∀ x : E, ∀ t : ℝ, t ≤ t₀ → u_ext x t = u x t :=
    fun x t ht ↦ ite_eq_left_iff.mpr (fun h ↦ absurd ht h)
  have heq_right : ∀ x : E, ∀ t : ℝ, t₀ ≤ t → u_ext x t = w x (t - t₀) := fun x t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [u_ext, le_rfl, ↓reduceIte, sub_self, hw_init x]
    · simp only [u_ext, not_le.mpr hlt, ↓reduceIte]
  have heq_slice_left : ∀ t : ℝ, t ≤ t₀ → (fun z : E ↦ u_ext z t) = fun z : E ↦ u z t :=
    fun t ht ↦ funext fun z ↦ heq_left z t ht
  have heq_slice_right : ∀ t : ℝ, t₀ ≤ t → (fun z : E ↦ u_ext z t) = fun z : E ↦ w z (t - t₀) :=
    fun t ht ↦ funext fun z ↦ heq_right z t ht
  refine ⟨u_ext, add_pos_of_nonneg_of_pos ht₀_nn hδ_pos, fun x ↦ ?_, fun T₁ hT₁_0 hT₁_lt ↦ ?_,
    fun t ht0 ht_lt ↦ ?_, fun x t ht0 ht_lt ↦ ?_⟩
  · rw [heq_left x 0 ht₀_nn, hu_init x]
  · by_cases hT₁_le : T₁ ≤ t₀
    · obtain ⟨hu_c, ⟨M_u, hMu_nn, hMu⟩, hu_lap⟩ := hu_reg T₁ hT₁_0 (hT₁_le.trans_lt ht₀_lt)
      refine ⟨hu_c.congr fun p hp ↦ heq_left p.1 p.2 (hp.2.2.trans hT₁_le),
        ⟨M_u, hMu_nn, fun t ht j hj x ↦ ?_⟩,
        hu_lap.congr fun p hp ↦ by rw [heq_slice_left p.2 (hp.2.2.trans hT₁_le)]⟩
      rw [heq_slice_left t (ht.2.trans hT₁_le)]
      exact hMu t ht j hj x
    · have ht₀_T₁ : t₀ < T₁ := lt_of_not_ge hT₁_le
      obtain ⟨hu_c, ⟨M_u, hMu_nn, hMu⟩, hu_lap⟩ := hu_reg t₀ ht₀_nn ht₀_lt
      have hshift_cont : Continuous (fun p : E × ℝ ↦ (p.1, p.2 - t₀)) :=
        continuous_fst.prodMk (continuous_snd.sub continuous_const)
      have hshift_maps : Set.MapsTo (fun p : E × ℝ ↦ (p.1, p.2 - t₀))
          (Set.univ ×ˢ Set.Icc t₀ T₁) (Set.univ ×ˢ Set.Icc 0 δ) := fun p hp ↦
        ⟨Set.mem_univ _, sub_nonneg.mpr hp.2.1, by linarith [hp.2.2, hT₁_lt]⟩
      have hunion : (Set.univ : Set E) ×ˢ Set.Icc 0 T₁ =
          ((Set.univ : Set E) ×ˢ Set.Icc 0 t₀) ∪ ((Set.univ : Set E) ×ˢ Set.Icc t₀ T₁) := by
        rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc ht₀_nn ht₀_T₁.le]
      have hc_left : ContinuousOn (Function.uncurry u_ext) (Set.univ ×ˢ Set.Icc 0 t₀) :=
        hu_c.congr fun p hp ↦ heq_left p.1 p.2 hp.2.2
      have hc_right : ContinuousOn (Function.uncurry u_ext) (Set.univ ×ˢ Set.Icc t₀ T₁) :=
        (hw_cont.comp hshift_cont.continuousOn hshift_maps).congr fun p hp ↦
          heq_right p.1 p.2 hp.2.1
      have hlap_left : ContinuousOn
          (fun p : E × ℝ ↦
            (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u_ext z p.2) p.1)
          (Set.univ ×ˢ Set.Icc 0 t₀) :=
        hu_lap.congr fun p hp ↦ by rw [heq_slice_left p.2 hp.2.2]
      have hlap_right : ContinuousOn
          (fun p : E × ℝ ↦
            (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u_ext z p.2) p.1)
          (Set.univ ×ˢ Set.Icc t₀ T₁) :=
        (hw_lap_cont.comp hshift_cont.continuousOn hshift_maps).congr fun p hp ↦ by
          dsimp only [Function.comp_apply]
          rw [heq_slice_right p.2 hp.2.1]
      refine ⟨?_, ⟨max M_u M_w, le_max_of_le_left hMu_nn, fun t ht j hj x ↦ ?_⟩, ?_⟩
      · rw [hunion]
        exact hc_left.union_of_isClosed hc_right (isClosed_univ.prod isClosed_Icc)
          (isClosed_univ.prod isClosed_Icc)
      · by_cases ht_le : t ≤ t₀
        · rw [heq_slice_left t ht_le]
          exact (hMu t ⟨ht.1, ht_le⟩ j hj x).trans (le_max_left _ _)
        · have ht_ge : t₀ ≤ t := le_of_not_ge ht_le
          rw [heq_slice_right t ht_ge]
          exact (hMw (t - t₀) ⟨sub_nonneg.mpr ht_ge, by linarith [ht.2, hT₁_lt]⟩ j hj x).trans
            (le_max_right _ _)
      · rw [hunion]
        exact hlap_left.union_of_isClosed hlap_right (isClosed_univ.prod isClosed_Icc)
          (isClosed_univ.prod isClosed_Icc)
  · by_cases ht_le : t ≤ t₀
    · rw [heq_slice_left t ht_le]
      exact hu_buc t ht0 (ht_le.trans_lt ht₀_lt)
    · have ht_ge : t₀ ≤ t := le_of_not_ge ht_le
      rw [heq_slice_right t ht_ge]
      exact hw_buc (t - t₀) ⟨sub_nonneg.mpr ht_ge, by linarith⟩
  · rcases lt_trichotomy t t₀ with htt₀ | rfl | htt₀
    · obtain ⟨hdiff, hpde⟩ := hu_pde x t ht0 (htt₀.trans ht₀_lt)
      have hev : u_ext x =ᶠ[𝓝 t] u x := by
        filter_upwards [isOpen_Iio.mem_nhds htt₀] with τ hτ
        exact heq_left x τ (le_of_lt hτ)
      refine ⟨hdiff.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq, hpde, heq_slice_left t htt₀.le, heq_left x t htt₀.le]
    · obtain ⟨hdiff_l, hpde_l⟩ := hu_pde x t ht0 ht₀_lt
      let D₀ : ℝ := -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x) +
        f (u x t)
      have hw0_eq : (fun z : E ↦ w z 0) = fun z : E ↦ u z t := funext fun z ↦ hw_init z
      have hleft : HasDerivWithinAt (u_ext x) D₀ (Set.Iic t) t := by
        have hd_in : HasDerivWithinAt (u x) D₀ (Set.Iic t) t := by
          dsimp only [D₀]
          rw [← hpde_l]
          exact hdiff_l.hasDerivAt.hasDerivWithinAt
        exact hd_in.congr (fun τ hτ ↦ heq_left x τ hτ) (heq_left x t le_rfl)
      have hf_cont : Continuous f := continuous_of_locallyLipschitz hf
      let rhs : ℝ → ℝ := fun s ↦
        -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ w z s) x) + f (w x s)
      have hrhs_cont : ContinuousOn rhs (Set.Icc 0 δ) := by
        have h1 : ContinuousOn
            (fun s : ℝ ↦ (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ w z s) x)
            (Set.Icc 0 δ) :=
          hw_lap_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
            ⟨Set.mem_univ _, hs⟩
        have h2 : ContinuousOn (fun s : ℝ ↦ f (w x s)) (Set.Icc 0 δ) :=
          hf_cont.continuousOn.comp
            (hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
              ⟨Set.mem_univ _, hs⟩) (fun _ _ ↦ Set.mem_univ _)
        exact h1.neg.add h2
      have hIcc_nhds : Set.Icc 0 δ ∈ 𝓝[≥] (0 : ℝ) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
      have hrhs_cwa : ContinuousWithinAt rhs (Set.Ici 0) 0 :=
        (hrhs_cont 0 (Set.left_mem_Icc.mpr hδ_pos.le)).mono_of_mem_nhdsWithin hIcc_nhds
      have hw_right : HasDerivWithinAt (w x) D₀ (Set.Ici 0) 0 := by
        have hD₀_eq : rhs 0 = D₀ := by
          dsimp only [rhs, D₀]
          rw [hw0_eq, hw_init x]
        rw [← hD₀_eq]
        refine hasDerivWithinAt_Ici_zero_of_continuousWithinAt hδ_pos ?_ ?_ hrhs_cwa
        · exact hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦
            ⟨Set.mem_univ _, hs⟩
        · intro s hs
          obtain ⟨hd, hpde⟩ := hw_pde x s hs
          dsimp only [rhs]
          rw [← hpde]
          exact hd.hasDerivAt
      have hright_w : HasDerivWithinAt (fun τ ↦ w x (τ - t)) D₀ (Set.Ici t) t := by
        have hsub : HasDerivWithinAt (fun τ : ℝ ↦ τ - t) 1 (Set.Ici t) t :=
          ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
        have hcomp : HasDerivWithinAt ((w x) ∘ fun τ : ℝ ↦ τ - t) (D₀ * 1) (Set.Ici t) t :=
          HasDerivWithinAt.comp t (by simpa only [sub_self] using hw_right) hsub
            fun τ (hτ : t ≤ τ) ↦ Set.mem_Ici.mpr (sub_nonneg.mpr hτ)
        simpa only [Function.comp_def, mul_one] using hcomp
      have hright : HasDerivWithinAt (u_ext x) D₀ (Set.Ici t) t :=
        hright_w.congr (fun τ hτ ↦ heq_right x τ hτ) (heq_right x t le_rfl)
      have hd_univ : HasDerivWithinAt (u_ext x) D₀ (Set.Iic t ∪ Set.Ici t) t :=
        hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hd_univ
      refine ⟨hd_univ.differentiableAt, ?_⟩
      rw [hd_univ.deriv, heq_slice_left t le_rfl, heq_left x t le_rfl]
    · have hs_Ioo : t - t₀ ∈ Set.Ioo 0 δ := ⟨sub_pos.mpr htt₀, by linarith⟩
      obtain ⟨hdiff_w, hpde_w⟩ := hw_pde x (t - t₀) hs_Ioo
      have hcomp : HasDerivAt (fun τ ↦ w x (τ - t₀)) (deriv (w x) (t - t₀) * 1) t :=
        hdiff_w.hasDerivAt.comp t ((hasDerivAt_id t).sub_const t₀)
      have hev : u_ext x =ᶠ[𝓝 t] fun τ ↦ w x (τ - t₀) := by
        filter_upwards [isOpen_Ioi.mem_nhds htt₀] with τ hτ
        exact heq_right x τ (le_of_lt hτ)
      have hd := hcomp.congr_of_eventuallyEq hev
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv, mul_one, hpde_w, heq_slice_right t htt₀.le, heq_right x t htt₀.le]

/-- **Maximal classical existence and `L^∞` blow-up alternative** for the semilinear
polyharmonic parabolic Cauchy problem `∂_t u = -(-1)^m Δ^m u + f(u)` on `E` (`m ≥ 1`): for every
locally Lipschitz nonlinearity `f : ℝ → ℝ` and initial datum `u₀ ∈ BUC^{2m}(E)`, there exist a
maximal existence horizon `Tmax ∈ (0, ∞]` and a classical bounded solution `u` on `E × [0, Tmax)`
such that if `Tmax = T < ∞`, then `sup_{x ∈ E} |u(x, t)| → +∞` as `t → T⁻`. -/
theorem exists_maximal_classicalPolyharmonicSol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b|)
    {u₀ : E → ℝ}
    (hu₀_cd : ContDiff ℝ (2 * m) u₀)
    (hu₀_bd : ∀ j ≤ 2 * m, ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j u₀ x‖ ≤ M)
    (hu₀_uc : UniformContinuous (iteratedFDeriv ℝ (2 * m) u₀)) :
    ∃ Tmax : WithTop ℝ, ∃ u : E → ℝ → ℝ,
      (0 : WithTop ℝ) < Tmax ∧
      (∀ x : E, u x 0 = u₀ x) ∧
      (∀ T₁ : ℝ, 0 ≤ T₁ → (T₁ : WithTop ℝ) < Tmax →
        ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T₁) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T₁, ∀ j ≤ 2 * m, ∀ x : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖ ≤ M) ∧
        ContinuousOn
          (fun p : E × ℝ ↦
            (-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z p.2) p.1)
          (Set.univ ×ˢ Set.Icc 0 T₁)) ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax →
        ContDiff ℝ (2 * m) (fun z ↦ u z t) ∧
        (∀ j ≤ 2 * m, BddAbove (Set.range fun x : E ↦ ‖iteratedFDeriv ℝ j (fun z ↦ u z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * m) (fun z ↦ u z t))) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < Tmax →
        DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t =
          -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (fun z ↦ u z t) x) +
            f (u x t)) ∧
      (∀ T : ℝ, Tmax = (T : WithTop ℝ) →
        Filter.Tendsto (fun t ↦ ⨆ x : E, |u x t|) (nhdsWithin T (Set.Iio T)) Filter.atTop) := by
  classical
  let S : Set ℝ := {T : ℝ | 0 < T ∧ ∃ v : E → ℝ → ℝ, IsClassicalSolOnOpen m f u₀ T v}
  obtain ⟨B₀, hB₀⟩ := hu₀_bd 0 (Nat.zero_le _)
  have hu₀_B₀ : ∀ x : E, |u₀ x| ≤ B₀ := fun x ↦ by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB₀ x
  let δ₀ := localMildHorizon E m hm f B₀
  have hδ₀_pos : 0 < δ₀ := localMildHorizon_pos hm f B₀
  have hδ₀_mem : δ₀ ∈ S := by
    obtain ⟨w, hw_init, hw_cont, hw_bd, hw_lap, hw_buc, hw_pde⟩ :=
      exists_local_classicalPolyharmonicSol hm hf hu₀_B₀ hu₀_cd hu₀_bd hu₀_uc
    refine ⟨hδ₀_pos, w, hδ₀_pos, hw_init, fun T₁ _ hT₁_lt ↦ ?_,
      fun t ht0 ht_lt ↦ hw_buc t ⟨ht0, ht_lt.le⟩, fun x t ht0 ht_lt ↦ hw_pde x t ⟨ht0, ht_lt⟩⟩
    have hsub : (Set.univ : Set E) ×ˢ Set.Icc 0 T₁ ⊆ Set.univ ×ˢ Set.Icc 0 δ₀ :=
      Set.prod_mono_right (Set.Icc_subset_Icc_right hT₁_lt.le)
    rcases hw_bd with ⟨M, hM0, hM⟩
    exact ⟨hw_cont.mono hsub, ⟨M, hM0, fun t ht ↦ hM t ⟨ht.1, ht.2.trans hT₁_lt.le⟩⟩,
      hw_lap.mono hsub⟩
  have hS_ne : S.Nonempty := ⟨δ₀, hδ₀_mem⟩
  by_cases hbdd : BddAbove S
  · let Tstar : ℝ := sSup S
    have hTstar_pos : 0 < Tstar := hδ₀_pos.trans_le (le_csSup hbdd hδ₀_mem)
    have hseq : ∀ n : ℕ, ∃ T : ℝ, T ∈ S ∧ Tstar - 1 / ((n : ℝ) + 1) < T := fun n ↦
      exists_lt_of_lt_csSup hS_ne (sub_lt_self Tstar (by positivity))
    let Tseq : ℕ → ℝ := fun n ↦ Classical.choose (hseq n)
    have hTseq_mem : ∀ n : ℕ, Tseq n ∈ S := fun n ↦ (Classical.choose_spec (hseq n)).1
    have hTseq_gt : ∀ n : ℕ, Tstar - 1 / ((n : ℝ) + 1) < Tseq n :=
      fun n ↦ (Classical.choose_spec (hseq n)).2
    let vseq : ℕ → E → ℝ → ℝ := fun n ↦ Classical.choose (hTseq_mem n).2
    have hvseq : ∀ n : ℕ, IsClassicalSolOnOpen m f u₀ (Tseq n) (vseq n) :=
      fun n ↦ Classical.choose_spec (hTseq_mem n).2
    have hcof : ∀ t : ℝ, (t : WithTop ℝ) < (Tstar : WithTop ℝ) → ∃ n : ℕ, t < Tseq n := by
      intro t ht
      have ht_lt : t < Tstar := WithTop.coe_lt_coe.mp ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht_lt)
      refine ⟨n, ?_⟩
      linarith [hTseq_gt n]
    obtain ⟨u, hpos, hinit, hreg, hbuc, hpde⟩ :=
      exists_glued_classicalSol hm hf (WithTop.coe_pos.mpr hTstar_pos) hvseq hcof
    refine ⟨(Tstar : WithTop ℝ), u, hpos, hinit, hreg, hbuc, hpde, fun T hT ↦ ?_⟩
    obtain rfl : Tstar = T := by
      simpa only [WithTop.coe_eq_coe] using hT
    rw [Filter.tendsto_atTop]
    intro M
    let B : ℝ := max M 0
    let δ : ℝ := localMildHorizon E m hm f B
    have hδ_pos : 0 < δ := localMildHorizon_pos hm f B
    let t_thresh : ℝ := max 0 (Tstar - δ / 2)
    have ht_thresh : t_thresh < Tstar := max_lt hTstar_pos (sub_lt_self Tstar (half_pos hδ_pos))
    filter_upwards [Ioo_mem_nhdsLT ht_thresh] with t ht
    have ht0 : 0 ≤ t := (le_max_left 0 (Tstar - δ / 2)).trans ht.1.le
    have ht_Tstar : t < Tstar := ht.2
    have hbdd_range : BddAbove (Set.range fun x : E ↦ |u x t|) := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (hbuc t ht0 (WithTop.coe_lt_coe.mpr ht_Tstar)).2.1 0 (Nat.zero_le _)
    by_contra hlt
    have hsup_lt : (⨆ x : E, |u x t|) < M := not_le.mp hlt
    have hB_pt : ∀ x : E, |u x t| ≤ B := fun x ↦
      (le_ciSup hbdd_range x).trans (hsup_lt.le.trans (le_max_left M 0))
    obtain ⟨v_ext, hv_ext⟩ := isClassicalSolOnOpen_extend hm hf
      ⟨hinit, fun T₁ h0 hT₁ ↦ hreg T₁ h0 (WithTop.coe_lt_coe.mpr hT₁),
        fun s hs0 hsT ↦ hbuc s hs0 (WithTop.coe_lt_coe.mpr hsT),
        fun y s hs0 hsT ↦ hpde y s hs0 (WithTop.coe_lt_coe.mpr hsT)⟩
      ht0 ht_Tstar hB_pt
    have hmem : t + δ ∈ S := ⟨add_pos_of_nonneg_of_pos ht0 hδ_pos, v_ext, hv_ext⟩
    have hle_sup : t + δ ≤ Tstar := le_csSup hbdd hmem
    have hgt_thresh : Tstar - δ / 2 < t := (le_max_right 0 (Tstar - δ / 2)).trans_lt ht.1
    linarith
  · have hseq : ∀ n : ℕ, ∃ T : ℝ, T ∈ S ∧ (n : ℝ) + 1 < T := fun n ↦ by
      rw [not_bddAbove_iff] at hbdd
      exact hbdd ((n : ℝ) + 1)
    let Tseq : ℕ → ℝ := fun n ↦ Classical.choose (hseq n)
    have hTseq_mem : ∀ n : ℕ, Tseq n ∈ S := fun n ↦ (Classical.choose_spec (hseq n)).1
    have hTseq_gt : ∀ n : ℕ, (n : ℝ) + 1 < Tseq n :=
      fun n ↦ (Classical.choose_spec (hseq n)).2
    let vseq : ℕ → E → ℝ → ℝ := fun n ↦ Classical.choose (hTseq_mem n).2
    have hvseq : ∀ n : ℕ, IsClassicalSolOnOpen m f u₀ (Tseq n) (vseq n) :=
      fun n ↦ Classical.choose_spec (hTseq_mem n).2
    have hcof : ∀ t : ℝ, (t : WithTop ℝ) < ⊤ → ∃ n : ℕ, t < Tseq n := by
      intro t _
      refine ⟨Nat.floor (max t 0), ?_⟩
      have hfloor := Nat.lt_floor_add_one (max t 0)
      exact ((le_max_left t 0).trans_lt hfloor).trans (hTseq_gt _)
    obtain ⟨u, hpos, hinit, hreg, hbuc, hpde⟩ :=
      exists_glued_classicalSol hm hf (WithTop.coe_lt_top 0) hvseq hcof
    refine ⟨⊤, u, hpos, hinit, hreg, hbuc, hpde, fun T hT ↦ ?_⟩
    exact absurd hT (WithTop.top_ne_coe)

end MaximalContinuation

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` exercising local classical existence,
maximal continuation, and uniqueness against the explicit solution `u(x, t) = exp(t)` for
`f(r) = r` and `u₀ ≡ 1`. -/
example :
    let E := EuclideanSpace ℝ (Fin 1)
    ∃ Tmax : WithTop ℝ, ∃ u : E → ℝ → ℝ,
      (1 : WithTop ℝ) < Tmax ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax → ∀ x : E, u x t = Real.exp t) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let f : ℝ → ℝ := id
  let u₀ : E → ℝ := fun _ ↦ 1
  have hf : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |f a - f b| ≤ L * |a - b| := fun _ _ ↦
    ⟨1, zero_le_one, fun a b _ _ ↦ by simp [f]⟩
  have hu₀_cd : ContDiff ℝ (2 * 1) u₀ := contDiff_const
  have hu₀_bd : ∀ j ≤ 2 * 1, ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ j u₀ x‖ ≤ M := fun j _ ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨1, fun x ↦ by simp [u₀, norm_iteratedFDeriv_zero]⟩
    · exact ⟨0, fun x ↦ by rw [iteratedFDeriv_const_of_ne hj]; simp⟩
  have hu₀_uc : UniformContinuous (iteratedFDeriv ℝ (2 * 1) u₀) := by
    rw [show iteratedFDeriv ℝ (2 * 1) u₀ = 0 from
      iteratedFDeriv_const_of_ne (by norm_num : 2 * 1 ≠ 0) (1 : ℝ)]
    exact uniformContinuous_const
  obtain ⟨Tmax, u, hpos, hinit, hreg, hbuc, hpde, hblow⟩ :=
    exists_maximal_classicalPolyharmonicSol (E := E) (le_refl 1) hf hu₀_cd hu₀_bd hu₀_uc
  let u_exp : E → ℝ → ℝ := fun _ t ↦ Real.exp t
  have hexp_sol : (0 : WithTop ℝ) < ⊤ ∧
      (∀ x : E, u_exp x 0 = u₀ x) ∧
      (∀ T' : ℝ, 0 ≤ T' → (T' : WithTop ℝ) < ⊤ →
        ContinuousOn (Function.uncurry u_exp) (Set.univ ×ˢ Set.Icc 0 T') ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T', ∀ j ≤ 2 * 1, ∀ x : E,
          ‖iteratedFDeriv ℝ j (fun z ↦ u_exp z t) x‖ ≤ M) ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < ⊤ →
        ContDiff ℝ (2 * 1) (fun z ↦ u_exp z t) ∧
        (∀ j ≤ 2 * 1, BddAbove (Set.range fun x : E ↦
          ‖iteratedFDeriv ℝ j (fun z ↦ u_exp z t) x‖)) ∧
        UniformContinuous (iteratedFDeriv ℝ (2 * 1) (fun z ↦ u_exp z t))) ∧
      (∀ x : E, ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < ⊤ →
        DifferentiableAt ℝ (u_exp x) t ∧
        deriv (u_exp x) t =
          -((-1 : ℝ) ^ 1 * InnerProductSpace.iteratedLaplacian 1 (fun z ↦ u_exp z t) x) +
            f (u_exp x t)) := by
    refine ⟨WithTop.coe_lt_top 0, fun _ ↦ by simp [u_exp, u₀], fun T' _ _ ↦ ?_,
      fun t _ _ ↦ ⟨contDiff_const, fun j _ ↦ ?_, ?_⟩, fun x t _ _ ↦ ?_⟩
    · refine ⟨(Real.continuous_exp.comp continuous_snd).continuousOn,
        ⟨Real.exp T', (Real.exp_pos T').le, fun t ht j _ _ ↦ ?_⟩⟩
      rcases eq_or_ne j 0 with rfl | hj
      · simp [u_exp, norm_iteratedFDeriv_zero, Real.exp_le_exp.mpr ht.2]
      · rw [iteratedFDeriv_const_of_ne hj]; simp [(Real.exp_pos T').le]
    · rcases eq_or_ne j 0 with rfl | hj
      · exact ⟨Real.exp t, by rintro _ ⟨_, rfl⟩; simp [u_exp, norm_iteratedFDeriv_zero]⟩
      · exact ⟨0, by rintro _ ⟨_, rfl⟩; rw [iteratedFDeriv_const_of_ne hj]; simp⟩
    · rw [show iteratedFDeriv ℝ (2 * 1) (fun _ : E ↦ Real.exp t) = 0 from
        iteratedFDeriv_const_of_ne (by norm_num : 2 * 1 ≠ 0) (Real.exp t)]
      exact uniformContinuous_const
    · refine ⟨(Real.hasDerivAt_exp t).differentiableAt, ?_⟩
      rw [(Real.hasDerivAt_exp t).deriv, InnerProductSpace.iteratedLaplacian_const (le_refl 1)]
      simp [u_exp, f]
  have hTmax_gt : (1 : WithTop ℝ) < Tmax := by
    cases hT : Tmax with
    | top => exact WithTop.coe_lt_top 1
    | coe T =>
      by_contra hle
      have hT_le : T ≤ 1 := WithTop.coe_le_coe.mp (not_lt.mp hle)
      have htend := hblow T hT
      rw [Filter.tendsto_atTop] at htend
      obtain ⟨s, hs⟩ := ((htend (Real.exp 1 + 1)).and
        (Ioo_mem_nhdsLT (WithTop.coe_pos.mp (hT ▸ hpos)))).exists
      have h1 : Real.exp 1 + 1 ≤ ⨆ x : E, |u x s| := hs.1
      have hs0 : 0 ≤ s := hs.2.1.le
      have hs_lt : (s : WithTop ℝ) < Tmax := hT ▸ WithTop.coe_lt_coe.mpr hs.2.2
      have heq : ∀ x : E, u x s = Real.exp s := fun x ↦
        classicalPolyharmonic_unique (le_refl 1) hf
          ⟨hpos, hinit, fun T' h0 hT' ↦ ⟨(hreg T' h0 hT').1, (hreg T' h0 hT').2.1⟩, hbuc, hpde⟩
          hexp_sol s hs0 hs_lt (WithTop.coe_lt_top s) x
      simp_rw [heq, abs_of_pos (Real.exp_pos s), ciSup_const] at h1
      have h2 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (hs.2.2.le.trans hT_le)
      linarith
  refine ⟨Tmax, u, hTmax_gt, fun t ht0 htT x ↦ ?_⟩
  exact classicalPolyharmonic_unique (le_refl 1) hf
    ⟨hpos, hinit, fun T' h0 hT' ↦ ⟨(hreg T' h0 hT').1, (hreg T' h0 hT').2.1⟩, hbuc, hpde⟩
    hexp_sol t ht0 htT (WithTop.coe_lt_top t) x

end PaperLib.PolyharmonicParabolic
