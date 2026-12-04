/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.Domain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.RelaxationOscillation.BasinCapture
import PaperLib.Analysis.ODE.RelaxationOscillation.Geometry
import PaperLib.Analysis.ODE.RelaxationOscillation.PlanarFlow
import PaperLib.Analysis.ODE.RelaxationOscillation.PoincareReturn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Krupa–Szmolyan Planar Relaxation Oscillation and Slow-Manifold Asymptotics

Establishes singular-cycle separation, slow-flow sharpness, slow-branch traversal-time integral
identities, and the full Krupa–Szmolyan and Fenichel planar relaxation oscillation theorems under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for planar two-timescale
slow-fast ODE systems
$$\varepsilon \dot{x} = f(x, y), \qquad \dot{y} = g(x, y)$$
under the domain-localized relaxation oscillation predicate `ODE.IsRelaxationOscillatorOn`:

1. **Singular-cycle geometry, sharpness, and traversal-time formulas**:
   - `ODE.IsRelaxationOscillatorOn.notMem_singularCycleClosure_of_mid`: every point
     `(xStar, φ xStar)` on the open middle branch `xm < xStar < xM` is strictly separated from
     the closed singular relaxation cycle `singularCycleClosure φ xA xm xM xC`.
   - `ODE.no_periodicOrbit_slowFastField_of_zero_slow` and
     `ODE.no_periodicOrbit_shiftedCubic_zero_slow`: hypothesis-sharpness counterexamples refuting
     existence of any periodic orbit when the slow flow vanishes identically (`g = 0`), even when
     all fast-subsystem S-shaped cubic hypotheses hold.
   - `ODE.slowFastField_traversal_time_left_eq` and `ODE.slowFastField_traversal_time_right_eq`:
     exact change-of-variables traversal-time integral formulas along perturbed slow-manifold
     graphs `y = φ x ∓ ψ x`.
2. **Planar relaxation limit cycle and slow-manifold asymptotics**:
   - `ODE.krupaSzmolyan_exists_limitCycle`: existence, local uniqueness, Hausdorff convergence to
     `singularCycleClosure`, and orbital attraction of the relaxation limit cycle, proved
     unconditionally under standard Lean axioms by combining the contracting horizontal Poincaré
     return map (`PaperLib.ODE.exists_contracting_poincare_limitCycle`), global basin capture
     (`PaperLib.ODE.exists_basin_capture_to_section`), and local Lipschitz uniqueness.
   - `ODE.krupaSzmolyan_slowManifold_asymptotics`: $O(\varepsilon^{2/3})$ Fenichel–Airy
     slow-manifold graph representation and fast-jump time remainder bound along any relaxation
     limit-cycle family converging in Hausdorff distance to `singularCycleClosure`, proved
     unconditionally under standard Lean axioms via local uniqueness and minimal-period time-shift
     identification (`PaperLib.ODE.eq_shift_and_period_eq_of_isPlanarPeriodicOrbit_range_eq`).

## Main declarations

- `ODE.IsRelaxationOscillatorOn.notMem_singularCycleClosure_of_mid`,
  `ODE.no_periodicOrbit_slowFastField_of_zero_slow`,
  `ODE.no_periodicOrbit_shiftedCubic_zero_slow`,
  `ODE.slowFastField_traversal_time_left_eq`,
  `ODE.slowFastField_traversal_time_right_eq`.
- `ODE.krupaSzmolyan_exists_limitCycle`,
  `ODE.krupaSzmolyan_slowManifold_asymptotics`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped NNReal

open PaperLib.ODE

namespace ODE

/-! ## 1. Standard Lean Axiom Geometry, Sharpness Counterexamples, and Traversal Integrals -/

section StandardAxiomTheory

private lemma hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).1) v.1 t := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).2) v.2 t := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- Any point `(xStar, φ xStar)` on the open repelling middle branch `xm < xStar < xM` lies
strictly outside `singularCycleClosure φ xA xm xM xC`, because `φ` is strictly increasing on
`[xm, xM]` so `φ xm < φ xStar < φ xM`. -/
theorem IsRelaxationOscillatorOn.notMem_singularCycleClosure_of_mid
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {xStar : ℝ} (h1 : xm < xStar) (h2 : xStar < xM) :
    (xStar, φ xStar) ∉ singularCycleClosure φ xA xm xM xC := by
  have hIcc : Icc xm xM ⊆ I := fun t ht ↦
    h.Icc_sub_I ⟨h.xA_lt_xm.le.trans ht.1, ht.2.trans h.xM_lt_xC.le⟩
  have hmono : StrictMonoOn φ (Icc xm xM) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc xm xM) (h.continuousOn_phi.mono hIcc)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact h.deriv_pos_mid ht.1 ht.2
  have hlt_xm : φ xm < φ xStar :=
    hmono ⟨le_rfl, h.xm_lt_xM.le⟩ ⟨h1.le, h2.le⟩ h1
  have hlt_xM : φ xStar < φ xM :=
    hmono ⟨h1.le, h2.le⟩ ⟨h.xm_lt_xM.le, le_rfl⟩ h2
  have hnot_le1 : ¬ xStar ≤ xm := not_le_of_gt h1
  have hnot_le2 : ¬ xM ≤ xStar := not_le_of_gt h2
  rintro (((⟨hx, _⟩ | ⟨_, hy⟩) | ⟨hx, _⟩) | ⟨_, hy⟩)
  · exact hnot_le1 hx.2
  · exact hlt_xm.ne' hy
  · exact hnot_le2 hx.1
  · exact hlt_xM.ne hy

/-- Hypothesis-sharpness counterexample: when the slow component vanishes identically (`g = 0`)
and `f` is continuous, for any `ε : ℝ` the planar slow-fast vector field
`slowFastField ε f (fun _ _ ↦ 0)` admits no periodic orbit. -/
theorem no_periodicOrbit_slowFastField_of_zero_slow
    {ε : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ¬ ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ),
      IsPlanarPeriodicOrbit (slowFastField ε f (fun _ _ ↦ 0)) T γ := by
  rintro ⟨T, γ, hper_orbit⟩
  rw [isPlanarPeriodicOrbit_iff] at hper_orbit
  rcases hper_orbit with ⟨hT_pos, hper, hderiv, hnonconst⟩
  have hy_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2) 0 t := fun t ↦ by
    simpa [slowFastField_apply] using hasDerivAt_snd (hderiv t)
  have hy_const : ∀ t : ℝ, (γ t).2 = (γ 0).2 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hy_deriv s).differentiableAt)
      (fun s ↦ (hy_deriv s).deriv) t 0
  set y₀ : ℝ := (γ 0).2
  set x : ℝ → ℝ := fun t ↦ (γ t).1
  set v : ℝ → ℝ := fun u ↦ f u y₀ / ε
  have hv_cont : Continuous v :=
    (hf.comp (continuous_id.prodMk continuous_const)).div_const ε
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (v (x t)) t := fun t ↦ by
    have hd := hasDerivAt_fst (hderiv t)
    rw [slowFastField_apply, hy_const t] at hd
    exact hd
  set H : ℝ → ℝ := fun u ↦ ∫ s in x 0..u, v s
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (v u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right
      (hv_cont.intervalIntegrable (x 0) u)
      (hv_cont.stronglyMeasurableAtFilter _ _)
      hv_cont.continuousAt
  have hHx_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ H (x s)) (v (x t) * v (x t)) t :=
    fun t ↦ (hH_deriv (x t)).comp t (hx_deriv t)
  have hHx_mono : Monotone (fun s ↦ H (x s)) :=
    monotone_of_deriv_nonneg (fun s ↦ (hHx_deriv s).differentiableAt) fun s ↦ by
      rw [(hHx_deriv s).deriv]
      exact mul_self_nonneg (v (x s))
  have hHx_per : Function.Periodic (fun s ↦ H (x s)) T := fun s ↦
    congrArg (fun p : ℝ × ℝ ↦ H p.1) (hper s)
  have hHx_zero : H (x 0) = 0 := intervalIntegral.integral_same
  have hHx_const_zero : ∀ t : ℝ, H (x t) = 0 := fun t ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / T)
    have hnT : |t| < (n : ℝ) * T := (div_lt_iff₀ hT_pos).mp hn
    have hlow : -((n : ℝ) * T) ≤ t := by linarith [neg_abs_le t]
    have hhigh : t ≤ (n : ℝ) * T := by linarith [le_abs_self t]
    have h1 : H (x (-((n : ℝ) * T))) = 0 := by
      have hp := hHx_per.int_mul (-n) 0
      simpa [hHx_zero] using hp
    have h2 : H (x ((n : ℝ) * T)) = 0 := by
      have hp := hHx_per.nat_mul n 0
      simpa [hHx_zero] using hp
    exact le_antisymm (h2 ▸ hHx_mono hhigh) (h1 ▸ hHx_mono hlow)
  have hv_zero : ∀ t : ℝ, v (x t) = 0 := fun t ↦ by
    have hzero_deriv : HasDerivAt (fun s ↦ H (x s)) 0 t := by
      simpa [Function.const_def] using
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hHx_const_zero)
    exact mul_self_eq_zero.mp ((hHx_deriv t).unique hzero_deriv)
  have hx_const : ∀ t : ℝ, x t = x 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hx_deriv s).differentiableAt)
      (fun s ↦ by rw [(hx_deriv s).deriv, hv_zero s]) t 0
  exact hnonconst fun t ↦ Prod.ext (hx_const t) (hy_const t)

/-- Concrete sharpness witness on `shiftedCubicF`: replacing `shiftedCubicG` by `0` destroys all
periodic orbits for every `ε : ℝ`, even though `shiftedCubicF` satisfies every fast-subsystem
hypothesis of `isRelaxationOscillator_shiftedCubic`. -/
theorem no_periodicOrbit_shiftedCubic_zero_slow {ε : ℝ} :
    ¬ ∃ (T : ℝ) (γ : ℝ → ℝ × ℝ),
      IsPlanarPeriodicOrbit (slowFastField ε shiftedCubicF (fun _ _ ↦ 0)) T γ :=
  no_periodicOrbit_slowFastField_of_zero_slow
    isRelaxationOscillator_shiftedCubic.1.smooth_f.continuous

/-- Exact slow-branch traversal-time formula along a left perturbed graph `y = φ x - ψ x`:
integrating `(φ'(u) - ψ'(u)) / g(u, φ(u) - ψ(u))` from `(γ t₁).1` to `(γ t₂).1` recovers the
elapsed time `t₂ - t₁`. -/
theorem slowFastField_traversal_time_left_eq
    {ε : ℝ} {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂)
    (hγ : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (slowFastField ε f g (γ t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (γ t).1 (γ t).2 / ε) (Icc t₁ t₂))
    (hgraph : ∀ t ∈ Icc t₁ t₂, (γ t).2 = φ (γ t).1 - ψ (γ t).1)
    (hdiff : ∀ x ∈ (Prod.fst ∘ γ) '' Icc t₁ t₂,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ ψ x ∧ g x (φ x - ψ x) ≠ 0)
    (hquot_cont : ContinuousOn
      (fun u ↦ (deriv φ u - deriv ψ u) / g u (φ u - ψ u))
      ((Prod.fst ∘ γ) '' Icc t₁ t₂)) :
    ∫ u in (γ t₁).1..(γ t₂).1, (deriv φ u - deriv ψ u) / g u (φ u - ψ u) = t₂ - t₁ := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  let x : ℝ → ℝ := Prod.fst ∘ γ
  let F : ℝ → ℝ := fun u ↦ (deriv φ u - deriv ψ u) / g u (φ u - ψ u)
  have huIcc : uIcc t₁ t₂ = Icc t₁ t₂ := uIcc_of_le ht
  have hx_deriv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt x (f (γ t).1 (γ t).2 / ε) t := fun t ht_mem ↦ by
    rw [huIcc] at ht_mem
    simpa [x, Function.comp_def, slowFastField_apply] using hasDerivAt_fst (hγ t ht_mem)
  have hf_cont_u : ContinuousOn (fun t ↦ f (γ t).1 (γ t).2 / ε) (uIcc t₁ t₂) := by
    rwa [huIcc]
  have hF_cont_u : ContinuousOn F (x '' uIcc t₁ t₂) := by
    rwa [huIcc]
  have hsub := intervalIntegral.integral_comp_mul_deriv' hx_deriv hf_cont_u hF_cont_u
  change (∫ u in x t₁..x t₂, F u) = t₂ - t₁
  rw [← hsub]
  have hunit : ∀ t ∈ Icc t₁ t₂, F (x t) * (f (γ t).1 (γ t).2 / ε) = 1 := fun t ht_mem ↦ by
    have hx_mem : x t ∈ x '' Icc t₁ t₂ := mem_image_of_mem x ht_mem
    obtain ⟨hφ_d, hψ_d, hg_ne⟩ := hdiff (x t) hx_mem
    have hy1 : HasDerivWithinAt (fun s ↦ (γ s).2) (g (x t) (φ (x t) - ψ (x t)))
        (Icc t₁ t₂) t := by
      have hd := (hasDerivAt_snd (hγ t ht_mem)).hasDerivWithinAt (s := Icc t₁ t₂)
      simpa [x, slowFastField_apply, hgraph t ht_mem] using hd
    have hcomb : HasDerivAt (fun u ↦ φ u - ψ u) (deriv φ (x t) - deriv ψ (x t)) (x t) :=
      hφ_d.hasDerivAt.sub hψ_d.hasDerivAt
    have hx_within : HasDerivWithinAt x (f (γ t).1 (γ t).2 / ε) (Icc t₁ t₂) t :=
      (hx_deriv t (huIcc.symm ▸ ht_mem)).hasDerivWithinAt
    have hy2_comp : HasDerivWithinAt (fun s ↦ φ (x s) - ψ (x s))
        ((deriv φ (x t) - deriv ψ (x t)) * (f (γ t).1 (γ t).2 / ε)) (Icc t₁ t₂) t :=
      hcomb.comp_hasDerivWithinAt t hx_within
    have hy2 : HasDerivWithinAt (fun s ↦ (γ s).2)
        ((deriv φ (x t) - deriv ψ (x t)) * (f (γ t).1 (γ t).2 / ε)) (Icc t₁ t₂) t :=
      hy2_comp.congr (fun s hs ↦ hgraph s hs) (hgraph t ht_mem)
    have heq : g (x t) (φ (x t) - ψ (x t)) =
        (deriv φ (x t) - deriv ψ (x t)) * (f (γ t).1 (γ t).2 / ε) :=
      (uniqueDiffOn_Icc hlt t ht_mem).eq_deriv _ hy1 hy2
    dsimp only [F]
    rw [div_mul_eq_mul_div, ← heq, div_self hg_ne]
  have hint_congr :
      (∫ t in t₁..t₂, (F ∘ x) t * (f (γ t).1 (γ t).2 / ε)) = ∫ _ in t₁..t₂, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
    rw [huIcc] at ht_mem
    exact hunit t ht_mem
  rw [hint_congr]
  simp

/-- Exact slow-branch traversal-time formula along a right perturbed graph `y = φ x + ψ x`:
integrating `(φ'(u) + ψ'(u)) / g(u, φ(u) + ψ(u))` from `(γ t₁).1` to `(γ t₂).1` recovers the
elapsed time `t₂ - t₁`. -/
theorem slowFastField_traversal_time_right_eq
    {ε : ℝ} {f g : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂)
    (hγ : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (slowFastField ε f g (γ t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (γ t).1 (γ t).2 / ε) (Icc t₁ t₂))
    (hgraph : ∀ t ∈ Icc t₁ t₂, (γ t).2 = φ (γ t).1 + ψ (γ t).1)
    (hdiff : ∀ x ∈ (Prod.fst ∘ γ) '' Icc t₁ t₂,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ ψ x ∧ g x (φ x + ψ x) ≠ 0)
    (hquot_cont : ContinuousOn
      (fun u ↦ (deriv φ u + deriv ψ u) / g u (φ u + ψ u))
      ((Prod.fst ∘ γ) '' Icc t₁ t₂)) :
    ∫ u in (γ t₁).1..(γ t₂).1, (deriv φ u + deriv ψ u) / g u (φ u + ψ u) = t₂ - t₁ := by
  have hneg_eq : ∀ u : ℝ,
      (deriv φ u - deriv (-ψ) u) / g u (φ u - (-ψ) u) =
        (deriv φ u + deriv ψ u) / g u (φ u + ψ u) := fun u ↦ by
    rw [deriv.neg, Pi.neg_apply, sub_neg_eq_add, sub_neg_eq_add]
  have h := slowFastField_traversal_time_left_eq (ψ := -ψ) ht hγ hf_cont
    (fun t ht_mem ↦ by rw [Pi.neg_apply, sub_neg_eq_add]; exact hgraph t ht_mem)
    (fun x hx_mem ↦ by
      obtain ⟨hφ_d, hψ_d, hg_ne⟩ := hdiff x hx_mem
      exact ⟨hφ_d, hψ_d.neg, by rwa [Pi.neg_apply, sub_neg_eq_add]⟩)
    (hquot_cont.congr fun u _ ↦ hneg_eq u)
  simpa only [hneg_eq] using h

end StandardAxiomTheory

/-! ## 2. Krupa–Szmolyan Limit-Cycle and Slow-Manifold Asymptotics Theorems -/

section KrupaSzmolyanTheorems

private lemma locallyLipschitzOn_slowFastField
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J) (ε : ℝ) :
    LocallyLipschitzOn W (slowFastField ε f g) := by
  have hV : ContDiffOn ℝ 1 (slowFastField ε f g) W :=
    (((h.smooth_f.mono hW_sub).div_const ε).of_le (by simp)).prodMk
      ((h.smooth_g.mono hW_sub).of_le (by simp))
  intro p hp
  obtain ⟨K, t, ht, hft⟩ := (hV.contDiffAt (hW_open.mem_nhds hp)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hft⟩

private lemma nonempty_singularCycleClosure
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) :
    (singularCycleClosure φ xA xm xM xC).Nonempty :=
  ⟨(xA, φ xA), Or.inl (Or.inl (Or.inl ⟨⟨le_rfl, h.xA_lt_xm.le⟩, rfl⟩))⟩

private lemma subset_thickening_of_hausdorffDist_lt
    {S K : Set (ℝ × ℝ)} {r : ℝ}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hH : Metric.hausdorffDist S K < r) :
    S ⊆ Metric.thickening r K := by
  intro p hp
  have hne : Metric.hausdorffEDist S K ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hS_ne hK_ne
      hS_comp.isBounded hK_comp.isBounded
  have hle : Metric.infDist p K ≤ Metric.hausdorffDist S K :=
    Metric.infDist_le_hausdorffDist_of_mem hp hne
  exact Metric.mem_thickening_iff.mpr ((Metric.infDist_lt_iff hK_ne).mp (hle.trans_lt hH))

private lemma isCompact_range_of_periodic
    {T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T) (hcont : Continuous γ) :
    IsCompact (range γ) ∧ (range γ).Nonempty := by
  have heq : range γ = γ '' Icc 0 T := by
    refine Subset.antisymm ?_ (image_subset_range γ (Icc 0 T))
    rintro _ ⟨t, rfl⟩
    set n : ℤ := ⌊t / T⌋
    set s : ℝ := t - (n : ℝ) * T
    have hs0 : 0 ≤ s := by
      have h1 : (n : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).mp h1
      dsimp only [s]; linarith
    have hsT : s ≤ T := by
      have h1 : t / T < (n : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have h2 : t < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp h1
      dsimp only [s]; linarith
    refine ⟨s, ⟨hs0, hsT⟩, ?_⟩
    calc γ s = γ (s + (n : ℝ) * T) := (hper.int_mul n s).symm
      _ = γ t := by congr 1; dsimp only [s]; ring
  rw [heq]
  exact ⟨isCompact_Icc.image hcont, ⟨γ 0, 0, ⟨le_rfl, hT.le⟩, rfl⟩⟩

private lemma exists_bracket_of_strictMono_unbounded
    {s : ℕ → ℝ} (hs_mono : StrictMono s) (hs_top : Tendsto s atTop atTop)
    {N : ℕ} {t : ℝ} (ht : s N ≤ t) :
    ∃ n : ℕ, N ≤ n ∧ s n ≤ t ∧ t < s (n + 1) := by
  classical
  have hex : ∃ k : ℕ, t < s k := (hs_top.eventually (Ioi_mem_atTop t)).exists
  let k : ℕ := Nat.find hex
  have hk_gt : t < s k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    have hs0 : s 0 ≤ s N := hs_mono.monotone (Nat.zero_le N)
    linarith [hk0 ▸ hk_gt]
  have hN_lt : N < k := by
    by_contra hle
    have hk_le : k ≤ N := Nat.le_of_not_lt hle
    linarith [hs_mono.monotone hk_le]
  refine ⟨k - 1, Nat.le_sub_one_of_lt hN_lt, ?_, ?_⟩
  · have hpred_lt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
    exact le_of_not_gt (Nat.find_min hex hpred_lt)
  · rwa [Nat.sub_add_cancel hk_pos]

private lemma orbit_capture_attracts_and_unique
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (B : RelaxationBounds h W) {ε : ℝ}
    {Vtilde : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hLip : LipschitzWith L Vtilde)
    (hVt : ∀ p ∈ Metric.cthickening (3 * B.δW) (singularCycleClosure φ xA xm xM xC),
      Vtilde p = slowFastField ε f g p)
    {δ_S τ_min τ_max : ℝ} (hτmin_pos : 0 < τ_min)
    {τ P : ℝ → ℝ} {x_star : ℝ}
    (hret : ∀ x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S),
      τ x ∈ Icc τ_min τ_max ∧
      P x ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) ∧
      globalSolution Vtilde hLip (x, B.y₀) (τ x) = (P x, B.y₀) ∧
      (∀ t ∈ Icc 0 (τ x),
        globalSolution Vtilde hLip (x, B.y₀) t ∈
          Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC)) ∧
      |P x - x_star| ≤ (1 / 2) * |x - x_star|)
    (hγ_per : IsPlanarPeriodicOrbit (slowFastField ε f g) (τ x_star)
      (globalSolution Vtilde hLip (x_star, B.y₀)))
    (hγ_K2 : range (globalSolution Vtilde hLip (x_star, B.y₀)) ⊆
      Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC))
    {δ_U : ℝ} (hδU_le : δ_U ≤ B.δW)
    (hcap : ∀ p₀ ∈ Metric.thickening δ_U (singularCycleClosure φ xA xm xM xC),
      ∃ t_hit : ℝ, 0 ≤ t_hit ∧
        (∀ t ∈ Icc 0 t_hit,
          globalSolution Vtilde hLip p₀ t ∈
            Metric.cthickening (2 * B.δW) (singularCycleClosure φ xA xm xM xC)) ∧
        (globalSolution Vtilde hLip p₀ t_hit).1 ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) ∧
        (globalSolution Vtilde hLip p₀ t_hit).2 = B.y₀) :
    let γ : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_star, B.y₀)
    (∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
      IsPlanarPeriodicOrbit (slowFastField ε f g) T' γ' →
      range γ' ⊆ Metric.thickening δ_U (singularCycleClosure φ xA xm xM xC) →
      range γ' = range γ) ∧
    (∀ p₀ ∈ Metric.thickening δ_U (singularCycleClosure φ xA xm xM xC),
      ∃ z : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (slowFastField ε f g) W p₀ z ∧
        Tendsto (fun t ↦ Metric.infDist (z t) (range γ)) atTop (𝓝 0)) := by
  set K := singularCycleClosure φ xA xm xM xC
  set γ : ℝ → ℝ × ℝ := globalSolution Vtilde hLip (x_star, B.y₀)
  have hK2_sub_K3 : Metric.cthickening (2 * B.δW) K ⊆ Metric.cthickening (3 * B.δW) K :=
    Metric.cthickening_mono (by linarith [B.hδW_pos]) K
  have hK2_sub_W : Metric.cthickening (2 * B.δW) K ⊆ W :=
    (Metric.cthickening_mono (by linarith [B.hδW_pos]) K).trans B.hK_sub_W
  have hU_sub_W : Metric.thickening δ_U K ⊆ W :=
    (Metric.thickening_subset_cthickening δ_U K).trans
      ((Metric.cthickening_mono (by linarith [hδU_le, B.hδW_pos]) K).trans B.hK_sub_W)
  have hlocLip : LocallyLipschitzOn W (slowFastField ε f g) :=
    locallyLipschitzOn_slowFastField h hW_open hW_sub ε
  have hcapture_seq : ∀ p₀ ∈ Metric.thickening δ_U K,
      let z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip p₀
      IsGlobalForwardODESol (slowFastField ε f g) W p₀ z ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (range γ)) atTop (𝓝 0) ∧
      ∃ s_seq : ℕ → ℝ, (∀ n, 0 ≤ s_seq n) ∧
        Tendsto (fun n ↦ z (s_seq n)) atTop (𝓝 (γ 0)) := fun p₀ hp₀ ↦ by
    set z : ℝ → ℝ × ℝ := globalSolution Vtilde hLip p₀
    obtain ⟨t_hit, ht_hit, hz_hit_K2, hx0_mem, hy0_eq⟩ := hcap p₀ hp₀
    set x0' : ℝ := (z t_hit).1
    let x_seq : ℕ → ℝ := Nat.rec x0' (fun _ x ↦ P x)
    let s_seq : ℕ → ℝ := Nat.rec t_hit (fun n s ↦ s + τ (x_seq n))
    have hx_mem : ∀ n : ℕ, x_seq n ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S) := fun n ↦ by
      induction n with
      | zero => exact hx0_mem
      | succ n ih =>
        change P (x_seq n) ∈ Icc (B.x₀ - δ_S) (B.x₀ + δ_S)
        exact (hret (x_seq n) ih).2.1
    have hz_at : ∀ n : ℕ, z (s_seq n) = (x_seq n, B.y₀) := fun n ↦ by
      induction n with
      | zero => exact Prod.ext rfl hy0_eq
      | succ n ih =>
        change z (s_seq n + τ (x_seq n)) = (P (x_seq n), B.y₀)
        rw [show z (s_seq n + τ (x_seq n)) = globalSolution Vtilde hLip (z (s_seq n)) (τ (x_seq n))
            from globalSolution_add Vtilde hLip p₀ (s_seq n) (τ (x_seq n)), ih]
        exact (hret (x_seq n) (hx_mem n)).2.2.1
    have hs_mono : StrictMono s_seq := strictMono_nat_of_lt_succ fun n ↦ by
      change s_seq n < s_seq n + τ (x_seq n)
      linarith [(hret (x_seq n) (hx_mem n)).1.1]
    have hs_ge : ∀ n : ℕ, t_hit + (n : ℝ) * τ_min ≤ s_seq n := fun n ↦ by
      induction n with
      | zero => simp [s_seq]
      | succ n ih =>
        change t_hit + ((n + 1 : ℕ) : ℝ) * τ_min ≤ s_seq n + τ (x_seq n)
        have hτn : τ_min ≤ τ (x_seq n) := (hret (x_seq n) (hx_mem n)).1.1
        push_cast; linarith
    have hs_nonneg : ∀ n : ℕ, 0 ≤ s_seq n := fun n ↦ by
      have : (0 : ℝ) ≤ (n : ℝ) * τ_min := by positivity
      linarith [hs_ge n]
    have hs_top : Tendsto s_seq atTop atTop := by
      refine tendsto_atTop_mono hs_ge ?_
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ_min) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hτmin_pos
      exact tendsto_atTop_add_const_left atTop t_hit hmul
    have hx_dist : ∀ n : ℕ, |x_seq n - x_star| ≤ (1 / 2 : ℝ) ^ n * |x0' - x_star| := fun n ↦ by
      induction n with
      | zero => simp [x_seq]
      | succ n ih =>
        change |P (x_seq n) - x_star| ≤ (1 / 2 : ℝ) ^ (n + 1) * |x0' - x_star|
        calc |P (x_seq n) - x_star| ≤ (1 / 2 : ℝ) * |x_seq n - x_star| :=
              (hret (x_seq n) (hx_mem n)).2.2.2.2
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * |x0' - x_star|) := by linarith
          _ = (1 / 2 : ℝ) ^ (n + 1) * |x0' - x_star| := by rw [pow_succ']; ring
    have hz_K2 : ∀ t : ℝ, 0 ≤ t → z t ∈ Metric.cthickening (2 * B.δW) K := fun t ht ↦ by
      rcases le_or_gt t t_hit with hle | hgt
      · exact hz_hit_K2 t ⟨ht, hle⟩
      · obtain ⟨n, _, hsn_le, ht_lt⟩ :=
          exists_bracket_of_strictMono_unbounded hs_mono hs_top (N := 0) hgt.le
        have hu_mem : t - s_seq n ∈ Icc 0 (τ (x_seq n)) :=
          ⟨sub_nonneg.mpr hsn_le, by
            have hstep : s_seq (n + 1) = s_seq n + τ (x_seq n) := rfl
            linarith⟩
        have hzt : z t = globalSolution Vtilde hLip (x_seq n, B.y₀) (t - s_seq n) := by
          rw [← hz_at n, ← globalSolution_add, add_sub_cancel]
        rw [hzt]
        exact (hret (x_seq n) (hx_mem n)).2.2.2.1 (t - s_seq n) hu_mem
    have hz_sol : IsGlobalForwardODESol (slowFastField ε f g) W p₀ z := by
      refine ⟨globalSolution_zero Vtilde hLip p₀, fun t ht ↦ hK2_sub_W (hz_K2 t ht),
        fun t ht ↦ ?_⟩
      have hd := (hasDerivAt_globalSolution Vtilde hLip p₀ t).hasDerivWithinAt (s := Ici 0)
      rwa [hVt (z t) (hK2_sub_K3 (hz_K2 t ht))] at hd
    have hpow_zero : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hattr : Tendsto (fun t ↦ Metric.infDist (z t) (range γ)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hscale_lim : Tendsto
          (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (|x0' - x_star| * Real.exp ((L : ℝ) * τ_max)))
          atTop (𝓝 0) := by
        simpa using hpow_zero.mul_const (|x0' - x_star| * Real.exp ((L : ℝ) * τ_max))
      obtain ⟨N, hN⟩ := (hscale_lim.eventually (Iio_mem_nhds hη)).exists
      refine ⟨s_seq N, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      obtain ⟨n, hNn, hsn_le, ht_lt⟩ := exists_bracket_of_strictMono_unbounded hs_mono hs_top ht
      set u : ℝ := t - s_seq n
      have hstep : s_seq (n + 1) = s_seq n + τ (x_seq n) := rfl
      have hu_nonneg : 0 ≤ u := sub_nonneg.mpr hsn_le
      have hu_le_max : u ≤ τ_max := by
        linarith [(hret (x_seq n) (hx_mem n)).1.2]
      have hzt : z t = globalSolution Vtilde hLip (x_seq n, B.y₀) u := by
        rw [← hz_at n, ← globalSolution_add, add_sub_cancel]
      have hdist_xy : dist (x_seq n, B.y₀) (x_star, B.y₀) = |x_seq n - x_star| := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hNn
      have hexp_le : Real.exp ((L : ℝ) * |u|) ≤ Real.exp ((L : ℝ) * τ_max) := by
        rw [abs_of_nonneg hu_nonneg]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le_max L.coe_nonneg)
      calc Metric.infDist (z t) (range γ)
          ≤ dist (z t) (γ u) := Metric.infDist_le_dist_of_mem (mem_range_self u)
        _ ≤ dist (x_seq n, B.y₀) (x_star, B.y₀) * Real.exp ((L : ℝ) * |u|) := by
              rw [hzt]; exact dist_globalSolution_le Vtilde hLip (x_seq n, B.y₀) (x_star, B.y₀) u
        _ = |x_seq n - x_star| * Real.exp ((L : ℝ) * |u|) := by rw [hdist_xy]
        _ ≤ ((1 / 2 : ℝ) ^ n * |x0' - x_star|) * Real.exp ((L : ℝ) * τ_max) :=
              mul_le_mul (hx_dist n) hexp_le (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) ^ n * (|x0' - x_star| * Real.exp ((L : ℝ) * τ_max)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ N * (|x0' - x_star| * Real.exp ((L : ℝ) * τ_max)) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ < η := hN
    have hseq_lim : Tendsto (fun n ↦ z (s_seq n)) atTop (𝓝 (γ 0)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |x0' - x_star|) atTop (𝓝 0) := by
        simpa using hpow_zero.mul_const |x0' - x_star|
      obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hη)).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hz_at n, show γ 0 = (x_star, B.y₀) from globalSolution_zero Vtilde hLip (x_star, B.y₀)]
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      calc |x_seq n - x_star| ≤ (1 / 2 : ℝ) ^ n * |x0' - x_star| := hx_dist n
        _ ≤ (1 / 2 : ℝ) ^ N * |x0' - x_star| :=
              mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
        _ < η := hN
    exact ⟨hz_sol, hattr, s_seq, hs_nonneg, hseq_lim⟩
  refine ⟨fun T' γ' hγ'_per hγ'_U ↦ ?_, fun p₀ hp₀ ↦ ?_⟩
  · have hγ'_W : range γ' ⊆ W := hγ'_U.trans hU_sub_W
    have hp0_U : γ' 0 ∈ Metric.thickening δ_U K := hγ'_U (mem_range_self 0)
    obtain ⟨hz_sol, _, s_seq, hs_nonneg, hseq_lim⟩ := hcapture_seq (γ' 0) hp0_U
    have hγ'_sol : IsGlobalForwardODESol (slowFastField ε f g) W (γ' 0) γ' :=
      ⟨rfl, fun t _ ↦ hγ'_W (mem_range_self t),
        fun t _ ↦ (hγ'_per.2.2.1 t).hasDerivWithinAt⟩
    have hγ'_eq_z : ∀ t : ℝ, 0 ≤ t → γ' t = globalSolution Vtilde hLip (γ' 0) t :=
      fun t ht ↦ eqOn_Ici_of_locallyLipschitzOn hlocLip hγ'_sol hz_sol ht
    have hγ'_cont : Continuous γ' :=
      continuous_iff_continuousAt.mpr fun t ↦ (hγ'_per.2.2.1 t).continuousAt
    have hγ'_closed : IsClosed (range γ') :=
      (isCompact_range_of_periodic hγ'_per.1 hγ'_per.2.1 hγ'_cont).1.isClosed
    have hγ0_mem : γ 0 ∈ range γ' := by
      refine hγ'_closed.mem_of_tendsto hseq_lim (Eventually.of_forall fun n ↦ ?_)
      rw [← hγ'_eq_z (s_seq n) (hs_nonneg n)]
      exact mem_range_self (s_seq n)
    obtain ⟨t₀, ht₀⟩ := hγ0_mem
    have hγ'_shift_sol :
        IsGlobalForwardODESol (slowFastField ε f g) W (γ 0) (fun t ↦ γ' (t + t₀)) := by
      refine ⟨by simpa using ht₀, fun t _ ↦ hγ'_W (mem_range_self _), fun t _ ↦ ?_⟩
      have hd := (hγ'_per.2.2.1 (t + t₀)).scomp t ((hasDerivAt_id' t).add_const t₀)
      rw [one_smul] at hd
      exact hd.hasDerivWithinAt
    have hγ_sol : IsGlobalForwardODESol (slowFastField ε f g) W (γ 0) γ :=
      ⟨rfl, fun t _ ↦ hK2_sub_W (hγ_K2 (mem_range_self t)),
        fun t _ ↦ (hγ_per.2.2.1 t).hasDerivWithinAt⟩
    have hshift_eq : ∀ t : ℝ, 0 ≤ t → γ' (t + t₀) = γ t :=
      fun t ht ↦ eqOn_Ici_of_locallyLipschitzOn hlocLip hγ'_shift_sol hγ_sol ht
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_gt ((t₀ - t) / T')
      have hm_le : 0 ≤ t - t₀ + (m : ℝ) * T' := by
        have h1 : t₀ - t < (m : ℝ) * T' := (div_lt_iff₀ hγ'_per.1).mp hm
        linarith
      refine ⟨t - t₀ + (m : ℝ) * T', ?_⟩
      calc γ (t - t₀ + (m : ℝ) * T')
          = γ' ((t - t₀ + (m : ℝ) * T') + t₀) := (hshift_eq _ hm_le).symm
        _ = γ' (t + (m : ℝ) * T') := by congr 1; ring
        _ = γ' t := (hγ'_per.2.1.nat_mul m) t
    · rintro _ ⟨t, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (-t / τ x_star)
      have hm_le : 0 ≤ t + (m : ℝ) * τ x_star := by
        have h1 : -t < (m : ℝ) * τ x_star := (div_lt_iff₀ hγ_per.1).mp hm
        linarith
      refine ⟨(t + (m : ℝ) * τ x_star) + t₀, ?_⟩
      calc γ' ((t + (m : ℝ) * τ x_star) + t₀)
          = γ (t + (m : ℝ) * τ x_star) := hshift_eq _ hm_le
        _ = γ t := (hγ_per.2.1.nat_mul m) t
  · obtain ⟨hz_sol, hattr, _⟩ := hcapture_seq p₀ hp₀
    exact ⟨globalSolution Vtilde hLip p₀, hz_sol, hattr⟩

/-- **Krupa–Szmolyan Relaxation Oscillation Limit-Cycle Theorem**:

For any domain-localized planar relaxation oscillator `IsRelaxationOscillatorOn I J f g φ xA xm
xM xC` and any open neighborhood `W ⊆ I ×ˢ J` of the closed singular cycle
`singularCycleClosure φ xA xm xM xC`, there exist an open neighborhood `U ⊆ W` of
`singularCycleClosure φ xA xm xM xC`, a threshold `ε₀ > 0`, and for every `0 < ε < ε₀` a unique
periodic orbit `γ ε` of `slowFastField ε f g` inside `U` with minimal period `T ε > 0`, such that
`range (γ ε)` converges in Hausdorff distance to `singularCycleClosure φ xA xm xM xC` as
`ε → 0⁺` and every point `p₀ ∈ U` admits a forward solution in `W` attracted to `range (γ ε)`. -/
theorem krupaSzmolyan_exists_limitCycle
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    ∃ (U : Set (ℝ × ℝ)) (ε₀ : ℝ) (γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ),
      IsOpen U ∧
      singularCycleClosure φ xA xm xM xC ⊆ U ∧
      U ⊆ W ∧
      0 < ε₀ ∧
      Tendsto
        (fun ε ↦ Metric.hausdorffDist (range (γ ε)) (singularCycleClosure φ xA xm xM xC))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
        (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
        range (γ ε) ⊆ U ∧
        (∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
          IsPlanarPeriodicOrbit (slowFastField ε f g) T' γ' →
          range γ' ⊆ U → range γ' = range (γ ε)) ∧
        ∀ p₀ ∈ U, ∃ z : ℝ → ℝ × ℝ,
          IsGlobalForwardODESol (slowFastField ε f g) W p₀ z ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0) := by
  classical
  set K := singularCycleClosure φ xA xm xM xC
  obtain ⟨B⟩ := exists_relaxationBounds h hW_open hW_sub hΓ_sub
  obtain ⟨δ_S, ε_p, _, _, C_H, τ_min, _, hδS_pos, hεp_pos, _, _, hCH_pos, hτmin_pos, _, _,
    hpoinc⟩ := exists_contracting_poincare_limitCycle h hW_open hW_sub B
  obtain ⟨δ_U, ε_cap, hδU_pos, hδU_le, hεcap_pos, hcap⟩ :=
    exists_basin_capture_to_section h hW_sub B hδS_pos
  choose Vtilde L hLip τ P x_star ψ₁ ψ₂ t₁ t₂ t₃ t₄ hprop using hpoinc
  set U : Set (ℝ × ℝ) := Metric.thickening δ_U K
  set ε_H : ℝ := (δ_U / (2 * C_H)) ^ ((3 : ℝ) / 2)
  have hεH_pos : 0 < ε_H := Real.rpow_pos_of_pos (by positivity) _
  set ε₀ : ℝ := min ε_p (min ε_cap ε_H)
  have hε₀_pos : 0 < ε₀ := lt_min hεp_pos (lt_min hεcap_pos hεH_pos)
  let γ : ℝ → ℝ → ℝ × ℝ := fun ε ↦
    if hε : ε ∈ Ioo 0 ε_p then globalSolution (Vtilde ε hε) (hLip ε hε) (x_star ε hε, B.y₀)
    else fun _ ↦ (0, 0)
  let T : ℝ → ℝ := fun ε ↦
    if hε : ε ∈ Ioo 0 ε_p then τ ε hε (x_star ε hε) else 0
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hK_sub_U : K ⊆ U := Metric.self_subset_thickening hδU_pos K
  have hU_sub_W : U ⊆ W :=
    (Metric.thickening_subset_cthickening δ_U K).trans
      ((Metric.cthickening_mono (by linarith [hδU_le, B.hδW_pos]) K).trans B.hK_sub_W)
  have hε_haus : ∀ ε ∈ Ioo 0 ε₀, Metric.hausdorffDist (range (γ ε)) K ≤ C_H * ε ^ ((2 : ℝ) / 3) :=
    fun ε hε ↦ by
      have hε_p : ε ∈ Ioo 0 ε_p := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
      have hγ_eq : γ ε = globalSolution (Vtilde ε hε_p) (hLip ε hε_p) (x_star ε hε_p, B.y₀) := by
        dsimp only [γ]; split_ifs; rfl
      rw [hγ_eq]
      exact (hprop ε hε_p).2.2.2.2.2.2.2.2.1
  have hhaus_lim : Tendsto (fun ε ↦ Metric.hausdorffDist (range (γ ε)) K) (𝓝[>] 0) (𝓝 0) := by
    have hrpow_lim : Tendsto (fun ε : ℝ ↦ C_H * ε ^ ((2 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ ((2 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)).continuousAt
            (x := (0 : ℝ))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C_H
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) ?_ hrpow_lim
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀_pos) hε_haus
  refine ⟨U, ε₀, γ, T, hU_open, hK_sub_U, hU_sub_W, hε₀_pos, hhaus_lim, fun ε hε ↦ ?_⟩
  have hε_p : ε ∈ Ioo 0 ε_p := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_cap : ε ∈ Ioo 0 ε_cap :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_H : ε < ε_H := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, hVt, _, _, hret, hγ_per, hγ_min, hγ_K2, hγ_H, _⟩ := hprop ε hε_p
  have hγ_eq : γ ε = globalSolution (Vtilde ε hε_p) (hLip ε hε_p) (x_star ε hε_p, B.y₀) := by
    dsimp only [γ]; split_ifs; rfl
  have hT_eq : T ε = τ ε hε_p (x_star ε hε_p) := by dsimp only [T]; split_ifs; rfl
  have hH_lt : Metric.hausdorffDist (range (γ ε)) K < δ_U := by
    have hpow_lt : ε ^ ((2 : ℝ) / 3) < δ_U / (2 * C_H) := by
      have hlt := Real.rpow_lt_rpow hε.1.le hε_H (by norm_num : (0 : ℝ) < (2 : ℝ) / 3)
      have hcancel : ε_H ^ ((2 : ℝ) / 3) = δ_U / (2 * C_H) := by
        dsimp only [ε_H]
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      rwa [hcancel] at hlt
    calc Metric.hausdorffDist (range (γ ε)) K ≤ C_H * ε ^ ((2 : ℝ) / 3) := hε_haus ε hε
      _ < C_H * (δ_U / (2 * C_H)) := mul_lt_mul_of_pos_left hpow_lt hCH_pos
      _ = δ_U / 2 := by field_simp
      _ < δ_U := half_lt_self hδU_pos
  have hγ_cont : Continuous (γ ε) := by
    rw [hγ_eq]; exact continuous_globalSolution_apply (Vtilde ε hε_p) (hLip ε hε_p) _
  have hγ_comp :=
    isCompact_range_of_periodic (hT_eq ▸ hγ_per.1) (hT_eq ▸ hγ_eq ▸ hγ_per.2.1) hγ_cont
  have hγ_U : range (γ ε) ⊆ U :=
    subset_thickening_of_hausdorffDist_lt hγ_comp.1 hγ_comp.2
      (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h)
        (nonempty_singularCycleClosure h) hH_lt
  obtain ⟨huniq, hattr⟩ := orbit_capture_attracts_and_unique h hW_open hW_sub B (hLip ε hε_p) hVt
    hτmin_pos hret hγ_per hγ_K2 hδU_le (hcap ε hε_cap (Vtilde ε hε_p) (L ε hε_p) (hLip ε hε_p) hVt)
  rw [hγ_eq, hT_eq]
  exact ⟨hγ_per, hγ_min, hγ_eq ▸ hγ_U, huniq, hattr⟩

/-- **Krupa–Szmolyan and Fenichel Slow-Manifold Asymptotics on Relaxation Cycles**:

Along any family of minimal-period periodic orbits `γ ε` of `slowFastField ε f g` inside
`I ×ˢ J` converging in Hausdorff distance to `singularCycleClosure φ xA xm xM xC` as `ε → 0⁺`,
for sufficiently small `ε > 0` the left slow passage `[xA, xm]` and right slow passage `[xM, xC]`
lie on $C^1$ perturbed graphs `y = φ x - ψ₁ x ε` and `y = φ x + ψ₂ x ε` with uniform
$O(\varepsilon^{2/3})$ offset bounds and $O(\varepsilon^{2/3})$ remainder time outside the two
slow-manifold passages. -/
theorem krupaSzmolyan_slowManifold_asymptotics
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {γ : ℝ → ℝ → ℝ × ℝ} {T : ℝ → ℝ}
    (hper : ∀ᶠ ε in 𝓝[>] 0,
      IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
      (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
      range (γ ε) ⊆ I ×ˢ J)
    (hhaus : Tendsto
      (fun ε ↦ Metric.hausdorffDist (range (γ ε)) (singularCycleClosure φ xA xm xM xC))
      (𝓝[>] 0) (𝓝 0)) :
    ∃ (ε₁ C_psi C_rem : ℝ) (ψ₁ ψ₂ : ℝ → ℝ → ℝ),
      0 < ε₁ ∧ 0 < C_psi ∧ 0 < C_rem ∧
      ∀ ε ∈ Ioo 0 ε₁,
        ContDiff ℝ 1 (fun x ↦ ψ₁ x ε) ∧
        ContDiff ℝ 1 (fun x ↦ ψ₂ x ε) ∧
        (∀ x : ℝ, 0 < ψ₁ x ε ∧ ψ₁ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        (∀ x : ℝ, 0 < ψ₂ x ε ∧ ψ₂ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        ∃ t₁ t₂ t₃ t₄ : ℝ,
          StrictMono ![t₁, t₂, t₃, t₄, t₁ + T ε] ∧
          ![(γ ε t₁).1, (γ ε t₂).1, (γ ε t₃).1, (γ ε t₄).1] = ![xA, xm, xC, xM] ∧
          T ε - ((t₂ - t₁) + (t₄ - t₃)) ≤ C_rem * ε ^ ((2 : ℝ) / 3) ∧
          (∀ t ∈ Icc t₁ t₂,
            (γ ε t).1 ∈ Icc xA xm ∧ (γ ε t).2 = φ (γ ε t).1 - ψ₁ (γ ε t).1 ε) ∧
          (∀ t ∈ Icc t₃ t₄,
            (γ ε t).1 ∈ Icc xM xC ∧ (γ ε t).2 = φ (γ ε t).1 + ψ₂ (γ ε t).1 ε) := by
  classical
  set K := singularCycleClosure φ xA xm xM xC
  set W : Set (ℝ × ℝ) := I ×ˢ J
  have hW_open : IsOpen W := h.open_I.prod h.open_J
  obtain ⟨B⟩ := exists_relaxationBounds h hW_open Subset.rfl h.singularCycleClosure_subset
  obtain ⟨δ_S, ε_p, C_psi, C_rem, _, τ_min, _, hδS_pos, hεp_pos, hCpsi_pos, hCrem_pos, _,
    hτmin_pos, _, _, hpoinc⟩ :=
    exists_contracting_poincare_limitCycle h hW_open Subset.rfl B
  obtain ⟨δ_U, ε_cap, hδU_pos, hδU_le, hεcap_pos, hcap⟩ :=
    exists_basin_capture_to_section h Subset.rfl B hδS_pos
  choose Vtilde L hLip τ P x_star ψ₁_f ψ₂_f s₁ s₂ s₃ s₄ hprop using hpoinc
  have hev_both : ∀ᶠ ε in 𝓝[>] 0,
      (IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
        (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧ range (γ ε) ⊆ W) ∧
      Metric.hausdorffDist (range (γ ε)) K < δ_U / 2 :=
    hper.and (hhaus.eventually (Iio_mem_nhds (half_pos hδU_pos)))
  obtain ⟨ε_ev, hεev_pos, hεev_spec⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_both
  set ε₁ : ℝ := min ε_ev (min ε_p ε_cap)
  have hε₁_pos : 0 < ε₁ := lt_min hεev_pos (lt_min hεp_pos hεcap_pos)
  let ψ₁ : ℝ → ℝ → ℝ := fun x ε ↦ if hε : ε ∈ Ioo 0 ε_p then ψ₁_f ε hε x else 0
  let ψ₂ : ℝ → ℝ → ℝ := fun x ε ↦ if hε : ε ∈ Ioo 0 ε_p then ψ₂_f ε hε x else 0
  refine ⟨ε₁, C_psi, C_rem, ψ₁, ψ₂, hε₁_pos, hCpsi_pos, hCrem_pos, fun ε hε ↦ ?_⟩
  have hε_ev : ε ∈ Ioo 0 ε_ev := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_p : ε ∈ Ioo 0 ε_p :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_cap : ε ∈ Ioo 0 ε_cap :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨⟨hγ_per, hγ_min, hγ_W⟩, hγ_H_lt⟩ := hεev_spec hε_ev
  obtain ⟨_, hVt, _, _, hret, hcan_per, hcan_min, hcan_K2, _, hψ₁_c1, hψ₂_c1, hψ₁_bd, hψ₂_bd,
    hs_mono, hs_x, hs_rem, hs_left, hs_right⟩ := hprop ε hε_p
  set γ_can : ℝ → ℝ × ℝ := globalSolution (Vtilde ε hε_p) (hLip ε hε_p) (x_star ε hε_p, B.y₀)
  set T_can : ℝ := τ ε hε_p (x_star ε hε_p)
  have hγ_cont : Continuous (γ ε) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ_per.2.2.1 t).continuousAt
  have hγ_comp := isCompact_range_of_periodic hγ_per.1 hγ_per.2.1 hγ_cont
  have hγ_U : range (γ ε) ⊆ Metric.thickening δ_U K :=
    subset_thickening_of_hausdorffDist_lt hγ_comp.1 hγ_comp.2
      (IsRelaxationOscillatorOn.isCompact_singularCycleClosure h) (nonempty_singularCycleClosure h)
      (hγ_H_lt.trans (half_lt_self hδU_pos))
  obtain ⟨huniq, _⟩ := orbit_capture_attracts_and_unique h hW_open Subset.rfl B (hLip ε hε_p) hVt
    hτmin_pos hret hcan_per hcan_K2 hδU_le
    (hcap ε hε_cap (Vtilde ε hε_p) (L ε hε_p) (hLip ε hε_p) hVt)
  have hrng_eq : range γ_can = range (γ ε) := (huniq (T ε) (γ ε) hγ_per hγ_U).symm
  have hcan_W : range γ_can ⊆ W :=
    hcan_K2.trans ((Metric.cthickening_mono (by linarith [B.hδW_pos]) K).trans B.hK_sub_W)
  obtain ⟨hT_eq, t₀, ht₀⟩ := eq_shift_and_period_eq_of_isPlanarPeriodicOrbit_range_eq
    (locallyLipschitzOn_slowFastField h hW_open Subset.rfl ε)
    hcan_per hcan_min hcan_W hγ_per hγ_min hγ_W hrng_eq
  have hψ₁_at : ∀ x : ℝ, ψ₁ x ε = ψ₁_f ε hε_p x := fun _ ↦ by dsimp only [ψ₁]; split_ifs; rfl
  have hψ₂_at : ∀ x : ℝ, ψ₂ x ε = ψ₂_f ε hε_p x := fun _ ↦ by dsimp only [ψ₂]; split_ifs; rfl
  have hψ₁_eq : (fun x ↦ ψ₁ x ε) = ψ₁_f ε hε_p := funext hψ₁_at
  have hψ₂_eq : (fun x ↦ ψ₂ x ε) = ψ₂_f ε hε_p := funext hψ₂_at
  refine ⟨hψ₁_eq ▸ hψ₁_c1, hψ₂_eq ▸ hψ₂_c1,
    fun x ↦ hψ₁_at x ▸ hψ₁_bd x, fun x ↦ hψ₂_at x ▸ hψ₂_bd x,
    s₁ ε hε_p - t₀, s₂ ε hε_p - t₀, s₃ ε hε_p - t₀, s₄ ε hε_p - t₀, ?_, ?_, ?_, ?_, ?_⟩
  · have hvec : ![s₁ ε hε_p - t₀, s₂ ε hε_p - t₀, s₃ ε hε_p - t₀, s₄ ε hε_p - t₀,
        (s₁ ε hε_p - t₀) + T ε] =
        fun i ↦ ![s₁ ε hε_p, s₂ ε hε_p, s₃ ε hε_p, s₄ ε hε_p, s₁ ε hε_p + T_can] i - t₀ := by
      ext i
      fin_cases i <;> simp [hT_eq, sub_add_eq_add_sub]
    rw [hvec]
    exact fun i j hij ↦ sub_lt_sub_right (hs_mono hij) t₀
  · have hpt : ∀ u : ℝ, γ ε (u - t₀) = γ_can u := fun u ↦ by
      rw [← ht₀ (u - t₀), sub_add_cancel]
    simpa only [hpt] using hs_x
  · rw [← hT_eq]
    convert hs_rem using 1
    ring
  · intro t ht
    have hmem : t + t₀ ∈ Icc (s₁ ε hε_p) (s₂ ε hε_p) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [ht₀ t, hψ₁_at] using hs_left (t + t₀) hmem
  · intro t ht
    have hmem : t + t₀ ∈ Icc (s₃ ε hε_p) (s₄ ε hε_p) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [ht₀ t, hψ₂_at] using hs_right (t + t₀) hmem

end KrupaSzmolyanTheorems

end ODE

end
