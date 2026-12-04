/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Skorokhod Maximal Solutions of Degenerate Square-Root ODEs and Pratelli's Contraction Inequality

Carathéodory theory for the degenerate scalar square-root Cauchy problem
$$y'(t) + 2 a(t) \sqrt{y(t)} = 0 \quad \text{for a.e. } t \ge 0, \qquad y(0) = y_0 \ge 0,$$
with locally integrable coefficient $a \in L^1_{\mathrm{loc}}([0, \infty))$.
Without a sign restriction on $a$, forward uniqueness fails by the Peano phenomenon at $y = 0$.
The maximal nonnegative solution is given explicitly by the Skorokhod reflection formula
$$y^*(t) = \bigl(w^*(t)\bigr)^2, \qquad
  w^*(t) = \max\!\left(\sqrt{y_0},\; \sup_{\tau \in [0, t]} \int_0^\tau a(s)\,ds\right)
    - \int_0^t a(s)\,ds.$$
This module proves absolute continuity, the a.e. derivative and indicator-integral reconstruction
law, the maximality sign law ($a \ge 0$ a.e. on $\{w^* = 0\}$), maximality among all Carathéodory
solutions, local positive uniqueness, global uniqueness and antitonicity for $a \ge 0$, upper
bounds under one-sided $L^\infty$ bounds on $a$, Pratelli's $L^1 \to L^\infty$ contraction
inequality, joint parametric measurability, and concrete finite-time extinction and Peano
non-uniqueness witnesses.

## Main declarations

* `ODE.IsSquareRootODESolution`, `ODE.isSquareRootODESolution_def`,
  `ODE.isSquareRootODESolution_iff`: Carathéodory solution predicate for $y' + 2 a \sqrt{y} = 0$.
* `ODE.skorokhodRootProfile`, `ODE.skorokhodRootMaxSol`: explicit Skorokhod reflection profile
  $w^*$ and maximal solution $y^* = (w^*)^2$, with `_def`, `_zero`, `_nonneg`, `_congr_ae`,
  `ODE.sqrt_skorokhodRootMaxSol`, `ODE.continuousOn_skorokhodRootProfile`,
  `ODE.absolutelyContinuousOnInterval_skorokhodRootProfile`,
  `ODE.absolutelyContinuousOnInterval_skorokhodRootMaxSol`.
* Derivative, reconstruction, and existence: `ODE.ae_hasDerivAt_skorokhodRootProfile`,
  `ODE.ae_deriv_skorokhodRootProfile`, `ODE.ae_nonneg_of_skorokhodRootProfile_eq_zero`,
  `ODE.ae_indicator_le_of_skorokhodRootProfile`,
  `ODE.skorokhodRootProfile_eq_sub_integral_indicator`,
  `ODE.isSquareRootODESolution_skorokhodRootMaxSol`.
* Maximality, uniqueness, and bounds: `ODE.sqrt_le_skorokhodRootProfile_of_isSquareRootODESolution`,
  `ODE.le_skorokhodRootMaxSol_of_isSquareRootODESolution`, `ODE.skorokhodRootMaxSol_eq_sSup`,
  `ODE.sqrt_eq_sub_integral_of_pos`, `ODE.eq_sq_sub_integral_of_pos`,
  `ODE.eq_skorokhodRootMaxSol_of_pos`, `ODE.skorokhodRootProfile_eq_posPart_of_ae_nonneg`,
  `ODE.eq_skorokhodRootMaxSol_of_ae_nonneg`, `ODE.skorokhodRootProfile_le_max_add_mul`,
  `ODE.skorokhodRootProfile_le_add_mul`, `ODE.antitoneOn_skorokhodRootProfile_of_ae_nonneg`,
  `ODE.antitoneOn_skorokhodRootMaxSol_of_ae_nonneg`,
  `ODE.skorokhodRootMaxSol_le_initial_of_ae_nonneg`.
* Pratelli's contraction inequality: `ODE.abs_skorokhodRootProfile_sub_le_add_integral`,
  `ODE.abs_skorokhodRootProfile_sub_le`, `ODE.abs_sqrt_skorokhodRootMaxSol_sub_le_of_mem_Icc`,
  `ODE.sSup_abs_sqrt_skorokhodRootMaxSol_sub_le`.
* Parametric measurability: `ODE.measurable_skorokhodRootProfile_of_nonneg`,
  `ODE.measurable_skorokhodRootMaxSol_of_nonneg`, `ODE.measurable_skorokhodRootProfile_prod_Ici`,
  `ODE.measurable_skorokhodRootMaxSol_prod_Ici`, `ODE.aemeasurable_skorokhodRootProfile_prod`,
  `ODE.aemeasurable_skorokhodRootMaxSol_prod`.
* Witnesses: `ODE.skorokhodRootMaxSol_const_one_witness`,
  `ODE.skorokhodRoot_peano_nonuniqueness_witness`,
  `ODE.not_isSquareRootODESolution_const_one_of_const_one`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology

namespace ODE

private lemma continuousOn_Ici_of_ac {f : ℝ → ℝ}
    (hf : ∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval f 0 T) :
    ContinuousOn f (Ici (0 : ℝ)) := fun t ht ↦ by
  have hT : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hc : ContinuousOn f (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le hT] using (hf (t + 1) hT).continuousOn
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma ae_pos_restrict_Ici : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), (0 : ℝ) < t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht0 ht
  exact lt_of_le_of_ne ht (Ne.symm ht0)

/-! ### 1. Carathéodory Solution Predicate -/

section SolutionPredicate

/-- A function `y : ℝ → ℝ` is a nonnegative global Carathéodory solution on `[0, ∞)` to the
degenerate square-root Cauchy problem `y'(t) + 2 * a(t) * √(y(t)) = 0`, `y(0) = y₀`. -/
def IsSquareRootODESolution (a : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  0 ≤ y₀ ∧
    (∀ t ≥ (0 : ℝ), 0 ≤ y t) ∧
    y 0 = y₀ ∧
    (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval y 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), deriv y t + 2 * a t * Real.sqrt (y t) = 0

/-- Defining formula for `ODE.IsSquareRootODESolution`. -/
theorem isSquareRootODESolution_def (a : ℝ → ℝ) (y₀ : ℝ) (y : ℝ → ℝ) :
    IsSquareRootODESolution a y₀ y ↔
      0 ≤ y₀ ∧ (∀ t ≥ (0 : ℝ), 0 ≤ y t) ∧ y 0 = y₀ ∧
        (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval y 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), deriv y t + 2 * a t * Real.sqrt (y t) = 0 :=
  Iff.rfl

/-- Characterization of `ODE.IsSquareRootODESolution`. -/
@[simp, grind =]
theorem isSquareRootODESolution_iff {a : ℝ → ℝ} {y₀ : ℝ} {y : ℝ → ℝ} :
    IsSquareRootODESolution a y₀ y ↔
      0 ≤ y₀ ∧ (∀ t ≥ (0 : ℝ), 0 ≤ y t) ∧ y 0 = y₀ ∧
        (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval y 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), deriv y t + 2 * a t * Real.sqrt (y t) = 0 :=
  Iff.rfl

namespace IsSquareRootODESolution

variable {a y : ℝ → ℝ} {y₀ : ℝ}

/-- The initial value `y₀` of a square-root ODE solution is nonnegative. -/
theorem initial_nonneg (h : IsSquareRootODESolution a y₀ y) : 0 ≤ y₀ := h.1

/-- A square-root ODE solution is nonnegative on `[0, ∞)`. -/
theorem nonneg (h : IsSquareRootODESolution a y₀ y) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ y t := h.2.1 t ht

/-- A square-root ODE solution satisfies `y 0 = y₀`. -/
theorem zero (h : IsSquareRootODESolution a y₀ y) : y 0 = y₀ := h.2.2.1

/-- A square-root ODE solution is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval (h : IsSquareRootODESolution a y₀ y) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval y 0 T :=
  h.2.2.2.1 T hT

/-- A square-root ODE solution is absolutely continuous on `[u, v]` whenever `0 ≤ u ≤ v`. -/
theorem absolutelyContinuousOnInterval_Icc (h : IsSquareRootODESolution a y₀ y) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) : AbsolutelyContinuousOnInterval y u v :=
  (h.absolutelyContinuousOnInterval (hu.trans huv)).mono (by
    rw [uIcc_of_le huv, uIcc_of_le (hu.trans huv)]
    exact Icc_subset_Icc hu le_rfl)

/-- A square-root ODE solution is continuous on `[0, ∞)`. -/
theorem continuousOn (h : IsSquareRootODESolution a y₀ y) : ContinuousOn y (Ici (0 : ℝ)) :=
  continuousOn_Ici_of_ac fun _ hT ↦ h.absolutelyContinuousOnInterval hT

/-- The almost-everywhere differential equation satisfied by a square-root ODE solution. -/
theorem ae_deriv (h : IsSquareRootODESolution a y₀ y) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), deriv y t + 2 * a t * Real.sqrt (y t) = 0 :=
  h.2.2.2.2

/-- Congruence of `ODE.IsSquareRootODESolution` under a.e. equality of `a` on `[0, ∞)`. -/
theorem congr_ae {a₁ a₂ : ℝ → ℝ} (ha : a₁ =ᵐ[volume.restrict (Ici (0 : ℝ))] a₂) :
    IsSquareRootODESolution a₁ y₀ y ↔ IsSquareRootODESolution a₂ y₀ y := by
  simp only [isSquareRootODESolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, ha] with t ht hat; rwa [← hat]
  · filter_upwards [h, ha] with t ht hat; rwa [hat]

/-- Congruence of `ODE.IsSquareRootODESolution` under equality of two functions on `[0, ∞)`. -/
theorem congr_eqOn {y₁ y₂ : ℝ → ℝ} (heq : EqOn y₁ y₂ (Ici (0 : ℝ))) :
    IsSquareRootODESolution a y₀ y₁ ↔ IsSquareRootODESolution a y₀ y₂ := by
  have hderiv : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), deriv y₁ t = deriv y₂ t := by
    filter_upwards [ae_pos_restrict_Ici] with t hpos
    have hev : y₁ =ᶠ[𝓝 t] y₂ :=
      Filter.mem_of_superset (Ioi_mem_nhds hpos) fun _ hu ↦ heq (mem_Ioi.mp hu).le
    exact hev.deriv_eq
  simp only [isSquareRootODESolution_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hnn, h0, hac, hode⟩ ↦ ?_, fun ⟨hnn, h0, hac, hode⟩ ↦ ?_⟩
  · refine ⟨fun t ht ↦ heq ht ▸ hnn t ht, heq le_rfl ▸ h0, fun T hT ↦
      (hac T hT).congr (by rw [uIcc_of_le hT]; exact heq.mono fun _ hx ↦ hx.1), ?_⟩
    filter_upwards [hode, hderiv, ae_restrict_mem measurableSet_Ici] with t ht hd hmem
    rwa [← hd, ← heq hmem]
  · refine ⟨fun t ht ↦ (heq ht).symm ▸ hnn t ht, (heq le_rfl).symm ▸ h0, fun T hT ↦
      (hac T hT).congr (by rw [uIcc_of_le hT]; exact heq.symm.mono fun _ hx ↦ hx.1), ?_⟩
    filter_upwards [hode, hderiv, ae_restrict_mem measurableSet_Ici] with t ht hd hmem
    rwa [hd, heq hmem]

end IsSquareRootODESolution

private lemma sqrt_sub_sqrt_eq_neg_integral_of_pos {a y : ℝ → ℝ} {y₀ u v : ℝ}
    (hy : IsSquareRootODESolution a y₀ y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hpos : ∀ s ∈ Icc u v, 0 < y s) :
    Real.sqrt (y v) - Real.sqrt (y u) = -∫ s in u..v, a s := by
  have hyac := hy.absolutelyContinuousOnInterval_Icc hu huv
  have hwac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (y s)) u v :=
    hyac.comp_of_contDiffAt fun _ ⟨s, hs, hys⟩ ↦
      hys ▸ Real.contDiffAt_sqrt (hpos s (uIcc_of_le huv ▸ hs)).ne'
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc u v), DifferentiableAt ℝ y s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hyac.ae_differentiableAt.mono fun s hs hsmem ↦ hs (uIcc_of_le huv ▸ hsmem)
  have hae : ∀ᵐ s, s ∈ uIoc u v → deriv (fun t ↦ Real.sqrt (y t)) s = -a s := by
    rw [uIoc_of_le huv]
    have h1 : ∀ᵐ s ∂volume.restrict (Icc u v), deriv (fun t ↦ Real.sqrt (y t)) s = -a s := by
      filter_upwards [hdiff,
        ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hu.trans hs.1) hy.ae_deriv,
        ae_restrict_mem measurableSet_Icc] with s hs hode hsmem
      have hspos : 0 < y s := hpos s hsmem
      have hsqrt_pos : 0 < Real.sqrt (y s) := Real.sqrt_pos.mpr hspos
      have hd : HasDerivAt (fun t ↦ Real.sqrt (y t))
          (1 / (2 * Real.sqrt (y s)) * deriv y s) s :=
        (Real.hasDerivAt_sqrt hspos.ne').comp s hs.hasDerivAt
      rw [hd.deriv]
      have hdy : deriv y s = -(2 * a s * Real.sqrt (y s)) := by linarith
      rw [hdy]
      have h2s : 2 * Real.sqrt (y s) ≠ 0 := by positivity
      field_simp
    rw [ae_restrict_iff' measurableSet_Icc] at h1
    exact h1.mono fun s hs hmem ↦ hs (Ioc_subset_Icc_self hmem)
  calc Real.sqrt (y v) - Real.sqrt (y u)
      = ∫ s in u..v, deriv (fun t ↦ Real.sqrt (y t)) s := hwac.integral_deriv_eq_sub.symm
    _ = ∫ s in u..v, -a s := intervalIntegral.integral_congr_ae hae
    _ = -∫ s in u..v, a s := intervalIntegral.integral_neg

end SolutionPredicate

/-! ### 2. Skorokhod Profile, Maximal Solution, Continuity, and Absolute Continuity -/

section SkorokhodDefinitions

private noncomputable def skorokhodPrim (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, a s

private noncomputable def skorokhodReg (a : ℝ → ℝ) (y₀ t : ℝ) : ℝ :=
  max (Real.sqrt y₀) (sSup (skorokhodPrim a '' Icc 0 t))

private lemma intervalIntegrable_of_locallyIntegrableOn {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable a volume u v :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    (ha.integrableOn_compact_subset (fun _ hs ↦ hu.trans hs.1) isCompact_Icc)

private lemma continuousOn_skorokhodPrim {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) : ContinuousOn (skorokhodPrim a) (Ici (0 : ℝ)) :=
  continuousOn_Ici_of_ac fun _ hT ↦
    (intervalIntegrable_of_locallyIntegrableOn ha le_rfl hT)
      |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

private lemma bddAbove_skorokhodPrim_image {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) {t : ℝ} :
    BddAbove (skorokhodPrim a '' Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn
    ((continuousOn_skorokhodPrim ha).mono fun _ hs ↦ hs.1)).bddAbove

private lemma skorokhodPrim_le_skorokhodReg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {τ t : ℝ} (hτ : τ ∈ Icc 0 t) :
    skorokhodPrim a τ ≤ skorokhodReg a y₀ t :=
  (le_csSup (bddAbove_skorokhodPrim_image ha) ⟨τ, hτ, rfl⟩).trans (le_max_right _ _)

private lemma monotoneOn_skorokhodReg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    MonotoneOn (skorokhodReg a y₀) (Ici (0 : ℝ)) := fun _ hs _ _ hst ↦
  max_le_max_left _ <| csSup_le_csSup (bddAbove_skorokhodPrim_image ha)
    ⟨skorokhodPrim a 0, 0, ⟨le_rfl, hs⟩, rfl⟩ (image_mono (Icc_subset_Icc_right hst))

private lemma monotoneOn_skorokhodPrim_of_ae_nonneg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ a t) :
    MonotoneOn (skorokhodPrim a) (Ici (0 : ℝ)) := fun u hu _ _ huv ↦ by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrableOn ha le_rfl hu)
    (intervalIntegrable_of_locallyIntegrableOn ha hu huv)
  have hnn : 0 ≤ ∫ s in u.._, a s :=
    intervalIntegral.integral_nonneg_of_ae_restrict huv
      (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hu.trans hs.1) ha_nn)
  dsimp [skorokhodPrim]; linarith

private lemma skorokhodReg_sub_le_integral_abs {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    skorokhodReg a y₀ t - skorokhodReg a y₀ s ≤ ∫ u in s..t, |a u| := by
  have hint_abs := (intervalIntegrable_of_locallyIntegrableOn ha hs hst).abs
  have hint_nn : 0 ≤ ∫ u in s..t, |a u| :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ abs_nonneg _
  rw [sub_le_iff_le_add']
  refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hint_nn)) ?_
  refine csSup_le ⟨skorokhodPrim a 0, 0, ⟨le_rfl, hs.trans hst⟩, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rcases le_or_gt τ s with hτs | hsτ
  · exact (skorokhodPrim_le_skorokhodReg ha y₀ ⟨hτ.1, hτs⟩).trans
      (le_add_of_nonneg_right hint_nn)
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_locallyIntegrableOn ha le_rfl hs)
      (intervalIntegrable_of_locallyIntegrableOn ha hs hsτ.le)
    have hdiff : skorokhodPrim a τ - skorokhodPrim a s = ∫ u in s..τ, a u := by
      dsimp [skorokhodPrim]; linarith
    have h1 : ∫ u in s..τ, a u ≤ ∫ u in s..τ, |a u| :=
      intervalIntegral.integral_mono_on hsτ.le
        (intervalIntegrable_of_locallyIntegrableOn ha hs hsτ.le)
        (intervalIntegrable_of_locallyIntegrableOn ha hs hsτ.le).abs
        fun u _ ↦ le_abs_self (a u)
    have h2 : ∫ u in s..τ, |a u| ≤ ∫ u in s..t, |a u| :=
      intervalIntegral.integral_mono_interval le_rfl hsτ.le hτ.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs
    linarith [skorokhodPrim_le_skorokhodReg ha y₀ ⟨hs, le_rfl⟩]

private lemma absolutelyContinuousOnInterval_skorokhodReg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (skorokhodReg a y₀) 0 T := by
  let V : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, |a u|
  have hVac : AbsolutelyContinuousOnInterval V 0 T :=
    (intervalIntegrable_of_locallyIntegrableOn ha le_rfl hT).abs
      |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hdist : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      dist (skorokhodReg a y₀ x) (skorokhodReg a y₀ y) ≤ dist (V x) (V y) := by
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm (V x)]
      exact this y hy x hx (le_of_not_ge hxy)
    have hM_le := monotoneOn_skorokhodReg ha y₀ hx.1 hy.1 hxy
    have hV_diff : V y - V x = ∫ u in x..y, |a u| := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locallyIntegrableOn ha le_rfl hx.1).abs
        (intervalIntegrable_of_locallyIntegrableOn ha hx.1 hxy).abs
      dsimp [V]; linarith
    have hV_nn : 0 ≤ V y - V x := by
      rw [hV_diff]; exact intervalIntegral.integral_nonneg hxy fun _ _ ↦ abs_nonneg _
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hM_le),
      abs_sub_comm (V x), abs_of_nonneg hV_nn, hV_diff]
    exact skorokhodReg_sub_le_integral_abs ha y₀ hx.1 hxy
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hVac
  rw [eventually_inf_principal]
  filter_upwards with E hE
  exact Finset.sum_le_sum fun i hi ↦
    hdist _ (uIcc_of_le hT ▸ (hE.1 i hi).1) _ (uIcc_of_le hT ▸ (hE.1 i hi).2)

/-- The Skorokhod maximal square-root profile
`w*(t) = max (√y₀) (sup_{τ ∈ [0, t]} ∫₀^τ a) - ∫₀^t a` associated with the degenerate
square-root Cauchy problem `y' + 2 a √y = 0`, `y(0) = y₀`. -/
noncomputable def skorokhodRootProfile (a : ℝ → ℝ) (y₀ t : ℝ) : ℝ :=
  max (Real.sqrt y₀) (sSup ((fun τ ↦ ∫ s in (0 : ℝ)..τ, a s) '' Icc 0 t)) -
    ∫ s in (0 : ℝ)..t, a s

/-- The Skorokhod maximal nonnegative Carathéodory solution `y*(t) = (w*(t)) ^ 2` to the
degenerate square-root Cauchy problem `y' + 2 a √y = 0`, `y(0) = y₀`. -/
noncomputable def skorokhodRootMaxSol (a : ℝ → ℝ) (y₀ t : ℝ) : ℝ :=
  (skorokhodRootProfile a y₀ t) ^ 2

/-- Defining formula for `ODE.skorokhodRootProfile`. -/
theorem skorokhodRootProfile_def (a : ℝ → ℝ) (y₀ t : ℝ) :
    skorokhodRootProfile a y₀ t =
      max (Real.sqrt y₀) (sSup ((fun τ ↦ ∫ s in (0 : ℝ)..τ, a s) '' Icc 0 t)) -
        ∫ s in (0 : ℝ)..t, a s :=
  rfl

/-- Defining formula for `ODE.skorokhodRootMaxSol`. -/
theorem skorokhodRootMaxSol_def (a : ℝ → ℝ) (y₀ t : ℝ) :
    skorokhodRootMaxSol a y₀ t = (skorokhodRootProfile a y₀ t) ^ 2 :=
  rfl

/-- Initial value of `ODE.skorokhodRootProfile` at `t = 0`. -/
@[simp, grind =]
theorem skorokhodRootProfile_zero (a : ℝ → ℝ) (y₀ : ℝ) :
    skorokhodRootProfile a y₀ 0 = Real.sqrt y₀ := by
  simp [skorokhodRootProfile, Icc_self, Real.sqrt_nonneg]

/-- Initial value of `ODE.skorokhodRootMaxSol` at `t = 0` for `y₀ ≥ 0`. -/
@[simp, grind =]
theorem skorokhodRootMaxSol_zero (a : ℝ → ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    skorokhodRootMaxSol a y₀ 0 = y₀ := by
  simp [skorokhodRootMaxSol, Real.sq_sqrt hy₀]

/-- `ODE.skorokhodRootProfile` is nonnegative on `[0, ∞)` whenever `a` is locally integrable on
`[0, ∞)`. -/
theorem skorokhodRootProfile_nonneg {a : ℝ → ℝ} (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ skorokhodRootProfile a y₀ t :=
  sub_nonneg.mpr (skorokhodPrim_le_skorokhodReg ha y₀ ⟨ht, le_rfl⟩)

/-- `ODE.skorokhodRootMaxSol` is everywhere nonnegative. -/
theorem skorokhodRootMaxSol_nonneg (a : ℝ → ℝ) (y₀ t : ℝ) : 0 ≤ skorokhodRootMaxSol a y₀ t :=
  sq_nonneg _

/-- The square root of `ODE.skorokhodRootMaxSol` recovers `ODE.skorokhodRootProfile` on `[0, ∞)`. -/
theorem sqrt_skorokhodRootMaxSol {a : ℝ → ℝ} (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (skorokhodRootMaxSol a y₀ t) = skorokhodRootProfile a y₀ t :=
  Real.sqrt_sq (skorokhodRootProfile_nonneg ha y₀ ht)

/-- Congruence of `ODE.skorokhodRootProfile` under a.e. equality of `a` on `[0, ∞)`. -/
theorem skorokhodRootProfile_congr_ae {a₁ a₂ : ℝ → ℝ}
    (ha : a₁ =ᵐ[volume.restrict (Ici (0 : ℝ))] a₂) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRootProfile a₁ y₀ t = skorokhodRootProfile a₂ y₀ t := by
  have ha' : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), a₁ s = a₂ s := ha
  rw [ae_restrict_iff' measurableSet_Ici] at ha'
  have hint_eq : ∀ τ ≥ (0 : ℝ), (∫ s in (0 : ℝ)..τ, a₁ s) = ∫ s in (0 : ℝ)..τ, a₂ s := fun τ hτ ↦
    intervalIntegral.integral_congr_ae <| by
      rw [uIoc_of_le hτ]
      exact ha'.mono fun s hs hmem ↦ hs hmem.1.le
  have himg : (fun τ ↦ ∫ s in (0 : ℝ)..τ, a₁ s) '' Icc 0 t =
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, a₂ s) '' Icc 0 t :=
    image_congr fun τ hτ ↦ hint_eq τ hτ.1
  simp only [skorokhodRootProfile, himg, hint_eq t ht]

/-- Congruence of `ODE.skorokhodRootMaxSol` under a.e. equality of `a` on `[0, ∞)`. -/
theorem skorokhodRootMaxSol_congr_ae {a₁ a₂ : ℝ → ℝ}
    (ha : a₁ =ᵐ[volume.restrict (Ici (0 : ℝ))] a₂) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRootMaxSol a₁ y₀ t = skorokhodRootMaxSol a₂ y₀ t := by
  simp only [skorokhodRootMaxSol, skorokhodRootProfile_congr_ae ha y₀ ht]

/-- Shifted supremum representation of `ODE.skorokhodRootProfile`:
`w*(t) = max (√y₀ - ∫₀^t a) (sup_{τ ∈ [0, t]} (- ∫_τ^t a))`. -/
theorem skorokhodRootProfile_eq_max_sSup_sub {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRootProfile a y₀ t =
      max (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s)
        (sSup ((fun τ ↦ -∫ s in τ..t, a s) '' Icc 0 t)) := by
  have hne : (skorokhodPrim a '' Icc 0 t).Nonempty := ⟨skorokhodPrim a 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : BddAbove (skorokhodPrim a '' Icc 0 t) := bddAbove_skorokhodPrim_image ha
  have hshift : sSup (skorokhodPrim a '' Icc 0 t) - skorokhodPrim a t =
      sSup ((fun τ ↦ -∫ s in τ..t, a s) '' Icc 0 t) := by
    have himg : (fun τ ↦ -∫ s in τ..t, a s) '' Icc 0 t =
        (fun x ↦ x - skorokhodPrim a t) '' (skorokhodPrim a '' Icc 0 t) := by
      rw [← image_comp]
      refine image_congr fun τ hτ ↦ ?_
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locallyIntegrableOn ha le_rfl hτ.1)
        (intervalIntegrable_of_locallyIntegrableOn ha hτ.1 hτ.2)
      dsimp [skorokhodPrim]; linarith
    rw [himg]
    have hbdd' : BddAbove ((fun x ↦ x - skorokhodPrim a t) '' (skorokhodPrim a '' Icc 0 t)) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨M - skorokhodPrim a t, by rintro _ ⟨x, hx, rfl⟩; linarith [hM hx]⟩
    refine le_antisymm ?_ (csSup_le (hne.image _) fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ sub_le_sub_right (le_csSup hbdd hx) _)
    rw [sub_le_iff_le_add]
    exact csSup_le hne fun x hx ↦ by linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
  calc skorokhodRootProfile a y₀ t
      = max (Real.sqrt y₀) (sSup (skorokhodPrim a '' Icc 0 t)) - skorokhodPrim a t := rfl
    _ = max (Real.sqrt y₀ - skorokhodPrim a t)
          (sSup (skorokhodPrim a '' Icc 0 t) - skorokhodPrim a t) := (max_sub_sub_right _ _ _).symm
    _ = max (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s)
          (sSup ((fun τ ↦ -∫ s in τ..t, a s) '' Icc 0 t)) := by rw [hshift]; rfl

/-- `ODE.skorokhodRootProfile` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval_skorokhodRootProfile {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (skorokhodRootProfile a y₀) 0 T :=
  (absolutelyContinuousOnInterval_skorokhodReg ha y₀ hT).fun_sub
    ((intervalIntegrable_of_locallyIntegrableOn ha le_rfl hT)
      |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

/-- `ODE.skorokhodRootMaxSol` is absolutely continuous on `[0, T]` for every `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval_skorokhodRootMaxSol {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (skorokhodRootMaxSol a y₀) 0 T := by
  have h := absolutelyContinuousOnInterval_skorokhodRootProfile ha y₀ hT
  have heq : skorokhodRootMaxSol a y₀ =
      fun t ↦ skorokhodRootProfile a y₀ t * skorokhodRootProfile a y₀ t := by
    ext t; simp [skorokhodRootMaxSol, sq]
  rw [heq]
  exact h.fun_mul h

/-- `ODE.skorokhodRootProfile` is continuous on `[0, ∞)`. -/
theorem continuousOn_skorokhodRootProfile {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    ContinuousOn (skorokhodRootProfile a y₀) (Ici (0 : ℝ)) :=
  continuousOn_Ici_of_ac fun _ hT ↦
    absolutelyContinuousOnInterval_skorokhodRootProfile ha y₀ hT

/-- `ODE.skorokhodRootMaxSol` is continuous on `[0, ∞)`. -/
theorem continuousOn_skorokhodRootMaxSol {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    ContinuousOn (skorokhodRootMaxSol a y₀) (Ici (0 : ℝ)) :=
  (continuousOn_skorokhodRootProfile ha y₀).pow 2

end SkorokhodDefinitions

/-! ### 3. Derivative Law, Indicator Reconstruction, Sign Law, and Existence -/

section DerivativeAndExistence

private lemma ae_hasDerivAt_skorokhodPrim {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), HasDerivAt (skorokhodPrim a) (a t) t := by
  have hmem_all : ∀ n : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) (n + 1 : ℝ) →
      HasDerivAt (skorokhodPrim a) (a t) t := fun n ↦ by
    have hI := (intervalIntegrable_of_locallyIntegrableOn ha le_rfl
      (by positivity : (0 : ℝ) ≤ n + 1)).ae_hasDerivAt_integral
    filter_upwards [hI] with t ht hmem
    exact ht (by rwa [uIcc_of_le (by positivity : (0 : ℝ) ≤ n + 1)]) 0 left_mem_uIcc
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr hmem_all] with t ht hmem
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ht n ⟨mem_Ici.mp hmem, by linarith⟩

private lemma ae_differentiableAt_Ici_of_ac {f : ℝ → ℝ}
    (hf : ∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval f 0 T) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), DifferentiableAt ℝ f t := by
  have hmem_all : ∀ n : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) (n + 1 : ℝ) → DifferentiableAt ℝ f t := fun n ↦ by
    filter_upwards [(hf (n + 1 : ℝ) (by positivity)).ae_differentiableAt] with t ht hmem
    exact ht (by rwa [uIcc_of_le (by positivity : (0 : ℝ) ≤ n + 1)])
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr hmem_all] with t ht hmem
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ht n ⟨mem_Ici.mp hmem, by linarith⟩

private lemma eventuallyEq_const_skorokhodReg_of_pos {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {t : ℝ} (ht : 0 < t)
    (hw : 0 < skorokhodRootProfile a y₀ t) :
    skorokhodReg a y₀ =ᶠ[𝓝 t] fun _ ↦ skorokhodReg a y₀ t := by
  have hlt : skorokhodPrim a t < skorokhodReg a y₀ t := sub_pos.mp hw
  have hev_lt : ∀ᶠ u in 𝓝 t, skorokhodPrim a u < skorokhodReg a y₀ t :=
    ((continuousOn_skorokhodPrim ha).continuousAt (Ici_mem_nhds ht)).eventually (Iio_mem_nhds hlt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_lt.and (Ioi_mem_nhds ht))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := (hδ hu).2
  rcases le_or_gt t u with htu | hut
  · refine le_antisymm ?_ (monotoneOn_skorokhodReg ha y₀ ht.le hu_pos.le htu)
    refine max_le (le_max_left _ _)
      (csSup_le ⟨skorokhodPrim a 0, 0, ⟨le_rfl, hu_pos.le⟩, rfl⟩ ?_)
    rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ t with hτt | htτ
    · exact skorokhodPrim_le_skorokhodReg ha y₀ ⟨hτ.1, hτt⟩
    · have hτu : dist τ t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htτ.le)]
        have : |u - t| < δ := by rwa [Real.dist_eq] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr htu)] at this
        linarith [hτ.2]
      exact (hδ hτu).1.le
  · refine le_antisymm (monotoneOn_skorokhodReg ha y₀ hu_pos.le ht.le hut.le) ?_
    have hcont_ut : ContinuousOn (skorokhodPrim a) (Icc u t) :=
      (continuousOn_skorokhodPrim ha).mono fun _ hx ↦ hu_pos.le.trans hx.1
    obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, left_mem_Icc.mpr hut.le⟩ hcont_ut
    have hτ₀_lt : skorokhodPrim a τ₀ < skorokhodReg a y₀ t := by
      have hdist : dist τ₀ t < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ₀.2)]
        have : |u - t| < δ := by rwa [Real.dist_eq] at hu
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hut.le)] at this
        linarith [hτ₀.1]
      exact (hδ hdist).1
    have hle_max : skorokhodReg a y₀ t ≤ max (skorokhodReg a y₀ u) (skorokhodPrim a τ₀) := by
      refine max_le ((le_max_left _ _).trans (le_max_left _ _))
        (csSup_le ⟨skorokhodPrim a 0, 0, ⟨le_rfl, ht.le⟩, rfl⟩ ?_)
      rintro _ ⟨τ, hτ, rfl⟩
      rcases le_or_gt τ u with hτu | huτ
      · exact (skorokhodPrim_le_skorokhodReg ha y₀ ⟨hτ.1, hτu⟩).trans (le_max_left _ _)
      · exact (hmax ⟨huτ.le, hτ.2⟩).trans (le_max_right _ _)
    rcases le_max_iff.mp hle_max with h1 | h2
    · exact h1
    · exfalso; linarith

private lemma nonneg_of_hasDerivAt_monotoneOn {f : ℝ → ℝ} {t d : ℝ}
    (hf : MonotoneOn f (Ici (0 : ℝ))) (ht : 0 < t) (hd : HasDerivAt f d t) : 0 ≤ d := by
  have hlim : Tendsto (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 d) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) fun h (hh : h ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.mp hh).ne')
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [smul_eq_mul, div_eq_inv_mul]
  exact ge_of_tendsto hlim <| eventually_nhdsWithin_of_forall fun h hh ↦ by
    have hpos : 0 < h := mem_Ioi.mp hh
    exact div_nonneg
      (sub_nonneg.mpr (hf (mem_Ici.mpr ht.le) (mem_Ici.mpr (by linarith)) (by linarith))) hpos.le

/-- **Explicit almost-everywhere derivative of `ODE.skorokhodRootProfile`.** For a.e. `t ≥ 0`,
`w*` has derivative `-a(t)` where `w*(t) > 0` and `0` where `w*(t) = 0`. -/
theorem ae_hasDerivAt_skorokhodRootProfile {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      HasDerivAt (skorokhodRootProfile a y₀)
        (-(if 0 < skorokhodRootProfile a y₀ t then a t else 0)) t := by
  filter_upwards [ae_pos_restrict_Ici, ae_hasDerivAt_skorokhodPrim ha,
    ae_differentiableAt_Ici_of_ac (fun _ hT ↦
      absolutelyContinuousOnInterval_skorokhodRootProfile ha y₀ hT)] with t ht hA hw_diff
  rcases (skorokhodRootProfile_nonneg ha y₀ ht.le).eq_or_lt with hzero | hpos
  · simp only [← hzero, lt_self_iff_false, ↓reduceIte, neg_zero]
    have hmin : IsLocalMin (skorokhodRootProfile a y₀) t :=
      Filter.mem_of_superset (Ici_mem_nhds ht) fun u hu ↦
        hzero ▸ skorokhodRootProfile_nonneg ha y₀ hu
    simpa [hmin.deriv_eq_zero] using hw_diff.hasDerivAt
  · simp only [hpos, ↓reduceIte]
    have hM : HasDerivAt (skorokhodReg a y₀) 0 t :=
      (hasDerivAt_const t (skorokhodReg a y₀ t)).congr_of_eventuallyEq
        (eventuallyEq_const_skorokhodReg_of_pos ha y₀ ht hpos)
    have hsub : HasDerivAt (fun s ↦ skorokhodReg a y₀ s - skorokhodPrim a s) (-a t) t := by
      simpa only [zero_sub] using hM.fun_sub hA
    exact hsub

/-- Almost-everywhere `deriv` formula for `ODE.skorokhodRootProfile`. -/
theorem ae_deriv_skorokhodRootProfile {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      deriv (skorokhodRootProfile a y₀) t =
        -(if 0 < skorokhodRootProfile a y₀ t then a t else 0) :=
  (ae_hasDerivAt_skorokhodRootProfile ha y₀).mono fun _ h ↦ h.deriv

/-- **Maximality sign law**: for almost every `t ≥ 0`, wherever the Skorokhod profile vanishes
(`w*(t) = 0`), the coefficient satisfies `a(t) ≥ 0`. -/
theorem ae_nonneg_of_skorokhodRootProfile_eq_zero {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), skorokhodRootProfile a y₀ t = 0 → 0 ≤ a t := by
  filter_upwards [ae_pos_restrict_Ici, ae_hasDerivAt_skorokhodPrim ha,
    ae_hasDerivAt_skorokhodRootProfile ha y₀] with t ht hA hw hzero
  simp only [hzero, lt_self_iff_false, ↓reduceIte, neg_zero] at hw
  have hM : HasDerivAt (skorokhodReg a y₀) (a t) t := by
    have heq : skorokhodReg a y₀ = fun s ↦ skorokhodRootProfile a y₀ s + skorokhodPrim a s := by
      ext s
      exact (sub_add_cancel (skorokhodReg a y₀ s) (skorokhodPrim a s)).symm
    rw [heq]
    simpa only [zero_add] using hw.fun_add hA
  exact nonneg_of_hasDerivAt_monotoneOn (monotoneOn_skorokhodReg ha y₀) ht hM

/-- Equivalent form of the maximality sign law: `a*(t) ≤ a(t)` for almost every `t ≥ 0`, where
`a*(t) = a(t)` if `w*(t) > 0` and `0` otherwise. -/
theorem ae_indicator_le_of_skorokhodRootProfile {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      (if 0 < skorokhodRootProfile a y₀ t then a t else 0) ≤ a t := by
  filter_upwards [ae_nonneg_of_skorokhodRootProfile_eq_zero ha y₀,
    ae_restrict_mem measurableSet_Ici] with t hsign ht
  split_ifs with hpos
  · exact le_rfl
  · exact hsign (le_antisymm (not_lt.mp hpos) (skorokhodRootProfile_nonneg ha y₀ ht))

/-- **Integral reconstruction formula** for `ODE.skorokhodRootProfile`: for every `t ≥ 0`,
`w*(t) = √y₀ - ∫ s in 0..t, if 0 < w*(s) then a(s) else 0`. -/
theorem skorokhodRootProfile_eq_sub_integral_indicator {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRootProfile a y₀ t =
      Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, if 0 < skorokhodRootProfile a y₀ s then a s else 0 := by
  have hac := absolutelyContinuousOnInterval_skorokhodRootProfile ha y₀ ht
  have hae : ∀ᵐ s, s ∈ uIoc 0 t →
      deriv (skorokhodRootProfile a y₀) s =
        -(if 0 < skorokhodRootProfile a y₀ s then a s else 0) := by
    rw [uIoc_of_le ht]
    have h1 := ae_restrict_of_ae_restrict_of_subset (fun _ (hs : _ ∈ Icc 0 t) ↦ hs.1)
      (ae_deriv_skorokhodRootProfile ha y₀)
    rw [ae_restrict_iff' measurableSet_Icc] at h1
    exact h1.mono fun s hs hmem ↦ hs (Ioc_subset_Icc_self hmem)
  have hint : skorokhodRootProfile a y₀ t - Real.sqrt y₀ =
      -∫ s in (0 : ℝ)..t, if 0 < skorokhodRootProfile a y₀ s then a s else 0 := by
    calc skorokhodRootProfile a y₀ t - Real.sqrt y₀
        = skorokhodRootProfile a y₀ t - skorokhodRootProfile a y₀ 0 := by
            rw [skorokhodRootProfile_zero]
      _ = ∫ s in (0 : ℝ)..t, deriv (skorokhodRootProfile a y₀) s := hac.integral_deriv_eq_sub.symm
      _ = ∫ s in (0 : ℝ)..t, -(if 0 < skorokhodRootProfile a y₀ s then a s else 0) :=
            intervalIntegral.integral_congr_ae hae
      _ = -∫ s in (0 : ℝ)..t, if 0 < skorokhodRootProfile a y₀ s then a s else 0 :=
            intervalIntegral.integral_neg
  linarith

/-- **Existence**: for any locally integrable `a` on `[0, ∞)` and any `y₀ ≥ 0`,
`ODE.skorokhodRootMaxSol a y₀` satisfies `ODE.IsSquareRootODESolution a y₀`. -/
theorem isSquareRootODESolution_skorokhodRootMaxSol {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    IsSquareRootODESolution a y₀ (skorokhodRootMaxSol a y₀) := by
  refine ⟨hy₀, fun t _ ↦ skorokhodRootMaxSol_nonneg a y₀ t, skorokhodRootMaxSol_zero a hy₀,
    fun _ hT ↦ absolutelyContinuousOnInterval_skorokhodRootMaxSol ha y₀ hT, ?_⟩
  filter_upwards [ae_hasDerivAt_skorokhodRootProfile ha y₀,
    ae_restrict_mem measurableSet_Ici] with t hw ht
  have hsq : HasDerivAt (skorokhodRootMaxSol a y₀)
      (2 * skorokhodRootProfile a y₀ t *
        (-(if 0 < skorokhodRootProfile a y₀ t then a t else 0))) t := by
    have hpow : HasDerivAt (skorokhodRootMaxSol a y₀)
        (↑(2 : ℕ) * skorokhodRootProfile a y₀ t ^ (2 - 1) *
          (-(if 0 < skorokhodRootProfile a y₀ t then a t else 0))) t :=
      hw.fun_pow 2
    convert hpow using 1
    ring
  rw [hsq.deriv, sqrt_skorokhodRootMaxSol ha y₀ ht]
  split_ifs with hpos
  · ring
  · have hz : skorokhodRootProfile a y₀ t = 0 :=
      le_antisymm (not_lt.mp hpos) (skorokhodRootProfile_nonneg ha y₀ ht)
    simp [hz]

end DerivativeAndExistence

/-! ### 4. Maximality, Local and Global Uniqueness, and Bounds -/

section MaximalityUniquenessBounds

/-- Every Carathéodory solution `y` of `y' + 2 a √y = 0`, `y(0) = y₀`, satisfies
`√(y t) ≤ ODE.skorokhodRootProfile a y₀ t` for all `t ≥ 0`. -/
theorem sqrt_le_skorokhodRootProfile_of_isSquareRootODESolution {a y : ℝ → ℝ} {y₀ : ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (hy : IsSquareRootODESolution a y₀ y)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (y t) ≤ skorokhodRootProfile a y₀ t := by
  rcases (hy.nonneg ht).eq_or_lt with hzero | hyt_pos
  · rw [← hzero, Real.sqrt_zero]
    exact skorokhodRootProfile_nonneg ha y₀ ht
  · set S : Set ℝ := {s ∈ Icc 0 t | y s = 0}
    by_cases hS : S.Nonempty
    · have hS_closed : IsClosed S :=
        (hy.continuousOn.mono fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      set s₀ : ℝ := sSup S
      have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS hS_bdd
      have hs₀_lt : s₀ < t :=
        lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ hyt_pos.ne' (heq ▸ hs₀_mem.2)
      have hpos_Ioc : ∀ s ∈ Ioc s₀ t, 0 < y s := fun s hs ↦
        lt_of_le_of_ne (hy.nonneg (hs₀_mem.1.1.trans hs.1.le)) fun hzs ↦
          not_le.mpr hs.1 (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hzs.symm⟩)
      have hconst : ∀ u ∈ Ioo s₀ t,
          Real.sqrt (y t) - Real.sqrt (y u) = skorokhodPrim a u - skorokhodPrim a t := by
        intro u hu
        have h1 := sqrt_sub_sqrt_eq_neg_integral_of_pos hy (hs₀_mem.1.1.trans hu.1.le) hu.2.le
          fun s hs ↦ hpos_Ioc s ⟨hu.1.trans_le hs.1, hs.2⟩
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locallyIntegrableOn ha le_rfl (hs₀_mem.1.1.trans hu.1.le))
          (intervalIntegrable_of_locallyIntegrableOn ha (hs₀_mem.1.1.trans hu.1.le) hu.2.le)
        dsimp [skorokhodPrim]; linarith
      have hlim_lhs : Tendsto (fun u ↦ Real.sqrt (y t) - Real.sqrt (y u)) (𝓝[>] s₀)
          (𝓝 (Real.sqrt (y t) - Real.sqrt (y s₀))) :=
        tendsto_const_nhds.sub <| Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          ((hy.continuousOn s₀ hs₀_mem.1.1).mono fun _ hu ↦ hs₀_mem.1.1.trans (mem_Ioi.mp hu).le)
      have hlim_rhs : Tendsto (fun u ↦ skorokhodPrim a u - skorokhodPrim a t) (𝓝[>] s₀)
          (𝓝 (skorokhodPrim a s₀ - skorokhodPrim a t)) :=
        (((continuousOn_skorokhodPrim ha) s₀ hs₀_mem.1.1).mono fun _ hu ↦
          hs₀_mem.1.1.trans (mem_Ioi.mp hu).le).sub tendsto_const_nhds
      have heq_s₀ : Real.sqrt (y t) - Real.sqrt (y s₀) = skorokhodPrim a s₀ - skorokhodPrim a t :=
        tendsto_nhds_unique
          (hlim_lhs.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₀_lt) hconst)) hlim_rhs
      rw [hs₀_mem.2, Real.sqrt_zero, sub_zero] at heq_s₀
      rw [heq_s₀]
      exact sub_le_sub_right (skorokhodPrim_le_skorokhodReg ha y₀ hs₀_mem.1) _
    · have hpos_all : ∀ s ∈ Icc 0 t, 0 < y s := fun s hs ↦
        lt_of_le_of_ne (hy.nonneg hs.1) fun hzs ↦ hS ⟨s, hs, hzs.symm⟩
      have h1 := sqrt_sub_sqrt_eq_neg_integral_of_pos hy le_rfl ht hpos_all
      rw [hy.zero] at h1
      have : Real.sqrt (y t) = Real.sqrt y₀ - skorokhodPrim a t := by
        dsimp [skorokhodPrim]; linarith
      rw [this]
      exact sub_le_sub_right (le_max_left _ _) _

/-- **Maximality**: every Carathéodory solution `y` of `y' + 2 a √y = 0`, `y(0) = y₀`, satisfies
`y t ≤ ODE.skorokhodRootMaxSol a y₀ t` for all `t ≥ 0`. -/
theorem le_skorokhodRootMaxSol_of_isSquareRootODESolution {a y : ℝ → ℝ} {y₀ : ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) (hy : IsSquareRootODESolution a y₀ y)
    {t : ℝ} (ht : 0 ≤ t) :
    y t ≤ skorokhodRootMaxSol a y₀ t := by
  have h := sqrt_le_skorokhodRootProfile_of_isSquareRootODESolution ha hy ht
  calc y t = (Real.sqrt (y t)) ^ 2 := (Real.sq_sqrt (hy.nonneg ht)).symm
    _ ≤ (skorokhodRootProfile a y₀ t) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (y t)]) h
    _ = skorokhodRootMaxSol a y₀ t := rfl

/-- Pointwise supremum characterization: `ODE.skorokhodRootMaxSol a y₀ t` equals the supremum of
`y t` over all Carathéodory solutions `y` of `y' + 2 a √y = 0`, `y(0) = y₀`. -/
theorem skorokhodRootMaxSol_eq_sSup {a : ℝ → ℝ} (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    {y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    skorokhodRootMaxSol a y₀ t =
      sSup {r : ℝ | ∃ y : ℝ → ℝ, IsSquareRootODESolution a y₀ y ∧ y t = r} := by
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨skorokhodRootMaxSol a y₀ t, ?_⟩
      ⟨skorokhodRootMaxSol a y₀, isSquareRootODESolution_skorokhodRootMaxSol ha hy₀, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact le_skorokhodRootMaxSol_of_isSquareRootODESolution ha hy ht
  · refine csSup_le ⟨skorokhodRootMaxSol a y₀ t, skorokhodRootMaxSol a y₀,
      isSquareRootODESolution_skorokhodRootMaxSol ha hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_skorokhodRootMaxSol_of_isSquareRootODESolution ha hy ht

/-- **Local positive square-root identity**: if `y` solves `y' + 2 a √y = 0`, `y(0) = y₀`, and
stays strictly positive on `[0, T]`, then `√(y t) = √y₀ - ∫₀^t a` for every `t ∈ [0, T]`. -/
theorem sqrt_eq_sub_integral_of_pos {a y : ℝ → ℝ} {y₀ T : ℝ}
    (hy : IsSquareRootODESolution a y₀ y) (hpos : ∀ s ∈ Icc 0 T, 0 < y s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.sqrt (y t) = Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s := by
  have h := sqrt_sub_sqrt_eq_neg_integral_of_pos hy le_rfl ht.1
    fun s hs ↦ hpos s ⟨hs.1, hs.2.trans ht.2⟩
  rw [hy.zero] at h
  linarith

/-- **Local positive explicit formula**: if `y` solves `y' + 2 a √y = 0`, `y(0) = y₀`, and stays
strictly positive on `[0, T]`, then `y t = (√y₀ - ∫₀^t a) ^ 2` for every `t ∈ [0, T]`. -/
theorem eq_sq_sub_integral_of_pos {a y : ℝ → ℝ} {y₀ T : ℝ}
    (hy : IsSquareRootODESolution a y₀ y) (hpos : ∀ s ∈ Icc 0 T, 0 < y s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s) ^ 2 := by
  rw [← sqrt_eq_sub_integral_of_pos hy hpos ht, Real.sq_sqrt (hy.nonneg ht.1)]

/-- **Local positive uniqueness**: any strictly positive solution on `[0, T]` coincides with
`ODE.skorokhodRootMaxSol a y₀` on `[0, T]`. -/
theorem eq_skorokhodRootMaxSol_of_pos {a y : ℝ → ℝ} {y₀ T : ℝ}
    (hy : IsSquareRootODESolution a y₀ y) (hpos : ∀ s ∈ Icc 0 T, 0 < y s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = skorokhodRootMaxSol a y₀ t := by
  have hsup_le : sSup ((fun τ ↦ ∫ s in (0 : ℝ)..τ, a s) '' Icc 0 t) ≤ Real.sqrt y₀ := by
    refine csSup_le ⟨0, 0, ⟨le_rfl, ht.1⟩, by simp⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsqrt := sqrt_eq_sub_integral_of_pos hy hpos ⟨hs.1, hs.2.trans ht.2⟩
    linarith [Real.sqrt_nonneg (y s)]
  rw [eq_sq_sub_integral_of_pos hy hpos ht, skorokhodRootMaxSol, skorokhodRootProfile,
    max_eq_left hsup_le]

/-- When `a ≥ 0` a.e. on `[0, ∞)`, `ODE.skorokhodRootProfile` simplifies to the positive part
`max (√y₀ - ∫₀^t a) 0`. -/
theorem skorokhodRootProfile_eq_posPart_of_ae_nonneg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ a t) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRootProfile a y₀ t = max (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s) 0 := by
  have hmono := monotoneOn_skorokhodPrim_of_ae_nonneg ha ha_nn
  have hsup : sSup ((fun τ ↦ ∫ s in (0 : ℝ)..τ, a s) '' Icc 0 t) = ∫ s in (0 : ℝ)..t, a s := by
    refine le_antisymm ?_
      (le_csSup (bddAbove_skorokhodPrim_image ha) ⟨t, ⟨ht, le_rfl⟩, rfl⟩)
    refine csSup_le ⟨0, 0, ⟨le_rfl, ht⟩, by simp⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hmono hτ.1 ht hτ.2
  calc skorokhodRootProfile a y₀ t
      = max (Real.sqrt y₀) (∫ s in (0 : ℝ)..t, a s) - ∫ s in (0 : ℝ)..t, a s := by
          rw [skorokhodRootProfile, hsup]
    _ = max (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s)
          ((∫ s in (0 : ℝ)..t, a s) - ∫ s in (0 : ℝ)..t, a s) := (max_sub_sub_right _ _ _).symm
    _ = max (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s) 0 := by rw [sub_self]

/-- **Global uniqueness for nonnegative coefficients**: if `a ≥ 0` a.e. on `[0, ∞)`, then every
Carathéodory solution `y` of `y' + 2 a √y = 0`, `y(0) = y₀`, equals `ODE.skorokhodRootMaxSol a y₀`
on `[0, ∞)`. -/
theorem eq_skorokhodRootMaxSol_of_ae_nonneg {a y : ℝ → ℝ} {y₀ : ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ a t)
    (hy : IsSquareRootODESolution a y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    y t = skorokhodRootMaxSol a y₀ t := by
  refine le_antisymm (le_skorokhodRootMaxSol_of_isSquareRootODESolution ha hy ht) ?_
  rw [skorokhodRootMaxSol, skorokhodRootProfile_eq_posPart_of_ae_nonneg ha ha_nn y₀ ht]
  rcases le_or_gt (Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s) 0 with hle | hpos
  · rw [max_eq_right hle, sq, mul_zero]
    exact hy.nonneg ht
  · have hmono := monotoneOn_skorokhodPrim_of_ae_nonneg ha ha_nn
    have hall_pos : ∀ s ∈ Icc 0 t, 0 < y s := by
      by_contra hnot
      push Not at hnot
      set S : Set ℝ := {s ∈ Icc 0 t | y s = 0}
      have hS : S.Nonempty := by
        obtain ⟨s, hs, hys⟩ := hnot
        exact ⟨s, hs, le_antisymm hys (hy.nonneg hs.1)⟩
      have hS_closed : IsClosed S :=
        (hy.continuousOn.mono fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      set s₁ : ℝ := sInf S
      have hs₁_mem : s₁ ∈ S := hS_closed.csInf_mem hS hS_bdd
      have hy0_pos : 0 < y 0 := by
        rw [hy.zero]
        have hAt_nn : 0 ≤ skorokhodPrim a t := by simpa [skorokhodPrim] using hmono le_rfl ht ht
        exact Real.sqrt_pos.mp (by dsimp [skorokhodPrim] at hAt_nn; linarith)
      have hs₁_pos : 0 < s₁ :=
        lt_of_le_of_ne hs₁_mem.1.1 fun heq ↦ hy0_pos.ne' (heq ▸ hs₁_mem.2)
      have hpos_Ico : ∀ s ∈ Ico 0 s₁, 0 < y s := fun s hs ↦
        lt_of_le_of_ne (hy.nonneg hs.1) fun hzs ↦
          not_le.mpr hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩, hzs.symm⟩)
      have heq_u : ∀ u ∈ Ioo 0 s₁, Real.sqrt (y u) = Real.sqrt y₀ - skorokhodPrim a u := by
        intro u hu
        have h1 := sqrt_sub_sqrt_eq_neg_integral_of_pos hy le_rfl hu.1.le
          fun s hs ↦ hpos_Ico s ⟨hs.1, hs.2.trans_lt hu.2⟩
        rw [hy.zero] at h1
        dsimp [skorokhodPrim]; linarith
      have hnhds_le : 𝓝[<] s₁ ≤ 𝓝[Ici (0 : ℝ)] s₁ :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₁_pos) fun _ hu ↦ hu.1.le)
      have hlim_lhs : Tendsto (fun u ↦ Real.sqrt (y u)) (𝓝[<] s₁) (𝓝 (Real.sqrt (y s₁))) :=
        (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          (hy.continuousOn s₁ hs₁_mem.1.1)).mono_left hnhds_le
      have hlim_rhs : Tendsto (fun u ↦ Real.sqrt y₀ - skorokhodPrim a u) (𝓝[<] s₁)
          (𝓝 (Real.sqrt y₀ - skorokhodPrim a s₁)) :=
        tendsto_const_nhds.sub (((continuousOn_skorokhodPrim ha) s₁ hs₁_mem.1.1).mono_left hnhds_le)
      have heq_s₁ : Real.sqrt (y s₁) = Real.sqrt y₀ - skorokhodPrim a s₁ :=
        tendsto_nhds_unique
          (hlim_lhs.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT hs₁_pos) heq_u)) hlim_rhs
      rw [hs₁_mem.2, Real.sqrt_zero] at heq_s₁
      have hle_prim : skorokhodPrim a s₁ ≤ skorokhodPrim a t :=
        hmono hs₁_mem.1.1 ht hs₁_mem.1.2
      dsimp [skorokhodPrim] at hle_prim heq_s₁
      linarith
    rw [max_eq_left hpos.le, eq_sq_sub_integral_of_pos hy hall_pos ⟨ht, le_rfl⟩]

/-- Upper bound for `ODE.skorokhodRootProfile` under an a.e. lower bound `a ≥ -M` on `[0, T]`
(valid for any `M : ℝ`, with `max (√y₀ + M * t) 0` guarding negative `M`). -/
theorem skorokhodRootProfile_le_max_add_mul {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) {T M : ℝ}
    (hM : ∀ᵐ s ∂volume.restrict (Icc 0 T), -M ≤ a s) (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    skorokhodRootProfile a y₀ t ≤ max (Real.sqrt y₀ + M * t) 0 := by
  rw [skorokhodRootProfile_eq_max_sSup_sub ha y₀ ht.1]
  have hneg_le : ∀ τ ∈ Icc 0 t, -∫ s in τ..t, a s ≤ M * (t - τ) := fun τ hτ ↦ by
    have hae : ∀ᵐ s ∂volume.restrict (Icc τ t), -a s ≤ M :=
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hτ.1 ht.2) hM).mono fun _ hs ↦ by
        linarith
    have hle := intervalIntegral.integral_mono_ae_restrict hτ.2
      (intervalIntegrable_of_locallyIntegrableOn ha hτ.1 hτ.2).neg intervalIntegrable_const hae
    change ∫ s in τ..t, -a s ≤ ∫ _ in τ..t, M at hle
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans_eq (mul_comm _ _)
  refine max_le ?_ ?_
  · have h0 := hneg_le 0 ⟨le_rfl, ht.1⟩
    rw [sub_zero] at h0
    exact (by linarith : Real.sqrt y₀ - ∫ s in (0 : ℝ)..t, a s ≤ Real.sqrt y₀ + M * t).trans
      (le_max_left _ _)
  · refine csSup_le ⟨-∫ s in (0 : ℝ)..t, a s, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt 0 M with hM_nn | hM_neg
    · calc -∫ s in τ..t, a s ≤ M * (t - τ) := hneg_le τ hτ
        _ ≤ M * t := mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hM_nn
        _ ≤ Real.sqrt y₀ + M * t := le_add_of_nonneg_left (Real.sqrt_nonneg _)
        _ ≤ max (Real.sqrt y₀ + M * t) 0 := le_max_left _ _
    · calc -∫ s in τ..t, a s ≤ M * (t - τ) := hneg_le τ hτ
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM_neg.le (sub_nonneg.mpr hτ.2)
        _ ≤ max (Real.sqrt y₀ + M * t) 0 := le_max_right _ _

/-- Upper bound for `ODE.skorokhodRootProfile` under `a ≥ -M` a.e. on `[0, T]` with `M ≥ 0`:
`w*(t) ≤ √y₀ + M * t` for all `t ∈ [0, T]`. -/
theorem skorokhodRootProfile_le_add_mul {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ))) {T M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ᵐ s ∂volume.restrict (Icc 0 T), -M ≤ a s) (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    skorokhodRootProfile a y₀ t ≤ Real.sqrt y₀ + M * t := by
  have h := skorokhodRootProfile_le_max_add_mul ha hM y₀ ht
  rwa [max_eq_left (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hM_nn ht.1))] at h

/-- When `a ≥ 0` a.e. on `[0, ∞)`, `ODE.skorokhodRootProfile a y₀` is antitone on `[0, ∞)`. -/
theorem antitoneOn_skorokhodRootProfile_of_ae_nonneg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ a t) (y₀ : ℝ) :
    AntitoneOn (skorokhodRootProfile a y₀) (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
  rw [skorokhodRootProfile_eq_posPart_of_ae_nonneg ha ha_nn y₀ hs,
    skorokhodRootProfile_eq_posPart_of_ae_nonneg ha ha_nn y₀ ht]
  have hle := monotoneOn_skorokhodPrim_of_ae_nonneg ha ha_nn hs ht hst
  dsimp [skorokhodPrim] at hle
  exact max_le_max_right 0 (by linarith)

/-- When `a ≥ 0` a.e. on `[0, ∞)`, `ODE.skorokhodRootMaxSol a y₀` is antitone on `[0, ∞)`. -/
theorem antitoneOn_skorokhodRootMaxSol_of_ae_nonneg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ a t) (y₀ : ℝ) :
    AntitoneOn (skorokhodRootMaxSol a y₀) (Ici (0 : ℝ)) := fun s hs t ht hst ↦
  sq_le_sq' (by linarith [skorokhodRootProfile_nonneg ha y₀ hs,
      skorokhodRootProfile_nonneg ha y₀ ht])
    (antitoneOn_skorokhodRootProfile_of_ae_nonneg ha ha_nn y₀ hs ht hst)

/-- When `a ≥ 0` a.e. on `[0, ∞)` and `y₀ ≥ 0`, `ODE.skorokhodRootMaxSol a y₀ t ≤ y₀` for all
`t ≥ 0`. -/
theorem skorokhodRootMaxSol_le_initial_of_ae_nonneg {a : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ a t) {y₀ t : ℝ}
    (hy₀ : 0 ≤ y₀) (ht : 0 ≤ t) :
    skorokhodRootMaxSol a y₀ t ≤ y₀ := by
  simpa [skorokhodRootMaxSol_zero a hy₀] using
    antitoneOn_skorokhodRootMaxSol_of_ae_nonneg ha ha_nn y₀ le_rfl ht ht

end MaximalityUniquenessBounds

/-! ### 5. Pratelli's Contraction Inequality -/

section PratelliContraction

private lemma skorokhodRootProfile_sub_le_add_integral {a₁ a₂ : ℝ → ℝ}
    (ha₁ : LocallyIntegrableOn a₁ (Ici (0 : ℝ)))
    (ha₂ : LocallyIntegrableOn a₂ (Ici (0 : ℝ)))
    (y₀₁ y₀₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRootProfile a₁ y₀₁ t - skorokhodRootProfile a₂ y₀₂ t ≤
      |Real.sqrt y₀₁ - Real.sqrt y₀₂| + ∫ s in (0 : ℝ)..t, |a₁ s - a₂ s| := by
  set D : ℝ := ∫ s in (0 : ℝ)..t, |a₁ s - a₂ s|
  have hD_int : IntervalIntegrable (fun s ↦ |a₁ s - a₂ s|) volume 0 t :=
    ((intervalIntegrable_of_locallyIntegrableOn ha₁ le_rfl ht).sub
      (intervalIntegrable_of_locallyIntegrableOn ha₂ le_rfl ht)).abs
  have hdiff_le : ∀ τ ∈ Icc 0 t,
      (-∫ s in τ..t, a₁ s) - (-∫ s in τ..t, a₂ s) ≤ D := fun τ hτ ↦ by
    have h1 := intervalIntegrable_of_locallyIntegrableOn ha₁ hτ.1 hτ.2
    have h2 := intervalIntegrable_of_locallyIntegrableOn ha₂ hτ.1 hτ.2
    calc (-∫ s in τ..t, a₁ s) - (-∫ s in τ..t, a₂ s)
        = -(∫ s in τ..t, a₁ s - a₂ s) := by rw [intervalIntegral.integral_sub h1 h2]; ring
      _ ≤ |∫ s in τ..t, a₁ s - a₂ s| := neg_le_abs _
      _ ≤ ∫ s in τ..t, |a₁ s - a₂ s| := by
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ a₁ s - a₂ s) hτ.2
      _ ≤ D := intervalIntegral.integral_mono_interval hτ.1 hτ.2 le_rfl
            (Eventually.of_forall fun _ ↦ abs_nonneg _) hD_int
  rw [sub_le_iff_le_add', skorokhodRootProfile_eq_max_sSup_sub ha₁ y₀₁ ht,
    skorokhodRootProfile_eq_max_sSup_sub ha₂ y₀₂ ht]
  have hbdd₂ : BddAbove ((fun τ ↦ -∫ s in τ..t, a₂ s) '' Icc 0 t) := by
    have heq : EqOn (fun τ ↦ -∫ s in τ..t, a₂ s)
        (fun τ ↦ skorokhodPrim a₂ τ - skorokhodPrim a₂ t) (Icc 0 t) := fun τ hτ ↦ by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_locallyIntegrableOn ha₂ le_rfl hτ.1)
        (intervalIntegrable_of_locallyIntegrableOn ha₂ hτ.1 hτ.2)
      dsimp [skorokhodPrim]; linarith
    have hc : ContinuousOn (fun τ ↦ -∫ s in τ..t, a₂ s) (Icc 0 t) :=
      (((continuousOn_skorokhodPrim ha₂).mono fun _ (h : _ ∈ Icc 0 t) ↦ h.1).sub
        continuousOn_const).congr heq
    exact (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine max_le ?_ ?_
  · linarith [hdiff_le 0 ⟨le_rfl, ht⟩, le_abs_self (Real.sqrt y₀₁ - Real.sqrt y₀₂),
      le_max_left (Real.sqrt y₀₂ - ∫ s in (0 : ℝ)..t, a₂ s)
        (sSup ((fun τ ↦ -∫ s in τ..t, a₂ s) '' Icc 0 t))]
  · refine csSup_le ⟨-∫ s in (0 : ℝ)..t, a₁ s, 0, ⟨le_rfl, ht⟩, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    linarith [hdiff_le τ hτ, le_csSup hbdd₂ ⟨τ, hτ, rfl⟩,
      abs_nonneg (Real.sqrt y₀₁ - Real.sqrt y₀₂),
      le_max_right (Real.sqrt y₀₂ - ∫ s in (0 : ℝ)..t, a₂ s)
        (sSup ((fun τ ↦ -∫ s in τ..t, a₂ s) '' Icc 0 t))]

/-- **Pratelli's contraction inequality with distinct initial values**: for any two locally
integrable coefficients `a₁, a₂` on `[0, ∞)` and any `y₀₁, y₀₂ ∈ ℝ`, `t ≥ 0`,
`|w₁*(t) - w₂*(t)| ≤ |√y₀₁ - √y₀₂| + ∫₀^t |a₁(s) - a₂(s)| ds`. -/
theorem abs_skorokhodRootProfile_sub_le_add_integral {a₁ a₂ : ℝ → ℝ}
    (ha₁ : LocallyIntegrableOn a₁ (Ici (0 : ℝ)))
    (ha₂ : LocallyIntegrableOn a₂ (Ici (0 : ℝ)))
    (y₀₁ y₀₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |skorokhodRootProfile a₁ y₀₁ t - skorokhodRootProfile a₂ y₀₂ t| ≤
      |Real.sqrt y₀₁ - Real.sqrt y₀₂| + ∫ s in (0 : ℝ)..t, |a₁ s - a₂ s| := by
  refine abs_sub_le_iff.mpr ⟨skorokhodRootProfile_sub_le_add_integral ha₁ ha₂ y₀₁ y₀₂ ht, ?_⟩
  have h := skorokhodRootProfile_sub_le_add_integral ha₂ ha₁ y₀₂ y₀₁ ht
  rwa [abs_sub_comm (Real.sqrt y₀₂),
    intervalIntegral.integral_congr fun _ _ ↦ abs_sub_comm _ _] at h

/-- **Pratelli's contraction inequality** for a common initial value `y₀`:
`|w₁*(t) - w₂*(t)| ≤ ∫₀^t |a₁(s) - a₂(s)| ds` for all `t ≥ 0`. -/
theorem abs_skorokhodRootProfile_sub_le {a₁ a₂ : ℝ → ℝ}
    (ha₁ : LocallyIntegrableOn a₁ (Ici (0 : ℝ)))
    (ha₂ : LocallyIntegrableOn a₂ (Ici (0 : ℝ)))
    (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |skorokhodRootProfile a₁ y₀ t - skorokhodRootProfile a₂ y₀ t| ≤
      ∫ s in (0 : ℝ)..t, |a₁ s - a₂ s| := by
  simpa only [sub_self, abs_zero, zero_add] using
    abs_skorokhodRootProfile_sub_le_add_integral ha₁ ha₂ y₀ y₀ ht

/-- Pointwise-on-`[0, t]` form of Pratelli's contraction inequality for the square roots of the
maximal solutions `y₁*, y₂*`. -/
theorem abs_sqrt_skorokhodRootMaxSol_sub_le_of_mem_Icc {a₁ a₂ : ℝ → ℝ}
    (ha₁ : LocallyIntegrableOn a₁ (Ici (0 : ℝ)))
    (ha₂ : LocallyIntegrableOn a₂ (Ici (0 : ℝ)))
    (y₀ : ℝ) {s t : ℝ} (hs : s ∈ Icc 0 t) :
    |Real.sqrt (skorokhodRootMaxSol a₁ y₀ s) - Real.sqrt (skorokhodRootMaxSol a₂ y₀ s)| ≤
      ∫ τ in (0 : ℝ)..t, |a₁ τ - a₂ τ| := by
  rw [sqrt_skorokhodRootMaxSol ha₁ y₀ hs.1, sqrt_skorokhodRootMaxSol ha₂ y₀ hs.1]
  have hD_int : IntervalIntegrable (fun τ ↦ |a₁ τ - a₂ τ|) volume 0 t :=
    ((intervalIntegrable_of_locallyIntegrableOn ha₁ le_rfl (hs.1.trans hs.2)).sub
      (intervalIntegrable_of_locallyIntegrableOn ha₂ le_rfl (hs.1.trans hs.2))).abs
  exact (abs_skorokhodRootProfile_sub_le ha₁ ha₂ y₀ hs.1).trans
    (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hD_int)

/-- Supremum form of Pratelli's contraction inequality:
`sup_{s ∈ [0, t]} |√(y₁*(s)) - √(y₂*(s))| ≤ ∫₀^t |a₁(τ) - a₂(τ)| dτ`. -/
theorem sSup_abs_sqrt_skorokhodRootMaxSol_sub_le {a₁ a₂ : ℝ → ℝ}
    (ha₁ : LocallyIntegrableOn a₁ (Ici (0 : ℝ)))
    (ha₂ : LocallyIntegrableOn a₂ (Ici (0 : ℝ)))
    (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sSup ((fun s ↦
        |Real.sqrt (skorokhodRootMaxSol a₁ y₀ s) - Real.sqrt (skorokhodRootMaxSol a₂ y₀ s)|) ''
      Icc 0 t) ≤ ∫ τ in (0 : ℝ)..t, |a₁ τ - a₂ τ| := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact abs_sqrt_skorokhodRootMaxSol_sub_le_of_mem_Icc ha₁ ha₂ y₀ hs

end PratelliContraction

/-! ### 6. Parametric Measurability -/

section ParametricMeasurability

private lemma tendsto_floor_div_succ (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊((n + 1 : ℕ) : ℝ) * t⌋ : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
  have hlow : Tendsto (fun n : ℕ ↦ t - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · have hdn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [le_div_iff₀ hdn, sub_mul, div_mul_cancel₀ _ hdn.ne']
    linarith [Int.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * t)]
  · exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
      ((Int.floor_le _).trans_eq (mul_comm _ _))

private lemma measurable_caratheodory_approx {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hmeas : ∀ t, Measurable (fun x ↦ F x t)) (n : ℕ) :
    Measurable (fun p : α × ℝ ↦
      F p.1 ((⌊((n + 1 : ℕ) : ℝ) * p.2⌋ : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  have h1 : Measurable (fun q : α × ℤ ↦ F q.1 ((q.2 : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
    measurable_from_prod_countable_left fun k ↦ hmeas ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
  exact h1.comp (measurable_fst.prodMk
    (Int.measurable_floor.comp (measurable_const.mul measurable_snd)))

private lemma measurable_caratheodory {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hmeas : ∀ t, Measurable (fun x ↦ F x t)) (hcont : ∀ x, Continuous (F x)) :
    Measurable (uncurry F) :=
  measurable_of_tendsto_metrizable (measurable_caratheodory_approx hmeas)
    (tendsto_pi_nhds.mpr fun ⟨x, t⟩ ↦
      (hcont x).continuousAt.tendsto.comp (tendsto_floor_div_succ t))

private lemma aemeasurable_caratheodory {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ν : Measure ℝ} {F : α → ℝ → ℝ}
    (hmeas : ∀ t, Measurable (fun x ↦ F x t)) (hcont : ∀ᵐ x ∂μ, Continuous (F x)) :
    AEMeasurable (uncurry F) (μ.prod ν) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n ↦ (measurable_caratheodory_approx hmeas n).aemeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcont] with ⟨x, t⟩ hx
  exact hx.continuousAt.tendsto.comp (tendsto_floor_div_succ t)

private lemma range_succ_nonempty (n : ℕ) : (Finset.range (n + 2)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

private lemma tendsto_finset_sup'_grid {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun n : ℕ ↦ (Finset.range (n + 2)).sup' (range_succ_nonempty n)
      (fun k ↦ f ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * t))) atTop (𝓝 (sSup (f '' Icc 0 t))) := by
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht⟩ hf
  have hsup_eq : sSup (f '' Icc 0 t) = f τ₀ :=
    le_antisymm (csSup_le ⟨f 0, 0, left_mem_Icc.mpr ht, rfl⟩ fun _ ⟨_, hτ, heq⟩ ↦ heq ▸ hmax hτ)
      (le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove ⟨τ₀, hτ₀, rfl⟩)
  rw [hsup_eq]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [le_antisymm hτ₀.2 hτ₀.1]
    refine tendsto_const_nhds.congr fun n ↦ le_antisymm ?_ (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    simpa only [mul_zero] using Finset.le_sup'
      (f := fun k : ℕ ↦ f ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * 0))
      (Finset.mem_range.mpr (Nat.zero_lt_succ (n + 1)))
  · let kn : ℕ → ℕ := fun n ↦ min (n + 1) ⌊((n + 1 : ℕ) : ℝ) * (τ₀ / t)⌋₊
    let u : ℕ → ℝ := fun n ↦ (kn n : ℝ) / ((n + 1 : ℕ) : ℝ) * t
    have hkn_eq : ∀ n, kn n = ⌊((n + 1 : ℕ) : ℝ) * (τ₀ / t)⌋₊ := fun n ↦
      min_eq_right <| Nat.floor_le_of_le <|
        (mul_le_mul_of_nonneg_left ((div_le_one ht_pos).mpr hτ₀.2) (by positivity)).trans_eq
          (mul_one _)
    have hu_mem : ∀ n, u n ∈ Icc 0 t := fun n ↦ ⟨by positivity,
      (mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
          (by exact_mod_cast Nat.min_le_left _ _)) ht_pos.le).trans_eq (one_mul t)⟩
    have hu_lim : Tendsto u atTop (𝓝 τ₀) := by
      have hlow : Tendsto (fun n : ℕ ↦ τ₀ - t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 τ₀) := by
        simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hdn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (τ₀ / t))
        have hmul := mul_lt_mul_of_pos_right hlt ht_pos
        rw [mul_assoc, div_mul_cancel₀ _ ht_pos.ne'] at hmul
        dsimp [u]; rw [hkn_eq n, div_mul_eq_mul_div, le_div_iff₀ hdn, sub_mul,
          div_mul_cancel₀ _ hdn.ne']
        linarith
      · have hdn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hle := Nat.floor_le (mul_nonneg hdn.le (div_nonneg hτ₀.1 ht_pos.le))
        have hmul := mul_le_mul_of_nonneg_right hle ht_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ ht_pos.ne'] at hmul
        dsimp [u]; rw [hkn_eq n, div_mul_eq_mul_div, div_le_iff₀ hdn]; linarith
    have hfu_lim : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f τ₀)) :=
      (hf τ₀ hτ₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
          (Eventually.of_forall hu_mem))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hfu_lim tendsto_const_nhds
      (fun n ↦ Finset.le_sup' (f := fun k : ℕ ↦ f ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * t))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _))))
      (fun n ↦ Finset.sup'_le _ _ fun k hk ↦ hmax ⟨by positivity,
        (mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
            (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
          ht_pos.le).trans_eq (one_mul t)⟩)

private lemma measurable_skorokhodPrim_at {α : Type*} [MeasurableSpace α] {a : α → ℝ → ℝ}
    (ha_meas : Measurable (uncurry a)) (τ : ℝ) :
    Measurable (fun x ↦ skorokhodPrim (a x) τ) := by
  have hsm := ha_meas.stronglyMeasurable
  have h1 := (hsm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) τ))).measurable
  have h2 := (hsm.integral_prod_right (ν := volume.restrict (Ioc τ (0 : ℝ)))).measurable
  simpa only [skorokhodPrim, intervalIntegral] using h1.fun_sub h2

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aemeasurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma locallyIntegrableOn_Ici_congr_ae {a b : ℝ → ℝ}
    (ha : LocallyIntegrableOn a (Ici (0 : ℝ)))
    (heq : a =ᵐ[volume.restrict (Ici (0 : ℝ))] b) :
    LocallyIntegrableOn b (Ici (0 : ℝ)) := fun t ht ↦ by
  have hsub : Icc 0 (t + 1) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1
  have hint_b : IntegrableOn b (Icc 0 (t + 1)) :=
    (ha.integrableOn_compact_subset hsub isCompact_Icc).congr
      (ae_restrict_of_ae_restrict_of_subset hsub heq)
  exact ⟨Icc 0 (t + 1), mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩, hint_b⟩

private lemma measurable_skorokhodRootProfile_max_zero {α : Type*} [MeasurableSpace α]
    {a : α → ℝ → ℝ} {y₀ : α → ℝ} (ha_meas : Measurable (uncurry a))
    (ha_loc : ∀ x, LocallyIntegrableOn (a x) (Ici (0 : ℝ))) (hy₀ : Measurable y₀) :
    Measurable (fun p : α × ℝ ↦ skorokhodRootProfile (a p.1) (y₀ p.1) (max p.2 0)) := by
  have hA_cont : ∀ x, Continuous (fun t ↦ skorokhodPrim (a x) (max t 0)) := fun x ↦
    (continuousOn_skorokhodPrim (ha_loc x)).comp_continuous
      (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hA_meas : Measurable (fun p : α × ℝ ↦ skorokhodPrim (a p.1) (max p.2 0)) :=
    measurable_caratheodory (fun t ↦ measurable_skorokhodPrim_at ha_meas (max t 0)) hA_cont
  let G : ℕ → α × ℝ → ℝ := fun n p ↦
    (Finset.range (n + 2)).sup' (range_succ_nonempty n)
      (fun k ↦ skorokhodPrim (a p.1) ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * max p.2 0))
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦
    measurable_finset_sup' (range_succ_nonempty n) fun k _ ↦
      measurable_caratheodory
        (fun t ↦ measurable_skorokhodPrim_at ha_meas ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * max t 0))
        (fun x ↦ by
          have hc : Continuous (fun t : ℝ ↦
              skorokhodPrim (a x) (max ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * max t 0) 0)) :=
            (hA_cont x).comp (continuous_const.mul (continuous_id.max continuous_const))
          refine hc.congr fun t ↦ ?_
          have hnn : 0 ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) * max t 0 :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (n + 1))) (le_max_right t 0)
          rw [max_eq_left hnn])
  have hS_meas : Measurable (fun p : α × ℝ ↦
      sSup (skorokhodPrim (a p.1) '' Icc 0 (max p.2 0))) :=
    measurable_of_tendsto_metrizable hG_meas (tendsto_pi_nhds.mpr fun p ↦
      tendsto_finset_sup'_grid (le_max_right p.2 0)
        ((continuousOn_skorokhodPrim (ha_loc p.1)).mono fun _ h ↦ h.1))
  exact ((Real.continuous_sqrt.measurable.comp (hy₀.comp measurable_fst)).max hS_meas).sub hA_meas

/-- For any jointly measurable `a` that is locally integrable in time on `[0, ∞)` and any
measurable `y₀`, `x ↦ ODE.skorokhodRootProfile (a x) (y₀ x) t` is measurable for every `t ≥ 0`. -/
theorem measurable_skorokhodRootProfile_of_nonneg {α : Type*} [MeasurableSpace α]
    {a : α → ℝ → ℝ} {y₀ : α → ℝ} (ha_meas : Measurable (uncurry a))
    (ha_loc : ∀ x, LocallyIntegrableOn (a x) (Ici (0 : ℝ))) (hy₀ : Measurable y₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun x ↦ skorokhodRootProfile (a x) (y₀ x) t) := by
  have h := (measurable_skorokhodRootProfile_max_zero ha_meas ha_loc hy₀).comp
    (measurable_id.prodMk (measurable_const (a := t)))
  convert h using 1
  ext x
  simp only [Function.comp_apply, id_eq, max_eq_left ht]

/-- For any jointly measurable `a` that is locally integrable in time on `[0, ∞)` and any
measurable `y₀`, `x ↦ ODE.skorokhodRootMaxSol (a x) (y₀ x) t` is measurable for every `t ≥ 0`. -/
theorem measurable_skorokhodRootMaxSol_of_nonneg {α : Type*} [MeasurableSpace α]
    {a : α → ℝ → ℝ} {y₀ : α → ℝ} (ha_meas : Measurable (uncurry a))
    (ha_loc : ∀ x, LocallyIntegrableOn (a x) (Ici (0 : ℝ))) (hy₀ : Measurable y₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun x ↦ skorokhodRootMaxSol (a x) (y₀ x) t) :=
  (measurable_skorokhodRootProfile_of_nonneg ha_meas ha_loc hy₀ ht).pow_const 2

/-- Joint measurability of `(x, t) ↦ ODE.skorokhodRootProfile (a x) (y₀ x) t` on
`α × Ici (0 : ℝ)`. -/
theorem measurable_skorokhodRootProfile_prod_Ici {α : Type*} [MeasurableSpace α]
    {a : α → ℝ → ℝ} {y₀ : α → ℝ} (ha_meas : Measurable (uncurry a))
    (ha_loc : ∀ x, LocallyIntegrableOn (a x) (Ici (0 : ℝ))) (hy₀ : Measurable y₀) :
    Measurable (fun p : α × Ici (0 : ℝ) ↦ skorokhodRootProfile (a p.1) (y₀ p.1) p.2) := by
  have hproj : Measurable (fun p : α × Ici (0 : ℝ) ↦ (p.1, (p.2 : ℝ))) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have h := (measurable_skorokhodRootProfile_max_zero ha_meas ha_loc hy₀).comp hproj
  convert h using 1
  ext p
  simp only [Function.comp_apply, max_eq_left (mem_Ici.mp p.2.2)]

/-- Joint measurability of `(x, t) ↦ ODE.skorokhodRootMaxSol (a x) (y₀ x) t` on
`α × Ici (0 : ℝ)`. -/
theorem measurable_skorokhodRootMaxSol_prod_Ici {α : Type*} [MeasurableSpace α]
    {a : α → ℝ → ℝ} {y₀ : α → ℝ} (ha_meas : Measurable (uncurry a))
    (ha_loc : ∀ x, LocallyIntegrableOn (a x) (Ici (0 : ℝ))) (hy₀ : Measurable y₀) :
    Measurable (fun p : α × Ici (0 : ℝ) ↦ skorokhodRootMaxSol (a p.1) (y₀ p.1) p.2) :=
  (measurable_skorokhodRootProfile_prod_Ici ha_meas ha_loc hy₀).pow_const 2

/-- Joint `AEMeasurable` regularity of `(x, t) ↦ ODE.skorokhodRootProfile (a x) (y₀ x) t` on
`μ.prod (volume.restrict (Ici 0))`, requiring only `AEMeasurable` joint coefficient `a`,
`AEMeasurable` initial data `y₀`, and `LocallyIntegrableOn (a x) (Ici 0)` for `μ`-a.e. `x`. -/
theorem aemeasurable_skorokhodRootProfile_prod {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : α → ℝ → ℝ} {y₀ : α → ℝ}
    (ha_meas : AEMeasurable (uncurry a) (μ.prod (volume.restrict (Ici (0 : ℝ)))))
    (ha_loc : ∀ᵐ x ∂μ, LocallyIntegrableOn (a x) (Ici (0 : ℝ)))
    (hy₀ : AEMeasurable y₀ μ) :
    AEMeasurable (fun p : α × ℝ ↦ skorokhodRootProfile (a p.1) (y₀ p.1) p.2)
      (μ.prod (volume.restrict (Ici (0 : ℝ)))) := by
  let aRep : α → ℝ → ℝ := curry (ha_meas.mk (uncurry a))
  have haRep_meas : Measurable (uncurry aRep) := by
    simpa [aRep, uncurry_curry] using ha_meas.measurable_mk
  let y0Rep : α → ℝ := hy₀.mk y₀
  have hae_x : ∀ᵐ x ∂μ,
      LocallyIntegrableOn (aRep x) (Ici (0 : ℝ)) ∧
        (a x =ᵐ[volume.restrict (Ici (0 : ℝ))] aRep x) ∧ y₀ x = y0Rep x := by
    filter_upwards [ha_loc, Measure.ae_ae_of_ae_prod ha_meas.ae_eq_mk, hy₀.ae_eq_mk]
      with x hloc haeq hy0eq
    exact ⟨locallyIntegrableOn_Ici_congr_ae hloc haeq, haeq, hy0eq⟩
  let ARep : α → ℝ → ℝ := fun x t ↦ skorokhodPrim (aRep x) (max t 0)
  have hARep_cont : ∀ᵐ x ∂μ, Continuous (ARep x) :=
    hae_x.mono fun _ h ↦ (continuousOn_skorokhodPrim h.1).comp_continuous
      (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hARep_ae : AEMeasurable (uncurry ARep) (μ.prod (volume.restrict (Ici (0 : ℝ)))) :=
    aemeasurable_caratheodory
      (fun t ↦ measurable_skorokhodPrim_at haRep_meas (max t 0)) hARep_cont
  let G : ℕ → α × ℝ → ℝ := fun n p ↦
    (Finset.range (n + 2)).sup' (range_succ_nonempty n)
      (fun k ↦ ARep p.1 ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * max p.2 0))
  have hG_aem : ∀ n, AEMeasurable (G n) (μ.prod (volume.restrict (Ici (0 : ℝ)))) := fun n ↦
    aemeasurable_finset_sup' (range_succ_nonempty n) fun k _ ↦
      aemeasurable_caratheodory
        (fun t ↦ measurable_skorokhodPrim_at haRep_meas
          (max ((k : ℝ) / ((n + 1 : ℕ) : ℝ) * max t 0) 0))
        (hARep_cont.mono fun _ hc ↦
          hc.comp (continuous_const.mul (continuous_id.max continuous_const)))
  have hS_aem : AEMeasurable
      (fun p : α × ℝ ↦ sSup (skorokhodPrim (aRep p.1) '' Icc 0 (max p.2 0)))
      (μ.prod (volume.restrict (Ici (0 : ℝ)))) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop hG_aem ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae_x.mono fun _ h ↦ h.1)]
      with p hloc
    refine (tendsto_finset_sup'_grid (le_max_right p.2 0)
      ((continuousOn_skorokhodPrim hloc).mono fun _ h ↦ h.1)).congr fun n ↦ ?_
    refine Finset.sup'_congr (range_succ_nonempty n) rfl fun k _ ↦ ?_
    have hnn : 0 ≤ (k : ℝ) / ((n + 1 : ℕ) : ℝ) * max p.2 0 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg (n + 1))) (le_max_right p.2 0)
    simp only [ARep, max_eq_left hnn]
  have hprof_aem : AEMeasurable
      (fun p : α × ℝ ↦ skorokhodRootProfile (aRep p.1) (y0Rep p.1) (max p.2 0))
      (μ.prod (volume.restrict (Ici (0 : ℝ)))) :=
    (((Real.continuous_sqrt.measurable.comp
      (hy₀.measurable_mk.comp measurable_fst)).aemeasurable).max hS_aem).sub hARep_ae
  refine hprof_aem.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae_x.mono fun _ h ↦ h.2),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)]
    with p ⟨haeq, hy0eq⟩ hp2
  rw [max_eq_left hp2, ← hy0eq]
  exact (skorokhodRootProfile_congr_ae haeq (y₀ p.1) hp2).symm

/-- Joint `AEMeasurable` regularity of `(x, t) ↦ ODE.skorokhodRootMaxSol (a x) (y₀ x) t` on
`μ.prod (volume.restrict (Ici 0))`. -/
theorem aemeasurable_skorokhodRootMaxSol_prod {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : α → ℝ → ℝ} {y₀ : α → ℝ}
    (ha_meas : AEMeasurable (uncurry a) (μ.prod (volume.restrict (Ici (0 : ℝ)))))
    (ha_loc : ∀ᵐ x ∂μ, LocallyIntegrableOn (a x) (Ici (0 : ℝ)))
    (hy₀ : AEMeasurable y₀ μ) :
    AEMeasurable (fun p : α × ℝ ↦ skorokhodRootMaxSol (a p.1) (y₀ p.1) p.2)
      (μ.prod (volume.restrict (Ici (0 : ℝ)))) :=
  (aemeasurable_skorokhodRootProfile_prod ha_meas ha_loc hy₀).pow_const 2

end ParametricMeasurability

/-! ### 7. Non-Vacuity, Extinction, and Peano Non-Uniqueness Witnesses -/

section Witnesses

/-- **Positive finite-time extinction witness**: for `a ≡ 1` and `y₀ = 1`, the unique Carathéodory
solution is `y*(t) = (max (1 - t) 0) ^ 2`, which is strictly positive on `[0, 1)` and vanishes
identically on `[1, ∞)`. -/
theorem skorokhodRootMaxSol_const_one_witness :
    IsSquareRootODESolution (fun _ ↦ (1 : ℝ)) 1 (skorokhodRootMaxSol (fun _ ↦ 1) 1) ∧
      (∀ t ≥ (0 : ℝ), skorokhodRootMaxSol (fun _ ↦ 1) 1 t = (max (1 - t) 0) ^ 2) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, 0 < skorokhodRootMaxSol (fun _ ↦ 1) 1 t) ∧
      (∀ t ≥ (1 : ℝ), skorokhodRootMaxSol (fun _ ↦ 1) 1 t = 0) := by
  have ha : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (0 : ℝ)) :=
    continuousOn_const.locallyIntegrableOn measurableSet_Ici
  have ha_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), (0 : ℝ) ≤ 1 :=
    Eventually.of_forall fun _ ↦ zero_le_one
  have hform : ∀ t ≥ (0 : ℝ), skorokhodRootMaxSol (fun _ ↦ 1) 1 t = (max (1 - t) 0) ^ 2 := by
    intro t ht
    rw [skorokhodRootMaxSol, skorokhodRootProfile_eq_posPart_of_ae_nonneg ha ha_nn 1 ht]
    simp
  refine ⟨isSquareRootODESolution_skorokhodRootMaxSol ha zero_le_one, hform, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [hform t ht.1, max_eq_left (by linarith [ht.2])]
    exact sq_pos_of_pos (by linarith [ht.2])
  · rw [hform t (zero_le_one.trans ht), max_eq_right (by linarith)]
    norm_num

/-- **Peano non-uniqueness witness**: for the negative coefficient `a ≡ -1` and `y₀ = 0`, both the
trivial function `y ≡ 0` and the quadratic branch `y(t) = t ^ 2` satisfy
`ODE.IsSquareRootODESolution (fun _ ↦ -1) 0`, so forward uniqueness fails without `a ≥ 0`.
Moreover, `ODE.skorokhodRootMaxSol (fun _ ↦ -1) 0 t = t ^ 2` for all `t ≥ 0`, selecting the
maximal branch. -/
theorem skorokhodRoot_peano_nonuniqueness_witness :
    IsSquareRootODESolution (fun _ ↦ (-1 : ℝ)) 0 (fun _ ↦ 0) ∧
      IsSquareRootODESolution (fun _ ↦ (-1 : ℝ)) 0 (fun t ↦ t ^ 2) ∧
      (0 : ℝ) ≠ (1 : ℝ) ^ 2 ∧
      (∀ t ≥ (0 : ℝ), skorokhodRootMaxSol (fun _ ↦ (-1 : ℝ)) 0 t = t ^ 2) := by
  have hzero_sol : IsSquareRootODESolution (fun _ ↦ (-1 : ℝ)) 0 (fun _ ↦ 0) :=
    ⟨le_rfl, fun _ _ ↦ le_rfl, rfl, fun _ _ ↦
      (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval,
      Eventually.of_forall fun _ ↦ by simp⟩
  have hsq_sol : IsSquareRootODESolution (fun _ ↦ (-1 : ℝ)) 0 (fun t ↦ t ^ 2) := by
    refine ⟨le_rfl, fun _ _ ↦ sq_nonneg _, by norm_num, fun _ _ ↦
      (contDiffOn_id.pow 2).absolutelyContinuousOnInterval, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    rw [hd.deriv, Real.sqrt_sq ht]
    ring
  have hmax : ∀ t ≥ (0 : ℝ), skorokhodRootMaxSol (fun _ ↦ (-1 : ℝ)) 0 t = t ^ 2 := by
    intro t ht
    have hsup : sSup ((fun τ : ℝ ↦ ∫ _ in (0 : ℝ)..τ, (-1 : ℝ)) '' Icc 0 t) = 0 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨0, 0, ⟨le_rfl, ht⟩, by simp⟩ ?_
        rintro _ ⟨τ, hτ, rfl⟩
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        linarith [hτ.1]
      · refine le_csSup ⟨0, ?_⟩ ⟨0, ⟨le_rfl, ht⟩, by simp⟩
        rintro _ ⟨τ, hτ, rfl⟩
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        linarith [hτ.1]
    rw [skorokhodRootMaxSol, skorokhodRootProfile, hsup, Real.sqrt_zero, max_self]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  exact ⟨hzero_sol, hsq_sol, by norm_num, hmax⟩

/-- **Negative witness for `ODE.IsSquareRootODESolution`**: the constant function `y ≡ 1` does not
satisfy `ODE.IsSquareRootODESolution (fun _ ↦ 1) 1`. -/
theorem not_isSquareRootODESolution_const_one_of_const_one :
    ¬ IsSquareRootODESolution (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 1) := by
  intro h
  have hne : (volume.restrict (Ici (0 : ℝ))) ≠ 0 := by
    intro h0
    have h1 : volume (Ici (0 : ℝ)) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrFun (congrArg DFunLike.coe h0) univ
    simp [Real.volume_Ici] at h1
  have : NeZero (volume.restrict (Ici (0 : ℝ))) := ⟨hne⟩
  obtain ⟨t, ht⟩ := h.ae_deriv.exists
  simp at ht

end Witnesses

end ODE
