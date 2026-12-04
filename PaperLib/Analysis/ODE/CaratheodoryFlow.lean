/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Carathéodory ODE Flows, Homeomorphism Regularity, and Compact-Domain Stability

This module develops the global flow homeomorphism `ODE.IsCaratheodoryLipschitzOn.flowHomeomorph`
for $L^1$-Lipschitz Carathéodory vector fields on Banach spaces, along with interval monotonicity,
uniform Lipschitz bounds, joint space-time continuity, quantitative weak-perturbation Grönwall
bounds, and compact-domain uniform convergence of both forward and inverse flows.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ODE

section IntervalMono

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E → E} {a b c : ℝ} {k : ℝ → ℝ}

/-- Right-endpoint interval restriction for `ODE.IsCaratheodoryLipschitzOn`: if `a ≤ c ≤ b` and
`f` is $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `k`, then `f` is also
$L^1$-Carathéodory-Lipschitz on `[a, c]` with the same weight `k`. -/
theorem IsCaratheodoryLipschitzOn.mono_right (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IsCaratheodoryLipschitzOn f a b k) : IsCaratheodoryLipschitzOn f a c k := by
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
  exact ⟨hac, hf.integrableOn_bound.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
    fun x ↦ (hf.aestronglyMeasurable x).mono_set hsub,
    hf.integrableOn_zero.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩

/-- Left-endpoint interval restriction for `ODE.IsCaratheodoryLipschitzOn`: if `a ≤ c ≤ b` and
`f` is $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `k`, then `f` is also
$L^1$-Carathéodory-Lipschitz on `[c, b]` with the same weight `k`. -/
theorem IsCaratheodoryLipschitzOn.mono_left (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IsCaratheodoryLipschitzOn f a b k) : IsCaratheodoryLipschitzOn f c b k := by
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
  exact ⟨hcb, hf.integrableOn_bound.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
    fun x ↦ (hf.aestronglyMeasurable x).mono_set hsub,
    hf.integrableOn_zero.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩

end IntervalMono

section FlowHomeomorph

private lemma integral_bound_mono_subinterval {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ} (hf : IsCaratheodoryLipschitzOn f a b k)
    {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    (∫ s in c..d, k s) ≤ ∫ s in a..b, k s := by
  refine intervalIntegral.integral_mono_interval hc.1 hcd hd.2 ?_ ?_
  · exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf.ae_nonneg
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hf.le).mpr hf.integrableOn_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}

private lemma forwardSol_lipschitzOn_Icc (hf : IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) (x₁ x₂ : E) :
    ‖hf.forwardSol x₁ t - hf.forwardSol x₂ t‖ ≤
      ‖x₁ - x₂‖ * Real.exp (∫ s in a..b, k s) := by
  have hbound := norm_sub_le_of_eq_add_intervalIntegral hf
    (hf.continuousOn_forwardSol x₁) (hf.continuousOn_forwardSol x₂)
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₂))
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₁ r hr)
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₂ r hr)
    t ht
  simp only [hf.forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Real.exp_le_exp]
  exact integral_bound_mono_subinterval hf (left_mem_Icc.mpr hf.le) ht ht.1

private lemma backwardSol_lipschitzOn_Icc (hf : IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) (y₁ y₂ : E) :
    ‖hf.backwardSol y₁ t - hf.backwardSol y₂ t‖ ≤
      ‖y₁ - y₂‖ * Real.exp (∫ s in a..b, k s) := by
  have hbound := norm_sub_le_of_eq_sub_intervalIntegral hf
    (hf.continuousOn_backwardSol y₁) (hf.continuousOn_backwardSol y₂)
    (hf.integrableOn_comp (hf.continuousOn_backwardSol y₂))
    (fun r hr ↦ by
      rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral y₁ r hr)
    (fun r hr ↦ by
      rw [hf.backwardSol_terminal]; exact hf.backwardSol_eq_sub_intervalIntegral y₂ r hr)
    t ht
  simp only [hf.backwardSol_terminal, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Real.exp_le_exp]
  exact integral_bound_mono_subinterval hf ht (right_mem_Icc.mpr hf.le) ht.2

private lemma backwardSol_forwardSol_eq (hf : IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    (IsCaratheodoryLipschitzOn.mono_right ht.1 ht.2 hf).backwardSol
      (hf.forwardSol x t) a = x := by
  have hft : IsCaratheodoryLipschitzOn f a t k :=
    IsCaratheodoryLipschitzOn.mono_right ht.1 ht.2 hf
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hint_at : IntervalIntegrable (fun s ↦ f s (hf.forwardSol x s)) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hf.integrableOn_comp (hf.continuousOn_forwardSol x)).mono_set hsub)
  have hsol : ∀ r ∈ Icc a t,
      hf.forwardSol x r = hf.forwardSol x t - ∫ s in r..t, f s (hf.forwardSol x s) := by
    intro r hr
    have har := intervalIntegral.integral_add_adjacent_intervals
      (hint_at.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht.1 ▸ hr)))
      (hint_at.mono_set (uIcc_subset_uIcc (uIcc_of_le ht.1 ▸ hr) right_mem_uIcc))
    rw [hf.forwardSol_eq_add_intervalIntegral x t ht,
      hf.forwardSol_eq_add_intervalIntegral x r (hsub hr), ← har]
    abel
  have heq := hft.eqOn_backwardSol_of_eq_sub_intervalIntegral
    ((hf.continuousOn_forwardSol x).mono hsub) hsol (left_mem_Icc.mpr ht.1)
  rw [← heq, hf.forwardSol_initial]

private lemma forwardSol_backwardSol_eq (hf : IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) (y : E) :
    hf.forwardSol
      ((IsCaratheodoryLipschitzOn.mono_right ht.1 ht.2 hf).backwardSol y a) t = y := by
  have hft : IsCaratheodoryLipschitzOn f a t k :=
    IsCaratheodoryLipschitzOn.mono_right ht.1 ht.2 hf
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  set x := hft.backwardSol y a
  have hint_at : IntervalIntegrable (fun s ↦ f s (hft.backwardSol y s)) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hft.integrableOn_comp (hft.continuousOn_backwardSol y))
  have hsol : ∀ r ∈ Icc a t,
      hft.backwardSol y r = x + ∫ s in a..r, f s (hft.backwardSol y s) := by
    intro r hr
    have har := intervalIntegral.integral_add_adjacent_intervals
      (hint_at.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le ht.1 ▸ hr)))
      (hint_at.mono_set (uIcc_subset_uIcc (uIcc_of_le ht.1 ▸ hr) right_mem_uIcc))
    have ha_eq : x = y - ∫ s in a..t, f s (hft.backwardSol y s) :=
      hft.backwardSol_eq_sub_intervalIntegral y a (left_mem_Icc.mpr ht.1)
    rw [hft.backwardSol_eq_sub_intervalIntegral y r hr, ha_eq, ← har]
    abel
  have heq_sub := hft.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hft.continuousOn_backwardSol y) hsol
  have heq_main : EqOn (hft.forwardSol x) (hf.forwardSol x) (Icc a t) := by
    intro r hr
    exact (hft.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hf.continuousOn_forwardSol x).mono hsub)
      (fun s hs ↦ hf.forwardSol_eq_add_intervalIntegral x s (hsub hs)) hr).symm
  have ht_mem : t ∈ Icc a t := right_mem_Icc.mpr ht.1
  rw [← heq_main ht_mem, ← heq_sub ht_mem, hft.backwardSol_terminal]

/-- Global flow homeomorphism `E ≃ₜ E` generated by an $L^1$-Carathéodory-Lipschitz vector field
`f` on `[a, b]`, extended constantly outside `[a, b]` via `Set.projIcc a b hf.le t`.
For `t ∈ [a, b]`, the forward map sends `x` to `hf.forwardSol x t` and the inverse map sends `y`
to `(hf.mono_right ht.1 ht.2).backwardSol y a`. -/
noncomputable def IsCaratheodoryLipschitzOn.flowHomeomorph
    (hf : IsCaratheodoryLipschitzOn f a b k) (t : ℝ) : E ≃ₜ E where
  toFun x := hf.forwardSol x (Set.projIcc a b hf.le t : ℝ)
  invFun y :=
    let τ := Set.projIcc a b hf.le t
    (IsCaratheodoryLipschitzOn.mono_right τ.2.1 τ.2.2 hf).backwardSol y a
  left_inv x := backwardSol_forwardSol_eq hf (Set.projIcc a b hf.le t).2 x
  right_inv y := forwardSol_backwardSol_eq hf (Set.projIcc a b hf.le t).2 y
  continuous_toFun := by
    refine (LipschitzWith.of_dist_le' (K := Real.exp (∫ s in a..b, k s)) fun x₁ x₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, mul_comm]
    exact forwardSol_lipschitzOn_Icc hf (Set.projIcc a b hf.le t).2 x₁ x₂
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le' (K := Real.exp (∫ s in a..b, k s)) fun y₁ y₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, mul_comm]
    set τ := Set.projIcc a b hf.le t
    have hft : IsCaratheodoryLipschitzOn f a (τ : ℝ) k :=
      IsCaratheodoryLipschitzOn.mono_right τ.2.1 τ.2.2 hf
    refine (backwardSol_lipschitzOn_Icc hft (left_mem_Icc.mpr τ.2.1) y₁ y₂).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.exp_le_exp]
    exact integral_bound_mono_subinterval hf (left_mem_Icc.mpr hf.le) τ.2 τ.2.1

/-- Evaluation of `hf.flowHomeomorph t` for `t ∈ [a, b]`. -/
@[simp, grind =]
theorem IsCaratheodoryLipschitzOn.flowHomeomorph_apply (hf : IsCaratheodoryLipschitzOn f a b k)
    {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
    hf.flowHomeomorph t x = hf.forwardSol x t := by
  have hcoe : hf.flowHomeomorph t x = hf.forwardSol x (Set.projIcc a b hf.le t : ℝ) := rfl
  rw [hcoe, Set.projIcc_of_mem hf.le ht]

/-- At the initial time `a`, `hf.flowHomeomorph a` is the identity homeomorphism on `E`. -/
@[simp]
theorem IsCaratheodoryLipschitzOn.flowHomeomorph_self_left (hf : IsCaratheodoryLipschitzOn f a b k)
    :
    hf.flowHomeomorph a = Homeomorph.refl E := by
  ext x
  rw [hf.flowHomeomorph_apply (left_mem_Icc.mpr hf.le) x, hf.forwardSol_initial]
  rfl

/-- Forward integral equation satisfied by `hf.flowHomeomorph` on `[a, b]`. -/
theorem IsCaratheodoryLipschitzOn.flowHomeomorph_eq_add_intervalIntegral
    (hf : IsCaratheodoryLipschitzOn f a b k) :
    ∀ t ∈ Icc a b, ∀ x,
      hf.flowHomeomorph t x = x + ∫ s in a..t, f s (hf.flowHomeomorph s x) := by
  intro t ht x
  rw [hf.flowHomeomorph_apply ht x, hf.forwardSol_eq_add_intervalIntegral x t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [hf.flowHomeomorph_apply (Icc_subset_Icc_right ht.2 hs) x]

/-- Integral representation for `(hf.flowHomeomorph t).symm` on `[a, b]`. -/
theorem IsCaratheodoryLipschitzOn.flowHomeomorph_symm_eq_sub_intervalIntegral
    (hf : IsCaratheodoryLipschitzOn f a b k) :
    ∀ t ∈ Icc a b, ∀ y,
      (hf.flowHomeomorph t).symm y =
        y - ∫ s in a..t, f s (hf.flowHomeomorph s ((hf.flowHomeomorph t).symm y)) := by
  intro t ht y
  set x := (hf.flowHomeomorph t).symm y
  have hy : y = hf.flowHomeomorph t x := ((hf.flowHomeomorph t).apply_symm_apply y).symm
  rw [hy, hf.flowHomeomorph_eq_add_intervalIntegral t ht x]
  abel

/-- Uniform Lipschitz bound for `hf.flowHomeomorph t` across all `t : ℝ`. -/
theorem IsCaratheodoryLipschitzOn.lipschitzWith_flowHomeomorph
    (hf : IsCaratheodoryLipschitzOn f a b k) (t : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp (∫ s in a..b, k s))) (hf.flowHomeomorph t) := by
  refine LipschitzWith.of_dist_le' fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  exact forwardSol_lipschitzOn_Icc hf (Set.projIcc a b hf.le t).2 x₁ x₂

/-- Uniform Lipschitz bound for `(hf.flowHomeomorph t).symm` across all `t : ℝ`. -/
theorem IsCaratheodoryLipschitzOn.lipschitzWith_flowHomeomorph_symm
    (hf : IsCaratheodoryLipschitzOn f a b k) (t : ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp (∫ s in a..b, k s))) (hf.flowHomeomorph t).symm := by
  refine LipschitzWith.of_dist_le' fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, mul_comm]
  set τ := Set.projIcc a b hf.le t
  have hft : IsCaratheodoryLipschitzOn f a (τ : ℝ) k :=
    IsCaratheodoryLipschitzOn.mono_right τ.2.1 τ.2.2 hf
  refine (backwardSol_lipschitzOn_Icc hft (left_mem_Icc.mpr τ.2.1) y₁ y₂).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (y₁ - y₂))
  rw [Real.exp_le_exp]
  exact integral_bound_mono_subinterval hf (left_mem_Icc.mpr hf.le) τ.2 τ.2.1

/-- Joint space-time continuity of `(t, x) ↦ hf.flowHomeomorph t x` on `ℝ × E`. -/
theorem IsCaratheodoryLipschitzOn.continuous_flowHomeomorph
    (hf : IsCaratheodoryLipschitzOn f a b k) :
    Continuous (fun p : ℝ × E ↦ hf.flowHomeomorph p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  set K : ℝ≥0 := Real.toNNReal (Real.exp (∫ s in a..b, k s))
  let g : ℝ × E → ℝ := fun p ↦
    ‖hf.forwardSol x₀ (Set.projIcc a b hf.le p.1 : ℝ) -
      hf.forwardSol x₀ (Set.projIcc a b hf.le t₀ : ℝ)‖ + (K : ℝ) * ‖p.2 - x₀‖
  have hproj : Continuous (fun p : ℝ × E ↦ (Set.projIcc a b hf.le p.1 : ℝ)) :=
    continuous_subtype_val.comp ((continuous_projIcc (h := hf.le)).comp continuous_fst)
  have hfwd : Continuous (fun p : ℝ × E ↦ hf.forwardSol x₀ (Set.projIcc a b hf.le p.1 : ℝ)) :=
    (hf.continuousOn_forwardSol x₀).comp_continuous hproj fun p ↦ (Set.projIcc a b hf.le p.1).2
  have hcont_g : Continuous g :=
    (hfwd.sub continuous_const).norm.add
      (continuous_const.mul ((continuous_snd.sub continuous_const).norm))
  refine squeeze_zero (g := g) (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) ?_
  · calc ‖hf.flowHomeomorph p.1 p.2 - hf.flowHomeomorph t₀ x₀‖
      _ = ‖(hf.flowHomeomorph p.1 p.2 - hf.flowHomeomorph p.1 x₀) +
          (hf.flowHomeomorph p.1 x₀ - hf.flowHomeomorph t₀ x₀)‖ := by abel_nf
      _ ≤ ‖hf.flowHomeomorph p.1 p.2 - hf.flowHomeomorph p.1 x₀‖ +
          ‖hf.flowHomeomorph p.1 x₀ - hf.flowHomeomorph t₀ x₀‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * ‖p.2 - x₀‖ +
          ‖hf.forwardSol x₀ (Set.projIcc a b hf.le p.1 : ℝ) -
            hf.forwardSol x₀ (Set.projIcc a b hf.le t₀ : ℝ)‖ := by
          gcongr
          · rw [← dist_eq_norm, ← dist_eq_norm]
            exact (hf.lipschitzWith_flowHomeomorph p.1).dist_le_mul p.2 x₀
          · exact le_rfl
      _ = g p := add_comm _ _
  · exact (hcont_g.continuousAt (x := (t₀, x₀))).tendsto.trans_eq (by simp [g])

/-- Joint space-time continuity of `(t, y) ↦ (hf.flowHomeomorph t).symm y` on `ℝ × E`. -/
theorem IsCaratheodoryLipschitzOn.continuous_flowHomeomorph_symm
    (hf : IsCaratheodoryLipschitzOn f a b k) :
    Continuous (fun p : ℝ × E ↦ (hf.flowHomeomorph p.1).symm p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  set K : ℝ≥0 := Real.toNNReal (Real.exp (∫ s in a..b, k s))
  let x₀ := (hf.flowHomeomorph t₀).symm y₀
  let g : ℝ × E → ℝ := fun p ↦
    (K : ℝ) * (‖p.2 - y₀‖ + ‖hf.flowHomeomorph t₀ x₀ - hf.flowHomeomorph p.1 x₀‖)
  have hflow : Continuous (fun p : ℝ × E ↦ hf.flowHomeomorph p.1 x₀) :=
    hf.continuous_flowHomeomorph.comp (continuous_fst.prodMk continuous_const)
  have hcont_g : Continuous g := continuous_const.mul
    ((continuous_snd.sub continuous_const).norm.add (continuous_const.sub hflow).norm)
  refine squeeze_zero (g := g) (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) ?_
  · have hx₀ : (hf.flowHomeomorph p.1).symm (hf.flowHomeomorph p.1 x₀) = x₀ :=
      (hf.flowHomeomorph p.1).symm_apply_apply x₀
    have hy₀ : hf.flowHomeomorph t₀ x₀ = y₀ := (hf.flowHomeomorph t₀).apply_symm_apply y₀
    calc ‖(hf.flowHomeomorph p.1).symm p.2 - (hf.flowHomeomorph t₀).symm y₀‖
      _ = ‖(hf.flowHomeomorph p.1).symm p.2 -
          (hf.flowHomeomorph p.1).symm (hf.flowHomeomorph p.1 x₀)‖ := by rw [hx₀]
      _ ≤ (K : ℝ) * ‖p.2 - hf.flowHomeomorph p.1 x₀‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact (hf.lipschitzWith_flowHomeomorph_symm p.1).dist_le_mul p.2 _
      _ ≤ (K : ℝ) * (‖p.2 - y₀‖ + ‖hf.flowHomeomorph t₀ x₀ - hf.flowHomeomorph p.1 x₀‖) := by
          gcongr
          calc ‖p.2 - hf.flowHomeomorph p.1 x₀‖
            _ = ‖(p.2 - y₀) + (hf.flowHomeomorph t₀ x₀ - hf.flowHomeomorph p.1 x₀)‖ := by
                rw [hy₀]; abel_nf
            _ ≤ ‖p.2 - y₀‖ + ‖hf.flowHomeomorph t₀ x₀ - hf.flowHomeomorph p.1 x₀‖ :=
                norm_add_le _ _
  · exact (hcont_g.continuousAt (x := (t₀, y₀))).tendsto.trans_eq (by simp [g])

end FlowHomeomorph

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integrableOn_mul_continuousOn_Icc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Quantitative weak-perturbation Grönwall bound for Carathéodory flows.**
If `f₁` and `f₂` are $L^1$-Carathéodory-Lipschitz on `[a, b]` with weights `k₁` and `k₂`, and
along the trajectory `s ↦ hf₂.flowHomeomorph s x` the integrated residual satisfies
`‖∫ s in a..r, (f₁ s (hf₂.flowHomeomorph s x) - f₂ s (hf₂.flowHomeomorph s x))‖ ≤ δ` for all
`r ∈ [a, b]`, then for all `t ∈ [a, b]`,
`‖hf₁.flowHomeomorph t x - hf₂.flowHomeomorph t x‖ ≤ δ * Real.exp (∫ s in a..b, k₁ s)`. -/
theorem norm_flowHomeomorph_sub_le_of_bound {f₁ f₂ : ℝ → E → E} {a b : ℝ} {k₁ k₂ : ℝ → ℝ}
    (hf₁ : IsCaratheodoryLipschitzOn f₁ a b k₁) (hf₂ : IsCaratheodoryLipschitzOn f₂ a b k₂)
    (x : E) (δ : ℝ)
    (hbound : ∀ r ∈ Icc a b,
      ‖∫ s in a..r, (f₁ s (hf₂.flowHomeomorph s x) - f₂ s (hf₂.flowHomeomorph s x))‖ ≤ δ) :
    ∀ t ∈ Icc a b,
      ‖hf₁.flowHomeomorph t x - hf₂.flowHomeomorph t x‖ ≤
        δ * Real.exp (∫ s in a..b, k₁ s) := by
  have hx₁ : ContinuousOn (fun r ↦ hf₁.flowHomeomorph r x) (Icc a b) :=
    (hf₁.continuous_flowHomeomorph.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hx₂ : ContinuousOn (fun r ↦ hf₂.flowHomeomorph r x) (Icc a b) :=
    (hf₂.continuous_flowHomeomorph.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hf₁x₁ : IntegrableOn (fun s ↦ f₁ s (hf₁.flowHomeomorph s x)) (Icc a b) :=
    hf₁.integrableOn_comp hx₁
  have hf₁x₂ : IntegrableOn (fun s ↦ f₁ s (hf₂.flowHomeomorph s x)) (Icc a b) :=
    hf₁.integrableOn_comp hx₂
  have hf₂x₂ : IntegrableOn (fun s ↦ f₂ s (hf₂.flowHomeomorph s x)) (Icc a b) :=
    hf₂.integrableOn_comp hx₂
  have hu_cont : ContinuousOn (fun r ↦ ‖hf₁.flowHomeomorph r x - hf₂.flowHomeomorph r x‖)
      (Icc a b) := (hx₁.sub hx₂).norm
  have hku_int : IntegrableOn
      (fun s ↦ k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc hf₁.integrableOn_bound hu_cont
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hf₁.le
  have hgr : ∀ r ∈ Icc a b,
      ‖hf₁.flowHomeomorph r x - hf₂.flowHomeomorph r x‖ ≤
        δ + ∫ s in a..r, k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖ := by
    intro r hr
    have h1_i : IntervalIntegrable (fun s ↦ f₁ s (hf₁.flowHomeomorph s x)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf₁x₁.mono_set (Icc_subset_Icc_right hr.2))
    have h12_i : IntervalIntegrable (fun s ↦ f₁ s (hf₂.flowHomeomorph s x)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf₁x₂.mono_set (Icc_subset_Icc_right hr.2))
    have h2_i : IntervalIntegrable (fun s ↦ f₂ s (hf₂.flowHomeomorph s x)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf₂x₂.mono_set (Icc_subset_Icc_right hr.2))
    have hku_i : IntervalIntegrable
        (fun s ↦ k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hku_int.mono_set (Icc_subset_Icc_right hr.2))
    have hdiff_eq : hf₁.flowHomeomorph r x - hf₂.flowHomeomorph r x =
        (∫ s in a..r, (f₁ s (hf₁.flowHomeomorph s x) - f₁ s (hf₂.flowHomeomorph s x))) +
        ∫ s in a..r, (f₁ s (hf₂.flowHomeomorph s x) - f₂ s (hf₂.flowHomeomorph s x)) := by
      rw [hf₁.flowHomeomorph_eq_add_intervalIntegral r hr x,
        hf₂.flowHomeomorph_eq_add_intervalIntegral r hr x,
        intervalIntegral.integral_sub h1_i h12_i, intervalIntegral.integral_sub h12_i h2_i]
      abel
    have hpt : ∀ᵐ s, s ∈ Ioc a r →
        ‖f₁ s (hf₁.flowHomeomorph s x) - f₁ s (hf₂.flowHomeomorph s x)‖ ≤
          k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₁.ae_lipschitz] with s hslip hsr
      exact hslip ⟨hsr.1.le, hsr.2.trans hr.2⟩ _ _
    have hlip_int :
        ‖∫ s in a..r, (f₁ s (hf₁.flowHomeomorph s x) - f₁ s (hf₂.flowHomeomorph s x))‖ ≤
          ∫ s in a..r, k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖ :=
      intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hku_i
    calc ‖hf₁.flowHomeomorph r x - hf₂.flowHomeomorph r x‖
      _ ≤ ‖∫ s in a..r, (f₁ s (hf₁.flowHomeomorph s x) - f₁ s (hf₂.flowHomeomorph s x))‖ +
          ‖∫ s in a..r, (f₁ s (hf₂.flowHomeomorph s x) - f₂ s (hf₂.flowHomeomorph s x))‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ (∫ s in a..r, k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖) + δ :=
          add_le_add hlip_int (hbound r hr)
      _ = δ + ∫ s in a..r, k₁ s * ‖hf₁.flowHomeomorph s x - hf₂.flowHomeomorph s x‖ :=
          add_comm _ _
  have hgronwall := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hf₁.integrableOn_bound
    hf₁.ae_nonneg hgr
  intro t ht
  have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans (hbound a ha)
  refine (hgronwall t ht).trans (mul_le_mul_of_nonneg_left ?_ hδ_nn)
  rw [Real.exp_le_exp]
  exact integral_bound_mono_subinterval hf₁ ha ht ht.1

private lemma equicontinuousOn_tendstoUniformlyOn {ι X α : Type*}
    [TopologicalSpace X] [UniformSpace α] {F : ι → X → α} {S : Set X}
    (hF : EquicontinuousOn F S) (hS : IsCompact S) {l : Filter ι} {g : X → α}
    (hg : ∀ x ∈ S, Tendsto (fun i ↦ F i x) l (𝓝 (g x))) :
    TendstoUniformlyOn F g l S := by
  have h := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {S}) (by simpa using hS)
    (by simpa using hF) l g).2 <| by
      rw [sUnion_singleton]
      exact tendsto_pi_nhds.2 fun x ↦ hg x x.2
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h S rfl

/-- **Compact-domain uniform convergence of Carathéodory flows.**
Let `f_n` and `f` be $L^1$-Carathéodory-Lipschitz on `[a, b]` with weights `k_n` and `k` such that
`∫ s in a..b, k_n n s ≤ L` for all `n`. If the integrated residual along the limit flow
`R_n(t, x) := ‖∫ s in a..t, (f_n n s (hf.flowHomeomorph s x) - f s (hf.flowHomeomorph s x))‖`
converges pointwise to `0` on `[a, b] × K` for a compact set `K ⊆ E` and is equicontinuous on
`[a, b] × K`, then `(hf_n n).flowHomeomorph` converges uniformly to `hf.flowHomeomorph` on
`[a, b] × K`. -/
theorem tendstoUniformlyOn_flowHomeomorph {f_n : ℕ → ℝ → E → E} {f : ℝ → E → E}
    {a b L : ℝ} {k_n : ℕ → ℝ → ℝ} {k : ℝ → ℝ}
    (hf_n : ∀ n, IsCaratheodoryLipschitzOn (f_n n) a b (k_n n))
    (hf : IsCaratheodoryLipschitzOn f a b k)
    (hL : ∀ n, ∫ s in a..b, k_n n s ≤ L)
    {K : Set E} (hK : IsCompact K)
    (hpt : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Tendsto (fun n ↦ ‖∫ s in a..t,
        (f_n n s (hf.flowHomeomorph s x) - f s (hf.flowHomeomorph s x))‖) atTop (𝓝 0))
    (hequi : EquicontinuousOn
      (fun n (p : ℝ × E) ↦ ‖∫ s in a..p.1,
        (f_n n s (hf.flowHomeomorph s p.2) - f s (hf.flowHomeomorph s p.2))‖)
      (Icc a b ×ˢ K)) :
    TendstoUniformlyOn
      (fun n (p : ℝ × E) ↦ (hf_n n).flowHomeomorph p.1 p.2)
      (fun p : ℝ × E ↦ hf.flowHomeomorph p.1 p.2)
      atTop (Icc a b ×ˢ K) := by
  let R : ℕ → ℝ × E → ℝ := fun n p ↦
    ‖∫ s in a..p.1, (f_n n s (hf.flowHomeomorph s p.2) - f s (hf.flowHomeomorph s p.2))‖
  have hS : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
  have hR_unif : TendstoUniformlyOn R (fun _ ↦ (0 : ℝ)) atTop (Icc a b ×ˢ K) :=
    equicontinuousOn_tendstoUniformlyOn hequi hS fun p hp ↦ hpt p.1 hp.1 p.2 hp.2
  rw [Metric.tendstoUniformlyOn_iff] at hR_unif ⊢
  intro ε hε
  have hC_pos : 0 < Real.exp L := Real.exp_pos L
  have h2C_pos : 0 < 2 * Real.exp L := by positivity
  filter_upwards [hR_unif (ε / (2 * Real.exp L)) (div_pos hε h2C_pos)] with n hn p hp
  have hR_le : ∀ r ∈ Icc a b,
      ‖∫ s in a..r, (f_n n s (hf.flowHomeomorph s p.2) - f s (hf.flowHomeomorph s p.2))‖ ≤
        ε / (2 * Real.exp L) := by
    intro r hr
    have hdist := hn (r, p.2) ⟨hr, hp.2⟩
    simpa only [R, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] using
      hdist.le
  have hflow_le := norm_flowHomeomorph_sub_le_of_bound (hf_n n) hf p.2 (ε / (2 * Real.exp L))
    hR_le p.1 hp.1
  rw [dist_comm, dist_eq_norm]
  calc ‖(hf_n n).flowHomeomorph p.1 p.2 - hf.flowHomeomorph p.1 p.2‖
    _ ≤ (ε / (2 * Real.exp L)) * Real.exp (∫ s in a..b, k_n n s) := hflow_le
    _ ≤ (ε / (2 * Real.exp L)) * Real.exp L := by
        gcongr
        exact hL n
    _ = ε / 2 := by field_simp [hC_pos.ne']
    _ < ε := half_lt_self hε

/-- **Compact-domain uniform convergence of inverse Carathéodory flows.**
Under the hypotheses of `ODE.tendstoUniformlyOn_flowHomeomorph`, if `K' ⊆ E` is compact and
`K := (fun p : ℝ × E ↦ (hf.flowHomeomorph p.1).symm p.2) '' (Icc a b ×ˢ K')` satisfies the
pointwise convergence and equicontinuity hypotheses on `Icc a b ×ˢ K`, then the inverse flows
`((hf_n n).flowHomeomorph p.1).symm p.2` converge uniformly to `(hf.flowHomeomorph p.1).symm p.2`
on `Icc a b ×ˢ K'`. -/
theorem tendstoUniformlyOn_flowHomeomorph_symm {f_n : ℕ → ℝ → E → E} {f : ℝ → E → E}
    {a b L : ℝ} {k_n : ℕ → ℝ → ℝ} {k : ℝ → ℝ}
    (hf_n : ∀ n, IsCaratheodoryLipschitzOn (f_n n) a b (k_n n))
    (hf : IsCaratheodoryLipschitzOn f a b k)
    (hL : ∀ n, ∫ s in a..b, k_n n s ≤ L)
    {K' : Set E} (hK' : IsCompact K')
    (hpt : ∀ t ∈ Icc a b,
      ∀ x ∈ (fun p : ℝ × E ↦ (hf.flowHomeomorph p.1).symm p.2) '' (Icc a b ×ˢ K'),
      Tendsto (fun n ↦ ‖∫ s in a..t,
        (f_n n s (hf.flowHomeomorph s x) - f s (hf.flowHomeomorph s x))‖) atTop (𝓝 0))
    (hequi : EquicontinuousOn
      (fun n (p : ℝ × E) ↦ ‖∫ s in a..p.1,
        (f_n n s (hf.flowHomeomorph s p.2) - f s (hf.flowHomeomorph s p.2))‖)
      (Icc a b ×ˢ
        ((fun p : ℝ × E ↦ (hf.flowHomeomorph p.1).symm p.2) '' (Icc a b ×ˢ K')))) :
    TendstoUniformlyOn
      (fun n (p : ℝ × E) ↦ ((hf_n n).flowHomeomorph p.1).symm p.2)
      (fun p : ℝ × E ↦ (hf.flowHomeomorph p.1).symm p.2)
      atTop (Icc a b ×ˢ K') := by
  let ψ : ℝ × E → E := fun p ↦ (hf.flowHomeomorph p.1).symm p.2
  let K : Set E := ψ '' (Icc a b ×ˢ K')
  have hK : IsCompact K :=
    (isCompact_Icc.prod hK').image_of_continuousOn hf.continuous_flowHomeomorph_symm.continuousOn
  have hfwd := tendstoUniformlyOn_flowHomeomorph hf_n hf hL hK hpt hequi
  rw [Metric.tendstoUniformlyOn_iff] at hfwd ⊢
  intro ε hε
  have hC_pos : 0 < Real.exp L := Real.exp_pos L
  filter_upwards [hfwd (ε / Real.exp L) (div_pos hε hC_pos)] with n hn p hp
  let x : E := ψ p
  have hxK : x ∈ K := ⟨p, hp, rfl⟩
  have hdist_fwd :
      dist (hf.flowHomeomorph p.1 x) ((hf_n n).flowHomeomorph p.1 x) < ε / Real.exp L :=
    hn (p.1, x) ⟨hp.1, hxK⟩
  have hinv_id :
      ((hf_n n).flowHomeomorph p.1).symm ((hf_n n).flowHomeomorph p.1 x) = x :=
    ((hf_n n).flowHomeomorph p.1).symm_apply_apply x
  have hfwd_id : hf.flowHomeomorph p.1 x = p.2 :=
    (hf.flowHomeomorph p.1).apply_symm_apply p.2
  have hK_lip : (Real.toNNReal (Real.exp (∫ s in a..b, k_n n s)) : ℝ) ≤ Real.exp L := by
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.exp_le_exp]
    exact hL n
  rw [dist_comm]
  calc dist (((hf_n n).flowHomeomorph p.1).symm p.2) ((hf.flowHomeomorph p.1).symm p.2)
    _ = dist (((hf_n n).flowHomeomorph p.1).symm p.2)
          (((hf_n n).flowHomeomorph p.1).symm ((hf_n n).flowHomeomorph p.1 x)) := by
        rw [hinv_id]
    _ ≤ (Real.toNNReal (Real.exp (∫ s in a..b, k_n n s)) : ℝ) *
          dist p.2 ((hf_n n).flowHomeomorph p.1 x) :=
        ((hf_n n).lipschitzWith_flowHomeomorph_symm p.1).dist_le_mul p.2 _
    _ ≤ Real.exp L * dist p.2 ((hf_n n).flowHomeomorph p.1 x) :=
        mul_le_mul_of_nonneg_right hK_lip dist_nonneg
    _ < Real.exp L * (ε / Real.exp L) := by
        rw [← hfwd_id]
        exact mul_lt_mul_of_pos_left hdist_fwd hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end Stability

end ODE
