module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Schrodinger

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Two-Space Volterra Equations and Backward Grönwall Inequalities

This module develops general Banach-space integral equation infrastructure building on
`norm_le_exp_of_volterra_ineq`:

1. **Continuity and integrability of two-space Volterra operators**:
   `continuousOn_uncurry_of_stronglyContinuous_bdd`, `continuousOn_comp_lipschitz`,
   `continuousOn_twoSpace_volterraIntegral`, `intervalIntegrable_twoSpace_volterra`.
2. **Backward linear Volterra Grönwall inequality**:
   `norm_le_exp_of_backward_volterra_ineq`.
3. **Global two-space nonlinear Volterra well-posedness and stability**:
   `exists_unique_nonlinear_volterra`, `norm_nonlinear_volterra_sub_le`,
   `exists_unique_backward_volterra`, `norm_backward_volterra_sub_le` (covering forward and
   backward Duhamel equations whose kernel operator family `S t : Y →L[ℝ] X` maps forcing space `Y`
   into solution space `X`).

## Main declarations

* `PeriodicBox.continuousOn_uncurry_of_stronglyContinuous_bdd`
* `PeriodicBox.continuousOn_comp_lipschitz`
* `PeriodicBox.continuousOn_twoSpace_volterraIntegral`
* `PeriodicBox.intervalIntegrable_twoSpace_volterra`
* `PeriodicBox.norm_le_exp_of_backward_volterra_ineq`
* `PeriodicBox.exists_unique_nonlinear_volterra`
* `PeriodicBox.norm_nonlinear_volterra_sub_le`
* `PeriodicBox.exists_unique_backward_volterra`
* `PeriodicBox.norm_backward_volterra_sub_le`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PeriodicBox

section BackwardGronwall

private lemma sub_mem_Icc_of_mem {a b r : ℝ} (hr : r ∈ Icc 0 (b - a)) : b - r ∈ Icc a b :=
  ⟨by linarith [hr.2], by linarith [hr.1]⟩

private lemma continuousOn_comp_sub_left {E : Type*} [TopologicalSpace E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun r ↦ f (b - r)) (Icc 0 (b - a)) :=
  hf.comp (continuous_const.sub continuous_id).continuousOn fun _ hr ↦ sub_mem_Icc_of_mem hr

/-- **Backward linear Volterra Grönwall inequality**: if `u : ℝ → ℝ` is continuous on `[t₀, T]`
and satisfies `u t ≤ A + M * ∫ τ in t..T, u τ` for all `t ∈ [t₀, T]` with `0 ≤ M`,
then `u t ≤ A * Real.exp (M * (T - t))` for all `t ∈ [t₀, T]`. -/
theorem norm_le_exp_of_backward_volterra_ineq {t₀ T M A : ℝ} (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc t₀ T))
    (hineq : ∀ t ∈ Icc t₀ T, u t ≤ A + M * ∫ τ in t..T, u τ)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    u t ≤ A * Real.exp (M * (T - t)) := by
  let w : ℝ → ℝ := fun r ↦ u (T - r)
  have hw_cont : ContinuousOn w (Icc 0 (T - t₀)) := continuousOn_comp_sub_left hu
  have hw_ineq : ∀ r ∈ Icc 0 (T - t₀), w r ≤ A + M * ∫ σ in (0 : ℝ)..r, w σ := fun r hr ↦ by
    have htr : T - r ∈ Icc t₀ T := sub_mem_Icc_of_mem hr
    have hch : (∫ σ in (0 : ℝ)..r, u (T - σ)) = ∫ τ in (T - r)..T, u τ := by
      simpa only [sub_zero] using
        intervalIntegral.integral_comp_sub_left (f := u) (a := (0 : ℝ)) (b := r) T
    change u (T - r) ≤ A + M * ∫ σ in (0 : ℝ)..r, u (T - σ)
    rw [hch]
    exact hineq (T - r) htr
  have hres := norm_le_exp_of_volterra_ineq hM hw_cont hw_ineq
    ⟨sub_nonneg.2 ht.2, sub_le_sub_left ht.1 T⟩
  simpa only [w, sub_sub_cancel] using hres

end BackwardGronwall

section TwoSpaceContinuity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

private lemma backward_lip_neg {t₀ T L_B : ℝ} {B : ℝ → X → Y}
    (hl : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂, ‖B t x₁ - B t x₂‖ ≤ L_B * ‖x₁ - x₂‖) :
    ∀ r ∈ Icc 0 (T - t₀), ∀ x₁ x₂, ‖-B (T - r) x₁ - -B (T - r) x₂‖ ≤ L_B * ‖x₁ - x₂‖ :=
  fun _ hr x₁ x₂ ↦ by
    rw [show -B (T - _) x₁ - -B (T - _) x₂ = -(B (T - _) x₁ - B (T - _) x₂) by abel, norm_neg]
    exact hl _ (sub_mem_Icc_of_mem hr) x₁ x₂

/-- Continuity on `[a, b]` of `t ↦ B t (w t)` when `B` is continuous in `t`, uniformly Lipschitz
in `x`, and `w` is continuous on `[a, b]`. -/
theorem continuousOn_comp_lipschitz {a b L_B : ℝ}
    {B : ℝ → X → Y} (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Icc a b))
    (hB_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂, ‖B t x₁ - B t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    {w : ℝ → X} (hw : ContinuousOn w (Icc a b)) :
    ContinuousOn (fun t ↦ B t (w t)) (Icc a b) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hL1 : 0 < max L_B 0 + 1 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hB_cont (w t₀) t₀ ht₀) (ε / 2)
    (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hw t₀ ht₀)
    (ε / (2 * (max L_B 0 + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have ha : ‖B t (w t) - B t (w t₀)‖ < ε / 2 := by
    have hw_lt : ‖w t - w t₀‖ < ε / (2 * (max L_B 0 + 1)) := by
      rw [← dist_eq_norm]; exact h2 ht (hdist.trans_le (min_le_right _ _))
    calc
      ‖B t (w t) - B t (w t₀)‖ ≤ L_B * ‖w t - w t₀‖ := hB_lip t ht _ _
      _ ≤ (max L_B 0 + 1) * ‖w t - w t₀‖ := by gcongr; exact (le_max_left L_B 0).trans (by linarith)
      _ < (max L_B 0 + 1) * (ε / (2 * (max L_B 0 + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hL1.ne']
  have hb : ‖B t (w t₀) - B t₀ (w t₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact h1 ht (hdist.trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  calc
    ‖B t (w t) - B t₀ (w t₀)‖ = ‖(B t (w t) - B t (w t₀)) + (B t (w t₀) - B t₀ (w t₀))‖ := by
      abel_nf
    _ ≤ ‖B t (w t) - B t (w t₀)‖ + ‖B t (w t₀) - B t₀ (w t₀)‖ := norm_add_le _ _
    _ < ε := by linarith

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- Joint continuity on `[a, b] × Y` of `(t, y) ↦ S t y` for a strongly continuous operator family
uniformly bounded by `K_S` on `[a, b]`. -/
theorem continuousOn_uncurry_of_stronglyContinuous_bdd {a b K_S : ℝ}
    {S : ℝ → Y →L[ℝ] X} (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc a b))
    (hS_norm : ∀ t ∈ Icc a b, ∀ y, ‖S t y‖ ≤ K_S * ‖y‖) :
    ContinuousOn (fun p : ℝ × Y ↦ S p.1 p.2) (Icc a b ×ˢ univ) := by
  intro ⟨t₀, y₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK1 : 0 < max K_S 0 + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousWithinAt_iff.1 (hS_cont y₀ t₀ hp₀.1)
    (ε / 2) (half_pos hε)
  let δ₂ : ℝ := ε / (2 * (max K_S 0 + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun ⟨t, y⟩ hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : ‖S t y - S t y₀‖ < ε / 2 := by
    rw [← map_sub]
    have hy : ‖y - y₀‖ < δ₂ := by rw [← dist_eq_norm]; exact hdist.2.trans_le (min_le_right _ _)
    calc
      ‖S t (y - y₀)‖ ≤ K_S * ‖y - y₀‖ := hS_norm t hp.1 _
      _ ≤ (max K_S 0 + 1) * ‖y - y₀‖ := by gcongr; exact (le_max_left K_S 0).trans (by linarith)
      _ < (max K_S 0 + 1) * δ₂ := by gcongr
      _ = ε / 2 := by dsimp only [δ₂]; field_simp [hK1.ne']
  have h2 : ‖S t y₀ - S t₀ y₀‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hcont hp.1 (hdist.1.trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  calc
    ‖S t y - S t₀ y₀‖ = ‖(S t y - S t y₀) + (S t y₀ - S t₀ y₀)‖ := by abel_nf
    _ ≤ ‖S t y - S t y₀‖ + ‖S t y₀ - S t₀ y₀‖ := norm_add_le _ _
    _ < ε := by linarith

/-- Continuity on `[0, T]` of `t ↦ ∫ τ in 0..t, S (t - τ) (h τ)` for continuous `h : ℝ → Y` and a
strongly continuous uniformly bounded operator family `S : ℝ → Y →L[ℝ] X`. -/
theorem continuousOn_twoSpace_volterraIntegral {T K_S : ℝ} (hT : 0 ≤ T)
    {S : ℝ → Y →L[ℝ] X} (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc 0 T))
    (hS_norm : ∀ t ∈ Icc 0 T, ∀ y, ‖S t y‖ ≤ K_S * ‖y‖)
    {h : ℝ → Y} (hh : ContinuousOn h (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, S (t - τ) (h τ)) (Icc 0 T) := by
  have hS_joint := continuousOn_uncurry_of_stronglyContinuous_bdd hS_cont hS_norm
  have hK : IsCompact (h '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hh
  have hunif : UniformContinuousOn (fun p : ℝ × Y ↦ S p.1 p.2) (Icc 0 T ×ˢ (h '' Icc 0 T)) :=
    IsCompact.uniformContinuousOn_of_continuous ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK)
      (hS_joint.mono (prod_mono_right (subset_univ _)))
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let M : ℝ := max K_S 0 * max H 0
  have hM1 : 0 < M + 1 := by positivity
  have hT1 : 0 < T + 1 := by linarith
  have hint : ∀ r ∈ Icc 0 T, ∀ a b, a ∈ Icc 0 r → b ∈ Icc 0 r →
      IntervalIntegrable (fun τ ↦ S (r - τ) (h τ)) volume a b := fun r hr a b ha hb ↦ by
    refine (hS_joint.comp ((continuousOn_const.sub continuousOn_id).prodMk
      (hh.mono ((uIcc_subset_Icc ha hb).trans (Icc_subset_Icc_right hr.2)))) ?_).intervalIntegrable
    intro τ hτ
    rcases uIcc_subset_Icc ha hb hτ with ⟨hτ0, hτr⟩
    exact ⟨⟨by change 0 ≤ r - τ; linarith, by change r - τ ≤ T; linarith [hr.2]⟩, mem_univ _⟩
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hS_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif
    (ε / (2 * (T + 1))) (by positivity)
  let δ₂ : ℝ := ε / (2 * (M + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun t ht hdist ↦ ?_⟩
  have hd1 : |t - t₀| < δ₁ := (Real.dist_eq t t₀ ▸ hdist).trans_le (min_le_left _ _)
  have hd2 : |t - t₀| < δ₂ := (Real.dist_eq t t₀ ▸ hdist).trans_le (min_le_right _ _)
  have hstep : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → b - a < δ₁ → b - a < δ₂ →
      ‖(∫ τ in (0 : ℝ)..b, S (b - τ) (h τ)) - ∫ τ in (0 : ℝ)..a, S (a - τ) (h τ)‖ < ε :=
    fun a b ha hb hab hba1 hba2 ↦ by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint b hb 0 a ⟨le_rfl, hb.1⟩ ⟨ha.1, hab⟩) (hint b hb a b ⟨ha.1, hab⟩ ⟨hb.1, le_rfl⟩)
      rw [← hsplit, add_sub_right_comm,
        ← intervalIntegral.integral_sub (hint b hb 0 a ⟨le_rfl, hb.1⟩ ⟨ha.1, hab⟩)
          (hint a ha 0 a ⟨le_rfl, ha.1⟩ ⟨ha.1, le_rfl⟩)]
      have h1 : ‖∫ τ in (0 : ℝ)..a, (S (b - τ) (h τ) - S (a - τ) (h τ))‖ ≤ ε / 2 := by
        have hle : ‖∫ τ in (0 : ℝ)..a, (S (b - τ) (h τ) - S (a - τ) (h τ))‖ ≤
            (ε / (2 * (T + 1))) * |a - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [uIoc_of_le ha.1] at hτ
            have hτI : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ha.2⟩
            rw [← dist_eq_norm]
            refine (hS_unif (b - τ, h τ) ⟨⟨by linarith [hτ.2], by linarith [hτ.1, hb.2]⟩,
              mem_image_of_mem h hτI⟩
              (a - τ, h τ) ⟨⟨by linarith [hτ.2], by linarith [hτ.1, ha.2]⟩,
              mem_image_of_mem h hτI⟩ ?_).le
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              show (b - τ) - (a - τ) = b - a by ring, abs_of_nonneg (sub_nonneg.2 hab)]
            exact hba1
        calc
          ‖∫ τ in (0 : ℝ)..a, _‖ ≤ (ε / (2 * (T + 1))) * a := by
            rwa [sub_zero, abs_of_nonneg ha.1] at hle
          _ ≤ (ε / (2 * (T + 1))) * (T + 1) := by gcongr; linarith [ha.2]
          _ = ε / 2 := by field_simp [hT1.ne']
      have h2 : ‖∫ τ in a..b, S (b - τ) (h τ)‖ < ε / 2 := by
        have hle : ‖∫ τ in a..b, S (b - τ) (h τ)‖ ≤ M * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
            rw [uIoc_of_le hab] at hτ
            have hτb : b - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [ha.1, hτ.1, hb.2]⟩
            calc
              ‖S (b - τ) (h τ)‖ ≤ K_S * ‖h τ‖ := hS_norm (b - τ) hτb _
              _ ≤ max K_S 0 * ‖h τ‖ := by gcongr; exact le_max_left _ _
              _ ≤ max K_S 0 * max H 0 := by
                gcongr
                exact (hH τ ⟨ha.1.trans hτ.1.le, hτ.2.trans hb.2⟩).trans (le_max_left _ _)
              _ = M := rfl
        calc
          ‖∫ τ in a..b, _‖ ≤ M * (b - a) := by rwa [abs_of_nonneg (sub_nonneg.2 hab)] at hle
          _ ≤ (M + 1) * (b - a) := by gcongr; linarith
          _ < (M + 1) * δ₂ := by gcongr
          _ = ε / 2 := by dsimp only [δ₂]; field_simp [hM1.ne']
      exact (norm_add_le _ _).trans_lt (by linarith)
  rw [dist_eq_norm]
  rcases le_total t₀ t with hle | hle
  · exact hstep t₀ t ht₀ ht hle (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at hd1)
      (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at hd2)
  · rw [norm_sub_rev]
    exact hstep t t₀ ht ht₀ hle
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hd1; exact hd1)
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hd2; exact hd2)

/-- Interval integrability of `τ ↦ S (r - τ) (B τ (z τ))` on `[0, r]` for `r ∈ [0, T]`. -/
theorem intervalIntegrable_twoSpace_volterra {T K_S L_B : ℝ}
    {S : ℝ → Y →L[ℝ] X} (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc 0 T))
    (hS_norm : ∀ t ∈ Icc 0 T, ∀ y, ‖S t y‖ ≤ K_S * ‖y‖)
    {B : ℝ → X → Y} (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Icc 0 T))
    (hB_lip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂, ‖B t x₁ - B t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    {z : ℝ → X} (hz : ContinuousOn z (Icc 0 T)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ S (r - τ) (B τ (z τ))) volume 0 r := by
  have hS_joint := continuousOn_uncurry_of_stronglyContinuous_bdd hS_cont hS_norm
  have hsub : uIcc 0 r ⊆ Icc 0 T := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
  refine (hS_joint.comp ((continuousOn_const.sub continuousOn_id).prodMk
    ((continuousOn_comp_lipschitz hB_cont hB_lip hz).mono hsub)) ?_).intervalIntegrable
  intro τ hτ
  rcases uIcc_subset_Icc ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hτ with ⟨hτ0, hτr⟩
  exact ⟨⟨by change 0 ≤ r - τ; linarith, by change r - τ ≤ T; linarith [hr.2]⟩, mem_univ _⟩

/-- **Stability comparison for forward nonlinear Volterra equations**. -/
theorem norm_nonlinear_volterra_sub_le {T K_S L_B δ η : ℝ} (hT : 0 ≤ T) (hKS : 0 ≤ K_S)
    (hLB : 0 ≤ L_B) {S : ℝ → Y →L[ℝ] X}
    (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc 0 T))
    (hS_norm : ∀ t ∈ Icc 0 T, ∀ y, ‖S t y‖ ≤ K_S * ‖y‖)
    {B₁ B₂ : ℝ → X → Y}
    (hB₁_cont : ∀ x, ContinuousOn (fun t ↦ B₁ t x) (Icc 0 T))
    (hB₁_lip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂, ‖B₁ t x₁ - B₁ t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    (hB₂_cont : ∀ x, ContinuousOn (fun t ↦ B₂ t x) (Icc 0 T))
    (hB₂_lip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂, ‖B₂ t x₁ - B₂ t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    {f₁ f₂ v₁ v₂ : ℝ → X} (hv₁_cont : ContinuousOn v₁ (Icc 0 T))
    (hv₂_cont : ContinuousOn v₂ (Icc 0 T))
    (hv₁ : ∀ t ∈ Icc 0 T, v₁ t = f₁ t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B₁ τ (v₁ τ)))
    (hv₂ : ∀ t ∈ Icc 0 T, v₂ t = f₂ t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B₂ τ (v₂ τ)))
    (hf : ∀ t ∈ Icc 0 T, ‖f₁ t - f₂ t‖ ≤ δ)
    (hB : ∀ t ∈ Icc 0 T, ‖B₁ t (v₂ t) - B₂ t (v₂ t)‖ ≤ η) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v₁ t - v₂ t‖ ≤ (δ + T * K_S * η) * Real.exp (K_S * L_B * t) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hineq : ∀ r ∈ Icc 0 T,
      ‖(v₁ - v₂) r‖ ≤ (δ + T * K_S * η) + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖(v₁ - v₂) τ‖ := by
    intro r hr
    have hi1 := intervalIntegrable_twoSpace_volterra hS_cont hS_norm hB₁_cont hB₁_lip hv₁_cont hr
    have hi2 := intervalIntegrable_twoSpace_volterra hS_cont hS_norm hB₂_cont hB₂_lip hv₂_cont hr
    have hsub : uIcc 0 r ⊆ Icc 0 T := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    dsimp only [Pi.sub_apply]
    rw [hv₁ r hr, hv₂ r hr, add_sub_add_comm, ← intervalIntegral.integral_sub hi1 hi2]
    have hint_le : ‖∫ τ in (0 : ℝ)..r, (S (r - τ) (B₁ τ (v₁ τ)) - S (r - τ) (B₂ τ (v₂ τ)))‖ ≤
        T * K_S * η + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖v₁ τ - v₂ τ‖ := by
      have hid : ∫ τ in (0 : ℝ)..r, (K_S * η + K_S * L_B * ‖(v₁ - v₂) τ‖) =
          r * (K_S * η) + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖(v₁ - v₂) τ‖ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const)
          (((hv₁_cont.sub hv₂_cont).norm.mono hsub).const_mul (K_S * L_B)).intervalIntegrable,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul]
      calc
        ‖∫ τ in (0 : ℝ)..r, (S (r - τ) (B₁ τ (v₁ τ)) - S (r - τ) (B₂ τ (v₂ τ)))‖
          ≤ ∫ τ in (0 : ℝ)..r, ‖S (r - τ) (B₁ τ (v₁ τ)) - S (r - τ) (B₂ τ (v₂ τ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hr.1
        _ ≤ ∫ τ in (0 : ℝ)..r, (K_S * η + K_S * L_B * ‖(v₁ - v₂) τ‖) := by
            refine intervalIntegral.integral_mono_on hr.1 (hi1.sub hi2).norm
              (intervalIntegrable_const.add
                (((hv₁_cont.sub hv₂_cont).norm.mono hsub).const_mul (K_S * L_B)).intervalIntegrable)
              fun τ hτ ↦ ?_
            have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hr.2⟩
            rw [← map_sub]
            calc
              ‖S (r - τ) (B₁ τ (v₁ τ) - B₂ τ (v₂ τ))‖ ≤ K_S * ‖B₁ τ (v₁ τ) - B₂ τ (v₂ τ)‖ :=
                hS_norm (r - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hr.2]⟩ _
              _ ≤ K_S * (‖B₁ τ (v₁ τ) - B₁ τ (v₂ τ)‖ + ‖B₁ τ (v₂ τ) - B₂ τ (v₂ τ)‖) := by
                gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ K_S * (L_B * ‖v₁ τ - v₂ τ‖ + η) := by
                gcongr
                · exact hB₁_lip τ hτT _ _
                · exact hB τ hτT
              _ = K_S * η + K_S * L_B * ‖(v₁ - v₂) τ‖ := by
                change K_S * (L_B * ‖v₁ τ - v₂ τ‖ + η) = K_S * η + K_S * L_B * ‖v₁ τ - v₂ τ‖
                ring
        _ = r * (K_S * η) + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖(v₁ - v₂) τ‖ := hid
        _ ≤ T * K_S * η + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖v₁ τ - v₂ τ‖ := by
          have hrT : r * (K_S * η) ≤ T * (K_S * η) :=
            mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hKS hη)
          change r * (K_S * η) + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖v₁ τ - v₂ τ‖ ≤ _
          linarith
    have hfr := hf r hr
    change ‖f₁ r - f₂ r‖ ≤ δ at hfr
    exact (norm_add_le _ _).trans (by linarith)
  exact norm_le_exp_of_volterra_ineq (mul_nonneg hKS hLB) (hv₁_cont.sub hv₂_cont).norm hineq ht

private lemma backward_volterra_cov (S : ℝ → Y →L[ℝ] X) (B : ℝ → X → Y) (u : ℝ → X) (T t : ℝ) :
    (∫ σ in (0 : ℝ)..(T - t), S ((T - t) - σ) (-B (T - σ) (u (T - σ)))) =
      - ∫ τ in t..T, S (τ - t) (B τ (u τ)) := by
  have h1 : (fun σ ↦ S ((T - t) - σ) (-B (T - σ) (u (T - σ)))) =
      fun σ ↦ - S ((T - σ) - t) (B (T - σ) (u (T - σ))) := by
    ext σ; simp only [map_neg, show (T - t) - σ = (T - σ) - t by ring]
  rw [h1, intervalIntegral.integral_neg]
  congr 1
  simpa only [sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
    (f := fun τ ↦ S (τ - t) (B τ (u τ))) (a := (0 : ℝ)) (b := T - t) T

/-- **Uniform backward nonlinear Volterra stability comparison** on `[t₀, T]`. -/
theorem norm_backward_volterra_sub_le {t₀ T K_S L_B δ η : ℝ} (ht₀T : t₀ ≤ T) (hKS : 0 ≤ K_S)
    (hLB : 0 ≤ L_B) {S : ℝ → Y →L[ℝ] X}
    (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc 0 (T - t₀)))
    (hS_norm : ∀ t ∈ Icc 0 (T - t₀), ∀ y, ‖S t y‖ ≤ K_S * ‖y‖)
    {B₁ B₂ : ℝ → X → Y}
    (hB₁_cont : ∀ x, ContinuousOn (fun t ↦ B₁ t x) (Icc t₀ T))
    (hB₁_lip : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂, ‖B₁ t x₁ - B₁ t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    (hB₂_cont : ∀ x, ContinuousOn (fun t ↦ B₂ t x) (Icc t₀ T))
    (hB₂_lip : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂, ‖B₂ t x₁ - B₂ t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    {f₁ f₂ u₁ u₂ : ℝ → X} (hu₁_cont : ContinuousOn u₁ (Icc t₀ T))
    (hu₂_cont : ContinuousOn u₂ (Icc t₀ T))
    (hu₁ : ∀ t ∈ Icc t₀ T, u₁ t = f₁ t - ∫ τ in t..T, S (τ - t) (B₁ τ (u₁ τ)))
    (hu₂ : ∀ t ∈ Icc t₀ T, u₂ t = f₂ t - ∫ τ in t..T, S (τ - t) (B₂ τ (u₂ τ)))
    (hf : ∀ t ∈ Icc t₀ T, ‖f₁ t - f₂ t‖ ≤ δ)
    (hB : ∀ t ∈ Icc t₀ T, ‖B₁ t (u₂ t) - B₂ t (u₂ t)‖ ≤ η) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖u₁ t - u₂ t‖ ≤ (δ + (T - t₀) * K_S * η) * Real.exp (K_S * L_B * (T - t)) := by
  let T' : ℝ := T - t₀
  have hT' : 0 ≤ T' := sub_nonneg.2 ht₀T
  let ftilde₁ (r : ℝ) := f₁ (T - r)
  let ftilde₂ (r : ℝ) := f₂ (T - r)
  let Btilde₁ (r : ℝ) (x : X) := -B₁ (T - r) x
  let Btilde₂ (r : ℝ) (x : X) := -B₂ (T - r) x
  let v₁ (r : ℝ) := u₁ (T - r)
  let v₂ (r : ℝ) := u₂ (T - r)
  have hBtilde_c (B : ℝ → X → Y) (hc : ∀ x, ContinuousOn (fun t ↦ B t x) (Icc t₀ T)) :
      ∀ x, ContinuousOn (fun r ↦ -B (T - r) x) (Icc 0 T') := fun x ↦
    (continuousOn_comp_sub_left (hc x)).neg
  have hv₁_eq : ∀ r ∈ Icc 0 T',
      v₁ r = ftilde₁ r + ∫ σ in (0 : ℝ)..r, S (r - σ) (Btilde₁ σ (v₁ σ)) := fun r hr ↦ by
    have hcov := backward_volterra_cov S B₁ u₁ T (T - r)
    rw [sub_sub_cancel] at hcov
    change u₁ (T - r) = f₁ (T - r) +
      ∫ σ in (0 : ℝ)..r, S (r - σ) (-B₁ (T - σ) (u₁ (T - σ)))
    rw [hcov, ← sub_eq_add_neg]
    exact hu₁ (T - r) (sub_mem_Icc_of_mem hr)
  have hv₂_eq : ∀ r ∈ Icc 0 T',
      v₂ r = ftilde₂ r + ∫ σ in (0 : ℝ)..r, S (r - σ) (Btilde₂ σ (v₂ σ)) := fun r hr ↦ by
    have hcov := backward_volterra_cov S B₂ u₂ T (T - r)
    rw [sub_sub_cancel] at hcov
    change u₂ (T - r) = f₂ (T - r) +
      ∫ σ in (0 : ℝ)..r, S (r - σ) (-B₂ (T - σ) (u₂ (T - σ)))
    rw [hcov, ← sub_eq_add_neg]
    exact hu₂ (T - r) (sub_mem_Icc_of_mem hr)
  have hres := norm_nonlinear_volterra_sub_le hT' hKS hLB hS_cont hS_norm
    (hBtilde_c B₁ hB₁_cont) (backward_lip_neg hB₁_lip)
    (hBtilde_c B₂ hB₂_cont) (backward_lip_neg hB₂_lip)
    (continuousOn_comp_sub_left hu₁_cont) (continuousOn_comp_sub_left hu₂_cont) hv₁_eq hv₂_eq
    (fun r hr ↦ hf (T - r) (sub_mem_Icc_of_mem hr))
    (fun r hr ↦ by
      have hsub := hB (T - r) (sub_mem_Icc_of_mem hr)
      change ‖-B₁ (T - r) (u₂ (T - r)) - -B₂ (T - r) (u₂ (T - r))‖ ≤ η
      rwa [show -B₁ (T - r) (u₂ (T - r)) - -B₂ (T - r) (u₂ (T - r)) =
        -(B₁ (T - r) (u₂ (T - r)) - B₂ (T - r) (u₂ (T - r))) by abel, norm_neg])
    ⟨sub_nonneg.2 ht.2, sub_le_sub_left ht.1 T⟩
  simpa only [v₁, v₂, sub_sub_cancel] using hres

end TwoSpaceContinuity

section TwoSpaceBanachVolterra

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Global nonlinear two-space Volterra theorem (forward in time)**:
on real Banach spaces `X` and `Y` (`CompleteSpace X`), given `0 ≤ T`, a strongly continuous
operator family `S : ℝ → Y →L[ℝ] X` uniformly bounded by `K_S ≥ 0` on `[0, T]`, a family
`B : ℝ → X → Y` continuous in `t` and uniformly `L_B`-Lipschitz on `[0, T]`, and continuous
forcing `f` on `[0, T]`, there exists a unique continuous solution `v` on `[0, T]` to
`v t = f t + ∫ τ in 0..t, S (t - τ) (B τ (v τ))`. -/
theorem exists_unique_nonlinear_volterra {T K_S L_B : ℝ} (hT : 0 ≤ T) (hKS : 0 ≤ K_S)
    (hLB : 0 ≤ L_B) {S : ℝ → Y →L[ℝ] X}
    (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc 0 T))
    (hS_norm : ∀ t ∈ Icc 0 T, ∀ y, ‖S t y‖ ≤ K_S * ‖y‖)
    {B : ℝ → X → Y} (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Icc 0 T))
    (hB_lip : ∀ t ∈ Icc 0 T, ∀ x₁ x₂, ‖B t x₁ - B t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    {f : ℝ → X} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ v : ℝ → X,
      ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, v t = f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B τ (v τ))) ∧
      (∀ w : ℝ → X, ContinuousOn w (Icc 0 T) →
        (∀ t ∈ Icc 0 T, w t = f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B τ (w τ))) →
        ∀ t ∈ Icc 0 T, w t = v t) := by
  let lam : ℝ := 2 * K_S * L_B + 1
  have hlam : 0 < lam := by positivity
  let ext (w : C(Icc 0 T, X)) (t : ℝ) : X := w (projIcc 0 T hT t)
  have hext_cont (w : C(Icc 0 T, X)) : Continuous (ext w) :=
    w.continuous.comp continuous_projIcc
  have hext_eq (w : C(Icc 0 T, X)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ext w t = w ⟨t, ht⟩ := by simp [ext, projIcc_of_mem hT ht]
  let hfun (w : C(Icc 0 T, X)) (τ : ℝ) : Y := B τ (Real.exp (lam * τ) • ext w τ)
  have hhfun_cont (w : C(Icc 0 T, X)) : ContinuousOn (hfun w) (Icc 0 T) :=
    continuousOn_comp_lipschitz hB_cont hB_lip <|
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (lam * τ)).continuousOn).smul
        (hext_cont w).continuousOn
  let Ψ : C(Icc 0 T, X) → C(Icc 0 T, X) := fun w ↦
    { toFun := fun t ↦ Real.exp (-lam * t.1) •
        (f t.1 + ∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (hfun w τ))
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 <|
        ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-lam * r)).continuousOn).smul
          (hf.add (continuousOn_twoSpace_volterraIntegral hT hS_cont hS_norm (hhfun_cont w))) }
  have hS_joint := continuousOn_uncurry_of_stronglyContinuous_bdd hS_cont hS_norm
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun w₁ w₂ ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w₁ w₂)]
    intro t
    have hi (w : C(Icc 0 T, X)) :
        IntervalIntegrable (fun τ ↦ S (t.1 - τ) (hfun w τ)) volume 0 t.1 := by
      have hsub : uIcc 0 t.1 ⊆ Icc 0 T := by
        rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2
      refine (hS_joint.comp ((continuousOn_const.sub continuousOn_id).prodMk
        ((hhfun_cont w).mono hsub)) ?_).intervalIntegrable
      intro τ hτ
      rcases uIcc_subset_Icc ⟨le_rfl, t.2.1⟩ ⟨t.2.1, le_rfl⟩ hτ with ⟨hτ0, hτt⟩
      exact ⟨⟨by change 0 ≤ t.1 - τ; linarith, by change t.1 - τ ≤ T; linarith [t.2.2]⟩,
        mem_univ _⟩
    rw [dist_eq_norm]
    have hdiff : Ψ w₁ t - Ψ w₂ t = Real.exp (-lam * t.1) •
        ∫ τ in (0 : ℝ)..t.1, (S (t.1 - τ) (hfun w₁ τ) - S (t.1 - τ) (hfun w₂ τ)) := by
      change Real.exp (-lam * t.1) • (f t.1 + ∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (hfun w₁ τ)) -
          Real.exp (-lam * t.1) • (f t.1 + ∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (hfun w₂ τ)) = _
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi w₁) (hi w₂)]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbd : ‖∫ τ in (0 : ℝ)..t.1, (S (t.1 - τ) (hfun w₁ τ) - S (t.1 - τ) (hfun w₂ τ))‖ ≤
        ∫ τ in (0 : ℝ)..t.1, K_S * L_B * dist w₁ w₂ * Real.exp (lam * τ) := by
      refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
      refine intervalIntegral.integral_mono_on t.2.1
        ((hi w₁).sub (hi w₂)).norm ((by fun_prop : Continuous _).intervalIntegrable 0 t.1)
        fun τ hτ ↦ ?_
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans t.2.2⟩
      have hdiffτ : t.1 - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1, t.2.2]⟩
      have hdw : ‖ext w₁ τ - ext w₂ τ‖ ≤ dist w₁ w₂ := by
        rw [hext_eq w₁ hτT, hext_eq w₂ hτT, dist_eq_norm]
        exact ContinuousMap.norm_coe_le_norm (w₁ - w₂) ⟨τ, hτT⟩
      rw [← map_sub]
      calc
        ‖S (t.1 - τ) (hfun w₁ τ - hfun w₂ τ)‖ ≤ K_S * ‖hfun w₁ τ - hfun w₂ τ‖ :=
          hS_norm (t.1 - τ) hdiffτ _
        _ ≤ K_S * (L_B * ‖Real.exp (lam * τ) • (ext w₁ τ - ext w₂ τ)‖) := by
          gcongr
          have hbp := hB_lip τ hτT (Real.exp (lam * τ) • ext w₁ τ) (Real.exp (lam * τ) • ext w₂ τ)
          rwa [← smul_sub] at hbp
        _ ≤ K_S * (L_B * (Real.exp (lam * τ) * dist w₁ w₂)) := by
          gcongr; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
        _ = K_S * L_B * dist w₁ w₂ * Real.exp (lam * τ) := by ring
    have hint_exp : ∫ τ in (0 : ℝ)..t.1, Real.exp (lam * τ) = (Real.exp (lam * t.1) - 1) / lam := by
      have hder (τ : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x) / lam)
          (Real.exp (lam * τ)) τ := by
        simpa [mul_div_cancel_right₀ _ hlam.ne'] using
          ((Real.hasDerivAt_exp (lam * τ)).comp τ (hasDerivAt_const_mul lam)).div_const lam
      simpa [mul_zero, Real.exp_zero, sub_div] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t.1)
          (fun τ _ ↦ hder τ) ((by fun_prop : Continuous _).intervalIntegrable 0 t.1)
    have hexp : Real.exp (-lam * t.1) * Real.exp (lam * t.1) = 1 := by
      rw [← Real.exp_add, show -lam * t.1 + lam * t.1 = 0 by ring, Real.exp_zero]
    calc
      Real.exp (-lam * t.1) *
          ‖∫ τ in (0 : ℝ)..t.1, (S (t.1 - τ) (hfun w₁ τ) - S (t.1 - τ) (hfun w₂ τ))‖
        ≤ Real.exp (-lam * t.1) *
            (K_S * L_B * dist w₁ w₂ * ((Real.exp (lam * t.1) - 1) / lam)) := by
          rw [← hint_exp, ← intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = (K_S * L_B / lam) * (1 - Real.exp (-lam * t.1)) * dist w₁ w₂ := by
          calc
            Real.exp (-lam * t.1) *
                (K_S * L_B * dist w₁ w₂ * ((Real.exp (lam * t.1) - 1) / lam))
              = (K_S * L_B / lam) * (Real.exp (-lam * t.1) * (Real.exp (lam * t.1) - 1)) *
                  dist w₁ w₂ := by ring
            _ = (K_S * L_B / lam) * (1 - Real.exp (-lam * t.1)) * dist w₁ w₂ := by
                rw [mul_sub, hexp, mul_one]
      _ ≤ (1 / 2 : ℝ) * 1 * dist w₁ w₂ := by
          have h1 : K_S * L_B / lam ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hlam zero_lt_two]; dsimp only [lam]; linarith
          have h2 : 1 - Real.exp (-lam * t.1) ≤ 1 := by linarith [Real.exp_pos (-lam * t.1)]
          have h2nn : 0 ≤ 1 - Real.exp (-lam * t.1) := by
            have : Real.exp (-lam * t.1) ≤ Real.exp 0 := Real.exp_le_exp.2 (by nlinarith [t.2.1])
            linarith [Real.exp_zero]
          gcongr
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist w₁ w₂ := by norm_num
  obtain ⟨w, hw_fix, _, _⟩ := hcontr.exists_fixedPoint (0 : C(Icc 0 T, X)) (edist_ne_top _ _)
  let v : ℝ → X := fun t ↦ Real.exp (lam * t) • ext w t
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (lam * t)).continuousOn).smul
      (hext_cont w).continuousOn
  have hv_eq : ∀ t ∈ Icc 0 T, v t = f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (B τ (v τ)) := fun t ht ↦ by
    have hpt := DFunLike.congr_fun hw_fix ⟨t, ht⟩
    change Real.exp (-lam * t) • (f t + ∫ τ in (0 : ℝ)..t, S (t - τ) (hfun w τ)) =
      w ⟨t, ht⟩ at hpt
    have hmul := congrArg (Real.exp (lam * t) • ·) hpt
    rw [smul_smul, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero,
      one_smul] at hmul
    rw [show v t = Real.exp (lam * t) • w ⟨t, ht⟩ by simp [v, hext_eq w ht], ← hmul]
  refine ⟨v, hv_cont, hv_eq, ?_⟩
  intro u hu_cont hu_eq t ht
  have hineq : ∀ r ∈ Icc 0 T, ‖(u - v) r‖ ≤ 0 + K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖(u - v) τ‖ := by
    intro r hr
    have hiu := intervalIntegrable_twoSpace_volterra hS_cont hS_norm hB_cont hB_lip hu_cont hr
    have hiv := intervalIntegrable_twoSpace_volterra hS_cont hS_norm hB_cont hB_lip hv_cont hr
    have hsub : uIcc 0 r ⊆ Icc 0 T := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    dsimp only [Pi.sub_apply]
    rw [hu_eq r hr, hv_eq r hr, add_sub_add_left_eq_sub, zero_add,
      ← intervalIntegral.integral_sub hiu hiv]
    calc
      ‖∫ τ in (0 : ℝ)..r, (S (r - τ) (B τ (u τ)) - S (r - τ) (B τ (v τ)))‖
        ≤ ∫ τ in (0 : ℝ)..r, ‖S (r - τ) (B τ (u τ)) - S (r - τ) (B τ (v τ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ τ in (0 : ℝ)..r, K_S * L_B * ‖(u - v) τ‖ := by
          refine intervalIntegral.integral_mono_on hr.1 (hiu.sub hiv).norm
            (((hu_cont.sub hv_cont).norm.mono hsub).const_mul (K_S * L_B)).intervalIntegrable
            fun τ hτ ↦ ?_
          have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hr.2⟩
          rw [← map_sub]
          calc
            ‖S (r - τ) (B τ (u τ) - B τ (v τ))‖ ≤ K_S * ‖B τ (u τ) - B τ (v τ)‖ :=
              hS_norm (r - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hr.2]⟩ _
            _ ≤ K_S * (L_B * ‖u τ - v τ‖) := by gcongr; exact hB_lip τ hτT _ _
            _ = K_S * L_B * ‖(u - v) τ‖ := by
              change K_S * (L_B * ‖u τ - v τ‖) = K_S * L_B * ‖u τ - v τ‖; ring
      _ = K_S * L_B * ∫ τ in (0 : ℝ)..r, ‖(u - v) τ‖ :=
          intervalIntegral.integral_const_mul (K_S * L_B) _
  have h0 := norm_le_exp_of_volterra_ineq (mul_nonneg hKS hLB) (hu_cont.sub hv_cont).norm hineq ht
  rw [zero_mul] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **Global nonlinear two-space Volterra theorem (backward in time)** on `[t₀, T]` (`t₀ ≤ T`):
there exists a unique continuous solution `u` on `[t₀, T]` to
`u t = f t - ∫ τ in t..T, S (τ - t) (B τ (u τ))`. -/
theorem exists_unique_backward_volterra {t₀ T K_S L_B : ℝ} (ht₀T : t₀ ≤ T) (hKS : 0 ≤ K_S)
    (hLB : 0 ≤ L_B) {S : ℝ → Y →L[ℝ] X}
    (hS_cont : ∀ y, ContinuousOn (fun t ↦ S t y) (Icc 0 (T - t₀)))
    (hS_norm : ∀ t ∈ Icc 0 (T - t₀), ∀ y, ‖S t y‖ ≤ K_S * ‖y‖)
    {B : ℝ → X → Y} (hB_cont : ∀ x, ContinuousOn (fun t ↦ B t x) (Icc t₀ T))
    (hB_lip : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂, ‖B t x₁ - B t x₂‖ ≤ L_B * ‖x₁ - x₂‖)
    {f : ℝ → X} (hf : ContinuousOn f (Icc t₀ T)) :
    ∃ u : ℝ → X,
      ContinuousOn u (Icc t₀ T) ∧
      (∀ t ∈ Icc t₀ T, u t = f t - ∫ τ in t..T, S (τ - t) (B τ (u τ))) ∧
      (∀ w : ℝ → X, ContinuousOn w (Icc t₀ T) →
        (∀ t ∈ Icc t₀ T, w t = f t - ∫ τ in t..T, S (τ - t) (B τ (w τ))) →
        ∀ t ∈ Icc t₀ T, w t = u t) := by
  let T' : ℝ := T - t₀
  have hT' : 0 ≤ T' := sub_nonneg.2 ht₀T
  let ftilde : ℝ → X := fun r ↦ f (T - r)
  let Btilde : ℝ → X → Y := fun r x ↦ -B (T - r) x
  have hBtilde_cont : ∀ x, ContinuousOn (fun r ↦ Btilde r x) (Icc 0 T') := fun x ↦
    (continuousOn_comp_sub_left (hB_cont x)).neg
  obtain ⟨v, hv_cont, hv_eq, hv_uniq⟩ := exists_unique_nonlinear_volterra hT' hKS hLB hS_cont
    hS_norm hBtilde_cont (backward_lip_neg hB_lip) (continuousOn_comp_sub_left hf)
  let u : ℝ → X := fun t ↦ v (T - t)
  refine ⟨u, hv_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      ⟨sub_nonneg.2 ht.2, sub_le_sub_left ht.1 T⟩, fun t ht ↦ ?_, fun w hw_cont hw_eq t ht ↦ ?_⟩
  · have htr : T - t ∈ Icc 0 T' := ⟨sub_nonneg.2 ht.2, sub_le_sub_left ht.1 T⟩
    have hv := hv_eq (T - t) htr
    have hcov_u := backward_volterra_cov S B u T t
    change v (T - t) = f t - ∫ τ in t..T, S (τ - t) (B τ (v (T - τ)))
    have hcov' :
        (∫ σ in (0 : ℝ)..(T - t), S (T - t - σ) (Btilde σ (v σ))) =
          - ∫ τ in t..T, S (τ - t) (B τ (v (T - τ))) := by
      simpa only [u, Btilde, sub_sub_cancel] using hcov_u
    change v (T - t) = f (T - (T - t)) +
      ∫ σ in (0 : ℝ)..(T - t), S (T - t - σ) (Btilde σ (v σ)) at hv
    rw [hv, sub_sub_cancel, hcov', sub_eq_add_neg]
  · let wtilde : ℝ → X := fun r ↦ w (T - r)
    have hwtilde_eq : ∀ r ∈ Icc 0 T',
        wtilde r = ftilde r + ∫ σ in (0 : ℝ)..r, S (r - σ) (Btilde σ (wtilde σ)) := by
      intro r hr
      have hw := hw_eq (T - r) (sub_mem_Icc_of_mem hr)
      have hcov_w := backward_volterra_cov S B w T (T - r)
      rw [sub_sub_cancel] at hcov_w
      change w (T - r) = f (T - r) +
        ∫ σ in (0 : ℝ)..r, S (r - σ) (-B (T - σ) (w (T - σ)))
      rw [hcov_w, ← sub_eq_add_neg]
      exact hw
    have hwv := hv_uniq wtilde (continuousOn_comp_sub_left hw_cont) hwtilde_eq (T - t)
      ⟨sub_nonneg.2 ht.2, sub_le_sub_left ht.1 T⟩
    simpa [wtilde, u] using hwv

end TwoSpaceBanachVolterra

end PeriodicBox
