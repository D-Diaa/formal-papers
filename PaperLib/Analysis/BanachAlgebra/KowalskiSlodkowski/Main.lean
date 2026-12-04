/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski.Basic

import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# The Kowalski–Słodkowski Theorem in Complex Banach Algebras

This module proves the Kowalski–Słodkowski theorem (S. Kowalski and Z. Słodkowski,
*A characterization of multiplicative linear functionals in Banach algebras*, Studia Math. 67
(1980), 215–223) under standard Lean axioms: a function `F : A → ℂ` on a unital complex Banach
algebra `A` (without assuming linearity, continuity, multiplicativity, or `‖(1 : A)‖ = 1`)
satisfying `F 0 = 0` and `F x - F y ∈ spectrum ℂ (x - y)` for all `x, y : A` is automatically a
unital complex algebra homomorphism `A →ₐ[ℂ] ℂ`.

## Overview

1. **Infinite product cube and finite-dimensional Rademacher differentiation**: for fixed
   `x, y : A`, restricting `F` to the separable closed subalgebra
   `B = (Algebra.adjoin ℂ {x, y}).topologicalClosure` and parameterizing perturbations on the
   infinite product probability space `ℕ → [0, 1]` yields directional differentiability and
   additivity of directional derivatives almost everywhere along a countable dense `ℚ`-span.
2. **Holomorphicity on complex lines and Liouville's theorem**: extending the directional
   derivative continuously to `B →ₗ[ℝ] ℂ` and applying
   `NormedAlgebra.algHom_of_isRealLinear_mem_spectrum` shows that `ε`-perturbed 2D slices satisfy
   the Cauchy–Riemann equation almost everywhere. Combining
   `Complex.differentiableOn_unitSquare_of_ae_cauchyRiemann`, locally uniform limits as `ε → 0`,
   and Liouville's theorem shows that every complex line slice `z ↦ F (x + z • y)` is affine linear.
3. **Kowalski–Słodkowski theorem** (`NormedAlgebra.IsAdditiveSpectral.toAlgHom`,
   `NormedAlgebra.IsAdditiveSpectral.toAlgHom_apply`, `NormedAlgebra.kowalski_slodkowski`):
   affine linearity on complex lines together with the `1`-Lipschitz bound yields `ℂ`-linearity,
   and Gleason–Kahane–Żelazko (`LinearMap.gleason_kahane_zelazko`) concludes multiplicativity.

## Main declarations

* `NormedAlgebra.IsAdditiveSpectral.toAlgHom`,
  `NormedAlgebra.IsAdditiveSpectral.toAlgHom_apply`,
  `NormedAlgebra.kowalski_slodkowski`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace NormedAlgebra

/-! ### 1. Formal `ℚ`-Linear Combinations and Infinite Product Cube -/

section ProductCube

/-- Evaluate a formal `ℚ`-linear combination of elements of `e : ℕ → B`. -/
private def evalQLin {B : Type*} [AddCommGroup B] [Module ℝ B] (e : ℕ → B) :
    List (ℚ × ℕ) → B
  | [] => 0
  | (q, k) :: l => (q : ℝ) • e k + evalQLin e l

private lemma evalQLin_append {B : Type*} [AddCommGroup B] [Module ℝ B] (e : ℕ → B)
    (l₁ l₂ : List (ℚ × ℕ)) :
    evalQLin e (l₁ ++ l₂) = evalQLin e l₁ + evalQLin e l₂ := by
  induction l₁ with
  | nil => simp [evalQLin]
  | cons p l ih => rcases p with ⟨q, k⟩; simp [evalQLin, ih, add_assoc]

private lemma evalQLin_smul {B : Type*} [AddCommGroup B] [Module ℝ B] (e : ℕ → B)
    (r : ℚ) (l : List (ℚ × ℕ)) :
    evalQLin e (l.map fun p ↦ (r * p.1, p.2)) = (r : ℝ) • evalQLin e l := by
  induction l with
  | nil => simp [evalQLin]
  | cons p l ih =>
    rcases p with ⟨q, k⟩
    simp [evalQLin, ih, smul_add, smul_smul]

private def maxIdx (l : List (ℚ × ℕ)) : ℕ :=
  l.foldr (fun p acc ↦ max p.2 acc) 0

private lemma snd_le_maxIdx {l : List (ℚ × ℕ)} {p : ℚ × ℕ} (hp : p ∈ l) : p.2 ≤ maxIdx l := by
  induction l with
  | nil => cases hp
  | cons a t ih =>
    simp only [maxIdx, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Clamping a real number to `[0, 1]`. -/
private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma abs_clamp01_le_one (t : ℝ) : |clamp01 t| ≤ 1 := by
  dsimp only [clamp01]
  exact abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min 1 t)],
    max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : clamp01 t = t := by
  simp only [clamp01, min_eq_right ht.2.le, max_eq_right ht.1.le]

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Lebesgue measure restricted to `[0, 1]` (a probability measure on `ℝ`). -/
private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure, Real.volume_Icc]

/-- Infinite product probability measure on `ℕ → ℝ` with marginals uniform on `[0, 1]`. -/
private noncomputable def infiniteCubeMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unitIntervalMeasure)

private lemma isProbabilityMeasure_infiniteCubeMeasure :
    IsProbabilityMeasure infiniteCubeMeasure := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  dsimp only [infiniteCubeMeasure]
  infer_instance

private lemma ae_mem_Ioo_unitIntervalMeasure :
    ∀ᵐ t : ℝ ∂unitIntervalMeasure, t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬ t ∈ Ioo (0 : ℝ) 1} ∩ Icc (0 : ℝ) 1 = {0, 1} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnot, h0, h1⟩
      by_contra hne
      push Not at hne
      exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
    · rintro (rfl | rfl) <;> simp
  rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Icc, hsub]
  exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume

/-- Measurable splitting `(ℕ → ℝ) ≃ᵐ (Fin (N + 1) → ℝ) × (ℕ → ℝ)`. -/
private def splitNatEquiv (N : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin (N + 1) → ℝ) × (ℕ → ℝ) where
  toFun ω := (fun i : Fin (N + 1) ↦ ω i, fun k : ℕ ↦ ω (k + (N + 1)))
  invFun p n := if h : n < N + 1 then p.1 ⟨n, h⟩ else p.2 (n - (N + 1))
  left_inv ω := by
    funext n
    by_cases h : n < N + 1
    · simp [h]
    · simp [h, Nat.sub_add_cancel (not_lt.mp h)]
  right_inv p := by
    rcases p with ⟨u, τ⟩
    ext i
    · simp [i.isLt]
    · simp [show ¬ (i + (N + 1) < N + 1) by omega]
  measurable_toFun := by
    have h1 : Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin (N + 1) ↦ ω i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
    have h2 : Measurable (fun ω : ℕ → ℝ ↦ fun k : ℕ ↦ ω (k + (N + 1))) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + (N + 1))
    exact h1.prodMk h2
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    change Measurable fun p : (Fin (N + 1) → ℝ) × (ℕ → ℝ) ↦
      if h : n < N + 1 then p.1 ⟨n, h⟩ else p.2 (n - (N + 1))
    by_cases h : n < N + 1
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨n, h⟩ : Fin (N + 1))).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (n - (N + 1))).comp measurable_snd

private lemma splitNatEquiv_symm_apply (N : ℕ) (p : (Fin (N + 1) → ℝ) × (ℕ → ℝ)) (n : ℕ) :
    (splitNatEquiv N).symm p n = if h : n < N + 1 then p.1 ⟨n, h⟩ else p.2 (n - (N + 1)) := rfl

private lemma measurePreserving_splitNatEquiv (N : ℕ) :
    MeasurePreserving (splitNatEquiv N) infiniteCubeMeasure
      ((Measure.pi fun _ : Fin (N + 1) ↦ unitIntervalMeasure).prod infiniteCubeMeasure) := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have : IsProbabilityMeasure infiniteCubeMeasure := isProbabilityMeasure_infiniteCubeMeasure
  have hsymm :
      ((Measure.pi fun _ : Fin (N + 1) ↦ unitIntervalMeasure).prod infiniteCubeMeasure).map
        (splitNatEquiv N).symm = infiniteCubeMeasure := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ unitIntervalMeasure) fun s t ht ↦ ?_
    rw [Measure.map_apply (splitNatEquiv N).symm.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let t₁ : Fin (N + 1) → Set ℝ := fun i ↦ if (i : ℕ) ∈ s then t i else Set.univ
    let s₂ : Finset ℕ := (s.filter fun n ↦ ¬ n < N + 1).image (fun n ↦ n - (N + 1))
    have hpre : (splitNatEquiv N).symm ⁻¹' ((s : Set ℕ).pi t) =
        (Set.univ.pi t₁) ×ˢ ((s₂ : Set ℕ).pi fun k ↦ t (k + (N + 1))) := by
      ext ⟨u, τ⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        forall_true_left, splitNatEquiv_symm_apply]
      constructor
      · intro h
        refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
        · by_cases hi : (i : ℕ) ∈ s
          · have hlt : (i : ℕ) < N + 1 := i.isLt
            simpa [t₁, hi, hlt] using h i hi
          · simp [t₁, hi]
        · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hns, hnle⟩ := Finset.mem_filter.mp hn
          have hsub : n - (N + 1) + (N + 1) = n := Nat.sub_add_cancel (not_lt.mp hnle)
          have h1 := h n hns
          simp only [hnle, ↓reduceDIte] at h1
          rwa [hsub]
      · rintro ⟨h1, h2⟩ n hns
        by_cases hn : n < N + 1
        · simp only [hn, ↓reduceDIte]
          simpa [t₁, hns] using h1 ⟨n, hn⟩
        · simp only [hn, ↓reduceDIte]
          have hmem : n - (N + 1) ∈ s₂ :=
            Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hns, hn⟩, rfl⟩
          have hsub : n - (N + 1) + (N + 1) = n := Nat.sub_add_cancel (not_lt.mp hn)
          simpa [hsub] using h2 (n - (N + 1)) hmem
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    dsimp only [infiniteCubeMeasure]
    rw [Measure.infinitePi_pi _ (fun k _ ↦ ht (k + (N + 1)))]
    have hprod₁ : (∏ i : Fin (N + 1), unitIntervalMeasure (t₁ i)) =
        ∏ n ∈ s.filter (· < N + 1), unitIntervalMeasure (t n) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (N + 1) ↦ (i : ℕ) ∈ s)]
      have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ (i : ℕ) ∉ s),
          unitIntervalMeasure (t₁ i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [t₁, (Finset.mem_filter.mp hi).2]
      rw [hrest, mul_one]
      refine Finset.prod_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        obtain ⟨hns, hlt⟩ := Finset.mem_filter.mp hn
        exact ⟨⟨n, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns⟩, rfl⟩
      · intro i hi; simp [t₁, (Finset.mem_filter.mp hi).2]
    have hprod₂ : (∏ k ∈ s₂, unitIntervalMeasure (t (k + (N + 1)))) =
        ∏ n ∈ s.filter (fun n ↦ ¬ n < N + 1), unitIntervalMeasure (t n) := by
      refine Finset.prod_bij (fun k _ ↦ k + (N + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        rwa [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hn).2)]
      · intro k₁ _ k₂ _ h; omega
      · intro n hn
        exact ⟨n - (N + 1), Finset.mem_image.mpr ⟨n, hn, rfl⟩,
          Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hn).2)⟩
      · intro _ _; rfl
    rw [hprod₁, hprod₂, Finset.prod_filter_mul_prod_filter_not]
  refine ⟨(splitNatEquiv N).measurable, ?_⟩
  exact (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq (splitNatEquiv N)).mpr hsymm.symm

private lemma ae_mem_Ioo_infiniteCubeMeasure :
    ∀ᵐ ω : ℕ → ℝ ∂infiniteCubeMeasure, ∀ k : ℕ, ω k ∈ Ioo (0 : ℝ) 1 := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  rw [ae_all_iff]
  intro k
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ unitIntervalMeasure) k).quasiMeasurePreserving.ae ae_mem_Ioo_unitIntervalMeasure

private lemma pi_unitIntervalMeasure_le_volume (N : ℕ) :
    Measure.pi (fun _ : Fin (N + 1) ↦ unitIntervalMeasure) ≤
      (volume : Measure (Fin (N + 1) → ℝ)) := by
  have h : Measure.pi (fun _ : Fin (N + 1) ↦ unitIntervalMeasure) =
      (volume : Measure (Fin (N + 1) → ℝ)).restrict (Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1) :=
    (Measure.restrict_pi_pi (fun _ : Fin (N + 1) ↦ (volume : Measure ℝ))
      (fun _ ↦ Icc (0 : ℝ) 1)).symm
  rw [h]
  exact Measure.restrict_le_self

private lemma tendsto_inv_nat_add_one_nhdsWithin :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
    Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩

private lemma measurableSet_deriv_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {g₁ g₂ g₁₂ : Ω → ℝ → ℂ}
    (hg₁_cont : ∀ ω, Continuous (g₁ ω)) (hg₂_cont : ∀ ω, Continuous (g₂ ω))
    (hg₁₂_cont : ∀ ω, Continuous (g₁₂ ω))
    (hg₁_meas : ∀ t : ℝ, Measurable (fun ω ↦ g₁ ω t))
    (hg₂_meas : ∀ t : ℝ, Measurable (fun ω ↦ g₂ ω t))
    (hg₁₂_meas : ∀ t : ℝ, Measurable (fun ω ↦ g₁₂ ω t)) :
    MeasurableSet {ω : Ω | DifferentiableAt ℝ (g₁ ω) 0 ∧ DifferentiableAt ℝ (g₂ ω) 0 ∧
      DifferentiableAt ℝ (g₁₂ ω) 0 ∧ deriv (g₁₂ ω) 0 = deriv (g₁ ω) 0 + deriv (g₂ ω) 0} := by
  let D : Set Ω := {ω | DifferentiableAt ℝ (g₁ ω) 0} ∩
    {ω | DifferentiableAt ℝ (g₂ ω) 0} ∩ {ω | DifferentiableAt ℝ (g₁₂ ω) 0}
  have hD_meas : MeasurableSet D :=
    ((Complex.measurableSet_differentiableAt_zero_of_continuous hg₁_cont hg₁_meas).inter
      (Complex.measurableSet_differentiableAt_zero_of_continuous hg₂_cont hg₂_meas)).inter
      (Complex.measurableSet_differentiableAt_zero_of_continuous hg₁₂_cont hg₁₂_meas)
  let seq (n : ℕ) (ω : Ω) : ℂ :=
    ((n + 1 : ℝ) : ℂ) * ((g₁₂ ω ((n + 1 : ℝ)⁻¹) - g₁₂ ω 0) -
      (g₁ ω ((n + 1 : ℝ)⁻¹) - g₁ ω 0) - (g₂ ω ((n + 1 : ℝ)⁻¹) - g₂ ω 0))
  let E : Set Ω := ⋂ k : ℕ, ⋃ M : ℕ, ⋂ n : ℕ, ⋂ (_ : M ≤ n),
    {ω : Ω | ‖seq n ω‖ ≤ ((k + 1 : ℝ))⁻¹}
  have hE_meas : MeasurableSet E := by
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    refine measurableSet_le ?_ measurable_const
    exact (measurable_const.mul ((((hg₁₂_meas _).sub (hg₁₂_meas 0)).sub
      ((hg₁_meas _).sub (hg₁_meas 0))).sub ((hg₂_meas _).sub (hg₂_meas 0)))).norm
  suffices hEq : {ω : Ω | DifferentiableAt ℝ (g₁ ω) 0 ∧ DifferentiableAt ℝ (g₂ ω) 0 ∧
      DifferentiableAt ℝ (g₁₂ ω) 0 ∧ deriv (g₁₂ ω) 0 = deriv (g₁ ω) 0 + deriv (g₂ ω) 0} =
      D ∩ E by
    rw [hEq]; exact hD_meas.inter hE_meas
  ext ω
  have hslope_lim (g : ℝ → ℂ) (hg : DifferentiableAt ℝ g 0) :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) * (g ((n + 1 : ℝ)⁻¹) - g 0))
        atTop (𝓝 (deriv g 0)) := by
    refine (hg.hasDerivAt.tendsto_slope_zero.comp
      tendsto_inv_nat_add_one_nhdsWithin).congr fun n ↦ ?_
    simp [Function.comp_apply, zero_add, Complex.real_smul, Complex.ofReal_inv]
  constructor
  · rintro ⟨h1, h2, h12, heq⟩
    refine ⟨⟨⟨h1, h2⟩, h12⟩, ?_⟩
    simp only [E, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    intro k
    have hlim : Tendsto (fun n : ℕ ↦ ‖seq n ω‖) atTop
        (𝓝 ‖deriv (g₁₂ ω) 0 - deriv (g₁ ω) 0 - deriv (g₂ ω) 0‖) := by
      refine (((hslope_lim (g₁₂ ω) h12).sub (hslope_lim (g₁ ω) h1)).sub
        (hslope_lim (g₂ ω) h2)).norm.congr fun n ↦ ?_
      simp only [seq]; ring_nf
    rw [heq, add_sub_cancel_left, sub_self, norm_zero] at hlim
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ((k + 1 : ℝ))⁻¹ (inv_pos.mpr (by positivity))
    refine ⟨M, fun n hn ↦ ?_⟩
    have := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  · rintro ⟨⟨⟨h1, h2⟩, h12⟩, hE⟩
    refine ⟨h1, h2, h12, ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ ‖seq n ω‖) atTop
        (𝓝 ‖deriv (g₁₂ ω) 0 - deriv (g₁ ω) 0 - deriv (g₂ ω) 0‖) := by
      refine (((hslope_lim (g₁₂ ω) h12).sub (hslope_lim (g₁ ω) h1)).sub
        (hslope_lim (g₂ ω) h2)).norm.congr fun n ↦ ?_
      simp only [seq]; ring_nf
    have hnorm0 : ‖deriv (g₁₂ ω) 0 - deriv (g₁ ω) 0 - deriv (g₂ ω) 0‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra! hpos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      simp only [E, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] at hE
      obtain ⟨M, hM⟩ := hE k
      have hle := le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ hM n hn⟩)
      linarith [show (1 : ℝ) / ((k : ℝ) + 1) = ((k + 1 : ℝ))⁻¹ by rw [one_div]]
    linear_combination norm_eq_zero.mp hnorm0

end ProductCube

/-! ### 2. Rademacher Differentiation on the Cube and Complex Line Slices -/

section ComplexLineProof

/-- Finite-dimensional Rademacher differentiation on the first `N + 1` coordinates of the infinite
product cube for two formal `ℚ`-linear combinations `l₁, l₂` supported below `N + 1`. -/
private lemma ae_deriv_add_on_cube {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {F : B → ℂ} (hF : IsAdditiveSpectral F) (e : ℕ → B) (he_norm : ∀ k, ‖e k‖ ≤ 1)
    (c : ℕ → ℝ) (hc_pos : ∀ k, 0 < c k) (hc_sum : Summable c) (x₀ : B)
    (N : ℕ) (l₁ l₂ : List (ℚ × ℕ)) (hl₁ : ∀ p ∈ l₁, p.2 < N + 1) (hl₂ : ∀ p ∈ l₂, p.2 < N + 1) :
    let Φ : (ℕ → ℝ) → B := fun ω ↦ ∑' k : ℕ, (c k * clamp01 (ω k)) • e k
    ∀ᵐ ω : ℕ → ℝ ∂infiniteCubeMeasure,
      DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₁)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₂)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e (l₁ ++ l₂))) 0 ∧
      deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e (l₁ ++ l₂))) 0 =
        deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₁)) 0 +
        deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₂)) 0 := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have : IsProbabilityMeasure infiniteCubeMeasure := isProbabilityMeasure_infiniteCubeMeasure
  intro Φ
  have hΦ_term (ω : ℕ → ℝ) (k : ℕ) : ‖(c k * clamp01 (ω k)) • e k‖ ≤ c k := by
    have hc_nn : 0 ≤ c k := (hc_pos k).le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos k)]
    calc c k * |clamp01 (ω k)| * ‖e k‖ ≤ c k * 1 * 1 := by
          gcongr
          · exact abs_clamp01_le_one (ω k)
          · exact he_norm k
      _ = c k := by ring
  have hΦ_cont : Continuous Φ :=
    continuous_tsum (fun k ↦ (continuous_const.mul
      (continuous_clamp01.comp (continuous_apply k))).smul continuous_const)
      hc_sum (fun k ω ↦ hΦ_term ω k)
  let S_good : Set (ℕ → ℝ) := {ω |
    DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₁)) 0 ∧
    DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₂)) 0 ∧
    DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e (l₁ ++ l₂))) 0 ∧
    deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e (l₁ ++ l₂))) 0 =
      deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₁)) 0 +
      deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₂)) 0}
  have hS_meas : MeasurableSet S_good :=
    measurableSet_deriv_add_eq
      (fun ω ↦ hF.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun ω ↦ hF.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun ω ↦ hF.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun t ↦
        (hF.continuous.comp ((continuous_const.add hΦ_cont).add continuous_const)).measurable)
      (fun t ↦
        (hF.continuous.comp ((continuous_const.add hΦ_cont).add continuous_const)).measurable)
      (fun t ↦
        (hF.continuous.comp ((continuous_const.add hΦ_cont).add continuous_const)).measurable)
  let lin : (Fin (N + 1) → ℝ) →ₗ[ℝ] B :=
    { toFun := fun u ↦ ∑ i : Fin (N + 1), (c i * u i) • e i
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf }
  have hvec (l : List (ℚ × ℕ)) (hl : ∀ p ∈ l, p.2 < N + 1) :
      ∃ w : Fin (N + 1) → ℝ, lin w = evalQLin e l := by
    induction l with
    | nil => exact ⟨0, by simp [evalQLin]⟩
    | cons p t ih =>
      obtain ⟨wt, hwt⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
      have hp : p.2 < N + 1 := hl p (List.mem_cons_self ..)
      let i₀ : Fin (N + 1) := ⟨p.2, hp⟩
      let wp : Fin (N + 1) → ℝ := fun i ↦ if i = i₀ then (p.1 : ℝ) / c i₀ else 0
      have hwp : lin wp = (p.1 : ℝ) • e p.2 := by
        dsimp only [lin, LinearMap.coe_mk, AddHom.coe_mk, wp]
        rw [Finset.sum_eq_single i₀]
        · simp [i₀, mul_div_cancel₀ _ (hc_pos p.2).ne']
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      exact ⟨wp + wt, by rw [map_add, hwp, hwt]; rfl⟩
  obtain ⟨w₁, hw₁⟩ := hvec l₁ hl₁
  obtain ⟨w₂, hw₂⟩ := hvec l₂ hl₂
  have hw₁₂ : lin (w₁ + w₂) = evalQLin e (l₁ ++ l₂) := by
    rw [map_add, hw₁, hw₂, evalQLin_append]
  have hswap_meas : MeasurableSet (Prod.swap ⁻¹' ((splitNatEquiv N).symm ⁻¹' S_good)) :=
    measurable_swap ((splitNatEquiv N).symm.measurable hS_meas)
  have hswap_ae : ∀ᵐ q : (ℕ → ℝ) × (Fin (N + 1) → ℝ) ∂
      (infiniteCubeMeasure.prod (Measure.pi fun _ : Fin (N + 1) ↦ unitIntervalMeasure)),
      q.swap ∈ (splitNatEquiv N).symm ⁻¹' S_good := by
    rw [Measure.ae_prod_iff_ae_ae hswap_meas]
    refine Eventually.of_forall fun τ ↦ ?_
    let tail_τ : B := ∑' k : ℕ, (c (k + (N + 1)) * clamp01 (τ k)) • e (k + (N + 1))
    let g : (Fin (N + 1) → ℝ) → ℂ := fun u ↦ F (x₀ + lin u + tail_τ)
    let K : NNReal := ‖lin.toContinuousLinearMap‖₊
    have hK : LipschitzWith K lin := lin.toContinuousLinearMap.lipschitzWith
    have hg_lip : LipschitzWith K g := by
      have hshift : LipschitzWith K (fun u ↦ x₀ + lin u + tail_τ) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by
          have hsub : (x₀ + lin u + tail_τ) - (x₀ + lin v + tail_τ) = lin u - lin v := by abel
          simpa [dist_eq_norm, hsub] using hK.dist_le_mul u v
      simpa only [one_mul, Function.comp_def] using hF.lipschitzWith.comp hshift
    have hdiff_ae : ∀ᵐ u : Fin (N + 1) → ℝ ∂
        (Measure.pi fun _ : Fin (N + 1) ↦ unitIntervalMeasure), DifferentiableAt ℝ g u :=
      ae_mono (pi_unitIntervalMeasure_le_volume N) hg_lip.ae_differentiableAt
    have hIoo_ae : ∀ᵐ u : Fin (N + 1) → ℝ ∂
        (Measure.pi fun _ : Fin (N + 1) ↦ unitIntervalMeasure),
        ∀ i : Fin (N + 1), u i ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro i
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (N + 1) ↦ unitIntervalMeasure) i)
        |>.quasiMeasurePreserving.ae ae_mem_Ioo_unitIntervalMeasure
    filter_upwards [hdiff_ae, hIoo_ae] with u hu_diff hu_Ioo
    let ω : ℕ → ℝ := (splitNatEquiv N).symm (u, τ)
    have hω_eq : x₀ + Φ ω = x₀ + lin u + tail_τ := by
      have hsplit : Φ ω = (∑ i : Fin (N + 1), (c i * clamp01 (ω i)) • e i) +
          ∑' k : ℕ, (c (k + (N + 1)) * clamp01 (ω (k + (N + 1)))) • e (k + (N + 1)) := by
        dsimp only [Φ]
        rw [← (Summable.of_norm_bounded hc_sum (hΦ_term ω)).sum_add_tsum_nat_add (N + 1),
          ← Fin.sum_univ_eq_sum_range]
      rw [hsplit]
      have h1 : (∑ i : Fin (N + 1), (c i * clamp01 (ω i)) • e i) = lin u := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : (i : ℕ) < N + 1 := i.isLt
        have hωi : ω i = u i := by simp [ω, splitNatEquiv_symm_apply, hlt]
        rw [hωi, clamp01_eq_of_mem_Ioo (hu_Ioo i)]
      have h2 : (∑' k : ℕ, (c (k + (N + 1)) * clamp01 (ω (k + (N + 1)))) •
          e (k + (N + 1))) = tail_τ := by
        congr 1; funext k
        have hωk : ω (k + (N + 1)) = τ k := by
          simp [ω, splitNatEquiv_symm_apply, show ¬ (k + (N + 1) < N + 1) by omega]
        rw [hωk]
      rw [h1, h2, add_assoc]
    have hline (w : Fin (N + 1) → ℝ) (v : B) (hw : lin w = v) :
        HasDerivAt (fun t : ℝ ↦ F (x₀ + Φ ω + t • v)) (fderiv ℝ g u w) 0 := by
      have hfn : (fun t : ℝ ↦ F (x₀ + Φ ω + t • v)) = fun t : ℝ ↦ g (u + t • w) := by
        funext t
        dsimp only [g]
        rw [map_add, map_smul, hw, hω_eq]
        congr 1; abel
      rw [hfn]
      have hcurve : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add u
      have hgf : HasFDerivAt g (fderiv ℝ g u) (u + (0 : ℝ) • w) := by
        simpa using hu_diff.hasFDerivAt
      simpa only [Function.comp_def] using hgf.comp_hasDerivAt 0 hcurve
    have hd₁ := hline w₁ (evalQLin e l₁) hw₁
    have hd₂ := hline w₂ (evalQLin e l₂) hw₂
    have hd₁₂ := hline (w₁ + w₂) (evalQLin e (l₁ ++ l₂)) hw₁₂
    dsimp only [Set.mem_preimage, Prod.swap_prod_mk]
    refine ⟨hd₁.differentiableAt, hd₂.differentiableAt, hd₁₂.differentiableAt, ?_⟩
    rw [hd₁₂.deriv, hd₁.deriv, hd₂.deriv, map_add]
  have hpre_ae := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap_ae
  have hback := (measurePreserving_splitNatEquiv N).quasiMeasurePreserving.ae hpre_ae
  filter_upwards [hback] with ω hω
  have hω' : ω ∈ S_good := by simpa using hω
  exact hω'

/-- Pointwise Cauchy–Riemann at a point `p : B` where directional derivatives along `evalQLin e`
exist and are additive: extending continuously to `B →ₗ[ℝ] ℂ` and applying
`algHom_of_isRealLinear_mem_spectrum` yields `D(e 1) = I * D(e 0)`. -/
private lemma cauchyRiemann_at_point {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {F : B → ℂ} (hF : IsAdditiveSpectral F)
    (e : ℕ → B) (he1 : e 1 = Complex.I • e 0) (he_dense : Dense (Set.range (evalQLin e)))
    (p : B)
    (hp : ∀ l₁ l₂ : List (ℚ × ℕ),
      DifferentiableAt ℝ (fun t : ℝ ↦ F (p + t • evalQLin e l₁)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ F (p + t • evalQLin e l₂)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ F (p + t • evalQLin e (l₁ ++ l₂))) 0 ∧
      deriv (fun t : ℝ ↦ F (p + t • evalQLin e (l₁ ++ l₂))) 0 =
        deriv (fun t : ℝ ↦ F (p + t • evalQLin e l₁)) 0 +
        deriv (fun t : ℝ ↦ F (p + t • evalQLin e l₂)) 0) :
    deriv (fun t : ℝ ↦ F (p + t • e 1)) 0 =
      Complex.I * deriv (fun s : ℝ ↦ F (p + s • e 0)) 0 := by
  let Q : Set B := Set.range (evalQLin e)
  let D₀ : Q → ℂ := fun v ↦ deriv (fun t : ℝ ↦ F (p + t • (v : B))) 0
  have hQ_add {a b : B} (ha : a ∈ Q) (hb : b ∈ Q) : a + b ∈ Q := by
    rcases ha with ⟨l₁, rfl⟩; rcases hb with ⟨l₂, rfl⟩
    exact ⟨l₁ ++ l₂, evalQLin_append e l₁ l₂⟩
  have hQ_smul (q : ℚ) {a : B} (ha : a ∈ Q) : (q : ℝ) • a ∈ Q := by
    rcases ha with ⟨l, rfl⟩
    exact ⟨l.map fun r ↦ (q * r.1, r.2), evalQLin_smul e q l⟩
  have hQ_neg {a : B} (ha : a ∈ Q) : -a ∈ Q := by
    simpa using hQ_smul (-1) ha
  have hD_diff (v : Q) : DifferentiableAt ℝ (fun t : ℝ ↦ F (p + t • (v : B))) 0 := by
    obtain ⟨l, hl⟩ := v.2
    rw [← hl]
    exact (hp l []).1
  have hD_add (v₁ v₂ : Q) : D₀ ⟨(v₁ : B) + (v₂ : B), hQ_add v₁.2 v₂.2⟩ = D₀ v₁ + D₀ v₂ := by
    obtain ⟨l₁, hl₁⟩ := v₁.2
    obtain ⟨l₂, hl₂⟩ := v₂.2
    have hsum : evalQLin e (l₁ ++ l₂) = (v₁ : B) + (v₂ : B) := by
      rw [evalQLin_append, hl₁, hl₂]
    simpa only [D₀, hl₁, hl₂, hsum] using (hp l₁ l₂).2.2.2
  have hD_smul_real (r : ℝ) (v : B) (hd : DifferentiableAt ℝ (fun t : ℝ ↦ F (p + t • v)) 0) :
      deriv (fun t : ℝ ↦ F (p + t • (r • v))) 0 =
        (r : ℂ) * deriv (fun t : ℝ ↦ F (p + t • v)) 0 := by
    have hcomp : (fun t : ℝ ↦ F (p + t • (r • v))) =
        (fun s : ℝ ↦ F (p + s • v)) ∘ (fun t : ℝ ↦ t * r) := by
      funext t; simp [smul_smul]
    rw [hcomp]
    have hmul : HasDerivAt (fun t : ℝ ↦ t * r) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
    have hchain := (by simpa using hd.hasDerivAt : HasDerivAt (fun s : ℝ ↦ F (p + s • v))
      (deriv (fun s : ℝ ↦ F (p + s • v)) 0) (0 * r)).scomp (0 : ℝ) hmul
    simpa [Complex.real_smul, mul_comm] using hchain.deriv
  have hD_sub (v₁ v₂ : Q) :
      D₀ ⟨(v₁ : B) - (v₂ : B), by rw [sub_eq_add_neg]; exact hQ_add v₁.2 (hQ_neg v₂.2)⟩ =
        D₀ v₁ - D₀ v₂ := by
    have hneg : D₀ ⟨-(v₂ : B), hQ_neg v₂.2⟩ = -D₀ v₂ := by
      simpa [D₀] using hD_smul_real (-1) (v₂ : B) (hD_diff v₂)
    have h1 := hD_add v₁ ⟨-(v₂ : B), hQ_neg v₂.2⟩
    rw [hneg] at h1
    simpa [sub_eq_add_neg] using h1
  have hD_norm_le (v : Q) : ‖D₀ v‖ ≤ ‖(v : B)‖ := by
    have hlip : LipschitzWith ‖(v : B)‖₊ (fun t : ℝ ↦ F (p + t • (v : B))) := by
      have hl : LipschitzWith ‖(v : B)‖₊ (fun t : ℝ ↦ p + t • (v : B)) :=
        LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
          have hsub : (p + t₁ • (v : B)) - (p + t₂ • (v : B)) = (t₁ - t₂) • (v : B) := by
            rw [sub_smul]; abel
          simp [dist_eq_norm, hsub, norm_smul, mul_comm]
      simpa only [one_mul, Function.comp_def] using hF.lipschitzWith.comp hl
    simpa [D₀] using norm_deriv_le_of_lipschitz hlip
  have hD_lip : LipschitzWith 1 D₀ :=
    LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
      simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← hD_sub v₁ v₂]
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        hD_norm_le ⟨(v₁ : B) - (v₂ : B), by rw [sub_eq_add_neg]; exact hQ_add v₁.2 (hQ_neg v₂.2)⟩
  have hD_spec (v : Q) : D₀ v ∈ spectrum ℂ (v : B) := by
    have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (F (p + t • (v : B)) - F p))
        (𝓝[≠] (0 : ℝ)) (𝓝 (D₀ v)) := by
      refine (hD_diff v).hasDerivAt.tendsto_slope_zero.congr fun t ↦ ?_
      simp [zero_add, Complex.real_smul, Complex.ofReal_inv]
    refine (spectrum.isClosed (v : B)).mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hsp : F (p + t • (v : B)) - F p ∈ spectrum ℂ (t • (v : B)) := by
      simpa only [add_sub_cancel_left] using hF.sub_mem_spectrum (p + t • (v : B)) p
    intro hu
    have ht_unit : IsUnit (algebraMap ℂ B (t : ℂ)) :=
      (IsUnit.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht)).map (algebraMap ℂ B)
    have hprod : algebraMap ℂ B (t : ℂ) *
        (algebraMap ℂ B ((t : ℂ)⁻¹ * (F (p + t • (v : B)) - F p)) - (v : B)) =
        algebraMap ℂ B (F (p + t • (v : B)) - F p) - t • (v : B) := by
      rw [mul_sub, ← map_mul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht),
        one_mul, ← Algebra.smul_def, Complex.coe_smul]
    exact (spectrum.mem_iff.mp hsp) (hprod ▸ ht_unit.mul hu)
  let Lfun : B → ℂ := he_dense.extend D₀
  have hL_cont : Continuous Lfun :=
    (he_dense.uniformContinuous_extend hD_lip.uniformContinuous).continuous
  have hL_eq (v : Q) : Lfun (v : B) = D₀ v := he_dense.extend_of_ind hD_lip.uniformContinuous v
  have hL_add (a b : B) : Lfun (a + b) = Lfun a + Lfun b := by
    have hfun :
        (fun q : B × B ↦ Lfun (q.1 + q.2)) = (fun q : B × B ↦ Lfun q.1 + Lfun q.2) := by
      refine Continuous.ext_on (he_dense.prod he_dense) (hL_cont.comp continuous_add)
        ((hL_cont.comp continuous_fst).add (hL_cont.comp continuous_snd)) ?_
      rintro ⟨a', b'⟩ ⟨ha', hb'⟩
      have h1 := hL_eq ⟨a', ha'⟩
      have h2 := hL_eq ⟨b', hb'⟩
      have h12 := hL_eq ⟨a' + b', hQ_add ha' hb'⟩
      dsimp only at h1 h2 h12 ⊢
      rw [h1, h2, h12, hD_add ⟨a', ha'⟩ ⟨b', hb'⟩]
    exact congrFun hfun (a, b)
  have hL_rsmul (r : ℝ) (b : B) : Lfun (r • b) = (r : ℂ) * Lfun b := by
    have hL_qsmul (q : ℚ) : Lfun ((q : ℝ) • b) = ((q : ℝ) : ℂ) * Lfun b := by
      have hfun :
          (fun x : B ↦ Lfun ((q : ℝ) • x)) = (fun x : B ↦ ((q : ℝ) : ℂ) * Lfun x) := by
        refine Continuous.ext_on he_dense (hL_cont.comp (continuous_const_smul (q : ℝ)))
          (continuous_const.mul hL_cont) ?_
        intro x hx
        have h1 := hL_eq ⟨x, hx⟩
        have h2 := hL_eq ⟨(q : ℝ) • x, hQ_smul q hx⟩
        dsimp only at h1 h2 ⊢
        rw [h1, h2]
        exact hD_smul_real (q : ℝ) x (hD_diff ⟨x, hx⟩)
      exact congrFun hfun b
    have hfun : (fun t : ℝ ↦ Lfun (t • b)) = (fun t : ℝ ↦ (t : ℂ) * Lfun b) := by
      refine Rat.denseRange_cast.equalizer (hL_cont.comp (continuous_id.smul continuous_const))
        (Complex.continuous_ofReal.mul continuous_const) (funext fun q ↦ hL_qsmul q)
    exact congrFun hfun r
  let L : B →ₗ[ℝ] ℂ :=
    { toFun := Lfun
      map_add' := hL_add
      map_smul' := fun r b ↦ by simp [hL_rsmul r b, Complex.real_smul] }
  have hL_spec (b : B) : L b ∈ spectrum ℂ b := by
    by_contra hnot
    have hunit : IsUnit (algebraMap ℂ B (Lfun b) - b) := not_not.mp hnot
    have halg : Continuous (fun x : B ↦ algebraMap ℂ B (Lfun x)) :=
      (hL_cont.smul (continuous_const : Continuous fun _ : B ↦ (1 : B))).congr fun x ↦
        (Algebra.algebraMap_eq_smul_one (Lfun x)).symm
    have hopen : IsOpen {x : B | IsUnit (algebraMap ℂ B (Lfun x) - x)} :=
      Units.isOpen.preimage (halg.sub continuous_id)
    obtain ⟨v, hv_unit, hv_mem⟩ := he_dense.inter_open_nonempty _ hopen ⟨b, hunit⟩
    have hv_spec : Lfun v ∈ spectrum ℂ v := by
      rw [show Lfun v = D₀ ⟨v, hv_mem⟩ from hL_eq ⟨v, hv_mem⟩]
      exact hD_spec ⟨v, hv_mem⟩
    exact hv_spec hv_unit
  obtain ⟨ψ, hψ⟩ := algHom_of_isRealLinear_mem_spectrum L hL_spec
  have he0_mem : e 0 ∈ Q := ⟨[(1, 0)], by simp [evalQLin]⟩
  have he1_mem : e 1 ∈ Q := ⟨[(1, 1)], by simp [evalQLin]⟩
  have hL0 : L (e 0) = D₀ ⟨e 0, he0_mem⟩ := hL_eq ⟨e 0, he0_mem⟩
  have hL1 : L (e 1) = D₀ ⟨e 1, he1_mem⟩ := hL_eq ⟨e 1, he1_mem⟩
  calc deriv (fun t : ℝ ↦ F (p + t • e 1)) 0
      = L (e 1) := hL1.symm
    _ = ψ (Complex.I • e 0) := by rw [he1, hψ]
    _ = Complex.I * ψ (e 0) := by simp
    _ = Complex.I * L (e 0) := by rw [← hψ]
    _ = Complex.I * deriv (fun s : ℝ ↦ F (p + s • e 0)) 0 := by rw [hL0]

/-- For a fixed `ε > 0`, there is a tail perturbation `tail : B` with `‖tail‖ ≤ ε` such that
`z ↦ F (x₀ + z • e 0 + tail)` is holomorphic on `Ioo 0 1 ×ℂ Ioo 0 1`. -/
private lemma exists_tail_differentiableOn_unitSquare {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {F : B → ℂ} (hF : IsAdditiveSpectral F)
    (e : ℕ → B) (he_norm : ∀ k, ‖e k‖ ≤ 1) (he1 : e 1 = Complex.I • e 0)
    (he_dense : Dense (Set.range (evalQLin e))) (x₀ : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ tail : B, ‖tail‖ ≤ ε ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ F (x₀ + z • e 0 + tail))
        (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have : IsProbabilityMeasure infiniteCubeMeasure := isProbabilityMeasure_infiniteCubeMeasure
  let c : ℕ → ℝ := fun k ↦ if k < 2 then 1 else ε * (2 : ℝ)⁻¹ ^ k
  have hc_pos (k : ℕ) : 0 < c k := by dsimp only [c]; split_ifs <;> positivity
  have hc_sum : Summable c := by
    have hgeom : Summable (fun k : ℕ ↦ ε * (2 : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ε
    refine hgeom.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    dsimp only [c]
    rw [ite_eq_right_iff.mpr (by omega)]
  let Φ : (ℕ → ℝ) → B := fun ω ↦ ∑' k : ℕ, (c k * clamp01 (ω k)) • e k
  have hΦ_term (ω : ℕ → ℝ) (k : ℕ) : ‖(c k * clamp01 (ω k)) • e k‖ ≤ c k := by
    have hc_nn : 0 ≤ c k := (hc_pos k).le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos k)]
    calc c k * |clamp01 (ω k)| * ‖e k‖ ≤ c k * 1 * 1 := by
          gcongr
          · exact abs_clamp01_le_one (ω k)
          · exact he_norm k
      _ = c k := by ring
  have hae_all : ∀ᵐ ω : ℕ → ℝ ∂infiniteCubeMeasure,
      (∀ k : ℕ, ω k ∈ Ioo (0 : ℝ) 1) ∧
      ∀ l₁ l₂ : List (ℚ × ℕ),
        DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₁)) 0 ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₂)) 0 ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e (l₁ ++ l₂))) 0 ∧
        deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e (l₁ ++ l₂))) 0 =
          deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₁)) 0 +
          deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • evalQLin e l₂)) 0 := by
    refine ae_mem_Ioo_infiniteCubeMeasure.and ?_
    rw [ae_all_iff]; intro l₁
    rw [ae_all_iff]; intro l₂
    let N : ℕ := max (maxIdx l₁) (maxIdx l₂)
    exact ae_deriv_add_on_cube hF e he_norm c hc_pos hc_sum x₀ N l₁ l₂
      (fun p hp ↦ Nat.lt_succ_of_le ((snd_le_maxIdx hp).trans (le_max_left _ _)))
      (fun p hp ↦ Nat.lt_succ_of_le ((snd_le_maxIdx hp).trans (le_max_right _ _)))
  have hae_cr : ∀ᵐ ω : ℕ → ℝ ∂infiniteCubeMeasure,
      (∀ k : ℕ, ω k ∈ Ioo (0 : ℝ) 1) ∧
      deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • e 1)) 0 =
        Complex.I * deriv (fun s : ℝ ↦ F (x₀ + Φ ω + s • e 0)) 0 := by
    filter_upwards [hae_all] with ω ⟨hIoo, hdiff⟩
    exact ⟨hIoo, cauchyRiemann_at_point hF e he1 he_dense (x₀ + Φ ω) hdiff⟩
  have hmp1_symm := (measurePreserving_splitNatEquiv 1).symm
  have hae_split : ∀ᵐ q : (ℕ → ℝ) × (Fin 2 → ℝ) ∂
      (infiniteCubeMeasure.prod (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)),
      (∀ k : ℕ, ((splitNatEquiv 1).symm q.swap) k ∈ Ioo (0 : ℝ) 1) ∧
      deriv (fun t : ℝ ↦ F (x₀ + Φ ((splitNatEquiv 1).symm q.swap) + t • e 1)) 0 =
        Complex.I * deriv (fun s : ℝ ↦ F (x₀ + Φ ((splitNatEquiv 1).symm q.swap) + s • e 0)) 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (hmp1_symm.quasiMeasurePreserving.ae hae_cr)
  obtain ⟨τ, hτ⟩ := (Measure.ae_ae_of_ae_prod hae_split).exists
  let tail : B := ∑' k : ℕ, (c (k + 2) * clamp01 (τ k)) • e (k + 2)
  have htail_norm : ‖tail‖ ≤ ε := by
    have hsum_norm : Summable (fun k : ℕ ↦ ε * (2 : ℝ)⁻¹ ^ (k + 2)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 2)).mul_left ε
    have hterm (k : ℕ) :
        ‖(c (k + 2) * clamp01 (τ k)) • e (k + 2)‖ ≤ ε * (2 : ℝ)⁻¹ ^ (k + 2) := by
      have hc2 : c (k + 2) = ε * (2 : ℝ)⁻¹ ^ (k + 2) := by simp [c]
      rw [hc2, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc ε * (2 : ℝ)⁻¹ ^ (k + 2) * |clamp01 (τ k)| * ‖e (k + 2)‖
          ≤ ε * (2 : ℝ)⁻¹ ^ (k + 2) * 1 * 1 := by
            gcongr
            · exact abs_clamp01_le_one (τ k)
            · exact he_norm (k + 2)
        _ = ε * (2 : ℝ)⁻¹ ^ (k + 2) := by ring
    have hterm_sum : Summable (fun k : ℕ ↦ ‖(c (k + 2) * clamp01 (τ k)) • e (k + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_norm
    have hle_sum : ‖tail‖ ≤ ∑' k : ℕ, ε * (2 : ℝ)⁻¹ ^ (k + 2) :=
      (norm_tsum_le_tsum_norm hterm_sum).trans
        (Summable.tsum_le_tsum hterm hterm_sum hsum_norm)
    have hgeom_val : (∑' k : ℕ, ε * (2 : ℝ)⁻¹ ^ (k + 2)) = ε / 2 := by
      rw [tsum_mul_left]
      have hpow : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 2)) =
          fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ 2) * (2 : ℝ)⁻¹ ^ k := by funext k; rw [pow_add, mul_comm]
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    linarith [hle_sum, hgeom_val]
  refine ⟨tail, htail_norm, ?_⟩
  let h : ℂ → ℂ := fun z ↦ F (x₀ + z • e 0 + tail)
  have hh_lip : LipschitzWith 1 h := by
    have hl : LipschitzWith 1 (fun z : ℂ ↦ x₀ + z • e 0 + tail) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        have hsub : (x₀ + z₁ • e 0 + tail) - (x₀ + z₂ • e 0 + tail) = (z₁ - z₂) • e 0 := by
          rw [sub_smul]; abel
        simp only [dist_eq_norm, hsub, norm_smul, NNReal.coe_one, one_mul]
        calc ‖z₁ - z₂‖ * ‖e 0‖ ≤ ‖z₁ - z₂‖ * 1 :=
              mul_le_mul_of_nonneg_left (he_norm 0) (norm_nonneg _)
          _ = ‖z₁ - z₂‖ := mul_one _
    simpa only [mul_one, Function.comp_def] using hF.lipschitzWith.comp hl
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp_e2 : MeasurePreserving e2
      (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeasure)
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    refine ⟨e2.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply e2.measurable (hs.prod ht)]
    have hpre : e2 ⁻¹' (s ×ˢ t) = Set.univ.pi ![s, t] := by
      ext u; simp [e2, Fin.forall_fin_two]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two]; simp
  have hcr_pair : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1),
      deriv (fun y : ℝ ↦ h ((p.1 : ℂ) + (y : ℂ) * Complex.I)) p.2 =
        Complex.I * deriv (fun x : ℝ ↦ h ((x : ℂ) + (p.2 : ℂ) * Complex.I)) p.1 := by
    have hvol_le : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ≤
        unitIntervalMeasure.prod unitIntervalMeasure := by
      rw [unitIntervalMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) le_rfl
    refine ae_mono hvol_le ?_
    filter_upwards [hmp_e2.symm.quasiMeasurePreserving.ae hτ] with p ⟨hp_Ioo, hp_cr⟩
    let ω : ℕ → ℝ := (splitNatEquiv 1).symm (e2.symm p, τ)
    have h0 : ω 0 = p.1 := by simp [ω, splitNatEquiv_symm_apply, e2]
    have h1 : ω 1 = p.2 := by simp [ω, splitNatEquiv_symm_apply, e2]
    have hp0_Ioo : p.1 ∈ Ioo (0 : ℝ) 1 := by simpa [ω, h0] using hp_Ioo 0
    have hp1_Ioo : p.2 ∈ Ioo (0 : ℝ) 1 := by simpa [ω, h1] using hp_Ioo 1
    have hΦω : x₀ + Φ ω = x₀ + ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) • e 0 + tail := by
      have hsplit : Φ ω = (∑ i : Fin 2, (c i * clamp01 (ω i)) • e i) +
          ∑' k : ℕ, (c (k + 2) * clamp01 (ω (k + 2))) • e (k + 2) := by
        dsimp only [Φ]
        rw [← (Summable.of_norm_bounded hc_sum (hΦ_term ω)).sum_add_tsum_nat_add 2,
          ← Fin.sum_univ_eq_sum_range]
      rw [hsplit, Fin.sum_univ_two]
      have htail_eq : (∑' k : ℕ, (c (k + 2) * clamp01 (ω (k + 2))) • e (k + 2)) = tail := by
        refine tsum_congr fun k ↦ ?_
        simp [ω, splitNatEquiv_symm_apply]
      rw [Fin.val_zero, Fin.val_one, h0, h1, clamp01_eq_of_mem_Ioo hp0_Ioo,
        clamp01_eq_of_mem_Ioo hp1_Ioo, htail_eq]
      simp only [c, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte, one_mul, he1, add_smul,
        mul_smul, Complex.coe_smul, add_assoc]
    have hdy_eq : deriv (fun y : ℝ ↦ h ((p.1 : ℂ) + (y : ℂ) * Complex.I)) p.2 =
        deriv (fun t : ℝ ↦ F (x₀ + Φ ω + t • e 1)) 0 := by
      have hfn : (fun t : ℝ ↦ F (x₀ + Φ ω + t • e 1)) =
          fun t : ℝ ↦ h ((p.1 : ℂ) + ((p.2 + t : ℝ) : ℂ) * Complex.I) := by
        funext t
        dsimp only [h]
        rw [hΦω, he1]
        congr 1
        simp only [Complex.ofReal_add, add_mul, add_smul, mul_smul, Complex.coe_smul]
        abel
      rw [hfn, deriv_comp_const_add (f := fun y : ℝ ↦ h ((p.1 : ℂ) + (y : ℂ) * Complex.I)),
        add_zero]
    have hdx_eq : deriv (fun x : ℝ ↦ h ((x : ℂ) + (p.2 : ℂ) * Complex.I)) p.1 =
        deriv (fun s : ℝ ↦ F (x₀ + Φ ω + s • e 0)) 0 := by
      have hfn : (fun s : ℝ ↦ F (x₀ + Φ ω + s • e 0)) =
          fun s : ℝ ↦ h (((p.1 + s : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) := by
        funext s
        dsimp only [h]
        rw [hΦω]
        congr 1
        simp only [Complex.ofReal_add, add_smul, Complex.coe_smul]
        abel
      rw [hfn, deriv_comp_const_add (f := fun x : ℝ ↦ h ((x : ℂ) + (p.2 : ℂ) * Complex.I)),
        add_zero]
    rw [hdy_eq, hdx_eq]
    exact hp_cr
  exact Complex.differentiableOn_unitSquare_of_ae_cauchyRiemann hh_lip hcr_pair

/-- Unit-square holomorphicity via uniform limit as `ε → 0`. -/
private lemma differentiableOn_unitSquare_of_dense_seq {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {F : B → ℂ} (hF : IsAdditiveSpectral F)
    (e : ℕ → B) (he_norm : ∀ k, ‖e k‖ ≤ 1) (he1 : e 1 = Complex.I • e 0)
    (he_dense : Dense (Set.range (evalQLin e))) (x₀ : B) :
    DifferentiableOn ℂ (fun z : ℂ ↦ F (x₀ + z • e 0)) (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) := by
  let U : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1
  choose tail htail_norm htail_diff using fun n : ℕ ↦
    exists_tail_differentiableOn_unitSquare hF e he_norm he1 he_dense x₀
      (ε := ((n + 1 : ℝ))⁻¹) (by positivity)
  have htend : TendstoUniformlyOn (fun n z ↦ F (x₀ + z • e 0 + tail n))
      (fun z ↦ F (x₀ + z • e 0)) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z _ ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖F (x₀ + z • e 0 + tail n) - F (x₀ + z • e 0)‖
        ≤ ‖(x₀ + z • e 0 + tail n) - (x₀ + z • e 0)‖ := hF.norm_sub_le _ _
      _ = ‖tail n‖ := by rw [add_sub_cancel_left]
      _ ≤ ((n + 1 : ℝ))⁻¹ := htail_norm n
      _ ≤ ((N + 1 : ℝ))⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      _ < δ := by simpa [one_div] using hN
  exact htend.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall htail_diff) (isOpen_Ioo.reProdIm isOpen_Ioo)

/-- Every complex line slice `z ↦ F (x + z • y)` of an additive-spectral function `F` on a unital
complex Banach algebra is entire. -/
private lemma differentiable_complex_line {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {F : A → ℂ} (hF : IsAdditiveSpectral F) (x y : A) :
    Differentiable ℂ (fun z : ℂ ↦ F (x + z • y)) := by
  let B : Subalgebra ℂ A := (Algebra.adjoin ℂ ({x, y} : Set A)).topologicalClosure
  have hB_closed : IsClosed (B : Set A) := by
    rw [Subalgebra.topologicalClosure_coe]
    exact isClosed_closure
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  have : TopologicalSpace.SeparableSpace B := separableSpace_topologicalClosure_adjoin_pair x y
  let F_B : B → ℂ := fun b ↦ F (b : A)
  have hFB : IsAdditiveSpectral F_B :=
    ⟨hF.map_zero, fun b₁ b₂ ↦
      AlgHom.spectrum_apply_subset B.val (b₁ - b₂) (hF.sub_mem_spectrum (b₁ : A) (b₂ : A))⟩
  let xB : B := ⟨x, Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))⟩
  let yB : B := ⟨y, Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq B
  let s₀ : ℝ := ‖yB‖ + 1
  have hs₀_pos : 0 < s₀ := by positivity
  let e : ℕ → B := fun k ↦ match k with
    | 0 => s₀⁻¹ • yB
    | 1 => Complex.I • (s₀⁻¹ • yB)
    | k + 2 => (‖d k‖ + 1)⁻¹ • d k
  have he_norm (k : ℕ) : ‖e k‖ ≤ 1 := by
    match k with
    | 0 =>
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs₀_pos)]
      exact (inv_mul_le_iff₀ hs₀_pos).mpr (by dsimp [s₀]; linarith)
    | 1 =>
      dsimp only [e]
      rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs₀_pos)]
      exact (inv_mul_le_iff₀ hs₀_pos).mpr (by dsimp [s₀]; linarith)
    | k + 2 =>
      dsimp only [e]
      have hpos : 0 < ‖d k‖ + 1 := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_mul_le_iff₀ hpos).mpr (by linarith)
  have he_dense : Dense (Set.range (evalQLin e)) := by
    intro b
    have hdk_cl (k : ℕ) : d k ∈ closure (Set.range (evalQLin e)) := by
      have hdk_eq : d k = (‖d k‖ + 1) • e (k + 2) := by
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      rw [hdk_eq]
      have hmem : (‖d k‖ + 1) • e (k + 2) ∈
          closure ((fun r : ℝ ↦ r • e (k + 2)) '' Set.range ((↑) : ℚ → ℝ)) :=
        image_closure_subset_closure_image (continuous_id.smul continuous_const)
          ⟨‖d k‖ + 1, Rat.denseRange_cast _, rfl⟩
      refine closure_mono ?_ hmem
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨[(q, k + 2)], by simp [evalQLin]⟩
    exact (closure_minimal (by rintro _ ⟨k, rfl⟩; exact hdk_cl k) isClosed_closure) (hd_dense b)
  have hdiff_e0 : Differentiable ℂ (fun z : ℂ ↦ F_B (xB + z • e 0)) := by
    intro z₀
    let c₀ : ℂ := ((2 : ℝ)⁻¹ : ℂ) + ((2 : ℝ)⁻¹ : ℂ) * Complex.I
    let x₀ : B := xB + (z₀ - c₀) • e 0
    have hsq := differentiableOn_unitSquare_of_dense_seq hFB e he_norm rfl he_dense x₀
    have hc₀_mem : c₀ ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 := by
      simp [c₀, Complex.mem_reProdIm]; norm_num
    have hdiff_c0 : DifferentiableAt ℂ (fun w : ℂ ↦ F_B (x₀ + w • e 0)) c₀ :=
      hsq.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hc₀_mem)
    have hdiff_c0' : DifferentiableAt ℂ (fun w : ℂ ↦ F_B (x₀ + w • e 0)) (z₀ - z₀ + c₀) := by
      simpa using hdiff_c0
    have hcomp : (fun z : ℂ ↦ F_B (xB + z • e 0)) =
        (fun w : ℂ ↦ F_B (x₀ + w • e 0)) ∘ (fun z : ℂ ↦ z - z₀ + c₀) := by
      funext z; dsimp only [Function.comp_apply, x₀]; congr 1
      rw [add_assoc, ← add_smul]; congr 2; ring
    rw [hcomp]
    exact hdiff_c0'.comp z₀ ((differentiableAt_id.sub_const z₀).add_const c₀)
  have hfinal : (fun z : ℂ ↦ F (x + z • y)) =
      (fun w : ℂ ↦ F_B (xB + w • e 0)) ∘ (fun z : ℂ ↦ (s₀ : ℂ) * z) := by
    funext z
    dsimp only [Function.comp_apply, F_B, e]
    congr 1
    change x + z • y = x + ((s₀ : ℂ) * z) • (s₀⁻¹ • y)
    rw [← Complex.coe_smul, smul_smul, mul_comm (s₀ : ℂ) z, mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hs₀_pos.ne', Complex.ofReal_one, mul_one]
  rw [hfinal]
  exact hdiff_e0.comp (differentiable_id.const_mul (s₀ : ℂ))

/-- Every complex line slice `z ↦ F (x + z • y)` is affine linear. -/
private lemma exists_affine_complex_line {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {F : A → ℂ} (hF : IsAdditiveSpectral F) (x y : A) :
    ∃ c : ℂ, ∀ z : ℂ, F (x + z • y) = F x + c * z := by
  let f : ℂ → ℂ := fun z ↦ F (x + z • y)
  have hf_diff : Differentiable ℂ f := differentiable_complex_line hF x y
  have hf_lip : LipschitzWith ‖y‖₊ f := by
    have hl : LipschitzWith ‖y‖₊ (fun z : ℂ ↦ x + z • y) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        have hsub : (x + z₁ • y) - (x + z₂ • y) = (z₁ - z₂) • y := by rw [sub_smul]; abel
        simp [dist_eq_norm, hsub, norm_smul, mul_comm]
    simpa only [one_mul, Function.comp_def] using hF.lipschitzWith.comp hl
  have hderiv_bdd : Bornology.IsBounded (Set.range (deriv f)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖y‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_deriv_le_of_lipschitz hf_lip
  let c : ℂ := deriv f 0
  have hderiv_const (z : ℂ) : deriv f z = c :=
    hf_diff.deriv.apply_eq_apply_of_bounded hderiv_bdd z 0
  refine ⟨c, fun z ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ f w - c * w
  have hg_deriv (w : ℂ) : HasDerivAt g 0 w := by
    have h1 := (hf_diff w).hasDerivAt
    rw [hderiv_const w] at h1
    have h2 : HasDerivAt (fun u : ℂ ↦ c * u) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    have hsub : HasDerivAt g (c - c) w := h1.sub h2
    rwa [sub_self] at hsub
  have hconst := is_const_of_deriv_eq_zero (fun w ↦ (hg_deriv w).differentiableAt)
    (fun w ↦ (hg_deriv w).deriv) z 0
  have hg0 : g 0 = F x := by simp [g, f]
  have hgz : f z - c * z = F x := by simpa [g, hg0] using hconst
  linear_combination hgz

end ComplexLineProof

/-! ### 3. The Kowalski–Słodkowski Theorem -/

section MainTheorem

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma isAdditiveSpectral_map_smul {F : A → ℂ} (hF : IsAdditiveSpectral F)
    (c : ℂ) (x : A) : F (c • x) = c * F x := by
  obtain ⟨a, ha⟩ := exists_affine_complex_line hF 0 x
  have ha1 : F x = a := by simpa [hF.map_zero] using ha 1
  simpa [hF.map_zero, ha1, mul_comm] using ha c

private lemma isAdditiveSpectral_map_add {F : A → ℂ} (hF : IsAdditiveSpectral F)
    (x y : A) : F (x + y) = F x + F y := by
  obtain ⟨c, hc⟩ := exists_affine_complex_line hF x y
  have hcy : c = F y := by
    refine norm_sub_eq_zero_iff.mp (le_antisymm ?_ (norm_nonneg _))
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((‖x‖ + ‖F x‖) / ‖c - F y‖)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := hc ((n + 1 : ℝ) : ℂ)
    have h2 := isAdditiveSpectral_map_smul hF ((n + 1 : ℝ) : ℂ) y
    have hdiff : ((n + 1 : ℝ) : ℂ) * (c - F y) =
        (F (x + ((n + 1 : ℝ) : ℂ) • y) - F (((n + 1 : ℝ) : ℂ) • y)) - F x := by
      linear_combination h1.symm + h2
    have hnorm : ((n : ℝ) + 1) * ‖c - F y‖ ≤ ‖x‖ + ‖F x‖ := by
      calc ((n : ℝ) + 1) * ‖c - F y‖
          = ‖((n + 1 : ℝ) : ℂ) * (c - F y)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
        _ = ‖(F (x + ((n + 1 : ℝ) : ℂ) • y) - F (((n + 1 : ℝ) : ℂ) • y)) - F x‖ := by rw [hdiff]
        _ ≤ ‖F (x + ((n + 1 : ℝ) : ℂ) • y) - F (((n + 1 : ℝ) : ℂ) • y)‖ + ‖F x‖ :=
            norm_sub_le _ _
        _ ≤ ‖(x + ((n + 1 : ℝ) : ℂ) • y) - ((n + 1 : ℝ) : ℂ) • y‖ + ‖F x‖ := by
            gcongr; exact hF.norm_sub_le _ _
        _ = ‖x‖ + ‖F x‖ := by rw [add_sub_cancel_right]
    have hlt : ‖x‖ + ‖F x‖ < (n : ℝ) * ‖c - F y‖ := (div_lt_iff₀ hpos).mp hn
    nlinarith
  simpa [hcy] using hc 1

private lemma isAdditiveSpectral_map_mul {F : A → ℂ} (hF : IsAdditiveSpectral F)
    (x y : A) : F (x * y) = F x * F y := by
  let φ : A →ₗ[ℂ] ℂ :=
    { toFun := F
      map_add' := isAdditiveSpectral_map_add hF
      map_smul' := fun c a ↦ by simp [isAdditiveSpectral_map_smul hF] }
  have hunit : ∀ u : A, IsUnit u → φ u ≠ 0 := fun u hu h0 ↦ by
    have hsp := hF.mem_spectrum u
    rw [show F u = 0 from h0, spectrum.mem_iff, map_zero, zero_sub] at hsp
    exact hsp hu.neg
  exact LinearMap.gleason_kahane_zelazko hF.map_one hunit x y

/-- **Kowalski–Słodkowski theorem (bundled character)**: every additive-spectral function
`F : A → ℂ` on a unital complex Banach algebra is a unital `ℂ`-algebra homomorphism `A →ₐ[ℂ] ℂ`. -/
def IsAdditiveSpectral.toAlgHom {F : A → ℂ} (hF : IsAdditiveSpectral F) :
    A →ₐ[ℂ] ℂ where
  toFun := F
  map_one' := hF.map_one
  map_mul' := isAdditiveSpectral_map_mul hF
  map_zero' := hF.map_zero
  map_add' := isAdditiveSpectral_map_add hF
  commutes' := hF.map_algebraMap

@[simp, grind =]
theorem IsAdditiveSpectral.toAlgHom_apply {F : A → ℂ} (hF : IsAdditiveSpectral F) (a : A) :
    hF.toAlgHom a = F a := by
  rfl

/-- **Kowalski–Słodkowski theorem**: on any unital complex Banach algebra `A`, a function
`F : A → ℂ` satisfying `F 0 = 0` and `¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))` for all
`x, y : A` is additive, `ℂ`-homogeneous, and multiplicative. -/
theorem kowalski_slodkowski {F : A → ℂ} (h0 : F 0 = 0)
    (hspec : ∀ x y : A, ¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))) :
    (∀ x y : A, F (x + y) = F x + F y) ∧
      (∀ (c : ℂ) (x : A), F (c • x) = c * F x) ∧
      (∀ x y : A, F (x * y) = F x * F y) := by
  have hF : IsAdditiveSpectral F := ⟨h0, fun x y ↦ spectrum.mem_iff.mpr (hspec x y)⟩
  exact ⟨fun x y ↦ by
      simpa only [IsAdditiveSpectral.toAlgHom_apply] using map_add hF.toAlgHom x y,
    fun c x ↦ by
      simpa only [IsAdditiveSpectral.toAlgHom_apply, smul_eq_mul] using map_smul hF.toAlgHom c x,
    fun x y ↦ by
      simpa only [IsAdditiveSpectral.toAlgHom_apply] using map_mul hF.toAlgHom x y⟩

end MainTheorem

end NormedAlgebra
