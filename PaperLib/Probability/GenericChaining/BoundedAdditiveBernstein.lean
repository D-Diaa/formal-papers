module

public import PaperLib.Probability.GenericChaining.AdditiveBernstein
public import PaperLib.Probability.GenericChaining.MajorizingMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Bounded-Set Additive Two-Distance Bernstein Generic Chaining

This module extends Talagrand's additive two-distance Bernstein generic chaining tail inequality
(`ProbabilityTheory.bernstein_chaining_additive_tail_base_lt` and its corollaries) from finite
index sets to nonempty bounded subsets `T ⊆ ℝ^d` for sample-continuous processes via monotone
finite `1 / (k + 1)`-net approximations. It also provides non-centered single-variable suprema,
sub-Gaussian (`HasSubgaussianMGF`), and weighted Gaussian (`weightedEuclideanDist`) tail
inequalities together with a positive witness on `Metric.closedBall (0 : Fin 2 → ℝ) 1`.

## Main declarations

- `ProbabilityTheory.bernstein_chaining_bounded_additive_tail_base_lt`,
  `ProbabilityTheory.bernstein_chaining_bounded_additive_tail_base_sq_lt`,
  `ProbabilityTheory.bernstein_chaining_bounded_additive_tail_lt`,
  `ProbabilityTheory.bernstein_chaining_bounded_additive_tail_sq_lt`:
  bounded-set additive two-distance Bernstein chaining tail inequalities.
- `ProbabilityTheory.bernstein_chaining_bounded_additive_sup_tail_lt_of_base_tail`,
  `ProbabilityTheory.bernstein_chaining_bounded_additive_sup_tail_lt_of_base_ae_zero`:
  non-centered bounded-set supremum tail bounds via base-point splitting.
- `ProbabilityTheory.bernstein_chaining_bounded_subgaussian_additive_tail_base_lt`,
  `ProbabilityTheory.bernstein_chaining_bounded_subgaussian_additive_tail_lt`:
  bounded-set sub-Gaussian (`HasSubgaussianMGF`) additive tail inequalities.
- `ProbabilityTheory.weighted_gaussian_finset_additive_sup_tail_lt`,
  `ProbabilityTheory.weighted_gaussian_bounded_additive_sup_tail_lt`:
  finite-set and bounded-set weighted Gaussian (`weightedEuclideanDist`) additive supremum
  tail inequalities.
- `ProbabilityTheory.exists_additive_bernstein_chaining_bounded_witness`:
  positive non-vacuity witness on `Metric.closedBall (0 : Fin 2 → ℝ) 1`.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section BoundedNetHelpers

private lemma pseudometric_nonneg_of_bounded {α : Type*} {T : Set α} {d : α → α → ℝ}
    (hdiag : ∀ x ∈ T, d x x = 0) (hsymm : ∀ x ∈ T, ∀ y ∈ T, d x y = d y x)
    (htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d x z ≤ d x y + d y z)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) : 0 ≤ d x y := by
  have h1 := htri x hx y hy x hx; rw [hdiag x hx, hsymm y hy x hx] at h1; linarith

private lemma exists_increasing_finset_nets_with_base {d : ℕ} {T : Set (Fin d → ℝ)}
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T) (hbdd : Bornology.IsBounded T) :
    ∃ F : ℕ → Finset (Fin d → ℝ), (∀ k, t₀ ∈ F k) ∧ (∀ k, (F k).Nonempty) ∧
      (∀ k, (F k : Set (Fin d → ℝ)) ⊆ T) ∧ (∀ k, F k ⊆ F (k + 1)) ∧
      (∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹) := by
  classical
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  have hR : 0 ≤ R :=
    (norm_nonneg t₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hTR ht₀)
  let r_nn : ℝ≥0 := ⟨R, hR⟩; have hT' : T ⊆ Metric.closedBall (0 : Fin d → ℝ) (r_nn : ℝ) := hTR
  have hcov : ∀ k : ℕ, ∃ N : Finset (Fin d → ℝ), (N : Set (Fin d → ℝ)) ⊆ T ∧
      ∀ t ∈ T, ∃ s ∈ N, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := fun k ↦ by
    let ε_nn : ℝ≥0 := ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity⟩
    have hε : ε_nn ≠ 0 := fun h0 ↦
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))).ne' (congrArg NNReal.toReal h0)
    obtain ⟨N, hNT, hNc, _⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall hε hT'
    refine ⟨N, hNT, fun t ht ↦ ?_⟩; obtain ⟨s, hs, hed⟩ := hNc ht; refine ⟨s, hs, ?_⟩
    have hed' : edist t s ≤ (ε_nn : ℝ≥0∞) := hed; rw [edist_dist] at hed'
    exact ((ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hed').trans_eq
      (by rw [ENNReal.coe_toReal]; rfl)
  let N := fun k ↦ (hcov k).choose; let F := fun k ↦ insert t₀ ((Finset.range (k + 1)).biUnion N)
  refine ⟨F, fun _ ↦ Finset.mem_insert_self _ _, fun _ ↦ Finset.insert_nonempty _ _,
    fun k x hx ↦ ?_, fun k x hx ↦ ?_, fun k t ht ↦ ?_⟩
  · simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx
    rcases hx with rfl | ⟨j, _, hxj⟩; exacts [ht₀, (hcov j).choose_spec.1 hxj]
  · simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨j, hj, hxj⟩; exacts [Or.inl rfl, Or.inr ⟨j, by omega, hxj⟩]
  · obtain ⟨s, hs, hd⟩ := (hcov k).choose_spec.2 t ht
    exact ⟨s, by simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
                 exact Or.inr ⟨k, Nat.lt_succ_self k, hs⟩, hd⟩

private lemma bddAbove_abs_sub_image_of_continuous {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (t₀ : Fin d → ℝ) : BddAbove ((fun t ↦ |φ t - φ t₀|) '' T) :=
  (hbdd.isCompact_closure.image (hφ.sub continuous_const).abs).bddAbove.mono
    (Set.image_mono subset_closure)

private lemma tendsto_finset_sup'_of_continuous_nets_add {d : ℕ} {T : Set (Fin d → ℝ)}
    {F : ℕ → Finset (Fin d → ℝ)} (hFne : ∀ k, (F k).Nonempty)
    (hFsub : ∀ k, (F k : Set (Fin d → ℝ)) ⊆ T)
    (hFnet : ∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    {φ : (Fin d → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : BddAbove (φ '' T)) :
    Tendsto (fun k ↦ (F k).sup' (hFne k) φ) atTop (𝓝 (sSup (φ '' T))) := by
  have hle : ∀ k, (F k).sup' (hFne k) φ ≤ sSup (φ '' T) := fun k ↦
    Finset.sup'_le (hFne k) _ fun t ht ↦ le_csSup hφ_bdd ⟨t, hFsub k ht, rfl⟩
  refine tendsto_order.mpr
    ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun k ↦ (hle k).trans_lt hb⟩
  have hTne : T.Nonempty := by obtain ⟨t₀, ht₀⟩ := hFne 0; exact ⟨t₀, hFsub 0 ht₀⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, _⟩ := exists_lt_of_lt_csSup (hTne.image φ) ha
  obtain ⟨δ, hδp, hδ⟩ :=
    Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t)) (φ t - a) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδp; refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨s, hs, _⟩ := hFnet k t ht
  have hst : dist s t < δ := by
    rw [dist_comm]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hK' : ((K + 1 : ℕ) : ℝ)⁻¹ < δ := by simpa [one_div, Nat.cast_add] using hK
    linarith
  have hdiff : |φ s - φ t| < φ t - a := by simpa [Real.dist_eq] using hδ hst
  exact (by linarith [(abs_lt.mp hdiff).1] : a < φ s).trans_le (Finset.le_sup' φ hs)

private lemma gammaFunctional_one_zero_bounded {α : Type*} {T : Set α} :
    gammaFunctional 1 T (fun _ _ ↦ 0) = 0 := by
  simpa using gammaFunctional_const_mul (p := 1) (T := T) (d := fun _ _ ↦ (0 : ℝ)) (c := 0) le_rfl

private lemma ennrealGamma_one_zero_ne_top_bounded {α : Type*} {T : Set α} (hT : T.Nonempty) :
    ennrealGamma 1 T (fun _ _ ↦ ENNReal.ofReal 0) ≠ ⊤ := by
  obtain ⟨t₀, ht₀⟩ := hT; refine ne_top_of_le_ne_top ENNReal.zero_ne_top ?_
  rw [ennrealGamma_of_nonempty ⟨t₀, ht₀⟩]
  exact (iInf₂_le (fun _ ↦ {t₀}) (isAdmissibleSeq_const_singleton ht₀)).trans (by simp)

end BoundedNetHelpers

section BoundedAdditiveChaining

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {T : Set (Fin d → ℝ)} {d₁ d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
  {X : (Fin d → ℝ) → Ω → ℝ}

section BoundedHypotheses

variable (hbdd : Bornology.IsBounded T)
  (hd₁_diag : ∀ x ∈ T, d₁ x x = 0) (hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x)
  (hd₁_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₁ x z ≤ d₁ x y + d₁ y z)
  (hd₂_diag : ∀ x ∈ T, d₂ x x = 0) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
  (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
  (hfin₁ : ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤)
  (hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤)
  (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX : HasBernsteinIncrements μ T d₁ d₂ X)

include hbdd hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX

/-- **Bounded-set additive two-distance Bernstein chaining tail inequality (base-point form,
strict, `u > 0`)**:
`μ.real {ω | 128 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω - X t₀ ω|}`
`≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_bounded_additive_tail_base_lt
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
          2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)} ≤ 4 * Real.exp (-u) := by
  obtain ⟨F, hFt₀, hFne, hFsub, hFmono, hFnet⟩ := exists_increasing_finset_nets_with_base ht₀ hbdd
  set B : ℝ := 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
    2 * (u * Δ₁ + Real.sqrt u * Δ₂)
  set Z : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)
  set Zk : ℕ → Ω → ℝ := fun k ω ↦ (F k).sup' (hFne k) (fun t ↦ |X t ω - X t₀ ω|)
  have hZk_mono (ω : Ω) : Monotone (fun k ↦ Zk k ω) := monotone_nat_of_le_succ fun k ↦
    Finset.sup'_le (hFne k) _ fun t ht ↦
      Finset.le_sup' (f := fun r ↦ |X r ω - X t₀ ω|) (hFmono k ht)
  have hZk_tend (ω : Ω) := tendsto_finset_sup'_of_continuous_nets_add hFne hFsub hFnet
    ((hX_cont ω).sub continuous_const).abs
    (bddAbove_abs_sub_image_of_continuous hbdd (hX_cont ω) t₀)
  have hcov : {ω | B < Z ω} = ⋃ k : ℕ, {ω | B < Zk k ω} := by
    ext ω; simp only [mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ((tendsto_order.mp (hZk_tend ω)).1 B h).exists, fun ⟨k, hk⟩ ↦
      hk.trans_le (Finset.sup'_le (hFne k) _ fun t ht ↦
        le_csSup (bddAbove_abs_sub_image_of_continuous hbdd (hX_cont ω) t₀) ⟨t, hFsub k ht, rfl⟩)⟩
  have hstep (k : ℕ) : μ.real {ω | B < Zk k ω} ≤ 4 * Real.exp (-u) := by
    have hγ₁ := gammaFunctional_mono_finset_subset (hFsub k)
      (fun x hx y hy ↦ pseudometric_nonneg_of_bounded hd₁_diag hd₁_symm hd₁_tri hx hy)
      hd₁_symm hd₁_tri hfin₁
    have hγ₂ := gammaFunctional_mono_finset_subset (hFsub k)
      (fun x hx y hy ↦ pseudometric_nonneg_of_bounded hd₂_diag hd₂_symm hd₂_tri hx hy)
      hd₂_symm hd₂_tri hfin₂
    have hBk : 64 * (gammaFunctional 1 (F k : Set (Fin d → ℝ)) d₁ +
        gammaFunctional 2 (F k : Set (Fin d → ℝ)) d₂) +
        2 * (u * Δ₁ + Real.sqrt u * Δ₂) ≤ B := by dsimp only [B]; linarith
    exact (measureReal_mono fun _ hω ↦ lt_of_le_of_lt hBk hω).trans <|
      bernstein_chaining_additive_tail_base_lt (hFne k)
        (fun x hx ↦ hd₁_diag x (hFsub k hx))
        (fun x hx y hy ↦ hd₁_symm x (hFsub k hx) y (hFsub k hy))
        (fun x hx y hy z hz ↦ hd₁_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
        (fun x hx ↦ hd₂_diag x (hFsub k hx))
        (fun x hx y hy ↦ hd₂_symm x (hFsub k hx) y (hFsub k hy))
        (fun x hx y hy z hz ↦ hd₂_tri x (hFsub k hx) y (hFsub k hy) z (hFsub k hz))
        (hasBernsteinIncrements_def.mpr fun s hs t ht ↦
          hasBernsteinIncrements_def.mp hX s (hFsub k hs) t (hFsub k ht))
        (hFt₀ k) (fun t ht ↦ hΔ₁ t (hFsub k ht)) (fun t ht ↦ hΔ₂ t (hFsub k ht)) hu
  have hle_enn : μ {ω | B < Z ω} ≤ ENNReal.ofReal (4 * Real.exp (-u)) := by
    rw [hcov]
    refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ)
      (fun _ _ hij ω (hω : B < _) ↦ lt_of_lt_of_le hω (hZk_mono ω hij)))
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]; rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hstep k)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Bounded-set squared-parameter additive base-point tail inequality (all `u > 0`)**:
`μ.real {ω | 128 * (γ₁ + γ₂) + 2 * (u^2 * Δ₁ + u * Δ₂) < sup_{t ∈ T} |X t ω - X t₀ ω|}`
`≤ 4 * exp (-u^2)`. -/
theorem bernstein_chaining_bounded_additive_tail_base_sq_lt
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
          2 * (u ^ 2 * Δ₁ + u * Δ₂) <
        sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)} ≤ 4 * Real.exp (-(u ^ 2)) := by
  simpa only [Real.sqrt_sq hu.le] using bernstein_chaining_bounded_additive_tail_base_lt
    hbdd hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX
    ht₀ hΔ₁ hΔ₂ (sq_pos_of_pos hu)

/-- **Bounded-set additive two-distance Bernstein chaining tail inequality (symmetric pairwise
form, strict, `u > 0`)**:
`μ.real {ω | 256 * (γ₁ + γ₂) + 4 * (u * Δ₁ + √u * Δ₂) < sup_{s, t ∈ T} |X s ω - X t ω|}`
`≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_bounded_additive_tail_lt (hT : T.Nonempty)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ s ∈ T, ∀ t ∈ T, d₁ s t ≤ Δ₁)
    (hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 256 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
          4 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
      4 * Real.exp (-u) := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hsub :
      {ω | 256 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
            4 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ⊆
        {ω | 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
            2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)} := fun ω (hω : _ < _) ↦ by
    have hle : sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T)) ≤
        2 * sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T) := by
      refine csSup_le ((Set.Nonempty.prod ⟨t₀, ht₀⟩ ⟨t₀, ht₀⟩).image _) ?_
      rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have hbdd_sub := bddAbove_abs_sub_image_of_continuous hbdd (hX_cont ω) t₀
      have htri : |X s ω - X t ω| ≤ |X s ω - X t₀ ω| + |X t ω - X t₀ ω| := by
        simpa [abs_sub_comm (X t₀ ω)] using abs_sub_le (X s ω) (X t₀ ω) (X t ω)
      linarith [le_csSup hbdd_sub ⟨s, hs, rfl⟩, le_csSup hbdd_sub ⟨t, ht, rfl⟩]
    change _ < _; linarith
  exact (measureReal_mono hsub).trans
    (bernstein_chaining_bounded_additive_tail_base_lt hbdd hd₁_diag hd₁_symm hd₁_tri
      hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX ht₀
      (fun t ht ↦ hΔ₁ t ht t₀ ht₀) (fun t ht ↦ hΔ₂ t ht t₀ ht₀) hu)

/-- **Bounded-set squared-parameter additive symmetric pairwise tail inequality (all `u > 0`)**:
`μ.real {ω | 256 * (γ₁ + γ₂) + 4 * (u^2 * Δ₁ + u * Δ₂) < sup_{s, t ∈ T} |X s ω - X t ω|}`
`≤ 4 * exp (-u^2)`. -/
theorem bernstein_chaining_bounded_additive_tail_sq_lt (hT : T.Nonempty)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ s ∈ T, ∀ t ∈ T, d₁ s t ≤ Δ₁)
    (hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 256 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
          4 * (u ^ 2 * Δ₁ + u * Δ₂) <
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
      4 * Real.exp (-(u ^ 2)) := by
  simpa only [Real.sqrt_sq hu.le] using bernstein_chaining_bounded_additive_tail_lt
    hbdd hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX
    hT hΔ₁ hΔ₂ (sq_pos_of_pos hu)

/-- **Non-centered bounded-set supremum tail bound via base-point splitting**: if `t₀ ∈ T` satisfies
`μ.real {ω | r₀ < |X t₀ ω|} ≤ p₀`, then
`μ.real {ω | r₀ + 128 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω|}`
`≤ p₀ + 4 * exp (-u)`. -/
theorem bernstein_chaining_bounded_additive_sup_tail_lt_of_base_tail
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    {r₀ p₀ : ℝ} (hbase : μ.real {ω | r₀ < |X t₀ ω|} ≤ p₀) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | r₀ + 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
          2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        sSup ((fun t ↦ |X t ω|) '' T)} ≤ p₀ + 4 * Real.exp (-u) := by
  set B : ℝ := 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
    2 * (u * Δ₁ + Real.sqrt u * Δ₂)
  rw [← show r₀ + B = r₀ + 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
      2 * (u * Δ₁ + Real.sqrt u * Δ₂) by dsimp only [B]; ring]
  have hsub : {ω | r₀ + B < sSup ((fun t ↦ |X t ω|) '' T)} ⊆
      {ω | r₀ < |X t₀ ω|} ∪ {ω | B < sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)} := fun ω hω ↦ by
    by_contra hnot
    have h1 : |X t₀ ω| ≤ r₀ := le_of_not_gt fun h ↦ hnot (Or.inl h)
    have h2 : sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T) ≤ B := le_of_not_gt fun h ↦ hnot (Or.inr h)
    have h3 : sSup ((fun t ↦ |X t ω|) '' T) ≤ r₀ + B := by
      refine csSup_le (Set.Nonempty.image _ ⟨t₀, ht₀⟩) ?_; rintro _ ⟨t, ht, rfl⟩
      have htri : |X t ω| ≤ |X t ω - X t₀ ω| + |X t₀ ω| := by
        simpa using abs_add_le (X t ω - X t₀ ω) (X t₀ ω)
      linarith [le_csSup (bddAbove_abs_sub_image_of_continuous hbdd (hX_cont ω) t₀) ⟨t, ht, rfl⟩]
    exact not_lt_of_ge h3 hω
  have hsplit : μ.real {ω | r₀ + B < sSup ((fun t ↦ |X t ω|) '' T)} ≤
      μ.real {ω | r₀ < |X t₀ ω|} + μ.real {ω | B < sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [bernstein_chaining_bounded_additive_tail_base_lt hbdd hd₁_diag hd₁_symm hd₁_tri
    hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX ht₀ hΔ₁ hΔ₂ hu]

/-- **Zero-anchored bounded-set supremum tail bound**: if `t₀ ∈ T` satisfies `X t₀ =ᵐ[μ] 0`, then
`μ.real {ω | 128 * (γ₁ + γ₂) + 2 * (u * Δ₁ + √u * Δ₂) < sup_{t ∈ T} |X t ω|} ≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_bounded_additive_sup_tail_lt_of_base_ae_zero
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : ∀ t ∈ T, d₁ t t₀ ≤ Δ₁) (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂)
    (hX₀ : X t₀ =ᵐ[μ] 0) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
          2 * (u * Δ₁ + Real.sqrt u * Δ₂) <
        sSup ((fun t ↦ |X t ω|) '' T)} ≤ 4 * Real.exp (-u) := by
  have hbase : μ.real {ω | (0 : ℝ) < |X t₀ ω|} ≤ 0 := by
    have hnull : μ {ω | (0 : ℝ) < |X t₀ ω|} = 0 :=
      measure_mono_null (t := {ω | X t₀ ω ≠ 0}) (fun _ hω ↦ abs_pos.mp hω) (ae_iff.mp hX₀)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  simpa only [zero_add] using bernstein_chaining_bounded_additive_sup_tail_lt_of_base_tail
    hbdd hd₁_diag hd₁_symm hd₁_tri hd₂_diag hd₂_symm hd₂_tri hfin₁ hfin₂ hX_cont hX
    ht₀ hΔ₁ hΔ₂ hbase hu

end BoundedHypotheses

end BoundedAdditiveChaining

section BoundedSubgaussianAndWeightedGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Bounded-set sub-Gaussian additive generic chaining tail inequality (base-point form)**:
`μ.real {ω | 128 * γ_2(T, d₂) + 2 * √u * Δ₂ < sup_{t ∈ T} |X t ω - X t₀ ω|} ≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_bounded_subgaussian_additive_tail_base_lt
    {d : ℕ} {T : Set (Fin d → ℝ)} (hbdd : Bornology.IsBounded T)
    {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ T) {d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {X : (Fin d → ℝ) → Ω → ℝ} (hd₂_diag : ∀ x ∈ T, d₂ x x = 0)
    (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hsg : ∀ s ∈ T, ∀ t ∈ T,
      HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) ⟨d₂ s t ^ 2 / 2, by positivity⟩ μ)
    {Δ₂ : ℝ} (hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 128 * gammaFunctional 2 T d₂ + 2 * Real.sqrt u * Δ₂ <
        sSup ((fun t ↦ |X t ω - X t₀ ω|) '' T)} ≤ 4 * Real.exp (-u) := by
  simpa [gammaFunctional_one_zero_bounded, mul_assoc] using
    bernstein_chaining_bounded_additive_tail_base_lt hbdd
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
      hd₂_diag hd₂_symm hd₂_tri (ennrealGamma_one_zero_ne_top_bounded ⟨t₀, ht₀⟩) hfin₂ hX_cont
      (hasBernsteinIncrements_of_hasSubgaussianMGF
        (fun x hx y hy ↦ pseudometric_nonneg_of_bounded hd₂_diag hd₂_symm hd₂_tri hx hy) hsg)
      ht₀ (Δ₁ := 0) (fun _ _ ↦ le_rfl) hΔ₂ hu

/-- **Bounded-set sub-Gaussian additive generic chaining tail inequality (symmetric pairwise)**:
`μ.real {ω | 256 * γ_2(T, d₂) + 4 * √u * Δ₂ < sup_{s, t ∈ T} |X s ω - X t ω|} ≤ 4 * exp (-u)`. -/
theorem bernstein_chaining_bounded_subgaussian_additive_tail_lt
    {d : ℕ} {T : Set (Fin d → ℝ)} (hT : T.Nonempty) (hbdd : Bornology.IsBounded T)
    {d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {X : (Fin d → ℝ) → Ω → ℝ}
    (hd₂_diag : ∀ x ∈ T, d₂ x x = 0) (hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x)
    (hd₂_tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d₂ x z ≤ d₂ x y + d₂ y z)
    (hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hsg : ∀ s ∈ T, ∀ t ∈ T,
      HasSubgaussianMGF (fun ω ↦ X s ω - X t ω) ⟨d₂ s t ^ 2 / 2, by positivity⟩ μ)
    {Δ₂ : ℝ} (hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ Δ₂) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | 256 * gammaFunctional 2 T d₂ + 4 * Real.sqrt u * Δ₂ <
        sSup ((fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
      4 * Real.exp (-u) := by
  simpa [gammaFunctional_one_zero_bounded, mul_assoc] using
    bernstein_chaining_bounded_additive_tail_lt hbdd
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
      hd₂_diag hd₂_symm hd₂_tri (ennrealGamma_one_zero_ne_top_bounded hT) hfin₂ hX_cont
      (hasBernsteinIncrements_of_hasSubgaussianMGF
        (fun x hx y hy ↦ pseudometric_nonneg_of_bounded hd₂_diag hd₂_symm hd₂_tri hx hy) hsg)
      hT (Δ₁ := 0) (fun _ _ _ _ ↦ le_rfl) hΔ₂ hu

private lemma hasSubgaussianMGF_linear_weighted_gaussian {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (v : Fin d → ℝ) :
    HasSubgaussianMGF (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * v i)
      ⟨weightedEuclideanDist w v 0 ^ 2, sq_nonneg _⟩
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))) := by
  let γw := Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))
  have hcoord : ∀ i : Fin d,
      HasSubgaussianMGF (fun g : Fin d → ℝ ↦ g i) (Real.toNNReal (w i)) γw := fun i ↦ by
    have hid : HasSubgaussianMGF id (Real.toNNReal (w i)) (gaussianReal 0 (Real.toNNReal (w i))) :=
      ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
    have hmp := measurePreserving_eval (fun j : Fin d ↦ gaussianReal 0 (Real.toNNReal (w j))) i
    rwa [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable, hmp.map_eq]
  have hind : iIndepFun (fun i (g : Fin d → ℝ) ↦ v i * g i) γw :=
    iIndepFun_pi fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  let c : Fin d → ℝ≥0 := fun i ↦ ⟨v i ^ 2, sq_nonneg _⟩
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind
    (fun i (_ : i ∈ Finset.univ) ↦ (hcoord i).const_mul (v i))
  have hcongr : (fun g : Fin d → ℝ ↦ ∑ i : Fin d, v i * g i) =
      (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * v i) := by
    ext g; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc_eq : (∑ i : Fin d, c i * Real.toNNReal (w i)) =
      ⟨weightedEuclideanDist w v 0 ^ 2, sq_nonneg _⟩ := by
    apply NNReal.eq; rw [NNReal.coe_sum]
    change ∑ i : Fin d, v i ^ 2 * (Real.toNNReal (w i) : ℝ) = weightedEuclideanDist w v 0 ^ 2
    rw [weightedEuclideanDist_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i) (sq_nonneg _))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.coe_toNNReal (w i) (hw i), Pi.zero_apply, sub_zero]; ring
  rwa [hcongr, hc_eq] at hsum

private lemma hasBernsteinIncrements_weighted_gaussian {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (T : Set (Fin d → ℝ)) :
    HasBernsteinIncrements (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))) T
      (fun _ _ ↦ 0) (fun x y ↦ Real.sqrt 2 * weightedEuclideanDist w x y)
      (fun t g ↦ ∑ i : Fin d, g i * t i) := by
  refine hasBernsteinIncrements_of_hasSubgaussianMGF
    (fun x _ y _ ↦ mul_nonneg (Real.sqrt_nonneg 2) (weightedEuclideanDist_nonneg w x y))
    fun s _ t _ ↦ ?_
  have hdiff : (fun g : Fin d → ℝ ↦ (∑ i, g i * s i) - (∑ i, g i * t i)) =
      fun g ↦ ∑ i, g i * (s i - t i) := by ext g; simp only [← Finset.sum_sub_distrib, mul_sub]
  have hc_eq : (⟨(Real.sqrt 2 * weightedEuclideanDist w s t) ^ 2 / 2, by positivity⟩ : ℝ≥0) =
      ⟨weightedEuclideanDist w (s - t) 0 ^ 2, sq_nonneg _⟩ := by
    apply NNReal.eq; change (Real.sqrt 2 * weightedEuclideanDist w s t) ^ 2 / 2 =
      weightedEuclideanDist w (s - t) 0 ^ 2
    rw [mul_pow, Real.sq_sqrt zero_le_two, weightedEuclideanDist_def, weightedEuclideanDist_def,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))]
    have hsum_eq : ∑ i : Fin d, w i * (s i - t i) ^ 2 =
        ∑ i : Fin d, w i * ((s - t) i - (0 : Fin d → ℝ) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Pi.sub_apply]
    rw [hsum_eq]; ring
  rw [hdiff, hc_eq]; exact hasSubgaussianMGF_linear_weighted_gaussian hw (s - t)

private lemma weighted_gaussian_base_tail {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t₀ : Fin d → ℝ} {R u : ℝ} (hu : 0 < u) (hRt₀ : weightedEuclideanDist w t₀ 0 ≤ R) :
    (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))).real
        {g : Fin d → ℝ | Real.sqrt (2 * u) * R < |∑ i : Fin d, g i * t₀ i|} ≤
      2 * Real.exp (-u) := by
  let γw := Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))
  have hR : 0 ≤ R := (weightedEuclideanDist_nonneg w t₀ 0).trans hRt₀
  have hmgf := hasSubgaussianMGF_linear_weighted_gaussian hw t₀
  rcases eq_or_lt_of_le hR with rfl | hRp
  · have hzero : weightedEuclideanDist w t₀ 0 = 0 :=
      le_antisymm hRt₀ (weightedEuclideanDist_nonneg w t₀ 0)
    have hc0 : (⟨weightedEuclideanDist w t₀ 0 ^ 2, sq_nonneg _⟩ : ℝ≥0) = 0 := by ext; simp [hzero]
    rw [hc0] at hmgf
    have hnull : γw {g : Fin d → ℝ | Real.sqrt (2 * u) * 0 < |∑ i : Fin d, g i * t₀ i|} = 0 :=
      measure_mono_null (t := {g : Fin d → ℝ | ∑ i : Fin d, g i * t₀ i ≠ 0})
        (fun _ hg ↦ abs_pos.mp (by simpa using hg))
        (ae_iff.mp hmgf.ae_eq_zero_of_hasSubgaussianMGF_zero)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · have hmono : HasSubgaussianMGF (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * t₀ i)
        ⟨R ^ 2, sq_nonneg R⟩ γw := by
      refine ⟨hmgf.integrable_exp_mul, fun c ↦ (hmgf.mgf_le c).trans (Real.exp_le_exp.mpr ?_)⟩
      have hsq : weightedEuclideanDist w t₀ 0 ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (weightedEuclideanDist_nonneg w t₀ 0) hRt₀ 2
      exact (by nlinarith [sq_nonneg c] :
        weightedEuclideanDist w t₀ 0 ^ 2 * c ^ 2 / 2 ≤ R ^ 2 * c ^ 2 / 2)
    set ε : ℝ := Real.sqrt (2 * u) * R; have hε : 0 ≤ ε := by positivity
    have hsub : {g : Fin d → ℝ | ε < |∑ i : Fin d, g i * t₀ i|} ⊆
        {g : Fin d → ℝ | ε ≤ ∑ i : Fin d, g i * t₀ i} ∪
        {g : Fin d → ℝ | ε ≤ -(∑ i : Fin d, g i * t₀ i)} := fun g hg ↦ by
      have hg' : ε < |∑ i : Fin d, g i * t₀ i| := hg
      rcases le_or_gt 0 (∑ i : Fin d, g i * t₀ i) with h | h
      · exact Or.inl (le_of_lt (by rwa [abs_of_nonneg h] at hg'))
      · exact Or.inr (le_of_lt (by rwa [abs_of_neg h] at hg'))
    have hexp : -ε ^ 2 / (2 * (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0) : ℝ) = -u := by
      change -(Real.sqrt (2 * u) * R) ^ 2 / (2 * R ^ 2) = -u
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hRp.ne']
    calc γw.real {g : Fin d → ℝ | ε < |∑ i : Fin d, g i * t₀ i|}
        ≤ γw.real {g : Fin d → ℝ | ε ≤ ∑ i : Fin d, g i * t₀ i} +
            γw.real {g : Fin d → ℝ | ε ≤ -(∑ i : Fin d, g i * t₀ i)} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ Real.exp (-ε ^ 2 / (2 * (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0) : ℝ)) +
            Real.exp (-ε ^ 2 / (2 * (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0) : ℝ)) :=
          add_le_add (hmono.measure_ge_le hε) (hmono.neg.measure_ge_le hε)
      _ = 2 * Real.exp (-u) := by rw [hexp, two_mul]

private lemma weighted_gaussian_thresh_le {C c : ℝ} (hc : c * Real.sqrt 2 ≤ C)
    {γ R u : ℝ} (hγ : 0 ≤ γ) (hR : 0 ≤ R) :
    Real.sqrt (2 * u) * R + c * (Real.sqrt 2 * γ) +
        2 * (u * 0 + Real.sqrt u * (Real.sqrt 2 * (2 * R))) ≤
      C * γ + 8 * Real.sqrt u * R := by
  have h1 : Real.sqrt (2 * u) = Real.sqrt 2 * Real.sqrt u := Real.sqrt_mul zero_le_two u
  have hs2 : Real.sqrt 2 ≤ 8 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5s2 : 5 * Real.sqrt 2 ≤ 8 := by linarith
  have hR_term : Real.sqrt (2 * u) * R + 2 * (u * 0 + Real.sqrt u * (Real.sqrt 2 * (2 * R))) =
      (5 * Real.sqrt 2) * (Real.sqrt u * R) := by rw [h1]; ring
  have hR_le : (5 * Real.sqrt 2) * (Real.sqrt u * R) ≤ 8 * (Real.sqrt u * R) :=
    mul_le_mul_of_nonneg_right h5s2 (by positivity)
  have hγ_le : c * (Real.sqrt 2 * γ) ≤ C * γ := by nlinarith
  linarith

/-- **Weighted Gaussian process additive generic chaining tail inequality (finite `T`)**:
`γ_w.real {g | 91 * γ_2(T, d_w) + 8 * √u * R < sup_{t ∈ T} |∑ i, g i * t i|} ≤ 6 * exp (-u)`. -/
theorem weighted_gaussian_finset_additive_sup_tail_lt {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) {T : Finset (Fin d → ℝ)} (hT : T.Nonempty)
    {R : ℝ} (hR : ∀ t ∈ T, weightedEuclideanDist w t 0 ≤ R) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))).real
        {g : Fin d → ℝ | 91 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist w) +
            8 * Real.sqrt u * R <
          T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|)} ≤ 6 * Real.exp (-u) := by
  let t₀ := hT.choose; have ht₀ : t₀ ∈ T := hT.choose_spec
  have hR_nn : 0 ≤ R := (weightedEuclideanDist_nonneg w t₀ 0).trans (hR t₀ ht₀)
  let d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y ↦ Real.sqrt 2 * weightedEuclideanDist w x y
  have hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Real.sqrt 2 * (2 * R) := fun t ht ↦
    mul_le_mul_of_nonneg_left ((weightedEuclideanDist_triangle hw t 0 t₀).trans
      (by rw [weightedEuclideanDist_comm w 0 t₀]; linarith [hR t ht, hR t₀ ht₀]))
      (Real.sqrt_nonneg 2)
  have hchain := bernstein_chaining_additive_sup_tail_lt_of_base_tail hT
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
    (fun x _ ↦ by simp) (fun x _ y _ ↦ by rw [weightedEuclideanDist_comm])
    (fun x _ y _ z _ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (weightedEuclideanDist_triangle hw x y z) (Real.sqrt_nonneg 2))
    (hasBernsteinIncrements_weighted_gaussian hw (T : Set (Fin d → ℝ)))
    ht₀ (Δ₁ := 0) (fun _ _ ↦ le_rfl) hΔ₂ (weighted_gaussian_base_tail hw hu (hR t₀ ht₀)) hu
  have hγ2 : gammaFunctional 2 (T : Set (Fin d → ℝ)) d₂ =
      Real.sqrt 2 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist w) :=
    gammaFunctional_const_mul (Real.sqrt_nonneg 2)
  have hs2 : Real.sqrt 2 ≤ 91 / 64 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hthresh := weighted_gaussian_thresh_le (by linarith : (64 : ℝ) * Real.sqrt 2 ≤ 91)
    (gammaFunctional_nonneg 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist w)) hR_nn (u := u)
  have hsub :
      {g : Fin d → ℝ | 91 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist w) +
          8 * Real.sqrt u * R < T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|)} ⊆
        {g : Fin d → ℝ | Real.sqrt (2 * u) * R +
          64 * (gammaFunctional 1 (T : Set (Fin d → ℝ)) (fun _ _ ↦ 0) +
            gammaFunctional 2 (T : Set (Fin d → ℝ)) d₂) +
          2 * (u * 0 + Real.sqrt u * (Real.sqrt 2 * (2 * R))) <
          T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|)} := fun g (hg : _ < _) ↦ by
    change _ < _; rw [gammaFunctional_one_zero_bounded, zero_add, hγ2]
    exact lt_of_le_of_lt hthresh hg
  exact (measureReal_mono hsub).trans (hchain.trans_eq (by ring))

/-- **Weighted Gaussian process additive generic chaining tail inequality (bounded `T`)**:
`γ_w.real {g | 182 * γ_2(T, d_w) + 8 * √u * R < sup_{t ∈ T} |∑ i, g i * t i|} ≤ 6 * exp (-u)`. -/
theorem weighted_gaussian_bounded_additive_sup_tail_lt {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) {T : Set (Fin d → ℝ)} (hT : T.Nonempty) (hbdd : Bornology.IsBounded T)
    {R : ℝ} (hR : ∀ t ∈ T, weightedEuclideanDist w t 0 ≤ R) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (w i))).real
        {g : Fin d → ℝ | 182 * gammaFunctional 2 T (weightedEuclideanDist w) +
            8 * Real.sqrt u * R <
          sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T)} ≤ 6 * Real.exp (-u) := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hR_nn : 0 ≤ R := (weightedEuclideanDist_nonneg w t₀ 0).trans (hR t₀ ht₀)
  let d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y ↦ Real.sqrt 2 * weightedEuclideanDist w x y
  have hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤ := by
    have hmul : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) =
        ENNReal.ofReal (Real.sqrt 2) *
          ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (weightedEuclideanDist w x y)) := by
      rw [← ennrealGamma_const_mul ENNReal.ofReal_ne_top]
      congr 1; funext x y; exact ENNReal.ofReal_mul (Real.sqrt_nonneg 2)
    rw [hmul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ennrealGamma_two_weighted_ne_top_of_isBounded hw hbdd)
  have hΔ₂ : ∀ t ∈ T, d₂ t t₀ ≤ Real.sqrt 2 * (2 * R) := fun t ht ↦
    mul_le_mul_of_nonneg_left ((weightedEuclideanDist_triangle hw t 0 t₀).trans
      (by rw [weightedEuclideanDist_comm w 0 t₀]; linarith [hR t ht, hR t₀ ht₀]))
      (Real.sqrt_nonneg 2)
  have hchain := bernstein_chaining_bounded_additive_sup_tail_lt_of_base_tail hbdd
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
    (fun x _ ↦ by change Real.sqrt 2 * weightedEuclideanDist w x x = 0; simp)
    (fun x _ y _ ↦ by
      change Real.sqrt 2 * weightedEuclideanDist w x y =
        Real.sqrt 2 * weightedEuclideanDist w y x
      rw [weightedEuclideanDist_comm])
    (fun x _ y _ z _ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (weightedEuclideanDist_triangle hw x y z) (Real.sqrt_nonneg 2))
    (ennrealGamma_one_zero_ne_top_bounded ⟨t₀, ht₀⟩) hfin₂ (fun _ ↦ by fun_prop)
    (hasBernsteinIncrements_weighted_gaussian hw T) ht₀
    (Δ₁ := 0) (fun _ _ ↦ le_rfl) hΔ₂ (weighted_gaussian_base_tail hw hu (hR t₀ ht₀)) hu
  have hγ2 : gammaFunctional 2 T d₂ =
      Real.sqrt 2 * gammaFunctional 2 T (weightedEuclideanDist w) :=
    gammaFunctional_const_mul (Real.sqrt_nonneg 2)
  have hs2 : Real.sqrt 2 ≤ 182 / 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hthresh := weighted_gaussian_thresh_le (by linarith : (128 : ℝ) * Real.sqrt 2 ≤ 182)
    (gammaFunctional_nonneg 2 T (weightedEuclideanDist w)) hR_nn (u := u)
  have hsub :
      {g : Fin d → ℝ | 182 * gammaFunctional 2 T (weightedEuclideanDist w) + 8 * Real.sqrt u * R <
          sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T)} ⊆
        {g : Fin d → ℝ | Real.sqrt (2 * u) * R +
          128 * (gammaFunctional 1 T (fun _ _ ↦ 0) + gammaFunctional 2 T d₂) +
          2 * (u * 0 + Real.sqrt u * (Real.sqrt 2 * (2 * R))) <
          sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T)} := fun g (hg : _ < _) ↦ by
    change _ < _; rw [gammaFunctional_one_zero_bounded, zero_add, hγ2]
    exact lt_of_le_of_lt hthresh hg
  exact (measureReal_mono hsub).trans (hchain.trans_eq (by ring))

private lemma hasBernsteinIncrements_coord0_stdGaussian_bdd (T : Set (Fin 2 → ℝ)) :
    HasBernsteinIncrements (gaussianReal 0 1) T
      (fun x y ↦ |x 1 - y 1|) (fun x y ↦ Real.sqrt 2 * |x 0 - y 0|)
      (fun t ω ↦ ω * t 0) := by
  have hsg : HasBernsteinIncrements (gaussianReal 0 1) T
      (fun _ _ ↦ 0) (fun x y ↦ Real.sqrt 2 * |x 0 - y 0|) (fun t ω ↦ ω * t 0) := by
    refine hasBernsteinIncrements_of_hasSubgaussianMGF (fun _ _ _ _ ↦ by positivity) ?_
    intro s _ t _
    have hsub : (fun ω : ℝ ↦ ω * s 0 - ω * t 0) = fun ω ↦ (s 0 - t 0) * ω := by ext ω; ring
    have hid : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
      ⟨fun u ↦ integrable_exp_mul_gaussianReal u, fun u ↦ by rw [mgf_id_gaussianReal]; simp⟩
    have hnn : (⟨(Real.sqrt 2 * |s 0 - t 0|) ^ 2 / 2, by positivity⟩ : ℝ≥0) =
        ⟨(s 0 - t 0) ^ 2, sq_nonneg _⟩ * 1 := by
      apply NNReal.eq; change (Real.sqrt 2 * |s 0 - t 0|) ^ 2 / 2 = (s 0 - t 0) ^ 2 * 1
      simp only [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
    rw [hsub, hnn]; exact hid.const_mul (s 0 - t 0)
  rw [hasBernsteinIncrements_def] at hsg ⊢
  intro s hs t ht u hu r hr _ hr2; exact hsg s hs t ht u hu r hr (by simp [hu.le]) hr2

private lemma fin2_d1_d2_tri_bdd (x y z : Fin 2 → ℝ) :
    |x 1 - z 1| ≤ |x 1 - y 1| + |y 1 - z 1| ∧
      Real.sqrt 2 * |x 0 - z 0| ≤ Real.sqrt 2 * |x 0 - y 0| + Real.sqrt 2 * |y 0 - z 0| :=
  ⟨abs_sub_le (x 1) (y 1) (z 1), by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le (x 0) (y 0) (z 0))
      (Real.sqrt_nonneg 2)⟩

/-- Positive non-vacuity witness on the closed unit ball `Metric.closedBall (0 : Fin 2 → ℝ) 1`
with all four geometric quantities strictly positive (`0 < γ₁, γ₂, Δ₁, Δ₂`) and the bounded-set
additive tail inequality satisfied for all `u > 0`. -/
theorem exists_additive_bernstein_chaining_bounded_witness :
    ∃ (T : Set (Fin 2 → ℝ)) (d₁ d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (X : (Fin 2 → ℝ) → ℝ → ℝ) (Δ₁ Δ₂ : ℝ),
      T.Nonempty ∧ Bornology.IsBounded T ∧
      HasBernsteinIncrements (gaussianReal 0 1) T d₁ d₂ X ∧
      0 < gammaFunctional 1 T d₁ ∧ 0 < gammaFunctional 2 T d₂ ∧ 0 < Δ₁ ∧ 0 < Δ₂ ∧
      (∀ u > 0, (gaussianReal 0 1).real
        {ω | 256 * (gammaFunctional 1 T d₁ + gammaFunctional 2 T d₂) +
            4 * (u * Δ₁ + Real.sqrt u * Δ₂) <
          sSup ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ |X p.1 ω - X p.2 ω|) '' (T ×ˢ T))} ≤
        4 * Real.exp (-u)) := by
  let T : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) 1
  let d₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ |x 1 - y 1|
  let d₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ Real.sqrt 2 * |x 0 - y 0|
  let X : (Fin 2 → ℝ) → ℝ → ℝ := fun t ω ↦ ω * t 0
  have hTne : T.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hTbdd : Bornology.IsBounded T := Metric.isBounded_closedBall
  have hd₁_symm : ∀ x ∈ T, ∀ y ∈ T, d₁ x y = d₁ y x := fun _ _ _ _ ↦ abs_sub_comm _ _
  have hd₂_symm : ∀ x ∈ T, ∀ y ∈ T, d₂ x y = d₂ y x := fun _ _ _ _ ↦ by simp only [d₂, abs_sub_comm]
  have hfin₁ : ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ennrealGamma_one_ne_top_of_subset_closedBall zero_le_one subset_rfl)
      (ennrealGamma_mono_dist fun x _ y _ ↦ ENNReal.ofReal_le_ofReal
        (by simpa [d₁, Real.norm_eq_abs] using norm_le_pi_norm (x - y) 1))
  have hfin₂ : ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤ := by
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    have hd2_eq : d₂ = weightedEuclideanDist w := by
      ext x y; rw [weightedEuclideanDist_def, Fin.sum_univ_two]
      simp [d₂, w, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
    rw [hd2_eq]; exact ennrealGamma_two_weighted_ne_top_of_isBounded
      (fun i ↦ by fin_cases i <;> simp [w]) hTbdd
  have hbern := hasBernsteinIncrements_coord0_stdGaussian_bdd T
  have he_mem : ∀ j : Fin 2, (fun i : Fin 2 ↦ if i = j then (1 : ℝ) else 0) ∈ T := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases j <;> fin_cases i <;> simp
  have hγ₁ : 0 < gammaFunctional 1 T d₁ := by
    have hdiam := dist_le_two_mul_gammaFunctional (p := 1) (T := T) (d := d₁)
      (fun _ _ _ _ ↦ abs_nonneg _) hd₁_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri_bdd x y z).1)
      hfin₁ (Metric.mem_closedBall_self zero_le_one) (he_mem 1)
    have hd : d₁ 0 (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) = 1 := by simp [d₁]
    linarith
  have hγ₂ : 0 < gammaFunctional 2 T d₂ := by
    have hdiam := dist_le_two_mul_gammaFunctional (p := 2) (T := T) (d := d₂)
      (fun _ _ _ _ ↦ by positivity) hd₂_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri_bdd x y z).2)
      hfin₂ (Metric.mem_closedBall_self zero_le_one) (he_mem 0)
    have hd : d₂ 0 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = Real.sqrt 2 := by simp [d₂]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hcoord_le : ∀ s ∈ T, ∀ j : Fin 2, |s j| ≤ 1 := fun s hs j ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm s j).trans
      (by simpa [T, Metric.mem_closedBall, dist_zero_right] using hs)
  have hΔ₁ : ∀ s ∈ T, ∀ t ∈ T, d₁ s t ≤ (2 : ℝ) := fun s hs t ht ↦ by
    have htri : |s 1 - t 1| ≤ |s 1| + |t 1| := by simpa [abs_neg] using abs_sub (s 1) (t 1)
    dsimp only [d₁]; linarith [hcoord_le s hs 1, hcoord_le t ht 1]
  have hΔ₂ : ∀ s ∈ T, ∀ t ∈ T, d₂ s t ≤ 2 * Real.sqrt 2 := fun s hs t ht ↦ by
    have htri : |s 0 - t 0| ≤ |s 0| + |t 0| := by simpa [abs_neg] using abs_sub (s 0) (t 0)
    dsimp only [d₂]; nlinarith [Real.sqrt_nonneg 2, hcoord_le s hs 0, hcoord_le t ht 0]
  refine ⟨T, d₁, d₂, X, 2, 2 * Real.sqrt 2, hTne, hTbdd, hbern, hγ₁, hγ₂, by positivity,
    by positivity, fun u hu ↦ bernstein_chaining_bounded_additive_tail_lt hTbdd
      (fun x _ ↦ by simp [d₁]) hd₁_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri_bdd x y z).1)
      (fun x _ ↦ by simp [d₂]) hd₂_symm (fun x _ y _ z _ ↦ (fin2_d1_d2_tri_bdd x y z).2)
      hfin₁ hfin₂ (fun ω ↦ continuous_const.mul (continuous_apply 0)) hbern hTne hΔ₁ hΔ₂ hu⟩

end BoundedSubgaussianAndWeightedGaussian

end ProbabilityTheory
