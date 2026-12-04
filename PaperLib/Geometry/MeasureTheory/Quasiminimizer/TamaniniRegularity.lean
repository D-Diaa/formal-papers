/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.Quasiminimizer.HolderConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Meta.Megatheorem

/-!
# Tamanini's $C^{1,1/2}$ Perimeter Quasiminimizer Regularity Theorem

This module formalizes Italo Tamanini's $C^{1,1/2}$ regularity and normal-graph $C^{1,\alpha}$
compactness theorem for perimeter $\omega$-quasiminimizers as a canonical `megatheorem` pillar on
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence (1 / 2)`, accompanied by
`@[megatheorem_corollary]` specializations to Euclidean balls and unmarked base-case and oscillatory
sharpness theorems proved under standard Lean axioms.

## Main results

- `PaperLib.Geometry.MeasureTheory.oscillatoryBallProfile`,
  `PaperLib.Geometry.MeasureTheory.oscillatoryBallProfile_def`,
  `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet`,
  `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet_def`,
  `PaperLib.Geometry.MeasureTheory.mem_oscillatoryBallSet`,
  `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet_subset_ball`,
  `PaperLib.Geometry.MeasureTheory.tendsto_volume_symmDiff_oscillatoryBallSet`,
  `PaperLib.Geometry.MeasureTheory.not_hasNormalGraphC1HolderConvergence_oscillatoryBallSet`:
  oscillatory planar star-shaped perturbations failing normal `C^{1,β}` graph convergence.
- `PaperLib.Geometry.MeasureTheory.tamanini_const_ball_base_case`: base case (under standard Lean
  axioms) verifying every hypothesis and `HasNormalGraphC1HolderConvergence (1 / 2)` for constant
  Euclidean ball sequences in dimensions `2 ≤ finrank ℝ E`.
- `PaperLib.Geometry.MeasureTheory.not_tamanini_without_quasiminimality`: sharpness counterexample
  (under standard Lean axioms) proving that the uniformly bounded planar sequence
  `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet` satisfies `L¹` convergence to the bounded
  `C³` quasiminimizer `ball 0 1` yet fails `HasNormalGraphC1HolderConvergence (1 / 2)` when uniform
  `ω`-quasiminimality is dropped.
- `PaperLib.Geometry.MeasureTheory.tamanini_quasiminimizer_c1Half_regularity`: canonical
  `megatheorem` stating that in dimension `2 ≤ Module.finrank ℝ E`, for `0 ≤ ω`, `0 < R`, a
  nonempty bounded `C³` domain `E₀ ⊆ ball 0 R` that is an `ω`-quasiminimizer on `⊤`, and any
  sequence `E_seq` of `ω`-quasiminimizers on `⊤` with `E_seq h ⊆ ball 0 R` and
  `volume (E_seq h ∆ E₀) → 0`, `HasNormalGraphC1HolderConvergence (1 / 2) E₀ E_seq` holds.
- `PaperLib.Geometry.MeasureTheory.tamanini_ball_c1Half_convergence`: `@[megatheorem_corollary]`
  specializing normal-graph `C^{1,1/2}` convergence toward a centered ball `ball 0 r` (`r > 0`)
  for uniformly bounded `ω₀`-quasiminimizer sequences.
- `PaperLib.Geometry.MeasureTheory.tamanini_ball_starShaped_regularity`: `@[megatheorem_corollary]`
  giving star-shaped spherical radial-profile representation
  `∂(E_seq h)^{(1)} = {r (1 + ψ_h(u)) u | u ∈ S^{n-1}}` with `C^{1,1/2}` profiles converging to `0`
  in `C^{1,α}(S^{n-1})` for all `α ∈ (0, 1 / 2)` and vanishing spherical Lipschitz constants.

## References

- I. Tamanini, *Boundaries of Caccioppoli sets with Hölder-continuous normal vector*,
  *J. Reine Angew. Math.* **334** (1982), 27–39, doi:10.1515/crll.1982.334.27.
- I. Tamanini, *Regularity results for almost minimal oriented hypersurfaces in $\mathbb{R}^N$*,
  *Quad. Dip. Mat. Univ. Lecce* **1** (1984), Theorem 1.9.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Studies in
  Advanced Mathematics **135**, Cambridge University Press, 2012, Theorems 21.8 and 26.6,
  ISBN 978-1-107-02103-7, doi:10.1017/CBO9781139108133.
- E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Monographs in Mathematics
  **80**, Birkhäuser, Boston, 1984, ISBN 978-0-8176-3153-6, doi:10.1007/978-1-4684-9486-0.
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

/-! ### 1. Oscillatory Counterexample and Base Case (under standard Lean axioms) -/

section StandardLeanAxiomsWitnesses

/-- Oscillatory radial perturbation profile on `EuclideanSpace ℝ (Fin 2)` with amplitude
`(h + 4) ^ (-1 / 2)` and frequency `h + 4`. -/
@[expose]
def oscillatoryBallProfile (h : ℕ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((h + 4 : ℝ) ^ (-1 / 2 : ℝ)) * Real.cos ((h + 4 : ℝ) * u 0)

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.oscillatoryBallProfile`. -/
theorem oscillatoryBallProfile_def (h : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    oscillatoryBallProfile h u = ((h + 4 : ℝ) ^ (-1 / 2 : ℝ)) * Real.cos ((h + 4 : ℝ) * u 0) :=
  rfl

/-- Star-shaped domain in `EuclideanSpace ℝ (Fin 2)` bounded by radius
`1 + oscillatoryBallProfile h u`. -/
@[expose]
def oscillatoryBallSet (h : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    y = (t * (1 + oscillatoryBallProfile h u)) • u}

/-- Unfolding definition of `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet`. -/
theorem oscillatoryBallSet_def (h : ℕ) :
    oscillatoryBallSet h = {y | ∃ t ∈ Ico (0 : ℝ) 1,
      ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        y = (t * (1 + oscillatoryBallProfile h u)) • u} := rfl

/-- Membership characterization for `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet`. -/
theorem mem_oscillatoryBallSet {h : ℕ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ oscillatoryBallSet h ↔
      ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        y = (t * (1 + oscillatoryBallProfile h u)) • u := Iff.rfl

private lemma oscillatoryBallProfile_abs_le (h : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    |oscillatoryBallProfile h u| ≤ (h + 4 : ℝ) ^ (-1 / 2 : ℝ) := by
  rw [oscillatoryBallProfile_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (Real.abs_cos_le_one _)

private lemma oscillatoryBallAmp_le_half (h : ℕ) : ((h + 4 : ℝ) ^ (-1 / 2 : ℝ)) ≤ 1 / 2 := by
  have h4 : (4 : ℝ) ≤ (h + 4 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
  rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, one_div]
  refine inv_anti₀ two_pos ?_
  calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    _ ≤ Real.sqrt (h + 4 : ℝ) := Real.sqrt_le_sqrt h4

/-- Every `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet h` is uniformly bounded inside
`ball 0 2`. -/
theorem oscillatoryBallSet_subset_ball (h : ℕ) :
    oscillatoryBallSet h ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rintro _ ⟨t, ⟨ht0, ht1⟩, u, hu, rfl⟩
  have hbd := abs_le.mp ((oscillatoryBallProfile_abs_le h u).trans (oscillatoryBallAmp_le_half h))
  have hpos : 0 < 1 + oscillatoryBallProfile h u := by linarith [hbd.1]
  have hle : 1 + oscillatoryBallProfile h u ≤ 3 / 2 := by linarith [hbd.2]
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ht0 hpos.le), show ‖u‖ = 1 by simpa using hu, mul_one]
  nlinarith

/-- The oscillatory perturbations `PaperLib.Geometry.MeasureTheory.oscillatoryBallSet h` converge
in `L¹` to `ball 0 1`. -/
theorem tendsto_volume_symmDiff_oscillatoryBallSet :
    Tendsto (fun h ↦ volume (oscillatoryBallSet h ∆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun h ↦ (h + 4 : ℝ) ^ (-1 / 2 : ℝ)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun h : ℕ ↦ ((h : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun h : ℕ ↦ Real.sqrt (((h : ℝ) + 4)⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at this
    refine h2.congr fun h ↦ ?_
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    dsimp [ε]; congr 1; norm_num
  have hsub (h : ℕ) : oscillatoryBallSet h ∆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) (1 + ε h) \
        ball (0 : EuclideanSpace ℝ (Fin 2)) (1 - ε h) := by
    intro y hy
    have hεh : ε h ≤ 1 / 2 := oscillatoryBallAmp_le_half h
    have hε_pos : 0 < ε h := Real.rpow_pos_of_pos (by positivity) _
    have hmem_in : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 - ε h) ⊆ oscillatoryBallSet h := by
      intro z hz
      by_cases hz0 : z = 0
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, WithLp.toLp 2 ![0, 1], by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_two], by simp [hz0]⟩
      · set u := ‖z‖⁻¹ • z
        have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [u, norm_smul, hz0]
        have hbd := abs_le.mp (oscillatoryBallProfile_abs_le h u)
        have hrad : 1 - ε h ≤ 1 + oscillatoryBallProfile h u := by dsimp [ε]; linarith [hbd.1]
        have hpos : 0 < 1 + oscillatoryBallProfile h u := by linarith
        refine ⟨‖z‖ / (1 + oscillatoryBallProfile h u),
          ⟨div_nonneg (norm_nonneg z) hpos.le,
            (div_lt_one hpos).mpr (lt_of_lt_of_le (by simpa [mem_ball] using hz) hrad)⟩, u, hu, ?_⟩
        rw [div_mul_cancel₀ _ hpos.ne', smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0)]
    have hmem_out : oscillatoryBallSet h ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 + ε h) := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, u, hu, rfl⟩
      have hbd := abs_le.mp (oscillatoryBallProfile_abs_le h u)
      have hrad : 1 + oscillatoryBallProfile h u ≤ 1 + ε h := by dsimp [ε]; linarith [hbd.2]
      have hpos : 0 < 1 + oscillatoryBallProfile h u := by dsimp [ε] at hεh; linarith [hbd.1]
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht0 hpos.le), show ‖u‖ = 1 by simpa using hu, mul_one]
      nlinarith
    rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact ⟨hmem_out h1', fun h3 ↦ h2' (ball_subset_ball (by linarith) h3)⟩
    · exact ⟨ball_subset_ball (by linarith) h1', fun h3 ↦ h2' (hmem_in h3)⟩
  have hlim : Tendsto (fun h : ℕ ↦
      ENNReal.ofReal ((1 + ε h) ^ 2 - (1 - ε h) ^ 2) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun h : ℕ ↦ (1 + ε h) ^ 2 - (1 - ε h) ^ 2) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hε0).pow 2
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hε0).pow 2
      simpa using h1.sub h2
    have hfin : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ∞ :=
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).ne
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hr) (Or.inr hfin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) (fun h ↦ ?_)
  have hεh : ε h ≤ 1 / 2 := oscillatoryBallAmp_le_half h
  have hε_pos : 0 < ε h := Real.rpow_pos_of_pos (by positivity) _
  calc volume (oscillatoryBallSet h ∆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      ≤ volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 + ε h) \
          ball (0 : EuclideanSpace ℝ (Fin 2)) (1 - ε h)) := measure_mono (hsub h)
    _ = volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 + ε h)) -
          volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 - ε h)) :=
        measure_sdiff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
          measure_ball_lt_top.ne
    _ = ENNReal.ofReal ((1 + ε h) ^ 2 - (1 - ε h) ^ 2) *
          volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 2)) (r := 1 + ε h) (by linarith),
          Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 2)) (r := 1 - ε h) (by linarith),
          finrank_euclideanSpace_fin, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
          ENNReal.ofReal_sub _ (sq_nonneg _)]

private lemma isOpen_starShaped_of_continuousOn
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcont : ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hpos : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < φ u)
    {c : ℝ} (hc : 0 < c) (hge : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, c ≤ φ u) :
    IsOpen {y : EuclideanSpace ℝ (Fin 2) |
      ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * φ u) • u} := by
  have heq : {y : EuclideanSpace ℝ (Fin 2) |
        ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * φ u) • u} =
      ball 0 c ∪ ({y : EuclideanSpace ℝ (Fin 2) | y ≠ 0} ∩
        {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ < φ (‖y‖⁻¹ • y)}) := by
    ext y; simp only [mem_ofPred_eq, mem_union, mem_ball, dist_zero_right, mem_inter_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, u, hu, rfl⟩
      by_cases ht' : t = 0
      · left; simp [ht', hc]
      · right
        have hmul : 0 < t * φ u := mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht')) (hpos u hu)
        have hny : ‖(t * φ u) • u‖ = t * φ u := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmul, show ‖u‖ = 1 by simpa using hu, mul_one]
        refine ⟨by rw [← norm_pos_iff, hny]; exact hmul, ?_⟩
        rw [hny, inv_smul_smul₀ hmul.ne']; exact mul_lt_of_lt_one_left (hpos u hu) ht1
    · rintro (hlt | ⟨hy0, hlt⟩)
      · by_cases hy0 : y = 0
        · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, WithLp.toLp 2 ![0, 1], by
            simp [EuclideanSpace.norm_eq, Fin.sum_univ_two], by simp [hy0]⟩
        · set u := ‖y‖⁻¹ • y
          have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [u, norm_smul, hy0]
          refine ⟨‖y‖ / φ u, ⟨div_nonneg (norm_nonneg y) (hpos u hu).le,
            (div_lt_one (hpos u hu)).mpr (lt_of_lt_of_le hlt (hge u hu))⟩, u, hu, ?_⟩
          rw [div_mul_cancel₀ _ (hpos u hu).ne', smul_inv_smul₀ (norm_ne_zero_iff.mpr hy0)]
      · set u := ‖y‖⁻¹ • y
        have hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [u, norm_smul, hy0]
        refine ⟨‖y‖ / φ u, ⟨div_nonneg (norm_nonneg y) (hpos u hu).le,
          (div_lt_one (hpos u hu)).mpr hlt⟩, u, hu, ?_⟩
        rw [div_mul_cancel₀ _ (hpos u hu).ne', smul_inv_smul₀ (norm_ne_zero_iff.mpr hy0)]
  rw [heq]
  refine isOpen_ball.union ?_
  have hdir : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹ • y) {y | y ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul continuousOn_id
  have hcomp : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (‖y‖⁻¹ • y) - ‖y‖) {y | y ≠ 0} :=
    (hcont.comp hdir fun y hy ↦ by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]).sub continuous_norm.continuousOn
  have hopen := hcomp.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := (0 : ℝ)))
  convert hopen using 1; ext y; simp [sub_pos]

private lemma starShaped_profile_eq_of_ae {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc₁ : ContinuousOn φ₁ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hc₂ : ContinuousOn φ₂ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hp₁ : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 1 / 2 ≤ φ₁ u)
    (hp₂ : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 1 / 2 ≤ φ₂ u)
    (hae : {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
        ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * φ₁ u) • u} =ᵐ[volume]
      {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
        ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * φ₂ u) • u})
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    φ₁ u = φ₂ u := by
  have hle_of {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
      (h1 : ContinuousOn ψ₁ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (h2 : ContinuousOn ψ₂ (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (hg1 : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 1 / 2 ≤ ψ₁ w)
      (hg2 : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 1 / 2 ≤ ψ₂ w)
      (hnull : volume ({y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * ψ₁ w) • w} \
        {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * ψ₂ w) • w}) = 0) :
      ψ₁ u ≤ ψ₂ u := by
    by_contra hlt; push Not at hlt
    have hpos1 (w : EuclideanSpace ℝ (Fin 2)) (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        0 < ψ₁ w := by linarith [hg1 w hw]
    have hpos2 (w : EuclideanSpace ℝ (Fin 2)) (hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        0 < ψ₂ w := by linarith [hg2 w hw]
    have hopen1 := isOpen_starShaped_of_continuousOn h1 hpos1 (by norm_num : (0 : ℝ) < 1 / 2) hg1
    have hdir : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹ • y) {y | y ≠ 0} :=
      (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul continuousOn_id
    have hgt_open : IsOpen ({y : EuclideanSpace ℝ (Fin 2) | y ≠ 0} ∩
        {y | ψ₂ (‖y‖⁻¹ • y) < ‖y‖}) := by
      have hc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖y‖ - ψ₂ (‖y‖⁻¹ • y)) {y | y ≠ 0} :=
        continuous_norm.continuousOn.sub (h2.comp hdir fun y hy ↦ by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
      convert hc.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := (0 : ℝ))) using 1
      ext y; simp [sub_pos]
    set r₀ := (ψ₁ u + ψ₂ u) / 2
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith [hpos1 u hu, hpos2 u hu]
    set y₀ := r₀ • u
    have hny₀ : ‖y₀‖ = r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, show ‖u‖ = 1 by simpa using hu, mul_one]
    have hy₀_mem : y₀ ∈ {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * ψ₁ w) • w} ∩
        ({y | y ≠ 0} ∩ {y | ψ₂ (‖y‖⁻¹ • y) < ‖y‖}) :=
      ⟨⟨r₀ / ψ₁ u, ⟨div_nonneg hr₀.le (hpos1 u hu).le,
        (div_lt_one (hpos1 u hu)).mpr (by dsimp [r₀]; linarith)⟩, u, hu,
        by rw [div_mul_cancel₀ _ (hpos1 u hu).ne']⟩,
       by change y₀ ≠ 0; rw [← norm_pos_iff, hny₀]; exact hr₀,
       by change ψ₂ (‖y₀‖⁻¹ • y₀) < ‖y₀‖; rw [hny₀, inv_smul_smul₀ hr₀.ne']; dsimp [r₀]; linarith⟩
    have hsub : {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * ψ₁ w) • w} ∩
        ({y | y ≠ 0} ∩ {y | ψ₂ (‖y‖⁻¹ • y) < ‖y‖}) ⊆
        {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * ψ₁ w) • w} \
        {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * ψ₂ w) • w} := by
      intro y ⟨hy1, hy2, hy3⟩
      refine ⟨hy1, fun hmem ↦ ?_⟩
      rcases hmem with ⟨t, ⟨ht0, ht1⟩, w, hw, rfl⟩
      have hm : 0 < t * ψ₂ w :=
        mul_pos (lt_of_le_of_ne ht0 (Ne.symm fun ht' ↦ hy2 (by simp [ht']))) (hpos2 w hw)
      have hnw : ‖(t * ψ₂ w) • w‖ = t * ψ₂ w := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm, show ‖w‖ = 1 by simpa using hw, mul_one]
      change ψ₂ (‖(t * ψ₂ w) • w‖⁻¹ • ((t * ψ₂ w) • w)) < ‖(t * ψ₂ w) • w‖ at hy3
      rw [hnw, inv_smul_smul₀ hm.ne'] at hy3
      exact not_lt.mpr (mul_le_of_le_one_left (hpos2 w hw).le ht1.le) hy3
    exact (lt_of_lt_of_le ((hopen1.inter hgt_open).measure_pos volume ⟨y₀, hy₀_mem⟩)
      (measure_mono hsub)).ne' hnull
  exact le_antisymm (hle_of hc₁ hc₂ hp₁ hp₂ (ae_eq_set.mp hae).1)
    (hle_of hc₂ hc₁ hp₂ hp₁ (ae_eq_set.mp hae).2)

/-- **Sharpness counterexample (under standard Lean axioms):** the oscillatory sequence
`PaperLib.Geometry.MeasureTheory.oscillatoryBallSet` in `EuclideanSpace ℝ (Fin 2)` is uniformly
bounded and converges to `ball 0 1` in `L¹`, yet for every `β : ℝ` fails
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence β` because its radial
Lipschitz constant fails to vanish. -/
theorem not_hasNormalGraphC1HolderConvergence_oscillatoryBallSet :
    ∀ β : ℝ, ¬ HasNormalGraphC1HolderConvergence β
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) oscillatoryBallSet := by
  intro β hconv
  have hfin2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [finrank_euclideanSpace_fin]
  have hcont_osc (h : ℕ) : Continuous (oscillatoryBallProfile h) := by
    rw [show oscillatoryBallProfile h = fun u ↦
        ((h + 4 : ℝ) ^ (-1 / 2 : ℝ)) * Real.cos ((h + 4 : ℝ) * u 0) from
      funext (oscillatoryBallProfile_def h)]
    exact continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)))
  have hge_osc (h : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
      1 / 2 ≤ 1 + oscillatoryBallProfile h u := by
    have hbd :=
      (oscillatoryBallProfile_abs_le h u).trans (oscillatoryBallAmp_le_half h)
    linarith [(abs_le.mp hbd).1]
  have hopen_osc (h : ℕ) : IsOpen (oscillatoryBallSet h) :=
    isOpen_starShaped_of_continuousOn (continuous_const.add (hcont_osc h)).continuousOn
      (fun u _ ↦ by linarith [hge_osc h u]) (by norm_num : (0 : ℝ) < 1 / 2)
      (fun u _ ↦ hge_osc h u)
  obtain ⟨h₁, ψ, _, hreg, _, hint, _, L, hL0, hLip⟩ :=
    hconv.ball_starShaped hfin2 one_pos (fun h ↦ (hopen_osc h).measurableSet.nullMeasurableSet)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hL0) (2 / Real.pi) (div_pos two_pos Real.pi_pos)
  set h := max h₁ N₀
  have hh1 : h ≥ h₁ := le_max_left _ _
  have hLh_lt : (L h : ℝ) < 2 / Real.pi := by
    have := hN₀ h (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at this
  have hψ_eq (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      ψ h u = oscillatoryBallProfile h u := by
    have hae := (hint h hh1).2
    rw [(hint h hh1).1] at hae
    have hae' : {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            y = (t * (1 + oscillatoryBallProfile h w)) • w} =ᵐ[volume]
        {y : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Ico (0 : ℝ) 1,
          ∃ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, y = (t * (1 + ψ h w)) • w} := by
      simpa only [oscillatoryBallSet_def, mul_one] using hae
    have heq := starShaped_profile_eq_of_ae (continuous_const.add (hcont_osc h)).continuousOn
      (continuousOn_const.add (hLip h hh1).continuousOn) (fun w _ ↦ hge_osc h w)
      (fun w hw ↦ by dsimp only [Pi.add_apply]; linarith [(abs_lt.mp ((hreg h hh1).2 w hw)).1])
      hae' hu
    dsimp only [Pi.add_apply] at heq; linarith
  set N : ℝ := (h : ℝ) + 4
  have hN4 : 4 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hN_pos : 0 < N := by linarith
  have hpiN : Real.pi / N < 1 := (div_lt_one hN_pos).mpr (by linarith [Real.pi_lt_four])
  have h1m : 0 ≤ 1 - (Real.pi / N) ^ 2 := by
    have : (Real.pi / N) ^ 2 < 1 := by nlinarith [div_pos Real.pi_pos hN_pos]
    linarith
  set u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set u₂ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.pi / N, Real.sqrt (1 - (Real.pi / N) ^ 2)]
  have hu₁ : u₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [u₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hu₂ : u₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u₂, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sq_sqrt h1m, add_sub_cancel, Real.sqrt_one]
  have hlip_u := (lipschitzOnWith_iff_dist_le_mul.mp (hLip h hh1)) u₁ hu₁ u₂ hu₂
  rw [hψ_eq u₁ hu₁, hψ_eq u₂ hu₂, Real.dist_eq] at hlip_u
  have hv₁ : oscillatoryBallProfile h u₁ = N ^ (-1 / 2 : ℝ) := by
    simp [oscillatoryBallProfile_def, u₁, N]
  have hv₂ : oscillatoryBallProfile h u₂ = -(N ^ (-1 / 2 : ℝ)) := by
    have harg : N * u₂ 0 = Real.pi := by simp [u₂, mul_div_cancel₀ _ hN_pos.ne']
    simp [oscillatoryBallProfile_def, N, harg]
  have hdist_le : dist u₁ u₂ ≤ 2 * Real.pi / N := by
    have hsq : dist u₁ u₂ ^ 2 ≤ (2 * Real.pi / N) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp only [u₁, u₂, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_sub, neg_sq]
      have hrt : 1 - (Real.pi / N) ^ 2 ≤ Real.sqrt (1 - (Real.pi / N) ^ 2) := by
        have hle1 : 1 - (Real.pi / N) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.pi / N)]
        have : (1 - (Real.pi / N) ^ 2) ^ 2 ≤ 1 - (Real.pi / N) ^ 2 := by nlinarith
        calc 1 - (Real.pi / N) ^ 2 = Real.sqrt ((1 - (Real.pi / N) ^ 2) ^ 2) :=
              (Real.sqrt_sq h1m).symm
          _ ≤ Real.sqrt (1 - (Real.pi / N) ^ 2) := Real.sqrt_le_sqrt this
      have hsq2 : (1 - Real.sqrt (1 - (Real.pi / N) ^ 2)) ^ 2 =
          2 - (Real.pi / N) ^ 2 - 2 * Real.sqrt (1 - (Real.pi / N) ^ 2) := by
        rw [sub_sq, Real.sq_sqrt h1m]; ring
      have h4 : (2 * Real.pi / N) ^ 2 = 4 * (Real.pi / N) ^ 2 := by ring
      rw [hsq2, h4]; nlinarith [sq_nonneg (Real.pi / N)]
    nlinarith [dist_nonneg (x := u₁) (y := u₂), div_pos (mul_pos two_pos Real.pi_pos) hN_pos]
  rw [hv₁, hv₂, sub_neg_eq_add, ← two_mul,
    abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hN_pos _))] at hlip_u
  have hN_pow : N ^ (-1 / 2 : ℝ) = (Real.sqrt N)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num, Real.rpow_neg hN_pos.le, Real.sqrt_eq_rpow]
  rw [hN_pow] at hlip_u
  have hsqrtN : 2 ≤ Real.sqrt N := by
    calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hN4
  have hineq : 2 * (Real.sqrt N)⁻¹ ≤ (L h : ℝ) * (2 * Real.pi / N) :=
    hlip_u.trans (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg _))
  have hL_ge : Real.sqrt N / Real.pi ≤ (L h : ℝ) := by
    have hmul : 2 * (Real.sqrt N)⁻¹ * N = 2 * Real.sqrt N := calc
      2 * (Real.sqrt N)⁻¹ * N = 2 * (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
        congr 1; exact (Real.mul_self_sqrt hN_pos.le).symm
      _ = 2 * Real.sqrt N := by field_simp [(Real.sqrt_pos.mpr hN_pos).ne']
    have h1' := mul_le_mul_of_nonneg_right hineq hN_pos.le
    rw [hmul, mul_assoc, div_mul_cancel₀ _ hN_pos.ne'] at h1'
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have h2pi : 2 / Real.pi ≤ (L h : ℝ) :=
    (div_le_div_of_nonneg_right hsqrtN Real.pi_pos.le).trans hL_ge
  linarith

section BallBaseCase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Base case (under standard Lean axioms) of Tamanini's regularity theorem**: for
`2 ≤ finrank ℝ E` and `0 < r`, the centered ball `ball 0 r` is a nonempty bounded `C³` perimeter
quasiminimizer inside `ball 0 (r + 1)` and the constant sequence `fun _ ↦ ball 0 r` satisfies
`HasNormalGraphC1HolderConvergence (1 / 2)`. -/
theorem tamanini_const_ball_base_case (h2 : 2 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    IsC3BoundedDomain (ball (0 : E) r) ∧
      (ball (0 : E) r).Nonempty ∧
      ball (0 : E) r ⊆ ball (0 : E) (r + 1) ∧
      IsPerimeterQuasiminimizerOn (finrank ℝ E * volume.real (ball (0 : E) 1) / r) ⊤
        (ball (0 : E) r) ∧
      HasNormalGraphC1HolderConvergence (1 / 2) (ball (0 : E) r) (fun _ ↦ ball (0 : E) r) := by
  have h1 : 1 ≤ finrank ℝ E := by omega
  exact ⟨isC3BoundedDomain_ball 0 hr, ⟨0, mem_ball_self hr⟩, ball_subset_ball (by linarith),
    isPerimeterQuasiminimizerOn_ball h1 0 hr,
    hasNormalGraphC1HolderConvergence_const_ball h1 hr (by norm_num)⟩

end BallBaseCase

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (quasiminimality)**: in
`EuclideanSpace ℝ (Fin 2)`, `ball 0 1` is a nonempty bounded `C³` quasiminimizer in `ball 0 2` and
`oscillatoryBallSet` is uniformly bounded in `ball 0 2` with
`volume (oscillatoryBallSet h ∆ ball 0 1) → 0`, yet
`HasNormalGraphC1HolderConvergence (1 / 2) (ball 0 1) oscillatoryBallSet` fails without uniform
`ω`-quasiminimality. -/
theorem not_tamanini_without_quasiminimality :
    let E := EuclideanSpace ℝ (Fin 2)
    IsC3BoundedDomain (ball (0 : E) 1) ∧
      (ball (0 : E) 1).Nonempty ∧
      ball (0 : E) 1 ⊆ ball (0 : E) 2 ∧
      (∀ h, oscillatoryBallSet h ⊆ ball (0 : E) 2) ∧
      Tendsto (fun h ↦ volume (oscillatoryBallSet h ∆ ball (0 : E) 1)) atTop (𝓝 0) ∧
      ¬ HasNormalGraphC1HolderConvergence (1 / 2) (ball (0 : E) 1) oscillatoryBallSet :=
  ⟨isC3BoundedDomain_ball 0 one_pos, ⟨0, mem_ball_self one_pos⟩,
    ball_subset_ball (by norm_num), oscillatoryBallSet_subset_ball,
    tendsto_volume_symmDiff_oscillatoryBallSet,
    not_hasNormalGraphC1HolderConvergence_oscillatoryBallSet (1 / 2)⟩

end StandardLeanAxiomsWitnesses

/-! ### 2. Canonical Megatheorem: Tamanini's $C^{1,1/2}$ Quasiminimizer Regularity -/

/-- **Tamanini's $C^{1,1/2}$ Perimeter Quasiminimizer Regularity and Convergence Theorem**
(I. Tamanini, *Boundaries of Caccioppoli sets with Hölder-continuous normal vector*,
*J. Reine Angew. Math.* **334** (1982), 27–39, doi:10.1515/crll.1982.334.27;
I. Tamanini, *Regularity results for almost minimal oriented hypersurfaces in $\mathbb{R}^N$*,
*Quad. Dip. Mat. Univ. Lecce* **1** (1984), Theorem 1.9;
F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Univ. Press,
2012, Theorems 21.8 and 26.6, doi:10.1017/CBO9781139108133): in any finite-dimensional real inner
product space `E` of dimension `2 ≤ Module.finrank ℝ E`, if `E₀ ⊆ ball 0 R` (`0 < R`) is a
nonempty bounded `C³` domain that is an `ω`-perimeter quasiminimizer (`0 ≤ ω`) on `⊤`, and
`(E_seq h)_{h ∈ ℕ}` is a uniformly bounded sequence (`E_seq h ⊆ ball 0 R`) of `ω`-perimeter
quasiminimizers on `⊤` converging to `E₀` in `L¹` (`volume (E_seq h ∆ E₀) → 0`), then `(E_seq h)`
eventually becomes a `C^{1,1/2}` normal graph over `frontier E₀` along `outerNormal volume ⊤ E₀`
converging to `0` in `C^{1,α}` for every `α ∈ (0, 1 / 2)`. -/
megatheorem tamanini_quasiminimizer_c1Half_regularity.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {ω R : ℝ} (hω : 0 ≤ ω) (hR : 0 < R)
    {E₀ : Set E} (hC3 : IsC3BoundedDomain E₀) (hne : E₀.Nonempty) (hE₀_sub : E₀ ⊆ ball 0 R)
    (hE₀_quasi : IsPerimeterQuasiminimizerOn ω ⊤ E₀)
    {E_seq : ℕ → Set E} (hseq_sub : ∀ h, E_seq h ⊆ ball 0 R)
    (hseq_quasi : ∀ h, IsPerimeterQuasiminimizerOn ω ⊤ (E_seq h))
    (hconv : Tendsto (fun h ↦ volume (E_seq h ∆ E₀)) atTop (𝓝 0)) :
    HasNormalGraphC1HolderConvergence (1 / 2) E₀ E_seq

/-! ### 3. Standard Corollaries of Tamanini's Regularity Theorem -/

/-- Specialization of `PaperLib.Geometry.MeasureTheory.tamanini_quasiminimizer_c1Half_regularity`
to uniformly bounded sequences of `ω₀`-quasiminimizers converging in `L¹` to a centered Euclidean
ball `ball 0 r` (`r > 0`). -/
@[megatheorem_corollary]
theorem tamanini_ball_c1Half_convergence.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E) {ω₀ R₀ r : ℝ} (hω₀ : 0 ≤ ω₀) (hR₀ : 0 < R₀) (hr : 0 < r)
    {E_seq : ℕ → Set E} (hseq_sub : ∀ h, E_seq h ⊆ ball 0 R₀)
    (hseq_quasi : ∀ h, IsPerimeterQuasiminimizerOn ω₀ ⊤ (E_seq h))
    (hconv : Tendsto (fun h ↦ volume (E_seq h ∆ ball (0 : E) r)) atTop (𝓝 0)) :
    HasNormalGraphC1HolderConvergence (1 / 2) (ball (0 : E) r) E_seq := by
  have h1 : 1 ≤ Module.finrank ℝ E := by omega
  exact tamanini_quasiminimizer_c1Half_regularity
    (ω := max ω₀ (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / r))
    (R := max R₀ r + 1) h2 (le_max_of_le_left hω₀)
    (by linarith [le_max_left R₀ r]) (isC3BoundedDomain_ball 0 hr) ⟨0, mem_ball_self hr⟩
    (ball_subset_ball (by linarith [le_max_right R₀ r]))
    ((isPerimeterQuasiminimizerOn_ball h1 0 hr).mono_omega (le_max_right _ _))
    (fun h ↦ (hseq_sub h).trans (ball_subset_ball (by linarith [le_max_left R₀ r])))
    (fun h ↦ (hseq_quasi h).mono_omega (le_max_left _ _)) hconv

/-- Star-shaped spherical radial-profile convergence for uniformly bounded `ω₀`-quasiminimizers
converging in `L¹` to `ball 0 r` (`r > 0`), combining
`PaperLib.Geometry.MeasureTheory.tamanini_ball_c1Half_convergence` with
`PaperLib.Geometry.MeasureTheory.HasNormalGraphC1HolderConvergence.ball_starShaped`. -/
@[megatheorem_corollary]
theorem tamanini_ball_starShaped_regularity.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E) {ω₀ R₀ r : ℝ} (hω₀ : 0 ≤ ω₀) (hR₀ : 0 < R₀) (hr : 0 < r)
    {E_seq : ℕ → Set E} (hseq_sub : ∀ h, E_seq h ⊆ ball 0 R₀)
    (hseq_quasi : ∀ h, IsPerimeterQuasiminimizerOn ω₀ ⊤ (E_seq h))
    (hconv : Tendsto (fun h ↦ volume (E_seq h ∆ ball (0 : E) r)) atTop (𝓝 0)) :
    ∃ (h₁ : ℕ) (ψ : ℕ → E → ℝ) (dψ : ℕ → E → (E →L[ℝ] ℝ)),
      (∀ h ≥ h₁, MemC1HolderOn (sphere (0 : E) 1) (1 / 2) (ψ h) (dψ h) ∧
        ∀ u ∈ sphere (0 : E) 1, |ψ h u| < 1 / 2) ∧
      (∀ h ≥ h₁, frontier (essentialInterior volume (E_seq h)) =
        {(r * (1 + ψ h u)) • u | u ∈ sphere (0 : E) 1}) ∧
      (∀ h ≥ h₁, essentialInterior volume (E_seq h) =
          {y : E | ∃ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ sphere (0 : E) 1,
            y = (t * r * (1 + ψ h u)) • u} ∧
        E_seq h =ᵐ[volume] essentialInterior volume (E_seq h)) ∧
      (∀ α ∈ Ioo (0 : ℝ) (1 / 2),
        Tendsto (fun h ↦ c1HolderNormOn (sphere (0 : E) 1) (ψ h) (dψ h) α) atTop (𝓝 0)) ∧
      ∃ L : ℕ → ℝ≥0, Tendsto (fun h ↦ (L h : ℝ)) atTop (𝓝 0) ∧
        ∀ h ≥ h₁, LipschitzOnWith (L h) (ψ h) (sphere (0 : E) 1) := by
  have hmeas : ∀ h, NullMeasurableSet (E_seq h) volume := fun h ↦ by
    simpa using (hseq_quasi h).hasLocallyFinitePerimeterOn.nullMeasurableSet_inter
  exact
    (tamanini_ball_c1Half_convergence h2 hω₀ hR₀ hr hseq_sub hseq_quasi hconv).ball_starShaped
      h2 hr hmeas

end PaperLib.Geometry.MeasureTheory

end
