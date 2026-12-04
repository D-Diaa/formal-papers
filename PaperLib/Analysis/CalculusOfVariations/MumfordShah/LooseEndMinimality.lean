/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import PaperLib.Analysis.CalculusOfVariations.MumfordShah.LooseEndCompactness
public import PaperLib.Analysis.MumfordShah.Cracktip
public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PaperLib.Analysis.MumfordShah.Basic
import PaperLib.Analysis.MumfordShah.Dirichlet
import PaperLib.Analysis.MumfordShah.LocalGeometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.Locality

/-!
# Minimality Transfer at a $C^1$ Loose End via Barrier-Box Gluing

This module proves that the harmonic blow-up limit `(uLim, cracktipSet)` extracted at a normalized
interior $C^1$ loose end in `LooseEndCompactness.lean` is an absolute global minimizer of the
planar Mumford–Shah functional.

The core construction is a barrier-box gluing argument across a thin annulus
`ball 0 (r₁ + δ) \ ball 0 r₁`:

1. `PaperLib.MumfordShah.barrierBox` and `PaperLib.MumfordShah.barrierBoxOpen`: the closed
   rectangle `Q_δ := [-r₁ - 2δ, -r₁ + δ] × [-δ, δ]` and its interior, with boundary perimeter
   `μH[1] (frontier Q_δ) ≤ 10 δ` (`hausdorffMeasure_frontier_barrierBox_le`).
2. `PaperLib.MumfordShah.cracktipSet_inter_annulus_subset_barrierBoxOpen` and
   `IsNormalizedC1LooseEndAtZero.eventually_rescale_inter_annulus_subset_barrierBoxOpen`:
   both `cracktipSet` and all sufficiently small rescalings `K_n = msRescaleSet 0 (r n) K` cross
   the annulus `closedBall 0 (r₁ + δ) \ ball 0 (r₁ - δ / 2)` strictly inside `barrierBoxOpen`.
3. `PaperLib.MumfordShah.isAbsoluteGlobalMinimizer_of_looseEnd_blowUp`: gluing any compactly
   supported admissible competitor `(v, J)` onto the rescaled minimizer `(u_n, K_n)` via a smooth
   radial cutoff `χ` outside `Q_δ` and setting the competitor to `0` inside `barrierBoxOpen`,
   cancelling the finite exterior energy, and passing to the limits `n → ∞`, `δ → 0⁺`, and
   compact exhaustion of `ball 0 r₁ \ cracktipSet`.

## Main definitions

- `PaperLib.MumfordShah.barrierBox`
- `PaperLib.MumfordShah.barrierBoxOpen`

## Main results

- `PaperLib.MumfordShah.hausdorffMeasure_frontier_barrierBox_le`
- `PaperLib.MumfordShah.isAbsoluteGlobalMinimizer_of_looseEnd_blowUp`

## References

- A. Bonnet, *On the regularity of edges in image segmentation*, Ann. Inst. H. Poincaré C Anal.
  Non Linéaire **13** (1996), no. 4, 485–528. DOI: `10.1016/s0294-1449(16)30111-1`.
- G. David, *Singular Sets of Minimizers for the Mumford–Shah Functional*, Progress in Mathematics,
  vol. 233, Birkhäuser, Basel, 2005. ISBN: `978-3-7643-7182-1`.
- C. De Lellis and M. Focardi, *The Regularity Theory for the Mumford–Shah Functional on the
  Plane*, Lecture Notes in Mathematics, vol. 2354, Springer, Cham, 2024.
  DOI: `10.1007/978-3-031-59907-1`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal MeasureTheory NNReal Pointwise

namespace PaperLib.MumfordShah

/-! ### Step 1: Barrier box geometry and perimeter bound -/

/-- The closed barrier rectangle `[-r₁ - 2δ, -r₁ + δ] × [-δ, δ]` around `(-r₁, 0)`. -/
def barrierBox (r₁ δ : ℝ) : Set ℂ :=
  {z : ℂ | -r₁ - 2 * δ ≤ z.re ∧ z.re ≤ -r₁ + δ ∧ -δ ≤ z.im ∧ z.im ≤ δ}

/-- The open interior `(-r₁ - 2δ, -r₁ + δ) × (-δ, δ)` of `barrierBox r₁ δ`. -/
def barrierBoxOpen (r₁ δ : ℝ) : Set ℂ :=
  {z : ℂ | -r₁ - 2 * δ < z.re ∧ z.re < -r₁ + δ ∧ -δ < z.im ∧ z.im < δ}

theorem isClosed_barrierBox (r₁ δ : ℝ) : IsClosed (barrierBox r₁ δ) :=
  (isClosed_le continuous_const Complex.continuous_re).inter <|
    (isClosed_le Complex.continuous_re continuous_const).inter <|
      (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)

theorem isOpen_barrierBoxOpen (r₁ δ : ℝ) : IsOpen (barrierBoxOpen r₁ δ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter <|
    (isOpen_lt Complex.continuous_re continuous_const).inter <|
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)

theorem barrierBoxOpen_subset_barrierBox (r₁ δ : ℝ) :
    barrierBoxOpen r₁ δ ⊆ barrierBox r₁ δ := fun _ h ↦
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem interior_barrierBox (r₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    interior (barrierBox r₁ δ) = barrierBoxOpen r₁ δ := by
  refine subset_antisymm ?_
    (interior_maximal (barrierBoxOpen_subset_barrierBox r₁ δ) (isOpen_barrierBoxOpen r₁ δ))
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hsub : ball z ε ⊆ barrierBox r₁ δ := hball.trans interior_subset
  have h1 := hsub (show z - ((ε / 2 : ℝ) : ℂ) ∈ ball z ε by
    rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hε, half_lt_self hε])
  have h2 := hsub (show z + ((ε / 2 : ℝ) : ℂ) ∈ ball z ε by
    rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hε, half_lt_self hε])
  have h3 := hsub (show z - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ ball z ε by
    rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hε, half_lt_self hε])
  have h4 := hsub (show z + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ ball z ε by
    rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hε, half_lt_self hε])
  have _ := hδ
  simp only [barrierBox, mem_ofPred_eq, Complex.sub_re, Complex.add_re, Complex.sub_im,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero] at h1 h2 h3 h4
  exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2.1], by linarith [h4.2.2.2]⟩

theorem frontier_barrierBox (r₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    frontier (barrierBox r₁ δ) = barrierBox r₁ δ \ barrierBoxOpen r₁ δ := by
  rw [frontier, (isClosed_barrierBox r₁ δ).closure_eq, interior_barrierBox r₁ hδ]

theorem barrierBox_subset_ball {r₁ δ : ℝ} (hr₁ : 1 ≤ r₁) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    barrierBox r₁ δ ⊆ ball (0 : ℂ) (r₁ + 2) := fun z hz ↦ by
  rw [mem_ball, dist_zero_right]
  have hre : |z.re| ≤ r₁ + 2 * δ := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have him : |z.im| ≤ δ := abs_le.2 ⟨hz.2.2.1, hz.2.2.2⟩
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ (r₁ + 2 * δ) + δ := add_le_add hre him
    _ < r₁ + 2 := by linarith

/-- Boundary perimeter bound for the barrier box: `μH[1] (frontier (barrierBox r₁ δ)) ≤ 10 δ`. -/
theorem hausdorffMeasure_frontier_barrierBox_le (r₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μH[1] (frontier (barrierBox r₁ δ)) ≤ ENNReal.ofReal (10 * δ) := by
  let a : ℂ := ⟨-r₁ - 2 * δ, -δ⟩
  let b : ℂ := ⟨-r₁ + δ, -δ⟩
  let c : ℂ := ⟨-r₁ + δ, δ⟩
  let d : ℂ := ⟨-r₁ - 2 * δ, δ⟩
  have hsub : frontier (barrierBox r₁ δ) ⊆
      segment ℝ a b ∪ segment ℝ d c ∪ segment ℝ a d ∪ segment ℝ b c := by
    intro z hz
    rw [frontier_barrierBox r₁ hδ] at hz
    obtain ⟨⟨h1, h2, h3, h4⟩, hnot⟩ := hz
    have hcase : z.re = -r₁ - 2 * δ ∨ z.re = -r₁ + δ ∨ z.im = -δ ∨ z.im = δ := by
      by_contra h
      push Not at h
      exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm h.1), lt_of_le_of_ne h2 h.2.1,
        lt_of_le_of_ne h3 (Ne.symm h.2.2.1), lt_of_le_of_ne h4 h.2.2.2⟩
    rcases hcase with hre1 | hre2 | him1 | him2
    · left; right
      refine ⟨1 - (z.im + δ) / (2 * δ), (z.im + δ) / (2 * δ), ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
      · exact div_nonneg (by linarith) (by positivity)
      · apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, a, d, hre1] <;>
          field_simp [hδ.ne'] <;> ring
    · right
      refine ⟨1 - (z.im + δ) / (2 * δ), (z.im + δ) / (2 * δ), ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
      · exact div_nonneg (by linarith) (by positivity)
      · apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, b, c, hre2] <;>
          field_simp [hδ.ne'] <;> ring
    · left; left; left
      refine ⟨1 - (z.re + r₁ + 2 * δ) / (3 * δ), (z.re + r₁ + 2 * δ) / (3 * δ), ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
      · exact div_nonneg (by linarith) (by positivity)
      · apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, a, b, him1] <;>
          field_simp [hδ.ne'] <;> ring
    · left; left; right
      refine ⟨1 - (z.re + r₁ + 2 * δ) / (3 * δ), (z.re + r₁ + 2 * δ) / (3 * δ), ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one (by positivity)]; linarith
      · exact div_nonneg (by linarith) (by positivity)
      · apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, d, c, him2] <;>
          field_simp [hδ.ne'] <;> ring
  have hab : edist a b = ENNReal.ofReal (3 * δ) := by
    rw [edist_dist, dist_eq_norm]
    have hba : a - b = ((-3 * δ : ℝ) : ℂ) := by apply Complex.ext <;> simp [a, b]; ring
    rw [hba, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring_nf
  have hdc : edist d c = ENNReal.ofReal (3 * δ) := by
    rw [edist_dist, dist_eq_norm]
    have hcd : d - c = ((-3 * δ : ℝ) : ℂ) := by apply Complex.ext <;> simp [d, c]; ring
    rw [hcd, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring_nf
  have had : edist a d = ENNReal.ofReal (2 * δ) := by
    rw [edist_dist, dist_eq_norm]
    have hda : a - d = ((-2 * δ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [a, d]; ring
    rw [hda, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; ring_nf
  have hbc : edist b c = ENNReal.ofReal (2 * δ) := by
    rw [edist_dist, dist_eq_norm]
    have hcb : b - c = ((-2 * δ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [b, c]; ring
    rw [hcb, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; ring_nf
  calc μH[1] (frontier (barrierBox r₁ δ))
      ≤ μH[1] (segment ℝ a b ∪ segment ℝ d c ∪ segment ℝ a d ∪ segment ℝ b c) := measure_mono hsub
    _ ≤ μH[1] (segment ℝ a b ∪ segment ℝ d c ∪ segment ℝ a d) + μH[1] (segment ℝ b c) :=
        measure_union_le _ _
    _ ≤ (μH[1] (segment ℝ a b ∪ segment ℝ d c) + μH[1] (segment ℝ a d)) + μH[1] (segment ℝ b c) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ((μH[1] (segment ℝ a b) + μH[1] (segment ℝ d c)) + μH[1] (segment ℝ a d)) +
          μH[1] (segment ℝ b c) :=
        add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ = ENNReal.ofReal (10 * δ) := by
        rw [hausdorffMeasure_segment, hausdorffMeasure_segment, hausdorffMeasure_segment,
          hausdorffMeasure_segment, hab, hdc, had, hbc,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- The negative real half-line `cracktipSet` crosses the annulus
`closedBall 0 (r₁ + δ) \ ball 0 (r₁ - δ / 2)` strictly inside `barrierBoxOpen r₁ δ`. -/
theorem cracktipSet_inter_annulus_subset_barrierBoxOpen {r₁ δ : ℝ}
    (hr₁ : 1 ≤ r₁) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    cracktipSet ∩ (closedBall (0 : ℂ) (r₁ + δ) \ ball (0 : ℂ) (r₁ - δ / 2)) ⊆
      barrierBoxOpen r₁ δ := by
  have _ := hr₁; have _ := hδ4
  rintro z ⟨hzK, hle, hge⟩
  rw [mem_cracktipSet_iff] at hzK
  rw [mem_closedBall, dist_zero_right] at hle
  rw [mem_ball, dist_zero_right, not_lt] at hge
  have hnorm : ‖z‖ = -z.re := by
    have hz' : z = (z.re : ℂ) := Complex.ext rfl hzK.1
    calc ‖z‖ = ‖(z.re : ℂ)‖ := congrArg (‖·‖) hz'
      _ = |z.re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = -z.re := abs_of_nonpos hzK.2
  rw [hnorm] at hle hge
  exact ⟨by linarith, by linarith, by linarith [hzK.1], by linarith [hzK.1]⟩

/-- Under a normalized $C^1$ loose end at `0`, every sufficiently small rescaling `K_n` crosses
the annulus `closedBall 0 (r₁ + δ) \ ball 0 (r₁ - δ / 2)` strictly inside `barrierBoxOpen r₁ δ`. -/
theorem IsNormalizedC1LooseEndAtZero.eventually_rescale_inter_annulus_subset_barrierBoxOpen
    {K : Set ℂ} (hK : IsNormalizedC1LooseEndAtZero K) {r₁ δ : ℝ}
    (hr₁ : 1 ≤ r₁) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      msRescaleSet 0 (r n) K ∩ (closedBall (0 : ℂ) (r₁ + δ) \ ball (0 : ℂ) (r₁ - δ / 2)) ⊆
        barrierBoxOpen r₁ δ := by
  set ε : ℝ := δ / (4 * (r₁ + δ))
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hcone⟩ := hK.exists_cone_bound hε
  have hr_small : ∀ᶠ n in atTop, r n * (r₁ + δ) < ρ := by
    have hmul : Tendsto (fun n ↦ r n * (r₁ + δ)) atTop (𝓝 (0 * (r₁ + δ))) :=
      hr_lim.mul_const (r₁ + δ)
    rw [zero_mul] at hmul
    exact hmul.eventually (Iio_mem_nhds hρ)
  filter_upwards [hr_small] with n hn z hz
  obtain ⟨hzK, hle, hge⟩ := hz
  rw [mem_closedBall, dist_zero_right] at hle
  rw [mem_ball, dist_zero_right, not_lt] at hge
  have hrz_mem : (r n : ℂ) * z ∈ K ∩ ball 0 ρ := by
    refine ⟨by simpa [mem_msRescaleSet] using hzK, ?_⟩
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr_pos n)]
    exact (mul_le_mul_of_nonneg_left hle (hr_pos n).le).trans_lt hn
  obtain ⟨hre_nonpos, hcone_im⟩ := hcone _ hrz_mem
  rw [Complex.re_ofReal_mul] at hre_nonpos
  have hz_re_le : z.re ≤ 0 := nonpos_of_mul_nonpos_right hre_nonpos (hr_pos n)
  rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_mul,
    abs_of_pos (hr_pos n)] at hcone_im
  have him_le : |z.im| ≤ ε * |z.re| :=
    le_of_mul_le_mul_left (by linarith) (hr_pos n)
  have hz_re_abs_le : |z.re| ≤ r₁ + δ := (Complex.abs_re_le_norm z).trans hle
  have him_small : |z.im| ≤ δ / 4 := by
    calc |z.im| ≤ ε * |z.re| := him_le
      _ ≤ ε * (r₁ + δ) := mul_le_mul_of_nonneg_left hz_re_abs_le hε.le
      _ = δ / 4 := by dsimp [ε]; field_simp [(by linarith : (0 : ℝ) < r₁ + δ).ne']
  have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre_sq_gt : (r₁ - δ) ^ 2 < z.re ^ 2 := by
    have hnorm_sq : (r₁ - δ / 2) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    have him_sq : z.im ^ 2 ≤ (δ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_small 2
    nlinarith
  have hre_lt : z.re < -r₁ + δ := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ -z.re := by linarith
    have h2 : -z.re ≤ r₁ - δ := by linarith
    have h3 : z.re ^ 2 ≤ (r₁ - δ) ^ 2 := by nlinarith
    linarith
  have hre_gt : -r₁ - 2 * δ < z.re := by
    have : -(r₁ + δ) ≤ z.re := (abs_le.1 hz_re_abs_le).1
    linarith
  exact ⟨hre_gt, hre_lt, by linarith [(abs_le.1 him_small).1], by linarith [(abs_le.1 him_small).2]⟩

/-- Any compact subset `C' ⊆ ball 0 r₁ \ cracktipSet` is eventually disjoint from `K_n`. -/
private theorem IsNormalizedC1LooseEndAtZero.eventually_disjoint_compact
    {K : Set ℂ} (hK : IsNormalizedC1LooseEndAtZero K) {r₁ : ℝ} (hr₁ : 0 < r₁)
    {C' : Set ℂ} (hC'c : IsCompact C') (hC'sub : C' ⊆ ball (0 : ℂ) r₁ \ cracktipSet)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Disjoint C' (msRescaleSet 0 (r n) K) := by
  by_cases hC'ne : C'.Nonempty
  · obtain ⟨z₀, hz₀, hmin_d⟩ := hC'c.exists_isMinOn hC'ne
      (Metric.continuous_infDist_pt cracktipSet).continuousOn
    set d₀ : ℝ := Metric.infDist z₀ cracktipSet
    have hd₀ : 0 < d₀ :=
      (isClosed_cracktipSet.notMem_iff_infDist_pos ⟨0, zero_mem_cracktipSet⟩).1 (hC'sub hz₀).2
    set ε : ℝ := d₀ / (2 * r₁)
    have hε : 0 < ε := by positivity
    obtain ⟨ρ, hρ, hcone⟩ := hK.exists_cone_bound hε
    have hr_small : ∀ᶠ n in atTop, r n * r₁ < ρ := by
      have hmul : Tendsto (fun n ↦ r n * r₁) atTop (𝓝 (0 * r₁)) := hr_lim.mul_const r₁
      rw [zero_mul] at hmul
      exact hmul.eventually (Iio_mem_nhds hρ)
    filter_upwards [hr_small] with n hn
    refine disjoint_left.2 fun z hzC hzK ↦ ?_
    have hz_ball : ‖z‖ < r₁ := by simpa [mem_ball, dist_zero_right] using (hC'sub hzC).1
    have hrz_mem : (r n : ℂ) * z ∈ K ∩ ball 0 ρ := by
      refine ⟨by simpa [mem_msRescaleSet] using hzK, ?_⟩
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr_pos n)]
      exact (mul_lt_mul_of_pos_left hz_ball (hr_pos n)).trans hn
    obtain ⟨hre_nonpos, hcone_im⟩ := hcone _ hrz_mem
    rw [Complex.re_ofReal_mul] at hre_nonpos
    have hz_re_le : z.re ≤ 0 := nonpos_of_mul_nonpos_right hre_nonpos (hr_pos n)
    rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_mul,
      abs_of_pos (hr_pos n)] at hcone_im
    have him_le : |z.im| ≤ ε * |z.re| := le_of_mul_le_mul_left (by linarith) (hr_pos n)
    have him_lt : |z.im| < d₀ := by
      calc |z.im| ≤ ε * |z.re| := him_le
        _ ≤ ε * r₁ := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans hz_ball.le) hε.le
        _ = d₀ / 2 := by dsimp [ε]; field_simp [hr₁.ne']
        _ < d₀ := half_lt_self hd₀
    have hpt_mem : (⟨z.re, 0⟩ : ℂ) ∈ cracktipSet := by simp [mem_cracktipSet_iff, hz_re_le]
    have hdist_le : Metric.infDist z cracktipSet ≤ |z.im| := by
      calc Metric.infDist z cracktipSet
          ≤ dist z ⟨z.re, 0⟩ := Metric.infDist_le_dist_of_mem hpt_mem
        _ = |z.im| := by
            rw [dist_eq_norm]
            have hsub : z - (⟨z.re, 0⟩ : ℂ) = (z.im : ℂ) * Complex.I := by
              apply Complex.ext <;> simp
            rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hmin_z : d₀ ≤ Metric.infDist z cracktipSet := hmin_d hzC
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hC'ne
    exact Eventually.of_forall fun _ ↦ by rw [hC'ne]; exact empty_disjoint _

/-! ### Step 2: Uniform derivative convergence of the cutoff blend on the transition annulus -/

/-- Uniform convergence of the gradient of the cutoff blend `χ * uLim + (1 - χ) * h_n` to
`fderiv ℝ uLim` on any compact subset `A ⊆ cracktipSetᶜ` where `h_n → uLim` in `C¹`. -/
private theorem tendstoUniformlyOn_fderiv_blend
    {χ uLim : ℂ → ℝ} {h : ℕ → ℂ → ℝ} {A : Set ℂ}
    (hχ_cd : ContDiff ℝ 1 χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hAc : IsCompact A) (huLim : HarmonicOnNhd uLim cracktipSetᶜ) (hAsub : A ⊆ cracktipSetᶜ)
    (hh_harm : ∀ᶠ n in atTop, HarmonicOnNhd (h n) A)
    (hval : TendstoUniformlyOn h uLim atTop A)
    (hgrad : TendstoUniformlyOn (fun n z ↦ fderiv ℝ (h n) z) (fderiv ℝ uLim) atTop A) :
    TendstoUniformlyOn
      (fun n z ↦ fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h n w) z)
      (fderiv ℝ uLim) atTop A := by
  have hχ_fderiv_cont : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuousOn hχ_fderiv_cont.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff] at hval hgrad ⊢
  intro ε hε
  have h1 := hgrad (ε / 2) (half_pos hε)
  have h2 := hval (ε / (2 * (max M 0 + 1))) (by positivity)
  filter_upwards [hh_harm, h1, h2] with n hnh hgn hvn z hz
  have hu_diff : DifferentiableAt ℝ uLim z :=
    (huLim z (hAsub hz)).1.differentiableAt (by norm_num)
  have hh_diff : DifferentiableAt ℝ (h n) z :=
    (hnh z hz).1.differentiableAt (by norm_num)
  have hχ_diff : DifferentiableAt ℝ χ z := hχ_cd.differentiable one_ne_zero z
  have h1m_diff : DifferentiableAt ℝ (fun w ↦ 1 - χ w) z :=
    (differentiableAt_const (1 : ℝ)).sub hχ_diff
  have hfd_eq : fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h n w) z - fderiv ℝ uLim z =
      (1 - χ z) • (fderiv ℝ (h n) z - fderiv ℝ uLim z) +
        (uLim z - h n z) • fderiv ℝ χ z := by
    have hfd := ((hχ_diff.hasFDerivAt.fun_mul hu_diff.hasFDerivAt).fun_add
      (((hasFDerivAt_const (1 : ℝ) z).fun_sub hχ_diff.hasFDerivAt).fun_mul
        hh_diff.hasFDerivAt)).fderiv
    rw [hfd]
    ext v
    simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  rw [dist_comm, dist_eq_norm, hfd_eq]
  have hχ1 : |1 - χ z| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [(hχ_bd z).2])]; linarith [(hχ_bd z).1]
  have hgn' : ‖fderiv ℝ (h n) z - fderiv ℝ uLim z‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]; exact hgn z hz
  have hvn' : |uLim z - h n z| < ε / (2 * (max M 0 + 1)) := by
    simpa [Real.dist_eq] using hvn z hz
  have hM_le : ‖fderiv ℝ χ z‖ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
  calc ‖(1 - χ z) • (fderiv ℝ (h n) z - fderiv ℝ uLim z) + (uLim z - h n z) • fderiv ℝ χ z‖
      ≤ ‖(1 - χ z) • (fderiv ℝ (h n) z - fderiv ℝ uLim z)‖ +
          ‖(uLim z - h n z) • fderiv ℝ χ z‖ := norm_add_le _ _
    _ = |1 - χ z| * ‖fderiv ℝ (h n) z - fderiv ℝ uLim z‖ +
          |uLim z - h n z| * ‖fderiv ℝ χ z‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖fderiv ℝ (h n) z - fderiv ℝ uLim z‖ +
          |uLim z - h n z| * max M 0 := by gcongr
    _ < 1 * (ε / 2) + (ε / (2 * (max M 0 + 1))) * (max M 0 + 1) := by
        have hlt1 : 1 * ‖fderiv ℝ (h n) z - fderiv ℝ uLim z‖ < 1 * (ε / 2) := by linarith
        have hlt2 : |uLim z - h n z| * max M 0 < (ε / (2 * (max M 0 + 1))) * (max M 0 + 1) := by
          calc |uLim z - h n z| * max M 0
              ≤ |uLim z - h n z| * (max M 0 + 1) := by gcongr; linarith
            _ < (ε / (2 * (max M 0 + 1))) * (max M 0 + 1) :=
                mul_lt_mul_of_pos_right hvn' (by positivity)
        linarith
    _ = ε := by field_simp [(by positivity : (0 : ℝ) < max M 0 + 1).ne']; ring

/-- Lintegral comparison from uniform convergence of gradients on a compact set `A`. -/
private theorem eventually_lintegral_norm_sq_le_add_of_tendstoUniformlyOn
    {F : ℕ → ℂ → ℂ →L[ℝ] ℝ} {G : ℂ → ℂ →L[ℝ] ℝ} {A : Set ℂ}
    (hAc : IsCompact A) (hG_cont : ContinuousOn G A)
    (hconv : TendstoUniformlyOn F G atTop A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∫⁻ z in A, ENNReal.ofReal (‖F n z‖ ^ 2) ∂volume) ≤
        (∫⁻ z in A, ENNReal.ofReal (‖G z‖ ^ 2) ∂volume) + ENNReal.ofReal ε ∧
      (∫⁻ z in A, ENNReal.ofReal (‖G z‖ ^ 2) ∂volume) ≤
        (∫⁻ z in A, ENNReal.ofReal (‖F n z‖ ^ 2) ∂volume) + ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuousOn hG_cont
  have hvolA : volume A < ⊤ := hAc.measure_lt_top
  set δ : ℝ := min 1 (ε / (2 * (2 * max M 0 + 1) * (volume.real A + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv δ hδ] with n hn
  have hpt : ∀ z ∈ A,
      |‖F n z‖ ^ 2 - ‖G z‖ ^ 2| ≤ ε / (volume.real A + 1) := fun z hz ↦ by
    have hdiff : ‖F n z - G z‖ < δ := by simpa [dist_comm, dist_eq_norm] using hn z hz
    have hsub : |‖F n z‖ - ‖G z‖| ≤ δ := (abs_norm_sub_norm_le _ _).trans hdiff.le
    have hG_le : ‖G z‖ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
    have hF_le : ‖F n z‖ ≤ max M 0 + 1 := by
      have : ‖F n z‖ - ‖G z‖ ≤ 1 := (le_abs_self _).trans (hsub.trans (min_le_left _ _))
      linarith
    have hsum : ‖F n z‖ + ‖G z‖ ≤ 2 * max M 0 + 1 := by linarith
    have hprod : |‖F n z‖ ^ 2 - ‖G z‖ ^ 2| ≤ (2 * max M 0 + 1) * δ := by
      have hfac : ‖F n z‖ ^ 2 - ‖G z‖ ^ 2 = (‖F n z‖ + ‖G z‖) * (‖F n z‖ - ‖G z‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul hsum hsub (abs_nonneg _) (by positivity)
    have hδ_le : (2 * max M 0 + 1) * δ ≤ ε / (volume.real A + 1) := by
      have h1 : δ ≤ ε / (2 * (2 * max M 0 + 1) * (volume.real A + 1)) := min_le_right _ _
      have hp1 : (0 : ℝ) < 2 * max M 0 + 1 := by positivity
      have hp2 : (0 : ℝ) < volume.real A + 1 := by positivity
      calc (2 * max M 0 + 1) * δ
          ≤ (2 * max M 0 + 1) * (ε / (2 * (2 * max M 0 + 1) * (volume.real A + 1))) :=
            mul_le_mul_of_nonneg_left h1 hp1.le
        _ = ε / (2 * (volume.real A + 1)) := by field_simp [hp1.ne', hp2.ne']
        _ ≤ ε / (volume.real A + 1) := by gcongr; linarith
    exact hprod.trans hδ_le
  have herr : ENNReal.ofReal (ε / (volume.real A + 1)) * volume A ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hvolA.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Measure.real, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := volume A)]
  constructor
  · calc ∫⁻ z in A, ENNReal.ofReal (‖F n z‖ ^ 2) ∂volume
        ≤ ∫⁻ z in A, (ENNReal.ofReal (‖G z‖ ^ 2) +
            ENNReal.ofReal (ε / (volume.real A + 1))) ∂volume := by
          refine setLIntegral_mono_ae' hAc.measurableSet (Eventually.of_forall fun z hz ↦ ?_)
          rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hpt z hz)).2])
      _ = (∫⁻ z in A, ENNReal.ofReal (‖G z‖ ^ 2) ∂volume) +
            ENNReal.ofReal (ε / (volume.real A + 1)) * volume A := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (∫⁻ z in A, ENNReal.ofReal (‖G z‖ ^ 2) ∂volume) + ENNReal.ofReal ε :=
          add_le_add le_rfl herr
  · calc ∫⁻ z in A, ENNReal.ofReal (‖G z‖ ^ 2) ∂volume
        ≤ ∫⁻ z in A, (ENNReal.ofReal (‖F n z‖ ^ 2) +
            ENNReal.ofReal (ε / (volume.real A + 1))) ∂volume := by
          refine setLIntegral_mono_ae' hAc.measurableSet (Eventually.of_forall fun z hz ↦ ?_)
          rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hpt z hz)).1])
      _ = (∫⁻ z in A, ENNReal.ofReal (‖F n z‖ ^ 2) ∂volume) +
            ENNReal.ofReal (ε / (volume.real A + 1)) * volume A := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (∫⁻ z in A, ENNReal.ofReal (‖F n z‖ ^ 2) ∂volume) + ENNReal.ofReal ε :=
          add_le_add le_rfl herr

/-! ### Step 3: Main theorem — global minimality of the loose-end blow-up limit -/

/-- **Global minimality of the loose-end blow-up limit.** Every harmonic blow-up limit
`(uLim, cracktipSet)` extracted from a Dirichlet Mumford–Shah minimizer `(u, K)` at a normalized
interior $C^1$ loose end is an absolute global minimizer of the planar Mumford–Shah functional. -/
theorem isAbsoluteGlobalMinimizer_of_looseEnd_blowUp
    {B K : Set ℂ} (hBo : IsOpen B) (h0B : (0 : ℂ) ∈ B) {g u h : ℂ → ℝ}
    (hmin : IsMSDirichletMinimizer B g u K)
    (hh : HarmonicOnNhd h (B \ K)) (huh : u =ᵐ[volume.restrict (B \ K)] h)
    (hloose : IsNormalizedC1LooseEndAtZero K)
    {r c : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    {uLim : ℂ → ℝ} (huLim : HarmonicOnNhd uLim cracktipSetᶜ)
    (hconv : ∀ C : Set ℂ, IsCompact C → C ⊆ cracktipSetᶜ →
      TendstoUniformlyOn (fun n z ↦ msRescaleFun 0 (r n) h z + c n) uLim atTop C ∧
      TendstoUniformlyOn (fun n z ↦ fderiv ℝ (fun w ↦ msRescaleFun 0 (r n) h w + c n) z)
        (fderiv ℝ uLim) atTop C)
    (hen : ∀ R : ℝ, 0 < R →
      ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R)) :
    IsAbsoluteGlobalMinimizer uLim cracktipSet := by
  classical
  have hadm_dir := hmin.isMSDirichletAdmissible
  have hKc : IsClosed K := hadm_dir.isClosed
  have hKc_int : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKc.isOpen_compl.interior_eq
  have hcr_int : (Opens.interior cracktipSetᶜ : Set ℂ) = cracktipSetᶜ :=
    isClosed_cracktipSet.isOpen_compl.interior_eq
  have huLim_cd1 : ContDiffOn ℝ 1 uLim (Opens.interior cracktipSetᶜ : Set ℂ) := by
    rw [hcr_int]; exact huLim.contDiffOn.of_le (by norm_num)
  have huLim_wkp : TauCeti.MemWkpLoc 2 cracktipSetᶜ 1 uLim := by
    have := huLim_cd1.memWkpLoc (p := 2) (Ω := Opens.interior cracktipSetᶜ) Subset.rfl
    rwa [hcr_int] at this
  have huLim_weak : TauCeti.HasWeakFDerivOn volume (Opens.interior cracktipSetᶜ) uLim
      (fderiv ℝ uLim) := huLim_cd1.hasWeakFDerivOn_fderiv
  have huLim_adm : IsMSAdmissible uLim cracktipSet := by
    refine isMSAdmissible_iff.2 ⟨isClosed_cracktipSet, huLim_wkp, fun O hOo hOb ↦ ?_⟩
    obtain ⟨R', hOR'⟩ := hOb.subset_closedBall (0 : ℂ)
    set R : ℝ := max 1 (R' + 1)
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hOsub : O ⊆ ball (0 : ℂ) R :=
      hOR'.trans (closedBall_subset_ball (lt_of_lt_of_le (lt_add_one R') (le_max_right _ _)))
    calc mumfordShahEnergy uLim cracktipSet O
        ≤ mumfordShahEnergy uLim cracktipSet (ball (0 : ℂ) R) := mumfordShahEnergy_mono_set hOsub
      _ = dirichletEnergyOn (Opens.interior cracktipSetᶜ) uLim (ball (0 : ℂ) R \ cracktipSet) +
            μH[1] (cracktipSet ∩ ball (0 : ℂ) R) := mumfordShahEnergy_def _ _ _
      _ ≤ ENNReal.ofReal (2 * Real.pi * R) + ENNReal.ofReal R := by
          rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn huLim_cd1
            (by rw [hcr_int]; exact fun _ h ↦ h.2), hausdorffMeasure_cracktipSet_inter_ball]
          exact add_le_add (hen R hR) le_rfl
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  refine isAbsoluteGlobalMinimizer_iff.2 ⟨huLim_adm, fun B₀ hB₀o hB₀b v J hvJ hagree ↦ ?_⟩
  obtain ⟨C, hCc, hCB₀, hJK, huv⟩ := agreesOutsideCompactIn_iff.1 hagree
  obtain ⟨R', hB₀R'⟩ := hB₀b.subset_closedBall (0 : ℂ)
  set R₀ : ℝ := max 1 (R' + 1)
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hB₀sub : B₀ ⊆ ball (0 : ℂ) R₀ :=
    hB₀R'.trans (closedBall_subset_ball (lt_of_lt_of_le (lt_add_one R') (le_max_right _ _)))
  set r₁ : ℝ := R₀ + 1
  have hr₁ : 1 ≤ r₁ := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hB₀_r₁ : B₀ ⊆ ball (0 : ℂ) r₁ := hB₀sub.trans (ball_subset_ball (by linarith))
  -- Step 3a: Reduce comparison on `B₀` to comparison on `ball 0 r₁`.
  suffices hball_le :
      mumfordShahEnergy uLim cracktipSet (ball (0 : ℂ) r₁) ≤
        mumfordShahEnergy v J (ball (0 : ℂ) r₁) by
    have htail_H : μH[1] (cracktipSet ∩ (ball (0 : ℂ) r₁ \ B₀)) =
        μH[1] (J ∩ (ball (0 : ℂ) r₁ \ B₀)) := by
      congr 1; ext z
      simp only [mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(hJK.symm.subset ⟨h1, fun hc ↦ h3 (hCB₀ hc)⟩).1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨(hJK.subset ⟨h1, fun hc ↦ h3 (hCB₀ hc)⟩).1, h2, h3⟩⟩
    have htail_D :
        dirichletEnergyOn (Opens.interior cracktipSetᶜ) uLim
            ((ball (0 : ℂ) r₁ \ B₀) \ cracktipSet) =
          dirichletEnergyOn (Opens.interior Jᶜ) v ((ball (0 : ℂ) r₁ \ B₀) \ J) := by
      have hset_eq : (ball (0 : ℂ) r₁ \ B₀) \ J = (ball (0 : ℂ) r₁ \ B₀) \ cracktipSet := by
        ext z; simp only [Set.mem_sdiff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun hcr ↦
          h3 (hJK.symm.subset ⟨hcr, fun hc ↦ h2 (hCB₀ hc)⟩).1⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun hJ ↦
            h3 (hJK.subset ⟨hJ, fun hc ↦ h2 (hCB₀ hc)⟩).1⟩⟩
      rw [hset_eq]
      let U : Opens ℂ := ⟨Cᶜ \ cracktipSet, hCc.isClosed.isOpen_compl.sdiff isClosed_cracktipSet⟩
      have hS_U : (ball (0 : ℂ) r₁ \ B₀) \ cracktipSet ⊆ (U : Set ℂ) := fun z ⟨⟨_, h2⟩, h3⟩ ↦
        ⟨fun hc ↦ h2 (hCB₀ hc), h3⟩
      have hU_cr : U ≤ Opens.interior cracktipSetᶜ := fun z hz ↦ by
        change z ∈ (Opens.interior cracktipSetᶜ : Set ℂ); rw [hcr_int]; exact hz.2
      have hJ_int0 : (Opens.interior Jᶜ : Set ℂ) = Jᶜ := hvJ.isClosed.isOpen_compl.interior_eq
      have hU_J : U ≤ Opens.interior Jᶜ := fun z hz ↦ by
        change z ∈ (Opens.interior Jᶜ : Set ℂ)
        rw [hJ_int0]
        exact fun hJ ↦ hz.2 (hJK.subset ⟨hJ, hz.1⟩).1
      obtain ⟨Dv, hDv, -⟩ := (by
        simpa only [hJ_int0] using hvJ.memWkpLoc :
          TauCeti.MemWkpLoc 2 (Opens.interior Jᶜ : Set ℂ) 1 v).exists_weakFDeriv_of_isOpen
      rw [← dirichletEnergyOn_eq_of_le_opens hU_cr ⟨_, huLim_weak⟩ hS_U,
        ← dirichletEnergyOn_eq_of_le_opens hU_J ⟨_, hDv⟩ hS_U]
      exact dirichletEnergyOn_congr_ae huv.symm hS_U
    have hsplit : ∀ (w : ℂ → ℝ) (L : Set ℂ), IsMSAdmissible w L →
        mumfordShahEnergy w L (ball (0 : ℂ) r₁) =
          mumfordShahEnergy w L B₀ + mumfordShahEnergy w L (ball (0 : ℂ) r₁ \ B₀) := by
      intro w L hwL
      have hL_int : (Opens.interior Lᶜ : Set ℂ) = Lᶜ := hwL.isClosed.isOpen_compl.interior_eq
      obtain ⟨Dw, hDw, -⟩ := (by
        simpa only [hL_int] using hwL.memWkpLoc :
          TauCeti.MemWkpLoc 2 (Opens.interior Lᶜ : Set ℂ) 1 w).exists_weakFDeriv_of_isOpen
      have hD_split : dirichletEnergyOn (Opens.interior Lᶜ) w (ball (0 : ℂ) r₁ \ L) =
          dirichletEnergyOn (Opens.interior Lᶜ) w (B₀ \ L) +
            dirichletEnergyOn (Opens.interior Lᶜ) w ((ball (0 : ℂ) r₁ \ B₀) \ L) := by
        have hdisj : Disjoint (B₀ \ L) ((ball (0 : ℂ) r₁ \ B₀) \ L) :=
          disjoint_left.2 fun _ h1 h2 ↦ h2.1.2 h1.1
        have hunion : ball (0 : ℂ) r₁ \ L = (B₀ \ L) ∪ ((ball (0 : ℂ) r₁ \ B₀) \ L) := by
          ext z; simp only [Set.mem_sdiff, mem_union]
          by_cases hzB : z ∈ B₀
          · exact ⟨fun ⟨_, hL⟩ ↦ Or.inl ⟨hzB, hL⟩,
              fun h ↦ ⟨hB₀_r₁ hzB, h.elim And.right And.right⟩⟩
          · exact ⟨fun ⟨hr, hL⟩ ↦ Or.inr ⟨⟨hr, hzB⟩, hL⟩,
              fun h ↦ h.elim (fun h1 ↦ (hzB h1.1).elim) (fun h2 ↦ ⟨h2.1.1, h2.2⟩)⟩
        have hsub : ∀ {S : Set ℂ}, S \ L ⊆ (Opens.interior Lᶜ : Set ℂ) := fun {_} _ h ↦ by
          rw [hL_int]; exact h.2
        rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDw hsub,
          dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDw hsub,
          dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDw hsub,
          hunion, lintegral_union
            ((isOpen_ball.measurableSet.diff hB₀o.measurableSet).diff hwL.isClosed.measurableSet)
            hdisj]
      have hH_split : μH[1] (L ∩ ball (0 : ℂ) r₁) =
          μH[1] (L ∩ B₀) + μH[1] (L ∩ (ball (0 : ℂ) r₁ \ B₀)) := by
        have hdisj : Disjoint (L ∩ B₀) (L ∩ (ball (0 : ℂ) r₁ \ B₀)) :=
          disjoint_left.2 fun _ h1 h2 ↦ h2.2.2 h1.2
        have hunion : L ∩ ball (0 : ℂ) r₁ = (L ∩ B₀) ∪ (L ∩ (ball (0 : ℂ) r₁ \ B₀)) := by
          ext z; simp only [mem_inter_iff, Set.mem_sdiff, mem_union]
          by_cases hzB : z ∈ B₀
          · exact ⟨fun ⟨hL, _⟩ ↦ Or.inl ⟨hL, hzB⟩,
              fun h ↦ ⟨h.elim And.left And.left, hB₀_r₁ hzB⟩⟩
          · exact ⟨fun ⟨hL, hr⟩ ↦ Or.inr ⟨hL, hr, hzB⟩,
              fun h ↦ h.elim (fun h1 ↦ (hzB h1.2).elim) (fun h2 ↦ ⟨h2.1, h2.2.1⟩)⟩
        rw [hunion, measure_union hdisj
          (hwL.isClosed.measurableSet.inter (isOpen_ball.measurableSet.diff hB₀o.measurableSet))]
      rw [mumfordShahEnergy_def, mumfordShahEnergy_def, mumfordShahEnergy_def, hD_split, hH_split]
      ac_rfl
    have htail_eq : mumfordShahEnergy uLim cracktipSet (ball (0 : ℂ) r₁ \ B₀) =
        mumfordShahEnergy v J (ball (0 : ℂ) r₁ \ B₀) := by
      rw [mumfordShahEnergy_def, mumfordShahEnergy_def, htail_D, htail_H]
    have htail_ne_top : mumfordShahEnergy uLim cracktipSet (ball (0 : ℂ) r₁ \ B₀) ≠ ⊤ :=
      (lt_of_le_of_lt (mumfordShahEnergy_mono_set sdiff_subset)
        (huLim_adm.mumfordShahEnergy_lt_top isOpen_ball isBounded_ball)).ne
    rw [hsplit uLim cracktipSet huLim_adm, hsplit v J hvJ, ← htail_eq] at hball_le
    exact ENNReal.le_of_add_le_add_right htail_ne_top hball_le
  -- Step 3b: Core barrier-box comparison for fixed compact `C' ⊆ ball 0 r₁ \ cracktipSet`
  -- and fixed `δ ∈ (0, 1 / 4)`.
  obtain ⟨R_B, hR_B, hballB⟩ := Metric.isOpen_iff.1 hBo 0 h0B
  set u_pw : ℂ → ℝ := @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))
  have hcomp_delta : ∀ (C' : Set ℂ), IsCompact C' → C' ⊆ ball (0 : ℂ) r₁ \ cracktipSet →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        (∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
            μH[1] (cracktipSet ∩ ball (0 : ℂ) r₁) ≤
          mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
            (∫⁻ z in (ball (0 : ℂ) (r₁ + δ) \ ball (0 : ℂ) r₁) \ cracktipSet,
              ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
            ENNReal.ofReal (10 * δ) := by
    intro C' hC'c hC'sub δ hδ0 hδ4
    set r₂ : ℝ := r₁ + δ
    set R : ℝ := r₁ + 2
    set Q : Set ℂ := barrierBox r₁ δ
    set Qo : Set ℂ := barrierBoxOpen r₁ δ
    set dQ : Set ℂ := frontier Q
    have hQc : IsClosed Q := isClosed_barrierBox r₁ δ
    have hQoo : IsOpen Qo := isOpen_barrierBoxOpen r₁ δ
    have hQ_int : interior Q = Qo := interior_barrierBox r₁ hδ0
    have hdQ_eq : dQ = Q \ Qo := frontier_barrierBox r₁ hδ0
    have hQ_sub_R : Q ⊆ ball (0 : ℂ) R := barrierBox_subset_ball hr₁ hδ0 hδ4
    let χ : ContDiffBump (0 : ℂ) := ⟨r₁ + δ / 4, r₂ - δ / 4, by linarith, by linarith⟩
    have hχ_cd1 : ContDiff ℝ 1 (χ : ℂ → ℝ) :=
      χ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦ ⟨χ.nonneg' z, χ.le_one⟩
    have hχ_one : ∀ z ∈ closedBall (0 : ℂ) (r₁ + δ / 4), χ z = 1 :=
      fun _ hz ↦ χ.one_of_mem_closedBall hz
    have hχ_zero : ∀ z, r₂ - δ / 4 ≤ ‖z‖ → χ z = 0 := fun z hz ↦
      χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hz)
    let h_n : ℕ → ℂ → ℝ := fun n z ↦ msRescaleFun 0 (r n) h z + c n
    let u_n : ℕ → ℂ → ℝ := fun n z ↦ msRescaleFun 0 (r n) u_pw z + c n
    let K_n : ℕ → Set ℂ := fun n ↦ msRescaleSet 0 (r n) K
    -- Compact transition set `A_δ ⊆ cracktipSetᶜ` on which `h_n → uLim` in `C¹`.
    let A_δ : Set ℂ := (closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) \ Qo
    have hA_comp : IsCompact A_δ :=
      ((isCompact_closedBall (0 : ℂ) r₂).diff isOpen_ball).diff hQoo
    have hA_sub_slit : A_δ ⊆ cracktipSetᶜ := fun z ⟨⟨h1, h2⟩, h3⟩ hcr ↦
      h3 (cracktipSet_inter_annulus_subset_barrierBoxOpen hr₁ hδ0 hδ4
        ⟨hcr, h1, fun hb ↦ h2 (ball_subset_ball (by linarith) hb)⟩)
    -- Eventual geometric conditions on `n`.
    have hev_R : ∀ᶠ n in atTop, r n * R < R_B := by
      have hmul : Tendsto (fun n ↦ r n * R) atTop (𝓝 (0 * R)) := hr_lim.mul_const R
      rw [zero_mul] at hmul
      exact hmul.eventually (Iio_mem_nhds hR_B)
    have hev_ann := hloose.eventually_rescale_inter_annulus_subset_barrierBoxOpen
      hr₁ hδ0 hδ4 hr_pos hr_lim
    have hev_C' := hloose.eventually_disjoint_compact hr₁_pos hC'c hC'sub hr_pos hr_lim
    obtain ⟨r_len, hr_len, hlen_bd⟩ := hloose.hausdorffMeasure_rescale_ball_ge hr₁_pos
    have hev_len : ∀ᶠ n in atTop, ENNReal.ofReal r₁ ≤ μH[1] (K_n n ∩ ball (0 : ℂ) r₁) := by
      filter_upwards [hr_lim.eventually (Iio_mem_nhds hr_len)] with n hn
      exact hlen_bd (r n) (hr_pos n) hn
    -- Helper: for large `n`, `h_n n` is harmonic on any subset of `ball 0 R \ K_n n`.
    have hhn_harm_on : ∀ n, r n * R < R_B →
        HarmonicOnNhd (h_n n) (ball (0 : ℂ) R \ K_n n) := by
      intro n hnR
      have hmap : MapsTo (fun z : ℂ ↦ (r n : ℝ) • z) (ball (0 : ℂ) R \ K_n n) (B \ K) := by
        intro z ⟨hzR, hzK⟩
        refine ⟨hballB ?_, ?_⟩
        · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
          exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hzR)
            (hr_pos n)).trans hnR
        · simpa [K_n, mem_msRescaleSet, Complex.real_smul] using hzK
      have h1 : HarmonicOnNhd (fun z ↦ h ((r n : ℝ) • z)) (ball (0 : ℂ) R \ K_n n) :=
        ((TauCeti.harmonicOnNhd_comp_smul_right_iff (r n) (hr_pos n).ne').2 hh).mono hmap
      have h2 : HarmonicOnNhd (fun z ↦ (r n) ^ (-(1 / 2 : ℝ)) • h ((r n : ℝ) • z) + c n)
          (ball (0 : ℂ) R \ K_n n) := fun z hz ↦
        ((h1 z hz).const_smul (c := (r n) ^ (-(1 / 2 : ℝ)))).add (harmonicAt_const (c := c n))
      convert h2 using 1
      funext z; simp [h_n, msRescaleFun_apply, Complex.real_smul]
    -- Step 3b(i): Finite-`n` competitor energy inequality.
    have hstep_n : ∀ᶠ n in atTop,
        (∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) +
            ENNReal.ofReal r₁ ≤
          mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
            (∫⁻ z in A_δ,
              ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
              ∂volume) +
            ENNReal.ofReal (10 * δ) := by
      filter_upwards [hev_R, hev_ann, hev_C', hev_len] with n hnR hn_ann hn_C' hn_len
      have hKn_cl : IsClosed (K_n n) := by
        have heq : K_n n = (fun z : ℂ ↦ 0 + (r n : ℂ) * z) ⁻¹' K := by
          ext z; exact mem_msRescaleSet
        rw [heq]; exact hKc.preimage (by fun_prop)
      have hKn_int : (Opens.interior (K_n n)ᶜ : Set ℂ) = (K_n n)ᶜ :=
        hKn_cl.isOpen_compl.interior_eq
      have hJ_int : (Opens.interior Jᶜ : Set ℂ) = Jᶜ := hvJ.isClosed.isOpen_compl.interior_eq
      -- Closed glued crack set `J_n` and glued competitor `w_n` at scale `1`.
      let J_n : Set ℂ :=
        ((J ∩ closedBall (0 : ℂ) r₁) \ Qo) ∪ (K_n n \ (ball (0 : ℂ) r₂ ∪ Qo)) ∪ dQ
      have hJn_cl : IsClosed J_n :=
        (((hvJ.isClosed.inter isClosed_closedBall).sdiff hQoo).union
          (hKn_cl.sdiff (isOpen_ball.union hQoo))).union isClosed_frontier
      have hJn_int : (Opens.interior J_nᶜ : Set ℂ) = J_nᶜ := hJn_cl.isOpen_compl.interior_eq
      let w_n : ℂ → ℝ := fun z ↦
        if z ∈ Qo then 0
        else if z ∈ ball (0 : ℂ) r₁ then v z
        else if z ∈ ball (0 : ℂ) r₂ then χ z * uLim z + (1 - χ z) * h_n n z
        else u_n n z
      -- Four-open-set cover of `J_nᶜ` for `MemWkpLoc 2 J_nᶜ 1 w_n`.
      let O₀ : Set ℂ := Qo
      let O₁ : Set ℂ := ball (0 : ℂ) r₁ \ (J ∪ Q)
      let O₂ : Set ℂ := (ball (0 : ℂ) r₂ \ closedBall (0 : ℂ) (r₁ - δ / 2)) \ Q
      let O₃ : Set ℂ := (closedBall (0 : ℂ) (r₂ - δ / 4))ᶜ \ (K_n n ∪ Q)
      have hO₀o : IsOpen O₀ := hQoo
      have hO₁o : IsOpen O₁ := isOpen_ball.sdiff (hvJ.isClosed.union hQc)
      have hO₂o : IsOpen O₂ := (isOpen_ball.sdiff isClosed_closedBall).sdiff hQc
      have hO₃o : IsOpen O₃ := isClosed_closedBall.isOpen_compl.sdiff (hKn_cl.union hQc)
      have hO₂_notC : ∀ z ∈ O₂, z ∉ C := fun z hz hzc ↦ by
        have hzB₀ : z ∈ ball (0 : ℂ) R₀ := hB₀sub (hCB₀ hzc)
        have h1 : ‖z‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hzB₀
        have h2 : r₁ - δ / 2 < ‖z‖ := by
          simpa [mem_closedBall, dist_zero_right, not_le] using hz.1.2
        linarith
      have hO₂_not_cr : O₂ ⊆ cracktipSetᶜ := fun z hz hcr ↦
        hz.2 (barrierBoxOpen_subset_barrierBox r₁ δ
          (cracktipSet_inter_annulus_subset_barrierBoxOpen hr₁ hδ0 hδ4
            ⟨hcr, ball_subset_closedBall hz.1.1,
              fun hb ↦ hz.1.2 (ball_subset_closedBall hb)⟩))
      have hO₂_not_Kn : O₂ ⊆ ball (0 : ℂ) R \ K_n n := fun z hz ↦
        ⟨ball_subset_ball (by linarith) hz.1.1, fun hzK ↦
          hz.2 (barrierBoxOpen_subset_barrierBox r₁ δ
            (hn_ann ⟨hzK, ball_subset_closedBall hz.1.1,
              fun hb ↦ hz.1.2 (ball_subset_closedBall hb)⟩))⟩
      have hO₀_sub : O₀ ⊆ J_nᶜ := fun z hz hmem ↦ by
        rcases hmem with (h1 | h2) | h3
        · exact h1.2 hz
        · exact h2.2 (Or.inr hz)
        · rw [hdQ_eq] at h3; exact h3.2 hz
      have hO₁_sub : O₁ ⊆ J_nᶜ := fun z ⟨hzb, hzJQ⟩ hmem ↦ by
        rcases hmem with (h1 | h2) | h3
        · exact hzJQ (Or.inl h1.1.1)
        · exact h2.2 (Or.inl (ball_subset_ball (by linarith) hzb))
        · rw [hdQ_eq] at h3; exact hzJQ (Or.inr h3.1)
      have hO₂_sub : O₂ ⊆ J_nᶜ := fun z hz hmem ↦ by
        rcases hmem with (h1 | h2) | h3
        · have hzcr : z ∈ cracktipSet := (hJK.subset ⟨h1.1.1, hO₂_notC z hz⟩).1
          exact hO₂_not_cr hz hzcr
        · exact h2.2 (Or.inl hz.1.1)
        · rw [hdQ_eq] at h3; exact hz.2 h3.1
      have hO₃_sub : O₃ ⊆ J_nᶜ := fun z ⟨hzout, hzKQ⟩ hmem ↦ by
        rcases hmem with (h1 | h2) | h3
        · have hle : ‖z‖ ≤ r₁ := by simpa [mem_closedBall, dist_zero_right] using h1.1.2
          have hgt : r₂ - δ / 4 < ‖z‖ := by
            simpa [mem_closedBall, dist_zero_right, not_le] using hzout
          linarith
        · exact hzKQ (Or.inl h2.1)
        · rw [hdQ_eq] at h3; exact hzKQ (Or.inr h3.1)
      let O : Fin 4 → Opens ℂ := ![⟨O₀, hO₀o⟩, ⟨O₁, hO₁o⟩, ⟨O₂, hO₂o⟩, ⟨O₃, hO₃o⟩]
      have hcov : J_nᶜ ⊆ ⋃ i : Fin 4, (O i : Set ℂ) := by
        intro z hz
        by_cases hQo : z ∈ Qo
        · exact mem_iUnion.2 ⟨0, hQo⟩
        · have hzQ : z ∉ Q := fun hq ↦ hz (Or.inr (by rw [hdQ_eq]; exact ⟨hq, hQo⟩))
          by_cases h1 : z ∈ ball (0 : ℂ) r₁
          · have hzJ : z ∉ J := fun hj ↦
              hz (Or.inl (Or.inl ⟨⟨hj, ball_subset_closedBall h1⟩, hQo⟩))
            exact mem_iUnion.2 ⟨1, h1, fun h ↦ h.elim hzJ hzQ⟩
          · by_cases h2 : z ∈ ball (0 : ℂ) r₂
            · have hge : r₁ ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h1
              have hnot_cb : z ∉ closedBall (0 : ℂ) (r₁ - δ / 2) := by
                rw [mem_closedBall, dist_zero_right, not_le]; linarith
              exact mem_iUnion.2 ⟨2, ⟨h2, hnot_cb⟩, hzQ⟩
            · have hge : r₂ ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h2
              have hnot_cb : z ∉ closedBall (0 : ℂ) (r₂ - δ / 4) := by
                rw [mem_closedBall, dist_zero_right, not_le]; linarith
              have hzK : z ∉ K_n n := fun hk ↦
                hz (Or.inl (Or.inr ⟨hk, fun h ↦ h.elim h2 hQo⟩))
              exact mem_iUnion.2 ⟨3, hnot_cb, fun h ↦ h.elim hzK hzQ⟩
      -- `u_n n ∈ W^{1,2}_loc(K_nᶜ)` and `u_n n =ᵐ h_n n` on `ball 0 R \ K_n n`.
      have hun_wkp : TauCeti.MemWkpLoc 2 (K_n n)ᶜ 1 (u_n n) := by
        set A : ℂ ≃L[ℝ] ℂ :=
          (LinearEquiv.smulOfNeZero ℝ ℂ (r n) (hr_pos n).ne').toContinuousLinearEquiv
        have hmaps : MapsTo (fun z ↦ A z + 0) (K_n n)ᶜ Kᶜ := fun z hz ↦ by
          simpa [K_n, mem_msRescaleSet, A, Complex.real_smul] using hz
        have hcomp := (hadm_dir.memWkpLoc.comp_continuousLinearEquiv_add A 0 hmaps).const_smul
          ((r n) ^ (-(1 / 2 : ℝ)))
        have heq : (fun z ↦ (r n) ^ (-(1 / 2 : ℝ)) • u_pw (A z + 0) + c n) = u_n n :=
          funext fun z ↦ by simp [u_n, msRescaleFun_apply, A, Complex.real_smul]
        rw [← heq]
        exact hcomp.add (TauCeti.memWkpLoc_const (c n))
      have hun_ae_hn : u_n n =ᵐ[volume.restrict (ball (0 : ℂ) R \ K_n n)] h_n n := by
        have hmap : MapsTo (fun z : ℂ ↦ (r n : ℝ) • z) (ball (0 : ℂ) R \ K_n n) (B \ K) := by
          intro z ⟨hzR, hzK⟩
          refine ⟨hballB ?_, ?_⟩
          · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
            exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hzR)
              (hr_pos n)).trans hnR
          · simpa [K_n, mem_msRescaleSet, Complex.real_smul] using hzK
        have hae_pw : u_pw =ᵐ[volume.restrict (B \ K)] h := by
          filter_upwards [huh, ae_restrict_mem (hBo.sdiff hKc).measurableSet] with w hw1 hw2
          simp only [u_pw, Set.piecewise, hw2.1, ↓reduceIte, hw1]
        let E : Set ℂ := {w | ¬(w ∈ B \ K → u_pw w = h w)}
        have hzeroW : volume E = 0 := by
          rwa [Filter.EventuallyEq, ae_restrict_iff' (hBo.sdiff hKc).measurableSet,
            ae_iff] at hae_pw
        have hpre : volume ((fun z : ℂ ↦ (r n : ℝ) • z) ⁻¹' E) = 0 := by
          have hpre_eq : (fun z : ℂ ↦ (r n : ℝ) • z) ⁻¹' E = (r n)⁻¹ • E := by
            ext z; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero (hr_pos n).ne')]
          rw [hpre_eq, Measure.addHaar_smul, hzeroW, mul_zero]
        rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_ball.sdiff hKn_cl).measurableSet, ae_iff]
        refine measure_mono_null (fun z hz ↦ ?_) hpre
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, not_imp] at hz ⊢
        refine ⟨hmap hz.1, fun heq ↦ hz.2 ?_⟩
        simp only [u_n, h_n, msRescaleFun_apply, zero_add, Complex.real_smul] at heq ⊢
        rw [heq]
      have hblend_cd1 : ContDiffOn ℝ 1 (fun z ↦ χ z * uLim z + (1 - χ z) * h_n n z) O₂ := by
        have h1 : ContDiffOn ℝ 1 uLim O₂ :=
          (huLim.contDiffOn.of_le (by norm_num)).mono hO₂_not_cr
        have h2 : ContDiffOn ℝ 1 (h_n n) O₂ :=
          ((hhn_harm_on n hnR).contDiffOn.of_le (by norm_num)).mono hO₂_not_Kn
        exact (hχ_cd1.contDiffOn.mul h1).add ((contDiffOn_const.sub hχ_cd1.contDiffOn).mul h2)
      -- Establish `w_n` agrees a.e. with a `W^{1,2}_loc` function on each of `O₀, O₁, O₂, O₃`.
      have hw_O₀ : w_n =ᵐ[volume.restrict O₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem hO₀o.measurableSet] with z hz
        change z ∈ Qo at hz; simp only [w_n, hz, ↓reduceIte]
      have hw_O₁ : w_n =ᵐ[volume.restrict O₁] v := by
        filter_upwards [ae_restrict_mem hO₁o.measurableSet] with z hz
        have hnotQ : z ∉ Qo := fun h ↦ hz.2 (Or.inr (barrierBoxOpen_subset_barrierBox r₁ δ h))
        simp only [w_n, hnotQ, hz.1, ↓reduceIte]
      have hw_O₂ : w_n =ᵐ[volume.restrict O₂] fun z ↦ χ z * uLim z + (1 - χ z) * h_n n z := by
        have hO₂_sub_C : O₂ ⊆ Cᶜ \ cracktipSet := fun z hz ↦ ⟨hO₂_notC z hz, hO₂_not_cr hz⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hO₂_sub_C huv,
          ae_restrict_mem hO₂o.measurableSet] with z hvz hz
        have hnotQ : z ∉ Qo := fun h ↦ hz.2 (barrierBoxOpen_subset_barrierBox r₁ δ h)
        simp only [w_n, hnotQ, ↓reduceIte]
        by_cases h1 : z ∈ ball (0 : ℂ) r₁
        · have hχ1 : χ z = 1 :=
            hχ_one z (ball_subset_closedBall (ball_subset_ball (by linarith) h1))
          simp [h1, hχ1, hvz]
        · simp [h1, hz.1.1]
      have hw_O₃ : w_n =ᵐ[volume.restrict O₃] u_n n := by
        have hO₃_inter_sub : O₃ ∩ ball (0 : ℂ) r₂ ⊆ ball (0 : ℂ) R \ K_n n := fun z ⟨hz3, hzb⟩ ↦
          ⟨ball_subset_ball (by linarith) hzb, fun hk ↦ hz3.2 (Or.inl hk)⟩
        have hgood_ae : ∀ᵐ z ∂volume, z ∈ O₃ ∩ ball (0 : ℂ) r₂ → u_n n z = h_n n z :=
          (ae_restrict_iff' (hO₃o.inter isOpen_ball).measurableSet).1
            (ae_restrict_of_ae_restrict_of_subset hO₃_inter_sub hun_ae_hn)
        filter_upwards [ae_restrict_mem hO₃o.measurableSet,
          ae_restrict_of_ae hgood_ae] with z hz hgood
        have hnotQ : z ∉ Qo := fun h ↦ hz.2 (Or.inr (barrierBoxOpen_subset_barrierBox r₁ δ h))
        have hgt : r₂ - δ / 4 < ‖z‖ := by
          simpa [mem_closedBall, dist_zero_right, not_le] using hz.1
        have hnot1 : z ∉ ball (0 : ℂ) r₁ := by
          rw [mem_ball, dist_zero_right, not_lt]; linarith
        have hχ0 : χ z = 0 := hχ_zero z hgt.le
        simp only [w_n, hnotQ, hnot1, ↓reduceIte]
        by_cases h2 : z ∈ ball (0 : ℂ) r₂
        · simp only [h2, ↓reduceIte, hχ0, zero_mul, sub_zero, one_mul, zero_add]
          exact (hgood ⟨hz, h2⟩).symm
        · simp [h2]
      have hwn_wkp : TauCeti.MemWkpLoc 2 J_nᶜ 1 w_n := by
        refine (TauCeti.memWkpLoc_iff_forall_inter O hcov).2 fun i ↦ ?_
        fin_cases i
        · change TauCeti.MemWkpLoc 2 (J_nᶜ ∩ O₀) 1 w_n; rw [inter_eq_right.2 hO₀_sub]
          exact (TauCeti.memWkpLoc_const (0 : ℝ)).congr_ae hw_O₀.symm
        · change TauCeti.MemWkpLoc 2 (J_nᶜ ∩ O₁) 1 w_n; rw [inter_eq_right.2 hO₁_sub]
          exact (hvJ.memWkpLoc.mono
            (show O₁ ⊆ Jᶜ from fun _ hz hJ ↦ hz.2 (Or.inl hJ))).congr_ae hw_O₁.symm
        · change TauCeti.MemWkpLoc 2 (J_nᶜ ∩ O₂) 1 w_n; rw [inter_eq_right.2 hO₂_sub]
          exact (hblend_cd1.memWkpLoc (Ω := ⟨O₂, hO₂o⟩) Subset.rfl).congr_ae hw_O₂.symm
        · change TauCeti.MemWkpLoc 2 (J_nᶜ ∩ O₃) 1 w_n; rw [inter_eq_right.2 hO₃_sub]
          exact (hun_wkp.mono
            (show O₃ ⊆ (K_n n)ᶜ from fun _ hz hK ↦ hz.2 (Or.inl hK))).congr_ae hw_O₃.symm
      -- Rescale `(w_n - c n, J_n)` back to the original domain `(B, g)`.
      let J_orig : Set ℂ := msRescaleSet 0 (r n)⁻¹ J_n
      let v_orig : ℂ → ℝ := fun z ↦
        (r n) ^ (1 / 2 : ℝ) * (w_n ((r n : ℂ)⁻¹ * z) - c n)
      have hJ_orig_res : msRescaleSet 0 (r n) J_orig = J_n := by
        simpa [J_orig] using msRescaleSet_inv_left 0 (hr_pos n).ne' J_n
      have hv_orig_res : (fun z ↦ msRescaleFun 0 (r n) v_orig z + c n) = w_n := by
        funext z
        simp only [v_orig, msRescaleFun_apply, zero_add]
        have hcancel : (r n : ℂ)⁻¹ * ((r n : ℂ) * z) = z := by
          rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hr_pos n).ne'), one_mul]
        rw [hcancel, ← mul_assoc, ← Real.rpow_add (hr_pos n)]; norm_num
      have hJ_orig_cl : IsClosed J_orig :=
        (show J_orig = (fun z : ℂ ↦ 0 + (((r n)⁻¹ : ℝ) : ℂ) * z) ⁻¹' J_n from
          Set.ext fun _ ↦ mem_msRescaleSet) ▸ hJn_cl.preimage (by fun_prop)
      have hJ_orig_sub : J_orig ⊆ closure B := fun z hz ↦ by
        have hzr : (r n : ℂ)⁻¹ * z ∈ J_n := by
          simpa [J_orig, mem_msRescaleSet, Complex.ofReal_inv] using hz
        by_cases hnorm : ‖(r n : ℂ)⁻¹ * z‖ < R
        · apply subset_closure; apply hballB; rw [mem_ball, dist_zero_right]
          have h1 : ‖z‖ = r n * ‖(r n : ℂ)⁻¹ * z‖ := by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos n),
              ← mul_assoc, mul_inv_cancel₀ (hr_pos n).ne', one_mul]
          rw [h1]; exact (mul_lt_mul_of_pos_left hnorm (hr_pos n)).trans hnR
        · have hnot1 : (r n : ℂ)⁻¹ * z ∉ closedBall (0 : ℂ) r₁ := by
            rw [mem_closedBall, dist_zero_right, not_le]; linarith
          have hnotQ : (r n : ℂ)⁻¹ * z ∉ Q := fun hq ↦
            hnorm (by simpa [mem_ball, dist_zero_right] using hQ_sub_R hq)
          rcases hzr with (h1 | h2) | h3
          · exact (hnot1 h1.1.2).elim
          · have hzK : z ∈ K := by
              have hmem := mem_msRescaleSet.1 h2.1
              simpa [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hr_pos n).ne')] using hmem
            exact hadm_dir.subset_closure hzK
          · rw [hdQ_eq] at h3; exact (hnotQ h3.1).elim
      have hv_pw_eq : Set.piecewise B v_orig g = v_orig := by
        funext z
        by_cases hzB : z ∈ B
        · simp [Set.piecewise, hzB]
        · simp only [Set.piecewise, hzB, ↓reduceIte, v_orig]
          have hge : R ≤ ‖(r n : ℂ)⁻¹ * z‖ := by
            by_contra hlt; push Not at hlt
            apply hzB; apply hballB; rw [mem_ball, dist_zero_right]
            have h1 : ‖z‖ = r n * ‖(r n : ℂ)⁻¹ * z‖ := by
              rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos n),
                ← mul_assoc, mul_inv_cancel₀ (hr_pos n).ne', one_mul]
            rw [h1]; exact (mul_lt_mul_of_pos_left hlt (hr_pos n)).trans hnR
          have hnotQ : (r n : ℂ)⁻¹ * z ∉ Qo := fun hq ↦ by
            have := hQ_sub_R (barrierBoxOpen_subset_barrierBox r₁ δ hq)
            rw [mem_ball, dist_zero_right] at this; linarith
          have hnot1 : (r n : ℂ)⁻¹ * z ∉ ball (0 : ℂ) r₁ := by
            rw [mem_ball, dist_zero_right, not_lt]; linarith
          have hnot2 : (r n : ℂ)⁻¹ * z ∉ ball (0 : ℂ) r₂ := by
            rw [mem_ball, dist_zero_right, not_lt]; linarith
          simp only [w_n, hnotQ, hnot1, hnot2, ↓reduceIte, u_n, msRescaleFun_apply, zero_add]
          have hcancel : (r n : ℂ) * ((r n : ℂ)⁻¹ * z) = z :=
            mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hr_pos n).ne') z
          rw [hcancel, add_sub_cancel_right, ← mul_assoc, ← Real.rpow_add (hr_pos n)]
          simp [u_pw, hzB]
      have hv_orig_wkp : TauCeti.MemWkpLoc 2 J_origᶜ 1 (Set.piecewise B v_orig g) := by
        rw [hv_pw_eq]
        set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ (r n)⁻¹
          (inv_ne_zero (hr_pos n).ne')).toContinuousLinearEquiv
        have hmaps : MapsTo (fun z ↦ A z + 0) J_origᶜ J_nᶜ := fun z hz ↦ by
          simpa [J_orig, mem_msRescaleSet, A, Complex.real_smul, Complex.ofReal_inv] using hz
        have hcomp :=
          ((hwn_wkp.sub (TauCeti.memWkpLoc_const (c n))).comp_continuousLinearEquiv_add A 0
            hmaps).const_smul ((r n) ^ (1 / 2 : ℝ))
        convert hcomp using 1
        funext z; simp [v_orig, A, Complex.real_smul, Complex.ofReal_inv]
      -- Compute weak derivatives and split Dirichlet & Hausdorff energies at scale `1`.
      let B_n : Set ℂ := msRescaleSet 0 (r n) B
      have hBn_open : IsOpen B_n :=
        (show B_n = (fun z : ℂ ↦ 0 + (r n : ℂ) * z) ⁻¹' B from
          Set.ext fun _ ↦ mem_msRescaleSet) ▸ hBo.preimage (by fun_prop)
      have hR_sub_Bn : ball (0 : ℂ) R ⊆ B_n := fun z hz ↦ by
        rw [mem_msRescaleSet]; apply hballB
        rw [zero_add, mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hr_pos n)]
        exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hz)
          (hr_pos n)).trans hnR
      obtain ⟨Dwn, hDwn, -⟩ := (by
        simpa only [hJn_int] using hwn_wkp :
          TauCeti.MemWkpLoc 2 (Opens.interior J_nᶜ : Set ℂ) 1 w_n).exists_weakFDeriv_of_isOpen
      obtain ⟨Dun, hDun, -⟩ := (by
        simpa only [hKn_int] using hun_wkp : TauCeti.MemWkpLoc 2
          (Opens.interior (K_n n)ᶜ : Set ℂ) 1 (u_n n)).exists_weakFDeriv_of_isOpen
      obtain ⟨Dv, hDv, -⟩ := (by
        simpa only [hJ_int] using hvJ.memWkpLoc :
          TauCeti.MemWkpLoc 2 (Opens.interior Jᶜ : Set ℂ) 1 v).exists_weakFDeriv_of_isOpen
      -- Identify `Dwn` a.e. on `O₀, O₁, O₂, O₃`.
      have hDwn_O₀ : Dwn =ᵐ[volume.restrict O₀] 0 := by
        have hle : (⟨O₀, hO₀o⟩ : Opens ℂ) ≤ Opens.interior J_nᶜ := fun z hz ↦ by
          change z ∈ (Opens.interior J_nᶜ : Set ℂ); rw [hJn_int]; exact hO₀_sub hz
        have h0 : TauCeti.HasWeakFDerivOn volume ⟨O₀, hO₀o⟩ (fun _ : ℂ ↦ (0 : ℝ)) 0 := by
          simpa [fderiv_const] using (contDiffOn_const (c := (0 : ℝ))).hasWeakFDerivOn_fderiv
            (Ω := (⟨O₀, hO₀o⟩ : Opens ℂ))
        exact ((hDwn.mono hle).congr_ae hw_O₀).ae_eq h0
      have hDwn_O₁ : Dwn =ᵐ[volume.restrict O₁] Dv := by
        have hle1 : (⟨O₁, hO₁o⟩ : Opens ℂ) ≤ Opens.interior J_nᶜ := fun z hz ↦ by
          change z ∈ (Opens.interior J_nᶜ : Set ℂ); rw [hJn_int]; exact hO₁_sub hz
        have hle2 : (⟨O₁, hO₁o⟩ : Opens ℂ) ≤ Opens.interior Jᶜ := fun z hz ↦ by
          change z ∈ (Opens.interior Jᶜ : Set ℂ); rw [hJ_int]; exact fun hJ ↦ hz.2 (Or.inl hJ)
        exact ((hDwn.mono hle1).congr_ae hw_O₁).ae_eq (hDv.mono hle2)
      have hDwn_O₂ : Dwn =ᵐ[volume.restrict O₂]
          fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) := by
        have hle : (⟨O₂, hO₂o⟩ : Opens ℂ) ≤ Opens.interior J_nᶜ := fun z hz ↦ by
          change z ∈ (Opens.interior J_nᶜ : Set ℂ); rw [hJn_int]; exact hO₂_sub hz
        exact ((hDwn.mono hle).congr_ae hw_O₂).ae_eq
          (hblend_cd1.hasWeakFDerivOn_fderiv (Ω := (⟨O₂, hO₂o⟩ : Opens ℂ)))
      have hDwn_O₃ : Dwn =ᵐ[volume.restrict O₃] Dun := by
        have hle1 : (⟨O₃, hO₃o⟩ : Opens ℂ) ≤ Opens.interior J_nᶜ := fun z hz ↦ by
          change z ∈ (Opens.interior J_nᶜ : Set ℂ); rw [hJn_int]; exact hO₃_sub hz
        have hle2 : (⟨O₃, hO₃o⟩ : Opens ℂ) ≤ Opens.interior (K_n n)ᶜ := fun z hz ↦ by
          change z ∈ (Opens.interior (K_n n)ᶜ : Set ℂ); rw [hKn_int]
          exact fun hk ↦ hz.2 (Or.inl hk)
        exact ((hDwn.mono hle1).congr_ae hw_O₃).ae_eq (hDun.mono hle2)
      -- Upper bound on the Dirichlet energy of `w_n` on `B_n \ J_n`.
      have hDw_le : dirichletEnergyOn (Opens.interior J_nᶜ) w_n (B_n \ J_n) ≤
          dirichletEnergyOn (Opens.interior Jᶜ) v (ball (0 : ℂ) r₁ \ J) +
            (∫⁻ z in A_δ,
              ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
              ∂volume) +
            dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n)
              ((B_n \ ball (0 : ℂ) r₂) \ K_n n) := by
        have hsubJ : B_n \ J_n ⊆ (Opens.interior J_nᶜ : Set ℂ) := by
          rw [hJn_int]; exact fun _ h ↦ h.2
        have hsubv : ball (0 : ℂ) r₁ \ J ⊆ (Opens.interior Jᶜ : Set ℂ) := by
          rw [hJ_int]; exact fun _ h ↦ h.2
        have hsubu : (B_n \ ball (0 : ℂ) r₂) \ K_n n ⊆ (Opens.interior (K_n n)ᶜ : Set ℂ) := by
          rw [hKn_int]; exact fun _ h ↦ h.2
        rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDwn hsubJ,
          dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv hsubv,
          dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDun hsubu]
        let S₀ : Set ℂ := (B_n \ J_n) ∩ Qo
        let S₁ : Set ℂ := (B_n \ J_n) ∩ (ball (0 : ℂ) r₁ \ Q)
        let S₂ : Set ℂ := (B_n \ J_n) ∩ ((ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) \ Q)
        let S₃ : Set ℂ := (B_n \ J_n) ∩ ((ball (0 : ℂ) r₂)ᶜ \ Q)
        have hpart : B_n \ J_n ⊆ S₀ ∪ S₁ ∪ S₂ ∪ S₃ := fun z hz ↦ by
          by_cases hQo : z ∈ Qo
          · exact Or.inl (Or.inl (Or.inl ⟨hz, hQo⟩))
          · have hzQ : z ∉ Q := fun hq ↦ hz.2 (Or.inr (by rw [hdQ_eq]; exact ⟨hq, hQo⟩))
            by_cases h1 : z ∈ ball (0 : ℂ) r₁
            · exact Or.inl (Or.inl (Or.inr ⟨hz, h1, hzQ⟩))
            · by_cases h2 : z ∈ ball (0 : ℂ) r₂
              · exact Or.inl (Or.inr ⟨hz, ⟨h2, h1⟩, hzQ⟩)
              · exact Or.inr ⟨hz, h2, hzQ⟩
        have hI₀ : ∫⁻ z in S₀, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume = 0 := by
          rw [lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
            (inter_subset_right (s := B_n \ J_n)) hDwn_O₀).mono
            fun z hz ↦ show ENNReal.ofReal (‖Dwn z‖ ^ 2) = 0 by simp [hz]), lintegral_zero]
        have hI₁ : ∫⁻ z in S₁, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume ≤
            ∫⁻ z in ball (0 : ℂ) r₁ \ J, ENNReal.ofReal (‖Dv z‖ ^ 2) ∂volume := by
          have hS₁_O₁ : S₁ ⊆ O₁ := fun z ⟨hz, h1, hQ⟩ ↦
            ⟨h1, fun h ↦ h.elim (fun hJ ↦ hz.2 (Or.inl (Or.inl ⟨⟨hJ, ball_subset_closedBall h1⟩,
              fun hq ↦ hQ (barrierBoxOpen_subset_barrierBox r₁ δ hq)⟩))) hQ⟩
          rw [lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hS₁_O₁ hDwn_O₁).mono
            fun z hz ↦ by rw [hz])]
          exact lintegral_mono_set (fun z hz ↦ ⟨(hS₁_O₁ hz).1, fun hJ ↦ (hS₁_O₁ hz).2 (Or.inl hJ)⟩)
        have hI₂ : ∫⁻ z in S₂, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume ≤
            ∫⁻ z in A_δ,
              ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
              ∂volume := by
          have hS₂_O₂ : S₂ ⊆ O₂ := fun z ⟨_, ⟨h2, h1⟩, hQ⟩ ↦ by
            have hge : r₁ ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h1
            exact ⟨⟨h2, by rw [mem_closedBall, dist_zero_right, not_le]; linarith⟩, hQ⟩
          have hS₂_A : S₂ ⊆ A_δ := fun z ⟨_, ⟨h2, h1⟩, hQ⟩ ↦
            ⟨⟨ball_subset_closedBall h2, h1⟩,
              fun hq ↦ hQ (barrierBoxOpen_subset_barrierBox r₁ δ hq)⟩
          rw [lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hS₂_O₂ hDwn_O₂).mono
            fun z hz ↦ by rw [hz])]
          exact lintegral_mono_set hS₂_A
        have hI₃ : ∫⁻ z in S₃, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume ≤
            ∫⁻ z in (B_n \ ball (0 : ℂ) r₂) \ K_n n, ENNReal.ofReal (‖Dun z‖ ^ 2) ∂volume := by
          have hS₃_O₃ : S₃ ⊆ O₃ := fun z ⟨hz, h2, hQ⟩ ↦ by
            have hge : r₂ ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h2
            refine ⟨by rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; linarith,
              fun h ↦ h.elim (fun hK ↦ hz.2 (Or.inl (Or.inr ⟨hK, fun h' ↦ h'.elim h2
                (fun hq ↦ hQ (barrierBoxOpen_subset_barrierBox r₁ δ hq))⟩))) hQ⟩
          rw [lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hS₃_O₃ hDwn_O₃).mono
            fun z hz ↦ by rw [hz])]
          exact lintegral_mono_set fun z hzS ↦
            ⟨⟨hzS.1.1, hzS.2.1⟩, fun hK ↦ (hS₃_O₃ hzS).2 (Or.inl hK)⟩
        calc ∫⁻ z in B_n \ J_n, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume
            ≤ ∫⁻ z in S₀ ∪ S₁ ∪ S₂ ∪ S₃, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume :=
              lintegral_mono_set hpart
          _ ≤ (∫⁻ z in S₀ ∪ S₁ ∪ S₂, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume) +
                ∫⁻ z in S₃, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume := lintegral_union_le _ _ _
          _ ≤ ((∫⁻ z in S₀ ∪ S₁, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume) +
                ∫⁻ z in S₂, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume) +
                ∫⁻ z in S₃, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume :=
              add_le_add (lintegral_union_le _ _ _) le_rfl
          _ ≤ (((∫⁻ z in S₀, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume) +
                ∫⁻ z in S₁, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume) +
                ∫⁻ z in S₂, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume) +
                ∫⁻ z in S₃, ENNReal.ofReal (‖Dwn z‖ ^ 2) ∂volume :=
              add_le_add (add_le_add (lintegral_union_le _ _ _) le_rfl) le_rfl
          _ ≤ (∫⁻ z in ball (0 : ℂ) r₁ \ J, ENNReal.ofReal (‖Dv z‖ ^ 2) ∂volume) +
                (∫⁻ z in A_δ,
                  ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
                  ∂volume) +
                ∫⁻ z in (B_n \ ball (0 : ℂ) r₂) \ K_n n, ENNReal.ofReal (‖Dun z‖ ^ 2) ∂volume := by
              rw [hI₀, zero_add]
              exact add_le_add (add_le_add hI₁ hI₂) hI₃
      -- Upper bound on `μH[1] J_n`.
      have hHJn_le : μH[1] J_n ≤
          μH[1] (J ∩ ball (0 : ℂ) r₁) + μH[1] (K_n n \ ball (0 : ℂ) r₂) +
            ENNReal.ofReal (10 * δ) := by
        have h1_sub : (J ∩ closedBall (0 : ℂ) r₁) \ Qo ⊆ J ∩ ball (0 : ℂ) r₁ := by
          rintro z ⟨⟨hzJ, hzcb⟩, hnotQ⟩
          refine ⟨hzJ, ?_⟩
          by_contra hnotb
          have hnorm : ‖z‖ = r₁ := le_antisymm
            (by simpa [mem_closedBall, dist_zero_right] using hzcb)
            (by simpa [mem_ball, dist_zero_right, not_lt] using hnotb)
          have hnotC : z ∉ C := fun hzc ↦ by
            have := hB₀sub (hCB₀ hzc); rw [mem_ball, dist_zero_right] at this; linarith
          have hzcr : z ∈ cracktipSet := (hJK.subset ⟨hzJ, hnotC⟩).1
          exact hnotQ (cracktipSet_inter_annulus_subset_barrierBoxOpen hr₁ hδ0 hδ4
            ⟨hzcr, closedBall_subset_closedBall (by linarith) hzcb,
              by rw [mem_ball, dist_zero_right, not_lt]; linarith⟩)
        have h2_sub : K_n n \ (ball (0 : ℂ) r₂ ∪ Qo) ⊆ K_n n \ ball (0 : ℂ) r₂ :=
          sdiff_subset_sdiff_right subset_union_left
        calc μH[1] J_n
            ≤ μH[1] (((J ∩ closedBall (0 : ℂ) r₁) \ Qo) ∪ (K_n n \ (ball (0 : ℂ) r₂ ∪ Qo))) +
                μH[1] dQ := measure_union_le _ _
          _ ≤ (μH[1] ((J ∩ closedBall (0 : ℂ) r₁) \ Qo) + μH[1] (K_n n \ (ball (0 : ℂ) r₂ ∪ Qo))) +
                μH[1] dQ := add_le_add (measure_union_le _ _) le_rfl
          _ ≤ (μH[1] (J ∩ ball (0 : ℂ) r₁) + μH[1] (K_n n \ ball (0 : ℂ) r₂)) +
                ENNReal.ofReal (10 * δ) :=
              add_le_add (add_le_add (measure_mono h1_sub) (measure_mono h2_sub))
                (hausdorffMeasure_frontier_barrierBox_le r₁ hδ0)
      -- Rescale energies back to `(B, g)` to check admissibility and apply `hmin.energy_le`.
      have hscale_u : ENNReal.ofReal (r n)⁻¹ * msDirichletEnergy B g u K =
          dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n) (B_n \ K_n n) + μH[1] (K_n n) := by
        rw [msDirichletEnergy_def, mul_add, ← hausdorffMeasure_one_msRescaleSet 0 (hr_pos n) K]
        congr 1
        set Φ : C(ℂ, ℂ) := ⟨fun z : ℂ ↦ 0 + (r n : ℂ) * z, by fun_prop⟩
        have hOeq : Opens.interior (K_n n)ᶜ = (Opens.interior Kᶜ).comap Φ := by
          ext z
          change z ∈ (Opens.interior (K_n n)ᶜ : Set ℂ) ↔ Φ z ∈ (Opens.interior Kᶜ : Set ℂ)
          rw [hKn_int, hKc_int]; exact mem_msRescaleSet.not
        have hsub_u : B_n \ K_n n ⊆ (Opens.interior (K_n n)ᶜ : Set ℂ) := by
          rw [hKn_int]; exact fun _ h ↦ h.2
        rw [dirichletEnergyOn_add_const _ _ (c n) hsub_u, hOeq, ← msRescaleSet_sdiff]
        exact (dirichletEnergyOn_rescale 0 (hr_pos n) (by rw [hKc_int]; exact fun _ h ↦ h.2)).symm
      have hscale_v : ENNReal.ofReal (r n)⁻¹ * msDirichletEnergy B g v_orig J_orig =
          dirichletEnergyOn (Opens.interior J_nᶜ) w_n (B_n \ J_n) + μH[1] J_n := by
        rw [msDirichletEnergy_def, mul_add,
          ← hausdorffMeasure_one_msRescaleSet 0 (hr_pos n) J_orig, hJ_orig_res]
        congr 1
        set Φ : C(ℂ, ℂ) := ⟨fun z : ℂ ↦ 0 + (r n : ℂ) * z, by fun_prop⟩
        have hJ_orig_int : (Opens.interior J_origᶜ : Set ℂ) = J_origᶜ :=
          hJ_orig_cl.isOpen_compl.interior_eq
        have hOeq : Opens.interior J_nᶜ = (Opens.interior J_origᶜ).comap Φ := by
          ext z
          change z ∈ (Opens.interior J_nᶜ : Set ℂ) ↔ Φ z ∈ (Opens.interior J_origᶜ : Set ℂ)
          rw [hJn_int, hJ_orig_int, ← hJ_orig_res]; exact mem_msRescaleSet.not
        have hsub_w : B_n \ J_n ⊆ (Opens.interior J_nᶜ : Set ℂ) := by
          rw [hJn_int]; exact fun _ h ↦ h.2
        rw [← hv_orig_res, dirichletEnergyOn_add_const _ _ (c n) hsub_w, hOeq, ← hJ_orig_res,
          ← msRescaleSet_sdiff, hv_pw_eq]
        exact (dirichletEnergyOn_rescale 0 (hr_pos n)
          (by rw [hJ_orig_int]; exact fun _ h ↦ h.2)).symm
      have hEu_fin : ENNReal.ofReal (r n)⁻¹ * msDirichletEnergy B g u K < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hadm_dir.msDirichletEnergy_lt_top
      have hA_fin : ∫⁻ z in A_δ,
          ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2) ∂volume <
          ⊤ := by
        let U_A : Set ℂ := (ball (0 : ℂ) R \ K_n n) ∩ cracktipSetᶜ
        have hUAo : IsOpen U_A := (isOpen_ball.sdiff hKn_cl).inter isClosed_cracktipSet.isOpen_compl
        have hA_UA : A_δ ⊆ U_A := fun z ⟨⟨h1, h2⟩, h3⟩ ↦
          ⟨⟨closedBall_subset_ball (by linarith) h1,
            fun hk ↦ h3 (hn_ann ⟨hk, h1, fun hb ↦ h2 (ball_subset_ball (by linarith) hb)⟩)⟩,
            hA_sub_slit ⟨⟨h1, h2⟩, h3⟩⟩
        have hbl_UA : ContDiffOn ℝ 1 (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) U_A :=
          (hχ_cd1.contDiffOn.mul
            ((huLim.contDiffOn.of_le (by norm_num)).mono inter_subset_right)).add
            ((contDiffOn_const.sub hχ_cd1.contDiffOn).mul
              (((hhn_harm_on n hnR).contDiffOn.of_le (by norm_num)).mono inter_subset_left))
        obtain ⟨M, hM⟩ := hA_comp.exists_bound_of_continuousOn
          ((hbl_UA.continuousOn_fderiv_of_isOpen hUAo le_rfl).mono hA_UA)
        calc ∫⁻ z in A_δ,
              ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
              ∂volume
            ≤ ∫⁻ _ in A_δ, ENNReal.ofReal (max M 0 ^ 2) ∂volume := by
              refine setLIntegral_mono_ae' hA_comp.measurableSet
                (Eventually.of_forall fun z hz ↦ ?_)
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
                ((hM z hz).trans (le_max_left _ _)) 2)
          _ = ENNReal.ofReal (max M 0 ^ 2) * volume A_δ := by
              rw [lintegral_const, Measure.restrict_apply_univ]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_comp.measure_lt_top
      have hEv_fin : msDirichletEnergy B g v_orig J_orig < ⊤ := by
        have hmul_fin : ENNReal.ofReal (r n)⁻¹ * msDirichletEnergy B g v_orig J_orig < ⊤ := by
          rw [hscale_v]
          have htail_lt : dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n)
              ((B_n \ ball (0 : ℂ) r₂) \ K_n n) + μH[1] (K_n n \ ball (0 : ℂ) r₂) < ⊤ := by
            have hle_tot : dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n)
                  ((B_n \ ball (0 : ℂ) r₂) \ K_n n) + μH[1] (K_n n \ ball (0 : ℂ) r₂) ≤
                dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n) (B_n \ K_n n) +
                  μH[1] (K_n n) :=
              add_le_add (dirichletEnergyOn_mono_set (sdiff_subset_sdiff_left sdiff_subset))
                (measure_mono sdiff_subset)
            exact lt_of_le_of_lt hle_tot (hscale_u ▸ hEu_fin)
          refine lt_of_le_of_lt (add_le_add hDw_le hHJn_le) ?_
          have hv_lt := hvJ.mumfordShahEnergy_lt_top isOpen_ball isBounded_ball (B := ball 0 r₁)
          rw [mumfordShahEnergy_def] at hv_lt
          exact ENNReal.add_lt_top.2
            ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt le_self_add hv_lt, hA_fin⟩,
              lt_of_le_of_lt le_self_add htail_lt⟩,
              ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt le_add_self hv_lt,
                lt_of_le_of_lt le_add_self htail_lt⟩, ENNReal.ofReal_lt_top⟩⟩
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 (hr_pos n))).ne'] at hmul_fin
        exact lt_irrefl ⊤ hmul_fin
      have hmin_le : ENNReal.ofReal (r n)⁻¹ * msDirichletEnergy B g u K ≤
          ENNReal.ofReal (r n)⁻¹ * msDirichletEnergy B g v_orig J_orig :=
        mul_le_mul_right (hmin.energy_le (isMSDirichletAdmissible_iff.2
          ⟨hJ_orig_cl, hJ_orig_sub, hv_orig_wkp, hEv_fin⟩)) _
      rw [hscale_u, hscale_v] at hmin_le
      -- Lower-bound LHS via `C'` and `K_n ∩ ball 0 r₁`, then cancel the finite exterior tail.
      have hD_split_u : (∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) +
            dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n)
              ((B_n \ ball (0 : ℂ) r₂) \ K_n n) ≤
          dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n) (B_n \ K_n n) := by
        have hC'_sub : C' ⊆ ball (0 : ℂ) R \ K_n n := fun z hz ↦
          ⟨ball_subset_ball (by linarith) (hC'sub hz).1, disjoint_left.1 hn_C' hz⟩
        have hD_hn : TauCeti.HasWeakFDerivOn volume
            ⟨ball (0 : ℂ) R \ K_n n, isOpen_ball.sdiff hKn_cl⟩
            (h_n n) (fderiv ℝ (h_n n)) :=
          ((hhn_harm_on n hnR).contDiffOn.of_le (by norm_num)).hasWeakFDerivOn_fderiv
        have hDun_hn : Dun =ᵐ[volume.restrict (ball (0 : ℂ) R \ K_n n)] fderiv ℝ (h_n n) := by
          have hle : (⟨ball (0 : ℂ) R \ K_n n, isOpen_ball.sdiff hKn_cl⟩ : Opens ℂ) ≤
              Opens.interior (K_n n)ᶜ := fun z hz ↦ by
            change z ∈ (Opens.interior (K_n n)ᶜ : Set ℂ); rw [hKn_int]; exact hz.2
          exact ((hDun.mono hle).congr_ae hun_ae_hn).ae_eq hD_hn
        have hC'_eq : ∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume =
            ∫⁻ z in C', ENNReal.ofReal (‖Dun z‖ ^ 2) ∂volume :=
          lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hC'_sub hDun_hn.symm).mono
            fun z hz ↦ by dsimp only; rw [hz])
        have hdisj : Disjoint C' ((B_n \ ball (0 : ℂ) r₂) \ K_n n) := disjoint_left.2 fun z hzC
          hzout ↦ hzout.1.2 (ball_subset_ball (by linarith) (hC'sub hzC).1)
        have hsub1 : (B_n \ ball (0 : ℂ) r₂) \ K_n n ⊆ (Opens.interior (K_n n)ᶜ : Set ℂ) := by
          rw [hKn_int]; exact fun _ h ↦ h.2
        have hsub2 : B_n \ K_n n ⊆ (Opens.interior (K_n n)ᶜ : Set ℂ) := by
          rw [hKn_int]; exact fun _ h ↦ h.2
        have hS_meas : MeasurableSet ((B_n \ ball (0 : ℂ) r₂) \ K_n n) :=
          (hBn_open.measurableSet.diff isOpen_ball.measurableSet).diff hKn_cl.measurableSet
        rw [hC'_eq, dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDun hsub1,
          dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDun hsub2,
          ← lintegral_union hS_meas hdisj]
        refine lintegral_mono_set ?_
        rintro z (hzC | ⟨⟨hzB, _⟩, hzK⟩)
        · exact ⟨hR_sub_Bn (hC'_sub hzC).1, (hC'_sub hzC).2⟩
        · exact ⟨hzB, hzK⟩
      have hH_split_u : ENNReal.ofReal r₁ + μH[1] (K_n n \ ball (0 : ℂ) r₂) ≤ μH[1] (K_n n) := by
        have hdisj : Disjoint (K_n n ∩ ball (0 : ℂ) r₁) (K_n n \ ball (0 : ℂ) r₂) :=
          disjoint_left.2 fun _ h1 h2 ↦ h2.2 (ball_subset_ball (by linarith) h1.2)
        calc ENNReal.ofReal r₁ + μH[1] (K_n n \ ball (0 : ℂ) r₂)
            ≤ μH[1] (K_n n ∩ ball (0 : ℂ) r₁) + μH[1] (K_n n \ ball (0 : ℂ) r₂) :=
              add_le_add hn_len le_rfl
          _ = μH[1] ((K_n n ∩ ball (0 : ℂ) r₁) ∪ (K_n n \ ball (0 : ℂ) r₂)) :=
              (measure_union hdisj (hKn_cl.measurableSet.diff isOpen_ball.measurableSet)).symm
          _ ≤ μH[1] (K_n n) := measure_mono (union_subset inter_subset_left sdiff_subset)
      set T_n : ℝ≥0∞ :=
        dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n) ((B_n \ ball (0 : ℂ) r₂) \ K_n n) +
          μH[1] (K_n n \ ball (0 : ℂ) r₂)
      have hTn_ne_top : T_n ≠ ⊤ := by
        have hle_tot : T_n ≤
            dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n) (B_n \ K_n n) + μH[1] (K_n n) :=
          add_le_add (dirichletEnergyOn_mono_set (sdiff_subset_sdiff_left sdiff_subset))
            (measure_mono sdiff_subset)
        exact (lt_of_le_of_lt hle_tot (hscale_u ▸ hEu_fin)).ne
      have hcomb :
          ((∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) + ENNReal.ofReal r₁) +
              T_n ≤
            (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
              (∫⁻ z in A_δ,
                ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
                ∂volume) +
              ENNReal.ofReal (10 * δ)) + T_n := by
        calc ((∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) + ENNReal.ofReal r₁) +
                T_n
            = ((∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) +
                dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n)
                  ((B_n \ ball (0 : ℂ) r₂) \ K_n n)) +
                (ENNReal.ofReal r₁ + μH[1] (K_n n \ ball (0 : ℂ) r₂)) := by dsimp [T_n]; ac_rfl
          _ ≤ dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n) (B_n \ K_n n) + μH[1] (K_n n) :=
              add_le_add hD_split_u hH_split_u
          _ ≤ dirichletEnergyOn (Opens.interior J_nᶜ) w_n (B_n \ J_n) + μH[1] J_n := hmin_le
          _ ≤ (dirichletEnergyOn (Opens.interior Jᶜ) v (ball (0 : ℂ) r₁ \ J) +
                (∫⁻ z in A_δ,
                  ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
                  ∂volume) +
                dirichletEnergyOn (Opens.interior (K_n n)ᶜ) (u_n n)
                  ((B_n \ ball (0 : ℂ) r₂) \ K_n n)) +
                (μH[1] (J ∩ ball (0 : ℂ) r₁) + μH[1] (K_n n \ ball (0 : ℂ) r₂) +
                  ENNReal.ofReal (10 * δ)) := add_le_add hDw_le hHJn_le
          _ = (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
                (∫⁻ z in A_δ,
                  ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
                  ∂volume) +
                ENNReal.ofReal (10 * δ)) + T_n := by
              rw [mumfordShahEnergy_def]; dsimp [T_n]; ac_rfl
      exact ENNReal.le_of_add_le_add_right hTn_ne_top hcomb
    -- Step 3b(ii): Pass to `n → ∞` using uniform `C¹` convergence on `C'` and `A_δ`.
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.2 hε)
    have hC'_conv := hconv C' hC'c (hC'sub.trans fun _ h ↦ h.2)
    have hA_conv := hconv A_δ hA_comp hA_sub_slit
    have hA_harm_ev : ∀ᶠ n in atTop, HarmonicOnNhd (h_n n) A_δ := by
      filter_upwards [hev_R, hev_ann] with n hnR hn_ann
      refine (hhn_harm_on n hnR).mono fun z ⟨⟨h1, h2⟩, h3⟩ ↦ ?_
      refine ⟨closedBall_subset_ball (by linarith : r₂ < R) h1, fun hk ↦ ?_⟩
      exact h3 (hn_ann ⟨hk, h1, fun hb ↦ h2 (ball_subset_ball (by linarith) hb)⟩)
    have hblend_conv := tendstoUniformlyOn_fderiv_blend hχ_cd1 hχ_bd hA_comp huLim hA_sub_slit
      hA_harm_ev hA_conv.1 hA_conv.2
    have hC'_cont : ContinuousOn (fderiv ℝ uLim) C' :=
      ((huLim.contDiffOn.of_le (by norm_num)).continuousOn_fderiv_of_isOpen
        isClosed_cracktipSet.isOpen_compl le_rfl).mono (hC'sub.trans fun _ h ↦ h.2)
    have hA_cont : ContinuousOn (fderiv ℝ uLim) A_δ :=
      ((huLim.contDiffOn.of_le (by norm_num)).continuousOn_fderiv_of_isOpen
        isClosed_cracktipSet.isOpen_compl le_rfl).mono hA_sub_slit
    have hev_C'_int := eventually_lintegral_norm_sq_le_add_of_tendstoUniformlyOn
      hC'c hC'_cont hC'_conv.2 hε2
    have hev_A_int := eventually_lintegral_norm_sq_le_add_of_tendstoUniformlyOn
      hA_comp hA_cont hblend_conv hε2
    obtain ⟨n, hn_step, hn_C'_int, hn_A_int⟩ :=
      (hstep_n.and (hev_C'_int.and hev_A_int)).exists
    have hA_le_ann : ∫⁻ z in A_δ, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
        ∫⁻ z in (ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) \ cracktipSet,
          ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume := by
      have hvol_sph : volume (sphere (0 : ℂ) r₂) = 0 :=
        volume_eq_zero_of_hausdorffMeasure_one_ne_top
          (by rw [hausdorffMeasure_one_sphere]; exact ENNReal.ofReal_ne_top)
      have hae_sub : (A_δ : Set ℂ) ≤ᵐ[volume]
          (ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) \ cracktipSet := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hvol_sph] with z hzs hzA
        have hlt : z ∈ ball (0 : ℂ) r₂ := by
          have hnorm : ‖z‖ ≤ r₂ := by simpa [mem_closedBall, dist_zero_right] using hzA.1.1
          rcases lt_or_eq_of_le hnorm with hlt | heq
          · simpa [mem_ball, dist_zero_right] using hlt
          · exact (hzs (by simpa [mem_sphere, dist_zero_right] using heq)).elim
        exact ⟨⟨hlt, hzA.1.2⟩, hA_sub_slit hzA⟩
      exact lintegral_mono' (Measure.restrict_mono_ae hae_sub) le_rfl
    rw [hausdorffMeasure_cracktipSet_inter_ball]
    have hε_eq : ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) = (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]
    calc (∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) + ENNReal.ofReal r₁
        ≤ ((∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) +
            ENNReal.ofReal ((ε : ℝ) / 2)) + ENNReal.ofReal r₁ := add_le_add hn_C'_int.2 le_rfl
      _ = ((∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ (h_n n) z‖ ^ 2) ∂volume) + ENNReal.ofReal r₁) +
            ENNReal.ofReal ((ε : ℝ) / 2) := by ac_rfl
      _ ≤ (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
            (∫⁻ z in A_δ,
              ENNReal.ofReal (‖fderiv ℝ (fun w ↦ χ w * uLim w + (1 - χ w) * h_n n w) z‖ ^ 2)
              ∂volume) +
            ENNReal.ofReal (10 * δ)) + ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add hn_step le_rfl
      _ ≤ (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
            ((∫⁻ z in A_δ, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
              ENNReal.ofReal ((ε : ℝ) / 2)) +
            ENNReal.ofReal (10 * δ)) + ENNReal.ofReal ((ε : ℝ) / 2) :=
          add_le_add (add_le_add (add_le_add le_rfl hn_A_int.1) le_rfl) le_rfl
      _ ≤ (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
            (∫⁻ z in (ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) \ cracktipSet,
              ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
            ENNReal.ofReal (10 * δ)) +
            (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by
          have hre : (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
              ((∫⁻ z in A_δ, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
                ENNReal.ofReal ((ε : ℝ) / 2)) +
              ENNReal.ofReal (10 * δ)) + ENNReal.ofReal ((ε : ℝ) / 2) =
              (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
                (∫⁻ z in A_δ, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
                ENNReal.ofReal (10 * δ)) +
                (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by ac_rfl
          rw [hre]
          exact add_le_add (add_le_add (add_le_add le_rfl hA_le_ann) le_rfl) le_rfl
      _ = (mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
            (∫⁻ z in (ball (0 : ℂ) r₂ \ ball (0 : ℂ) r₁) \ cracktipSet,
              ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
            ENNReal.ofReal (10 * δ)) + (ε : ℝ≥0∞) := by rw [hε_eq]
  -- Step 3c: Send `δ → 0⁺` for every compact `C' ⊆ ball 0 r₁ \ cracktipSet`.
  have hcomp_lim : ∀ (C' : Set ℂ), IsCompact C' → C' ⊆ ball (0 : ℂ) r₁ \ cracktipSet →
      (∫⁻ z in C', ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume) +
          μH[1] (cracktipSet ∩ ball (0 : ℂ) r₁) ≤
        mumfordShahEnergy v J (ball (0 : ℂ) r₁) := by
    intro C' hC'c hC'sub
    let F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2)
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp (((measurable_fderiv ℝ uLim).norm).pow_const 2)
    let μ_D : Measure ℂ := volume.withDensity F
    let S : ℕ → Set ℂ := fun k ↦
      (ball (0 : ℂ) (r₁ + 1 / ((k : ℝ) + 5)) \ ball (0 : ℂ) r₁) \ cracktipSet
    have hS_meas_set : ∀ k, MeasurableSet (S k) := fun k ↦
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet).diff
        isClosed_cracktipSet.measurableSet
    have hS_meas : ∀ k, NullMeasurableSet (S k) μ_D := fun k ↦ (hS_meas_set k).nullMeasurableSet
    have hS_anti : Antitone S := fun k₁ k₂ hle z ⟨⟨hb, hnot⟩, hcr⟩ ↦
      ⟨⟨ball_subset_ball (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.2 hle) le_rfl))) hb, hnot⟩, hcr⟩
    have hS0_ne_top : μ_D (S 0) ≠ ⊤ := by
      have hsub0 : S 0 ⊆ ball (0 : ℂ) (r₁ + 1) \ cracktipSet := fun z ⟨⟨hb, _⟩, hcr⟩ ↦
        ⟨ball_subset_ball (by norm_num) hb, hcr⟩
      have hle : μ_D (S 0) ≤ ENNReal.ofReal (2 * Real.pi * (r₁ + 1)) := by
        calc μ_D (S 0)
            ≤ μ_D (ball (0 : ℂ) (r₁ + 1) \ cracktipSet) := measure_mono hsub0
          _ = ∫⁻ z in ball (0 : ℂ) (r₁ + 1) \ cracktipSet, F z ∂volume :=
              withDensity_apply _ (isOpen_ball.sdiff isClosed_cracktipSet).measurableSet
          _ ≤ ENNReal.ofReal (2 * Real.pi * (r₁ + 1)) := hen (r₁ + 1) (by linarith)
      exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
    have hInter_zero : μ_D (⋂ k, S k) = 0 := by
      have hsub_sph : (⋂ k, S k) ⊆ sphere (0 : ℂ) r₁ := fun z hz ↦ by
        rw [mem_sphere, dist_zero_right]
        have hge : r₁ ≤ ‖z‖ := by
          have hz0 := (mem_iInter.1 hz 0).1.2
          simpa [mem_ball, dist_zero_right, not_lt] using hz0
        have hle : ‖z‖ ≤ r₁ := le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          have hzk := (mem_iInter.1 hz k).1.1
          rw [mem_ball, dist_zero_right] at hzk
          have h1 : 1 / ((k : ℝ) + 5) < 1 / ((k : ℝ) + 1) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          linarith
        exact le_antisymm hle hge
      have hvol_sph : volume (sphere (0 : ℂ) r₁) = 0 :=
        volume_eq_zero_of_hausdorffMeasure_one_ne_top
          (by rw [hausdorffMeasure_one_sphere]; exact ENNReal.ofReal_ne_top)
      exact measure_mono_null hsub_sph (withDensity_absolutelyContinuous volume F hvol_sph)
    have hS_lim : Tendsto (fun k ↦ μ_D (S k)) atTop (𝓝 0) := by
      rw [← hInter_zero]
      exact tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, hS0_ne_top⟩
    have h10_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (10 * (1 / ((k : ℝ) + 5)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 10 * (1 / ((k : ℝ) + 5))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 5)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.const_mul 10
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.tendsto 0 |>.comp h0
    have hrhs_lim : Tendsto
        (fun k : ℕ ↦ mumfordShahEnergy v J (ball (0 : ℂ) r₁) +
          μ_D (S k) + ENNReal.ofReal (10 * (1 / ((k : ℝ) + 5))))
        atTop (𝓝 (mumfordShahEnergy v J (ball (0 : ℂ) r₁))) := by
      simpa using ((tendsto_const_nhds.add hS_lim).add h10_lim)
    refine ge_of_tendsto' hrhs_lim fun k ↦ ?_
    have hδ0 : (0 : ℝ) < 1 / ((k : ℝ) + 5) := by positivity
    have hδ4 : (1 : ℝ) / ((k : ℝ) + 5) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hμ_eq : μ_D (S k) = ∫⁻ z in S k, F z ∂volume :=
      withDensity_apply _ (hS_meas_set k)
    rw [hμ_eq]
    exact hcomp_delta C' hC'c hC'sub (1 / ((k : ℝ) + 5)) hδ0 hδ4
  -- Step 3d: Exhaust `ball 0 r₁ \ cracktipSet` by compact subsets.
  let Cm : ℕ → Set ℂ := fun m ↦ closedBall (0 : ℂ) r₁ ∩
    {z | 1 / ((m : ℝ) + 1) ≤ r₁ - ‖z‖ ∧ 1 / ((m : ℝ) + 1) ≤ Metric.infDist z cracktipSet}
  have hCm_comp : ∀ m, IsCompact (Cm m) := fun m ↦
    (isCompact_closedBall (0 : ℂ) r₁).inter_right <|
      (isClosed_le continuous_const (continuous_const.sub continuous_norm)).inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt cracktipSet))
  have hCm_sub : ∀ m, Cm m ⊆ ball (0 : ℂ) r₁ \ cracktipSet := fun m z hz ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact ⟨by rw [mem_ball, dist_zero_right]; linarith [hz.2.1],
      fun hzk ↦ by linarith [hz.2.2, Metric.infDist_zero_of_mem hzk]⟩
  have hCm_mono : Monotone Cm := fun m₁ m₂ hle z hz ↦
    have h1 : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    ⟨hz.1, h1.trans hz.2.1, h1.trans hz.2.2⟩
  have hCm_union : ⋃ m, Cm m = ball (0 : ℂ) r₁ \ cracktipSet := by
    refine subset_antisymm (iUnion_subset hCm_sub) fun z hz ↦ ?_
    have hzR : ‖z‖ < r₁ := by simpa [mem_ball, dist_zero_right] using hz.1
    have hinf_pos : 0 < Metric.infDist z cracktipSet :=
      (isClosed_cracktipSet.notMem_iff_infDist_pos ⟨0, zero_mem_cracktipSet⟩).1 hz.2
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hzR) hinf_pos)
    exact mem_iUnion.2 ⟨m, by rw [mem_closedBall, dist_zero_right]; exact hzR.le,
      hm.le.trans (min_le_left _ _), hm.le.trans (min_le_right _ _)⟩
  let F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (((measurable_fderiv ℝ uLim).norm).pow_const 2)
  have hD_sup :
      dirichletEnergyOn (Opens.interior cracktipSetᶜ) uLim (ball (0 : ℂ) r₁ \ cracktipSet) =
      ⨆ m, ∫⁻ z in Cm m, F z ∂volume := by
    rw [dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn huLim_cd1
      (by rw [hcr_int]; exact fun _ h ↦ h.2), ← hCm_union,
      ← lintegral_indicator (MeasurableSet.iUnion fun m ↦ (hCm_comp m).measurableSet)]
    have hind_eq : (⋃ m, Cm m).indicator F = fun z ↦ ⨆ m, (Cm m).indicator F z := by
      funext z
      by_cases hz : z ∈ ⋃ m, Cm m
      · obtain ⟨m₀, hm₀⟩ := mem_iUnion.1 hz
        rw [Set.indicator_of_mem hz]
        exact le_antisymm (le_iSup_of_le m₀ (by rw [Set.indicator_of_mem hm₀]))
          (iSup_le fun m ↦ Set.indicator_le_self _ _ z)
      · rw [Set.indicator_of_notMem hz]
        exact le_antisymm zero_le (iSup_le fun m ↦ by
          rw [Set.indicator_of_notMem fun hm ↦ hz (mem_iUnion.2 ⟨m, hm⟩)])
    rw [hind_eq, lintegral_iSup (fun m ↦ hF_meas.indicator (hCm_comp m).measurableSet)
      (fun m₁ m₂ hle z ↦ Set.indicator_le_indicator_of_subset (hCm_mono hle) (fun _ ↦ zero_le) z)]
    exact iSup_congr fun m ↦ lintegral_indicator (hCm_comp m).measurableSet _
  rw [mumfordShahEnergy_def, hD_sup, ENNReal.iSup_add]
  exact iSup_le fun m ↦ hcomp_lim (Cm m) (hCm_comp m) (hCm_sub m)

end PaperLib.MumfordShah
