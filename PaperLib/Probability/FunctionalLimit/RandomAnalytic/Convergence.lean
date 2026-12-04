/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Montel.Precompact

/-!
# Random Holomorphic Functions on Open Disks: Polish Structure, Montel Tightness, and Hurwitz

This module develops general probability infrastructure for random holomorphic functions on open
complex disks `PaperLib.ProbabilityTheory.openDisk r`, modeled on TauCeti's canonical carrier
`TauCeti.holomorphicFunctions (PaperLib.ProbabilityTheory.openDisk r)` with the compact-open
topology and its Borel σ-algebra:

1. **Open disks and Polish space structure**: `PaperLib.ProbabilityTheory.openDisk` and the
   `PolishSpace` instance on `TauCeti.holomorphicFunctions U` for every open subset
   `U : TopologicalSpace.Opens ℂ`, obtained from the closedness of
   `TauCeti.holomorphicFunctions U` in `C(U, ℂ)`.
2. **Closed-subdisk supremum norms and Montel tightness**:
   `PaperLib.ProbabilityTheory.supNormClosedBall`, continuity of `supNormClosedBall`, Montel
   compactness of exhaustion-bounded sets
   (`PaperLib.ProbabilityTheory.isCompact_setOf_forall_supNormClosedBall_le`), and tail-tightness
   and moment-bound criteria
   (`PaperLib.ProbabilityTheory.isTightMeasureSet_holomorphic_of_forall_supNorm_tight`,
   `PaperLib.ProbabilityTheory.isTightMeasureSet_holomorphic_of_moment_bound`) for
   `MeasureTheory.IsTightMeasureSet`.
3. **Taylor coefficients and finite-dimensional convergence**:
   `PaperLib.ProbabilityTheory.taylorCoeff`, Cauchy estimates, continuity of `taylorCoeff` and
   `PaperLib.ProbabilityTheory.taylorPartialSum`, locally uniform convergence of Taylor partial
   sums, uniqueness of Borel probability laws from finite-dimensional Taylor marginals
   (`PaperLib.MeasureTheory.ProbabilityMeasure.ext_of_map_taylorCoeff`), Prokhorov–Taylor
   convergence in distribution via
   `PaperLib.ProbabilityTheory.tendstoInDistribution_holomorphic_of_isTight_of_tendsto_taylorCoeff`
   and almost-sure power-series convergence from tight Taylor marginals
   (`PaperLib.ProbabilityTheory.ae_summable_taylorCoeff_of_isTight_of_tendsto`).
4. **Hurwitz / Shirai zero-stability theorems**: Portmanteau zero-free stability on closed subdisks
   (`PaperLib.ProbabilityTheory.tendsto_measureReal_exists_zero_closedBall`), the open-disk
   zero-count functional `PaperLib.ProbabilityTheory.zeroCountBall` with continuity away from
   boundary zeros and global Borel measurability, and convergence in distribution of zero counts
   (`PaperLib.ProbabilityTheory.tendstoInDistribution_zeroCountBall`).
5. **Sharpness counterexample**: a boundary-zero counterexample showing that non-vanishing on the
   boundary circle cannot be dropped
   (`PaperLib.ProbabilityTheory.exists_boundary_zero_not_tendstoInDistribution_zeroCountBall`).

## Main declarations

* `PaperLib.ProbabilityTheory.openDisk`, `PaperLib.ProbabilityTheory.openDisk_def`,
  `PaperLib.ProbabilityTheory.coe_openDisk`, `PaperLib.ProbabilityTheory.mem_openDisk`,
  `PaperLib.ProbabilityTheory.instPolishSpaceHolomorphicFunctions`
* `PaperLib.ProbabilityTheory.supNormClosedBall`,
  `PaperLib.ProbabilityTheory.supNormClosedBall_def`,
  `PaperLib.ProbabilityTheory.continuous_supNormClosedBall`,
  `PaperLib.ProbabilityTheory.isCompact_setOf_forall_supNormClosedBall_le`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_holomorphic_of_forall_supNorm_tight`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_holomorphic_of_moment_bound`
* `PaperLib.ProbabilityTheory.taylorCoeff`, `PaperLib.ProbabilityTheory.continuous_taylorCoeff`,
  `PaperLib.ProbabilityTheory.taylorPartialSum`,
  `PaperLib.ProbabilityTheory.tendsto_taylorPartialSum`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.ext_of_map_taylorCoeff`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_holomorphic_of_isTight_of_tendsto_taylorCoeff`,
  `PaperLib.ProbabilityTheory.ae_summable_taylorCoeff_of_isTight_of_tendsto`
* `PaperLib.ProbabilityTheory.tendsto_measureReal_exists_zero_closedBall`,
  `PaperLib.ProbabilityTheory.zeroCountBall`,
  `PaperLib.ProbabilityTheory.continuousAt_zeroCountBall`,
  `PaperLib.ProbabilityTheory.measurable_zeroCountBall`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_zeroCountBall`
* `PaperLib.ProbabilityTheory.exists_boundary_zero_not_tendstoInDistribution_zeroCountBall`

## References

* J. B. Hough, M. Krishnapur, Y. Peres, and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS, 2009, DOI `10.1090/ulect/051`.
* P. Billingsley, *Convergence of Probability Measures*, Wiley, 1999,
  DOI `10.1002/9780470316962`.
* O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* M. Sodin and B. Tsirelson, *Random complex zeroes, I. Asymptotic normality*, Israel J. Math. 144
  (2004), 125–149, DOI `10.1007/bf02984409`.
* Y. Peres and B. Virág, *Zeros of the i.i.d. Gaussian power series: a conformally invariant
  determinantal process*, Acta Math. 194 (2005), 1–35, DOI `10.1007/bf02392515`.
* M. Krishnapur, *From random matrices to random analytic functions*, Ann. Probab. 37 (2009),
  314–346, DOI `10.1214/08-aop404`.
-/

public section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Open disks and Polish space structure -/

section OpenDiskPolish

/-- The open disk of radius `r` centered at `0` in `ℂ`. -/
@[expose] noncomputable def openDisk (r : ℝ) : Opens ℂ :=
  ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.openDisk`. -/
theorem openDisk_def (r : ℝ) :
    openDisk r = ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ :=
  rfl

@[simp, grind =]
theorem coe_openDisk (r : ℝ) : (openDisk r : Set ℂ) = Metric.ball (0 : ℂ) r :=
  rfl

@[simp, grind =]
theorem mem_openDisk {r : ℝ} {z : ℂ} : z ∈ openDisk r ↔ ‖z‖ < r := by
  simp [openDisk, Metric.mem_ball, dist_zero_right]

/-- `TauCeti.holomorphicFunctions U` with the compact-open topology is a Polish space for every
open subset `U ⊆ ℂ`. -/
scoped instance instPolishSpaceHolomorphicFunctions (U : Opens ℂ) :
    PolishSpace (TauCeti.holomorphicFunctions U) := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : CompleteSpace C(U, ℂ) := inferInstance
  have : MetrizableSpace C(U, ℂ) := inferInstance
  have : SecondCountableTopology C(U, ℂ) := inferInstance
  let := UniformSpace.metricSpace C(U, ℂ)
  have : PolishSpace C(U, ℂ) := inferInstance
  exact (TauCeti.isClosed_holomorphicFunctions U).polishSpace

end OpenDiskPolish

/-! ### 2. Closed-subdisk supremum norms and Montel tightness -/

section SupNormMontel

variable {r : ℝ}

/-- The supremum norm of `TauCeti.HolomorphicFunctions.extend f` on the closed disk of radius `s`
centered at `0`. Intended for `0 ≤ s < r`. -/
noncomputable def supNormClosedBall (s : ℝ)
    (f : TauCeti.holomorphicFunctions (openDisk r)) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) '' Metric.closedBall 0 s)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.supNormClosedBall`. -/
theorem supNormClosedBall_def (s : ℝ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    supNormClosedBall s f = sSup
      ((fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) '' Metric.closedBall 0 s) := by
  rfl

theorem supNormClosedBall_nonneg (s : ℝ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    0 ≤ supNormClosedBall s f :=
  Real.sSup_nonneg <| by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _

@[simp]
theorem supNormClosedBall_zero_fun (s : ℝ) :
    supNormClosedBall s (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 := by
  unfold supNormClosedBall
  have hsub : ((fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend
      (0 : TauCeti.holomorphicFunctions (openDisk r)) z‖) '' Metric.closedBall 0 s) ⊆ {0} := by
    rintro _ ⟨z, -, rfl⟩
    by_cases hz : z ∈ openDisk r
    · simp [HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
    · simp [HolomorphicFunctions.extend_apply_of_not_mem _ hz]
  exact le_antisymm (Real.sSup_le (fun x hx ↦ (hsub hx).le) le_rfl) (supNormClosedBall_nonneg s 0)

theorem bddAbove_norm_extend_image_closedBall {s : ℝ} (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) : BddAbove
      ((fun z : ℂ ↦ ‖TauCeti.HolomorphicFunctions.extend f z‖) '' Metric.closedBall 0 s) :=
  ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
    ((HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
      (Metric.closedBall_subset_ball hsr)).norm).bddAbove

theorem norm_extend_le_supNormClosedBall {s : ℝ} (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) {z : ℂ} (hz : z ∈ Metric.closedBall 0 s) :
    ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ supNormClosedBall s f :=
  le_csSup (bddAbove_norm_extend_image_closedBall hsr f) (mem_image_of_mem _ hz)

theorem supNormClosedBall_le_iff {s M : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    supNormClosedBall s f ≤ M ↔
      ∀ z ∈ Metric.closedBall 0 s, ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ M := by
  have hne : ((fun z : ℂ ↦ ‖HolomorphicFunctions.extend f z‖) ''
      Metric.closedBall (0 : ℂ) s).Nonempty :=
    ⟨‖HolomorphicFunctions.extend f 0‖, mem_image_of_mem _ (Metric.mem_closedBall_self hs0)⟩
  rw [supNormClosedBall, csSup_le_iff (bddAbove_norm_extend_image_closedBall hsr f) hne]
  simp

theorem supNormClosedBall_add_le {s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
    (f g : TauCeti.holomorphicFunctions (openDisk r)) :
    supNormClosedBall s (f + g) ≤ supNormClosedBall s f + supNormClosedBall s g := by
  rw [supNormClosedBall_le_iff hs0 hsr]
  intro z hz
  have hz_mem : z ∈ openDisk r := Metric.closedBall_subset_ball hsr hz
  have hext : HolomorphicFunctions.extend (f + g) z =
      HolomorphicFunctions.extend f z + HolomorphicFunctions.extend g z := by
    simp [HolomorphicFunctions.extend_apply _ ⟨z, hz_mem⟩]
  rw [hext]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_extend_le_supNormClosedBall hsr f hz) (norm_extend_le_supNormClosedBall hsr g hz))

theorem supNormClosedBall_neg (s : ℝ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    supNormClosedBall s (-f) = supNormClosedBall s f := by
  unfold supNormClosedBall
  congr 1; ext y
  simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩ <;>
  · by_cases hzr : z ∈ openDisk r
    · simp [HolomorphicFunctions.extend_apply _ ⟨z, hzr⟩]
    · simp [HolomorphicFunctions.extend_apply_of_not_mem _ hzr]

theorem abs_supNormClosedBall_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
    (f g : TauCeti.holomorphicFunctions (openDisk r)) :
    |supNormClosedBall s f - supNormClosedBall s g| ≤ supNormClosedBall s (f - g) := by
  rw [abs_sub_le_iff]; constructor
  · have h1 := supNormClosedBall_add_le hs0 hsr (f - g) g; rw [sub_add_cancel] at h1; linarith
  · have h2 := supNormClosedBall_add_le hs0 hsr (g - f) f
    rw [sub_add_cancel, ← neg_sub f g, supNormClosedBall_neg] at h2; linarith

/-- For every `s < r`, `PaperLib.ProbabilityTheory.supNormClosedBall s` is continuous on
`TauCeti.holomorphicFunctions (openDisk r)` in the compact-open topology. -/
@[fun_prop]
theorem continuous_supNormClosedBall {s : ℝ} (hsr : s < r) :
    Continuous (supNormClosedBall (r := r) s) := by
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [show supNormClosedBall (r := r) s = fun _ ↦ 0 by
      ext f; simp [supNormClosedBall, Metric.closedBall_eq_empty.mpr hs0]]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hloc : TendstoLocallyUniformlyOn (fun g ↦ HolomorphicFunctions.extend g)
        (HolomorphicFunctions.extend f) (𝓝 f) (openDisk r) :=
      HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn.mp tendsto_id
    have hunif : TendstoUniformlyOn (fun g ↦ HolomorphicFunctions.extend g)
        (HolomorphicFunctions.extend f) (𝓝 f) (Metric.closedBall 0 s) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall 0 s)).mp (hloc.mono (Metric.closedBall_subset_ball hsr))
    refine (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)).mono fun g hg ↦ ?_
    have hle : supNormClosedBall s (g - f) ≤ ε / 2 := by
      rw [supNormClosedBall_le_iff hs0 hsr]
      intro z hz
      have hz_mem : z ∈ openDisk r := Metric.closedBall_subset_ball hsr hz
      have hext : HolomorphicFunctions.extend (g - f) z =
          HolomorphicFunctions.extend g z - HolomorphicFunctions.extend f z := by
        simp [HolomorphicFunctions.extend_apply _ ⟨z, hz_mem⟩]
      rw [hext, ← dist_eq_norm, dist_comm]
      exact (hg z hz).le
    rw [Real.dist_eq]
    exact (abs_supNormClosedBall_sub_le hs0 hsr g f).trans_lt (hle.trans_lt (half_lt_self hε))

/-- For every `s < r`, `PaperLib.ProbabilityTheory.supNormClosedBall s` is Borel measurable on
`TauCeti.holomorphicFunctions (openDisk r)`. -/
@[fun_prop]
theorem measurable_supNormClosedBall {s : ℝ} (hsr : s < r) :
    Measurable (supNormClosedBall (r := r) s) :=
  (continuous_supNormClosedBall hsr).measurable

private lemma exhaustionRadius_mem_Ioo {r : ℝ} (hr : 0 < r) (m : ℕ) :
    r * (m + 1 : ℝ) / (m + 2 : ℝ) ∈ Set.Ioo 0 r := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma tendsto_exhaustionRadius (r : ℝ) :
    Tendsto (fun m : ℕ ↦ r * (m + 1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 r) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun m ↦ by
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div]; ring_nf
  have h2 : Tendsto (fun m : ℕ ↦ r * ((1 : ℝ) - 1 / (m + 2 : ℝ))) atTop
      (𝓝 (r * ((1 : ℝ) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  rw [sub_zero, mul_one] at h2
  refine h2.congr fun m ↦ ?_
  have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hm2]; ring

/-- **Montel compactness criterion on `openDisk r`**: for `r > 0` and any bound sequence
`M : ℕ → ℝ`, the set of holomorphic functions bounded by `M m` on the exhaustion subdisks
`closedBall 0 (r * (m + 1) / (m + 2))` is compact in `TauCeti.holomorphicFunctions (openDisk r)`.
-/
theorem isCompact_setOf_forall_supNormClosedBall_le (hr : 0 < r) (M : ℕ → ℝ) :
    IsCompact
      {f : TauCeti.holomorphicFunctions (openDisk r) |
        ∀ m : ℕ, supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) f ≤ M m} := by
  let S : Set (TauCeti.holomorphicFunctions (openDisk r)) :=
    {f | ∀ m : ℕ, supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) f ≤ M m}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ m : ℕ, {f : TauCeti.holomorphicFunctions (openDisk r) |
        supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) f ≤ M m} by ext f; simp [S]]
    exact isClosed_iInter fun m ↦
      isClosed_le (continuous_supNormClosedBall (exhaustionRadius_mem_Ioo hr m).2) continuous_const
  let f₀ : S → C(openDisk r, ℂ) := fun f ↦ f.1.val
  have hloc : TauCeti.IsLocallyBoundedOn
      (fun f : S ↦ TauCeti.HolomorphicFunctions.extend f.1) (openDisk r) := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K hK_sub hK ↦ ?_
    have hcov : K ⊆ ⋃ m : ℕ, Metric.ball (0 : ℂ) (r * (m + 1 : ℝ) / (m + 2 : ℝ)) := by
      intro z hz
      obtain ⟨m, hm⟩ := ((tendsto_exhaustionRadius r).eventually
        (lt_mem_nhds (mem_openDisk.mp (hK_sub hz)))).exists
      exact mem_iUnion.mpr ⟨m, by simpa [Metric.mem_ball, dist_zero_right] using hm⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun m : ℕ ↦ Metric.ball (0 : ℂ) (r * (m + 1 : ℝ) / (m + 2 : ℝ)))
      (fun _ ↦ Metric.isOpen_ball) hcov
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · exact ⟨0, fun _ _ hz ↦ absurd (by simpa using ht hz) not_false⟩
    · let m₀ : ℕ := t.max' ht_ne
      refine ⟨M m₀, fun f z hz ↦ ?_⟩
      obtain ⟨m, hmt, hzm⟩ := mem_iUnion₂.mp (ht hz)
      have hrad :
          r * (m + 1 : ℝ) / (m + 2 : ℝ) ≤ r * (m₀ + 1 : ℝ) / (m₀ + 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle' : (m : ℝ) ≤ m₀ := by exact_mod_cast t.le_max' m hmt
        nlinarith
      have hz_closed :
          z ∈ Metric.closedBall (0 : ℂ) (r * (m₀ + 1 : ℝ) / (m₀ + 2 : ℝ)) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((by simpa [Metric.mem_ball, dist_zero_right] using hzm : ‖z‖ < _).le).trans hrad
      exact (norm_extend_le_supNormClosedBall (exhaustionRadius_mem_Ioo hr m₀).2 f.1
        hz_closed).trans (f.2 m₀)
  have hcomp_range : IsCompact (closure (Set.range f₀)) :=
    TauCeti.isCompact_closure_range_of_isLocallyBoundedOn (openDisk r).isOpen
      (fun f ↦ TauCeti.HolomorphicFunctions.differentiableOn_extend f.1) hloc
      (fun f ↦ funext fun z ↦ (HolomorphicFunctions.extend_apply f.1 z).symm)
  have hrange_eq : Set.range f₀ = Subtype.val '' S := by
    ext g; simp only [Set.mem_range, Subtype.exists, Set.mem_image, f₀]
    constructor <;> rintro ⟨f, hf1, hf2, h⟩ <;> exact ⟨f, hf1, hf2, h⟩
  have hclosed_img : IsClosed (Subtype.val '' S) :=
    (TauCeti.isClosed_holomorphicFunctions
      (openDisk r)).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hS_closed
  rw [hrange_eq, hclosed_img.closure_eq] at hcomp_range
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_range

/-- **Montel tightness criterion (tail form)**: a family of random holomorphic functions
`F n : Ω n → TauCeti.holomorphicFunctions (openDisk r)` (`r > 0`) whose supremum norms on every
closed subdisk `closedBall 0 s` (`0 < s < r`) are tight in `ℝ` has tight laws in
`TauCeti.holomorphicFunctions (openDisk r)`. -/
theorem isTightMeasureSet_holomorphic_of_forall_supNorm_tight (hr : 0 < r)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    (hF : ∀ n, AEMeasurable (F n) (μ n))
    (htail : ∀ s ∈ Set.Ioo 0 r, ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ n : ℕ, (μ n).real {ω | M < supNormClosedBall s (F n ω)} ≤ ε) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n).map (F n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases le_or_gt (1 : ℝ≥0∞) ε with hε1 | hε1
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hprob : IsProbabilityMeasure ((μ n).map (F n)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hF n) MeasurableSet.univ]; simp⟩
    simpa using hε1
  · have hε_top : ε ≠ ⊤ := hε1.ne_top
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    choose M hM using fun m : ℕ ↦
      htail (r * (m + 1 : ℝ) / (m + 2 : ℝ)) (exhaustionRadius_mem_Ioo hr m)
        (ε.toReal / 2 / 2 ^ m) (by positivity)
    let K : Set (TauCeti.holomorphicFunctions (openDisk r)) :=
      {f | ∀ m : ℕ, supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) f ≤ M m}
    have hK_comp : IsCompact K := isCompact_setOf_forall_supNormClosedBall_le hr M
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Measure.map_apply_of_aemeasurable (hF n) hK_comp.isClosed.measurableSet.compl,
      show F n ⁻¹' Kᶜ =
        ⋃ m : ℕ, {ω | M m < supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) (F n ω)} by
        ext ω; simp [K]]
    calc
      (μ n) (⋃ m : ℕ,
          {ω | M m < supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) (F n ω)})
          ≤ ∑' m : ℕ, (μ n)
              {ω | M m < supNormClosedBall (r * (m + 1 : ℝ) / (m + 2 : ℝ)) (F n ω)} :=
        measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε.toReal / 2 / 2 ^ m) := tsum_le_tsum fun m ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hM m n)
      _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal / 2 / 2 ^ m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_geometric_two' _)).symm
      _ = ε := by rw [tsum_geometric_two', ENNReal.ofReal_toReal hε_top]

/-- **Montel tightness criterion (moment-bound form)**: if for every `s ∈ (0, r)` there exist
`α > 0` and `C : ℝ` such that `supNormClosedBall s (F n ·) ^ α` is uniformly `L¹`-bounded
across all `n`, then `{ (μ n).map (F n) }` is tight in `TauCeti.holomorphicFunctions (openDisk r)`.
-/
theorem isTightMeasureSet_holomorphic_of_moment_bound (hr : 0 < r)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    (hF : ∀ n, AEMeasurable (F n) (μ n))
    (hmom : ∀ s ∈ Set.Ioo 0 r, ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ n : ℕ,
      Integrable (fun ω ↦ (supNormClosedBall s (F n ω)) ^ α) (μ n) ∧
      ∫ ω, (supNormClosedBall s (F n ω)) ^ α ∂(μ n) ≤ C) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n).map (F n)) := by
  refine isTightMeasureSet_holomorphic_of_forall_supNorm_tight hr hF fun s hs ε hε ↦ ?_
  obtain ⟨α, hα, C, hC⟩ := hmom s hs
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let M : ℝ := (C' / ε) ^ α⁻¹
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hC'_pos hε) _
  refine ⟨M, fun n ↦ ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (μ n) fun ω ↦ Real.rpow_nonneg (supNormClosedBall_nonneg s (F n ω)) α)
    (hC n).1 (M ^ α)
  have hMa : M ^ α = C' / ε := by
    dsimp only [M]
    rw [← Real.rpow_mul (div_pos hC'_pos hε).le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hMa_pos : 0 < M ^ α := Real.rpow_pos_of_pos hM_pos α
  calc
    (μ n).real {ω | M < supNormClosedBall s (F n ω)}
        ≤ (μ n).real {ω | M ^ α ≤ (supNormClosedBall s (F n ω)) ^ α} :=
      measureReal_mono (fun _ hω ↦ Real.rpow_le_rpow hM_pos.le (le_of_lt hω) hα.le)
        (measure_ne_top _ _)
    _ ≤ (∫ ω, (supNormClosedBall s (F n ω)) ^ α ∂(μ n)) / (M ^ α) := by
      rwa [le_div_iff₀ hMa_pos, mul_comm]
    _ ≤ C' / (M ^ α) := div_le_div_of_nonneg_right ((hC n).2.trans (le_max_left C 1)) hMa_pos.le
    _ = ε := by rw [hMa, div_div_eq_mul_div, mul_div_cancel_left₀ _ hC'_pos.ne']

end SupNormMontel

/-! ### 3. Taylor coefficients, law uniqueness, and finite-dimensional convergence -/

section TaylorCoefficients

variable {r : ℝ}

/-- The `k`-th Taylor coefficient at `0` of a holomorphic function on `openDisk r`. -/
noncomputable def taylorCoeff (k : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) : ℂ :=
  iteratedDeriv k (TauCeti.HolomorphicFunctions.extend f) 0 / (k.factorial : ℂ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.taylorCoeff`. -/
theorem taylorCoeff_def (k : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k f =
      iteratedDeriv k (TauCeti.HolomorphicFunctions.extend f) 0 / (k.factorial : ℂ) := by
  rfl

@[simp]
theorem taylorCoeff_of (hr : 0 < r) (k : ℕ) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (openDisk r)) :
    taylorCoeff k (TauCeti.HolomorphicFunctions.of (openDisk r) g hg) =
      iteratedDeriv k g 0 / (k.factorial : ℂ) := by
  have heq : TauCeti.HolomorphicFunctions.extend
      (TauCeti.HolomorphicFunctions.of (openDisk r) g hg) =ᶠ[𝓝 0] g := by
    filter_upwards [(openDisk r).isOpen.mem_nhds (by simpa using hr)] with z hz
    simp [HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
  rw [taylorCoeff, heq.iteratedDeriv_eq]

@[simp]
theorem taylorCoeff_zero_fun (k : ℕ) :
    taylorCoeff k (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 := by
  by_cases hr : 0 < r
  · have hzero : (0 : TauCeti.holomorphicFunctions (openDisk r)) =
        TauCeti.HolomorphicFunctions.of (openDisk r) (fun _ ↦ 0) (differentiableOn_const _) := by
      ext z; simp
    rw [hzero, taylorCoeff_of hr]
    simp
  · have hext : HolomorphicFunctions.extend (0 : TauCeti.holomorphicFunctions (openDisk r)) =
        fun _ ↦ 0 := by
      ext z
      have hz : z ∉ openDisk r := fun hmem ↦ by
        have := mem_openDisk.mp hmem
        linarith [norm_nonneg z]
      exact HolomorphicFunctions.extend_apply_of_not_mem _ hz
    simp [taylorCoeff, hext]

theorem taylorCoeff_add (hr : 0 < r) (k : ℕ)
    (f g : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k (f + g) = taylorCoeff k f + taylorCoeff k g := by
  have h0 : (0 : ℂ) ∈ openDisk r := by simpa using hr
  have hext : HolomorphicFunctions.extend (f + g) =ᶠ[𝓝 0]
      HolomorphicFunctions.extend f + HolomorphicFunctions.extend g := by
    filter_upwards [(openDisk r).isOpen.mem_nhds h0] with z hz
    simp [HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
  have hf : ContDiffAt ℂ k (HolomorphicFunctions.extend f) 0 :=
    (HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f 0 h0).contDiffAt
  have hg : ContDiffAt ℂ k (HolomorphicFunctions.extend g) 0 :=
    (HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) g 0 h0).contDiffAt
  simp only [taylorCoeff, hext.iteratedDeriv_eq, iteratedDeriv_add hf hg, add_div]

theorem taylorCoeff_neg (hr : 0 < r) (k : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k (-f) = -taylorCoeff k f := by
  have h0 : taylorCoeff k (f + -f) = taylorCoeff k f + taylorCoeff k (-f) :=
    taylorCoeff_add hr k f (-f)
  rw [add_neg_cancel, taylorCoeff_zero_fun] at h0; exact eq_neg_of_add_eq_zero_right h0.symm

theorem taylorCoeff_sub (hr : 0 < r) (k : ℕ)
    (f g : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorCoeff k (f - g) = taylorCoeff k f - taylorCoeff k g := by
  rw [sub_eq_add_neg, taylorCoeff_add hr, taylorCoeff_neg hr, ← sub_eq_add_neg]

/-- **Cauchy coefficient estimate**: for `0 < s < r`, the `k`-th Taylor coefficient of `f` is
bounded by `supNormClosedBall s f / s ^ k`. -/
theorem norm_taylorCoeff_le_supNormClosedBall_div {s : ℝ} (hs0 : 0 < s) (hsr : s < r) (k : ℕ)
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    ‖taylorCoeff k f‖ ≤ supNormClosedBall s f / s ^ k := by
  have hdiff : DifferentiableOn ℂ (HolomorphicFunctions.extend f) (Metric.closedBall 0 s) :=
    (HolomorphicFunctions.differentiableOn_extend f).mono (Metric.closedBall_subset_ball hsr)
  have hcif := hdiff.circleIntegral_one_div_sub_center_pow_smul hs0 k
  simp only [sub_zero, smul_eq_mul] at hcif
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcoeff : taylorCoeff k f =
      (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, s), (1 / z ^ (k + 1)) * HolomorphicFunctions.extend f z := by
    rw [eq_inv_mul_iff_mul_eq₀ hpi, hcif, taylorCoeff]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]
  rw [hcoeff]
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) s,
      ‖(1 / z ^ (k + 1)) * HolomorphicFunctions.extend f z‖ ≤
        supNormClosedBall s f / s ^ (k + 1) := by
    intro z hz
    have hzn : ‖z‖ = s := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [norm_mul, one_div, norm_inv, norm_pow, hzn, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right
      (norm_extend_le_supNormClosedBall hsr f (Metric.sphere_subset_closedBall hz)) (by positivity)
  have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hs0.le hbound
  simp only [smul_eq_mul] at hle
  refine hle.trans_eq ?_
  rw [pow_succ']
  field_simp [hs0.ne']

/-- For every `k : ℕ`, `PaperLib.ProbabilityTheory.taylorCoeff k` is continuous on
`TauCeti.holomorphicFunctions (openDisk r)`. -/
@[fun_prop]
theorem continuous_taylorCoeff (r : ℝ) (k : ℕ) :
    Continuous (taylorCoeff (r := r) k) := by
  by_cases hr : 0 < r
  · rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hs0 : 0 < r / 2 := half_pos hr
    have hsr : r / 2 < r := half_lt_self hr
    have htend_sub : Tendsto (fun g : TauCeti.holomorphicFunctions (openDisk r) ↦ g - f)
        (𝓝 f) (𝓝 0) := by
      simpa using (continuous_sub_right f).tendsto f
    have hsup : Tendsto (fun g : TauCeti.holomorphicFunctions (openDisk r) ↦
        supNormClosedBall (r / 2) (g - f)) (𝓝 f) (𝓝 0) := by
      have h0 := (continuous_supNormClosedBall hsr).tendsto
        (0 : TauCeti.holomorphicFunctions (openDisk r))
      rw [supNormClosedBall_zero_fun] at h0
      exact h0.comp htend_sub
    have hε' : 0 < ε * (r / 2) ^ k := mul_pos hε (pow_pos hs0 k)
    refine (hsup.eventually (gt_mem_nhds hε')).mono fun g hg ↦ ?_
    rw [Complex.dist_eq, ← taylorCoeff_sub hr]
    refine (norm_taylorCoeff_le_supNormClosedBall_div hs0 hsr k (g - f)).trans_lt ?_
    rwa [div_lt_iff₀ (pow_pos hs0 k)]
  · have hconst : taylorCoeff (r := r) k = fun _ ↦ 0 := by
      ext f
      have hext : HolomorphicFunctions.extend f = fun _ ↦ 0 := by
        ext z
        have hz : z ∉ openDisk r := fun hmem ↦ by
          have := mem_openDisk.mp hmem
          linarith [norm_nonneg z]
        exact HolomorphicFunctions.extend_apply_of_not_mem _ hz
      simp [taylorCoeff, hext]
    rw [hconst]
    exact continuous_const

/-- For every `k : ℕ`, `PaperLib.ProbabilityTheory.taylorCoeff k` is Borel measurable on
`TauCeti.holomorphicFunctions (openDisk r)`. -/
@[fun_prop]
theorem measurable_taylorCoeff (r : ℝ) (k : ℕ) :
    Measurable (taylorCoeff (r := r) k) :=
  (continuous_taylorCoeff r k).measurable

private noncomputable def polyFin (r : ℝ) (N : ℕ) (c : Fin N → ℂ) :
    TauCeti.holomorphicFunctions (openDisk r) :=
  TauCeti.HolomorphicFunctions.of (openDisk r)
    (fun z ↦ ∑ k : Fin N, c k * z ^ (k : ℕ))
    (Differentiable.differentiableOn <| by fun_prop)

private lemma continuous_polyFin (r : ℝ) (N : ℕ) : Continuous (polyFin r N) := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hterm (k : Fin N) :
      Continuous fun p : (Fin N → ℂ) × openDisk r ↦ p.1 k * (p.2 : ℂ) ^ (k : ℕ) :=
    ((continuous_apply k).comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).pow (k : ℕ))
  have hcont : Continuous fun p : (Fin N → ℂ) × openDisk r ↦
      ∑ k : Fin N, p.1 k * (p.2 : ℂ) ^ (k : ℕ) := by fun_prop
  convert hcont using 1
  ext ⟨c, z⟩
  simp

/-- The `N`-th Taylor partial sum polynomial of `f : TauCeti.holomorphicFunctions (openDisk r)`. -/
noncomputable def taylorPartialSum (N : ℕ)
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    TauCeti.holomorphicFunctions (openDisk r) :=
  TauCeti.HolomorphicFunctions.of (openDisk r)
    (fun z ↦ ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k)
    (Differentiable.differentiableOn <| by fun_prop)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.taylorPartialSum`. -/
theorem taylorPartialSum_def (N : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    taylorPartialSum N f =
      TauCeti.HolomorphicFunctions.of (openDisk r)
        (fun z ↦ ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k)
        (Differentiable.differentiableOn <| by fun_prop) := by
  rfl

@[simp]
theorem taylorPartialSum_apply (N : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r))
    (z : openDisk r) :
    (taylorPartialSum N f).val z = ∑ k ∈ Finset.range N, taylorCoeff k f * (z : ℂ) ^ k := by
  simp [taylorPartialSum]

theorem extend_taylorPartialSum_of_mem (N : ℕ)
    (f : TauCeti.holomorphicFunctions (openDisk r)) {z : ℂ} (hz : z ∈ openDisk r) :
    TauCeti.HolomorphicFunctions.extend (taylorPartialSum N f) z =
      ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k := by
  simp [HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]

/-- `PaperLib.ProbabilityTheory.taylorPartialSum N` is continuous on
`TauCeti.holomorphicFunctions (openDisk r)`. -/
@[fun_prop]
theorem continuous_taylorPartialSum (r : ℝ) (N : ℕ) :
    Continuous (taylorPartialSum (r := r) N) := by
  have heq : taylorPartialSum (r := r) N =
      fun f ↦ polyFin r N (fun k : Fin N ↦ taylorCoeff (k : ℕ) f) := by
    ext f z; simp [polyFin, ← Fin.sum_univ_eq_sum_range]
  rw [heq]
  exact (continuous_polyFin r N).comp (continuous_pi fun k ↦ continuous_taylorCoeff r k)

/-- For every `f : TauCeti.holomorphicFunctions (openDisk r)`, its Taylor partial sums converge to
`f` in the compact-open topology. -/
theorem tendsto_taylorPartialSum (f : TauCeti.holomorphicFunctions (openDisk r)) :
    Tendsto (fun N ↦ taylorPartialSum N f) atTop (𝓝 f) := by
  by_cases hr : 0 < r
  · rw [HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn,
      tendstoLocallyUniformlyOn_iff_forall_isCompact (openDisk r).isOpen]
    intro K hK_sub hK
    have hK_unif : ∃ s ∈ Set.Ioo 0 r, K ⊆ Metric.closedBall 0 s := by
      rcases K.eq_empty_or_nonempty with rfl | hK_ne
      · exact ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, empty_subset _⟩
      · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hK_ne continuous_norm.continuousOn
        have hz₀_lt : ‖z₀‖ < r := mem_openDisk.mp (hK_sub hz₀)
        refine ⟨(‖z₀‖ + r) / 2, ⟨by linarith [norm_nonneg z₀], by linarith⟩, ?_⟩
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hmax hz).trans (by linarith)
    obtain ⟨s', ⟨hs'0, hs'r⟩, hKs'⟩ := hK_unif
    let s : ℝ := (s' + r) / 2
    have hs0 : 0 < s := by dsimp only [s]; linarith
    have hs's : s' < s := by dsimp only [s]; linarith
    have hsr : s < r := by dsimp only [s]; linarith
    have hdiff : DifferentiableOn ℂ (HolomorphicFunctions.extend f)
        (Metric.closedBall 0 (s.toNNReal : ℝ)) := by
      rw [Real.coe_toNNReal s hs0.le]
      exact (HolomorphicFunctions.differentiableOn_extend f).mono
        (Metric.closedBall_subset_ball hsr)
    have hpow : HasFPowerSeriesAt (HolomorphicFunctions.extend f)
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ taylorCoeff k f) 0 :=
      (HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f 0
        (by simpa using hr)).hasFPowerSeriesAt
    have hpow_ball : HasFPowerSeriesOnBall (HolomorphicFunctions.extend f)
        (cauchyPowerSeries (HolomorphicFunctions.extend f) 0 s.toNNReal) 0 s.toNNReal :=
      hdiff.hasFPowerSeriesOnBall (by simpa [Real.toNNReal_pos] using hs0)
    rw [hpow_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hpow] at hpow_ball
    have hsum_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) s',
        HolomorphicFunctions.extend f z = ∑' k : ℕ, taylorCoeff k f * z ^ k := fun z hz ↦ by
      have hzb : z ∈ Metric.eball (0 : ℂ) s.toNNReal := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal s hs0.le]
        exact (mem_closedBall_zero_iff.mp hz).trans_lt hs's
      have hs'sum := hpow_ball.hasSum hzb
      simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs'sum
      exact hs'sum.tsum_eq.symm
    let u : ℕ → ℝ := fun k ↦ supNormClosedBall s f * (s' / s) ^ k
    have hu : Summable u :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hs's)).mul_left _
    have hbound : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) s' →
        ‖taylorCoeff k f * z ^ k‖ ≤ u k := fun k z hz ↦ by
      have hdiv : (s' / s) ^ k = s' ^ k / s ^ k := div_pow s' s k
      calc
        ‖taylorCoeff k f * z ^ k‖
            = ‖taylorCoeff k f‖ * ‖z‖ ^ k := by rw [norm_mul, norm_pow]
        _ ≤ (supNormClosedBall s f / s ^ k) * s' ^ k := mul_le_mul
          (norm_taylorCoeff_le_supNormClosedBall_div hs0 hsr k f)
          (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) k)
          (pow_nonneg (norm_nonneg z) k)
          (div_nonneg (supNormClosedBall_nonneg s f) (pow_nonneg hs0.le k))
        _ = u k := by dsimp only [u]; rw [div_mul_eq_mul_div, mul_div_assoc, ← hdiv]
    have hunif_tsum : TendstoUniformlyOn
        (fun N z ↦ ∑ k ∈ Finset.range N, taylorCoeff k f * z ^ k)
        (fun z ↦ ∑' k : ℕ, taylorCoeff k f * z ^ k) atTop (Metric.closedBall 0 s') :=
      tendstoUniformlyOn_tsum_nat hu hbound
    refine ((hunif_tsum.mono hKs').congr ?_).congr_right fun z hz ↦ (hsum_eq z (hKs' hz)).symm
    exact Eventually.of_forall fun N z hz ↦ (extend_taylorPartialSum_of_mem N f (hK_sub hz)).symm
  · have hsub : Subsingleton (TauCeti.holomorphicFunctions (openDisk r)) :=
      ⟨fun _ _ ↦ Subtype.ext <| ContinuousMap.ext fun z ↦
        absurd (mem_openDisk.mp z.2) (not_lt.mpr (by linarith [norm_nonneg (z : ℂ)]))⟩
    rw [show (fun N ↦ taylorPartialSum N f) = fun _ ↦ f from
      funext fun N ↦ Subsingleton.elim (taylorPartialSum N f) f]
    exact tendsto_const_nhds

end TaylorCoefficients

end PaperLib.ProbabilityTheory

namespace PaperLib.MeasureTheory.ProbabilityMeasure

open PaperLib.ProbabilityTheory
open scoped PaperLib.ProbabilityTheory

/-- **Taylor-coefficient uniqueness of Borel laws**: if two Borel probability measures on
`TauCeti.holomorphicFunctions (openDisk r)` have the same finite-dimensional marginals of the
first `k + 1` Taylor coefficients at `0` for every `k : ℕ`, then they are equal. -/
theorem ext_of_map_taylorCoeff {r : ℝ}
    {ν₁ ν₂ : ProbabilityMeasure (TauCeti.holomorphicFunctions (openDisk r))}
    (h : ∀ k : ℕ,
      ν₁.map (fun f (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) f) =
        ν₂.map (fun f (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) f)) :
    ν₁ = ν₂ := by
  refine (ProbabilityMeasure.toFiniteMeasure_isEmbedding _).injective ?_
  refine FiniteMeasure.ext_of_forall_integral_eq fun φ ↦ ?_
  have hpoly_eq (k : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
      polyFin r (k + 1) (fun j : Fin (k + 1) ↦ taylorCoeff (j : ℕ) f) =
        taylorPartialSum (k + 1) f := by
    apply Subtype.ext; ext z
    simp [polyFin, ← Fin.sum_univ_eq_sum_range]
  have h_eq_k (k : ℕ) :
      ∫ f, φ (taylorPartialSum (k + 1) f) ∂(ν₁ : Measure _) =
        ∫ f, φ (taylorPartialSum (k + 1) f) ∂(ν₂ : Measure _) := by
    let π : TauCeti.holomorphicFunctions (openDisk r) → (Fin (k + 1) → ℂ) :=
      fun f j ↦ taylorCoeff (j : ℕ) f
    have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_taylorCoeff r j
    let ψ : BoundedContinuousFunction (Fin (k + 1) → ℂ) ℝ :=
      φ.compContinuous ⟨polyFin r (k + 1), continuous_polyFin r (k + 1)⟩
    have hint (ν : ProbabilityMeasure (TauCeti.holomorphicFunctions (openDisk r))) :
        ∫ f, φ (taylorPartialSum (k + 1) f) ∂(ν : Measure _) =
          ∫ c, ψ c ∂((ν.map π : ProbabilityMeasure _) : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hπ_cont.aemeasurable ψ.continuous.aestronglyMeasurable]
      simp [ψ, π, hpoly_eq]
    rw [hint ν₁, hint ν₂, h k]
  have htend (ν : ProbabilityMeasure (TauCeti.holomorphicFunctions (openDisk r))) :
      Tendsto (fun k : ℕ ↦ ∫ f, φ (taylorPartialSum (k + 1) f) ∂(ν : Measure _)) atTop
        (𝓝 (∫ f, φ f ∂(ν : Measure _))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun k ↦ (φ.continuous.comp (continuous_taylorPartialSum r (k + 1))).aestronglyMeasurable)
      (integrable_const ‖φ‖)
      (fun k ↦ ae_of_all _ fun f ↦ φ.norm_coe_le_norm _) ?_
    refine ae_of_all _ fun f ↦ ?_
    exact (φ.continuous.tendsto f).comp
      ((tendsto_taylorPartialSum f).comp (tendsto_add_atTop_nat 1))
  exact tendsto_nhds_unique (htend ν₁) ((htend ν₂).congr fun k ↦ (h_eq_k k).symm)

end PaperLib.MeasureTheory.ProbabilityMeasure

namespace PaperLib.ProbabilityTheory

section TaylorConvergence

variable {r : ℝ}

/-- **Prokhorov–Taylor convergence in distribution**: if `{ (μ n).map (F n) }` is tight on
`TauCeti.holomorphicFunctions (openDisk r)` and every finite tuple of Taylor coefficients
`(taylorCoeff 0 (F n), ..., taylorCoeff k (F n))` converges in distribution to that of `G`, then
`F n` converges in distribution to `G` in `TauCeti.holomorphicFunctions (openDisk r)`. -/
theorem tendstoInDistribution_holomorphic_of_isTight_of_tendsto_taylorCoeff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {G : Ω' → TauCeti.holomorphicFunctions (openDisk r)}
    (hFn : ∀ n, AEMeasurable (F n) (μ n)) (hG : AEMeasurable G μ')
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μ n).map (F n)))
    (hcoeff : ∀ k : ℕ, TendstoInDistribution
      (fun n ω (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) (F n ω)) atTop
      (fun ω (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) (G ω)) μ μ') :
    TendstoInDistribution F atTop G μ μ' := by
  refine tendstoInDistribution_of_isTightMeasureSet_of_subseq hFn hG hTight fun φ ν hφ hν ↦ ?_
  suffices h_eq : ν = (μ'.map G).toProbabilityMeasure from
    congrArg ProbabilityMeasure.toMeasure h_eq
  refine MeasureTheory.ProbabilityMeasure.ext_of_map_taylorCoeff fun k ↦ ?_
  let π : TauCeti.holomorphicFunctions (openDisk r) → (Fin (k + 1) → ℂ) :=
    fun f j ↦ taylorCoeff (j : ℕ) f
  have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_taylorCoeff r j
  have hν_map : Tendsto (fun m ↦
      (((μ (φ m)).map (F (φ m))).toProbabilityMeasure).map π) atTop (𝓝 (ν.map π)) :=
    ((ProbabilityMeasure.continuous_map hπ_cont).tendsto ν).comp hν
  have hG_map : Tendsto (fun m ↦
      (((μ (φ m)).map (F (φ m))).toProbabilityMeasure).map π) atTop
      (𝓝 ((μ'.map G).toProbabilityMeasure.map π)) := by
    have ht := (hcoeff k).tendsto.comp hφ.tendsto_atTop
    have hlim_eq : (μ'.map G).toProbabilityMeasure.map π =
        (μ'.map (π ∘ G)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective <| by
        simpa using AEMeasurable.map_map_of_aemeasurable hπ_cont.measurable.aemeasurable hG
    rw [hlim_eq]
    refine ht.congr fun m ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((μ (φ m)).map (fun ω (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) (F (φ m) ω))) =
      (((μ (φ m)).map (F (φ m))).map π)
    exact (AEMeasurable.map_map_of_aemeasurable
      hπ_cont.measurable.aemeasurable (hFn (φ m))).symm
  exact tendsto_nhds_unique hν_map hG_map

/-- **Almost-sure power series convergence from tight Taylor marginals**: if
`{ (μ n).map (F n) }` is tight on `TauCeti.holomorphicFunctions (openDisk r)` (`r > 0`) and the
finite tuples of Taylor coefficients `(taylorCoeff 0 (F n), ..., taylorCoeff k (F n))` converge in
distribution to `(a 0, ..., a k)` for every `k : ℕ`, then `μ'`-almost surely
`∑ k, a k ω * z ^ k` converges for every `z ∈ openDisk r`, defines a measurable holomorphic
random function `G` on `openDisk r` with `taylorCoeff k (G ω) = a k ω` a.s., and `F n` converges
in distribution to `G`. -/
theorem ae_summable_taylorCoeff_of_isTight_of_tendsto (hr : 0 < r)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {a : ℕ → Ω' → ℂ}
    (hFn : ∀ n, AEMeasurable (F n) (μ n)) (ha : ∀ k, Measurable (a k))
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μ n).map (F n)))
    (hcoeff : ∀ k : ℕ, TendstoInDistribution
      (fun n ω (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) (F n ω)) atTop
      (fun ω (j : Fin (k + 1)) ↦ a (j : ℕ) ω) μ μ') :
    (∀ᵐ ω ∂μ', ∀ z ∈ openDisk r, Summable fun k : ℕ ↦ a k ω * z ^ k) ∧
      ∃ G : Ω' → TauCeti.holomorphicFunctions (openDisk r),
        Measurable G ∧
        (∀ᵐ ω ∂μ', ∀ z ∈ openDisk r,
          TauCeti.HolomorphicFunctions.extend (G ω) z = ∑' k : ℕ, a k ω * z ^ k) ∧
        (∀ᵐ ω ∂μ', ∀ k : ℕ, taylorCoeff k (G ω) = a k ω) ∧
        TendstoInDistribution F atTop G μ μ' := by
  let μn : ℕ → ProbabilityMeasure (TauCeti.holomorphicFunctions (openDisk r)) := fun n ↦
    ⟨(μ n).map (F n),
      ⟨by rw [Measure.map_apply_of_aemeasurable (hFn n) MeasurableSet.univ]; simp⟩⟩
  have h_set_eq :
      {((ν : ProbabilityMeasure (TauCeti.holomorphicFunctions (openDisk r))) : Measure _) |
        ν ∈ range μn} = range fun n ↦ (μ n).map (F n) := by
    ext ρ; simp only [mem_ofPred_eq, mem_range, μn]
    constructor
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨μn n, ⟨n, rfl⟩, rfl⟩
  have hcomp : IsCompact (closure (range μn)) :=
    isCompact_closure_of_isTightMeasureSet (by rwa [h_set_eq])
  obtain ⟨ν, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
  have hlaw_eq (k : ℕ) :
      (ν.map (fun f (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) f) :
        Measure (Fin (k + 1) → ℂ)) = μ'.map (fun ω (j : Fin (k + 1)) ↦ a (j : ℕ) ω) := by
    let π : TauCeti.holomorphicFunctions (openDisk r) → (Fin (k + 1) → ℂ) :=
      fun f j ↦ taylorCoeff (j : ℕ) f
    have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_taylorCoeff r j
    have h1 : Tendsto (fun m ↦ (μn (φ m)).map π) atTop (𝓝 (ν.map π)) :=
      ((ProbabilityMeasure.continuous_map hπ_cont).tendsto ν).comp hφ_lim
    have h2 : Tendsto (fun m ↦ (μn (φ m)).map π) atTop
        (𝓝 (μ'.map (fun ω (j : Fin (k + 1)) ↦ a (j : ℕ) ω)).toProbabilityMeasure) := by
      refine ((hcoeff k).tendsto.comp hφ_mono.tendsto_atTop).congr fun m ↦
        ProbabilityMeasure.toMeasure_injective ?_
      change ((μ (φ m)).map (fun ω (j : Fin (k + 1)) ↦ taylorCoeff (j : ℕ) (F (φ m) ω))) =
        (((μ (φ m)).map (F (φ m))).map π)
      exact (AEMeasurable.map_map_of_aemeasurable
        hπ_cont.measurable.aemeasurable (hFn (φ m))).symm
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 h2)
  let s : ℕ → ℝ := fun m ↦ r * (m + 1 : ℝ) / (m + 2 : ℝ)
  have hs_pos (m : ℕ) : 0 < s m := (exhaustionRadius_mem_Ioo hr m).1
  have hs_lt (m : ℕ) : s m < r := (exhaustionRadius_mem_Ioo hr m).2
  let S_m (m : ℕ) : Set Ω' := {ω | ∃ M : ℕ, ∀ k : ℕ, ‖a k ω‖ * (s m) ^ k ≤ M}
  have hS_m_meas (m : ℕ) : MeasurableSet (S_m m) := by
    rw [show S_m m = ⋃ M : ℕ, ⋂ k : ℕ, {ω | ‖a k ω‖ * (s m) ^ k ≤ (M : ℝ)} by
      ext ω; simp [S_m]]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun k ↦
      measurableSet_le (((ha k).norm).mul_const _) measurable_const
  have hS_m_one (m : ℕ) : μ' (S_m m) = 1 := by
    refine le_antisymm prob_le_one ?_
    let A_mk (M k : ℕ) : Set Ω' :=
      {ω | ∀ j : Fin (k + 1), ‖a (j : ℕ) ω‖ * (s m) ^ (j : ℕ) ≤ (M : ℝ)}
    have h_sub (M : ℕ) : (⋂ k : ℕ, A_mk M k) ⊆ S_m m := fun ω hω ↦
      ⟨M, fun k ↦ (mem_iInter.mp hω k) ⟨k, Nat.lt_succ_self k⟩⟩
    have h_meas_k (M k : ℕ) : MeasurableSet (A_mk M k) := by
      rw [show A_mk M k =
          ⋂ j : Fin (k + 1), {ω | ‖a (j : ℕ) ω‖ * (s m) ^ (j : ℕ) ≤ (M : ℝ)} by
        ext ω; simp [A_mk]]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le (((ha j).norm).mul_const _) measurable_const
    have h_prob_k (M k : ℕ) :
        (ν : Measure _) {f : TauCeti.holomorphicFunctions (openDisk r) |
          supNormClosedBall (s m) f ≤ (M : ℝ)} ≤ μ' (A_mk M k) := by
      let B : Set (Fin (k + 1) → ℂ) :=
        {c | ∀ j : Fin (k + 1), ‖c j‖ * (s m) ^ (j : ℕ) ≤ (M : ℝ)}
      have hB_closed : IsClosed B := by
        rw [show B = ⋂ j : Fin (k + 1),
            {c : Fin (k + 1) → ℂ | ‖c j‖ * (s m) ^ (j : ℕ) ≤ M} by ext c; simp [B]]
        exact isClosed_iInter fun j ↦
          isClosed_le (((continuous_apply j).norm).mul continuous_const) continuous_const
      let π : TauCeti.holomorphicFunctions (openDisk r) → (Fin (k + 1) → ℂ) :=
        fun f j ↦ taylorCoeff (j : ℕ) f
      have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_taylorCoeff r j
      have h_rhs : μ' (A_mk M k) = (ν.map π : Measure _) B := by
        rw [ProbabilityMeasure.toMeasure_map]
        have hlaw' : ((ν : Measure _).map π) B =
            (μ'.map (fun ω (j : Fin (k + 1)) ↦ a (j : ℕ) ω)) B := by
          have hlawk := hlaw_eq k
          rw [ProbabilityMeasure.toMeasure_map] at hlawk
          exact congrArg (fun ρ : Measure (Fin (k + 1) → ℂ) ↦ ρ B) hlawk
        rw [hlaw', Measure.map_apply
          (measurable_pi_iff.mpr fun (j : Fin (k + 1)) ↦ ha (j : ℕ)) hB_closed.measurableSet]
        rfl
      rw [h_rhs, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply hπ_cont.measurable hB_closed.measurableSet]
      refine measure_mono fun f hf j ↦ ?_
      have hle := norm_taylorCoeff_le_supNormClosedBall_div (hs_pos m) (hs_lt m) (j : ℕ) f
      rw [le_div_iff₀ (pow_pos (hs_pos m) (j : ℕ))] at hle
      exact hle.trans hf
    have h_iInter_ge (M : ℕ) :
        (ν : Measure _) {f : TauCeti.holomorphicFunctions (openDisk r) |
          supNormClosedBall (s m) f ≤ (M : ℝ)} ≤ μ' (S_m m) := by
      refine le_trans ?_ (measure_mono (h_sub M))
      have hanti : Antitone (A_mk M) := fun _ _ hk _ hω j ↦
        hω ⟨j.1, lt_of_lt_of_le j.2 (Nat.add_le_add_right hk 1)⟩
      rw [hanti.measure_iInter (fun k ↦ (h_meas_k M k).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      exact le_iInf fun k ↦ h_prob_k M k
    let T : ℕ → Set (TauCeti.holomorphicFunctions (openDisk r)) :=
      fun M ↦ {f | supNormClosedBall (s m) f ≤ (M : ℝ)}
    have h_eq1 : (⋃ M : ℕ, T M) = univ := by
      ext f; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, T]
      exact exists_nat_ge (supNormClosedBall (s m) f)
    have hmono : Monotone T := fun M₁ M₂ hM f (hf : supNormClosedBall (s m) f ≤ M₁) ↦
      hf.trans (by exact_mod_cast hM)
    have htend_T := tendsto_measure_iUnion_atTop (μ := (ν : Measure _)) hmono
    rw [h_eq1, measure_univ] at htend_T
    exact le_of_tendsto htend_T (Eventually.of_forall h_iInter_ge)
  let S : Set Ω' := ⋂ m : ℕ, S_m m
  have hS_meas : MeasurableSet S := MeasurableSet.iInter hS_m_meas
  have hS_one : μ' S = 1 := (prob_compl_eq_zero_iff hS_meas).mp <| by
    rw [show Sᶜ = ⋃ m : ℕ, (S_m m)ᶜ by simp [S]]
    exact measure_iUnion_null fun m ↦ (prob_compl_eq_zero_iff (hS_m_meas m)).mpr (hS_m_one m)
  have hS_ae : ∀ᵐ ω ∂μ', ω ∈ S := by
    simpa using compl_mem_ae_iff.mpr ((prob_compl_eq_zero_iff hS_meas).mpr hS_one)
  have ha_pow (ω : Ω') (hω : ω ∈ S) :
      ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k ω).radius := by
    have h_rad (m : ℕ) : ENNReal.ofReal (s m) ≤
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k ω).radius := by
      obtain ⟨M, hM⟩ := mem_iInter.mp hω m
      refine FormalMultilinearSeries.le_radius_of_bound _ (M : ℝ) fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal (s m) (hs_pos m).le]
      exact hM k
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_exhaustionRadius r)) (Eventually.of_forall h_rad)
  have hhasPow (ω : Ω') (hω : ω ∈ S) :
      HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' k : ℕ, a k ω * z ^ k)
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k ω) 0 (ENNReal.ofReal r) := by
    have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k ω).radius :=
      (ENNReal.ofReal_pos.mpr hr).trans_le (ha_pow ω hω)
    have h0 := ((FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k ω).hasFPowerSeriesOnBall
      hpos).mono (ENNReal.ofReal_pos.mpr hr) (ha_pow ω hω)
    refine { r_le := h0.r_le, r_pos := h0.r_pos, hasSum := fun {z} hz ↦ ?_ }
    have hsum := h0.hasSum hz
    have htsum : (FormalMultilinearSeries.ofScalars ℂ fun k ↦ a k ω).sum z =
        ∑' k : ℕ, a k ω * z ^ k := by
      rw [← zero_add z, ← hsum.tsum_eq]
      congr 1; ext k; simp [mul_comm]
    simpa [htsum] using hsum
  have hdiff (ω : Ω') (hω : ω ∈ S) :
      DifferentiableOn ℂ (fun z : ℂ ↦ ∑' k : ℕ, a k ω * z ^ k) (openDisk r) := by
    have hana := (hhasPow ω hω).analyticOnNhd
    rw [show Metric.eball (0 : ℂ) (ENNReal.ofReal r) = (openDisk r : Set ℂ) by
      ext z; simp [dist_zero_right]] at hana
    exact hana.differentiableOn
  classical
  let G : Ω' → TauCeti.holomorphicFunctions (openDisk r) := fun ω ↦
    if hω : ω ∈ S then
      TauCeti.HolomorphicFunctions.of (openDisk r)
        (fun z : ℂ ↦ ∑' k : ℕ, a k ω * z ^ k) (hdiff ω hω)
    else 0
  have hG_ext (ω : Ω') (hω : ω ∈ S) {z : ℂ} (hz : z ∈ openDisk r) :
      TauCeti.HolomorphicFunctions.extend (G ω) z = ∑' k : ℕ, a k ω * z ^ k := by
    simp [G, hω, HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
  have hG_coeff (ω : Ω') (hω : ω ∈ S) (k : ℕ) : taylorCoeff k (G ω) = a k ω := by
    simp only [G, hω, ↓reduceDIte, taylorCoeff_of hr]
    have h_ana : AnalyticAt ℂ (fun z : ℂ ↦ ∑' j : ℕ, a j ω * z ^ j) 0 :=
      (hhasPow ω hω).hasFPowerSeriesAt.analyticAt
    have heq_fms := h_ana.hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hhasPow ω hω).hasFPowerSeriesAt
    simpa [FormalMultilinearSeries.coeff_ofScalars] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff k) heq_fms
  have hG_meas : Measurable G := by
    let G_N (N : ℕ) (ω : Ω') : TauCeti.holomorphicFunctions (openDisk r) :=
      if ω ∈ S then polyFin r N (fun k : Fin N ↦ a (k : ℕ) ω) else 0
    have hG_N_meas (N : ℕ) : Measurable (G_N N) :=
      Measurable.ite hS_meas
        ((continuous_polyFin r N).measurable.comp (measurable_pi_iff.mpr fun k ↦ ha k))
        measurable_const
    refine measurable_of_tendsto_metrizable hG_N_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · have hG_N_eq : ∀ N, G_N N ω = taylorPartialSum N (G ω) := fun N ↦ by
        apply Subtype.ext; ext z
        simp only [G_N, hω, ↓reduceIte, polyFin, HolomorphicFunctions.of_apply,
          taylorPartialSum_apply, hG_coeff ω hω]
        exact Fin.sum_univ_eq_sum_range (fun k ↦ a k ω * (z : ℂ) ^ k) N
      simp_rw [hG_N_eq]
      exact tendsto_taylorPartialSum (G ω)
    · rw [show (fun N ↦ G_N N ω) = fun _ ↦ 0 by ext N : 1; simp [G_N, hω],
        show G ω = 0 by simp [G, hω]]
      exact tendsto_const_nhds
  refine ⟨?_, G, hG_meas, ?_, ?_, ?_⟩
  · filter_upwards [hS_ae] with ω hω z hz
    have hsum := (hhasPow ω hω).hasSum (by simpa [dist_zero_right] using mem_openDisk.mp hz)
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsum
    exact hsum.summable
  · filter_upwards [hS_ae] with ω hω z hz
    exact hG_ext ω hω hz
  · filter_upwards [hS_ae] with ω hω k
    exact hG_coeff ω hω k
  · refine tendstoInDistribution_holomorphic_of_isTight_of_tendsto_taylorCoeff hFn
      hG_meas.aemeasurable hTight fun k ↦ ?_
    refine (hcoeff k).congr (fun _ ↦ EventuallyEq.rfl) ?_
    filter_upwards [hS_ae] with ω hω
    ext j
    exact (hG_coeff ω hω j).symm

end TaylorConvergence

/-! ### 4. Hurwitz / Shirai zero-stability theorems -/

section HurwitzStability

variable {r : ℝ}

private lemma isOpen_setOf_forall_mem_ne_zero {S : Set ℂ} {s : ℝ}
    (hS_comp : IsCompact S) (hS_sub : S ⊆ Metric.closedBall 0 s) (hsr : s < r) :
    IsOpen
      {f : TauCeti.holomorphicFunctions (openDisk r) |
        ∀ z ∈ S, TauCeti.HolomorphicFunctions.extend f z ≠ 0} := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [isOpen_univ]
  · rw [isOpen_iff_mem_nhds]
    intro f hf
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖HolomorphicFunctions.extend f z‖) S :=
      ((HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
        (hS_sub.trans (Metric.closedBall_subset_ball hsr))).norm
    obtain ⟨z₀, hz₀, hmin⟩ := hS_comp.exists_isMinOn hne hcont
    let δ : ℝ := ‖HolomorphicFunctions.extend f z₀‖
    have hδ : 0 < δ := norm_pos_iff.mpr (hf z₀ hz₀)
    have hV_open : IsOpen
        {g : TauCeti.holomorphicFunctions (openDisk r) | supNormClosedBall s (g - f) < δ} :=
      isOpen_lt ((continuous_supNormClosedBall hsr).comp (continuous_id.sub continuous_const))
        continuous_const
    refine Filter.mem_of_superset (hV_open.mem_nhds (by simpa using hδ)) fun g hg z hz hgz ↦ ?_
    have hzc : z ∈ Metric.closedBall (0 : ℂ) s := hS_sub hz
    have hzd : z ∈ openDisk r := Metric.closedBall_subset_ball hsr hzc
    have hext : HolomorphicFunctions.extend (g - f) z =
        HolomorphicFunctions.extend g z - HolomorphicFunctions.extend f z := by
      simp [HolomorphicFunctions.extend_apply _ ⟨z, hzd⟩]
    have hle : δ ≤ supNormClosedBall s (g - f) := by
      refine (hmin hz).trans ?_
      dsimp only
      rw [show ‖HolomorphicFunctions.extend f z‖ =
          ‖HolomorphicFunctions.extend (g - f) z‖ by rw [hext, hgz, zero_sub, norm_neg]]
      exact norm_extend_le_supNormClosedBall hsr (g - f) hzc
    exact absurd (hle.trans_lt hg) (lt_irrefl δ)

/-- **Zero-free stability (Hurwitz / Portmanteau)**: if `F n` converges in distribution to `G` on
`TauCeti.holomorphicFunctions (openDisk r)` and `G` almost surely has no zeros in the closed disk
`closedBall 0 s` (`s < r`), then the probability that `F n` has a zero in `closedBall 0 s` tends
to `0`. -/
theorem tendsto_measureReal_exists_zero_closedBall {s : ℝ} (hsr : s < r)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {G : Ω' → TauCeti.holomorphicFunctions (openDisk r)}
    (hconv : TendstoInDistribution F atTop G μ μ')
    (hno : ∀ᵐ ω ∂μ', ∀ z ∈ Metric.closedBall (0 : ℂ) s,
      TauCeti.HolomorphicFunctions.extend (G ω) z ≠ 0) :
    Tendsto (fun n ↦ (μ n).real {ω | ∃ z ∈ Metric.closedBall (0 : ℂ) s,
      TauCeti.HolomorphicFunctions.extend (F n ω) z = 0}) atTop (𝓝 0) := by
  let K : Set (TauCeti.holomorphicFunctions (openDisk r)) :=
    {f | ∃ z ∈ Metric.closedBall (0 : ℂ) s, TauCeti.HolomorphicFunctions.extend f z = 0}
  have hK_closed : IsClosed K := by
    have hK_eq : K = ({f : TauCeti.holomorphicFunctions (openDisk r) |
        ∀ z ∈ Metric.closedBall (0 : ℂ) s,
          TauCeti.HolomorphicFunctions.extend f z ≠ 0})ᶜ := by ext f; simp [K]
    rw [hK_eq]
    exact (isOpen_setOf_forall_mem_ne_zero (isCompact_closedBall 0 s) Subset.rfl hsr).isClosed_compl
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv.tendsto hK_closed
  have hlim_zero : ((μ'.map G : Measure _) K) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hconv.aemeasurable_limit hK_closed.measurableSet]
    simpa [K] using ae_iff.mp hno
  have hlimsup_zero :
      atTop.limsup (fun n ↦ (μ n) {ω | ∃ z ∈ Metric.closedBall (0 : ℂ) s,
        TauCeti.HolomorphicFunctions.extend (F n ω) z = 0}) ≤ 0 := by
    have h_eq (n : ℕ) : (((μ n).map (F n) : Measure _) K) =
        (μ n) {ω | ∃ z ∈ Metric.closedBall (0 : ℂ) s,
          TauCeti.HolomorphicFunctions.extend (F n ω) z = 0} := by
      rw [Measure.map_apply_of_aemeasurable (hconv.forall_aemeasurable n) hK_closed.measurableSet]
      rfl
    simpa only [ProbabilityMeasure.coe_mk, h_eq, hlim_zero] using hlimsup
  have htend_enn :
      Tendsto (fun n ↦ (μ n) {ω | ∃ z ∈ Metric.closedBall (0 : ℂ) s,
        TauCeti.HolomorphicFunctions.extend (F n ω) z = 0}) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    exact (eventually_lt_of_limsup_lt (hlimsup_zero.trans_lt hε)).mono fun _ h ↦ h.le
  have hreal : Tendsto (fun n ↦ ((μ n) {ω | ∃ z ∈ Metric.closedBall (0 : ℂ) s,
      TauCeti.HolomorphicFunctions.extend (F n ω) z = 0}).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
  simpa [Measure.real] using hreal

/-- The number of zeros (counted with multiplicity) of
`f : TauCeti.holomorphicFunctions (openDisk r)` inside the open disk `Metric.ball 0 s`. -/
noncomputable def zeroCountBall (s : ℝ) (f : TauCeti.holomorphicFunctions (openDisk r)) : ℕ :=
  ∑ᶠ z ∈ Metric.ball (0 : ℂ) s, analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.zeroCountBall`. -/
theorem zeroCountBall_def (s : ℝ) (f : TauCeti.holomorphicFunctions (openDisk r)) :
    zeroCountBall s f =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) s,
        analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z := by
  rfl

/-- **Continuity of the zero count away from boundary zeros**: for `s < r`, `zeroCountBall s` is
continuous at every holomorphic function `f` that has no zeros on `Metric.sphere 0 s`. -/
theorem continuousAt_zeroCountBall {s : ℝ} (hsr : s < r)
    {f : TauCeti.holomorphicFunctions (openDisk r)}
    (hne : ∀ z ∈ Metric.sphere (0 : ℂ) s, TauCeti.HolomorphicFunctions.extend f z ≠ 0) :
    ContinuousAt (zeroCountBall (r := r) s) f := by
  rcases le_or_gt s 0 with hs0 | hs0
  · have hconst : zeroCountBall (r := r) s = fun _ ↦ 0 := by
      ext g; simp [zeroCountBall, Metric.ball_eq_empty.mpr hs0]
    rw [hconst]
    exact continuousAt_const
  · rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
    have hloc : TendstoLocallyUniformlyOn (fun g ↦ HolomorphicFunctions.extend g)
        (HolomorphicFunctions.extend f) (𝓝 f) (openDisk r) :=
      HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn.mp tendsto_id
    have hunif : TendstoUniformlyOn (fun g ↦ HolomorphicFunctions.extend g)
        (HolomorphicFunctions.extend f) (𝓝 f) (Metric.sphere 0 s) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_sphere 0 s)).mp
        (hloc.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hsr)))
    exact TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
      (HolomorphicFunctions.analyticOnNhd_extend (Metric.closedBall_subset_ball hsr) f)
      (Eventually.of_forall fun g ↦
        HolomorphicFunctions.analyticOnNhd_extend (Metric.closedBall_subset_ball hsr) g)
      hunif hne

/-- For every `s < r`, `PaperLib.ProbabilityTheory.zeroCountBall s` is Borel measurable on
`TauCeti.holomorphicFunctions (openDisk r)`. -/
@[fun_prop]
theorem measurable_zeroCountBall {s : ℝ} (hsr : s < r) :
    Measurable (zeroCountBall (r := r) s) := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [show zeroCountBall (r := r) s = fun _ ↦ 0 by
      ext g; simp [zeroCountBall, Metric.ball_eq_empty.mpr hs0]]
    exact measurable_const
  · let t : ℕ → ℝ := fun n ↦ s * (n + 1 : ℝ) / (n + 2 : ℝ)
    have ht_pos (n : ℕ) : 0 < t n := (exhaustionRadius_mem_Ioo hs0 n).1
    have ht_lt_s (n : ℕ) : t n < s := (exhaustionRadius_mem_Ioo hs0 n).2
    have ht_lt_r (n : ℕ) : t n < r := (ht_lt_s n).trans hsr
    let U (n : ℕ) : Set (TauCeti.holomorphicFunctions (openDisk r)) :=
      {f | ∀ z ∈ Metric.sphere (0 : ℂ) (t n), TauCeti.HolomorphicFunctions.extend f z ≠ 0}
    have hU_open (n : ℕ) : IsOpen (U n) :=
      isOpen_setOf_forall_mem_ne_zero (isCompact_sphere 0 (t n))
        Metric.sphere_subset_closedBall (ht_lt_r n)
    classical
    let h (n : ℕ) (f : TauCeti.holomorphicFunctions (openDisk r)) : ℕ :=
      if f ∈ U n then zeroCountBall (t n) f else 0
    have hh_meas (n : ℕ) : Measurable (h n) := by
      refine measurable_to_countable' fun m ↦ ?_
      have h_open_inter : IsOpen (U n ∩ {f | zeroCountBall (t n) f = m}) := by
        rw [isOpen_iff_mem_nhds]
        intro f ⟨hfU, hfm⟩
        have hcont := continuousAt_zeroCountBall (ht_lt_r n) hfU
        rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure, hfm] at hcont
        exact Filter.inter_mem ((hU_open n).mem_nhds hfU) hcont
      by_cases hm : m = 0
      · subst hm
        have heq : h n ⁻¹' {0} = (U n)ᶜ ∪ (U n ∩ {f | zeroCountBall (t n) f = 0}) := by
          ext f; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff,
            mem_inter_iff, mem_ofPred_eq, h]
          split_ifs with hfU
          · exact ⟨fun h0 ↦ .inr ⟨hfU, h0⟩,
              fun h0 ↦ h0.elim (fun hn ↦ absurd hfU hn) (·.2)⟩
          · exact ⟨fun _ ↦ .inl hfU, fun _ ↦ rfl⟩
        rw [heq]
        exact (hU_open n).isClosed_compl.measurableSet.union h_open_inter.measurableSet
      · have heq : h n ⁻¹' {m} = U n ∩ {f | zeroCountBall (t n) f = m} := by
          ext f; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, h]
          split_ifs with hfU
          · exact ⟨fun h0 ↦ ⟨hfU, h0⟩, (·.2)⟩
          · exact ⟨fun h0 ↦ absurd h0.symm hm, fun ⟨h1, _⟩ ↦ absurd h1 hfU⟩
        rw [heq]
        exact h_open_inter.measurableSet
    refine measurable_of_tendsto_metrizable hh_meas (tendsto_pi_nhds.mpr fun f ↦ ?_)
    by_cases hzero : ∀ z ∈ openDisk r, TauCeti.HolomorphicFunctions.extend f z = 0
    · have hh0 (n : ℕ) : h n f = 0 := by
        have hnot : f ∉ U n := fun hU ↦ hU ((t n : ℝ) : ℂ)
          (by simp [abs_of_pos (ht_pos n)])
          (hzero _ (by simpa [abs_of_pos (ht_pos n)] using ht_lt_r n))
        simp [h, hnot]
      have hzc0 : zeroCountBall s f = 0 := by
        refine finsum_mem_of_eqOn_zero fun z hz ↦ ?_
        have h_ord : analyticOrderAt (TauCeti.HolomorphicFunctions.extend f) z = ⊤ :=
          analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem ((openDisk r).isOpen.mem_nhds
            (Metric.ball_subset_ball hsr.le hz)) hzero)
        simp [analyticOrderNatAt, h_ord]
      rw [hzc0]
      exact tendsto_const_nhds.congr fun n ↦ (hh0 n).symm
    · push Not at hzero
      obtain ⟨w₀, hw₀_disk, hw₀_ne⟩ := hzero
      let s' : ℝ := (s + r) / 2
      have hss' : s < s' := by dsimp only [s']; linarith
      have hs'r : s' < r := by dsimp only [s']; linarith
      have hana_disk : AnalyticOnNhd ℂ (TauCeti.HolomorphicFunctions.extend f) (openDisk r) :=
        HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f
      have hana_s' : AnalyticOnNhd ℂ (TauCeti.HolomorphicFunctions.extend f)
          (Metric.closedBall 0 s') :=
        hana_disk.mono (Metric.closedBall_subset_ball hs'r)
      have hne_s' : ∃ z ∈ Metric.closedBall (0 : ℂ) s',
          TauCeti.HolomorphicFunctions.extend f z ≠ 0 := by
        have hord_ne : analyticOrderAt (TauCeti.HolomorphicFunctions.extend f) 0 ≠ ⊤ :=
          hana_disk.analyticOrderAt_ne_top_of_isPreconnected
            (convex_ball (0 : ℂ) r).isPreconnected hw₀_disk (by simpa using hs0.trans hsr)
            (by simp [(hana_disk w₀ hw₀_disk).analyticOrderAt_eq_zero.2 hw₀_ne])
        by_contra hcon
        push Not at hcon
        exact hord_ne (analyticOrderAt_eq_top.mpr
          (Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 (by linarith)) hcon))
      obtain ⟨Z, hZ_mem, _⟩ := hana_s'.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        hne_s'.choose_spec.1 hne_s'.choose_spec.2
      have hZ_lt : ∀ z ∈ Z, ‖z‖ < s → ∀ᶠ n in atTop, ‖z‖ < t n := fun z _ hzs ↦
        (tendsto_exhaustionRadius s).eventually (lt_mem_nhds hzs)
      obtain ⟨N, hN⟩ := eventually_atTop.mp <|
        (eventually_all_finset Z).mpr fun z hz ↦ eventually_imp_distrib_left.mpr (hZ_lt z hz)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hnz := hN n hn
      have hfUn : f ∈ U n := fun z hz hfz ↦ by
        have hzZ : z ∈ Z := (hZ_mem z).mpr
          ⟨(Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_ball ((ht_lt_s n).trans hss'))) hz, hfz⟩
        have hzn : ‖z‖ = t n := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        exact absurd hzn.ge (not_le.mpr (hnz z hzZ (hzn.symm ▸ ht_lt_s n)))
      have h_eq_tn : zeroCountBall (t n) f = zeroCountBall s f := by
        refine finsum_mem_inter_support_eq'
          (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f))
          (Metric.ball 0 (t n)) (Metric.ball 0 s) fun z hz_supp ↦ ?_
        have hfz : TauCeti.HolomorphicFunctions.extend f z = 0 := by
          by_contra hne
          exact hz_supp (by simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hne)])
        refine ⟨fun hzt ↦ Metric.ball_subset_ball (ht_lt_s n).le hzt, fun hzb ↦ ?_⟩
        have hzZ : z ∈ Z := (hZ_mem z).mpr ⟨Metric.ball_subset_ball hss'.le hzb, hfz⟩
        exact mem_ball_zero_iff.mpr (hnz z hzZ (mem_ball_zero_iff.mp hzb))
      simp [h, hfUn, h_eq_tn]

/-- **Hurwitz / Shirai zero-count convergence in distribution**: if `F n → G` in distribution on
`TauCeti.holomorphicFunctions (openDisk r)` and `G` almost surely has no zeros on the boundary
circle `Metric.sphere 0 s` (`s < r`), then `zeroCountBall s ∘ F n` converges in distribution to
`zeroCountBall s ∘ G`. -/
theorem tendstoInDistribution_zeroCountBall {s : ℝ} (hsr : s < r)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {G : Ω' → TauCeti.holomorphicFunctions (openDisk r)}
    (hconv : TendstoInDistribution F atTop G μ μ')
    (hno : ∀ᵐ ω ∂μ', ∀ z ∈ Metric.sphere (0 : ℂ) s,
      TauCeti.HolomorphicFunctions.extend (G ω) z ≠ 0) :
    TendstoInDistribution (fun n ↦ zeroCountBall s ∘ F n) atTop
      (zeroCountBall s ∘ G) μ μ' :=
  hconv.comp_of_ae_continuousAt_eval (measurable_zeroCountBall hsr)
    (hno.mono fun _ hω ↦ continuousAt_zeroCountBall hsr hω)

end HurwitzStability

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma tendsto_holomorphic_of_tendstoLocallyUniformlyOn {r : ℝ}
    {fn : ℕ → TauCeti.holomorphicFunctions (openDisk r)}
    {g0 : TauCeti.holomorphicFunctions (openDisk r)}
    (h : ∀ K, K ⊆ (openDisk r : Set ℂ) → IsCompact K →
      TendstoUniformlyOn (fun n ↦ TauCeti.HolomorphicFunctions.extend (fn n))
        (TauCeti.HolomorphicFunctions.extend g0) atTop K) :
    Tendsto fn atTop (𝓝 g0) :=
  (HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn.trans
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (openDisk r).isOpen)).mpr h

/-- **Non-vacuity witness for Hurwitz zero-count convergence**: on `(ℝ, Measure.dirac 0)`, the
functions `F n _ z := 1 + 3 * z / (n + 1)` on `openDisk 1` have pairwise distinct laws from the
limit `G _ z := 1`, satisfy `zeroCountBall (1 / 2) (F 0 0) = 1 ≠ 0` while
`zeroCountBall (1 / 2) (F n 0) = 0` for `n ≥ 6`, and satisfy
`TendstoInDistribution F atTop G` and
`TendstoInDistribution (zeroCountBall (1 / 2) ∘ F n) atTop`. -/
private theorem exists_tendstoInDistribution_holomorphic_zeroCountBall_witness :
    ∃ (F : ℕ → ℝ → TauCeti.holomorphicFunctions (openDisk 1))
      (G : ℝ → TauCeti.holomorphicFunctions (openDisk 1)),
      (∀ n, (Measure.dirac (0 : ℝ)).map (F n) ≠ (Measure.dirac (0 : ℝ)).map G) ∧
      zeroCountBall (1 / 2) (F 0 0) ≠ zeroCountBall (1 / 2) (G 0) ∧
      TendstoInDistribution F atTop G (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) ∧
      TendstoInDistribution (fun n ↦ zeroCountBall (1 / 2) ∘ F n) atTop
        (zeroCountBall (1 / 2) ∘ G) (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) := by
  let fn (n : ℕ) : TauCeti.holomorphicFunctions (openDisk 1) :=
    TauCeti.HolomorphicFunctions.of (openDisk 1)
      (fun z : ℂ ↦ 1 + 3 * z / (n + 1 : ℂ)) (Differentiable.differentiableOn <| by fun_prop)
  let g0 : TauCeti.holomorphicFunctions (openDisk 1) :=
    TauCeti.HolomorphicFunctions.of (openDisk 1) (fun _ : ℂ ↦ 1) (differentiableOn_const _)
  let F : ℕ → ℝ → TauCeti.holomorphicFunctions (openDisk 1) := fun n _ ↦ fn n
  let G : ℝ → TauCeti.holomorphicFunctions (openDisk 1) := fun _ ↦ g0
  have hfn_tend : Tendsto fn atTop (𝓝 g0) := by
    refine tendsto_holomorphic_of_tendstoLocallyUniformlyOn fun K hK_sub _ ↦ ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := mem_openDisk.mp (hK_sub hz)
    simp only [fn, g0, HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩,
      HolomorphicFunctions.of_apply, Complex.dist_eq, sub_add_cancel_left, norm_neg, norm_div,
      norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
      show ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) by simpa using Complex.norm_natCast (n + 1)]
    have hle_N : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    calc
      3 * ‖z‖ / (n + 1 : ℝ) ≤ 3 * (1 / (n + 1 : ℝ)) := by
        rw [mul_div_assoc]; gcongr
      _ ≤ 3 * (1 / (N + 1 : ℝ)) := by gcongr
      _ < 3 * (ε / 3) := by gcongr
      _ = ε := by ring
  have hconv : TendstoInDistribution F atTop G (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ aemeasurable_const) aemeasurable_const
      (ae_of_all _ fun _ ↦ hfn_tend)
  have hne (n : ℕ) : (Measure.dirac (0 : ℝ)).map (F n) ≠ (Measure.dirac (0 : ℝ)).map G := by
    intro heq
    have h1 := congrArg (fun ν : Measure (TauCeti.holomorphicFunctions (openDisk 1)) ↦
      ν {fn n}) heq
    rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul,
      Measure.dirac_apply_of_mem (Set.mem_singleton (fn n)),
      Measure.dirac_apply' _ (measurableSet_singleton (fn n))] at h1
    have hdiff : fn n ≠ g0 := fun hfg ↦ by
      have htc := congrArg (taylorCoeff 1) hfg
      have ht1 : taylorCoeff 1 (fn n) = 3 / (n + 1 : ℂ) := by
        simp [fn, taylorCoeff_of one_pos, iteratedDeriv_one]
      have ht0 : taylorCoeff 1 g0 = 0 := by simp [g0, taylorCoeff_of one_pos, iteratedDeriv_one]
      rw [ht1, ht0, div_eq_zero_iff] at htc
      rcases htc with h3 | hn
      · norm_num at h3
      · exact (by exact_mod_cast Nat.succ_ne_zero n : (n + 1 : ℂ) ≠ 0) hn
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hdiff.symm)] at h1
    exact one_ne_zero h1
  have hzc_g0 : zeroCountBall (1 / 2) (G 0) = 0 :=
    TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz ↦ by
      rw [HolomorphicFunctions.extend_apply _
        ⟨z, Metric.ball_subset_ball (by norm_num) hz⟩]
      simp [G, g0]
  have hzc_fn0 : zeroCountBall (1 / 2) (F 0 0) ≠ 0 := by
    have hz0 : (-1 / 3 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    have hana : AnalyticOnNhd ℂ (HolomorphicFunctions.extend (F 0 0))
        (Metric.closedBall 0 (1 / 2)) :=
      HolomorphicFunctions.analyticOnNhd_extend (Metric.closedBall_subset_ball (by norm_num)) _
    have hle := hana.meromorphicOn.analyticOrderNatAt_le_finsum_ball hz0
    have hev : HolomorphicFunctions.extend (F 0 0) =ᶠ[𝓝 (-1 / 3 : ℂ)]
        fun z : ℂ ↦ 1 + 3 * z := by
      filter_upwards [(openDisk 1).isOpen.mem_nhds
        (Metric.ball_subset_ball (by norm_num) hz0)] with z hz
      simp [F, fn, HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
    have hord1 : analyticOrderAt (fun z : ℂ ↦ 1 + 3 * z) (-1 / 3) = 1 :=
      AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop) (by norm_num)
        (by norm_num)
    have hord_pos : 0 < analyticOrderNatAt (HolomorphicFunctions.extend (F 0 0)) (-1 / 3) := by
      simp [analyticOrderNatAt, (analyticOrderAt_congr hev).trans hord1]
    exact (lt_of_lt_of_le hord_pos hle).ne'
  have hno : ∀ᵐ ω ∂(Measure.dirac (0 : ℝ)), ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2),
      HolomorphicFunctions.extend (G ω) z ≠ 0 := ae_of_all _ fun ω z hz ↦ by
    have hz1 : z ∈ openDisk 1 :=
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))) hz
    simp [G, g0, HolomorphicFunctions.extend_apply _ ⟨z, hz1⟩, one_ne_zero]
  exact ⟨F, G, hne, by rw [hzc_g0]; exact hzc_fn0, hconv,
    tendstoInDistribution_zeroCountBall (by norm_num) hconv hno⟩

/-- **Boundary-zero sharpness witness**: non-vanishing on `Metric.sphere 0 s` cannot be dropped
from `PaperLib.ProbabilityTheory.tendstoInDistribution_zeroCountBall`. On `(ℝ, Measure.dirac 0)`
with `r = 2` and `s = 1`, `F n _ z := z - (1 - 1 / (n + 2))` converges in distribution to
`G _ z := z - 1`, yet `zeroCountBall 1 (F n 0) = 1` for every `n` while
`zeroCountBall 1 (G 0) = 0`. -/
theorem exists_boundary_zero_not_tendstoInDistribution_zeroCountBall :
    ∃ (F : ℕ → ℝ → TauCeti.holomorphicFunctions (openDisk 2))
      (G : ℝ → TauCeti.holomorphicFunctions (openDisk 2)),
      TendstoInDistribution F atTop G (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) ∧
      (∀ n ω, zeroCountBall 1 (F n ω) = 1) ∧
      (∀ ω, zeroCountBall 1 (G ω) = 0) ∧
      ¬ TendstoInDistribution (fun n ↦ zeroCountBall 1 ∘ F n) atTop
        (zeroCountBall 1 ∘ G) (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) := by
  let fn (n : ℕ) : TauCeti.holomorphicFunctions (openDisk 2) :=
    TauCeti.HolomorphicFunctions.of (openDisk 2)
      (fun z : ℂ ↦ z - (1 - 1 / (n + 2 : ℂ))) (Differentiable.differentiableOn <| by fun_prop)
  let g0 : TauCeti.holomorphicFunctions (openDisk 2) :=
    TauCeti.HolomorphicFunctions.of (openDisk 2)
      (fun z : ℂ ↦ z - 1) (Differentiable.differentiableOn <| by fun_prop)
  let F : ℕ → ℝ → TauCeti.holomorphicFunctions (openDisk 2) := fun n _ ↦ fn n
  let G : ℝ → TauCeti.holomorphicFunctions (openDisk 2) := fun _ ↦ g0
  have hfn_tend : Tendsto fn atTop (𝓝 g0) := by
    refine tendsto_holomorphic_of_tendstoLocallyUniformlyOn fun K hK_sub _ ↦ ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    simp only [fn, g0, HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩,
      HolomorphicFunctions.of_apply, Complex.dist_eq]
    rw [show (z - 1) - (z - (1 - 1 / (n + 2 : ℂ))) = -(1 / (n + 2 : ℂ)) by ring,
      norm_neg, norm_div, norm_one,
      show ‖(n + 2 : ℂ)‖ = (n + 2 : ℝ) by simpa using Complex.norm_natCast (n + 2)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : N + 1 ≤ n + 2))).trans_lt hN
  have hconv : TendstoInDistribution F atTop G (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ aemeasurable_const) aemeasurable_const
      (ae_of_all _ fun _ ↦ hfn_tend)
  have hG_zc (ω : ℝ) : zeroCountBall 1 (G ω) = 0 := by
    refine TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz ↦ ?_
    have hz2 : z ∈ openDisk 2 := Metric.ball_subset_ball (by norm_num) hz
    simp only [G, g0, HolomorphicFunctions.extend_apply _ ⟨z, hz2⟩]
    intro h0
    have hz1 : z = 1 := sub_eq_zero.mp (by simpa using h0)
    rw [hz1, Metric.mem_ball, dist_zero_right, norm_one] at hz
    exact lt_irrefl (1 : ℝ) hz
  have hF_zc (n : ℕ) (ω : ℝ) : zeroCountBall 1 (F n ω) = 1 := by
    let zₙ : ℂ := 1 - 1 / (n + 2 : ℂ)
    have hzₙ_mem : zₙ ∈ Metric.ball (0 : ℂ) 1 := by
      have hzₙ_real : zₙ = ((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [Metric.mem_ball, dist_zero_right, hzₙ_real, Complex.norm_real, Real.norm_of_nonneg]
      · linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
      · linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 2) (by positivity)]
    have hev : HolomorphicFunctions.extend (F n ω) =ᶠ[𝓝 zₙ] fun z : ℂ ↦ z - zₙ := by
      filter_upwards [(openDisk 2).isOpen.mem_nhds
        (Metric.ball_subset_ball (by norm_num) hzₙ_mem)] with z hz
      simp [F, fn, HolomorphicFunctions.extend_apply _ ⟨z, hz⟩, zₙ]
    have hord1 : analyticOrderNatAt (HolomorphicFunctions.extend (F n ω)) zₙ = 1 := by
      have hord : analyticOrderAt (fun z : ℂ ↦ z - zₙ) zₙ = 1 :=
        AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop)
          (sub_self zₙ) (by simp)
      simp [analyticOrderNatAt, (analyticOrderAt_congr hev).trans hord]
    rw [zeroCountBall, finsum_mem_eq_sum_of_subset _ (t := ({zₙ} : Finset ℂ))
      (fun z hzd ↦ by
        by_contra hne
        have hfz : HolomorphicFunctions.extend (F n ω) z = 0 := by
          by_contra hnz
          exact hzd.2 (by simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hnz)])
        have hz2 : z ∈ openDisk 2 := Metric.ball_subset_ball (by norm_num) hzd.1
        simp only [F, fn, HolomorphicFunctions.extend_apply _ ⟨z, hz2⟩,
          HolomorphicFunctions.of_apply] at hfz
        exact hne (Finset.mem_singleton.mpr (sub_eq_zero.mp hfz)))
      (fun z hz ↦ by simp [Finset.mem_singleton.mp hz, hzₙ_mem]),
      Finset.sum_singleton, hord1]
  refine ⟨F, G, hconv, hF_zc, hG_zc, fun hbad ↦ ?_⟩
  have h1 (n : ℕ) : (⟨(Measure.dirac (0 : ℝ)).map (zeroCountBall 1 ∘ F n),
      inferInstance⟩ : ProbabilityMeasure ℕ) = (Measure.dirac (1 : ℕ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [show (zeroCountBall 1 ∘ F n) = fun _ : ℝ ↦ (1 : ℕ) from funext (hF_zc n)]; simp
  have h0 : (⟨(Measure.dirac (0 : ℝ)).map (zeroCountBall 1 ∘ G), inferInstance⟩ :
      ProbabilityMeasure ℕ) = (Measure.dirac (0 : ℕ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [show (zeroCountBall 1 ∘ G) = fun _ : ℝ ↦ (0 : ℕ) from funext hG_zc]; simp
  have ht' : Tendsto (fun _ : ℕ ↦ (Measure.dirac (1 : ℕ)).toProbabilityMeasure) atTop
      (𝓝 (Measure.dirac (0 : ℕ)).toProbabilityMeasure) := by
    rw [← h0]; exact hbad.tendsto.congr fun n ↦ h1 n
  have heq_meas := congrArg (fun ν : ProbabilityMeasure ℕ ↦ (ν : Measure ℕ) {1})
    (tendsto_nhds_unique tendsto_const_nhds ht')
  simp at heq_meas

end Witnesses

end PaperLib.ProbabilityTheory
