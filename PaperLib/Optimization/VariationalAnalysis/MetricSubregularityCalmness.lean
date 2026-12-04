/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.AsymptoticConic.DualNorm
public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import PaperLib.Optimization.VariationalAnalysis.NormDistanceSubdiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Metric Subregularity, Set-Valued Calmness, and Global Exact Penalization

Equivalence between metric subregularity of a set-valued mapping and calmness of its inverse
(Dontchev--Rockafellar), closed-ball characterizations in proper normed spaces, reduction of
constrained set-inclusion multifunctions to product and scalar distance-level multifunctions, and
a global exact penalty theorem for constrained optimization under metric subregularity or
equivalently calmness of the distance-level mapping.

All results are proved under standard Lean axioms.

## Main declarations

* `VariationalAnalysis.IsSetValuedCalmWithAt`, `VariationalAnalysis.IsSetValuedCalmAt`,
  `VariationalAnalysis.isSetValuedCalmWithAt_iff_ball`,
  `VariationalAnalysis.isSetValuedCalmWithAt_iff_subset_add_closedBall`: calmness of set-valued
  mappings on pseudometric spaces and its closed-ball inclusion form in proper normed spaces.
* `VariationalAnalysis.isMetricallySubregularWithAt_iff_isSetValuedCalmWithAt_inv`,
  `VariationalAnalysis.isMetricallySubregularAt_iff_isSetValuedCalmAt_inv`: equivalence between
  metric subregularity of `H` at `(xBar, yBar)` and calmness of `SetValuedMap.inv H` at
  `(yBar, xBar)`.
* `VariationalAnalysis.constrainedSubMap`, `VariationalAnalysis.prodSubMap`,
  `VariationalAnalysis.inv_constrainedSubMap_zero`,
  `VariationalAnalysis.infDist_zero_constrainedSubMap`,
  `VariationalAnalysis.isMetricallySubregularWithAt_constrainedSubMap_of_prodSubMap`:
  constrained set-inclusion multifunction, its distance formula, and implication from the product
  mapping.
* `VariationalAnalysis.distLevelMap`, `VariationalAnalysis.distLevelMap_zero`,
  `VariationalAnalysis.isSetValuedCalmAt_distLevelMap_iff_isMetricallySubregularAt`: scalar
  distance-level multifunction for an arbitrary definite seminorm and equivalence of its calmness
  with metric subregularity of the constrained inclusion mapping.
* `VariationalAnalysis.IsGlobalExactPenalty`,
  `VariationalAnalysis.exists_globalExactPenalty_of_isMetricallySubregularAt`,
  `VariationalAnalysis.exists_globalExactPenalty_of_isMetricallySubregularAt_cocompact`,
  `VariationalAnalysis.exists_globalExactPenalty_of_isSetValuedCalmAt_distLevelMap`: global exact
  penalization of constrained minimization problems under coercivity or compactness and metric
  subregularity at every global minimizer.
* `VariationalAnalysis.globalExactPenalty_linear_witness`,
  `VariationalAnalysis.not_globalExactPenalty_quadratic_sharpness`: concrete two-dimensional
  non-vacuity witness and one-dimensional sharpness counterexample when metric subregularity fails.
-/

public section
noncomputable section

open Filter Set Topology
open scoped NNReal Pointwise

namespace VariationalAnalysis

/-! ### Set-valued mapping calmness and equivalence with metric subregularity -/

section SetValuedCalmness

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A set-valued mapping `S : Y → Set X` is *calm at `yBar` for `xBar` with constant `κ`* if
`xBar ∈ S yBar`, `0 ≤ κ`, and there exists a neighborhood `U ∈ 𝓝 xBar` such that
`Metric.infDist x (S yBar) ≤ κ * dist y yBar` for all `y : Y` and all `x ∈ S y ∩ U`. -/
def IsSetValuedCalmWithAt (S : Y → Set X) (yBar : Y) (xBar : X) (κ : ℝ) : Prop :=
  xBar ∈ S yBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar,
    ∀ y : Y, ∀ x ∈ S y ∩ U, Metric.infDist x (S yBar) ≤ κ * dist y yBar

/-- Definitional equality for `VariationalAnalysis.IsSetValuedCalmWithAt`. -/
theorem isSetValuedCalmWithAt_def (S : Y → Set X) (yBar : Y) (xBar : X) (κ : ℝ) :
    IsSetValuedCalmWithAt S yBar xBar κ =
      (xBar ∈ S yBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar,
        ∀ y : Y, ∀ x ∈ S y ∩ U, Metric.infDist x (S yBar) ≤ κ * dist y yBar) := by
  rw [IsSetValuedCalmWithAt]

/-- Characterization of `VariationalAnalysis.IsSetValuedCalmWithAt`. -/
@[simp, grind =]
theorem isSetValuedCalmWithAt_iff {S : Y → Set X} {yBar : Y} {xBar : X} {κ : ℝ} :
    IsSetValuedCalmWithAt S yBar xBar κ ↔
      xBar ∈ S yBar ∧ 0 ≤ κ ∧ ∃ U ∈ 𝓝 xBar,
        ∀ y : Y, ∀ x ∈ S y ∩ U, Metric.infDist x (S yBar) ≤ κ * dist y yBar := by
  rw [isSetValuedCalmWithAt_def]

/-- Open-ball characterization of `VariationalAnalysis.IsSetValuedCalmWithAt`. -/
theorem isSetValuedCalmWithAt_iff_ball {S : Y → Set X} {yBar : Y} {xBar : X} {κ : ℝ} :
    IsSetValuedCalmWithAt S yBar xBar κ ↔
      xBar ∈ S yBar ∧ 0 ≤ κ ∧ ∃ δ > 0,
        ∀ y : Y, ∀ x ∈ S y ∩ Metric.ball xBar δ, Metric.infDist x (S yBar) ≤ κ * dist y yBar := by
  rw [isSetValuedCalmWithAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, hcalm⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨δ, hδ, fun y x hx ↦ hcalm y x ⟨hx.1, hsub hx.2⟩⟩
  · rintro ⟨δ, hδ, hcalm⟩
    exact ⟨Metric.ball xBar δ, Metric.ball_mem_nhds xBar hδ, hcalm⟩

/-- Monotonicity of `VariationalAnalysis.IsSetValuedCalmWithAt` in the calmness constant. -/
theorem IsSetValuedCalmWithAt.mono_const {S : Y → Set X} {yBar : Y} {xBar : X} {κ₁ κ₂ : ℝ}
    (h : IsSetValuedCalmWithAt S yBar xBar κ₁) (hκ : κ₁ ≤ κ₂) :
    IsSetValuedCalmWithAt S yBar xBar κ₂ := by
  obtain ⟨hxBar, hκ₁, U, hU, hcalm⟩ := isSetValuedCalmWithAt_iff.mp h
  refine isSetValuedCalmWithAt_iff.mpr ⟨hxBar, hκ₁.trans hκ, U, hU, fun y x hx ↦ ?_⟩
  exact (hcalm y x hx).trans (mul_le_mul_of_nonneg_right hκ dist_nonneg)

/-- A set-valued mapping `S : Y → Set X` is *calm at `yBar` for `xBar`* if it is calm at `yBar`
for `xBar` with some constant `κ`. -/
def IsSetValuedCalmAt (S : Y → Set X) (yBar : Y) (xBar : X) : Prop :=
  ∃ κ : ℝ, IsSetValuedCalmWithAt S yBar xBar κ

/-- Definitional equality for `VariationalAnalysis.IsSetValuedCalmAt`. -/
theorem isSetValuedCalmAt_def (S : Y → Set X) (yBar : Y) (xBar : X) :
    IsSetValuedCalmAt S yBar xBar = ∃ κ : ℝ, IsSetValuedCalmWithAt S yBar xBar κ := by
  rw [IsSetValuedCalmAt]

/-- Characterization of `VariationalAnalysis.IsSetValuedCalmAt`. -/
@[simp, grind =]
theorem isSetValuedCalmAt_iff {S : Y → Set X} {yBar : Y} {xBar : X} :
    IsSetValuedCalmAt S yBar xBar ↔ ∃ κ : ℝ, IsSetValuedCalmWithAt S yBar xBar κ := by
  rw [isSetValuedCalmAt_def]

/-- Equivalence between metric subregularity of `H` at `(xBar, yBar)` with constant `κ` and
calmness of its inverse `SetValuedMap.inv H` at `(yBar, xBar)` with the same constant `κ`. -/
theorem isMetricallySubregularWithAt_iff_isSetValuedCalmWithAt_inv {H : X → Set Y}
    {xBar : X} {yBar : Y} {κ : ℝ} :
    IsMetricallySubregularWithAt H xBar yBar κ ↔
      IsSetValuedCalmWithAt (SetValuedMap.inv H) yBar xBar κ := by
  rw [isMetricallySubregularWithAt_iff, isSetValuedCalmWithAt_iff, SetValuedMap.mem_inv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hκ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hU, hreg⟩
    refine ⟨U, hU, fun y x hx ↦ ?_⟩
    have hy : y ∈ H x := SetValuedMap.mem_inv_iff.mp hx.1
    calc Metric.infDist x (SetValuedMap.inv H yBar)
        ≤ κ * Metric.infDist yBar (H x) := hreg x hx.2 ⟨y, hy⟩
      _ ≤ κ * dist yBar y := mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) hκ
      _ = κ * dist y yBar := by rw [dist_comm]
  · rintro ⟨U, hU, hcalm⟩
    refine ⟨U, hU, fun x hx hHx ↦ ?_⟩
    rcases hκ.eq_or_lt with rfl | hκ_pos
    · obtain ⟨y, hy⟩ := hHx
      simpa using hcalm y x ⟨SetValuedMap.mem_inv_iff.mpr hy, hx⟩
    · rw [← div_le_iff₀' hκ_pos]
      refine (Metric.le_infDist hHx).mpr fun y hy ↦ ?_
      rw [div_le_iff₀' hκ_pos, dist_comm]
      exact hcalm y x ⟨SetValuedMap.mem_inv_iff.mpr hy, hx⟩

/-- Equivalence between metric subregularity of `H` at `(xBar, yBar)` and calmness of its inverse
`SetValuedMap.inv H` at `(yBar, xBar)`. -/
theorem isMetricallySubregularAt_iff_isSetValuedCalmAt_inv {H : X → Set Y} {xBar : X} {yBar : Y} :
    IsMetricallySubregularAt H xBar yBar ↔
      IsSetValuedCalmAt (SetValuedMap.inv H) yBar xBar := by
  rw [isMetricallySubregularAt_iff, isSetValuedCalmAt_iff]
  exact exists_congr fun _ ↦ isMetricallySubregularWithAt_iff_isSetValuedCalmWithAt_inv

end SetValuedCalmness

section NormedCalmness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [PseudoMetricSpace Y]

/-- Closed-ball inclusion characterization of calmness in a proper real normed space when
`S yBar` is closed. -/
theorem isSetValuedCalmWithAt_iff_subset_add_closedBall {S : Y → Set X} {yBar : Y} {xBar : X}
    {κ : ℝ} (hS_cl : IsClosed (S yBar)) :
    IsSetValuedCalmWithAt S yBar xBar κ ↔
      xBar ∈ S yBar ∧ 0 ≤ κ ∧ ∃ δ > 0,
        ∀ y : Y, S y ∩ Metric.ball xBar δ ⊆
          S yBar + (κ * dist y yBar) • Metric.closedBall (0 : X) 1 := by
  rw [isSetValuedCalmWithAt_iff_ball]
  refine and_congr_right fun hxBar ↦ and_congr_right fun hκ ↦ ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, hcalm⟩
    refine ⟨δ, hδ, fun y x hx ↦ ?_⟩
    have hle : Metric.infDist x (S yBar) ≤ κ * dist y yBar := hcalm y x hx
    obtain ⟨z, hz, hdist⟩ := hS_cl.exists_infDist_eq_dist ⟨xBar, hxBar⟩ x
    have hnorm : ‖x - z‖ ≤ κ * dist y yBar := by
      rwa [← dist_eq_norm, ← hdist]
    have hr_nonneg : 0 ≤ κ * dist y yBar := mul_nonneg hκ dist_nonneg
    rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
    · have hxz : x = z := by
        have h0 : ‖x - z‖ = 0 := le_antisymm (hr0 ▸ hnorm) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      refine ⟨z, hz, 0, ?_, by simp [hxz]⟩
      refine ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    · set r := κ * dist y yBar
      refine ⟨z, hz, r • (r⁻¹ • (x - z)), ?_, ?_⟩
      · refine ⟨r⁻¹ • (x - z), ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        calc r⁻¹ * ‖x - z‖ ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hr_pos.le)
          _ = 1 := inv_mul_cancel₀ hr_pos.ne'
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  · rintro ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun y x hx ↦ ?_⟩
    rcases hsub y hx with ⟨z, hz, v, ⟨w, hw, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hr_nonneg : 0 ≤ κ * dist y yBar := mul_nonneg hκ dist_nonneg
    calc Metric.infDist (z + (κ * dist y yBar) • w) (S yBar)
        ≤ dist (z + (κ * dist y yBar) • w) z := Metric.infDist_le_dist_of_mem hz
      _ = ‖(κ * dist y yBar) • w‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = |κ * dist y yBar| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = (κ * dist y yBar) * ‖w‖ := by rw [abs_of_nonneg hr_nonneg]
      _ ≤ (κ * dist y yBar) * 1 := mul_le_mul_of_nonneg_left hw hr_nonneg
      _ = κ * dist y yBar := mul_one _

end NormedCalmness

/-! ### Constrained set-inclusion, product, and scalar distance-level multifunctions -/

section ConstrainedSubMap

variable {X Y : Type*}

/-- The constrained set-inclusion multifunction associated with domain constraint `x ∈ M` and
inclusion `g x ∈ K`, mapping `x ∈ M` to `g x - K` and `x ∉ M` to `∅`. -/
def constrainedSubMap [AddGroup Y] (M : Set X) (g : X → Y) (K : Set Y) : X → Set Y :=
  fun x ↦ {y : Y | x ∈ M ∧ ∃ k ∈ K, y = g x - k}

/-- Definitional equality for `VariationalAnalysis.constrainedSubMap`. -/
theorem constrainedSubMap_def [AddGroup Y] (M : Set X) (g : X → Y) (K : Set Y) :
    constrainedSubMap M g K = fun x ↦ {y : Y | x ∈ M ∧ ∃ k ∈ K, y = g x - k} := by rfl

/-- Membership characterization for `VariationalAnalysis.constrainedSubMap`. -/
@[simp, grind =]
theorem mem_constrainedSubMap_iff [AddGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {x : X} {y : Y} :
    y ∈ constrainedSubMap M g K x ↔ x ∈ M ∧ ∃ k ∈ K, y = g x - k := by
  rw [constrainedSubMap_def]; rfl

/-- Value of `VariationalAnalysis.constrainedSubMap` at a point `x ∈ M`. -/
theorem constrainedSubMap_of_mem [AddGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {x : X} (hx : x ∈ M) :
    constrainedSubMap M g K x = (fun k ↦ g x - k) '' K := by
  ext y
  simp [hx, eq_comm]

/-- Value of `VariationalAnalysis.constrainedSubMap` at a point `x ∉ M`. -/
theorem constrainedSubMap_of_notMem [AddGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {x : X} (hx : x ∉ M) :
    constrainedSubMap M g K x = ∅ := by
  ext y
  simp [hx]

/-- The zero preimage of `VariationalAnalysis.constrainedSubMap` is the feasible set
`M ∩ g ⁻¹' K`. -/
theorem inv_constrainedSubMap_zero [AddGroup Y] (M : Set X) (g : X → Y) (K : Set Y) :
    SetValuedMap.inv (constrainedSubMap M g K) 0 = M ∩ g ⁻¹' K := by
  ext x
  simp only [SetValuedMap.mem_inv_iff, mem_constrainedSubMap_iff, Set.mem_inter_iff,
    Set.mem_preimage]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk, h0⟩
    have hgk : g x = k := sub_eq_zero.mp h0.symm
    exact hgk ▸ hk
  · intro hgx
    exact ⟨g x, hgx, (sub_self (g x)).symm⟩

/-- Distance from `0` to `constrainedSubMap M g K x` equals `Metric.infDist (g x) K` whenever
`x ∈ M`. -/
theorem infDist_zero_constrainedSubMap [NormedAddCommGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {x : X} (hx : x ∈ M) :
    Metric.infDist (0 : Y) (constrainedSubMap M g K x) = Metric.infDist (g x) K := by
  by_cases hK : K.Nonempty
  · have hne : (constrainedSubMap M g K x).Nonempty := by
      obtain ⟨k, hk⟩ := hK
      exact ⟨g x - k, mem_constrainedSubMap_iff.mpr ⟨hx, k, hk, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hK).mpr fun k hk ↦ ?_
      have hmem : g x - k ∈ constrainedSubMap M g K x :=
        mem_constrainedSubMap_iff.mpr ⟨hx, k, hk, rfl⟩
      calc Metric.infDist (0 : Y) (constrainedSubMap M g K x)
          ≤ dist (0 : Y) (g x - k) := Metric.infDist_le_dist_of_mem hmem
        _ = dist (g x) k := by rw [dist_zero_left, dist_eq_norm]
    · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
      obtain ⟨_, k, hk, rfl⟩ := mem_constrainedSubMap_iff.mp hy
      calc Metric.infDist (g x) K
          ≤ dist (g x) k := Metric.infDist_le_dist_of_mem hk
        _ = dist (0 : Y) (g x - k) := by rw [dist_zero_left, dist_eq_norm]
  · rw [Set.not_nonempty_iff_eq_empty.mp hK, constrainedSubMap_of_mem hx, Set.image_empty,
      Metric.infDist_empty, Metric.infDist_empty]

/-- Product-space inclusion multifunction `x ↦ (g x, x) - (K × M)` valued in `WithLp 2 (Y × X)`. -/
def prodSubMap [AddGroup X] [AddGroup Y] (M : Set X) (g : X → Y) (K : Set Y) :
    X → Set (WithLp 2 (Y × X)) :=
  fun x ↦ {z | ∃ k ∈ K, ∃ m ∈ M, z = WithLp.toLp 2 (g x - k, x - m)}

/-- Definitional equality for `VariationalAnalysis.prodSubMap`. -/
theorem prodSubMap_def [AddGroup X] [AddGroup Y] (M : Set X) (g : X → Y) (K : Set Y) :
    prodSubMap M g K = fun x ↦ {z | ∃ k ∈ K, ∃ m ∈ M, z = WithLp.toLp 2 (g x - k, x - m)} := by rfl

/-- Membership characterization for `VariationalAnalysis.prodSubMap`. -/
@[simp, grind =]
theorem mem_prodSubMap_iff [AddGroup X] [AddGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {x : X} {z : WithLp 2 (Y × X)} :
    z ∈ prodSubMap M g K x ↔ ∃ k ∈ K, ∃ m ∈ M, z = WithLp.toLp 2 (g x - k, x - m) := by
  rw [prodSubMap_def]; rfl

/-- The zero preimage of `VariationalAnalysis.prodSubMap` is the feasible set `M ∩ g ⁻¹' K`. -/
theorem inv_prodSubMap_zero [AddCommGroup X] [AddCommGroup Y] (M : Set X) (g : X → Y) (K : Set Y) :
    SetValuedMap.inv (prodSubMap M g K) 0 = M ∩ g ⁻¹' K := by
  ext x
  simp only [SetValuedMap.mem_inv_iff, mem_prodSubMap_iff, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨k, hk, m, hm, h0⟩
    have h := congrArg WithLp.ofLp h0
    simp only [WithLp.ofLp_zero, Prod.zero_eq_mk, Prod.mk.injEq] at h
    exact ⟨(sub_eq_zero.mp h.2.symm) ▸ hm, (sub_eq_zero.mp h.1.symm) ▸ hk⟩
  · rintro ⟨hxM, hgxK⟩
    refine ⟨g x, hgxK, x, hxM, ?_⟩
    apply WithLp.ofLp_injective
    simp [Prod.zero_eq_mk]

/-- Metric subregularity of the product multifunction `prodSubMap M g K` at `(xBar, 0)` with
constant `κ` implies metric subregularity of `constrainedSubMap M g K` at `(xBar, 0)` with the
same constant `κ`. -/
theorem isMetricallySubregularWithAt_constrainedSubMap_of_prodSubMap
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {xBar : X} {κ : ℝ}
    (h : IsMetricallySubregularWithAt (prodSubMap M g K) xBar 0 κ) :
    IsMetricallySubregularWithAt (constrainedSubMap M g K) xBar 0 κ := by
  obtain ⟨h0, hκ, U, hU, hreg⟩ := isMetricallySubregularWithAt_iff.mp h
  have hxBar_mem : xBar ∈ M ∩ g ⁻¹' K := by
    rw [← inv_prodSubMap_zero M g K]
    exact SetValuedMap.mem_inv_iff.mpr h0
  refine isMetricallySubregularWithAt_iff.mpr ⟨?_, hκ, U, hU, ?_⟩
  · exact SetValuedMap.mem_inv_iff.mp (by rwa [inv_constrainedSubMap_zero])
  · intro x hx hne
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hxM, k₀, hk₀, _⟩ := mem_constrainedSubMap_iff.mp hy
    have hprod_ne : (prodSubMap M g K x).Nonempty :=
      ⟨WithLp.toLp 2 (g x - k₀, x - x), k₀, hk₀, x, hxM, rfl⟩
    have hdist_le :
        Metric.infDist (0 : WithLp 2 (Y × X)) (prodSubMap M g K x) ≤ Metric.infDist (g x) K := by
      refine (Metric.le_infDist ⟨k₀, hk₀⟩).mpr fun k hk ↦ ?_
      have hmem : WithLp.toLp 2 (g x - k, (0 : X)) ∈ prodSubMap M g K x := by
        refine ⟨k, hk, x, hxM, ?_⟩
        rw [sub_self]
      calc Metric.infDist (0 : WithLp 2 (Y × X)) (prodSubMap M g K x)
          ≤ dist (0 : WithLp 2 (Y × X)) (WithLp.toLp 2 (g x - k, (0 : X))) :=
            Metric.infDist_le_dist_of_mem hmem
        _ = ‖WithLp.toLp 2 (g x - k, (0 : X))‖ := dist_zero_left _
        _ = ‖g x - k‖ := by
            rw [WithLp.prod_norm_eq_of_L2]
            simp [Real.sqrt_sq (norm_nonneg _)]
        _ = dist (g x) k := (dist_eq_norm (g x) k).symm
    calc Metric.infDist x (SetValuedMap.inv (constrainedSubMap M g K) 0)
        = Metric.infDist x (SetValuedMap.inv (prodSubMap M g K) 0) := by
          rw [inv_constrainedSubMap_zero, inv_prodSubMap_zero]
      _ ≤ κ * Metric.infDist (0 : WithLp 2 (Y × X)) (prodSubMap M g K x) :=
          hreg x hx hprod_ne
      _ ≤ κ * Metric.infDist (g x) K := mul_le_mul_of_nonneg_left hdist_le hκ
      _ = κ * Metric.infDist (0 : Y) (constrainedSubMap M g K x) := by
          rw [infDist_zero_constrainedSubMap hxM]

/-- Metric subregularity of `prodSubMap M g K` at `(xBar, 0)` implies metric subregularity of
`constrainedSubMap M g K` at `(xBar, 0)`. -/
theorem isMetricallySubregularAt_constrainedSubMap_of_prodSubMap
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {M : Set X} {g : X → Y} {K : Set Y}
    {xBar : X} (h : IsMetricallySubregularAt (prodSubMap M g K) xBar 0) :
    IsMetricallySubregularAt (constrainedSubMap M g K) xBar 0 := by
  obtain ⟨κ, hκ⟩ := isMetricallySubregularAt_iff.mp h
  exact isMetricallySubregularAt_iff.mpr
    ⟨κ, isMetricallySubregularWithAt_constrainedSubMap_of_prodSubMap hκ⟩

end ConstrainedSubMap

section DistLevelMapAlgebraic

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Scalar distance-level multifunction `τ ↦ {x ∈ M | normInfDist p K (g x) = τ}` associated with
a seminorm `p` and constraint system `x ∈ M`, `g x ∈ K`. -/
def distLevelMap (M : Set X) (g : X → Y) (p : Seminorm ℝ Y) (K : Set Y) : ℝ → Set X :=
  fun τ ↦ {x ∈ M | normInfDist p K (g x) = τ}

/-- Definitional equality for `VariationalAnalysis.distLevelMap`. -/
theorem distLevelMap_def (M : Set X) (g : X → Y) (p : Seminorm ℝ Y) (K : Set Y) :
    distLevelMap M g p K = fun τ ↦ {x ∈ M | normInfDist p K (g x) = τ} := by rfl

/-- Membership characterization for `VariationalAnalysis.distLevelMap`. -/
@[simp, grind =]
theorem mem_distLevelMap_iff {M : Set X} {g : X → Y} {p : Seminorm ℝ Y} {K : Set Y}
    {τ : ℝ} {x : X} :
    x ∈ distLevelMap M g p K τ ↔ x ∈ M ∧ normInfDist p K (g x) = τ := by
  rw [distLevelMap_def]; rfl

end DistLevelMapAlgebraic

section DistLevelMapNormed

variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At `τ = 0`, the distance-level multifunction equals the feasible set `M ∩ g ⁻¹' K` when `p`
is definite and `K` is closed and nonempty in a finite-dimensional real normed space. -/
theorem distLevelMap_zero [FiniteDimensional ℝ Y] {M : Set X} {g : X → Y} {p : Seminorm ℝ Y}
    {K : Set Y} (hp : PaperLib.Convex.IsDefiniteNorm p) (hK_cl : IsClosed K) (hK_ne : K.Nonempty) :
    distLevelMap M g p K 0 = M ∩ g ⁻¹' K := by
  ext x
  simp only [mem_distLevelMap_iff, Set.mem_inter_iff, Set.mem_preimage,
    normInfDist_eq_zero_iff hp hK_cl hK_ne]

private theorem normInfDist_equiv_infDist [FiniteDimensional ℝ Y] {p : Seminorm ℝ Y}
    (hp : PaperLib.Convex.IsDefiniteNorm p) {K : Set Y} (hK_ne : K.Nonempty) :
    ∃ c_l c_u : ℝ, 0 < c_l ∧ c_l ≤ c_u ∧
      ∀ y : Y, c_l * Metric.infDist y K ≤ normInfDist p K y ∧
        normInfDist p K y ≤ c_u * Metric.infDist y K := by
  obtain ⟨c_l, c_u, hcl, hlu, hbounds⟩ := exists_norm_equiv_bounds hp
  have hcu : 0 < c_u := hcl.trans_le hlu
  refine ⟨c_l, c_u, hcl, hlu, fun y ↦ ⟨?_, ?_⟩⟩
  · refine (le_normInfDist_iff hK_ne).mpr fun z hz ↦ ?_
    calc c_l * Metric.infDist y K
        ≤ c_l * dist y z := mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hz) hcl.le
      _ = c_l * ‖y - z‖ := by rw [dist_eq_norm]
      _ ≤ p (y - z) := (hbounds (y - z)).1
  · rw [← div_le_iff₀' hcu]
    refine (Metric.le_infDist hK_ne).mpr fun z hz ↦ ?_
    rw [div_le_iff₀' hcu, dist_eq_norm]
    exact (normInfDist_le_of_mem hz).trans (hbounds (y - z)).2

/-- Calmness of the scalar distance-level multifunction `distLevelMap M g p K` at `(0, xBar)` is
equivalent to metric subregularity of `constrainedSubMap M g K` at `(xBar, 0)` for any definite
seminorm `p` and closed nonempty set `K` in a finite-dimensional real normed space. -/
theorem isSetValuedCalmAt_distLevelMap_iff_isMetricallySubregularAt
    [PseudoMetricSpace X] [FiniteDimensional ℝ Y]
    {M : Set X} {g : X → Y} {p : Seminorm ℝ Y} {K : Set Y} {xBar : X}
    (hp : PaperLib.Convex.IsDefiniteNorm p) (hK_cl : IsClosed K) (hK_ne : K.Nonempty) :
    IsSetValuedCalmAt (distLevelMap M g p K) 0 xBar ↔
      IsMetricallySubregularAt (constrainedSubMap M g K) xBar 0 := by
  obtain ⟨c_l, c_u, hcl, hlu, hequiv⟩ := normInfDist_equiv_infDist hp hK_ne
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hzero : distLevelMap M g p K 0 = M ∩ g ⁻¹' K := distLevelMap_zero hp hK_cl hK_ne
  have hinv : SetValuedMap.inv (constrainedSubMap M g K) 0 = M ∩ g ⁻¹' K :=
    inv_constrainedSubMap_zero M g K
  constructor
  · intro hcalm
    obtain ⟨κ, hxBar, hκ, U, hU, hbound⟩ := isSetValuedCalmAt_iff.mp hcalm
    refine isMetricallySubregularAt_iff.mpr ⟨κ * c_u, ?_⟩
    refine isMetricallySubregularWithAt_iff.mpr ⟨?_, mul_nonneg hκ hcu.le, U, hU, ?_⟩
    · exact SetValuedMap.mem_inv_iff.mp (by rw [hinv, ← hzero]; exact hxBar)
    · intro x hx hne
      obtain ⟨y, hy⟩ := hne
      have hxM : x ∈ M := (mem_constrainedSubMap_iff.mp hy).1
      set τ := normInfDist p K (g x)
      have hτ_nonneg : 0 ≤ τ := normInfDist_nonneg p K (g x)
      have hmem : x ∈ distLevelMap M g p K τ ∩ U := ⟨⟨hxM, rfl⟩, hx⟩
      calc Metric.infDist x (SetValuedMap.inv (constrainedSubMap M g K) 0)
          = Metric.infDist x (distLevelMap M g p K 0) := by rw [hinv, hzero]
        _ ≤ κ * dist τ 0 := hbound τ x hmem
        _ = κ * τ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ_nonneg]
        _ ≤ κ * (c_u * Metric.infDist (g x) K) :=
            mul_le_mul_of_nonneg_left (hequiv (g x)).2 hκ
        _ = (κ * c_u) * Metric.infDist (0 : Y) (constrainedSubMap M g K x) := by
            rw [mul_assoc, infDist_zero_constrainedSubMap hxM]
  · intro hsubreg
    obtain ⟨κ, h0, hκ, U, hU, hbound⟩ := isMetricallySubregularAt_iff.mp hsubreg
    refine isSetValuedCalmAt_iff.mpr ⟨κ / c_l, ?_⟩
    refine isSetValuedCalmWithAt_iff.mpr ⟨?_, div_nonneg hκ hcl.le, U, hU, ?_⟩
    · rw [hzero, ← hinv]
      exact SetValuedMap.mem_inv_iff.mpr h0
    · intro τ x hx
      obtain ⟨⟨hxM, hτ⟩, hxU⟩ := hx
      obtain ⟨k₀, hk₀⟩ := hK_ne
      have hne : (constrainedSubMap M g K x).Nonempty :=
        ⟨g x - k₀, mem_constrainedSubMap_iff.mpr ⟨hxM, k₀, hk₀, rfl⟩⟩
      have hτ_nonneg : 0 ≤ τ := hτ ▸ normInfDist_nonneg p K (g x)
      have hdist_bound : Metric.infDist (g x) K ≤ τ / c_l := by
        rw [le_div_iff₀' hcl, ← hτ]
        exact (hequiv (g x)).1
      calc Metric.infDist x (distLevelMap M g p K 0)
          = Metric.infDist x (SetValuedMap.inv (constrainedSubMap M g K) 0) := by
            rw [hzero, hinv]
        _ ≤ κ * Metric.infDist (0 : Y) (constrainedSubMap M g K x) := hbound x hxU hne
        _ = κ * Metric.infDist (g x) K := by rw [infDist_zero_constrainedSubMap hxM]
        _ ≤ κ * (τ / c_l) := mul_le_mul_of_nonneg_left hdist_bound hκ
        _ = (κ / c_l) * τ := by ring
        _ = (κ / c_l) * dist τ 0 := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ_nonneg]

end DistLevelMapNormed

/-! ### Global exact penalty theorem under metric subregularity and calmness -/

section GlobalExactPenalty

variable {X : Type*}

/-- A penalty term `pen : X → ℝ` is a *global exact penalty* for minimizing `Θ` over `F ⊆ M` if
there exists `ρHat > 0` such that for every `ρ ≥ ρHat`, the set of global minimizers of
`z ↦ Θ z + ρ * pen z` over `M` coincides with the set of global minimizers of `Θ` over `F`. -/
def IsGlobalExactPenalty (Θ : X → ℝ) (M : Set X) (pen : X → ℝ) (F : Set X) : Prop :=
  ∃ ρHat : ℝ, 0 < ρHat ∧
    ∀ ρ ≥ ρHat, {x ∈ M | IsMinOn (fun z ↦ Θ z + ρ * pen z) M x} = {x ∈ F | IsMinOn Θ F x}

/-- Definitional equality for `VariationalAnalysis.IsGlobalExactPenalty`. -/
theorem isGlobalExactPenalty_def (Θ : X → ℝ) (M : Set X) (pen : X → ℝ) (F : Set X) :
    IsGlobalExactPenalty Θ M pen F =
      (∃ ρHat : ℝ, 0 < ρHat ∧
        ∀ ρ ≥ ρHat,
          {x ∈ M | IsMinOn (fun z ↦ Θ z + ρ * pen z) M x} = {x ∈ F | IsMinOn Θ F x}) := by
  rw [IsGlobalExactPenalty]

/-- Characterization of `VariationalAnalysis.IsGlobalExactPenalty`. -/
@[simp, grind =]
theorem isGlobalExactPenalty_iff {Θ : X → ℝ} {M : Set X} {pen : X → ℝ} {F : Set X} :
    IsGlobalExactPenalty Θ M pen F ↔
      ∃ ρHat : ℝ, 0 < ρHat ∧
        ∀ ρ ≥ ρHat,
          {x ∈ M | IsMinOn (fun z ↦ Θ z + ρ * pen z) M x} = {x ∈ F | IsMinOn Θ F x} := by
  rw [isGlobalExactPenalty_def]

private theorem isCompact_sublevel [TopologicalSpace X] {M : Set X} {Θ : X → ℝ}
    (hM_cl : IsClosed M) (hΘ_cont : ContinuousOn Θ M)
    (hcoerc : Tendsto Θ (Filter.cocompact X ⊓ Filter.principal M) Filter.atTop ∨ IsCompact M)
    (c : ℝ) :
    IsCompact {x ∈ M | Θ x ≤ c} := by
  have hcl : IsClosed {x ∈ M | Θ x ≤ c} :=
    hΘ_cont.preimage_isClosed_of_isClosed hM_cl isClosed_Iic
  rcases hcoerc with hcoerc | hM_comp
  · have hev : ∀ᶠ x in Filter.cocompact X ⊓ Filter.principal M, c < Θ x :=
      hcoerc.eventually (Filter.eventually_gt_atTop c)
    rw [Filter.Eventually, Filter.mem_inf_principal] at hev
    obtain ⟨L, hL_comp, hL_sub⟩ := Filter.mem_cocompact.mp hev
    refine hL_comp.of_isClosed_subset hcl fun x hx ↦ ?_
    by_contra hxL
    exact not_lt.mpr hx.2 (hL_sub hxL hx.1)
  · exact hM_comp.of_isClosed_subset hcl fun _ hx ↦ hx.1

/-- Global exact penalty theorem under metric subregularity: if `M` and `K` are closed, `g` and
`Θ` are continuous on `M`, `Θ` is coercive on `M` (or `M` is compact), the feasible set
`F = M ∩ g ⁻¹' K` is nonempty, and at every global minimizer of `Θ` on `F`, `Θ` is locally
Lipschitz and `constrainedSubMap M g K` is metrically subregular for `0`, then
`x ↦ normInfDist p K (g x)` is a global exact penalty for any definite seminorm `p`. -/
theorem exists_globalExactPenalty_of_isMetricallySubregularAt
    {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {p : Seminorm ℝ Y} (hp : PaperLib.Convex.IsDefiniteNorm p)
    {M : Set X} (hM_cl : IsClosed M)
    {K : Set Y} (hK_cl : IsClosed K) (hK_ne : K.Nonempty)
    {g : X → Y} (hg : ContinuousOn g M)
    {Θ : X → ℝ} (hΘ_cont : ContinuousOn Θ M)
    (hΘ_lip : ∀ x ∈ {x ∈ M ∩ g ⁻¹' K | IsMinOn Θ (M ∩ g ⁻¹' K) x},
      ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L Θ U)
    (hF_ne : (M ∩ g ⁻¹' K).Nonempty)
    (hcoerc : Tendsto Θ (Filter.cocompact X ⊓ Filter.principal M) Filter.atTop ∨ IsCompact M)
    (hsubreg : ∀ x ∈ {x ∈ M ∩ g ⁻¹' K | IsMinOn Θ (M ∩ g ⁻¹' K) x},
      IsMetricallySubregularAt (constrainedSubMap M g K) x 0) :
    IsGlobalExactPenalty Θ M (fun x ↦ normInfDist p K (g x)) (M ∩ g ⁻¹' K) := by
  classical
  set F : Set X := M ∩ g ⁻¹' K
  set SStar : Set X := {x ∈ F | IsMinOn Θ F x}
  set pen : X → ℝ := fun x ↦ normInfDist p K (g x)
  have hF_cl : IsClosed F := hg.preimage_isClosed_of_isClosed hM_cl hK_cl
  -- Step 1: Compactness of sublevel sets and attainment of the minimum on F
  obtain ⟨x₀, hx₀⟩ := hF_ne
  have hΩ₀_comp : IsCompact {x ∈ M | Θ x ≤ Θ x₀} :=
    isCompact_sublevel hM_cl hΘ_cont hcoerc (Θ x₀)
  have hF₀_comp : IsCompact (F ∩ {x ∈ M | Θ x ≤ Θ x₀}) := hΩ₀_comp.inter_left hF_cl
  have hF₀_ne : (F ∩ {x ∈ M | Θ x ≤ Θ x₀}).Nonempty := ⟨x₀, hx₀, hx₀.1, le_rfl⟩
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ :=
    hF₀_comp.exists_isMinOn hF₀_ne (hΘ_cont.mono fun _ hx ↦ hx.1.1)
  have hxMin_SStar : xMin ∈ SStar := by
    refine ⟨hxMin_mem.1, fun x hxF ↦ ?_⟩
    by_cases hle : Θ x ≤ Θ x₀
    · exact hxMin_min ⟨hxF, hxF.1, hle⟩
    · exact (hxMin_min ⟨hx₀, hx₀.1, le_rfl⟩).trans (le_of_not_ge hle)
  set vStar : ℝ := Θ xMin
  have hSStar_eq : SStar = F ∩ {x ∈ M | Θ x ≤ vStar} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, hx.1.1, hx.2 hxMin_mem.1⟩
    · rintro ⟨hxF, _, hle⟩
      exact ⟨hxF, fun z hzF ↦ hle.trans (hxMin_SStar.2 hzF)⟩
  have hΩStar_cl : IsClosed {x ∈ M | Θ x ≤ vStar} :=
    hΘ_cont.preimage_isClosed_of_isClosed hM_cl isClosed_Iic
  have hΩStar_comp : IsCompact {x ∈ M | Θ x ≤ vStar} :=
    isCompact_sublevel hM_cl hΘ_cont hcoerc vStar
  have hSStar_comp : IsCompact SStar := by
    rw [hSStar_eq]
    exact hΩStar_comp.inter_left hF_cl
  have hΘ_eq_vStar : ∀ x ∈ SStar, Θ x = vStar := fun x hx ↦
    le_antisymm (hx.2 hxMin_mem.1) (hxMin_SStar.2 hx.1)
  -- Step 2: Norm equivalence bounds and continuity of the penalty on M
  obtain ⟨c_l, _, hcl, _, hequiv⟩ := normInfDist_equiv_infDist hp hK_ne
  have hpen_cont : ContinuousOn pen M := (continuous_normInfDist p K).comp_continuousOn hg
  -- Step 3: Local exactness neighborhood around every minimizer in SStar
  have hlocal : ∀ z : SStar, ∃ r > (0 : ℝ), ∃ ρLoc > (0 : ℝ),
      ∀ ρ ≥ ρLoc, ∀ x ∈ M ∩ Metric.ball z.1 r, g x ∉ K → vStar < Θ x + ρ * pen x := by
    intro z
    obtain ⟨L, U₁, hU₁, hLip⟩ := hΘ_lip z.1 z.2
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨κ, _, hκ, U₂, hU₂, hreg⟩ := isMetricallySubregularAt_iff.mp (hsubreg z.1 z.2)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, (L : ℝ) * κ / c_l + 1,
      by positivity, fun ρ hρ x hx hgxK ↦ ?_⟩
    have hxM : x ∈ M := hx.1
    have hxball : x ∈ Metric.ball z.1 (min (δ₁ / 2) δ₂) := hx.2
    have hdist_xz : dist x z.1 < min (δ₁ / 2) δ₂ := Metric.mem_ball.mp hxball
    have hxU₁ : x ∈ U₁ := hball₁ (Metric.mem_ball.mpr (hdist_xz.trans_le
      ((min_le_left _ _).trans (by linarith))))
    have hxU₂ : x ∈ U₂ := hball₂ (Metric.mem_ball.mpr (hdist_xz.trans_le (min_le_right _ _)))
    obtain ⟨x', hx'F, hx'dist⟩ := hF_cl.exists_infDist_eq_dist ⟨x₀, hx₀⟩ x
    have hx'U₁ : x' ∈ U₁ := by
      refine hball₁ (Metric.mem_ball.mpr ?_)
      have h1 : dist x' x ≤ dist x z.1 := by
        rw [dist_comm, ← hx'dist]
        exact Metric.infDist_le_dist_of_mem z.2.1
      have h2 : dist x z.1 < δ₁ / 2 := hdist_xz.trans_le (min_le_left _ _)
      calc dist x' z.1 ≤ dist x' x + dist x z.1 := dist_triangle x' x z.1
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add (h1.trans_lt h2) h2
        _ = δ₁ := add_halves δ₁
    have hlip_bound : Θ x' - Θ x ≤ (L : ℝ) * Metric.infDist x F := by
      have hdist_Θ := hLip.dist_le_mul x' hx'U₁ x hxU₁
      rw [Real.dist_eq, dist_comm x' x, ← hx'dist] at hdist_Θ
      exact (le_abs_self _).trans hdist_Θ
    have hinfDist_bound : Metric.infDist x F ≤ (κ / c_l) * pen x := by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      have hne : (constrainedSubMap M g K x).Nonempty :=
        ⟨g x - k₀, mem_constrainedSubMap_iff.mpr ⟨hxM, k₀, hk₀, rfl⟩⟩
      have hsub := hreg x hxU₂ hne
      rw [inv_constrainedSubMap_zero, infDist_zero_constrainedSubMap hxM] at hsub
      have hdiv : Metric.infDist (g x) K ≤ pen x / c_l := by
        rw [le_div_iff₀' hcl]
        exact (hequiv (g x)).1
      calc Metric.infDist x F ≤ κ * Metric.infDist (g x) K := hsub
        _ ≤ κ * (pen x / c_l) := mul_le_mul_of_nonneg_left hdiv hκ
        _ = (κ / c_l) * pen x := by ring
    have hpen_pos : 0 < pen x :=
      lt_of_le_of_ne (normInfDist_nonneg p K (g x))
        (Ne.symm (mt (normInfDist_eq_zero_iff hp hK_cl hK_ne).mp hgxK))
    have hv_le : vStar ≤ Θ x' := by
      rw [← hΘ_eq_vStar z.1 z.2]
      exact z.2.2 hx'F
    have hcoeff_lt : (L : ℝ) * κ / c_l < ρ := by linarith
    have hmul_lt : ((L : ℝ) * κ / c_l) * pen x < ρ * pen x :=
      mul_lt_mul_of_pos_right hcoeff_lt hpen_pos
    have h1 : vStar ≤ Θ x + ((L : ℝ) * κ / c_l) * pen x := by
      calc vStar ≤ Θ x' := hv_le
        _ ≤ Θ x + (L : ℝ) * Metric.infDist x F := by linarith
        _ ≤ Θ x + (L : ℝ) * ((κ / c_l) * pen x) := by
            gcongr
        _ = Θ x + ((L : ℝ) * κ / c_l) * pen x := by ring
    linarith
  -- Step 4: Finite subcover of compact SStar
  choose r hr ρLoc hρLoc hloc_bound using hlocal
  have hcover : SStar ⊆ ⋃ z : SStar, Metric.ball z.1 (r z) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cover⟩ :=
    hSStar_comp.elim_finite_subcover (fun z : SStar ↦ Metric.ball z.1 (r z))
      (fun _ ↦ Metric.isOpen_ball) hcover
  set U : Set X := ⋃ z ∈ s, Metric.ball z.1 (r z)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  set ρ₀ : ℝ := 1 + ∑ z ∈ s, ρLoc z
  have hρ₀_pos : 0 < ρ₀ := by
    have hsum : 0 ≤ ∑ z ∈ s, ρLoc z := Finset.sum_nonneg fun z _ ↦ (hρLoc z).le
    linarith
  have hρLoc_le : ∀ z ∈ s, ρLoc z ≤ ρ₀ := fun z hz ↦ by
    have hle : ρLoc z ≤ ∑ w ∈ s, ρLoc w :=
      Finset.single_le_sum (fun w _ ↦ (hρLoc w).le) hz
    linarith
  -- Step 5: Compact complement C = {x ∈ M | Θ x ≤ vStar} \ U
  set C : Set X := {x ∈ M | Θ x ≤ vStar} \ U
  have hC_cl : IsClosed C := hΩStar_cl.inter hU_open.isClosed_compl
  have hC_comp : IsCompact C := hΩStar_comp.of_isClosed_subset hC_cl Set.sdiff_subset
  have hC_not_K : ∀ x ∈ C, g x ∉ K := fun x hx hgxK ↦ by
    have hxSStar : x ∈ SStar := by
      rw [hSStar_eq]
      exact ⟨⟨hx.1.1, hgxK⟩, hx.1⟩
    exact hx.2 (hs_cover hxSStar)
  have hρHat_exists : ∃ ρHat > (0 : ℝ), ρ₀ ≤ ρHat ∧
      ∀ ρ ≥ ρHat, ∀ x ∈ C, vStar < Θ x + ρ * pen x := by
    by_cases hC_ne : C.Nonempty
    · obtain ⟨x₁, hx₁C, hx₁_min⟩ :=
        hC_comp.exists_isMinOn hC_ne (hpen_cont.mono fun _ hx ↦ hx.1.1)
      obtain ⟨x₂, hx₂C, hx₂_min⟩ :=
        hC_comp.exists_isMinOn hC_ne (hΘ_cont.mono fun _ hx ↦ hx.1.1)
      set η : ℝ := pen x₁
      have hη_pos : 0 < η :=
        lt_of_le_of_ne (normInfDist_nonneg p K (g x₁))
          (Ne.symm (mt (normInfDist_eq_zero_iff hp hK_cl hK_ne).mp (hC_not_K x₁ hx₁C)))
      set m : ℝ := Θ x₂
      refine ⟨max ρ₀ ((vStar - m) / η + 1), hρ₀_pos.trans_le (le_max_left _ _),
        le_max_left _ _, fun ρ hρ x hxC ↦ ?_⟩
      have hρ_ge : (vStar - m) / η + 1 ≤ ρ := (le_max_right _ _).trans hρ
      have hpen_ge : η ≤ pen x := hx₁_min hxC
      have hΘ_ge : m ≤ Θ x := hx₂_min hxC
      have hρ_pos : 0 < ρ := (hρ₀_pos.trans_le (le_max_left _ _)).trans_le hρ
      calc vStar < vStar + η := by linarith
        _ = m + ((vStar - m) / η + 1) * η := by
            field_simp [hη_pos.ne']
            ring
        _ ≤ m + ρ * η := by
            gcongr
        _ ≤ Θ x + ρ * pen x := by
            gcongr
    · refine ⟨ρ₀, hρ₀_pos, le_rfl, fun _ _ x hxC ↦ (hC_ne ⟨x, hxC⟩).elim⟩
  -- Step 6: Global exactness for every ρ ≥ ρHat
  obtain ⟨ρHat, hρHat_pos, hρ₀_le, hC_strict⟩ := hρHat_exists
  refine isGlobalExactPenalty_iff.mpr ⟨ρHat, hρHat_pos, fun ρ hρ ↦ ?_⟩
  have hΦ_SStar : ∀ x ∈ SStar, Θ x + ρ * pen x = vStar := fun x hx ↦ by
    rw [hΘ_eq_vStar x hx, show pen x = 0 from normInfDist_of_mem hx.1.2, mul_zero, add_zero]
  have hΦ_strict : ∀ x ∈ M, x ∉ SStar → vStar < Θ x + ρ * pen x := fun x hxM hxNot ↦ by
    by_cases hgt : vStar < Θ x
    · have hnonneg : 0 ≤ ρ * pen x :=
        mul_nonneg (hρHat_pos.le.trans hρ) (normInfDist_nonneg p K (g x))
      linarith
    · push Not at hgt
      by_cases hxU : x ∈ U
      · obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp hxU
        have hgxK : g x ∉ K := fun hgxK ↦ hxNot (by rw [hSStar_eq]; exact ⟨⟨hxM, hgxK⟩, hxM, hgt⟩)
        exact hloc_bound z ρ ((hρLoc_le z hzs).trans (hρ₀_le.trans hρ)) x ⟨hxM, hxz⟩ hgxK
      · exact hC_strict ρ hρ x ⟨⟨hxM, hgt⟩, hxU⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxM, hmin⟩
    by_contra hxNot
    have hlt := hΦ_strict x hxM hxNot
    have hle : Θ x + ρ * pen x ≤ Θ xMin + ρ * pen xMin := hmin hxMin_mem.1.1
    rw [hΦ_SStar xMin hxMin_SStar] at hle
    linarith
  · intro hxSStar
    refine ⟨hxSStar.1.1, fun y hyM ↦ ?_⟩
    change Θ x + ρ * pen x ≤ Θ y + ρ * pen y
    rw [hΦ_SStar x hxSStar]
    by_cases hySStar : y ∈ SStar
    · rw [hΦ_SStar y hySStar]
    · exact (hΦ_strict y hyM hySStar).le

/-- Corollary of `exists_globalExactPenalty_of_isMetricallySubregularAt` under global cocompact
coercivity `Tendsto Θ (Filter.cocompact X) Filter.atTop` or compactness of `M`. -/
theorem exists_globalExactPenalty_of_isMetricallySubregularAt_cocompact
    {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {p : Seminorm ℝ Y} (hp : PaperLib.Convex.IsDefiniteNorm p)
    {M : Set X} (hM_cl : IsClosed M)
    {K : Set Y} (hK_cl : IsClosed K) (hK_ne : K.Nonempty)
    {g : X → Y} (hg : ContinuousOn g M)
    {Θ : X → ℝ} (hΘ_cont : ContinuousOn Θ M)
    (hΘ_lip : ∀ x ∈ {x ∈ M ∩ g ⁻¹' K | IsMinOn Θ (M ∩ g ⁻¹' K) x},
      ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L Θ U)
    (hF_ne : (M ∩ g ⁻¹' K).Nonempty)
    (hcoerc : Tendsto Θ (Filter.cocompact X) Filter.atTop ∨ IsCompact M)
    (hsubreg : ∀ x ∈ {x ∈ M ∩ g ⁻¹' K | IsMinOn Θ (M ∩ g ⁻¹' K) x},
      IsMetricallySubregularAt (constrainedSubMap M g K) x 0) :
    IsGlobalExactPenalty Θ M (fun x ↦ normInfDist p K (g x)) (M ∩ g ⁻¹' K) :=
  exists_globalExactPenalty_of_isMetricallySubregularAt hp hM_cl hK_cl hK_ne hg hΘ_cont hΘ_lip
    hF_ne (hcoerc.imp_left fun h ↦ h.mono_left inf_le_left) hsubreg

/-- Global exact penalty theorem stated directly in terms of calmness of the scalar
distance-level multifunction `distLevelMap M g p K` at every global minimizer. -/
theorem exists_globalExactPenalty_of_isSetValuedCalmAt_distLevelMap
    {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {p : Seminorm ℝ Y} (hp : PaperLib.Convex.IsDefiniteNorm p)
    {M : Set X} (hM_cl : IsClosed M)
    {K : Set Y} (hK_cl : IsClosed K) (hK_ne : K.Nonempty)
    {g : X → Y} (hg : ContinuousOn g M)
    {Θ : X → ℝ} (hΘ_cont : ContinuousOn Θ M)
    (hΘ_lip : ∀ x ∈ {x ∈ M ∩ g ⁻¹' K | IsMinOn Θ (M ∩ g ⁻¹' K) x},
      ∃ L : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith L Θ U)
    (hF_ne : (M ∩ g ⁻¹' K).Nonempty)
    (hcoerc : Tendsto Θ (Filter.cocompact X ⊓ Filter.principal M) Filter.atTop ∨ IsCompact M)
    (hcalm : ∀ x ∈ {x ∈ M ∩ g ⁻¹' K | IsMinOn Θ (M ∩ g ⁻¹' K) x},
      IsSetValuedCalmAt (distLevelMap M g p K) 0 x) :
    IsGlobalExactPenalty Θ M (fun x ↦ normInfDist p K (g x)) (M ∩ g ⁻¹' K) :=
  exists_globalExactPenalty_of_isMetricallySubregularAt hp hM_cl hK_cl hK_ne hg hΘ_cont hΘ_lip
    hF_ne hcoerc fun x hx ↦
      (isSetValuedCalmAt_distLevelMap_iff_isMetricallySubregularAt hp hK_cl hK_ne).mp (hcalm x hx)

end GlobalExactPenalty

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: minimizing
`Θ(x) = x₀² + x₁² - x₁` subject to `x₁ = 0` satisfies all hypotheses of
`exists_globalExactPenalty_of_isMetricallySubregularAt_cocompact` and hence admits a global exact
penalty with the standard distance penalty `|x₁|`. -/
theorem globalExactPenalty_linear_witness :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
    let Θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 - x 1
    IsMetricallySubregularWithAt (constrainedSubMap Set.univ g {0}) 0 0 1 ∧
      IsGlobalExactPenalty Θ Set.univ
        (fun x ↦ normInfDist (normSeminorm ℝ ℝ) {0} (g x))
        (Set.univ ∩ g ⁻¹' {0}) := by
  intro g Θ
  have hF_eq : Set.univ ∩ g ⁻¹' ({0} : Set ℝ) = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
    ext x
    simp [g]
  have hsubreg_zero : IsMetricallySubregularWithAt (constrainedSubMap Set.univ g {0}) 0 0 1 := by
    refine isMetricallySubregularWithAt_iff.mpr ⟨?_, zero_le_one, Set.univ, Filter.univ_mem, ?_⟩
    · exact mem_constrainedSubMap_iff.mpr ⟨Set.mem_univ _, 0, Set.mem_singleton _, by simp [g]⟩
    · intro x _ _
      rw [inv_constrainedSubMap_zero, infDist_zero_constrainedSubMap (Set.mem_univ x), one_mul]
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
      have hyF : y ∈ Set.univ ∩ g ⁻¹' ({0} : Set ℝ) := by
        simp [g, y]
      have hdist_xy : dist x y = |x 1| := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin 2, ‖(x - y) i‖ ^ 2 = (x 1) ^ 2 := by
          rw [Fin.sum_univ_two]
          simp [y, sq_abs]
        rw [hsum, Real.sqrt_sq_eq_abs]
      calc Metric.infDist x (Set.univ ∩ g ⁻¹' {0})
          ≤ dist x y := Metric.infDist_le_dist_of_mem hyF
        _ = |x 1| := hdist_xy
        _ = Metric.infDist (g x) {0} := by
            rw [Metric.infDist_singleton, Real.dist_eq, sub_zero]
  refine ⟨hsubreg_zero, ?_⟩
  have hmin_eq : {x ∈ Set.univ ∩ g ⁻¹' ({0} : Set ℝ) |
      IsMinOn Θ (Set.univ ∩ g ⁻¹' {0}) x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hF_eq]
    constructor
    · rintro ⟨hx1, hmin⟩
      have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
        by simp
      have hle : Θ x ≤ Θ 0 := hmin h0mem
      have hx0 : x 0 = 0 := by
        have hsq : x 0 ^ 2 ≤ 0 := by simpa [Θ, hx1] using hle
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
    · rintro rfl
      refine ⟨by simp, fun y hy ↦ ?_⟩
      have hy1 : y 1 = 0 := hy
      simp [Θ, hy1, sq_nonneg]
  refine exists_globalExactPenalty_of_isMetricallySubregularAt_cocompact
    PaperLib.Convex.normSeminorm_isDefiniteNorm isClosed_univ isClosed_singleton
    (Set.singleton_nonempty 0) ?_ ?_ ?_ ?_ (Or.inl ?_) ?_
  · exact ((EuclideanSpace.proj (1 : Fin 2)).continuous).continuousOn
  · have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (((h0.pow 2).add (h1.pow 2)).sub h1).continuousOn
  · intro x hx
    rw [hmin_eq, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨5, Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Metric.ball_mem_nhds 0 zero_lt_one, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hu hv
    have hu0 : |u 0| ≤ 1 := (PiLp.norm_apply_le u 0).trans hu.le
    have hu1 : |u 1| ≤ 1 := (PiLp.norm_apply_le u 1).trans hu.le
    have hv0 : |v 0| ≤ 1 := (PiLp.norm_apply_le v 0).trans hv.le
    have hv1 : |v 1| ≤ 1 := (PiLp.norm_apply_le v 1).trans hv.le
    have hd0 : |u 0 - v 0| ≤ dist u v := by
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (u - v) 0
    have hd1 : |u 1 - v 1| ≤ dist u v := by
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (u - v) 1
    rw [Real.dist_eq]
    have hrew : Θ u - Θ v =
        (u 0 + v 0) * (u 0 - v 0) + (u 1 + v 1 - 1) * (u 1 - v 1) := by
      dsimp [Θ]; ring
    rw [hrew]
    have hb0 : |u 0 + v 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have hb1 : |u 1 + v 1 - 1| ≤ 3 := by
      calc |u 1 + v 1 - 1| ≤ |u 1 + v 1| + |(-1 : ℝ)| := by
              simpa [sub_eq_add_neg] using abs_add_le (u 1 + v 1) (-1)
        _ ≤ |u 1| + |v 1| + 1 := by
              have h := abs_add_le (u 1) (v 1)
              norm_num at *
              linarith
        _ ≤ 3 := by linarith
    calc |(u 0 + v 0) * (u 0 - v 0) + (u 1 + v 1 - 1) * (u 1 - v 1)|
        ≤ |(u 0 + v 0) * (u 0 - v 0)| + |(u 1 + v 1 - 1) * (u 1 - v 1)| := abs_add_le _ _
      _ = |u 0 + v 0| * |u 0 - v 0| + |u 1 + v 1 - 1| * |u 1 - v 1| := by
          rw [abs_mul, abs_mul]
      _ ≤ 2 * dist u v + 3 * dist u v := by
          gcongr
      _ = ((5 : ℝ≥0) : ℝ) * dist u v := by norm_num; ring
  · exact ⟨0, Set.mem_univ _, by simp [g]⟩
  · rw [Filter.tendsto_atTop]
    intro b
    refine Filter.mem_cocompact.mpr
      ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max (b + 1) 2),
        isCompact_closedBall _ _, fun x hx ↦ ?_⟩
    have hgt : max (b + 1) 2 < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [sq_abs]
    have hx1_le : x 1 ≤ ‖x‖ := (le_abs_self _).trans (PiLp.norm_apply_le x 1)
    have h2 : 2 < ‖x‖ := (le_max_right _ _).trans_lt hgt
    have hb1 : b + 1 < ‖x‖ := (le_max_left _ _).trans_lt hgt
    dsimp [Θ]
    nlinarith
  · intro x hx
    rw [hmin_eq, Set.mem_singleton_iff] at hx
    subst hx
    exact isMetricallySubregularAt_iff.mpr ⟨1, hsubreg_zero⟩

/-- Sharpness witness on `ℝ`: for the coercive quadratic objective `Θ(x) = x² - x` subject to
`x² = 0`, metric subregularity fails at `(0, 0)` and no global exact penalty exists. -/
theorem not_globalExactPenalty_quadratic_sharpness :
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    let Θ : ℝ → ℝ := fun x ↦ x ^ 2 - x
    ¬ IsMetricallySubregularAt (constrainedSubMap Set.univ g {0}) 0 0 ∧
      ¬ IsGlobalExactPenalty Θ Set.univ
        (fun x ↦ normInfDist (normSeminorm ℝ ℝ) {0} (g x))
        (Set.univ ∩ g ⁻¹' {0}) := by
  intro g Θ
  have hmap : constrainedSubMap Set.univ g ({0} : Set ℝ) = fun x : ℝ ↦ {x ^ 2} := by
    funext x
    ext y
    simp [g]
  refine ⟨?_, ?_⟩
  · rw [hmap]
    exact not_isMetricallySubregularAt_sq
  · intro hexact
    obtain ⟨ρHat, hρHat, hmin_eq⟩ := isGlobalExactPenalty_iff.mp hexact
    have heq := hmin_eq ρHat le_rfl
    have hF_eq : Set.univ ∩ g ⁻¹' ({0} : Set ℝ) = {0} := by
      ext x
      simp [g]
    have h0_rhs : (0 : ℝ) ∈ {x ∈ Set.univ ∩ g ⁻¹' ({0} : Set ℝ) |
        IsMinOn Θ (Set.univ ∩ g ⁻¹' {0}) x} := by
      rw [hF_eq]
      refine ⟨Set.mem_singleton 0, fun y hy ↦ ?_⟩
      change Θ 0 ≤ Θ y
      rw [Set.mem_singleton_iff.mp hy]
    have h0_lhs : (0 : ℝ) ∈ {x ∈ Set.univ |
        IsMinOn (fun z ↦ Θ z + ρHat * normInfDist (normSeminorm ℝ ℝ) {0} (g z)) Set.univ x} :=
      heq.symm ▸ h0_rhs
    have hpen_eq : ∀ z : ℝ, normInfDist (normSeminorm ℝ ℝ) {0} (g z) = z ^ 2 := fun z ↦ by
      rw [normInfDist_eq_infDist_of_normSeminorm, Metric.infDist_singleton, Real.dist_eq,
        sub_zero, abs_of_nonneg (sq_nonneg z)]
    set x₁ : ℝ := 1 / (2 * (1 + ρHat))
    have hle : Θ 0 + ρHat * normInfDist (normSeminorm ℝ ℝ) {0} (g 0) ≤
        Θ x₁ + ρHat * normInfDist (normSeminorm ℝ ℝ) {0} (g x₁) :=
      h0_lhs.2 (Set.mem_univ x₁)
    rw [hpen_eq 0, hpen_eq x₁] at hle
    have hpos : 0 < 1 + ρHat := by linarith
    have hval : Θ x₁ + ρHat * x₁ ^ 2 = -(1 / (4 * (1 + ρHat))) := by
      dsimp [Θ, x₁]
      field_simp [hpos.ne']
      ring
    have hneg : -(1 / (4 * (1 + ρHat))) < 0 := by
      have : 0 < 1 / (4 * (1 + ρHat)) := by positivity
      linarith
    have hzero_val : Θ 0 + ρHat * (0 : ℝ) ^ 2 = 0 := by
      dsimp [Θ]
      ring
    linarith

end Witnesses

end VariationalAnalysis
