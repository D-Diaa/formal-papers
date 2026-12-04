/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.PolyhedralFEM.Mesh

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Cellwise $L^2$ Orthogonal Polynomial Projection on Polyhedral Meshes

Formalizes the cellwise $L^2(K)$ orthogonal polynomial projection $Q_{m,K}$ onto
$\mathcal{P}_m(\mathbb{R}^d)$ on cells of a conforming polyhedral mesh and establishes its
variational orthogonality, polynomial reproduction, $L^2(K)$ contraction, best-approximation
property, and basic cell-volume bounds under standard Lean axioms.

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.cellL2Proj`,
  `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.cellL2Proj_def`: cellwise $L^2(K)$ orthogonal
  polynomial projection onto `Module.polyFunSubmodule`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_cellL2Proj_mul`: variational
  $L^2(K)$-orthogonality of `cellL2Proj`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.cellL2Proj_of_mem`: polynomial reproduction on
  `Module.polyFunSubmodule`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_cellL2Proj_sq_le`: $L^2(K)$
  contraction of `cellL2Proj`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.setIntegral_sub_cellL2Proj_sq_le_of_mem`:
  $L^2(K)$ best-approximation property of `cellL2Proj`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.closure_cell_subset_closedBall`,
  `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.cell_volume_real_le`: diameter ball containment
  and volume bound for shape-regular polyhedral cells.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

namespace PolyhedralMesh

section CellL2Proj

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)

/-- Every continuous real-valued function on `ℝ^d` is integrable on `M.cell K`. -/
theorem integrableOn_cell_of_continuous (K : M.Cell)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.cell K) :=
  (hf.continuousOn.integrableOn_compact (M.isCompact_closure_cell K)).mono_set subset_closure

/-- Integration over `closure (M.cell K)` agrees with integration over `M.cell K`. -/
theorem setIntegral_closure_cell_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : M.Cell) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in closure (M.cell K), f x = ∫ x in M.cell K, f x := by
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [← (M.isOpen_cell K).frontier_eq]
    exact (M.convex_cell K).addHaar_frontier (μ := volume)
  · rw [sdiff_eq_empty.2 subset_closure, measure_empty]

/-- If `K` contains `Metric.ball xK (ρ * M.cellDiam K)` (`ρ > 0`), then `closure (M.cell K)` is
contained in `Metric.closedBall xK (M.cellDiam K)`. -/
theorem closure_cell_subset_closedBall {ρ : ℝ} (hρ : 0 < ρ)
    {K : M.Cell} {xK : EuclideanSpace ℝ (Fin d)}
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K) :
    closure (M.cell K) ⊆ Metric.closedBall xK (M.cellDiam K) := by
  have hxK : xK ∈ M.cell K := hball (Metric.mem_ball_self (mul_pos hρ (M.cellDiam_pos K)))
  intro z hz
  rw [Metric.mem_closedBall]
  exact M.dist_le_cellDiam_of_mem_closure hz (subset_closure hxK)

/-- Upper volume bound `volume.real (M.cell K) ≤ volume.real (Metric.ball 0 1) * M.cellDiam K ^ d`
for a cell containing an inscribed ball. -/
theorem cell_volume_real_le {ρ : ℝ} (hρ : 0 < ρ)
    {K : M.Cell} {xK : EuclideanSpace ℝ (Fin d)}
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K) :
    volume.real (M.cell K) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * M.cellDiam K ^ d := by
  have hsub : M.cell K ⊆ Metric.closedBall xK (M.cellDiam K) :=
    subset_closure.trans (M.closure_cell_subset_closedBall hρ hball)
  calc volume.real (M.cell K)
      ≤ volume.real (Metric.closedBall xK (M.cellDiam K)) :=
        measureReal_mono hsub measure_closedBall_lt_top.ne
    _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * M.cellDiam K ^ d := by
        rw [Measure.real, Measure.addHaar_closedBall volume xK (M.cellDiam_pos K).le,
          finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (M.cellDiam_pos K).le d), Measure.real, mul_comm]

private lemma integrableOn_polyFunSubmodule_cell (m : ℕ) (K : M.Cell)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    IntegrableOn p (M.cell K) :=
  M.integrableOn_cell_of_continuous K
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous

private lemma integrableOn_mul_polyFunSubmodule_cell (m : ℕ) (K : M.Cell)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IntegrableOn u (M.cell K))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    IntegrableOn (fun x ↦ u x * p x) (M.cell K) := by
  have hp_cont : Continuous p :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  obtain ⟨C, hC⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn hp_cont.continuousOn
  refine (hu.norm.const_mul (max C 0)).mono'
    (hu.aestronglyMeasurable.mul hp_cont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (M.measurableSet_cell K)] with x hx
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max C 0)]
  have hpx₀ : |p x| ≤ C := by simpa [Real.norm_eq_abs] using hC x (subset_closure hx)
  exact mul_le_mul_of_nonneg_left (hpx₀.trans (le_max_left C 0)) (abs_nonneg _)

/-- Cellwise $L^2(K)$ orthogonal polynomial projection $Q_{m,K} u \in \mathcal{P}_m(\mathbb{R}^d)$
onto `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m` on cell `K` of a conforming
polyhedral mesh `M`. -/
@[expose] def cellL2Proj (m : ℕ) (K : M.Cell) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
  let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m
  let b := Module.finBasis ℝ P
  let ℓ : P →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦ ∫ x in M.cell K, u x * (b i).1 x
  have hint : (interior (closure (M.cell K))).Nonempty :=
    ⟨(M.cell_nonempty K).choose,
      interior_mono subset_closure ((M.isOpen_cell K).interior_eq.symm ▸
        (M.cell_nonempty K).choose_spec)⟩
  FiniteElement.l2RieszRepLM volume m (M.isCompact_closure_cell K) hint ℓ

/-- Definitional unfolding of `PolyhedralMesh.cellL2Proj`. -/
theorem cellL2Proj_def (m : ℕ) (K : M.Cell) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    M.cellL2Proj m K u =
      let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m
      let b := Module.finBasis ℝ P
      let ℓ : P →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦ ∫ x in M.cell K, u x * (b i).1 x
      have hint : (interior (closure (M.cell K))).Nonempty :=
        ⟨(M.cell_nonempty K).choose,
          interior_mono subset_closure ((M.isOpen_cell K).interior_eq.symm ▸
            (M.cell_nonempty K).choose_spec)⟩
      FiniteElement.l2RieszRepLM volume m (M.isCompact_closure_cell K) hint ℓ := rfl

/-- Variational $L^2(K)$-orthogonality defining `PolyhedralMesh.cellL2Proj`: for every integrable
function `u` on `M.cell K` and every test polynomial `v ∈ Module.polyFunSubmodule _ m`,
`∫ x in M.cell K, (M.cellL2Proj m K u).1 x * v.1 x = ∫ x in M.cell K, u x * v.1 x`. -/
theorem setIntegral_cellL2Proj_mul (m : ℕ) (K : M.Cell)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IntegrableOn u (M.cell K))
    (v : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    ∫ x in M.cell K, (M.cellL2Proj m K u).1 x * v.1 x = ∫ x in M.cell K, u x * v.1 x := by
  let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m
  let b := Module.finBasis ℝ P
  let ℓ : P →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦ ∫ x in M.cell K, u x * (b i).1 x
  have hint : (interior (closure (M.cell K))).Nonempty :=
    ⟨(M.cell_nonempty K).choose,
      interior_mono subset_closure ((M.isOpen_cell K).interior_eq.symm ▸
        (M.cell_nonempty K).choose_spec)⟩
  have hrep := FiniteElement.setIntegral_l2RieszRepLM_mul volume m
    (M.isCompact_closure_cell K) hint ℓ v
  rw [M.setIntegral_closure_cell_eq K] at hrep
  change ∫ x in M.cell K, (M.cellL2Proj m K u).1 x * v.1 x = ℓ v at hrep
  rw [hrep]
  have hv_exp : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have hℓv : ℓ v = ∑ i, b.repr v i * ∫ x in M.cell K, u x * (b i).1 x := by
    conv_lhs => rw [hv_exp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ℓ, b.constr_basis, smul_eq_mul]
  rw [hℓv]
  have hfun : (fun x ↦ u x * v.1 x) =
      fun x ↦ ∑ i, b.repr v i * (u x * (b i).1 x) := by
    ext x
    have hvx : v.1 x = ∑ i, b.repr v i * (b i).1 x := by
      have h1 := congrArg (fun w : P ↦ w.1 x) (b.sum_repr v)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h1
      exact h1.symm
    rw [hvx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, MeasureTheory.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
  · exact fun i _ ↦ (M.integrableOn_mul_polyFunSubmodule_cell m K hu (b i).2).const_mul _

/-- Polynomial reproduction: `M.cellL2Proj m K` acts as the identity on
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m`. -/
theorem cellL2Proj_of_mem (m : ℕ) (K : M.Cell)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    M.cellL2Proj m K p = ⟨p, hp⟩ := by
  let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m
  let b := Module.finBasis ℝ P
  let ℓ : P →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦ ∫ x in M.cell K, p x * (b i).1 x
  have hint : (interior (closure (M.cell K))).Nonempty :=
    ⟨(M.cell_nonempty K).choose,
      interior_mono subset_closure ((M.isOpen_cell K).interior_eq.symm ▸
        (M.cell_nonempty K).choose_spec)⟩
  refine (FiniteElement.l2RieszRepLM_unique volume m
    (M.isCompact_closure_cell K) hint (ℓ := ℓ) (π := ⟨p, hp⟩) fun v ↦ ?_).symm
  rw [M.setIntegral_closure_cell_eq K]
  have hmul := M.setIntegral_cellL2Proj_mul m K
    (M.integrableOn_polyFunSubmodule_cell m K hp) v
  have hrep := FiniteElement.setIntegral_l2RieszRepLM_mul volume m
    (M.isCompact_closure_cell K) hint ℓ v
  rw [M.setIntegral_closure_cell_eq K] at hrep
  exact hmul.symm.trans hrep

private lemma memLp_polyFunSubmodule_cell (m : ℕ) (K : M.Cell)
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    MemLp p 2 (volume.restrict (M.cell K)) := by
  have hp_cont : Continuous p :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hfin : volume (M.cell K) ≠ ⊤ :=
    ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
  have _ : IsFiniteMeasure (volume.restrict (M.cell K)) :=
    ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨C, hC⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn hp_cont.continuousOn
  have hbnd : ∀ x ∈ M.cell K, ‖p x‖ ≤ max C 0 := fun x hx ↦ by
    have h1 : |p x| ≤ C := by simpa [Real.norm_eq_abs] using hC x (subset_closure hx)
    rw [Real.norm_eq_abs]
    exact h1.trans (le_max_left C 0)
  exact MemLp.of_bound hp_cont.aestronglyMeasurable (max C 0) <|
    (ae_restrict_mem (M.measurableSet_cell K)).mono hbnd

private lemma integrableOn_sq_of_memLp_two (K : M.Cell)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 (volume.restrict (M.cell K))) :
    IntegrableOn (fun x ↦ (w x) ^ 2) (M.cell K) := by
  have h := hw.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma integrableOn_cell_of_memLp_two (K : M.Cell)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : MemLp w 2 (volume.restrict (M.cell K))) :
    IntegrableOn w (M.cell K) := by
  have hfin : volume (M.cell K) ≠ ⊤ :=
    ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
  have _ : IsFiniteMeasure (volume.restrict (M.cell K)) :=
    ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  exact hw.integrable one_le_two

/-- $L^2(K)$ contraction of the cellwise orthogonal polynomial projection:
`∫ x in M.cell K, ((M.cellL2Proj m K u).1 x) ^ 2 ≤ ∫ x in M.cell K, (u x) ^ 2`. -/
theorem setIntegral_cellL2Proj_sq_le (m : ℕ) (K : M.Cell)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict (M.cell K))) :
    ∫ x in M.cell K, ((M.cellL2Proj m K u).1 x) ^ 2 ≤ ∫ x in M.cell K, (u x) ^ 2 := by
  let q := M.cellL2Proj m K u
  have hq_lp : MemLp q.1 2 (volume.restrict (M.cell K)) :=
    M.memLp_polyFunSubmodule_cell m K q.2
  have hu_sq : IntegrableOn (fun x ↦ (u x) ^ 2) (M.cell K) :=
    M.integrableOn_sq_of_memLp_two K hu
  have hq_sq : IntegrableOn (fun x ↦ (q.1 x) ^ 2) (M.cell K) :=
    M.integrableOn_sq_of_memLp_two K hq_lp
  have huq : IntegrableOn (fun x ↦ u x * q.1 x) (M.cell K) :=
    M.integrableOn_mul_polyFunSubmodule_cell m K (M.integrableOn_cell_of_memLp_two K hu) q.2
  have h1 : IntegrableOn (fun x ↦ (u x) ^ 2 - 2 * (u x * q.1 x)) (M.cell K) :=
    hu_sq.sub (huq.const_mul 2)
  have horth : ∫ x in M.cell K, q.1 x * q.1 x = ∫ x in M.cell K, u x * q.1 x :=
    M.setIntegral_cellL2Proj_mul m K (M.integrableOn_cell_of_memLp_two K hu) q
  have hexp : ∀ x, (u x - q.1 x) ^ 2 =
      ((u x) ^ 2 - 2 * (u x * q.1 x)) + (q.1 x) ^ 2 := fun x ↦ by ring
  have hnonneg : 0 ≤ ∫ x in M.cell K, (u x - q.1 x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [hexp] at hnonneg
  rw [integral_add h1 hq_sq, integral_sub hu_sq (huq.const_mul 2), integral_const_mul,
    ← horth] at hnonneg
  simp only [sq] at hnonneg ⊢
  linarith

/-- $L^2(K)$ best-approximation property of `PolyhedralMesh.cellL2Proj`: for every
`u ∈ L^2(M.cell K)` and every polynomial `p ∈ Module.polyFunSubmodule _ m`,
`∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2 ≤ ∫ x in M.cell K, (u x - p x) ^ 2`. -/
theorem setIntegral_sub_cellL2Proj_sq_le_of_mem (m : ℕ) (K : M.Cell)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict (M.cell K)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m) :
    ∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2 ≤
      ∫ x in M.cell K, (u x - p x) ^ 2 := by
  let q := M.cellL2Proj m K u
  let r := q - ⟨p, hp⟩
  have hq_lp : MemLp q.1 2 (volume.restrict (M.cell K)) :=
    M.memLp_polyFunSubmodule_cell m K q.2
  have hr_lp : MemLp r.1 2 (volume.restrict (M.cell K)) :=
    M.memLp_polyFunSubmodule_cell m K r.2
  have hdiff_sq : IntegrableOn (fun x ↦ (u x - q.1 x) ^ 2) (M.cell K) :=
    M.integrableOn_sq_of_memLp_two K (hu.sub hq_lp)
  have hr_sq : IntegrableOn (fun x ↦ (r.1 x) ^ 2) (M.cell K) :=
    M.integrableOn_sq_of_memLp_two K hr_lp
  have hsum_sq : IntegrableOn (fun x ↦ (u x - q.1 x) ^ 2 + (r.1 x) ^ 2) (M.cell K) :=
    hdiff_sq.add hr_sq
  have hur : IntegrableOn (fun x ↦ u x * r.1 x) (M.cell K) :=
    M.integrableOn_mul_polyFunSubmodule_cell m K (M.integrableOn_cell_of_memLp_two K hu) r.2
  have hqr : IntegrableOn (fun x ↦ q.1 x * r.1 x) (M.cell K) :=
    M.integrableOn_mul_polyFunSubmodule_cell m K (M.integrableOn_cell_of_memLp_two K hq_lp) r.2
  have hcross : IntegrableOn (fun x ↦ (u x - q.1 x) * r.1 x) (M.cell K) := by
    have hsub : (fun x ↦ (u x - q.1 x) * r.1 x) =
        fun x ↦ u x * r.1 x - q.1 x * r.1 x := by
      ext x; ring
    rw [hsub]; exact hur.sub hqr
  have horth : ∫ x in M.cell K, (u x - q.1 x) * r.1 x = 0 := by
    have hsub : (fun x ↦ (u x - q.1 x) * r.1 x) =
        fun x ↦ u x * r.1 x - q.1 x * r.1 x := by
      ext x; ring
    rw [hsub, integral_sub hur hqr,
      M.setIntegral_cellL2Proj_mul m K (M.integrableOn_cell_of_memLp_two K hu) r, sub_self]
  have hexp : ∀ x, (u x - p x) ^ 2 =
      ((u x - q.1 x) ^ 2 + (r.1 x) ^ 2) + 2 * ((u x - q.1 x) * r.1 x) := fun x ↦ by
    have hrx : r.1 x = q.1 x - p x := rfl
    rw [hrx]; ring
  simp_rw [hexp]
  rw [integral_add hsum_sq (hcross.const_mul 2),
    integral_add hdiff_sq hr_sq, integral_const_mul, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

end CellL2Proj

end PolyhedralMesh

end NumericalAnalysis.PolyhedralFEM

end
