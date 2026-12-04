/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.MeshCalculus

import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid
import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Upwind
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Discrete Sobolev Spaces, Lipschitz Projections, and Discrete Poincaré Coercivity

Develops the discrete $L^p$ / $H^1$ functional analysis on $d$-dimensional admissible TPFA
polyhedral finite-volume meshes (`PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh`):

* Piecewise-constant cell reconstruction (`cellInterp`), cell and face integral averages
  (`cellAvg`, `faceAvg`), discrete $H^1$ seminorms (`discreteH1SeminormSq`) and adapted subdomain
  discrete $H^1$ seminorms (`subDiscreteH1SeminormSq`).
* Stability of cell/face integral averages and center/mirror-center evaluations of Lipschitz
  functions in the discrete $H^1$ seminorm with exact constant
  $(d / \mathrm{reg}_{\mathcal{T}}^2)\,\mathrm{vol}(\Omega) L^2$ (`discreteH1SeminormSq_cellAvg_le`,
  `discreteH1SeminormSq_center_le`, `[EGH00, Lemma 9.4]`, `[ACM17, §4.4]`).
* Discrete Poincaré coercivity on connected Dirichlet meshes
  (`exists_discretePoincare_of_connected_dirichlet`, `[EGH00, Lemma 9.1]`), plus `[Nontrivial]`
  positive and sharpness witnesses on 2D non-uniform Cartesian grids
  (`exists_nonzero_zero_discreteH1_of_empty_dir`).

(Spatial $L^2$ and $L^1$ translation equicontinuity estimates and swept-face prisms live in
`DiscreteTranslation.lean`.)

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.cellInterp`, `AdmissibleMesh.cellAvg`,
  `AdmissibleMesh.faceAvg`, `AdmissibleMesh.discreteH1SeminormSq`,
  `AdmissibleMesh.subDiscreteH1SeminormSq`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_cellInterp_eq_sum`,
  `AdmissibleMesh.setIntegral_sq_cellInterp_eq_sum`,
  `AdmissibleMesh.setIntegral_abs_cellInterp_eq_sum`,
  `AdmissibleMesh.cellInterp_comp_ae_eq`, `AdmissibleMesh.cellInterp_comp_ae_eq_subDomain`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.discreteH1SeminormSq_eq_sum_univ`,
  `AdmissibleMesh.discreteH1SeminormSq_comp_lipschitz_le`,
  `AdmissibleMesh.subDiscreteH1SeminormSq_comp_lipschitz_le`,
  `AdmissibleMesh.discreteH1SeminormSq_cellAvg_le`,
  `AdmissibleMesh.discreteH1SeminormSq_center_le`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.exists_discretePoincare_of_connected_dirichlet`
* `PaperLib.NumericalAnalysis.TPFA.exists_nonzero_zero_discreteH1_of_empty_dir`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.TPFA

namespace AdmissibleMesh

/-! ### 1. Piecewise-Constant Cell Reconstruction, Integral Averages, and Discrete Seminorms -/

section ReconstructionsAndAverages

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Piecewise-constant spatial reconstruction $u_{\mathcal{T}}(x) = \sum_{K} u_K \mathbf{1}_K(x)$
associated with a discrete cell field `u : M.Cell → ℝ`, vanishing outside $\bigcup_K K$. -/
@[expose]
def cellInterp (u : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ u K) x

theorem cellInterp_def (u : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.cellInterp u x = ∑ K : M.Cell, (M.cell K).indicator (fun _ ↦ u K) x := rfl

/-- On cell `M.cell K`, `M.cellInterp u` evaluates to `u K`. -/
theorem cellInterp_apply_of_mem (u : M.Cell → ℝ) {K : M.Cell}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.cell K) :
    M.cellInterp u x = u K := by
  classical
  rw [cellInterp_def, Finset.sum_eq_single K]
  · exact indicator_of_mem hx _
  · intro L _ hLK
    exact indicator_of_notMem (fun hxL ↦ (M.cell_pairwise_disjoint hLK).le_bot ⟨hxL, hx⟩) _
  · intro h; exact absurd (Finset.mem_univ K) h

/-- Outside $\bigcup_K K$, `M.cellInterp u` vanishes. -/
theorem cellInterp_apply_of_not_mem (u : M.Cell → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ K : M.Cell, x ∉ M.cell K) :
    M.cellInterp u x = 0 := by
  rw [cellInterp_def]
  exact Finset.sum_eq_zero fun K _ ↦ indicator_of_notMem (hx K) _

@[simp, grind =]
theorem cellInterp_zero : M.cellInterp (fun _ ↦ 0) = 0 := by
  ext x; simp [cellInterp_def]

theorem cellInterp_add (u v : M.Cell → ℝ) :
    M.cellInterp (u + v) = M.cellInterp u + M.cellInterp v := by
  ext x
  simp only [cellInterp_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K _ ↦ by by_cases hx : x ∈ M.cell K <;> simp [hx]

theorem cellInterp_sub (u v : M.Cell → ℝ) :
    M.cellInterp (u - v) = M.cellInterp u - M.cellInterp v := by
  ext x
  simp only [cellInterp_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun K _ ↦ by by_cases hx : x ∈ M.cell K <;> simp [hx]

theorem cellInterp_smul (c : ℝ) (u : M.Cell → ℝ) :
    M.cellInterp (c • u) = c • M.cellInterp u := by
  ext x
  simp only [cellInterp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ by by_cases hx : x ∈ M.cell K <;> simp [hx]

/-- Every piecewise-constant cell reconstruction is Borel measurable. -/
theorem measurable_cellInterp (u : M.Cell → ℝ) : Measurable (M.cellInterp u) :=
  Finset.measurable_sum _ fun K _ ↦ measurable_const.indicator (M.measurableSet_cell K)

/-- Every piecewise-constant cell reconstruction is strongly measurable with respect to any
measure. -/
theorem aestronglyMeasurable_cellInterp (u : M.Cell → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) :
    AEStronglyMeasurable (M.cellInterp u) μ :=
  (M.measurable_cellInterp u).aestronglyMeasurable

private lemma cell_measure_lt_top (K : M.Cell) : volume (M.cell K) < ⊤ :=
  (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top

/-- Every piecewise-constant cell reconstruction belongs to `MemLp · p μ` on any ambient
measure `μ ≤ volume` (including `volume` and `volume.restrict S`) for every `p : ℝ≥0∞`. -/
theorem memLp_cellInterp (u : M.Cell → ℝ) (p : ℝ≥0∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ ≤ volume) :
    MemLp (M.cellInterp u) p μ := by
  classical
  have hfn : M.cellInterp u =
      ∑ K ∈ (Finset.univ : Finset M.Cell), (M.cell K).indicator (fun _ ↦ u K) := by
    ext x; simp [cellInterp_def]
  rw [hfn]
  refine Finset.induction_on (Finset.univ : Finset M.Cell) (by simp [MemLp.zero]) ?_
  intro K s hKs ih
  rw [Finset.sum_insert hKs]
  exact (memLp_indicator_const p (M.measurableSet_cell K).nullMeasurableSet (u K)
    (Or.inr ((hμ (M.cell K)).trans_lt (cell_measure_lt_top M K)).ne)).add ih

/-- Every piecewise-constant cell reconstruction is globally Lebesgue integrable on
$\mathbb{R}^d$. -/
theorem integrable_cellInterp (u : M.Cell → ℝ) : Integrable (M.cellInterp u) volume :=
  memLp_one_iff_integrable.1 (M.memLp_cellInterp u 1 le_rfl)

private lemma volume_frontier_cell_eq_zero' (K : M.Cell) : volume (frontier (M.cell K)) = 0 := by
  rw [M.frontier_cell_eq K]
  refine (measure_biUnion_null_iff (M.cellFaces K).countable_toSet).2 fun σ _ ↦ ?_
  refine measure_mono_null (M.face_subset_hyperplane σ) ?_
  have hm : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection (M.faceNormal σ) (M.faceNormal_norm σ)
    hm.nullMeasurableSet]
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ M.faceOffset σ := by
    rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
  refine (lintegral_congr_ae <| hae.mono fun t ht ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ M.faceNormal σ)ᗮ |
      (y : EuclideanSpace ℝ (Fin d)) + t • M.faceNormal σ ∈
        {x | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ}} = ∅ := by
    ext y; simp [inner_add_left, real_inner_smul_left, M.faceNormal_norm σ,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2, ht]
  change volume _ = 0; rw [h0, measure_empty]

/-- Almost every point of `Ω` belongs to `⋃ K, M.cell K`. -/
theorem ae_mem_iUnion_cell :
    ∀ᵐ x ∂volume.restrict Ω, ∃ K : M.Cell, x ∈ M.cell K := by
  have heq : {a | ¬∃ K : M.Cell, a ∈ M.cell K} = (⋃ K : M.Cell, M.cell K)ᶜ := by ext; simp
  rw [ae_iff, heq, Measure.restrict_apply (MeasurableSet.iUnion M.measurableSet_cell).compl]
  refine measure_mono_null (t := ⋃ K : M.Cell, frontier (M.cell K)) (fun x ⟨hxnot, hxΩ⟩ ↦ ?_)
    (measure_iUnion_null (volume_frontier_cell_eq_zero' M))
  obtain ⟨K, hxcl⟩ := mem_iUnion.1 (M.iUnion_closure_cell.symm ▸ subset_closure hxΩ)
  exact mem_iUnion.2 ⟨K, hxcl, fun hi ↦ hxnot (mem_iUnion.2 ⟨K, interior_subset hi⟩)⟩

/-- Pointwise nonlinear composition commutes with `M.cellInterp` almost everywhere on `Ω`. -/
theorem cellInterp_comp_ae_eq (g : ℝ → ℝ) (u : M.Cell → ℝ) :
    M.cellInterp (g ∘ u) =ᵐ[volume.restrict Ω] fun x ↦ g (M.cellInterp u x) :=
  M.ae_mem_iUnion_cell.mono fun x ⟨K, hxK⟩ ↦ by
    change M.cellInterp (g ∘ u) x = g (M.cellInterp u x)
    rw [M.cellInterp_apply_of_mem _ hxK, M.cellInterp_apply_of_mem _ hxK, Function.comp_apply]

/-- When `g 0 = 0`, `M.cellInterp (g ∘ u) x = g (M.cellInterp u x)` holds everywhere on
$\mathbb{R}^d$. -/
theorem cellInterp_comp_of_map_zero {g : ℝ → ℝ} (hg0 : g 0 = 0) (u : M.Cell → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.cellInterp (g ∘ u) x = g (M.cellInterp u x) := by
  by_cases hx : ∃ K : M.Cell, x ∈ M.cell K
  · obtain ⟨K, hxK⟩ := hx
    rw [M.cellInterp_apply_of_mem _ hxK, M.cellInterp_apply_of_mem _ hxK, Function.comp_apply]
  · push Not at hx
    rw [M.cellInterp_apply_of_not_mem _ hx, M.cellInterp_apply_of_not_mem _ hx, hg0]

/-- On an adapted mesh where `Ωsub i ⊆ ⋃ K ∈ subCells hadapt i, closure (M.cell K)`,
almost every point of `Ωsub i` belongs to `⋃ K ∈ M.subCells hadapt i, M.cell K`. -/
theorem ae_mem_subCells_of_subset {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) {i : ι}
    (hcov : Ωsub i ⊆ ⋃ K ∈ M.subCells hadapt i, closure (M.cell K)) :
    ∀ᵐ x ∂volume.restrict (Ωsub i), ∃ K ∈ M.subCells hadapt i, x ∈ M.cell K := by
  have hm : MeasurableSet (⋃ K ∈ M.subCells hadapt i, M.cell K) :=
    MeasurableSet.biUnion (M.subCells hadapt i).countable_toSet fun K _ ↦ M.measurableSet_cell K
  have heq : {a | ¬∃ K ∈ M.subCells hadapt i, a ∈ M.cell K} =
      (⋃ K ∈ M.subCells hadapt i, M.cell K)ᶜ := by ext; simp
  rw [ae_iff, heq, Measure.restrict_apply hm.compl]
  refine measure_mono_null (t := ⋃ K : M.Cell, frontier (M.cell K)) (fun x ⟨hxnot, hxi⟩ ↦ ?_)
    (measure_iUnion_null (volume_frontier_cell_eq_zero' M))
  obtain ⟨K, hKi, hxcl⟩ := mem_iUnion₂.1 (hcov hxi)
  exact mem_iUnion.2 ⟨K, hxcl, fun hi ↦ hxnot (mem_biUnion hKi (interior_subset hi))⟩

/-- Pointwise nonlinear composition commutes with `M.cellInterp` a.e. on `Ωsub i`. -/
theorem cellInterp_comp_ae_eq_subDomain {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) {i : ι}
    (hcov : Ωsub i ⊆ ⋃ K ∈ M.subCells hadapt i, closure (M.cell K))
    (g : ℝ → ℝ) (u : M.Cell → ℝ) :
    M.cellInterp (g ∘ u) =ᵐ[volume.restrict (Ωsub i)] fun x ↦ g (M.cellInterp u x) :=
  (M.ae_mem_subCells_of_subset hadapt hcov).mono fun x ⟨K, _, hxK⟩ ↦ by
    change M.cellInterp (g ∘ u) x = g (M.cellInterp u x)
    rw [M.cellInterp_apply_of_mem _ hxK, M.cellInterp_apply_of_mem _ hxK, Function.comp_apply]

/-- Integral of `M.cellInterp u` on $\mathbb{R}^d$ equals $\sum_K m_K u_K$. -/
theorem integral_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x, M.cellInterp u x = ∑ K : M.Cell, M.cellMeasure K * u K := by
  classical
  have hsum : ∀ s : Finset M.Cell,
      ∫ x, (∑ K ∈ s, (M.cell K).indicator (fun _ ↦ u K) x) =
        ∑ K ∈ s, M.cellMeasure K * u K := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert K s hKs ih =>
      simp_rw [Finset.sum_insert hKs]
      have hintK : Integrable ((M.cell K).indicator fun _ ↦ u K) volume :=
        (integrable_indicator_iff (M.measurableSet_cell K)).2
          (integrableOn_const (cell_measure_lt_top M K).ne)
      have hints : Integrable (fun x ↦ ∑ C ∈ s, (M.cell C).indicator (fun _ ↦ u C) x) volume := by
        have hfn : (fun x ↦ ∑ C ∈ s, (M.cell C).indicator (fun _ ↦ u C) x) =
            ∑ C ∈ s, (M.cell C).indicator (fun _ ↦ u C) := by ext x; simp
        rw [hfn]
        refine Finset.induction_on s (by simp) fun C t hCt iht ↦ ?_
        rw [Finset.sum_insert hCt]
        exact ((integrable_indicator_iff (M.measurableSet_cell C)).2
          (integrableOn_const (cell_measure_lt_top M C).ne)).add iht
      rw [integral_add hintK hints, ih, integral_indicator (M.measurableSet_cell K),
        setIntegral_const, smul_eq_mul, cellMeasure_def]
  exact hsum Finset.univ

/-- Integral of `M.cellInterp u` over `Ω` equals $\sum_K m_K u_K$. -/
theorem setIntegral_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x in Ω, M.cellInterp u x = ∑ K : M.Cell, M.cellMeasure K * u K := by
  rw [← M.integral_cellInterp_eq_sum u, ← integral_indicator₀]
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (M.cellInterp_apply_of_not_mem u fun K hxK ↦ hx (M.cell_subset K hxK)).symm
  · have hae : Ω =ᵐ[volume] ⋃ K : M.Cell, M.cell K := by
      refine ae_eq_set.2 ⟨?_, by
        rw [sdiff_eq_empty.2 (iUnion_subset M.cell_subset), measure_empty]⟩
      refine measure_mono_null (t := ⋃ K : M.Cell, frontier (M.cell K)) (fun x ⟨hxΩ, hxnot⟩ ↦ ?_)
        (measure_iUnion_null (volume_frontier_cell_eq_zero' M))
      obtain ⟨K, hxcl⟩ := mem_iUnion.1 (M.iUnion_closure_cell.symm ▸ subset_closure hxΩ)
      exact mem_iUnion.2 ⟨K, hxcl, fun hi ↦ hxnot (mem_iUnion.2 ⟨K, interior_subset hi⟩)⟩
    exact (MeasurableSet.iUnion M.measurableSet_cell).nullMeasurableSet.congr hae.symm

/-- Squared $L^2(\Omega)$ norm of `M.cellInterp u`:
$\int_\Omega (u_{\mathcal{T}}(x))^2\,dx = \sum_K m_K u_K^2$. -/
theorem setIntegral_sq_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x in Ω, (M.cellInterp u x) ^ 2 = ∑ K : M.Cell, M.cellMeasure K * (u K) ^ 2 := by
  have heq : ∀ x, (M.cellInterp u x) ^ 2 = M.cellInterp (fun K ↦ (u K) ^ 2) x := fun x ↦
    (M.cellInterp_comp_of_map_zero (g := fun r : ℝ ↦ r ^ 2) (by norm_num) u x).symm
  simp_rw [heq]
  exact M.setIntegral_cellInterp_eq_sum _

/-- $L^1(\Omega)$ norm of `M.cellInterp u`:
$\int_\Omega |u_{\mathcal{T}}(x)|\,dx = \sum_K m_K |u_K|$. -/
theorem setIntegral_abs_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x in Ω, |M.cellInterp u x| = ∑ K : M.Cell, M.cellMeasure K * |u K| := by
  have heq : ∀ x, |M.cellInterp u x| = M.cellInterp (fun K ↦ |u K|) x := fun x ↦
    (M.cellInterp_comp_of_map_zero (g := abs) abs_zero u x).symm
  simp_rw [heq]
  exact M.setIntegral_cellInterp_eq_sum _

/-- Integral average $\bar{f}_K = m_K^{-1} \int_K f(x)\,dx$ of `f` over cell `K`. -/
@[expose]
def cellAvg (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : M.Cell) : ℝ :=
  (M.cellMeasure K)⁻¹ * ∫ x in M.cell K, f x

theorem cellAvg_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (K : M.Cell) :
    M.cellAvg f K = (M.cellMeasure K)⁻¹ * ∫ x in M.cell K, f x := rfl

@[simp]
theorem cellAvg_const (c : ℝ) (K : M.Cell) : M.cellAvg (fun _ ↦ c) K = c := by
  rw [cellAvg_def, setIntegral_const, smul_eq_mul, ← cellMeasure_def,
    inv_mul_cancel_left₀ (M.cellMeasure_pos K).ne']

/-- Pointwise upper bound on `M.cellAvg f K` from an a.e. upper bound on `M.cell K`. -/
theorem cellAvg_le_of_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : M.Cell} {B : ℝ}
    (hf : IntegrableOn f (M.cell K) volume) (hle : ∀ x ∈ M.cell K, f x ≤ B) :
    M.cellAvg f K ≤ B := by
  rw [cellAvg_def, inv_mul_le_iff₀ (M.cellMeasure_pos K), cellMeasure_def, ← smul_eq_mul,
    ← setIntegral_const]
  exact setIntegral_mono_on hf (integrableOn_const (cell_measure_lt_top M K).ne)
    (M.measurableSet_cell K) hle

/-- Pointwise lower bound on `M.cellAvg f K` from an a.e. lower bound on `M.cell K`. -/
theorem le_cellAvg_of_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : M.Cell} {A : ℝ}
    (hf : IntegrableOn f (M.cell K) volume) (hle : ∀ x ∈ M.cell K, A ≤ f x) :
    A ≤ M.cellAvg f K := by
  rw [cellAvg_def, le_inv_mul_iff₀ (M.cellMeasure_pos K), cellMeasure_def, ← smul_eq_mul,
    ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (cell_measure_lt_top M K).ne) hf
    (M.measurableSet_cell K) hle

/-- Uniform modulus bound $|M.\mathrm{cellAvg}\, f\, K| \le B$ from $|f(x)| \le B$ on `M.cell K`. -/
theorem abs_cellAvg_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {K : M.Cell} {B : ℝ}
    (hf : IntegrableOn f (M.cell K) volume) (hle : ∀ x ∈ M.cell K, |f x| ≤ B) :
    |M.cellAvg f K| ≤ B :=
  abs_le.2 ⟨M.le_cellAvg_of_le hf fun x hx ↦ (abs_le.1 (hle x hx)).1,
    M.cellAvg_le_of_le hf fun x hx ↦ (abs_le.1 (hle x hx)).2⟩

/-- Integral average $\bar{f}_\sigma = m_\sigma^{-1} \int_\sigma f(y)\,d\mathcal{H}^{d-1}(y)$
of `f` over face `σ`. -/
@[expose]
def faceAvg (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) : ℝ :=
  (M.faceMeasure σ)⁻¹ * ∫ y in M.face σ, f y ∂μHE[d - 1]

theorem faceAvg_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ : M.Face) :
    M.faceAvg f σ = (M.faceMeasure σ)⁻¹ * ∫ y in M.face σ, f y ∂μHE[d - 1] := rfl

@[simp]
theorem faceAvg_const (c : ℝ) (σ : M.Face) : M.faceAvg (fun _ ↦ c) σ = c := by
  rw [faceAvg_def, setIntegral_const, smul_eq_mul, ← faceMeasure_def,
    inv_mul_cancel_left₀ (M.faceMeasure_pos σ).ne']

/-- Uniform modulus bound $|M.\mathrm{faceAvg}\, f\, \sigma| \le B$ from $|f(y)| \le B$ on
`M.face σ`. -/
theorem abs_faceAvg_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {σ : M.Face} {B : ℝ}
    (hf : IntegrableOn f (M.face σ) μHE[d - 1]) (hle : ∀ y ∈ M.face σ, |f y| ≤ B) :
    |M.faceAvg f σ| ≤ B := by
  have hpos := M.faceMeasure_pos σ
  have hfin := (M.euclideanHausdorffMeasure_face_lt_top σ).ne
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [faceAvg_def, le_inv_mul_iff₀ hpos, faceMeasure_def, ← smul_eq_mul,
      ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hfin) hf (M.measurableSet_face σ)
      fun y hy ↦ (abs_le.1 (hle y hy)).1
  · rw [faceAvg_def, inv_mul_le_iff₀ hpos, faceMeasure_def, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hf (integrableOn_const hfin) (M.measurableSet_face σ)
      fun y hy ↦ (abs_le.1 (hle y hy)).2

/-- Discrete $H^1$ seminorm squared:
$|u|_{1, \mathcal{T}}^2 = \sum_{\sigma \in \mathcal{E}_{\mathrm{int}}} a_\sigma
  (u_{K_\sigma} - u_{K_\sigma, \sigma})^2
  + \sum_{\sigma \in \mathcal{E}^{\mathrm{D}}} a_\sigma
    (u_{K_\sigma} - u_\sigma^{\mathrm{D}})^2$. -/
@[expose]
def discreteH1SeminormSq (u : M.Cell → ℝ) (uDir : M.Face → ℝ) : ℝ :=
  (∑ σ ∈ M.intFaces,
      M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2) +
    ∑ σ ∈ M.dirFaces, M.transmissivity σ * (u (M.faceCell σ) - uDir σ) ^ 2

theorem discreteH1SeminormSq_def (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    M.discreteH1SeminormSq u uDir =
      (∑ σ ∈ M.intFaces,
          M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2) +
        ∑ σ ∈ M.dirFaces, M.transmissivity σ * (u (M.faceCell σ) - uDir σ) ^ 2 := rfl

/-- Because `M.mirror u uDir (M.faceCell σ) σ = u (M.faceCell σ)` on Neumann faces,
`M.discreteH1SeminormSq u uDir` equals the sum over all faces `σ : M.Face`. -/
theorem discreteH1SeminormSq_eq_sum_univ (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    M.discreteH1SeminormSq u uDir =
      ∑ σ : M.Face,
        M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := by
  classical
  have huniv : (Finset.univ : Finset M.Face) = M.intFaces ∪ M.dirFaces ∪ M.neuFaces := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    exact (M.mem_int_or_dir_or_neu σ).elim (fun h ↦ Or.inl (Or.inl h))
      (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)
  rw [huniv,
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨M.disjoint_int_neu, M.disjoint_dir_neu⟩),
    Finset.sum_union M.disjoint_int_dir, discreteH1SeminormSq_def]
  have hneu : ∑ σ ∈ M.neuFaces,
      M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      rw [M.mirror_neu u uDir hσ (M.mem_cellFaces_faceCell σ), sub_self, sq, mul_zero, mul_zero]
  rw [hneu, add_zero]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun σ hσ ↦ ?_)
  rw [M.mirror_dir u uDir _ hσ]

/-- The discrete $H^1$ seminorm squared is nonnegative. -/
theorem discreteH1SeminormSq_nonneg (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    0 ≤ M.discreteH1SeminormSq u uDir := by
  rw [M.discreteH1SeminormSq_eq_sum_univ]
  exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)

@[simp]
theorem discreteH1SeminormSq_const (c : ℝ) :
    M.discreteH1SeminormSq (fun _ ↦ c) (fun _ ↦ c) = 0 := by
  rw [M.discreteH1SeminormSq_eq_sum_univ]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hm : M.mirror (fun _ : M.Cell ↦ c) (fun _ : M.Face ↦ c) (M.faceCell σ) σ = c := by
    rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
    · obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ (M.mem_cellFaces_faceCell σ)
      exact M.mirror_int _ _ hσ hKL (M.mem_cellFaces_faceCell σ) hL
    · exact M.mirror_dir _ _ _ hσ
    · exact M.mirror_neu _ _ hσ (M.mem_cellFaces_faceCell σ)
  rw [hm, sub_self, sq, mul_zero, mul_zero]

theorem discreteH1SeminormSq_zero :
    M.discreteH1SeminormSq (fun _ ↦ 0) (fun _ ↦ 0) = 0 :=
  M.discreteH1SeminormSq_const 0

private lemma mirror_sub (u v : M.Cell → ℝ) (uDir vDir : M.Face → ℝ) (K : M.Cell) (σ : M.Face) :
    M.mirror (u - v) (uDir - vDir) K σ = M.mirror u uDir K σ - M.mirror v vDir K σ := by
  simp only [mirror_def, Pi.sub_apply]
  split_ifs <;> rfl

private lemma mirror_comp {X Y : Type*} (g : X → Y) (u : M.Cell → X) (uDir : M.Face → X)
    (K : M.Cell) (σ : M.Face) :
    M.mirror (g ∘ u) (g ∘ uDir) K σ = g (M.mirror u uDir K σ) := by
  simp only [mirror_def, Function.comp_apply]
  split_ifs <;> rfl

/-- Parallelogram / triangle bound $|u - v|_{1, \mathcal{T}}^2 \le 2 |u|_{1, \mathcal{T}}^2 +
2 |v|_{1, \mathcal{T}}^2$. -/
theorem discreteH1SeminormSq_sub_le (u v : M.Cell → ℝ) (uDir vDir : M.Face → ℝ) :
    M.discreteH1SeminormSq (u - v) (uDir - vDir) ≤
      2 * M.discreteH1SeminormSq u uDir + 2 * M.discreteH1SeminormSq v vDir := by
  simp only [M.discreteH1SeminormSq_eq_sum_univ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [mirror_sub, Pi.sub_apply]
  have hpos := (M.transmissivity_pos σ).le
  set a := u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ
  set b := v (M.faceCell σ) - M.mirror v vDir (M.faceCell σ) σ
  have hsq : (u (M.faceCell σ) - v (M.faceCell σ) -
      (M.mirror u uDir (M.faceCell σ) σ - M.mirror v vDir (M.faceCell σ) σ)) ^ 2 ≤
      2 * a ^ 2 + 2 * b ^ 2 := by
    have : u (M.faceCell σ) - v (M.faceCell σ) -
        (M.mirror u uDir (M.faceCell σ) σ - M.mirror v vDir (M.faceCell σ) σ) = a - b := by
      dsimp [a, b]; ring
    rw [this]; nlinarith [sq_nonneg (a + b)]
  calc M.transmissivity σ * _ ≤ M.transmissivity σ * (2 * a ^ 2 + 2 * b ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hpos
    _ = 2 * (M.transmissivity σ * a ^ 2) + 2 * (M.transmissivity σ * b ^ 2) := by ring

/-- Post-composition with an $L$-Lipschitz map `g : ℝ → ℝ` scales `discreteH1SeminormSq` by at
most `L ^ 2`. -/
theorem discreteH1SeminormSq_comp_lipschitz_le {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)
    (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    M.discreteH1SeminormSq (g ∘ u) (g ∘ uDir) ≤
      (L : ℝ) ^ 2 * M.discreteH1SeminormSq u uDir := by
  simp only [M.discreteH1SeminormSq_eq_sum_univ, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [mirror_comp, Function.comp_apply]
  have hdist := hg.dist_le_mul (u (M.faceCell σ)) (M.mirror u uDir (M.faceCell σ) σ)
  rw [Real.dist_eq, Real.dist_eq] at hdist
  have hsq : (g (u (M.faceCell σ)) - g (M.mirror u uDir (M.faceCell σ) σ)) ^ 2 ≤
      (L : ℝ) ^ 2 * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := by
    rw [← sq_abs, ← sq_abs (u _ - _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
  calc M.transmissivity σ * _ ≤
        M.transmissivity σ * ((L : ℝ) ^ 2 *
          (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (M.transmissivity_pos σ).le
    _ = (L : ℝ) ^ 2 *
          (M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2) := by
        ring

/-- Subdomain discrete $H^1$ seminorm squared
$|u|_{1, \mathcal{E}_i}^2 = \sum_{\sigma \in \mathcal{E}_i} a_\sigma
  (u_{K_\sigma} - u_{K_\sigma, \sigma})^2$ on non-interface faces of subdomain `i`. -/
@[expose]
def subDiscreteH1SeminormSq {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι) (u : M.Cell → ℝ) (uDir : M.Face → ℝ) : ℝ :=
  ∑ σ ∈ M.subFaces hadapt i,
    M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2

theorem subDiscreteH1SeminormSq_def {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι) (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    M.subDiscreteH1SeminormSq hadapt i u uDir =
      ∑ σ ∈ M.subFaces hadapt i,
        M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := rfl

theorem subDiscreteH1SeminormSq_nonneg {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι) (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    0 ≤ M.subDiscreteH1SeminormSq hadapt i u uDir :=
  Finset.sum_nonneg fun σ _ ↦ mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)

/-- Every subdomain discrete $H^1$ seminorm squared is bounded by the global discrete $H^1$
seminorm squared. -/
theorem subDiscreteH1SeminormSq_le {ι : Type*} {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι) (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    M.subDiscreteH1SeminormSq hadapt i u uDir ≤ M.discreteH1SeminormSq u uDir := by
  rw [subDiscreteH1SeminormSq_def, M.discreteH1SeminormSq_eq_sum_univ]
  exact Finset.sum_le_univ_sum_of_nonneg fun σ ↦
    mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)

/-- Post-composition with an $L$-Lipschitz map `g : ℝ → ℝ` scales `subDiscreteH1SeminormSq` by at
most `L ^ 2`. -/
theorem subDiscreteH1SeminormSq_comp_lipschitz_le {ι : Type*}
    {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))} (hadapt : M.IsAdaptedToSubdomains Ωsub) (i : ι)
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g) (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    M.subDiscreteH1SeminormSq hadapt i (g ∘ u) (g ∘ uDir) ≤
      (L : ℝ) ^ 2 * M.subDiscreteH1SeminormSq hadapt i u uDir := by
  simp only [subDiscreteH1SeminormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [mirror_comp, Function.comp_apply]
  have hdist := hg.dist_le_mul (u (M.faceCell σ)) (M.mirror u uDir (M.faceCell σ) σ)
  rw [Real.dist_eq, Real.dist_eq] at hdist
  have hsq : (g (u (M.faceCell σ)) - g (M.mirror u uDir (M.faceCell σ) σ)) ^ 2 ≤
      (L : ℝ) ^ 2 * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := by
    rw [← sq_abs, ← sq_abs (u _ - _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
  calc M.transmissivity σ * _ ≤
        M.transmissivity σ * ((L : ℝ) ^ 2 *
          (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (M.transmissivity_pos σ).le
    _ = (L : ℝ) ^ 2 *
          (M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2) := by
        ring

end ReconstructionsAndAverages

/-! ### 2. Lipschitz Projection Stability in the Discrete $H^1$ Seminorm -/

section LipschitzProjection

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- For every cell `K` and face `σ ∈ M.cellFaces K`,
`M.regularity * Metric.diam (M.cell K) ≤ M.distCellFace K σ`. -/
theorem regularity_mul_diam_cell_le_distCellFace {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    M.regularity * Metric.diam (M.cell K) ≤ M.distCellFace K σ := by
  have hdiam_pos : 0 < Metric.diam (M.cell K) :=
    (M.distCellFace_pos hK).trans (M.distCellFace_lt_diam hK)
  rw [← le_div_iff₀ hdiam_pos]
  have hle1 : M.regularity ≤
      (1 / ((M.cellFaces K).card : ℝ)) * (M.cellFaces K).inf' (M.cellFaces_nonempty K) fun τ ↦
        M.distCellFace K τ / Metric.diam (M.cell K) :=
    Finset.inf'_le _ (Finset.mem_univ K)
  have hinv : 1 / ((M.cellFaces K).card : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (M.cellFaces_nonempty K).card_pos) (by positivity)
  have hnn : 0 ≤ (M.cellFaces K).inf' (M.cellFaces_nonempty K)
      (fun τ ↦ M.distCellFace K τ / Metric.diam (M.cell K)) :=
    (Finset.le_inf'_iff _ _).2 fun τ hτ ↦ (div_pos (M.distCellFace_pos hτ) hdiam_pos).le
  exact hle1.trans ((mul_le_of_le_one_left hnn hinv).trans (Finset.inf'_le _ hK))

private lemma integrableOn_cell_of_lipschitzOnWith {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzOnWith L f (closure Ω)) (K : M.Cell) :
    IntegrableOn f (M.cell K) volume := by
  have hsub : closure (M.cell K) ⊆ closure Ω := closure_mono (M.cell_subset K)
  exact ((hf.continuousOn.mono hsub).integrableOn_compact
    (M.isCompact_closure_cell K)).mono_set subset_closure

private lemma integrableOn_face_of_lipschitzOnWith {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzOnWith L f (closure Ω)) (σ : M.Face) :
    IntegrableOn f (M.face σ) μHE[d - 1] := by
  have hK := M.mem_cellFaces_faceCell σ
  have hsub : M.face σ ⊆ closure Ω :=
    Set.Subset.trans (fun _ hy ↦ frontier_subset_closure (M.frontier_cell_eq _ ▸ mem_biUnion hK hy))
      (closure_mono (M.cell_subset _))
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hcont : Continuous g := hg.continuous
  obtain ⟨C, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hcont.continuousOn
  have hint_g : IntegrableOn g (M.face σ) μHE[d - 1] :=
    Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
      hcont.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)
  exact hint_g.congr_fun (fun y hy ↦ (hfg (hsub hy)).symm) (M.measurableSet_face σ)

private lemma closure_cell_subset_closure_domain (K : M.Cell) :
    closure (M.cell K) ⊆ closure Ω :=
  closure_mono (M.cell_subset K)

private lemma face_subset_closure_cell {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.face σ ⊆ closure (M.cell K) :=
  fun _ hy ↦ frontier_subset_closure (M.frontier_cell_eq K ▸ mem_biUnion hK hy)

/-- On an internal face `σ` incident to cells `K` and `C`, the cell averages of an $L$-Lipschitz
function on $\overline{\Omega}$ satisfy
$|M.\mathrm{cellAvg}\, f\, K - M.\mathrm{cellAvg}\, f\, C|
  \le L (\mathrm{diam}(K) + \mathrm{diam}(C))$. -/
theorem cellAvg_sub_cellAvg_le_of_lipschitz {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzOnWith L f (closure Ω)) {σ : M.Face}
    {K C : M.Cell} (hK : σ ∈ M.cellFaces K) (hC : σ ∈ M.cellFaces C) :
    |M.cellAvg f K - M.cellAvg f C| ≤
      (L : ℝ) * (Metric.diam (M.cell K) + Metric.diam (M.cell C)) := by
  obtain ⟨y₀, hy₀⟩ := M.face_nonempty σ
  have hy₀K : y₀ ∈ closure (M.cell K) := face_subset_closure_cell M hK hy₀
  have hy₀C : y₀ ∈ closure (M.cell C) := face_subset_closure_cell M hC hy₀
  have hy₀Ω : y₀ ∈ closure Ω := closure_cell_subset_closure_domain M K hy₀K
  have hbd_cell (A : M.Cell) (hy₀A : y₀ ∈ closure (M.cell A)) :
      |M.cellAvg f A - f y₀| ≤ (L : ℝ) * Metric.diam (M.cell A) := by
    have hsub : M.cellAvg f A - f y₀ = M.cellAvg (fun x ↦ f x - f y₀) A := by
      rw [cellAvg_def, cellAvg_def]
      simp_rw [sub_eq_add_neg]
      rw [integral_add (integrableOn_cell_of_lipschitzOnWith M hf A)
        (integrableOn_const (cell_measure_lt_top M A).ne),
        setIntegral_const, smul_eq_mul, ← cellMeasure_def]
      have hne := (M.cellMeasure_pos A).ne'; field_simp
    rw [hsub]
    refine M.abs_cellAvg_le ((integrableOn_cell_of_lipschitzOnWith M hf A).sub
      (integrableOn_const (cell_measure_lt_top M A).ne)) fun x hx ↦ ?_
    have hd := hf.dist_le_mul x (closure_cell_subset_closure_domain M A (subset_closure hx)) y₀ hy₀Ω
    rw [Real.dist_eq] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem (M.cell_isBounded A).closure (subset_closure hx) hy₀A
  calc |M.cellAvg f K - M.cellAvg f C|
      = |(M.cellAvg f K - f y₀) - (M.cellAvg f C - f y₀)| := by ring_nf
    _ ≤ |M.cellAvg f K - f y₀| + |M.cellAvg f C - f y₀| := abs_sub _ _
    _ ≤ (L : ℝ) * Metric.diam (M.cell K) + (L : ℝ) * Metric.diam (M.cell C) :=
        add_le_add (hbd_cell K hy₀K) (hbd_cell C hy₀C)
    _ = (L : ℝ) * (Metric.diam (M.cell K) + Metric.diam (M.cell C)) := by ring

/-- On any face `σ ∈ M.cellFaces K`, the cell and face averages of an $L$-Lipschitz function on
$\overline{\Omega}$ satisfy $|M.\mathrm{cellAvg}\, f\, K - M.\mathrm{faceAvg}\, f\, \sigma|
  \le L\,\mathrm{diam}(K)$. -/
theorem cellAvg_sub_faceAvg_le_of_lipschitz {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzOnWith L f (closure Ω)) {K : M.Cell} {σ : M.Face}
    (hK : σ ∈ M.cellFaces K) :
    |M.cellAvg f K - M.faceAvg f σ| ≤ (L : ℝ) * Metric.diam (M.cell K) := by
  have hintK := integrableOn_cell_of_lipschitzOnWith M hf K
  have hintσ := integrableOn_face_of_lipschitzOnWith M hf σ
  have hstep1 : ∀ y ∈ M.face σ,
      |M.cellAvg f K - f y| ≤ (L : ℝ) * Metric.diam (M.cell K) := fun y hy ↦ by
    have hyK : y ∈ closure (M.cell K) := face_subset_closure_cell M hK hy
    have hyΩ : y ∈ closure Ω := closure_cell_subset_closure_domain M K hyK
    have hsub : M.cellAvg f K - f y = M.cellAvg (fun x ↦ f x - f y) K := by
      rw [cellAvg_def, cellAvg_def]; simp_rw [sub_eq_add_neg]
      rw [integral_add hintK (integrableOn_const (cell_measure_lt_top M K).ne),
        setIntegral_const, smul_eq_mul, ← cellMeasure_def]
      have hne := (M.cellMeasure_pos K).ne'; field_simp
    rw [hsub]
    refine M.abs_cellAvg_le (hintK.sub (integrableOn_const (cell_measure_lt_top M K).ne))
      fun x hx ↦ ?_
    have hd := hf.dist_le_mul x (closure_cell_subset_closure_domain M K (subset_closure hx)) y hyΩ
    rw [Real.dist_eq] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem (M.cell_isBounded K).closure (subset_closure hx) hyK
  have hsub2 : M.cellAvg f K - M.faceAvg f σ = M.faceAvg (fun y ↦ M.cellAvg f K - f y) σ := by
    have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ M.cellAvg f K) (M.face σ)
        μHE[d - 1] := integrableOn_const (M.euclideanHausdorffMeasure_face_lt_top σ).ne
    rw [faceAvg_def, faceAvg_def, integral_sub hint_c hintσ, setIntegral_const, smul_eq_mul,
      ← faceMeasure_def]
    have hne := (M.faceMeasure_pos σ).ne'; field_simp
  rw [hsub2]
  exact M.abs_faceAvg_le ((integrableOn_const
    (M.euclideanHausdorffMeasure_face_lt_top σ).ne).sub hintσ) hstep1

private lemma sedrakyan_two {a b c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    (a + b) ^ 2 / (c + e) ≤ a ^ 2 / c + b ^ 2 / e := by
  have hce : 0 < c + e := add_pos hc he
  rw [div_add_div _ _ hc.ne' he.ne', div_le_div_iff₀ hce (mul_pos hc he)]
  nlinarith [sq_nonneg (a * e - b * c)]

private lemma halfDiamond_diam_sq_bound {K : M.Cell} {σ : M.Face} (hK : σ ∈ M.cellFaces K) :
    M.faceMeasure σ * Metric.diam (M.cell K) ^ 2 / M.distCellFace K σ ≤
      (d / M.regularity ^ 2) * volume.real (M.halfDiamond K σ) := by
  have hreg := M.regularity_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 M.dim_pos
  have hdist_pos := M.distCellFace_pos hK
  have hreg_le := M.regularity_mul_diam_cell_le_distCellFace hK
  have hdiam_nn : 0 ≤ Metric.diam (M.cell K) := Metric.diam_nonneg
  have hsq : M.regularity ^ 2 * Metric.diam (M.cell K) ^ 2 ≤ M.distCellFace K σ ^ 2 := by
    calc M.regularity ^ 2 * Metric.diam (M.cell K) ^ 2
        = (M.regularity * Metric.diam (M.cell K)) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ M.distCellFace K σ ^ 2 := pow_le_pow_left₀ (mul_nonneg hreg.le hdiam_nn) hreg_le 2
  rw [M.volume_real_halfDiamond hK,
    show (d / M.regularity ^ 2) * (M.faceMeasure σ * M.distCellFace K σ / d) =
      M.faceMeasure σ * M.distCellFace K σ / M.regularity ^ 2 by
      have := hd_pos.ne'; field_simp,
    div_le_div_iff₀ hdist_pos (sq_pos_of_pos hreg)]
  calc M.faceMeasure σ * Metric.diam (M.cell K) ^ 2 * M.regularity ^ 2
      = M.faceMeasure σ * (M.regularity ^ 2 * Metric.diam (M.cell K) ^ 2) := by ring
    _ ≤ M.faceMeasure σ * M.distCellFace K σ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (M.faceMeasure_pos σ).le
    _ = M.faceMeasure σ * M.distCellFace K σ * M.distCellFace K σ := by ring

/-- **Lipschitz projection stability (`[EGH00, Lemma 9.4]`)**: for every $L$-Lipschitz function
`f` on $\overline{\Omega}$, the discrete $H^1$ seminorm squared of its cell and face integral
averages satisfies
$|(\bar{f}_K, \bar{f}_\sigma)|_{1, \mathcal{T}}^2
  \le \frac{d}{\mathrm{reg}_{\mathcal{T}}^2}\,\mathrm{vol}(\Omega)\,L^2$. -/
theorem discreteH1SeminormSq_cellAvg_le {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzOnWith L f (closure Ω)) :
    M.discreteH1SeminormSq (M.cellAvg f) (M.faceAvg f) ≤
      (d / M.regularity ^ 2) * volume.real Ω * (L : ℝ) ^ 2 := by
  rw [M.discreteH1SeminormSq_eq_sum_univ, ← M.sum_volume_real_diamond_eq_volume_real,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hK := M.mem_cellFaces_faceCell σ
  rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
  · obtain ⟨C, hKC, hC⟩ := M.otherCell_of_mem_intFaces hσ hK
    rw [M.mirror_int _ _ hσ hKC hK hC, M.transmissivity_def,
      M.distFace_int_eq_add hσ hKC hK hC]
    have hdiff := M.cellAvg_sub_cellAvg_le_of_lipschitz hf hK hC
    have hsq : (M.cellAvg f (M.faceCell σ) - M.cellAvg f C) ^ 2 ≤
        (L : ℝ) ^ 2 * (Metric.diam (M.cell (M.faceCell σ)) + Metric.diam (M.cell C)) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hpos_sum : 0 < M.distCellFace (M.faceCell σ) σ + M.distCellFace C σ :=
      add_pos (M.distCellFace_pos hK) (M.distCellFace_pos hC)
    have hsed := sedrakyan_two (a := Metric.diam (M.cell (M.faceCell σ)))
      (b := Metric.diam (M.cell C)) (M.distCellFace_pos hK) (M.distCellFace_pos hC)
    have hhdK := halfDiamond_diam_sq_bound M hK
    have hhdC := halfDiamond_diam_sq_bound M hC
    have hdiam_vol : volume.real (M.diamond σ) =
        volume.real (M.halfDiamond (M.faceCell σ) σ) + volume.real (M.halfDiamond C σ) := by
      rw [M.volume_real_diamond σ, M.distFace_int_eq_add hσ hKC hK hC,
        M.volume_real_halfDiamond hK, M.volume_real_halfDiamond hC]; ring
    calc M.faceMeasure σ / (M.distCellFace (M.faceCell σ) σ + M.distCellFace C σ) *
          (M.cellAvg f (M.faceCell σ) - M.cellAvg f C) ^ 2
        ≤ M.faceMeasure σ / (M.distCellFace (M.faceCell σ) σ + M.distCellFace C σ) *
            ((L : ℝ) ^ 2 *
              (Metric.diam (M.cell (M.faceCell σ)) + Metric.diam (M.cell C)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (div_pos (M.faceMeasure_pos σ) hpos_sum).le
      _ = (L : ℝ) ^ 2 * (M.faceMeasure σ *
            ((Metric.diam (M.cell (M.faceCell σ)) + Metric.diam (M.cell C)) ^ 2 /
              (M.distCellFace (M.faceCell σ) σ + M.distCellFace C σ))) := by ring
      _ ≤ (L : ℝ) ^ 2 * (M.faceMeasure σ *
            (Metric.diam (M.cell (M.faceCell σ)) ^ 2 / M.distCellFace (M.faceCell σ) σ +
              Metric.diam (M.cell C) ^ 2 / M.distCellFace C σ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsed (M.faceMeasure_pos σ).le)
            (sq_nonneg _)
      _ = (L : ℝ) ^ 2 *
            (M.faceMeasure σ * Metric.diam (M.cell (M.faceCell σ)) ^ 2 /
                M.distCellFace (M.faceCell σ) σ +
              M.faceMeasure σ * Metric.diam (M.cell C) ^ 2 / M.distCellFace C σ) := by ring
      _ ≤ (L : ℝ) ^ 2 * ((d / M.regularity ^ 2) *
            (volume.real (M.halfDiamond (M.faceCell σ) σ) +
              volume.real (M.halfDiamond C σ))) := by
          gcongr; linarith
      _ = d / M.regularity ^ 2 * volume.real (M.diamond σ) * (L : ℝ) ^ 2 := by
          rw [hdiam_vol]; ring
  · rw [M.mirror_dir _ _ _ hσ, M.transmissivity_def,
      M.distFace_ext_eq (M.not_mem_intFaces_of_dir_or_neu (Or.inl hσ)) hK]
    have hdiff := M.cellAvg_sub_faceAvg_le_of_lipschitz hf hK
    have hsq : (M.cellAvg f (M.faceCell σ) - M.faceAvg f σ) ^ 2 ≤
        (L : ℝ) ^ 2 * Metric.diam (M.cell (M.faceCell σ)) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hhdK := halfDiamond_diam_sq_bound M hK
    have hdiam_vol : volume.real (M.diamond σ) =
        volume.real (M.halfDiamond (M.faceCell σ) σ) := by
      rw [M.diamond_ext (M.not_mem_intFaces_of_dir_or_neu (Or.inl hσ)) hK]
    calc M.faceMeasure σ / M.distCellFace (M.faceCell σ) σ *
          (M.cellAvg f (M.faceCell σ) - M.faceAvg f σ) ^ 2
        ≤ M.faceMeasure σ / M.distCellFace (M.faceCell σ) σ *
            ((L : ℝ) ^ 2 * Metric.diam (M.cell (M.faceCell σ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq
            (div_pos (M.faceMeasure_pos σ) (M.distCellFace_pos hK)).le
      _ = (L : ℝ) ^ 2 * (M.faceMeasure σ * Metric.diam (M.cell (M.faceCell σ)) ^ 2 /
            M.distCellFace (M.faceCell σ) σ) := by ring
      _ ≤ (L : ℝ) ^ 2 * ((d / M.regularity ^ 2) *
            volume.real (M.halfDiamond (M.faceCell σ) σ)) :=
          mul_le_mul_of_nonneg_left hhdK (sq_nonneg _)
      _ = d / M.regularity ^ 2 * volume.real (M.diamond σ) * (L : ℝ) ^ 2 := by
          rw [hdiam_vol]; ring
  · rw [M.mirror_neu _ _ hσ hK, sub_self, sq, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
      measureReal_nonneg) (sq_nonneg _)

/-- **Pointwise center evaluation stability**: for every $L$-Lipschitz function `f` on
$\overline{\Omega}$, evaluating `f` at cell centers `M.center K` and Dirichlet orthogonal
projections `M.boundaryProj (M.faceCell σ) σ` yields the sharper discrete $H^1$ seminorm bound
`d * volume.real Ω * L ^ 2` independent of `M.regularity`. -/
theorem discreteH1SeminormSq_center_le {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LipschitzOnWith L f (closure Ω)) :
    M.discreteH1SeminormSq (fun K ↦ f (M.center K))
        (fun σ ↦ f (M.boundaryProj (M.faceCell σ) σ)) ≤
      d * volume.real Ω * (L : ℝ) ^ 2 := by
  rw [M.discreteH1SeminormSq_eq_sum_univ, ← M.sum_volume_real_diamond_eq_volume_real,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hK := M.mem_cellFaces_faceCell σ
  have hxK : M.center (M.faceCell σ) ∈ closure Ω :=
    closure_cell_subset_closure_domain M _ (subset_closure (M.center_mem _))
  by_cases hN : σ ∈ M.neuFaces
  · rw [M.mirror_neu _ _ hN hK, sub_self, sq, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg) (sq_nonneg _)
  · have hmc : M.mirror (fun K ↦ f (M.center K))
        (fun τ ↦ f (M.boundaryProj (M.faceCell τ) τ)) (M.faceCell σ) σ =
        f (M.mirrorCenter (M.faceCell σ) σ) :=
      mirror_comp M f M.center (fun τ ↦ M.boundaryProj (M.faceCell τ) τ) (M.faceCell σ) σ
    rw [hmc]
    have hxM : M.mirrorCenter (M.faceCell σ) σ ∈ closure Ω := by
      rcases M.mem_int_or_dir_or_neu σ with hσ | hσ | hσ
      · obtain ⟨C, hKC, hC⟩ := M.otherCell_of_mem_intFaces hσ hK
        rw [M.mirrorCenter_def, M.mirror_int _ _ hσ hKC hK hC]
        exact closure_cell_subset_closure_domain M C (subset_closure (M.center_mem C))
      · rw [M.mirrorCenter_def, M.mirror_dir _ _ _ hσ]
        exact closure_cell_subset_closure_domain M _
          (face_subset_closure_cell M hK (M.boundaryProj_mem_and_dist (Or.inl hσ) hK).1)
      · exact absurd hσ hN
    have hdist_eq : dist (M.center (M.faceCell σ)) (M.mirrorCenter (M.faceCell σ) σ) =
        M.distFace σ := by
      rw [dist_comm, dist_eq_norm, M.mirrorCenter_sub_center hK hN, norm_smul,
        M.outNormal_norm _ _ hK, mul_one, Real.norm_of_nonneg (M.distFace_pos σ).le]
    have hlip := hf.dist_le_mul _ hxK _ hxM
    rw [Real.dist_eq, hdist_eq] at hlip
    have hsq : (f (M.center (M.faceCell σ)) - f (M.mirrorCenter (M.faceCell σ) σ)) ^ 2 ≤
        (L : ℝ) ^ 2 * M.distFace σ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [M.volume_real_diamond_eq_transmissivity σ]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 M.dim_pos
    calc M.transmissivity σ *
          (f (M.center (M.faceCell σ)) - f (M.mirrorCenter (M.faceCell σ) σ)) ^ 2
        ≤ M.transmissivity σ * ((L : ℝ) ^ 2 * M.distFace σ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (M.transmissivity_pos σ).le
      _ = d * (M.transmissivity σ * M.distFace σ ^ 2 / d) * (L : ℝ) ^ 2 := by
          have := hd_pos.ne'; field_simp

end LipschitzProjection

/-! ### 3. Discrete Poincaré Coercivity and Nontrivial Witnesses -/

section DiscretePoincare

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- Symmetric internal-face conductance matrix `wInt K L` summing `M.transmissivity σ` over
internal faces shared by distinct cells `K ≠ L`. -/
private def meshIntWeight (K L : M.Cell) : ℝ := by
  classical
  exact if K = L then 0
  else ∑ σ ∈ M.intFaces,
    if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L then M.transmissivity σ else 0

/-- Lumped Dirichlet boundary conductance `wDir K` summing `M.transmissivity σ` over Dirichlet
faces incident to cell `K`. -/
private def meshDirWeight (K : M.Cell) : ℝ := by
  classical
  exact ∑ σ ∈ M.dirFaces, if M.faceCell σ = K then M.transmissivity σ else 0

private lemma meshIntWeight_nonneg (K L : M.Cell) : 0 ≤ meshIntWeight M K L := by
  classical
  unfold meshIntWeight; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun σ _ ↦ by
      split_ifs
      · exact (M.transmissivity_pos σ).le
      · exact le_rfl

private lemma meshIntWeight_symm (K L : M.Cell) :
    meshIntWeight M K L = meshIntWeight M L K := by
  classical
  unfold meshIntWeight
  by_cases hKL : K = L
  · subst hKL; simp
  · rw [ite_eq_right hKL, ite_eq_right (Ne.symm hKL)]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      by_cases hK : σ ∈ M.cellFaces K <;> by_cases hL : σ ∈ M.cellFaces L <;> simp [hK, hL]

private lemma meshDirWeight_nonneg (K : M.Cell) : 0 ≤ meshDirWeight M K := by
  classical
  unfold meshDirWeight
  exact Finset.sum_nonneg fun σ _ ↦ by
    split_ifs
    · exact (M.transmissivity_pos σ).le
    · exact le_rfl

private lemma dirichletEnergy_meshWeights_eq (u : M.Cell → ℝ) :
    dirichletEnergy (meshIntWeight M) (meshDirWeight M) u =
      M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  classical
  rw [dirichletEnergy_def, M.discreteH1SeminormSq_def]
  congr 1
  · have hpair : ∀ σ ∈ M.intFaces,
        ∑ K : M.Cell, ∑ L : M.Cell,
          (if K = L then 0 else if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L
            then M.transmissivity σ * (u K - u L) ^ 2 else 0) =
          2 * (M.transmissivity σ *
            (u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ) ^ 2) := by
      intro σ hσ
      have hK := M.mem_cellFaces_faceCell σ
      obtain ⟨C, hKC, hC⟩ := M.otherCell_of_mem_intFaces hσ hK
      obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
      have hmem_iff (A : M.Cell) : σ ∈ M.cellFaces A ↔ A = M.faceCell σ ∨ A = C := by
        rw [hiff A]
        rcases (hiff (M.faceCell σ)).1 hK with h1 | h1 <;>
          rcases (hiff C).1 hC with h2 | h2
        · exact absurd (h1.trans h2.symm) hKC
        · simp [h1, h2]
        · simp [h1, h2, or_comm]
        · exact absurd (h1.trans h2.symm) hKC
      have hinner (A : M.Cell) :
          (∑ L : M.Cell, if A = L then 0 else
            if σ ∈ M.cellFaces A ∧ σ ∈ M.cellFaces L
              then M.transmissivity σ * (u A - u L) ^ 2 else 0) =
          if A = M.faceCell σ then M.transmissivity σ * (u (M.faceCell σ) - u C) ^ 2
          else if A = C then M.transmissivity σ * (u C - u (M.faceCell σ)) ^ 2
          else 0 := by
        by_cases hA1 : A = M.faceCell σ
        · subst hA1; rw [ite_eq_left rfl, Finset.sum_eq_single C]
          · simp [hKC, hK, hC]
          · intro L _ hLC
            by_cases hLA : M.faceCell σ = L
            · simp [hLA]
            · have hnot : σ ∉ M.cellFaces L := fun hL ↦
                ((hmem_iff L).1 hL).elim (fun h ↦ hLA h.symm) hLC
              simp [hLA, hnot]
          · intro h; exact absurd (Finset.mem_univ C) h
        · rw [ite_eq_right hA1]
          by_cases hA2 : A = C
          · rw [ite_eq_left hA2, hA2, Finset.sum_eq_single (M.faceCell σ)]
            · simp [hKC.symm, hK, hC]
            · intro L _ hLfc
              by_cases hLC : C = L
              · simp [hLC]
              · have hnot : σ ∉ M.cellFaces L := fun hL ↦
                  ((hmem_iff L).1 hL).elim hLfc (fun h ↦ hLC h.symm)
                simp [hLC, hnot]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hA2]
            refine Finset.sum_eq_zero fun L _ ↦ ?_
            have hnot : σ ∉ M.cellFaces A := fun hA ↦
              ((hmem_iff A).1 hA).elim hA1 hA2
            simp [hnot]
      simp_rw [hinner]
      have hsum2 : (∑ K : M.Cell, if K = M.faceCell σ then
            M.transmissivity σ * (u (M.faceCell σ) - u C) ^ 2
          else if K = C then M.transmissivity σ * (u C - u (M.faceCell σ)) ^ 2 else 0) =
          M.transmissivity σ * (u (M.faceCell σ) - u C) ^ 2 +
            M.transmissivity σ * (u C - u (M.faceCell σ)) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (M.faceCell σ)), ite_eq_left rfl]
        congr 1
        rw [Finset.sum_eq_single C]
        · simp [hKC.symm]
        · intro K hK' hKC'; simp [(Finset.mem_erase.1 hK').1, hKC']
        · intro h; exact absurd (Finset.mem_erase.2 ⟨hKC.symm, Finset.mem_univ C⟩) h
      rw [hsum2, M.mirror_int u (fun _ ↦ 0) hσ hKC hK hC]; ring
    have hexpand : ∑ K : M.Cell, ∑ L : M.Cell, meshIntWeight M K L * (u K - u L) ^ 2 =
        ∑ σ ∈ M.intFaces, ∑ K : M.Cell, ∑ L : M.Cell,
          (if K = L then 0 else if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L
            then M.transmissivity σ * (u K - u L) ^ 2 else 0) := by
      have hstep (K L : M.Cell) :
          meshIntWeight M K L * (u K - u L) ^ 2 =
            ∑ σ ∈ M.intFaces,
              (if K = L then 0 else if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L
                then M.transmissivity σ * (u K - u L) ^ 2 else 0) := by
        unfold meshIntWeight
        by_cases hKL : K = L
        · subst hKL; simp
        · rw [ite_eq_right hKL, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [ite_eq_right hKL]; split_ifs <;> simp
      simp_rw [hstep]
      calc ∑ K : M.Cell, ∑ L : M.Cell, ∑ σ ∈ M.intFaces,
              (if K = L then 0 else if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L
                then M.transmissivity σ * (u K - u L) ^ 2 else 0)
          = ∑ K : M.Cell, ∑ σ ∈ M.intFaces, ∑ L : M.Cell,
              (if K = L then 0 else if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L
                then M.transmissivity σ * (u K - u L) ^ 2 else 0) :=
            Finset.sum_congr rfl fun K _ ↦ Finset.sum_comm
        _ = ∑ σ ∈ M.intFaces, ∑ K : M.Cell, ∑ L : M.Cell,
              (if K = L then 0 else if σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L
                then M.transmissivity σ * (u K - u L) ^ 2 else 0) := Finset.sum_comm
    rw [hexpand, Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    ring
  · have hdir : ∑ K : M.Cell, meshDirWeight M K * (u K) ^ 2 =
        ∑ σ ∈ M.dirFaces, M.transmissivity σ * (u (M.faceCell σ) - 0) ^ 2 := by
      simp_rw [meshDirWeight, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.sum_eq_single (M.faceCell σ)]
      · simp
      · intro K _ hK; simp [Ne.symm hK]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hdir

/-- **Fixed-mesh discrete Poincaré coercivity** (`[EGH00, Lemma 9.1]`, network form):
if every cell `K` of `M` is connected by a chain of shared internal faces to some cell incident
to a Dirichlet face, then there exists `C > 0` such that for every cell field `u : M.Cell → ℝ`,
$\int_\Omega (u_{\mathcal{T}}(x))^2\,dx \le C\, |u|_{1, \mathcal{T}}^2$
(with zero Dirichlet trace). -/
theorem exists_discretePoincare_of_connected_dirichlet
    (hconn : ∀ K : M.Cell, ∃ (D : M.Cell) (l : List M.Cell),
      l.head? = some K ∧ l.getLast? = some D ∧
      l.IsChain (fun A B ↦ A ≠ B ∧ ∃ σ ∈ M.intFaces, σ ∈ M.cellFaces A ∧ σ ∈ M.cellFaces B) ∧
      ∃ σ ∈ M.dirFaces, M.faceCell σ = D) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : M.Cell → ℝ,
      ∫ x in Ω, (M.cellInterp u x) ^ 2 ≤ C * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  classical
  have hNet : IsConnectedDirichletNetwork (meshIntWeight M) (meshDirWeight M) := by
    refine ⟨meshIntWeight_nonneg M, meshIntWeight_symm M, meshDirWeight_nonneg M, fun K ↦ ?_⟩
    obtain ⟨D, l, hhead, hlast, hch, σD, hσD, hfcD⟩ := hconn K
    refine ⟨D, l, hhead, hlast, ?_, ?_⟩
    · exact hch.imp fun {A B} ⟨hAB, σ, hσ, hA, hB⟩ ↦ by
        unfold meshIntWeight; rw [ite_eq_right hAB]
        have hterm : M.transmissivity σ ≤
            ∑ τ ∈ M.intFaces, if τ ∈ M.cellFaces A ∧ τ ∈ M.cellFaces B
              then M.transmissivity τ else 0 := by
          have := Finset.single_le_sum (s := M.intFaces)
            (f := fun τ ↦ if τ ∈ M.cellFaces A ∧ τ ∈ M.cellFaces B then M.transmissivity τ else 0)
            (fun τ _ ↦ by split_ifs <;> [exact (M.transmissivity_pos τ).le; exact le_rfl]) hσ
          simpa [hA, hB] using this
        exact (M.transmissivity_pos σ).trans_le hterm
    · unfold meshDirWeight
      have hterm : M.transmissivity σD ≤
          ∑ τ ∈ M.dirFaces, if M.faceCell τ = D then M.transmissivity τ else 0 := by
        have := Finset.single_le_sum (s := M.dirFaces)
          (f := fun τ ↦ if M.faceCell τ = D then M.transmissivity τ else 0)
          (fun τ _ ↦ by split_ifs <;> [exact (M.transmissivity_pos τ).le; exact le_rfl]) hσD
        simpa [hfcD] using this
      exact (M.transmissivity_pos σD).trans_le hterm
  obtain ⟨c, hc_pos, hc⟩ := exists_coercive_const_dirichletEnergy hNet
  let mMax : ℝ := Finset.univ.sup' Finset.univ_nonempty M.cellMeasure
  have hmMax_pos : 0 < mMax := by
    obtain ⟨K₀⟩ := M.cellNonempty
    exact (M.cellMeasure_pos K₀).trans_le (Finset.le_sup' M.cellMeasure (Finset.mem_univ K₀))
  refine ⟨mMax / c, div_pos hmMax_pos hc_pos, fun u ↦ ?_⟩
  rw [M.setIntegral_sq_cellInterp_eq_sum u, ← dirichletEnergy_meshWeights_eq M u]
  have h1 : ∑ K : M.Cell, M.cellMeasure K * (u K) ^ 2 ≤ mMax * ∑ K : M.Cell, (u K) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun K _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' M.cellMeasure (Finset.mem_univ K)) (sq_nonneg _)
  have h2 : c * ∑ K : M.Cell, (u K) ^ 2 ≤ dirichletEnergy (meshIntWeight M) (meshDirWeight M) u :=
    hc u
  have h3 : ∑ K : M.Cell, (u K) ^ 2 ≤
      (1 / c) * dirichletEnergy (meshIntWeight M) (meshDirWeight M) u := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]; exact h2
  calc ∑ K : M.Cell, M.cellMeasure K * (u K) ^ 2
      ≤ mMax * ∑ K : M.Cell, (u K) ^ 2 := h1
    _ ≤ mMax * ((1 / c) * dirichletEnergy (meshIntWeight M) (meshDirWeight M) u) :=
        mul_le_mul_of_nonneg_left h3 hmMax_pos.le
    _ = mMax / c * dirichletEnergy (meshIntWeight M) (meshDirWeight M) u := by ring

end DiscretePoincare

end AdmissibleMesh

/-! ### 4. `[Nontrivial]` Positive and Sharpness Witnesses on 2D Cartesian Grids -/

section Witnesses

/-- Positive `[Nontrivial]` witness: on the 2D non-uniform mixed-boundary Cartesian grid
`cartesianWitness2D`, there exists a discrete field `u` whose reconstruction has strictly positive
$L^2$ norm and strictly positive homogeneous discrete $H^1$ seminorm. -/
private theorem exists_nontrivial_discreteH1_witness :
    ∃ (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (M : AdmissibleMesh.{0, 0} 2 Ω ΓD ΓN)
      (u : M.Cell → ℝ),
      Nontrivial M.Cell ∧
      0 < ∫ x in Ω, (M.cellInterp u x) ^ 2 ∧
      0 < M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  obtain ⟨Ω, ΓD, ΓN, M, hnt, _, ⟨σD, hσD⟩, _⟩ := exists_nontrivial_admissibleMesh_2D
  refine ⟨Ω, ΓD, ΓN, M, fun _ ↦ 1, hnt, ?_, ?_⟩
  · rw [M.setIntegral_sq_cellInterp_eq_sum]
    obtain ⟨K₀⟩ := M.cellNonempty
    have hterm : M.cellMeasure K₀ * (1 : ℝ) ^ 2 ≤ ∑ K : M.Cell, M.cellMeasure K * (1 : ℝ) ^ 2 :=
      Finset.single_le_sum (fun K _ ↦ mul_nonneg (M.cellMeasure_pos K).le (sq_nonneg _))
        (Finset.mem_univ K₀)
    linarith [M.cellMeasure_pos K₀]
  · rw [M.discreteH1SeminormSq_def]
    have hnn_int : 0 ≤ ∑ σ ∈ M.intFaces,
        M.transmissivity σ *
          ((1 : ℝ) - M.mirror (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (M.faceCell σ) σ) ^ 2 :=
      Finset.sum_nonneg fun σ _ ↦ mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)
    have hterm : M.transmissivity σD * ((1 : ℝ) - 0) ^ 2 ≤
        ∑ σ ∈ M.dirFaces, M.transmissivity σ * ((1 : ℝ) - 0) ^ 2 :=
      Finset.single_le_sum (fun σ _ ↦ mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)) hσD
    linarith [M.transmissivity_pos σD]

/-- Sharpness (negative) `[Nontrivial]` witness: on a pure-Neumann 2D non-uniform Cartesian grid
(`M.dirFaces = ∅`), the constant unit field has strictly positive $L^2$ norm yet vanishing
homogeneous discrete $H^1$ seminorm, demonstrating that a nonempty Dirichlet boundary is sharp
for discrete Poincaré coercivity. -/
theorem exists_nonzero_zero_discreteH1_of_empty_dir :
    ∃ (Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin 2))) (M : AdmissibleMesh.{0, 0} 2 Ω ΓD ΓN)
      (u : M.Cell → ℝ),
      Nontrivial M.Cell ∧
      M.dirFaces = ∅ ∧
      0 < ∫ x in Ω, (M.cellInterp u x) ^ 2 ∧
      M.discreteH1SeminormSq u (fun _ ↦ 0) = 0 := by
  let G : CartesianGrid 2 :=
    { dim_pos := by decide
      nCells := fun _ ↦ 2
      nCells_pos := fun _ ↦ by decide
      width := fun _ j ↦ if j.1 = 0 then 1 else 1 / 10
      width_pos := fun _ j ↦ by split_ifs <;> norm_num
      isDirichlet := fun _ _ ↦ false }
  let M := G.toAdmissibleMesh
  have hnt : Nontrivial M.Cell := ⟨⟨fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2), fun h ↦
    absurd (congrFun h 0) (by decide)⟩⟩
  have hdir_empty : M.dirFaces = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    have hdir := (@Finset.mem_filter _ _ G.instDecidablePredIsDirFace _ _).1 hσ |>.2
    rcases hdir with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Bool.false_ne_true h
  refine ⟨G.domain, G.dirBoundary, G.neuBoundary, M, fun _ ↦ 1, hnt, hdir_empty, ?_, ?_⟩
  · rw [M.setIntegral_sq_cellInterp_eq_sum]
    obtain ⟨K₀⟩ := M.cellNonempty
    have hterm : M.cellMeasure K₀ * (1 : ℝ) ^ 2 ≤ ∑ K : M.Cell, M.cellMeasure K * (1 : ℝ) ^ 2 :=
      Finset.single_le_sum (fun K _ ↦ mul_nonneg (M.cellMeasure_pos K).le (sq_nonneg _))
        (Finset.mem_univ K₀)
    linarith [M.cellMeasure_pos K₀]
  · rw [M.discreteH1SeminormSq_def, hdir_empty, Finset.sum_empty, add_zero]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hK := M.mem_cellFaces_faceCell σ
    obtain ⟨L, hKL, hL⟩ := M.otherCell_of_mem_intFaces hσ hK
    rw [M.mirror_int (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) hσ hKL hK hL, sub_self, sq, mul_zero, mul_zero]

end Witnesses

end PaperLib.NumericalAnalysis.TPFA
