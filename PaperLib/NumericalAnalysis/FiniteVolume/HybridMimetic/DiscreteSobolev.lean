module

public import PaperLib.NumericalAnalysis.FiniteVolume.HybridMimetic.Mesh
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Discrete Sobolev Norms, Mollification BV Engine, and Mesh-Uniform Inequalities

Develops discrete $L^2$ and $H^1$ functional analysis on $d$-dimensional general polytopal
finite-volume meshes (`PaperLib.NumericalAnalysis.HybridMimetic.PolytopalMesh`) without
mesh orthogonality
assumptions: piecewise-constant reconstruction (`cellInterp`), discrete norms
(`discreteL2Norm`,
`discreteH1Norm`), smooth mollification BV estimates
(`integral_norm_fderiv_cellInterp_convolution_le`), unconditional $L^1(\mathbb{R}^d)$-translation
equicontinuity (`integral_abs_cellInterp_add_sub_le`), mesh-uniform discrete Sobolev inequalities
across all dimensions (`d ≥ 3` critical exponent $r = 2d/(d-2)$, `d = 2` for $1 \le r < \infty$,
`d = 1` $L^\infty$/$L^r$) with explicit mesh-independent constants.

## Main declarations

* `PolytopalMesh.cellInterp`, `PolytopalMesh.discreteL2NormSq`, `PolytopalMesh.discreteL2Norm`,
  `PolytopalMesh.discreteH1NormSq`, `PolytopalMesh.discreteH1Norm`
* `PolytopalMesh.sum_cell_face_faceMeasure_mul_abs_sub_le`,
  `PolytopalMesh.contDiff_cellInterp_convolution`,
  `PolytopalMesh.hasCompactSupport_cellInterp_convolution`,
  `PolytopalMesh.integral_norm_fderiv_cellInterp_convolution_le`,
  `PolytopalMesh.integral_abs_cellInterp_add_sub_le`
* `gnsConst`, `sobolevConstHigh`, `sobolevConst2D`, `sobolevConst1D`
* `exists_uniform_discreteSobolev_dim_ge_three`, `exists_uniform_discreteSobolev_dim_two`,
  `exists_uniform_discreteSobolev_dim_one`, `exists_uniform_discreteSobolev`,
  `exists_uniform_eLpNorm_discreteSobolev`
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology


namespace PaperLib.NumericalAnalysis.HybridMimetic

namespace PolytopalMesh

/-! ### 1. Piecewise-Constant Cell Reconstruction and Discrete Norms -/

section ReconstructionAndNorms

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Piecewise-constant spatial reconstruction $u_{\mathcal{T}}(x) = \sum_{K} u_K \mathbf{1}_K(x)$
associated with a discrete cell field `u : M.Cell → ℝ`, vanishing outside $\bigcup_K K$. -/
@[expose] def cellInterp (u : M.Cell → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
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
    (hx : ∀ K : M.Cell, x ∉ M.cell K) : M.cellInterp u x = 0 := by
  rw [cellInterp_def]; exact Finset.sum_eq_zero fun K _ ↦ indicator_of_notMem (hx K) _

@[simp, grind =]
theorem cellInterp_zero : M.cellInterp 0 = 0 := by ext x; simp [cellInterp_def]

theorem cellInterp_add (u v : M.Cell → ℝ) :
    M.cellInterp (u + v) = M.cellInterp u + M.cellInterp v := by
  ext x; simp only [cellInterp_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K _ ↦ by by_cases hx : x ∈ M.cell K <;> simp [hx]

theorem cellInterp_smul (c : ℝ) (u : M.Cell → ℝ) :
    M.cellInterp (c • u) = c • M.cellInterp u := by
  ext x; simp only [cellInterp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ by by_cases hx : x ∈ M.cell K <;> simp [hx]

theorem cellInterp_neg (u : M.Cell → ℝ) : M.cellInterp (-u) = -M.cellInterp u := by
  simpa using M.cellInterp_smul (-1) u

theorem cellInterp_sub (u v : M.Cell → ℝ) :
    M.cellInterp (u - v) = M.cellInterp u - M.cellInterp v := by
  rw [sub_eq_add_neg, M.cellInterp_add, M.cellInterp_neg, sub_eq_add_neg]

/-- Every piecewise-constant cell reconstruction is Borel measurable. -/
theorem measurable_cellInterp (u : M.Cell → ℝ) : Measurable (M.cellInterp u) :=
  Finset.measurable_sum _ fun K _ ↦ measurable_const.indicator (M.measurableSet_cell K)

theorem aestronglyMeasurable_cellInterp (u : M.Cell → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)) := by volume_tac) :
    AEStronglyMeasurable (M.cellInterp u) μ := (M.measurable_cellInterp u).aestronglyMeasurable

private lemma cell_measure_lt_top (K : M.Cell) : volume (M.cell K) < ⊤ :=
  (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top

include M in
lemma domain_measure_lt_top : volume Ω < ⊤ := by
  rw [← measure_congr M.ae_eq_iUnion_cell]
  exact (measure_iUnion_le _).trans_lt
    (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.2 fun K _ ↦ cell_measure_lt_top M K)

include M in
lemma domain_nullMeasurableSet : NullMeasurableSet Ω volume :=
  (MeasurableSet.iUnion M.measurableSet_cell).nullMeasurableSet.congr M.ae_eq_iUnion_cell

include M in
lemma volume_real_domain_pos : 0 < volume.real Ω := by
  rw [← M.sum_cellMeasure_eq_volume_real]; obtain ⟨K₀⟩ := M.cellNonempty
  exact (M.cellMeasure_pos K₀).trans_le
    (Finset.single_le_sum (fun K _ ↦ (M.cellMeasure_pos K).le) (Finset.mem_univ K₀))

private lemma support_cellInterp_subset (u : M.Cell → ℝ) :
    Function.support (M.cellInterp u) ⊆ Ω := fun x hx ↦ by
  by_contra hxΩ; exact hx (M.cellInterp_apply_of_not_mem u fun K hxK ↦ hxΩ (M.cell_subset K hxK))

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
  intro K s hKs ih; rw [Finset.sum_insert hKs]
  exact (memLp_indicator_const p (M.measurableSet_cell K).nullMeasurableSet (u K)
    (Or.inr ((hμ (M.cell K)).trans_lt (cell_measure_lt_top M K)).ne)).add ih

/-- Every piecewise-constant cell reconstruction is globally Lebesgue integrable on
$\mathbb{R}^d$. -/
theorem integrable_cellInterp (u : M.Cell → ℝ) : Integrable (M.cellInterp u) volume :=
  memLp_one_iff_integrable.1 (M.memLp_cellInterp u 1 le_rfl)

/-- Every piecewise-constant cell reconstruction has compact support. -/
theorem hasCompactSupport_cellInterp (u : M.Cell → ℝ) : HasCompactSupport (M.cellInterp u) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun K ↦ M.isCompact_closure_cell K) fun x hx ↦ ?_
  obtain ⟨K, hxK⟩ : ∃ K : M.Cell, x ∈ M.cell K := by
    by_contra hnot; push Not at hnot; exact hx (M.cellInterp_apply_of_not_mem u hnot)
  exact mem_iUnion.2 ⟨K, subset_closure hxK⟩

include M in
private lemma ae_mem_iUnion_cell :
    ∀ᵐ x ∂volume.restrict Ω, ∃ K : M.Cell, x ∈ M.cell K := by
  have heq : {a | ¬∃ K : M.Cell, a ∈ M.cell K} = (⋃ K : M.Cell, M.cell K)ᶜ := by ext; simp
  rw [ae_iff, heq, Measure.restrict_apply (MeasurableSet.iUnion M.measurableSet_cell).compl,
    show (⋃ K : M.Cell, M.cell K)ᶜ ∩ Ω = Ω \ ⋃ K : M.Cell, M.cell K by ext; simp [and_comm]]
  exact (ae_eq_set.1 M.ae_eq_iUnion_cell.symm).1

/-- Pointwise nonlinear composition commutes with `M.cellInterp` almost everywhere on `Ω`. -/
theorem cellInterp_comp_ae_eq (g : ℝ → ℝ) (u : M.Cell → ℝ) :
    M.cellInterp (g ∘ u) =ᵐ[volume.restrict Ω] fun x ↦ g (M.cellInterp u x) :=
  (ae_mem_iUnion_cell M).mono fun x ⟨K, hxK⟩ ↦ by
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

/-- Integral of `M.cellInterp u` on $\mathbb{R}^d$ equals $\sum_K m_K u_K$. -/
theorem integral_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x, M.cellInterp u x = ∑ K : M.Cell, M.cellMeasure K * u K := by
  simp_rw [cellInterp_def]
  rw [integral_finsetSum _ fun K _ ↦ (integrable_indicator_iff (M.measurableSet_cell K)).2
    (integrableOn_const (cell_measure_lt_top M K).ne)]
  exact Finset.sum_congr rfl fun K _ ↦ by
    rw [integral_indicator (M.measurableSet_cell K),
      setIntegral_const, smul_eq_mul, cellMeasure_def]

/-- Integral of `M.cellInterp u` over `Ω` equals $\sum_K m_K u_K$. -/
theorem setIntegral_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x in Ω, M.cellInterp u x = ∑ K : M.Cell, M.cellMeasure K * u K := by
  rw [← M.integral_cellInterp_eq_sum u, ← integral_indicator₀ (M.domain_nullMeasurableSet)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ω
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    exact (M.cellInterp_apply_of_not_mem u fun K hxK ↦ hx (M.cell_subset K hxK)).symm

/-- Squared $L^2(\Omega)$ norm of `M.cellInterp u`:
$\int_\Omega (u_{\mathcal{T}}(x))^2\,dx = \sum_K m_K u_K^2$. -/
theorem setIntegral_sq_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x in Ω, (M.cellInterp u x) ^ 2 = ∑ K : M.Cell, M.cellMeasure K * (u K) ^ 2 := by
  simp_rw [fun x ↦ (M.cellInterp_comp_of_map_zero (g := fun r : ℝ ↦ r ^ 2) (by norm_num) u x).symm]
  exact M.setIntegral_cellInterp_eq_sum _

/-- $L^1(\Omega)$ norm of `M.cellInterp u`:
$\int_\Omega |u_{\mathcal{T}}(x)|\,dx = \sum_K m_K |u_K|$. -/
theorem setIntegral_abs_cellInterp_eq_sum (u : M.Cell → ℝ) :
    ∫ x in Ω, |M.cellInterp u x| = ∑ K : M.Cell, M.cellMeasure K * |u K| := by
  simp_rw [fun x ↦ (M.cellInterp_comp_of_map_zero (g := abs) abs_zero u x).symm]
  exact M.setIntegral_cellInterp_eq_sum _

/-- $L^p(\Omega)$ norm raised to power `p > 0` of `M.cellInterp u`:
$\int_\Omega |u_{\mathcal{T}}(x)|^p\,dx = \sum_K m_K |u_K|^p$. -/
theorem setIntegral_rpow_abs_cellInterp_eq_sum {p : ℝ} (hp : 0 < p) (u : M.Cell → ℝ) :
    ∫ x in Ω, |M.cellInterp u x| ^ p = ∑ K : M.Cell, M.cellMeasure K * |u K| ^ p := by
  simp_rw [fun x ↦ (M.cellInterp_comp_of_map_zero (g := fun r : ℝ ↦ |r| ^ p)
    (by rw [abs_zero, Real.zero_rpow hp.ne']) u x).symm]; exact M.setIntegral_cellInterp_eq_sum _

theorem eLpNorm_cellInterp_restrict_eq (u : M.Cell → ℝ) (p : ℝ≥0∞) :
    eLpNorm (M.cellInterp u) p (volume.restrict Ω) = eLpNorm (M.cellInterp u) p volume :=
  eLpNorm_restrict_eq_of_support_subset (M.aestronglyMeasurable_cellInterp u)
    (support_cellInterp_subset M u)

theorem eLpNorm_cellInterp_ofReal_eq {r : ℝ} (hr : 0 < r) (u : M.Cell → ℝ) :
    eLpNorm (M.cellInterp u) (ENNReal.ofReal r) (volume.restrict Ω) =
      ENNReal.ofReal ((∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r)) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top (M.aestronglyMeasurable_cellInterp u _),
    eLpNorm', ENNReal.toReal_ofReal hr.le]
  have hint : IntegrableOn (fun x ↦ |M.cellInterp u x| ^ r) Ω volume := by
    rw [show (fun x ↦ |M.cellInterp u x| ^ r) = M.cellInterp (fun K ↦ |u K| ^ r) by
      ext x; exact (M.cellInterp_comp_of_map_zero (g := fun t : ℝ ↦ |t| ^ r)
        (by rw [abs_zero, Real.zero_rpow hr.ne']) u x).symm]
    exact (M.integrable_cellInterp _).integrableOn
  have hl : (∫⁻ x in Ω, ‖M.cellInterp u x‖ₑ ^ r) =
      ENNReal.ofReal (∫ x in Ω, |M.cellInterp u x| ^ r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  rw [hl, ← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]

/-- Discrete $L^2(\Omega)$ norm squared: $\|u\|_{0,\mathcal{M}}^2 = \sum_K m_K u_K^2$. -/
@[expose] def discreteL2NormSq (u : M.Cell → ℝ) : ℝ := ∑ K : M.Cell, M.cellMeasure K * (u K) ^ 2

theorem discreteL2NormSq_def (u : M.Cell → ℝ) :
    M.discreteL2NormSq u = ∑ K : M.Cell, M.cellMeasure K * (u K) ^ 2 := rfl

theorem discreteL2NormSq_nonneg (u : M.Cell → ℝ) : 0 ≤ M.discreteL2NormSq u :=
  Finset.sum_nonneg fun K _ ↦ mul_nonneg (M.cellMeasure_pos K).le (sq_nonneg _)

/-- Discrete $L^2(\Omega)$ norm: $\|u\|_{0,\mathcal{M}} = \bigl(\sum_K m_K u_K^2\bigr)^{1/2}$. -/
@[expose] def discreteL2Norm (u : M.Cell → ℝ) : ℝ := Real.sqrt (M.discreteL2NormSq u)

theorem discreteL2Norm_def (u : M.Cell → ℝ) :
    M.discreteL2Norm u = Real.sqrt (M.discreteL2NormSq u) := rfl

theorem discreteL2Norm_nonneg (u : M.Cell → ℝ) : 0 ≤ M.discreteL2Norm u := Real.sqrt_nonneg _

theorem discreteL2NormSq_eq_setIntegral_sq (u : M.Cell → ℝ) :
    M.discreteL2NormSq u = ∫ x in Ω, (M.cellInterp u x) ^ 2 :=
  (M.setIntegral_sq_cellInterp_eq_sum u).symm

theorem eLpNorm_cellInterp_two_eq (u : M.Cell → ℝ) :
    eLpNorm (M.cellInterp u) 2 (volume.restrict Ω) = ENNReal.ofReal (M.discreteL2Norm u) := by
  have h2 := M.eLpNorm_cellInterp_ofReal_eq (by norm_num : (0 : ℝ) < 2) u
  rw [ENNReal.ofReal_ofNat] at h2
  rw [h2, discreteL2Norm_def, M.discreteL2NormSq_eq_setIntegral_sq u, Real.sqrt_eq_rpow]
  congr 2; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by norm_num)

/-- Discrete $H^1$ norm squared: $\sum_K \sum_{\sigma \in \mathcal{E}_K}
\frac{m_\sigma}{d_{K\sigma}} (u_K - u_\sigma)^2$. -/
@[expose] def discreteH1NormSq (u : M.Cell → ℝ) (uFace : M.Face → ℝ) : ℝ :=
  ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, (M.faceMeasure σ / M.distCellFace K σ) * (u K - uFace σ) ^ 2

theorem discreteH1NormSq_def (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    M.discreteH1NormSq u uFace = ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K,
      (M.faceMeasure σ / M.distCellFace K σ) * (u K - uFace σ) ^ 2 := rfl

theorem discreteH1NormSq_nonneg (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    0 ≤ M.discreteH1NormSq u uFace :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun σ hσ ↦
    mul_nonneg (div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le) (sq_nonneg _)

/-- Discrete $H^1$ norm: $\|u\|_{1,\mathcal{D}} = (\|u\|_{1,\mathcal{D}}^2)^{1/2}$. -/
@[expose] def discreteH1Norm (u : M.Cell → ℝ) (uFace : M.Face → ℝ) : ℝ :=
  Real.sqrt (M.discreteH1NormSq u uFace)

theorem discreteH1Norm_def (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    M.discreteH1Norm u uFace = Real.sqrt (M.discreteH1NormSq u uFace) := rfl

theorem discreteH1Norm_nonneg (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    0 ≤ M.discreteH1Norm u uFace := Real.sqrt_nonneg _

theorem discreteH1NormSq_smul (c : ℝ) (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    M.discreteH1NormSq (c • u) (c • uFace) = c ^ 2 * M.discreteH1NormSq u uFace := by
  simp only [discreteH1NormSq_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem discreteH1NormSq_sub_le (u v : M.Cell → ℝ) (uFace vFace : M.Face → ℝ) :
    M.discreteH1NormSq (u - v) (uFace - vFace) ≤
      2 * M.discreteH1NormSq u uFace + 2 * M.discreteH1NormSq v vFace := by
  simp only [discreteH1NormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  refine Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun σ hσ ↦ ?_
  have hw := div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le
  have hsq : (u K - v K - (uFace σ - vFace σ)) ^ 2 ≤
      2 * (u K - uFace σ) ^ 2 + 2 * (v K - vFace σ) ^ 2 := by
    nlinarith [sq_nonneg ((u K - uFace σ) + (v K - vFace σ))]
  calc _ ≤ (M.faceMeasure σ / M.distCellFace K σ) *
          (2 * (u K - uFace σ) ^ 2 + 2 * (v K - vFace σ) ^ 2) := mul_le_mul_of_nonneg_left hsq hw
    _ = _ := by ring

theorem discreteH1Norm_smul (c : ℝ) (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    M.discreteH1Norm (c • u) (c • uFace) = |c| * M.discreteH1Norm u uFace := by
  rw [discreteH1Norm_def, M.discreteH1NormSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, discreteH1Norm_def]

/-- Weighted Cauchy--Schwarz face-jump bound:
$\sum_{K \in \mathcal{M}} \sum_{\sigma \in \mathcal{E}_K} m_\sigma |u_K - u_\sigma|
\le \sqrt{d\,\mathrm{vol}(\Omega)} \, \|u\|_{1,\mathcal{D}}$. -/
theorem sum_cell_face_faceMeasure_mul_abs_sub_le (u : M.Cell → ℝ) (uFace : M.Face → ℝ) :
    ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |u K - uFace σ| ≤
      Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace := by
  let S : Finset (Σ _ : M.Cell, M.Face) := (Finset.univ : Finset M.Cell).sigma M.cellFaces
  let a : (Σ _ : M.Cell, M.Face) → ℝ := fun p ↦
    Real.sqrt (M.faceMeasure p.2 * M.distCellFace p.1 p.2)
  let b : (Σ _ : M.Cell, M.Face) → ℝ := fun p ↦
    Real.sqrt (M.faceMeasure p.2 / M.distCellFace p.1 p.2) * |u p.1 - uFace p.2|
  have hS_lhs : ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |u K - uFace σ| =
      ∑ p ∈ S, a p * b p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hm := (M.faceMeasure_pos p.2).le; have hd := M.distCellFace_pos (Finset.mem_sigma.1 hp).2
    dsimp [a, b]
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg hm hd.le),
      show M.faceMeasure p.2 * M.distCellFace p.1 p.2 *
          (M.faceMeasure p.2 / M.distCellFace p.1 p.2) = M.faceMeasure p.2 ^ 2 by
        have := hd.ne'; field_simp, Real.sqrt_sq hm]
  have hS_a : ∑ p ∈ S, a p ^ 2 = (d : ℝ) * volume.real Ω := by
    dsimp only [S]; rw [Finset.sum_sigma]
    calc _ = ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * M.distCellFace K σ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun σ hσ ↦
            Real.sq_sqrt (mul_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le)
      _ = ∑ K : M.Cell, (d : ℝ) * M.cellMeasure K :=
          Finset.sum_congr rfl fun K _ ↦ M.sum_faceMeasure_mul_distCellFace_eq K
      _ = (d : ℝ) * volume.real Ω := by rw [← Finset.mul_sum, M.sum_cellMeasure_eq_volume_real]
  have hS_b : ∑ p ∈ S, b p ^ 2 = M.discreteH1NormSq u uFace := by
    dsimp only [S]; rw [Finset.sum_sigma, discreteH1NormSq_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun σ hσ ↦ by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt (div_nonneg (M.faceMeasure_pos σ).le
        (M.distCellFace_pos hσ).le), sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  rw [hS_a, hS_b, ← hS_lhs] at hcs
  calc _ ≤ Real.sqrt ((d : ℝ) * volume.real Ω * M.discreteH1NormSq u uFace) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun σ _ ↦
          mul_nonneg (M.faceMeasure_pos σ).le (abs_nonneg _))).symm.trans_le
          (Real.sqrt_le_sqrt hcs)
    _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg), discreteH1Norm_def]

end ReconstructionAndNorms

/-! ### 2. Smooth Mollification and Gauss--Green BV Estimate -/

section MollificationAndBV

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Mollification of `M.cellInterp g` by a normalized smooth bump `ρ` is `C^∞`. -/
theorem contDiff_cellInterp_convolution (g : M.Cell → ℝ)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ (⊤ : ℕ∞)
      (M.cellInterp g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume]
        ρ.normed volume) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
    (M.integrable_cellInterp g).locallyIntegrable ρ.contDiff_normed

/-- Mollification of `M.cellInterp g` by a normalized smooth bump `ρ` has compact support. -/
theorem hasCompactSupport_cellInterp_convolution (g : M.Cell → ℝ)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    HasCompactSupport
      (M.cellInterp g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume]
        ρ.normed volume) :=
  (M.hasCompactSupport_cellInterp g).convolution _ ρ.hasCompactSupport_normed

private lemma integrable_norm_fderiv_cellInterp_convolution (g : M.Cell → ℝ)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x ↦ ‖fderiv ℝ (M.cellInterp g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume] ρ.normed volume) x‖) volume :=
  (((M.contDiff_cellInterp_convolution g ρ).of_le (by simp)).continuous_fderiv
    one_ne_zero).norm.integrable_of_hasCompactSupport
    ((M.hasCompactSupport_cellInterp_convolution g ρ).fderiv ℝ).norm

private lemma integrableOn_face_continuous (σ : M.Face) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : IntegrableOn f (M.face σ) μHE[d - 1] :=
  let ⟨_, hC⟩ := (M.isCompact_face σ).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top σ).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face σ)).mono hC)

private lemma faceMollify_integrable_and_integral (σ : M.Face)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    let I_σ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∫ y in M.face σ, ρ.normed volume (x - y) ∂μHE[d - 1]
    Integrable I_σ volume ∧ ∫ x, I_σ x = M.faceMeasure σ := by
  intro I_σ
  have hI_nonneg (x) : 0 ≤ I_σ x := integral_nonneg fun _ ↦ ρ.nonneg_normed _
  have hcont_prod : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ρ.normed volume (p.1 - p.2)) := ρ.continuous_normed.comp (continuous_fst.sub continuous_snd)
  have hI_ofReal (x) : ENNReal.ofReal (I_σ x) =
      ∫⁻ y in M.face σ, ENNReal.ofReal (ρ.normed volume (x - y)) ∂μHE[d - 1] :=
    ofReal_integral_eq_lintegral_ofReal (integrableOn_face_continuous M σ
      (ρ.continuous_normed.comp (continuous_const.sub continuous_id)))
      (Eventually.of_forall fun y ↦ ρ.nonneg_normed (x - y))
  have : IsFiniteMeasure (μHE[d - 1].restrict (M.face σ)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using M.euclideanHausdorffMeasure_face_lt_top σ⟩
  have hI_meas : Measurable I_σ := by
    rw [show I_σ = fun x ↦
        (∫⁻ y in M.face σ, ENNReal.ofReal (ρ.normed volume (x - y)) ∂μHE[d - 1]).toReal by
      ext x; rw [← hI_ofReal x, ENNReal.toReal_ofReal (hI_nonneg x)]]
    exact (hcont_prod.measurable.ennreal_ofReal).lintegral_prod_right'.ennreal_toReal
  have hton : ∫⁻ x, ENNReal.ofReal (I_σ x) = ENNReal.ofReal (M.faceMeasure σ) := by
    simp_rw [hI_ofReal]
    rw [lintegral_lintegral_swap hcont_prod.measurable.ennreal_ofReal.aemeasurable]
    have hinner (y : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ x, ENNReal.ofReal (ρ.normed volume (x - y)) = 1 := by
      have hint_x : Integrable (fun x ↦ ρ.normed volume (x - y)) volume := by
        simpa [sub_eq_add_neg] using (ρ.integrable_normed (μ := volume)).comp_sub_right y
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
          (Eventually.of_forall fun x ↦ ρ.nonneg_normed (x - y)),
        integral_sub_right_eq_self (μ := volume) (ρ.normed volume) y,
        ρ.integral_normed, ENNReal.ofReal_one]
    simp_rw [hinner, lintegral_const, one_mul, Measure.restrict_apply_univ, faceMeasure_def,
      Measure.real, ENNReal.ofReal_toReal (M.euclideanHausdorffMeasure_face_lt_top σ).ne]
  have hint_I : Integrable I_σ volume := ⟨hI_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm]
    calc _ = ∫⁻ x, ENNReal.ofReal (I_σ x) :=
          lintegral_congr fun x ↦ by rw [Real.norm_of_nonneg (hI_nonneg x)]
      _ = ENNReal.ofReal (M.faceMeasure σ) := hton
      _ < ⊤ := ENNReal.ofReal_lt_top⟩
  exact ⟨hint_I, by rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hI_nonneg)
    (M.faceMeasure_pos σ).le, ofReal_integral_eq_lintegral_ofReal hint_I
      (Eventually.of_forall hI_nonneg), hton]⟩

/-- **Cellwise Gauss--Green BV estimate for mollified reconstructions**:
$\int_{\mathbb{R}^d} \|\nabla G_\rho(x)\|\,dx \le
\sum_{\sigma \in \mathcal{E}_{\mathrm{int}}} m_\sigma |g_{K_\sigma} - g_{L_\sigma}|
+ \sum_{\sigma \in \mathcal{E}_{\mathrm{ext}}} m_\sigma |g_{K_\sigma}|$. -/
theorem integral_norm_fderiv_cellInterp_convolution_le (g : M.Cell → ℝ)
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∫ x, ‖fderiv ℝ
        (M.cellInterp g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume]
          ρ.normed volume) x‖ ≤
      (∑ σ ∈ M.intFaces, M.faceMeasure σ * |g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))|) +
        (∑ σ ∈ M.extFaces, M.faceMeasure σ * |g (M.faceCell σ)|) := by
  classical
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  let G := M.cellInterp g
  let G_ρ := G ⋆[L, volume] ρ.normed volume
  let I_σ (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∫ y in M.face σ, ρ.normed volume (x - y) ∂μHE[d - 1]
  have hI_nonneg (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ I_σ σ x :=
    integral_nonneg fun _ ↦ ρ.nonneg_normed _
  have hfderiv_eval (x v : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ G_ρ x v = -(∑ σ ∈ M.intFaces,
          (g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))) * I_σ σ x *
            ⟪v, M.outNormal (M.faceCell σ) σ⟫ +
          ∑ σ ∈ M.extFaces, g (M.faceCell σ) * I_σ σ x * ⟪v, M.outNormal (M.faceCell σ) σ⟫) := by
    have hfd := (ρ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_right L
      (M.integrable_cellInterp g).locallyIntegrable ρ.contDiff_normed x
    rw [hfd.fderiv, convolution_precompR_apply L (M.integrable_cellInterp g).locallyIntegrable
      ((ρ.hasCompactSupport_normed (μ := volume)).fderiv ℝ)
      (ρ.contDiff_normed.continuous_fderiv one_ne_zero) x v]
    let φ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ.normed volume (x - y)
    have hφ_x : ContDiff ℝ 1 φ_x := ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hφ_deriv (y : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (ρ.normed volume) (x - y) v = -fderiv ℝ φ_x y v := by
      have hcomp := (((ρ.contDiff_normed (μ := volume)).differentiable one_ne_zero
        (x - y)).hasFDerivAt).comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      rw [show fderiv ℝ φ_x y = _ from hcomp.fderiv]; simp
    have hcell_sum :
        (G ⋆[L, volume] (fun a ↦ fderiv ℝ (ρ.normed volume) a v)) x =
          -∑ K : M.Cell, g K * ∫ y in M.cell K, fderiv ℝ φ_x y v := by
      simp only [convolution_def, L, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply, smul_eq_mul, hφ_deriv]
      have hrewrite : (fun y ↦ (-fderiv ℝ φ_x y v) * G y) =
          fun y ↦ ∑ K : M.Cell, (M.cell K).indicator (fun y ↦ -(g K * fderiv ℝ φ_x y v)) y := by
        ext y; simp only [G, cellInterp_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ ↦ by by_cases hy : y ∈ M.cell K <;> simp [hy, mul_comm]
      have hint_K (K : M.Cell) :
          Integrable ((M.cell K).indicator (fun y ↦ -(g K * fderiv ℝ φ_x y v))) volume := by
        have hsupp_φ : HasCompactSupport φ_x :=
          (ρ.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)
        have hsupp_v : HasCompactSupport (fun y ↦ fderiv ℝ φ_x y v) :=
          (hsupp_φ.fderiv ℝ).comp_left (g := fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T v)
            (zero_apply v)
        have hint_df : Integrable (fun y ↦ fderiv ℝ φ_x y v) volume :=
          ((hφ_x.continuous_fderiv one_ne_zero).clm_apply
            continuous_const).integrable_of_hasCompactSupport hsupp_v
        exact (integrable_indicator_iff (M.measurableSet_cell K)).2
          ((hint_df.const_mul (g K)).neg.integrableOn)
      rw [hrewrite, integral_finsetSum _ fun K _ ↦ hint_K K, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun K _ ↦ by
        rw [integral_indicator (M.measurableSet_cell K), integral_neg, integral_const_mul]
    rw [hcell_sum]; congr 1
    have hgg : ∑ K : M.Cell, g K * ∫ y in M.cell K, fderiv ℝ φ_x y v =
        ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, g K * ⟪v, M.outNormal K σ⟫ * I_σ σ x :=
      Finset.sum_congr rfl fun K _ ↦ by
        rw [M.setIntegral_cell_fderiv_apply K hφ_x v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by
          change g K * (⟪v, M.outNormal K σ⟫ * I_σ σ x) = _; ring
    have huniv : (Finset.univ : Finset M.Face) = M.intFaces ∪ M.extFaces := by
      ext σ; simp [M.mem_int_or_ext σ]
    rw [hgg, M.sum_cell_face_comm, huniv, Finset.sum_union M.disjoint_int_ext]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ hσ ↦ ?_)
      (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    · have hK := M.mem_cellFaces_faceCell σ; have hKL := (M.otherCell_ne hσ hK).symm
      have hL := M.mem_cellFaces_otherCell hσ hK
      rw [M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL,
        M.outNormal_int_neg hKL hK hL, inner_neg_right]; ring
    · rw [M.incidentCells_ext_eq hσ, Finset.sum_singleton]; ring
  have hop_le (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ G_ρ x‖ ≤
      (∑ σ ∈ M.intFaces, |g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))| * I_σ σ x) +
        ∑ σ ∈ M.extFaces, |g (M.faceCell σ)| * I_σ σ x := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (abs_nonneg _) (hI_nonneg σ x))
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (abs_nonneg _) (hI_nonneg σ x))) fun v ↦ ?_
    rw [Real.norm_eq_abs, hfderiv_eval x v, abs_neg]
    have hinner_le (σ : M.Face) : |⟪v, M.outNormal (M.faceCell σ) σ⟫| ≤ ‖v‖ :=
      (abs_real_inner_le_norm v _).trans_eq
        (by rw [M.outNormal_norm _ _ (M.mem_cellFaces_faceCell σ), mul_one])
    refine ((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _))).trans ?_
    calc _ ≤ (∑ σ ∈ M.intFaces,
            |g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))| * I_σ σ x * ‖v‖) +
          ∑ σ ∈ M.extFaces, |g (M.faceCell σ)| * I_σ σ x * ‖v‖ := by
          refine add_le_add (Finset.sum_le_sum fun σ _ ↦ ?_) (Finset.sum_le_sum fun σ _ ↦ ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (hI_nonneg σ x)]; exact mul_le_mul_of_nonneg_left
              (hinner_le σ) (mul_nonneg (abs_nonneg _) (hI_nonneg σ x))
          · rw [abs_mul, abs_mul, abs_of_nonneg (hI_nonneg σ x)]; exact mul_le_mul_of_nonneg_left
              (hinner_le σ) (mul_nonneg (abs_nonneg _) (hI_nonneg σ x))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
  have hint_I (σ : M.Face) := (faceMollify_integrable_and_integral M σ ρ).1
  have hint_int : Integrable (fun x ↦ ∑ σ ∈ M.intFaces,
      |g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))| * I_σ σ x) volume :=
    integrable_finsetSum _ fun σ _ ↦ (hint_I σ).const_mul _
  have hint_ext : Integrable (fun x ↦ ∑ σ ∈ M.extFaces, |g (M.faceCell σ)| * I_σ σ x) volume :=
    integrable_finsetSum _ fun σ _ ↦ (hint_I σ).const_mul _
  calc ∫ x, ‖fderiv ℝ G_ρ x‖
      ≤ ∫ x, ((∑ σ ∈ M.intFaces,
            |g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))| * I_σ σ x) +
          ∑ σ ∈ M.extFaces, |g (M.faceCell σ)| * I_σ σ x) :=
        integral_mono (M.integrable_norm_fderiv_cellInterp_convolution g ρ)
          (hint_int.add hint_ext) hop_le
    _ = (∑ σ ∈ M.intFaces,
            |g (M.faceCell σ) - g (M.otherCell σ (M.faceCell σ))| * ∫ x, I_σ σ x) +
          ∑ σ ∈ M.extFaces, |g (M.faceCell σ)| * ∫ x, I_σ σ x := by
        dsimp only [I_σ]
        rw [integral_add hint_int hint_ext, integral_finsetSum _ fun σ _ ↦ (hint_I σ).const_mul _,
          integral_finsetSum _ fun σ _ ↦ (hint_I σ).const_mul _]; simp_rw [integral_const_mul]
    _ = _ := by
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
          (Finset.sum_congr rfl fun σ _ ↦ ?_) <;>
          rw [(faceMollify_integrable_and_integral M σ ρ).2, mul_comm]

end MollificationAndBV

/-! ### 3. Unconditional $L^1$-Translation Equicontinuity -/

section TranslationEquicontinuity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω)

/-- Unconditional face-jump BV bound for zero exterior face values:
$\sum_{\sigma \in \mathcal{E}_{\mathrm{int}}} m_\sigma |u_{K_\sigma} - u_{L_\sigma}|
+ \sum_{\sigma \in \mathcal{E}_{\mathrm{ext}}} m_\sigma |u_{K_\sigma}|
\le \sqrt{d\,\mathrm{vol}(\Omega)}\,\|u\|_{1,\mathcal{D}}$. -/
theorem sum_intFaces_add_extFaces_abs_le (u : M.Cell → ℝ) (uFace : M.Face → ℝ)
    (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    (∑ σ ∈ M.intFaces, M.faceMeasure σ * |u (M.faceCell σ) - u (M.otherCell σ (M.faceCell σ))|) +
        (∑ σ ∈ M.extFaces, M.faceMeasure σ * |u (M.faceCell σ)|) ≤
      Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace := by
  classical
  have hint_le : ∀ σ ∈ M.intFaces,
      M.faceMeasure σ * |u (M.faceCell σ) - u (M.otherCell σ (M.faceCell σ))| ≤
        ∑ C ∈ M.incidentCells σ, M.faceMeasure σ * |u C - uFace σ| := fun σ hσ ↦ by
    have hK := M.mem_cellFaces_faceCell σ; have hKL := (M.otherCell_ne hσ hK).symm
    have hL := M.mem_cellFaces_otherCell hσ hK
    rw [M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq' (congrArg abs (by ring)))
      (M.faceMeasure_pos σ).le
  have hext_eq : ∀ σ ∈ M.extFaces, M.faceMeasure σ * |u (M.faceCell σ)| =
      ∑ C ∈ M.incidentCells σ, M.faceMeasure σ * |u C - uFace σ| := fun σ hσ ↦ by
    rw [M.incidentCells_ext_eq hσ, Finset.sum_singleton, huExt σ hσ, sub_zero]
  have huniv : (Finset.univ : Finset M.Face) = M.intFaces ∪ M.extFaces := by
    ext σ; simp [M.mem_int_or_ext σ]
  calc _ ≤ (∑ σ ∈ M.intFaces, ∑ C ∈ M.incidentCells σ, M.faceMeasure σ * |u C - uFace σ|) +
          ∑ σ ∈ M.extFaces, ∑ C ∈ M.incidentCells σ, M.faceMeasure σ * |u C - uFace σ| :=
        add_le_add (Finset.sum_le_sum hint_le) (Finset.sum_le_sum fun σ hσ ↦ (hext_eq σ hσ).le)
    _ = ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * |u K - uFace σ| := by
        rw [← Finset.sum_union M.disjoint_int_ext, ← huniv, M.sum_cell_face_comm]
    _ ≤ _ := M.sum_cell_face_faceMeasure_mul_abs_sub_le u uFace

private lemma integral_abs_add_sub_le_norm_fderiv {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, |v (x + ξ) - v x| ≤ ‖ξ‖ * ∫ y, ‖fderiv ℝ v y‖ := by
  have hint_diff : Integrable (fun x ↦ |v (x + ξ) - v x|) volume :=
    ((hv.continuous.comp (continuous_id.add
      continuous_const)).sub hv.continuous).norm.integrable_of_hasCompactSupport
      ((hvc.comp_homeomorph (Homeomorph.addRight ξ)).sub hvc).norm
  have hint_fd : Integrable (fun y ↦ ‖fderiv ℝ v y‖) volume :=
    (hv.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hvc.fderiv ℝ).norm
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖v (x + ξ) - v x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • ξ)‖ₑ * ‖ξ‖ₑ := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ v (x + s • ξ)) (fderiv ℝ v (x + t • ξ) ξ) t := fun t _ ↦
      (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const ξ).const_add x)
    have hint_t : IntervalIntegrable (fun t ↦ fderiv ℝ v (x + t • ξ) ξ) volume 0 1 :=
      ((hv.continuous_fderiv one_ne_zero).comp (continuous_const.add
        (continuous_id.smul continuous_const))).clm_apply continuous_const |>.intervalIntegrable 0 1
    rw [show v (x + ξ) - v x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ v (x + t • ξ) ξ by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t,
        one_smul, zero_smul, add_zero]]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun _ ↦ ContinuousLinearMap.le_opENorm _ _)
  have hton : ∫⁻ x, ‖v (x + ξ) - v x‖ₑ ≤ ‖ξ‖ₑ * ∫⁻ y, ‖fderiv ℝ v y‖ₑ := calc
    _ ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ v (x + t • ξ)‖ₑ * ‖ξ‖ₑ := lintegral_mono hpt
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ v (x + t • ξ)‖ₑ * ‖ξ‖ₑ :=
        lintegral_lintegral_swap ((((hv.continuous_fderiv one_ne_zero).comp (continuous_fst.add
          (continuous_snd.smul continuous_const))).measurable.eNorm).mul_const _).aemeasurable
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, (∫⁻ y, ‖fderiv ℝ v y‖ₑ) * ‖ξ‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
          rw [lintegral_add_right_eq_self (fun y ↦ ‖fderiv ℝ v y‖ₑ * ‖ξ‖ₑ) (t • ξ),
            lintegral_mul_const _ (hv.continuous_fderiv one_ne_zero).measurable.eNorm]
    _ = ‖ξ‖ₑ * ∫⁻ y, ‖fderiv ℝ v y‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, mul_comm]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg ξ)
      (integral_nonneg fun _ ↦ norm_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_mul (norm_nonneg ξ),
    ofReal_integral_eq_lintegral_ofReal hint_fd (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, ofReal_norm] using hton

private lemma tendsto_eLpNorm_cellInterp_convolution_sub (g : M.Cell → ℝ) :
    Tendsto (fun n ↦ eLpNorm ((M.cellInterp g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume] (ContDiffBump.shrinking
          (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed volume) -
        M.cellInterp g) 1 volume) atTop (nhds 0) := by
  have hconv : ∀ n : ℕ, (M.cellInterp g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume] (ContDiffBump.shrinking
          (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed volume) =
      (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d)))
        one_pos n).normed volume ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ), volume] M.cellInterp g :=
    fun n ↦ convolution_flip (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
  simp_rw [hconv]
  exact TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top
    (ContDiffBump.tendsto_rOut_shrinking one_pos) (M.memLp_cellInterp g 1 le_rfl)

/-- **Unconditional $L^1(\mathbb{R}^d)$-translation equicontinuity**: without any mesh regularity
or convexity assumption on $\Omega$, if `uFace σ = 0` on all exterior faces `σ ∈ M.extFaces`,
then for every shift $\xi \in \mathbb{R}^d$,
$\int_{\mathbb{R}^d} |u_{\mathcal{T}}(x + \xi) - u_{\mathcal{T}}(x)|\,dx
\le \|\xi\| \sqrt{d\,\mathrm{vol}(\Omega)}\,\|u\|_{1,\mathcal{D}}$. -/
theorem integral_abs_cellInterp_add_sub_le (u : M.Cell → ℝ) (uFace : M.Face → ℝ)
    (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, |M.cellInterp u (x + ξ) - M.cellInterp u x| ≤
      ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  let U := M.cellInterp u
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking one_pos
  let u_n (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := U ⋆[L, volume] (ρ n).normed volume
  have hint_U := M.integrable_cellInterp u
  have hint_un (n : ℕ) : Integrable (u_n n) volume :=
    (M.contDiff_cellInterp_convolution u (ρ n)).continuous.integrable_of_hasCompactSupport
      (M.hasCompactSupport_cellInterp_convolution u (ρ n))
  have hstep (n : ℕ) : ∫ x, |U (x + ξ) - U x| ≤ 2 * (∫ x, |u_n n x - U x|) +
      ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace := by
    have htri (x : EuclideanSpace ℝ (Fin d)) : |U (x + ξ) - U x| ≤
        |u_n n (x + ξ) - U (x + ξ)| + |u_n n x - U x| + |u_n n (x + ξ) - u_n n x| := by
      have h1 := abs_add_le (U (x + ξ) - u_n n (x + ξ)) (u_n n (x + ξ) - U x)
      have h2 := abs_add_le (u_n n (x + ξ) - u_n n x) (u_n n x - U x)
      rw [sub_add_sub_cancel] at h1 h2; rw [abs_sub_comm (u_n n (x + ξ)) (U (x + ξ))]; linarith
    have hint_err : Integrable (fun x ↦ |u_n n x - U x|) volume := ((hint_un n).sub hint_U).norm
    have hbv : ∫ x, |u_n n (x + ξ) - u_n n x| ≤
        ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace :=
      (integral_abs_add_sub_le_norm_fderiv
        ((M.contDiff_cellInterp_convolution u (ρ n)).of_le (by simp))
        (M.hasCompactSupport_cellInterp_convolution u (ρ n)) ξ).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((M.integral_norm_fderiv_cellInterp_convolution_le u (ρ n)).trans
              (M.sum_intFaces_add_extFaces_abs_le u uFace huExt)) (norm_nonneg ξ)
    have hsum_int : ∫ x, (|u_n n (x + ξ) - U (x + ξ)| + |u_n n x - U x| +
        |u_n n (x + ξ) - u_n n x|) =
        2 * (∫ x, |u_n n x - U x|) + ∫ x, |u_n n (x + ξ) - u_n n x| := by
      have hi1 : Integrable (fun x ↦ |u_n n (x + ξ) - U (x + ξ)| + |u_n n x - U x|) volume :=
        (hint_err.comp_add_right ξ).add hint_err
      have hi2 : Integrable (fun x ↦ |u_n n (x + ξ) - u_n n x|) volume :=
        (((hint_un n).comp_add_right ξ).sub (hint_un n)).norm
      rw [integral_add hi1 hi2, integral_add (hint_err.comp_add_right ξ) hint_err,
        integral_add_right_eq_self (fun x ↦ |u_n n x - U x|) ξ]; ring
    calc _ ≤ ∫ x, (|u_n n (x + ξ) - U (x + ξ)| + |u_n n x - U x| + |u_n n (x + ξ) - u_n n x|) :=
          integral_mono (((hint_U.comp_add_right ξ).sub hint_U).norm)
            (((hint_err.comp_add_right ξ).add hint_err).add
              ((((hint_un n).comp_add_right ξ).sub (hint_un n)).norm)) htri
      _ = 2 * (∫ x, |u_n n x - U x|) + ∫ x, |u_n n (x + ξ) - u_n n x| := hsum_int
      _ ≤ _ := by gcongr
  have htend_r : Tendsto (fun n ↦ ∫ x, |u_n n x - U x|) atTop (nhds 0) := by
    have htend_l := M.tendsto_eLpNorm_cellInterp_convolution_sub u
    change Tendsto (fun n ↦ eLpNorm (u_n n - U) 1 volume) atTop (nhds 0) at htend_l
    have heq : ∀ n, eLpNorm (u_n n - U) 1 volume =
        ENNReal.ofReal (∫ x, |u_n n x - U x|) := fun n ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm (((hint_un n).sub hint_U).aestronglyMeasurable),
        show (fun x ↦ |u_n n x - U x|) = fun x ↦ ‖(u_n n - U) x‖ from
          funext fun _ ↦ (Real.norm_eq_abs _).symm,
        ofReal_integral_eq_lintegral_ofReal (((hint_un n).sub hint_U).norm)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).trans (by simp)
    simp_rw [heq] at htend_l
    exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_l).congr fun n ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)
  have htend_rhs : Tendsto (fun n ↦ 2 * (∫ x, |u_n n x - U x|) +
      ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace) atTop
      (nhds (‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace)) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul htend_r).add (tendsto_const_nhds
      (x := ‖ξ‖ * Real.sqrt ((d : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace))
    rwa [mul_zero, zero_add] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hstep)

end TranslationEquicontinuity

end PolytopalMesh

/-! ### 4. Mesh-Uniform Discrete Sobolev Constants and Inequalities -/

section DiscreteSobolevInequalities

/-- Mesh-independent Gagliardo--Nirenberg--Sobolev $W^{1,1}(\mathbb{R}^d) \hookrightarrow
L^{d/(d-1)}(\mathbb{R}^d)$ constant depending solely on ambient dimension `d`. -/
@[expose] def gnsConst (d : ℕ) : ℝ := max 1 (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
  (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 : ℝ)

theorem gnsConst_def (d : ℕ) : gnsConst d = max 1 (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
    (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 : ℝ) := rfl

theorem gnsConst_pos (d : ℕ) : 0 < gnsConst d := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

theorem snormConst_le_gnsConst (d : ℕ) : (MeasureTheory.SNormLESNormFDerivOfEqConst ℝ
    (volume : Measure (EuclideanSpace ℝ (Fin d))) 1 : ℝ) ≤ gnsConst d := le_max_right 1 _

/-- Explicit mesh-independent discrete Sobolev constant for `d ≥ 3` ($r = 2d/(d-2)$). -/
@[expose] def sobolevConstHigh (d : ℕ) (θ : ℝ) : ℝ :=
  gnsConst d * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * Real.sqrt (2 * (1 + θ) * (d : ℝ))

theorem sobolevConstHigh_def (d : ℕ) (θ : ℝ) : sobolevConstHigh d θ =
    gnsConst d * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * Real.sqrt (2 * (1 + θ) * (d : ℝ)) := rfl

theorem sobolevConstHigh_pos {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    0 < sobolevConstHigh d θ := by
  have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd
  exact mul_pos (mul_pos (gnsConst_pos d) (div_pos (by linarith) (by linarith)))
    (Real.sqrt_pos.2 (by nlinarith))

/-- Explicit mesh-independent discrete Sobolev constant for `d = 2` and `1 ≤ r`. -/
@[expose] def sobolevConst2D (volΩ θ r : ℝ) : ℝ :=
  gnsConst 2 * max 2 r * Real.sqrt (1 + θ) * volΩ ^ (1 / r)

theorem sobolevConst2D_def (volΩ θ r : ℝ) : sobolevConst2D volΩ θ r =
    gnsConst 2 * max 2 r * Real.sqrt (1 + θ) * volΩ ^ (1 / r) := rfl

theorem sobolevConst2D_pos {volΩ θ r : ℝ} (hvol : 0 < volΩ) (hθ : 0 < θ) :
    0 < sobolevConst2D volΩ θ r :=
  mul_pos (mul_pos (mul_pos (gnsConst_pos 2) (by positivity))
    (Real.sqrt_pos.2 (by linarith))) (Real.rpow_pos_of_pos hvol _)

/-- Explicit mesh-independent discrete Sobolev constant for `d = 1` and `1 ≤ r`. -/
@[expose] def sobolevConst1D (volΩ r : ℝ) : ℝ := volΩ ^ (1 / r) * Real.sqrt volΩ

theorem sobolevConst1D_def (volΩ r : ℝ) :
    sobolevConst1D volΩ r = volΩ ^ (1 / r) * Real.sqrt volΩ := rfl

theorem sobolevConst1D_pos {volΩ r : ℝ} (hvol : 0 < volΩ) : 0 < sobolevConst1D volΩ r :=
  mul_pos (Real.rpow_pos_of_pos hvol _) (Real.sqrt_pos.2 hvol)

private lemma abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |(|a| ^ p) - (|b| ^ p)| ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by
  have hmain : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      |x ^ p - y ^ p| ≤ p * (x ^ (p - 1) + y ^ (p - 1)) * (y - x) := fun {x y} hx hxy ↦ by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · have hp_pos : 0 < p := zero_lt_one.trans_le hp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) (p * · ^ (p - 1))
        hlt (Real.continuous_rpow_const hp_pos.le).continuousOn
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans_lt ht.1).ne')
      have hdiff : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx hxy hp_pos.le)), hdiff]
      have hc_le : c ^ (p - 1) ≤ x ^ (p - 1) + y ^ (p - 1) := by
        linarith [Real.rpow_le_rpow (hx.trans_lt hc.1).le hc.2.le (sub_nonneg.2 hp),
          Real.rpow_nonneg hx (p - 1)]
      gcongr
  rcases le_total |a| |b| with hle | hle
  · have hba : |b| - |a| ≤ |a - b| := by
      have h := (le_abs_self (|b| - |a|)).trans (abs_abs_sub_abs_le_abs_sub b a)
      rwa [abs_sub_comm b a] at h
    exact (hmain (abs_nonneg a) hle).trans (mul_le_mul_of_nonneg_left hba (by positivity))
  · have hab : |a| - |b| ≤ |a - b| :=
      (le_abs_self (|a| - |b|)).trans (abs_abs_sub_abs_le_abs_sub a b)
    rw [abs_sub_comm]
    refine (hmain (abs_nonneg b) hle).trans ?_
    rw [add_comm (|b| ^ (p - 1))]
    exact mul_le_mul_of_nonneg_left hab (by positivity)

private lemma bv_power_jump_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolytopalMesh d Ω) {θ p : ℝ} (hθ0 : 0 < θ)
    (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) (hp : 1 ≤ p)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    (∑ σ ∈ M.intFaces, M.faceMeasure σ *
        |(|u (M.faceCell σ)| ^ p) - |u (M.otherCell σ (M.faceCell σ))| ^ p|) +
      (∑ σ ∈ M.extFaces, M.faceMeasure σ * |u (M.faceCell σ)| ^ p) ≤
      p * Real.sqrt (2 * (1 + θ) * (d : ℝ) *
        ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (2 * (p - 1))) * M.discreteH1Norm u uFace := by
  classical
  let A (σ : M.Face) : ℝ := Real.sqrt (2 * (1 + θ) * ∑ C ∈ M.incidentCells σ,
    M.faceMeasure σ * M.distCellFace C σ * |u C| ^ (2 * (p - 1)))
  let B (σ : M.Face) : ℝ := Real.sqrt (∑ C ∈ M.incidentCells σ,
    (M.faceMeasure σ / M.distCellFace C σ) * (u C - uFace σ) ^ 2)
  have hA_sq (σ : M.Face) : A σ ^ 2 = 2 * (1 + θ) * ∑ C ∈ M.incidentCells σ,
      M.faceMeasure σ * M.distCellFace C σ * |u C| ^ (2 * (p - 1)) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (Finset.sum_nonneg fun C hC ↦ mul_nonneg (mul_nonneg
      (M.faceMeasure_pos σ).le (M.distCellFace_pos (M.mem_incidentCells_iff.1 hC)).le)
      (Real.rpow_nonneg (abs_nonneg _) _)))
  have hB_sq (σ : M.Face) : B σ ^ 2 = ∑ C ∈ M.incidentCells σ,
      (M.faceMeasure σ / M.distCellFace C σ) * (u C - uFace σ) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun C hC ↦ mul_nonneg (div_nonneg (M.faceMeasure_pos σ).le
      (M.distCellFace_pos (M.mem_incidentCells_iff.1 hC)).le) (sq_nonneg _))
  have h2pow {t : ℝ} (ht : 0 ≤ t) : (t ^ (p - 1)) ^ 2 = t ^ (2 * (p - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; ring_nf
  have hint_face : ∀ σ ∈ M.intFaces,
      M.faceMeasure σ * |(|u (M.faceCell σ)| ^ p) - |u (M.otherCell σ (M.faceCell σ))| ^ p| ≤
        p * (A σ * B σ) := fun σ hσ ↦ by
    set K := M.faceCell σ; set L := M.otherCell σ K
    have hK := M.mem_cellFaces_faceCell σ; have hKL := (M.otherCell_ne hσ hK).symm
    have hL := M.mem_cellFaces_otherCell hσ hK
    have hm_pos := M.faceMeasure_pos σ; have hdK := M.distCellFace_pos hK
    have hdL := M.distCellFace_pos hL; have hdσ := M.distFace_pos σ
    have hdist_eq := M.distFace_int_eq_add hσ hKL hK hL
    have hratioK : M.distFace σ ≤ (1 + θ) * M.distCellFace K σ := by
      linarith [(div_le_iff₀ hdK).1 ((M.distCellFace_div_le_intFaceRatio hL hK).trans (hθ σ hσ))]
    have hratioL : M.distFace σ ≤ (1 + θ) * M.distCellFace L σ := by
      linarith [(div_le_iff₀ hdL).1 ((M.distCellFace_div_le_intFaceRatio hK hL).trans (hθ σ hσ))]
    have h1_sq : M.faceMeasure σ * M.distFace σ * (|u K| ^ (p - 1) + |u L| ^ (p - 1)) ^ 2 ≤
        A σ ^ 2 := by
      rw [hA_sq, M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL]
      have hpow2 : (|u K| ^ (p - 1) + |u L| ^ (p - 1)) ^ 2 ≤
          2 * (|u K| ^ (2 * (p - 1)) + |u L| ^ (2 * (p - 1))) := by
        rw [← h2pow (abs_nonneg (u K)), ← h2pow (abs_nonneg (u L))]
        nlinarith [sq_nonneg (|u K| ^ (p - 1) - |u L| ^ (p - 1))]
      calc _ ≤ 2 * (M.faceMeasure σ * M.distFace σ * |u K| ^ (2 * (p - 1)) +
              M.faceMeasure σ * M.distFace σ * |u L| ^ (2 * (p - 1))) := by
            nlinarith [mul_nonneg hm_pos.le hdσ.le]
        _ ≤ 2 * (M.faceMeasure σ * ((1 + θ) * M.distCellFace K σ) * |u K| ^ (2 * (p - 1)) +
              M.faceMeasure σ * ((1 + θ) * M.distCellFace L σ) * |u L| ^ (2 * (p - 1))) := by
            gcongr
        _ = _ := by ring
    have h2_sq : M.faceMeasure σ / M.distFace σ * (|u K - uFace σ| + |u L - uFace σ|) ^ 2 ≤
        B σ ^ 2 := by
      rw [hB_sq, M.incidentCells_int hKL hK hL hσ, Finset.sum_pair hKL]; dsimp only [K, L]
      have hcs2 : (|u (M.faceCell σ) - uFace σ| +
            |u (M.otherCell σ (M.faceCell σ)) - uFace σ|) ^ 2 ≤
          M.distFace σ * ((u (M.faceCell σ) - uFace σ) ^ 2 / M.distCellFace (M.faceCell σ) σ +
            (u (M.otherCell σ (M.faceCell σ)) - uFace σ) ^ 2 /
              M.distCellFace (M.otherCell σ (M.faceCell σ)) σ) := by
        rw [← sq_abs (u (M.faceCell σ) - uFace σ),
          ← sq_abs (u (M.otherCell σ (M.faceCell σ)) - uFace σ),
          div_add_div _ _ hdK.ne' hdL.ne', hdist_eq, mul_div_assoc', le_div_iff₀ (mul_pos hdK hdL)]
        nlinarith [sq_nonneg (|u (M.faceCell σ) - uFace σ| *
            M.distCellFace (M.otherCell σ (M.faceCell σ)) σ -
          |u (M.otherCell σ (M.faceCell σ)) - uFace σ| * M.distCellFace (M.faceCell σ) σ)]
      refine (mul_le_mul_of_nonneg_left hcs2 (div_pos hm_pos hdσ).le).trans_eq ?_
      have := hdK.ne'; have := hdL.ne'; have := hdσ.ne'; field_simp
    have hprod_le : M.faceMeasure σ * (|u K| ^ (p - 1) + |u L| ^ (p - 1)) *
        (|u K - uFace σ| + |u L - uFace σ|) ≤ A σ * B σ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [show (M.faceMeasure σ * (|u K| ^ (p - 1) + |u L| ^ (p - 1)) *
            (|u K - uFace σ| + |u L - uFace σ|)) ^ 2 =
          (M.faceMeasure σ * M.distFace σ * (|u K| ^ (p - 1) + |u L| ^ (p - 1)) ^ 2) *
            (M.faceMeasure σ / M.distFace σ * (|u K - uFace σ| + |u L - uFace σ|) ^ 2) by
        have := hdσ.ne'; field_simp, mul_pow]
      exact mul_le_mul h1_sq h2_sq (mul_nonneg (div_nonneg hm_pos.le hdσ.le) (sq_nonneg _))
        (sq_nonneg _)
    calc _ ≤ M.faceMeasure σ * (p * (|u K| ^ (p - 1) + |u L| ^ (p - 1)) *
            (|u K - uFace σ| + |u L - uFace σ|)) := by
          refine mul_le_mul_of_nonneg_left ((abs_rpow_sub_abs_rpow_le hp (u K) (u L)).trans ?_)
            hm_pos.le
          gcongr; rw [show u K - u L = (u K - uFace σ) - (u L - uFace σ) by ring]; exact abs_sub _ _
      _ ≤ p * (A σ * B σ) := by linarith [mul_le_mul_of_nonneg_left hprod_le (zero_le_one.trans hp)]
  have hext_face : ∀ σ ∈ M.extFaces,
      M.faceMeasure σ * |u (M.faceCell σ)| ^ p ≤ p * (A σ * B σ) := fun σ hσ ↦ by
    set K := M.faceCell σ; have hK := M.mem_cellFaces_faceCell σ
    have hm_pos := M.faceMeasure_pos σ; have hdK := M.distCellFace_pos hK
    have hpow_split : |u K| ^ p = |u K| ^ (p - 1) * |u K| := by
      by_cases hu0 : u K = 0
      · simp [hu0, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
      · conv_rhs => rhs; rw [← Real.rpow_one |u K|]
        rw [← Real.rpow_add (abs_pos.2 hu0), sub_add_cancel]
    have hsq : (M.faceMeasure σ * |u K| ^ p) ^ 2 ≤ (A σ * B σ) ^ 2 := by
      rw [hpow_split, mul_pow (A σ), hA_sq, hB_sq, M.incidentCells_ext_eq hσ]
      simp only [Finset.sum_singleton]; dsimp only [K]
      rw [show (M.faceMeasure σ * (|u (M.faceCell σ)| ^ (p - 1) * |u (M.faceCell σ)|)) ^ 2 =
          (M.faceMeasure σ * M.distCellFace (M.faceCell σ) σ *
            |u (M.faceCell σ)| ^ (2 * (p - 1))) * ((M.faceMeasure σ /
            M.distCellFace (M.faceCell σ) σ) * (u (M.faceCell σ) - uFace σ) ^ 2) by
        rw [huExt σ hσ, sub_zero, ← sq_abs (u (M.faceCell σ)),
          ← h2pow (abs_nonneg (u (M.faceCell σ)))]; have := hdK.ne'; field_simp]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hm_pos.le
        hdK.le) (Real.rpow_nonneg (abs_nonneg _) _)) (show 1 ≤ 2 * (1 + θ) by linarith))
        (mul_nonneg (div_nonneg hm_pos.le hdK.le) (sq_nonneg _))
    exact (le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans
      (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hp)
  have huniv : (Finset.univ : Finset M.Face) = M.intFaces ∪ M.extFaces := by
    ext σ; simp [M.mem_int_or_ext σ]
  have hsum_A : ∑ σ : M.Face, A σ ^ 2 =
      2 * (1 + θ) * (d : ℝ) * ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (2 * (p - 1)) := by
    simp_rw [hA_sq, ← Finset.mul_sum]
    rw [← M.sum_cell_face_comm
      fun K σ ↦ M.faceMeasure σ * M.distCellFace K σ * |u K| ^ (2 * (p - 1)),
      show ∑ K : M.Cell, ∑ σ ∈ M.cellFaces K, M.faceMeasure σ * M.distCellFace K σ *
        |u K| ^ (2 * (p - 1)) = (d : ℝ) * ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (2 * (p - 1)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ ↦ by
        rw [← Finset.sum_mul, M.sum_faceMeasure_mul_distCellFace_eq K]; ring]; ring
  have hsum_B : ∑ σ : M.Face, B σ ^ 2 = M.discreteH1NormSq u uFace := by
    simp_rw [hB_sq]; rw [← M.sum_cell_face_comm
      fun K σ ↦ (M.faceMeasure σ / M.distCellFace K σ) * (u K - uFace σ) ^ 2,
      M.discreteH1NormSq_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset M.Face) A B
  rw [hsum_A, hsum_B] at hcs
  have hsum_AB : ∑ σ : M.Face, A σ * B σ ≤
      Real.sqrt (2 * (1 + θ) * (d : ℝ) * ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (2 * (p - 1))) *
        M.discreteH1Norm u uFace :=
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm.trans_le
      ((Real.sqrt_le_sqrt hcs).trans_eq (by rw [Real.sqrt_mul (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun K _ ↦ mul_nonneg (M.cellMeasure_pos K).le
          (Real.rpow_nonneg (abs_nonneg _) _))), M.discreteH1Norm_def]))
  calc _ ≤ (∑ σ ∈ M.intFaces, p * (A σ * B σ)) + ∑ σ ∈ M.extFaces, p * (A σ * B σ) :=
        add_le_add (Finset.sum_le_sum hint_face) (Finset.sum_le_sum hext_face)
    _ = p * ∑ σ : M.Face, A σ * B σ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_union M.disjoint_int_ext,
          ← huniv]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_AB (zero_le_one.trans hp)

private lemma rpow_setIntegral_rpow_abs_cellInterp_mul_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) (hd : 2 ≤ d)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) (hp : 1 ≤ p)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    let q' := (d : ℝ) / ((d : ℝ) - 1)
    (∫ x in Ω, |M.cellInterp u x| ^ (p * q')) ^ (1 / q') ≤
      gnsConst d * p * Real.sqrt (2 * (1 + θ) * (d : ℝ) *
        ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (2 * (p - 1))) * M.discreteH1Norm u uFace := by
  intro q'
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by have : (2 : ℝ) ≤ d := Nat.cast_le.2 hd; linarith
  have hq'_pos : 0 < q' := div_pos (Nat.cast_pos.2 (by omega)) hd1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let g : M.Cell → ℝ := fun K ↦ |u K| ^ p; let G := M.cellInterp g
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking one_pos
  let G_n (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := G ⋆[L, volume] (ρ n).normed volume
  let B : ℝ := p * Real.sqrt (2 * (1 + θ) * (d : ℝ) *
    ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (2 * (p - 1))) * M.discreteH1Norm u uFace
  let q'_nn : ℝ≥0 := ⟨q', hq'_pos.le⟩
  have hq'_inv : (q'_nn : ℝ)⁻¹ =
      (1 : ℝ≥0)⁻¹ - (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]; simp only [NNReal.coe_one, inv_one]
    change q'⁻¹ = (1 : ℝ) - (d : ℝ)⁻¹
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); dsimp [q']; field_simp
  have hGn_bound (n : ℕ) :
      eLpNorm (G_n n) (q'_nn : ℝ≥0∞) volume ≤ ENNReal.ofReal (gnsConst d * B) := by
    have hgns := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ((M.contDiff_cellInterp_convolution g (ρ n)).of_le (by simp))
      (M.hasCompactSupport_cellInterp_convolution g (ρ n))
      (le_rfl : (1 : ℝ≥0) ≤ 1) (by rw [finrank_euclideanSpace_fin]; omega) hq'_inv
    have hfd_eq : eLpNorm (fderiv ℝ (G_n n)) (1 : ℝ≥0) volume =
        ENNReal.ofReal (∫ x, ‖fderiv ℝ (G_n n) x‖) := by
      rw [ENNReal.coe_one, eLpNorm_one_eq_lintegral_eNorm
          (((M.contDiff_cellInterp_convolution g (ρ n)).of_le (by simp)).continuous_fderiv
            one_ne_zero).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal
          (M.integrable_norm_fderiv_cellInterp_convolution g (ρ n))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]; simp
    refine hgns.trans ?_; rw [hfd_eq, ENNReal.ofReal_mul (gnsConst_pos d).le]
    have hBV : ∫ x, ‖fderiv ℝ (G_n n) x‖ ≤ B :=
      (M.integral_norm_fderiv_cellInterp_convolution_le g (ρ n)).trans (by
        simp only [g, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact bv_power_jump_bound M hθ0 hθ hp u uFace huExt)
    exact mul_le_mul' (by simpa [ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal (snormConst_le_gnsConst d)) (ENNReal.ofReal_le_ofReal hBV)
  have hG_bound := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hGn_bound)
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (M.tendsto_eLpNorm_cellInterp_convolution_sub g))
    fun n ↦ (M.contDiff_cellInterp_convolution g (ρ n)).continuous.aestronglyMeasurable
  have hG_eq : eLpNorm G (q'_nn : ℝ≥0∞) volume =
      ENNReal.ofReal ((∫ x in Ω, |M.cellInterp u x| ^ (p * q')) ^ (1 / q')) := by
    rw [← M.eLpNorm_cellInterp_restrict_eq g (q'_nn : ℝ≥0∞),
      show (q'_nn : ℝ≥0∞) = ENNReal.ofReal q' from (ENNReal.ofReal_coe_nnreal).symm,
      M.eLpNorm_cellInterp_ofReal_eq hq'_pos g]
    congr 2; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hGx : M.cellInterp g x = |M.cellInterp u x| ^ p :=
      M.cellInterp_comp_of_map_zero (g := fun t : ℝ ↦ |t| ^ p)
        (by rw [abs_zero, Real.zero_rpow hp_pos.ne']) u x
    dsimp only; rw [hGx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
  rw [hG_eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (gnsConst_pos d).le
    (mul_nonneg (mul_nonneg hp_pos.le (Real.sqrt_nonneg _)) (M.discreteH1Norm_nonneg u uFace)))]
    at hG_bound
  simpa [B, mul_assoc] using hG_bound

/-- **Explicit-constant discrete Sobolev inequality for `d ≥ 3`** ($r = 2d / (d - 2)$):
$\bigl(\int_\Omega |u_{\mathcal{T}}(x)|^r\,dx\bigr)^{1/r} \le \mathrm{sobolevConstHigh}(d, \theta)\,
\|u\|_{1,\mathcal{D}}$. -/
theorem rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_ge_three {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) (hd : 3 ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    let r : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
    (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤
      sobolevConstHigh d θ * M.discreteH1Norm u uFace := by
  intro r
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd; linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  let p : ℝ := 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2); let q' : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  have hp : 1 ≤ p := (one_le_div hd2).2 (by linarith)
  have hr_pos : 0 < r := div_pos (by positivity) hd2
  have hbase := rpow_setIntegral_rpow_abs_cellInterp_mul_le M (by omega) hθ0 hθ hp u uFace huExt
  dsimp only at hbase
  rw [show p * q' = r by dsimp [p, q', r]; have := hd1.ne'; have := hd2.ne'; field_simp,
    show 2 * (p - 1) = r by dsimp [p, r]; have := hd2.ne'; field_simp; ring,
    ← M.setIntegral_rpow_abs_cellInterp_eq_sum hr_pos u] at hbase
  set I : ℝ := ∫ x in Ω, |M.cellInterp u x| ^ r
  rcases (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _ : 0 ≤ I).eq_or_lt with
    hI0 | hI_pos
  · dsimp only [I]; rw [← hI0, Real.zero_rpow (one_div_ne_zero hr_pos.ne')]
    exact mul_nonneg (sobolevConstHigh_pos hd hθ0).le (M.discreteH1Norm_nonneg u uFace)
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow I] at hbase
    have hdiv := div_le_div_of_nonneg_right hbase (Real.rpow_pos_of_pos hI_pos (1 / 2 : ℝ)).le
    have hrhs : gnsConst d * p * (Real.sqrt (2 * (1 + θ) * (d : ℝ)) * I ^ (1 / 2 : ℝ)) *
        M.discreteH1Norm u uFace / I ^ (1 / 2 : ℝ) =
        sobolevConstHigh d θ * M.discreteH1Norm u uFace := by
      dsimp [sobolevConstHigh, p]
      rw [show gnsConst d * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * (Real.sqrt (2 * (1 + θ) *
            (d : ℝ)) * I ^ (1 / 2 : ℝ)) * M.discreteH1Norm u uFace / I ^ (1 / 2 : ℝ) =
          (gnsConst d * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)) * Real.sqrt (2 * (1 + θ) * (d : ℝ)) *
            M.discreteH1Norm u uFace) * (I ^ (1 / 2 : ℝ) / I ^ (1 / 2 : ℝ)) by ring,
        div_self (Real.rpow_pos_of_pos hI_pos _).ne', mul_one]
    rwa [← Real.rpow_sub hI_pos, show 1 / q' - 1 / 2 = 1 / r by
      dsimp [q', r]; have := hd0.ne'; have := hd1.ne'; have := hd2.ne'; field_simp; ring,
      hrhs] at hdiv

theorem eLpNorm_cellInterp_le_of_dim_ge_three {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolytopalMesh d Ω) (hd : 3 ≤ d)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    let r : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)
    eLpNorm (M.cellInterp u) (ENNReal.ofReal r) (volume.restrict Ω) ≤
      ENNReal.ofReal (sobolevConstHigh d θ * M.discreteH1Norm u uFace) := by
  intro r
  rw [M.eLpNorm_cellInterp_ofReal_eq (div_pos (by positivity)
    (by have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd; linarith) : 0 < r) u]
  exact ENNReal.ofReal_le_ofReal
    (rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_ge_three M hd hθ0 hθ u uFace huExt)

/-- Mesh-uniform `∃ C > 0, ∀ M, ...` discrete Sobolev inequality for `d ≥ 3`. -/
theorem exists_uniform_discreteSobolev_dim_ge_three (d : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hd : 3 ≤ d) {θ : ℝ} (hθ0 : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh d Ω),
      (∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) →
      ∀ (u : M.Cell → ℝ) (uFace : M.Face → ℝ), (∀ σ ∈ M.extFaces, uFace σ = 0) →
        (∫ x in Ω, |M.cellInterp u x| ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
            (1 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
          C * M.discreteH1Norm u uFace :=
  ⟨sobolevConstHigh d θ, sobolevConstHigh_pos hd hθ0, fun M hθ u uFace huExt ↦
    rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_ge_three M hd hθ0 hθ u uFace huExt⟩

private lemma rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two_ge_two
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (M : PolytopalMesh 2 Ω)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) (hr : 2 ≤ r)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤
      sobolevConst2D (volume.real Ω) θ r * M.discreteH1Norm u uFace := by
  let p : ℝ := r / 2; have hp : 1 ≤ p := show 1 ≤ r / 2 by linarith
  have hr_pos : 0 < r := by linarith
  have hbase := rpow_setIntegral_rpow_abs_cellInterp_mul_le M le_rfl hθ0 hθ hp u uFace huExt
  dsimp only at hbase; norm_num at hbase
  rw [show p * 2 = r by dsimp [p]; ring, show 2 * (p - 1) = r - 2 by dsimp [p]; ring] at hbase
  set I : ℝ := ∫ x in Ω, |M.cellInterp u x| ^ r
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hvol_pos : 0 < volume.real Ω := M.volume_real_domain_pos
  have hholder : ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (r - 2) ≤
      I ^ ((r - 2) / r) * volume.real Ω ^ (2 / r) := by
    rcases hr.eq_or_lt with rfl | hgt
    · simp [M.sum_cellMeasure_eq_volume_real]
    · let p₁ : ℝ := r / (r - 2); let q₁ : ℝ := r / 2
      have hr2_ne : r - 2 ≠ 0 := by linarith
      have hconj : Real.HolderConjugate p₁ q₁ := Real.holderConjugate_iff.2
        ⟨(one_lt_div (by linarith)).2 (by linarith), by
          dsimp [p₁, q₁]; rw [inv_div, inv_div]; have := hr_pos.ne'; field_simp; ring⟩
      let f : M.Cell → ℝ := fun K ↦ M.cellMeasure K ^ (1 / p₁) * |u K| ^ (r - 2)
      let g : M.Cell → ℝ := fun K ↦ M.cellMeasure K ^ (1 / q₁)
      have hinv1 : 1 / p₁ + 1 / q₁ = 1 := by
        dsimp [p₁, q₁]; rw [one_div_div, one_div_div]; have := hr_pos.ne'; field_simp; ring
      have hsum_eq : ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (r - 2) = ∑ K : M.Cell, f K * g K :=
        Finset.sum_congr rfl fun K _ ↦ by
          calc M.cellMeasure K * |u K| ^ (r - 2)
              = M.cellMeasure K ^ (1 / p₁ + 1 / q₁) * |u K| ^ (r - 2) := by
                rw [hinv1, Real.rpow_one]
            _ = (M.cellMeasure K ^ (1 / p₁) * M.cellMeasure K ^ (1 / q₁)) * |u K| ^ (r - 2) := by
                rw [Real.rpow_add (M.cellMeasure_pos K)]
            _ = f K * g K := by dsimp [f, g]; ring
      have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hconj
        (fun K _ ↦ mul_nonneg (Real.rpow_nonneg (M.cellMeasure_pos K).le _)
          (Real.rpow_nonneg (abs_nonneg _) _))
        (fun K _ ↦ Real.rpow_nonneg (M.cellMeasure_pos K).le _)
      rw [← hsum_eq] at hcs; refine hcs.trans_eq ?_
      have hf_sum : ∑ K : M.Cell, f K ^ p₁ = I := by
        dsimp only [I]; rw [M.setIntegral_rpow_abs_cellInterp_eq_sum hr_pos u]
        exact Finset.sum_congr rfl fun K _ ↦ by
          dsimp [f]; rw [Real.mul_rpow (Real.rpow_nonneg (M.cellMeasure_pos K).le _)
              (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (M.cellMeasure_pos K).le,
            ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hconj.ne_zero, Real.rpow_one]
          congr 2; dsimp [p₁]; field_simp
      have hg_sum : ∑ K : M.Cell, g K ^ q₁ = volume.real Ω := by
        rw [← M.sum_cellMeasure_eq_volume_real]; exact Finset.sum_congr rfl fun K _ ↦ by
          dsimp [g]; rw [← Real.rpow_mul (M.cellMeasure_pos K).le,
            one_div_mul_cancel hconj.symm.ne_zero, Real.rpow_one]
      rw [hf_sum, hg_sum]; congr 2 <;> [dsimp [p₁]; dsimp [q₁]] <;> field_simp
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0, Real.zero_rpow (one_div_ne_zero hr_pos.ne')]
    exact mul_nonneg (sobolevConst2D_pos hvol_pos hθ0).le (M.discreteH1Norm_nonneg u uFace)
  · have hsqrt_le : Real.sqrt (2 * (1 + θ) * (2 : ℕ) *
        ∑ K : M.Cell, M.cellMeasure K * |u K| ^ (r - 2)) ≤
        Real.sqrt (2 * (1 + θ) * 2) * (I ^ ((r - 2) / (2 * r)) * volume.real Ω ^ (1 / r)) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hholder (by positivity))).trans_eq (by
        rw [show (2 : ℝ) * (1 + θ) * (2 : ℕ) = 2 * (1 + θ) * 2 by norm_num,
          Real.sqrt_mul (by positivity),
          show Real.sqrt (I ^ ((r - 2) / r) * volume.real Ω ^ (2 / r)) =
            (I ^ ((r - 2) / r) * volume.real Ω ^ (2 / r)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
          Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hvol_pos.le _),
          ← Real.rpow_mul hI_nn, ← Real.rpow_mul hvol_pos.le]; congr 3 <;> ring)
    have hbound : I ^ (1 / 2 : ℝ) ≤ gnsConst 2 * p * Real.sqrt (2 * (1 + θ) * 2) *
        (I ^ ((r - 2) / (2 * r)) * volume.real Ω ^ (1 / r)) * M.discreteH1Norm u uFace :=
      (hbase.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg (gnsConst_pos 2).le (zero_le_one.trans hp)))
        (M.discreteH1Norm_nonneg u uFace))).trans_eq (by ring)
    have hdiv := div_le_div_of_nonneg_right hbound
      (Real.rpow_pos_of_pos hI_pos ((r - 2) / (2 * r))).le
    have hsqrt_4 : Real.sqrt (2 * (1 + θ) * 2) = 2 * Real.sqrt (1 + θ) := by
      rw [show 2 * (1 + θ) * 2 = 2 ^ 2 * (1 + θ) by ring,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
    have hrhs : gnsConst 2 * p * Real.sqrt (2 * (1 + θ) * 2) *
        (I ^ ((r - 2) / (2 * r)) * volume.real Ω ^ (1 / r)) * M.discreteH1Norm u uFace /
        I ^ ((r - 2) / (2 * r)) =
        sobolevConst2D (volume.real Ω) θ r * M.discreteH1Norm u uFace := by
      rw [hsqrt_4]; dsimp [sobolevConst2D, p]; rw [max_eq_right hr]
      rw [show gnsConst 2 * (r / 2) * (2 * Real.sqrt (1 + θ)) *
            (I ^ ((r - 2) / (2 * r)) * volume.real Ω ^ (1 / r)) * M.discreteH1Norm u uFace /
            I ^ ((r - 2) / (2 * r)) =
          (gnsConst 2 * r * Real.sqrt (1 + θ) * volume.real Ω ^ (1 / r) *
            M.discreteH1Norm u uFace) * (I ^ ((r - 2) / (2 * r)) / I ^ ((r - 2) / (2 * r))) by ring,
        div_self (Real.rpow_pos_of_pos hI_pos _).ne', mul_one]
    rwa [← Real.rpow_sub hI_pos, show (1 / 2 : ℝ) - (r - 2) / (2 * r) = 1 / r by
      have := hr_pos.ne'; field_simp; ring, hrhs] at hdiv

/-- **Explicit-constant discrete Sobolev inequality for `d = 2`**: for every $1 \le r < \infty$,
$\bigl(\int_\Omega |u_{\mathcal{T}}(x)|^r\,dx\bigr)^{1/r} \le
\mathrm{sobolevConst2D}(\mathrm{vol}(\Omega), \theta, r)\, \|u\|_{1,\mathcal{D}}$. -/
theorem rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (M : PolytopalMesh 2 Ω)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) (hr : 1 ≤ r)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤
      sobolevConst2D (volume.real Ω) θ r * M.discreteH1Norm u uFace := by
  rcases le_or_gt 2 r with hr2 | hr2
  · exact rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two_ge_two M hθ0 hθ hr2 u uFace huExt
  · have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hvol_pos : 0 < volume.real Ω := M.volume_real_domain_pos
    have h2_enn : eLpNorm (M.cellInterp u) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (sobolevConst2D (volume.real Ω) θ 2 * M.discreteH1Norm u uFace) := by
      have he2 := M.eLpNorm_cellInterp_ofReal_eq (by norm_num : (0 : ℝ) < 2) u
      rw [ENNReal.ofReal_ofNat] at he2; rw [he2]
      exact ENNReal.ofReal_le_ofReal
        (rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two_ge_two M hθ0 hθ le_rfl u uFace huExt)
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict Ω) (f := M.cellInterp u) (q := (2 : ℝ≥0∞))
      (ENNReal.ofReal_le_ofReal hr2.le |>.trans_eq (by simp))
      (M.aestronglyMeasurable_cellInterp u _)
    rw [show (2 : ℝ≥0∞).toReal = 2 by simp, ENNReal.toReal_ofReal hr_pos.le,
      Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal M.domain_measure_lt_top.ne,
      ← Measure.real_def] at hcomp
    have hexp_nn : 0 ≤ 1 / r - 1 / 2 := by
      have := div_le_div_of_nonneg_left zero_le_one hr_pos hr2.le; linarith
    have hcomp' : ENNReal.ofReal ((∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r)) ≤
        ENNReal.ofReal (sobolevConst2D (volume.real Ω) θ 2 * M.discreteH1Norm u uFace *
          volume.real Ω ^ (1 / r - 1 / 2)) := by
      rw [← M.eLpNorm_cellInterp_ofReal_eq hr_pos u]
      refine hcomp.trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (sobolevConst2D_pos hvol_pos hθ0).le
          (M.discreteH1Norm_nonneg u uFace)), ENNReal.ofReal_rpow_of_nonneg hvol_pos.le hexp_nn]
      exact mul_le_mul_of_nonneg_right h2_enn zero_le
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (sobolevConst2D_pos hvol_pos hθ0).le
      (M.discreteH1Norm_nonneg u uFace)) (Real.rpow_nonneg hvol_pos.le _))] at hcomp'
    refine hcomp'.trans_eq ?_; dsimp [sobolevConst2D]; rw [max_eq_left le_rfl, max_eq_left hr2.le]
    calc _ = gnsConst 2 * 2 * Real.sqrt (1 + θ) *
            (volume.real Ω ^ (1 / (2 : ℝ)) * volume.real Ω ^ (1 / r - 1 / 2)) *
            M.discreteH1Norm u uFace := by ring
      _ = _ := by rw [← Real.rpow_add hvol_pos, add_sub_cancel]

theorem eLpNorm_cellInterp_le_of_dim_two
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (M : PolytopalMesh 2 Ω)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : ∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) (hr : 1 ≤ r)
    (u : M.Cell → ℝ) (uFace : M.Face → ℝ) (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    eLpNorm (M.cellInterp u) (ENNReal.ofReal r) (volume.restrict Ω) ≤
      ENNReal.ofReal (sobolevConst2D (volume.real Ω) θ r * M.discreteH1Norm u uFace) := by
  rw [M.eLpNorm_cellInterp_ofReal_eq (zero_lt_one.trans_le hr) u]
  exact ENNReal.ofReal_le_ofReal
    (rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two M hθ0 hθ hr u uFace huExt)

/-- Mesh-uniform `∃ C > 0, ∀ M, ...` discrete Sobolev inequality for `d = 2` and `1 ≤ r`. -/
theorem exists_uniform_discreteSobolev_dim_two (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {θ r : ℝ} (hθ0 : 0 < θ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh 2 Ω),
      (∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) →
      ∀ (u : M.Cell → ℝ) (uFace : M.Face → ℝ), (∀ σ ∈ M.extFaces, uFace σ = 0) →
        (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤ C * M.discreteH1Norm u uFace := by
  by_cases hvol : 0 < volume.real Ω
  · exact ⟨sobolevConst2D (volume.real Ω) θ r, sobolevConst2D_pos hvol hθ0,
      fun M hθ u uFace huExt ↦
        rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two M hθ0 hθ hr u uFace huExt⟩
  · exact ⟨1, zero_lt_one, fun M _ _ _ _ ↦ absurd M.volume_real_domain_pos hvol⟩

/-- **1D $L^\infty(\Omega)$ discrete Sobolev bound** (unconditional on `θ`):
for `M : PolytopalMesh 1 Ω` and `uFace σ = 0` on `M.extFaces`,
$|u_{\mathcal{T}}(x)| \le \sqrt{\mathrm{vol}(\Omega)}\,\|u\|_{1,\mathcal{D}}$
for almost every $x \in \Omega$. -/
theorem ae_abs_cellInterp_le_of_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (M : PolytopalMesh 1 Ω) (u : M.Cell → ℝ) (uFace : M.Face → ℝ)
    (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    ∀ᵐ x ∂volume.restrict Ω,
      |M.cellInterp u x| ≤ Real.sqrt (volume.real Ω) * M.discreteH1Norm u uFace := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
  let U := M.cellInterp u
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ContDiffBump.shrinking one_pos
  let u_n (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ := U ⋆[L, volume] (ρ n).normed volume
  let e1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let e1Equiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  let e1Homeo : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := e1CLM, invFun := fun x ↦ x 0, left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; rw [Fin.fin_one_eq_zero i]; rfl
      continuous_toFun := e1CLM.continuous
      continuous_invFun := (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous }
  have he1_mp : MeasurePreserving e1Equiv volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have he1_norm : ‖e1CLM 1‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e1CLM]
  have hun_pt (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
      |u_n n x| ≤ Real.sqrt (volume.real Ω) * M.discreteH1Norm u uFace := by
    let f : ℝ → ℝ := (u_n n) ∘ e1CLM
    have hf_cd : ContDiff ℝ 1 f :=
      ((M.contDiff_cellInterp_convolution u (ρ n)).of_le (by simp)).comp e1CLM.contDiff
    have hf_supp : HasCompactSupport f :=
      (M.hasCompactSupport_cellInterp_convolution u (ρ n)).comp_homeomorph e1Homeo
    have hderiv_le (s : ℝ) : |deriv f s| ≤ ‖fderiv ℝ (u_n n) (e1CLM s)‖ := by
      have hfd := (((M.contDiff_cellInterp_convolution u (ρ n)).of_le (by simp)).differentiable
        one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (by simpa using e1CLM.hasDerivAt)
      rw [hfd.deriv]
      exact ((fderiv ℝ (u_n n) (e1CLM s)).le_opNorm (e1CLM 1)).trans_eq (by rw [he1_norm, mul_one])
    have hint_df : Integrable (fun s ↦ |deriv f s|) volume :=
      (hf_cd.continuous_deriv le_rfl).norm.integrable_of_hasCompactSupport hf_supp.deriv.norm
    have hint_comp : Integrable (fun s ↦ ‖fderiv ℝ (u_n n) (e1CLM s)‖) volume := by
      dsimp only [u_n, U, L]
      exact he1_mp.integrable_comp_of_integrable
        (M.integrable_norm_fderiv_cellInterp_convolution u (ρ n))
    calc |u_n n x| = ‖∫ s in Iic (x 0), deriv f s‖ := by
          rw [← show f (x 0) = u_n n x from congrArg (u_n n) (e1Homeo.right_inv x),
            hf_supp.integral_Iic_deriv_eq hf_cd (x 0), Real.norm_eq_abs]
      _ ≤ ∫ s in Iic (x 0), ‖deriv f s‖ := norm_integral_le_integral_norm (fun s ↦ deriv f s)
      _ = ∫ s in Iic (x 0), |deriv f s| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ s, |deriv f s| :=
          setIntegral_le_integral hint_df (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ∫ s, ‖fderiv ℝ (u_n n) (e1CLM s)‖ := integral_mono hint_df hint_comp hderiv_le
      _ = ∫ y, ‖fderiv ℝ (u_n n) y‖ := by
          dsimp only [u_n, U, L]
          exact he1_mp.integral_comp' (fun y ↦
            ‖fderiv ℝ (M.cellInterp u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
              ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, volume] (ρ n).normed volume) y‖)
      _ ≤ Real.sqrt ((1 : ℕ) * volume.real Ω) * M.discreteH1Norm u uFace :=
          (M.integral_norm_fderiv_cellInterp_convolution_le u (ρ n)).trans
            (M.sum_intFaces_add_extFaces_abs_le u uFace huExt)
      _ = _ := by simp
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (M.tendsto_eLpNorm_cellInterp_convolution_sub u)).exists_seq_tendsto_ae
  exact ae_restrict_of_ae (hae.mono fun x hx ↦
    le_of_tendsto hx.abs (Eventually.of_forall fun k ↦ hun_pt (ns k) x))

/-- **Explicit-constant discrete Sobolev inequality for `d = 1`** (unconditional on `θ`):
for every $1 \le r < \infty$,
$\bigl(\int_\Omega |u_{\mathcal{T}}(x)|^r\,dx\bigr)^{1/r} \le
\mathrm{sobolevConst1D}(\mathrm{vol}(\Omega), r)\, \|u\|_{1,\mathcal{D}}$. -/
theorem rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_one
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (M : PolytopalMesh 1 Ω)
    {r : ℝ} (hr : 1 ≤ r) (u : M.Cell → ℝ) (uFace : M.Face → ℝ)
    (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤
      sobolevConst1D (volume.real Ω) r * M.discreteH1Norm u uFace := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hbound := eLpNorm_le_of_ae_bound (μ := volume.restrict Ω) (p := ENNReal.ofReal r)
    (M.aestronglyMeasurable_cellInterp u _) (ae_abs_cellInterp_le_of_dim_one M u uFace huExt)
  rw [M.eLpNorm_cellInterp_ofReal_eq hr_pos u, ENNReal.toReal_ofReal hr_pos.le,
    Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal M.domain_measure_lt_top.ne,
    ← Measure.real_def] at hbound
  have hvol_nn : 0 ≤ volume.real Ω := measureReal_nonneg
  rw [ENNReal.ofReal_rpow_of_nonneg hvol_nn (inv_nonneg.2 hr_pos.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hvol_nn _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hvol_nn _)
      (mul_nonneg (Real.sqrt_nonneg _) (M.discreteH1Norm_nonneg u uFace)))] at hbound
  refine hbound.trans_eq ?_; dsimp [sobolevConst1D]; rw [one_div, mul_assoc]

theorem eLpNorm_cellInterp_le_of_dim_one
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (M : PolytopalMesh 1 Ω)
    {r : ℝ} (hr : 1 ≤ r) (u : M.Cell → ℝ) (uFace : M.Face → ℝ)
    (huExt : ∀ σ ∈ M.extFaces, uFace σ = 0) :
    eLpNorm (M.cellInterp u) (ENNReal.ofReal r) (volume.restrict Ω) ≤
      ENNReal.ofReal (sobolevConst1D (volume.real Ω) r * M.discreteH1Norm u uFace) := by
  rw [M.eLpNorm_cellInterp_ofReal_eq (zero_lt_one.trans_le hr) u]
  exact ENNReal.ofReal_le_ofReal
    (rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_one M hr u uFace huExt)

/-- Mesh-uniform `∃ C > 0, ∀ M, ...` discrete Sobolev inequality for `d = 1` and `1 ≤ r`
(without regularity hypothesis on `θ`). -/
theorem exists_uniform_discreteSobolev_dim_one (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh 1 Ω),
      ∀ (u : M.Cell → ℝ) (uFace : M.Face → ℝ), (∀ σ ∈ M.extFaces, uFace σ = 0) →
        (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤ C * M.discreteH1Norm u uFace := by
  by_cases hvol : 0 < volume.real Ω
  · exact ⟨sobolevConst1D (volume.real Ω) r, sobolevConst1D_pos hvol, fun M u uFace huExt ↦
      rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_one M hr u uFace huExt⟩
  · exact ⟨1, zero_lt_one, fun M _ _ _ ↦ absurd M.volume_real_domain_pos hvol⟩

/-- **Unified mesh-uniform discrete Sobolev inequality**: for `Ω ⊆ ℝ^d` (`d ≥ 1`), interior
regularity `θ > 0`, and admissible `r` (`r = 2d/(d-2)` for `d ≥ 3`, or `1 ≤ r < ∞` for `d ≤ 2`),
there exists mesh-independent `C > 0` with
$\bigl(\int_\Omega |u_{\mathcal{T}}(x)|^r\,dx\bigr)^{1/r} \le C \|u\|_{1,\mathcal{D}}$. -/
theorem exists_uniform_discreteSobolev (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {θ r : ℝ} (hθ0 : 0 < θ)
    (hr : (3 ≤ d ∧ r = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d = 2 ∧ 1 ≤ r) ∨ (d = 1 ∧ 1 ≤ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh d Ω),
      (∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) →
      ∀ (u : M.Cell → ℝ) (uFace : M.Face → ℝ), (∀ σ ∈ M.extFaces, uFace σ = 0) →
        (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤ C * M.discreteH1Norm u uFace := by
  rcases hr with ⟨hd, rfl⟩ | ⟨rfl, hr2⟩ | ⟨rfl, hr1⟩
  · exact exists_uniform_discreteSobolev_dim_ge_three d Ω hd hθ0
  · exact exists_uniform_discreteSobolev_dim_two Ω hθ0 hr2
  · obtain ⟨C, hC, h⟩ := exists_uniform_discreteSobolev_dim_one Ω hr1
    exact ⟨C, hC, fun M _ u uFace huExt ↦ h M u uFace huExt⟩

/-- Unified `eLpNorm` form of `exists_uniform_discreteSobolev`. -/
theorem exists_uniform_eLpNorm_discreteSobolev (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {θ r : ℝ} (hθ0 : 0 < θ)
    (hr : (3 ≤ d ∧ r = 2 * (d : ℝ) / ((d : ℝ) - 2)) ∨ (d = 2 ∧ 1 ≤ r) ∨ (d = 1 ∧ 1 ≤ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolytopalMesh d Ω),
      (∀ σ ∈ M.intFaces, M.intFaceRatio σ ≤ θ) →
      ∀ (u : M.Cell → ℝ) (uFace : M.Face → ℝ), (∀ σ ∈ M.extFaces, uFace σ = 0) →
        eLpNorm (M.cellInterp u) (ENNReal.ofReal r) (volume.restrict Ω) ≤
          ENNReal.ofReal (C * M.discreteH1Norm u uFace) := by
  have hr_pos : 0 < r := by
    rcases hr with ⟨hd, rfl⟩ | ⟨_, hr2⟩ | ⟨_, hr1⟩
    · exact div_pos (by have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd; linarith)
        (by have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd; linarith)
    · linarith
    · linarith
  obtain ⟨C, hC, h⟩ := exists_uniform_discreteSobolev d Ω hθ0 hr
  refine ⟨C, hC, fun M hθ u uFace huExt ↦ ?_⟩
  rw [M.eLpNorm_cellInterp_ofReal_eq hr_pos u]
  exact ENNReal.ofReal_le_ofReal (h M hθ u uFace huExt)

end DiscreteSobolevInequalities

/-! ### 5. Concrete Positive Witness on `cartesianWitness2D` -/

section Witness

private def cartesianWitness2D : PolytopalMesh.{0, 0} 2 TPFA.cartesianWitness2D.domain :=
  toHybridPolytopalMesh TPFA.cartesianWitness2D

private lemma discreteH1Norm_pos_of_ne_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolytopalMesh d Ω) {u : M.Cell → ℝ} {uFace : M.Face → ℝ}
    {σ₀ : M.Face} (_hσ₀ : σ₀ ∈ M.extFaces) (huExt : uFace σ₀ = 0)
    (hne : u (M.faceCell σ₀) ≠ 0) : 0 < M.discreteH1Norm u uFace := by
  rw [PolytopalMesh.discreteH1Norm_def, Real.sqrt_pos, PolytopalMesh.discreteH1NormSq_def]
  have hK₀ := M.mem_cellFaces_faceCell σ₀
  have hterm : 0 < (M.faceMeasure σ₀ / M.distCellFace (M.faceCell σ₀) σ₀) *
      (u (M.faceCell σ₀) - uFace σ₀) ^ 2 := by
    rw [huExt, sub_zero]
    exact mul_pos (div_pos (M.faceMeasure_pos σ₀) (M.distCellFace_pos hK₀)) (sq_pos_of_ne_zero hne)
  exact hterm.trans_le ((Finset.single_le_sum (f := fun σ ↦ (M.faceMeasure σ /
      M.distCellFace (M.faceCell σ₀) σ) * (u (M.faceCell σ₀) - uFace σ) ^ 2)
    (fun σ hσ ↦ mul_nonneg (div_nonneg (M.faceMeasure_pos σ).le (M.distCellFace_pos hσ).le)
      (sq_nonneg _)) hK₀).trans (Finset.single_le_sum (f := fun K ↦ ∑ σ ∈ M.cellFaces K,
      (M.faceMeasure σ / M.distCellFace K σ) * (u K - uFace σ) ^ 2)
    (fun K _ ↦ Finset.sum_nonneg fun σ hσ ↦ mul_nonneg (div_nonneg (M.faceMeasure_pos σ).le
      (M.distCellFace_pos hσ).le) (sq_nonneg _)) (Finset.mem_univ (M.faceCell σ₀))))

private lemma rpow_abs_cellInterp_pos_of_ne_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolytopalMesh d Ω) {r : ℝ} (hr : 0 < r) {u : M.Cell → ℝ}
    (K₀ : M.Cell) (hne : u K₀ ≠ 0) : 0 < (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) := by
  rw [M.setIntegral_rpow_abs_cellInterp_eq_sum hr u]
  exact Real.rpow_pos_of_pos ((mul_pos (M.cellMeasure_pos K₀) (Real.rpow_pos_of_pos (abs_pos.2 hne)
    _)).trans_le (Finset.single_le_sum (fun K _ ↦ mul_nonneg (M.cellMeasure_pos K).le
      (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ K₀))) _

private lemma cartesianWitness2D_intFaceRatio_le :
    ∀ σ ∈ cartesianWitness2D.intFaces, cartesianWitness2D.intFaceRatio σ ≤ 100 := by
  let G := TPFA.cartesianWitness2D
  intro σ _; rw [PolytopalMesh.intFaceRatio_le_iff]; intro K L hK hL
  have hbd (C : G.CellIdx) (hC : σ ∈ (toHybridPolytopalMesh G).cellFaces C) :
      (1 : ℝ) / 20 ≤ (toHybridPolytopalMesh G).distCellFace C σ ∧
        (toHybridPolytopalMesh G).distCellFace C σ ≤ 1 / 2 := by
    rw [toHybridPolytopalMesh_distCellFace G hC]
    have hw : (1 : ℝ) / 10 ≤ G.width σ.axis (C σ.axis) ∧ G.width σ.axis (C σ.axis) ≤ 1 := by
      change (1 : ℝ) / 10 ≤ (if (C σ.axis).1 = 0 then (1 : ℝ) else 1 / 10) ∧
        (if (C σ.axis).1 = 0 then (1 : ℝ) else 1 / 10) ≤ 1; split_ifs <;> norm_num
    exact ⟨by linarith, by linarith⟩
  exact (div_le_div₀ (by positivity) (hbd K hK).2 (by positivity) (hbd L hL).1).trans (by norm_num)

/-- Concrete positive witness on the 2D non-uniform `2 × 2` mesh `cartesianWitness2D`. -/
private theorem exists_nontrivial_discreteSobolev_witness_2D {r : ℝ} (hr : 1 ≤ r) :
    let Ω := TPFA.cartesianWitness2D.domain; let M : PolytopalMesh.{0, 0} 2 Ω := cartesianWitness2D
    ∃ (u : M.Cell → ℝ) (uFace : M.Face → ℝ),
      Nontrivial M.Cell ∧ (∃ K₁ K₂ : M.Cell, u K₁ ≠ u K₂) ∧
      (∀ σ ∈ M.extFaces, uFace σ = 0) ∧ 0 < M.discreteH1Norm u uFace ∧
      0 < (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2),
        ∫ x, |M.cellInterp u (x + ξ) - M.cellInterp u x| ≤
          ‖ξ‖ * Real.sqrt ((2 : ℝ) * volume.real Ω) * M.discreteH1Norm u uFace) ∧
      (∫ x in Ω, |M.cellInterp u x| ^ r) ^ (1 / r) ≤
        sobolevConst2D (volume.real Ω) 100 r * M.discreteH1Norm u uFace := by
  classical
  let Ω := TPFA.cartesianWitness2D.domain; let M : PolytopalMesh.{0, 0} 2 Ω := cartesianWitness2D
  let u : M.Cell → ℝ := fun K ↦ if (K 0).1 = 0 then 1 else 2
  let uFace : M.Face → ℝ := fun σ ↦ if σ ∈ M.extFaces then 0 else 1
  have huExt : ∀ σ ∈ M.extFaces, uFace σ = 0 := fun σ hσ ↦ by simp [uFace, hσ]
  obtain ⟨σ₀, hσ₀⟩ := M.extFaces_nonempty; obtain ⟨K₀⟩ := M.cellNonempty
  exact ⟨u, uFace, ⟨⟨(fun _ ↦ (0 : Fin 2) : TPFA.cartesianWitness2D.CellIdx),
      (fun _ ↦ (1 : Fin 2) : TPFA.cartesianWitness2D.CellIdx),
      fun h ↦ absurd (congrFun h 0) (by decide)⟩⟩,
    ⟨fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2), by simp [u]⟩, huExt,
    discreteH1Norm_pos_of_ne_zero M hσ₀ (huExt σ₀ hσ₀) (by dsimp [u]; split_ifs <;> norm_num),
    rpow_abs_cellInterp_pos_of_ne_zero M (zero_lt_one.trans_le hr) K₀
      (by dsimp [u]; split_ifs <;> norm_num),
    fun ξ ↦ M.integral_abs_cellInterp_add_sub_le u uFace huExt ξ,
    rpow_setIntegral_rpow_abs_cellInterp_le_of_dim_two M (by norm_num : (0 : ℝ) < 100)
      cartesianWitness2D_intFaceRatio_le hr u uFace huExt⟩

end Witness

end PaperLib.NumericalAnalysis.HybridMimetic
