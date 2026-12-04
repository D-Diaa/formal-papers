module

public import PaperLib.Analysis.PDE.ConicalNonlocal.GrowthSpace
public import PaperLib.Analysis.PDE.ConicalNonlocal.Operator

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Boundary `C²`-Boundedness, Singular Cutoffs, and Half-Space Measure Helpers

For a real inner product space `E`, unit inward normal `η : E`, and fractional order `s > 0`,
this module establishes the core definitions and analytic/measure-theoretic helpers for
half-space nonlocal integration by parts:

1. **Boundary `C²`-boundedness (`HasBoundedC2OnHalfSpace`)**:
   functions `u : E → ℝ` that are `C²` on `EuclideanGeometry.halfSpace η` with uniform bounds on
   `|u x|`, `‖fderiv ℝ u x‖`, and `‖iteratedFDeriv ℝ 2 u x‖` on `K ∩ halfSpace η` for every compact
   `K ⊆ closure (halfSpace η)`, together with `hasBoundedC2OnHalfSpace_indicator_shift` and
   `[Nontrivial E]` separation witnesses.
2. **Singular boundary-power cutoffs (`singularBoundaryCutoff`)**:
   `v_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α * ψ x` with continuity, smoothness, compact support,
   and `MemGrowthLs` bounds.
3. **Analytic, orthogonal-splitting, and radial measure helpers**:
   second-difference bounds, `⟪x, η⟫_ℝ ^ β` integrability near `∂H_η`, exterior `‖z‖ ^ p`
   integrability and radial/annular formulas, symmetric second-difference Fubini identity, and
   product measurability of `conicalOpIntegrand`.

## Main definitions

* `PaperLib.ConicalNonlocal.HasBoundedC2OnHalfSpace`: `C²`-regularity on `halfSpace η` with
  uniform bounds on `|u|`, `‖fderiv ℝ u‖`, and `‖iteratedFDeriv ℝ 2 u‖` over `K ∩ halfSpace η`
  for every compact `K ⊆ closure (halfSpace η)`.
* `PaperLib.ConicalNonlocal.singularBoundaryCutoff`: singular boundary-power cutoff
  `v_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α * ψ x`.

## Main results

* `PaperLib.ConicalNonlocal.HasBoundedC2OnHalfSpace` API (`.contDiffOn`, `.exists_bound`,
  `.congr_of_eqOn`, `.zero`, `.const`, `.neg`, `.smul`, `.add`, `.sub`, `.of_contDiff`,
  `hasBoundedC2OnHalfSpace_indicator_add_of_mem_halfSpace`,
  `hasBoundedC2OnHalfSpace_indicator_shift`, `exists_hasBoundedC2OnHalfSpace`,
  `exists_contDiffOn_not_hasBoundedC2OnHalfSpace`).
* `PaperLib.ConicalNonlocal.singularBoundaryCutoff` API (`_def`, `_zero`, `_zero_exp`,
  `_zero_normal`, `_of_mem_halfSpace`, `_of_notMem_halfSpace`,
  `hasCompactSupport_singularBoundaryCutoff`, `continuous_singularBoundaryCutoff`,
  `contDiffOn_singularBoundaryCutoff`, `memGrowthLs_singularBoundaryCutoff`).
* Analytic and half-space measure helpers: `rpow_add_le_two_rpow`,
  `exists_bound_rpow_half_neighborhood`, `abs_second_diff_le_of_contDiffOn`,
  `pos_one_add_norm_rpow`, `ae_ne_zero`, `integrableOn_inner_rpow_halfSpace_inter_ball`,
  `integrableOn_norm_rpow_compl_ball`, `integral_norm_rpow_compl_ball`,
  `integral_norm_rpow_closedBall_sdiff_ball`, `integral_symm_second_diff_of_hasCompactSupport`,
  `aestronglyMeasurable_prod_mul_conicalOpIntegrand`.

## References

* C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Lecture Notes of the Unione
  Matematica Italiana **20**, Springer, Cham, 2016, `doi:10.1007/978-3-319-28739-3`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series **30**, Princeton University Press, 1971, `doi:10.1515/9781400883882`.
* X. Ros-Oton and J. Serra, *The Dirichlet problem for the fractional Laplacian: Regularity up
  to the boundary*, J. Math. Pures Appl. **101** (2014), 275–302,
  `doi:10.1016/j.matpur.2013.06.003`.
* X. Ros-Oton and J. Serra, *Regularity theory for general stable operators*, J. Differential
  Equations **260** (2016), 8675–8715, `doi:10.1016/j.jde.2016.02.033`.
* K. Bogdan, K. Burdzy, and Z.-Q. Chen, *Censored stable processes*, Probab. Theory Related
  Fields **127** (2003), 89–152, `doi:10.1007/s00440-003-0275-1`.

## Tags

nonlocal operator, conical kernel, half-space, singular boundary cutoff, C2 boundary regularity
-/

public section

noncomputable section

open ConicalNonlocal

namespace PaperLib.ConicalNonlocal

open PaperLib.EuclideanGeometry Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Pointwise Real Topology

/-! ### 1. Boundary `C²`-Boundedness on `halfSpace η` -/

section BoundedC2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `u : E → ℝ` has bounded `C²` regularity up to the boundary of `halfSpace η` if
`u` is `C²` on `halfSpace η` and `|u x|`, `‖fderiv ℝ u x‖`, and `‖iteratedFDeriv ℝ 2 u x‖` are
uniformly bounded on `K ∩ halfSpace η` for every compact `K ⊆ closure (halfSpace η)`. -/
def HasBoundedC2OnHalfSpace (η : E) (u : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (halfSpace η) ∧
    ∀ K : Set E, IsCompact K → K ⊆ closure (halfSpace η) →
      ∃ M ≥ (0 : ℝ), ∀ x ∈ K ∩ halfSpace η,
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M

/-- Definitional expansion of `HasBoundedC2OnHalfSpace`. -/
theorem hasBoundedC2OnHalfSpace_def (η : E) (u : E → ℝ) :
    HasBoundedC2OnHalfSpace η u =
      (ContDiffOn ℝ 2 u (halfSpace η) ∧
        ∀ K : Set E, IsCompact K → K ⊆ closure (halfSpace η) →
          ∃ M ≥ (0 : ℝ), ∀ x ∈ K ∩ halfSpace η,
            |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M) := by
  rfl

/-- Membership characterization of `HasBoundedC2OnHalfSpace`. -/
@[grind =]
theorem hasBoundedC2OnHalfSpace_iff (η : E) (u : E → ℝ) :
    HasBoundedC2OnHalfSpace η u ↔
      ContDiffOn ℝ 2 u (halfSpace η) ∧
        ∀ K : Set E, IsCompact K → K ⊆ closure (halfSpace η) →
          ∃ M ≥ (0 : ℝ), ∀ x ∈ K ∩ halfSpace η,
            |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M :=
  Iff.rfl

/-- Underlying `ContDiffOn ℝ 2` regularity on `halfSpace η`. -/
theorem HasBoundedC2OnHalfSpace.contDiffOn {η : E} {u : E → ℝ} (hu : HasBoundedC2OnHalfSpace η u) :
    ContDiffOn ℝ 2 u (halfSpace η) := hu.1

/-- Uniform `C²` bound on `K ∩ halfSpace η` for any compact `K ⊆ closure (halfSpace η)`. -/
theorem HasBoundedC2OnHalfSpace.exists_bound {η : E} {u : E → ℝ} (hu : HasBoundedC2OnHalfSpace η u)
    {K : Set E} (hK : IsCompact K) (hK_sub : K ⊆ closure (halfSpace η)) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ K ∩ halfSpace η,
      |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M := hu.2 K hK hK_sub

/-- Congruence of `HasBoundedC2OnHalfSpace` under equality on the open set `halfSpace η`. -/
theorem HasBoundedC2OnHalfSpace.congr_of_eqOn {η : E} {u v : E → ℝ}
    (huv : Set.EqOn u v (halfSpace η)) :
    HasBoundedC2OnHalfSpace η u ↔ HasBoundedC2OnHalfSpace η v := by
  have heq : ∀ x ∈ halfSpace η, u x = v x ∧ fderiv ℝ u x = fderiv ℝ v x ∧
      iteratedFDeriv ℝ 2 u x = iteratedFDeriv ℝ 2 v x := fun x hx ↦ by
    have hnhds : u =ᶠ[𝓝 x] v :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨halfSpace η, (isOpen_halfSpace η).mem_nhds hx, huv⟩
    exact ⟨huv hx, hnhds.fderiv_eq, (hnhds.iteratedFDeriv ℝ 2).eq_of_nhds⟩
  rw [hasBoundedC2OnHalfSpace_iff, hasBoundedC2OnHalfSpace_iff]
  refine and_congr ⟨fun hu ↦ hu.congr fun x hx ↦ (huv hx).symm, fun hv ↦ hv.congr huv⟩
    (forall₃_congr fun K _ _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
      forall₂_congr fun x hx ↦ ?_)
  obtain ⟨h0, h1, h2⟩ := heq x hx.2; rw [h0, h1, h2]

/-- Any constant function satisfies `HasBoundedC2OnHalfSpace`. -/
theorem HasBoundedC2OnHalfSpace.const (η : E) (c : ℝ) :
    HasBoundedC2OnHalfSpace η (fun _ : E ↦ c) :=
  ⟨contDiffOn_const, fun _ _ _ ↦ ⟨|c|, abs_nonneg c, fun _ _ ↦ by
    simp [iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]⟩⟩

/-- The zero function satisfies `HasBoundedC2OnHalfSpace`. -/
theorem HasBoundedC2OnHalfSpace.zero (η : E) : HasBoundedC2OnHalfSpace η (0 : E → ℝ) :=
  HasBoundedC2OnHalfSpace.const η 0

/-- Closure of `HasBoundedC2OnHalfSpace` under scalar multiplication. -/
theorem HasBoundedC2OnHalfSpace.smul {η : E} (c : ℝ) {u : E → ℝ}
    (hu : HasBoundedC2OnHalfSpace η u) : HasBoundedC2OnHalfSpace η (c • u) := by
  refine ⟨hu.contDiffOn.const_smul c, fun K hK hK_sub ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := hu.exists_bound hK hK_sub
  refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM0, fun x hx ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hM x hx
  have hux := hu.contDiffOn.contDiffAt ((isOpen_halfSpace η).mem_nhds hx.2)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul,
    fderiv_const_smul (hux.differentiableAt (by norm_num)) c, norm_smul, Real.norm_eq_abs,
    iteratedFDeriv_const_smul_apply hux, norm_smul, Real.norm_eq_abs]
  exact ⟨mul_le_mul_of_nonneg_left h0 (abs_nonneg c),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg c), mul_le_mul_of_nonneg_left h2 (abs_nonneg c)⟩

/-- Closure of `HasBoundedC2OnHalfSpace` under pointwise negation. -/
theorem HasBoundedC2OnHalfSpace.neg {η : E} {u : E → ℝ} (hu : HasBoundedC2OnHalfSpace η u) :
    HasBoundedC2OnHalfSpace η (-u) := by simpa [neg_one_smul] using hu.smul (-1)

/-- Closure of `HasBoundedC2OnHalfSpace` under pointwise addition. -/
theorem HasBoundedC2OnHalfSpace.add {η : E} {u v : E → ℝ}
    (hu : HasBoundedC2OnHalfSpace η u) (hv : HasBoundedC2OnHalfSpace η v) :
    HasBoundedC2OnHalfSpace η (u + v) := by
  refine ⟨hu.contDiffOn.add hv.contDiffOn, fun K hK hK_sub ↦ ?_⟩
  obtain ⟨M₁, hM₁0, hM₁⟩ := hu.exists_bound hK hK_sub
  obtain ⟨M₂, hM₂0, hM₂⟩ := hv.exists_bound hK hK_sub
  refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun x hx ↦ ?_⟩
  obtain ⟨hu0, hu1, hu2⟩ := hM₁ x hx; obtain ⟨hv0, hv1, hv2⟩ := hM₂ x hx
  have hux := hu.contDiffOn.contDiffAt ((isOpen_halfSpace η).mem_nhds hx.2)
  have hvx := hv.contDiffOn.contDiffAt ((isOpen_halfSpace η).mem_nhds hx.2)
  refine ⟨(abs_add_le (u x) (v x)).trans (add_le_add hu0 hv0), ?_, ?_⟩
  · rw [fderiv_add (hux.differentiableAt (by norm_num)) (hvx.differentiableAt (by norm_num))]
    exact (norm_add_le _ _).trans (add_le_add hu1 hv1)
  · rw [iteratedFDeriv_add_apply hux hvx]; exact (norm_add_le _ _).trans (add_le_add hu2 hv2)

/-- Closure of `HasBoundedC2OnHalfSpace` under pointwise subtraction. -/
theorem HasBoundedC2OnHalfSpace.sub {η : E} {u v : E → ℝ}
    (hu : HasBoundedC2OnHalfSpace η u) (hv : HasBoundedC2OnHalfSpace η v) :
    HasBoundedC2OnHalfSpace η (u - v) := sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Any globally `C²` function satisfies `HasBoundedC2OnHalfSpace` on every half-space. -/
theorem HasBoundedC2OnHalfSpace.of_contDiff {η : E} {u : E → ℝ} (hu : ContDiff ℝ 2 u) :
    HasBoundedC2OnHalfSpace η u := by
  refine ⟨hu.contDiffOn, fun K hK _ ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hu.continuous.continuousOn.abs
  obtain ⟨M₁, hM₁⟩ := hK.bddAbove_image (hu.continuous_fderiv (by norm_num)).norm.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.bddAbove_image (hu.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  refine ⟨max (max M₀ M₁) (max M₂ 0), (le_max_right M₂ 0).trans (le_max_right _ _), fun x hx ↦
    ⟨(hM₀ (mem_image_of_mem _ hx.1)).trans ((le_max_left M₀ M₁).trans (le_max_left _ _)),
      (hM₁ (mem_image_of_mem _ hx.1)).trans ((le_max_right M₀ M₁).trans (le_max_left _ _)),
      (hM₂ (mem_image_of_mem _ hx.1)).trans ((le_max_left M₂ 0).trans (le_max_right _ _))⟩⟩

/-- Shifting a function `u ∈ C²(halfSpace η)` inward by any `y ∈ halfSpace η` and truncating to
zero outside `halfSpace η` produces a function satisfying `HasBoundedC2OnHalfSpace η`. -/
theorem hasBoundedC2OnHalfSpace_indicator_add_of_mem_halfSpace {η y : E}
    (hy : y ∈ halfSpace η) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (halfSpace η)) :
    HasBoundedC2OnHalfSpace η ((halfSpace η).indicator (fun x : E ↦ u (x + y))) := by
  have hη : η ≠ 0 := by intro h0; rw [h0, halfSpace_zero] at hy; exact hy
  have hshift : ContDiffOn ℝ 2 (fun x : E ↦ u (x + y)) (halfSpace η) :=
    hu.comp (contDiffOn_id.add contDiffOn_const)
      fun x hx ↦ add_mem_halfSpace hx (mem_halfSpace_iff.mp hy).le
  refine (HasBoundedC2OnHalfSpace.congr_of_eqOn
    (fun x hx ↦ indicator_of_mem hx (fun z ↦ u (z + y)))).mpr ⟨hshift, fun K hK hK_sub ↦ ?_⟩
  let K' : Set E := (fun x : E ↦ x + y) '' K
  have hK' : IsCompact K' := hK.image (continuous_id.add continuous_const)
  have hK'_sub : K' ⊆ halfSpace η := by
    rintro _ ⟨x, hxK, rfl⟩
    have hx := hK_sub hxK; rw [closure_halfSpace_eq hη, Set.mem_ofPred_eq] at hx
    rw [mem_halfSpace_iff, inner_add_left]; linarith [mem_halfSpace_iff.mp hy]
  obtain ⟨M₀, hM₀⟩ := hK'.bddAbove_image (hu.continuousOn.mono hK'_sub).abs
  obtain ⟨M₁, hM₁⟩ := hK'.bddAbove_image
    ((hu.continuousOn_fderiv_of_isOpen (isOpen_halfSpace η) (by norm_num)).norm.mono hK'_sub)
  obtain ⟨M₂, hM₂⟩ := hK'.bddAbove_image
    ((ContinuousOn.continuousOn_iteratedFDeriv hu (isOpen_halfSpace η) le_rfl).norm.mono hK'_sub)
  refine ⟨max (max M₀ M₁) (max M₂ 0), (le_max_right M₂ 0).trans (le_max_right _ _), fun x hx ↦ ?_⟩
  have hxy : x + y ∈ K' := mem_image_of_mem _ hx.1
  have hfd1 : ‖fderiv ℝ (fun z : E ↦ u (z + y)) x‖ = ‖fderiv ℝ u (x + y)‖ := by
    rw [← norm_iteratedFDeriv_one, iteratedFDeriv_comp_add_right, norm_iteratedFDeriv_one]
  rw [hfd1, iteratedFDeriv_comp_add_right 2 y x]
  exact ⟨(hM₀ (mem_image_of_mem _ hxy)).trans ((le_max_left M₀ M₁).trans (le_max_left _ _)),
    (hM₁ (mem_image_of_mem _ hxy)).trans ((le_max_right M₀ M₁).trans (le_max_left _ _)),
    (hM₂ (mem_image_of_mem _ hxy)).trans ((le_max_left M₂ 0).trans (le_max_right _ _))⟩

/-- Shifted-and-truncated half-space `C²` bridge: for `η ≠ 0`, if `u` is `C²` on `halfSpace η`,
then `x ↦ (halfSpace η).indicator (fun z ↦ u (z + η)) x` satisfies `HasBoundedC2OnHalfSpace η`. -/
theorem hasBoundedC2OnHalfSpace_indicator_shift {η : E} (hη : η ≠ 0) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace η)) :
    HasBoundedC2OnHalfSpace η ((halfSpace η).indicator (fun x : E ↦ u (x + η))) :=
  hasBoundedC2OnHalfSpace_indicator_add_of_mem_halfSpace (self_mem_halfSpace hη) hu

private lemma exists_unit_vector [Nontrivial E] : ∃ η : E, ‖η‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- Positive witness for `HasBoundedC2OnHalfSpace` on any nontrivial inner product space `E`: there
exists a unit normal `η` and a nonzero function `u` vanishing outside `halfSpace η` that satisfies
`HasBoundedC2OnHalfSpace η u`. -/
theorem exists_hasBoundedC2OnHalfSpace [Nontrivial E] :
    ∃ η : E, ∃ u : E → ℝ, ‖η‖ = 1 ∧ (∀ x ∉ halfSpace η, u x = 0) ∧
      (∃ x : E, u x ≠ 0) ∧ HasBoundedC2OnHalfSpace η u := by
  obtain ⟨η, hη_norm⟩ := exists_unit_vector (E := E)
  have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη_norm]; norm_num)
  refine ⟨η, (halfSpace η).indicator (fun _ ↦ 1), hη_norm, fun _ hx ↦ indicator_of_notMem hx _,
    ⟨η, by simp [self_mem_halfSpace hη_ne]⟩, (HasBoundedC2OnHalfSpace.congr_of_eqOn
      (fun _ hx ↦ indicator_of_mem hx _)).mpr (HasBoundedC2OnHalfSpace.const η 1)⟩

/-- Negative separation witness on any nontrivial inner product space `E`: there exist a unit
normal `η` and a function `u` that is `C²` on `halfSpace η` yet fails `HasBoundedC2OnHalfSpace η`.
-/
theorem exists_contDiffOn_not_hasBoundedC2OnHalfSpace [Nontrivial E] :
    ∃ η : E, ∃ u : E → ℝ, ‖η‖ = 1 ∧ ContDiffOn ℝ 2 u (halfSpace η) ∧
      ¬ HasBoundedC2OnHalfSpace η u := by
  obtain ⟨η, hη_norm⟩ := exists_unit_vector (E := E)
  let u : E → ℝ := fun x : E ↦ (⟪x, η⟫_ℝ)⁻¹
  have hc2 : ContDiffOn ℝ 2 u (halfSpace η) := by
    have hlin : ContDiff ℝ 2 (fun x : E ↦ ⟪x, η⟫_ℝ) := by
      convert (innerSL ℝ η : E →L[ℝ] ℝ).contDiff using 1; ext x; exact (real_inner_comm x η).symm
    exact hlin.contDiffOn.inv fun x hx ↦ (mem_halfSpace_iff.mp hx).ne'
  refine ⟨η, u, hη_norm, hc2, fun hbd ↦ ?_⟩
  let K : Set E := (fun t : ℝ ↦ t • η) '' Set.Icc (0 : ℝ) 1
  have hK_sub : K ⊆ closure (halfSpace η) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [closure_halfSpace_eq (norm_ne_zero_iff.mp (by rw [hη_norm]; norm_num)), Set.mem_ofPred_eq,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hη_norm, one_pow, mul_one]; exact ht.1
  obtain ⟨M, hM0, hM⟩ := hbd.exists_bound
    (isCompact_Icc.image (continuous_id.smul continuous_const)) hK_sub
  let t : ℝ := (M + 2)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have hx_hs : t • η ∈ halfSpace η := by
    rw [mem_halfSpace_iff, real_inner_smul_left, real_inner_self_eq_norm_sq, hη_norm, one_pow,
      mul_one]; exact ht_pos
  have hux : |u (t • η)| ≤ M := (hM _ ⟨⟨t, ⟨ht_pos.le, inv_le_one_of_one_le₀ (by linarith)⟩, rfl⟩,
    hx_hs⟩).1
  have hval : |u (t • η)| = M + 2 := by
    dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hη_norm, one_pow,
      mul_one, inv_inv, abs_of_pos (by linarith)]
  linarith

end BoundedC2

/-! ### 2. Singular Boundary-Power Cutoffs `v_{η, α}(x) = ⟪x, η⟫_+^α ψ(x)` -/

section SingularCutoff

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Singular boundary-power cutoff `v_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α * ψ x`. -/
def singularBoundaryCutoff (η : E) (α : ℝ) (ψ : E → ℝ) (x : E) : ℝ :=
  (max ⟪x, η⟫_ℝ 0) ^ α * ψ x

/-- Definitional formula for `singularBoundaryCutoff`. -/
theorem singularBoundaryCutoff_def (η : E) (α : ℝ) (ψ : E → ℝ) (x : E) :
    singularBoundaryCutoff η α ψ x = (max ⟪x, η⟫_ℝ 0) ^ α * ψ x := by rfl

@[simp]
theorem singularBoundaryCutoff_zero (η : E) (α : ℝ) (x : E) :
    singularBoundaryCutoff η α (0 : E → ℝ) x = 0 := by simp [singularBoundaryCutoff_def]

@[simp]
theorem singularBoundaryCutoff_zero_exp (η : E) (ψ : E → ℝ) (x : E) :
    singularBoundaryCutoff η 0 ψ x = ψ x := by simp [singularBoundaryCutoff_def]

theorem singularBoundaryCutoff_zero_normal {α : ℝ} (hα : 0 < α) (ψ : E → ℝ) (x : E) :
    singularBoundaryCutoff (0 : E) α ψ x = 0 := by
  simp [singularBoundaryCutoff_def, Real.zero_rpow hα.ne']

@[simp]
theorem singularBoundaryCutoff_of_mem_halfSpace {η : E} (α : ℝ) (ψ : E → ℝ) {x : E}
    (hx : x ∈ halfSpace η) : singularBoundaryCutoff η α ψ x = ⟪x, η⟫_ℝ ^ α * ψ x := by
  rw [singularBoundaryCutoff_def, max_eq_left (mem_halfSpace_iff.mp hx).le]

@[simp]
theorem singularBoundaryCutoff_of_notMem_halfSpace {η : E} {α : ℝ} (hα : 0 < α) (ψ : E → ℝ)
    {x : E} (hx : x ∉ halfSpace η) : singularBoundaryCutoff η α ψ x = 0 := by
  rw [mem_halfSpace_iff, not_lt] at hx
  rw [singularBoundaryCutoff_def, max_eq_right hx, Real.zero_rpow hα.ne', zero_mul]

/-- Multiplication by `(max ⟪x, η⟫_ℝ 0) ^ α` preserves compact support. -/
theorem hasCompactSupport_singularBoundaryCutoff {η : E} {α : ℝ} {ψ : E → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (singularBoundaryCutoff η α ψ) := hψ.mul_left

/-- Continuity of `singularBoundaryCutoff η α ψ` for `0 ≤ α` and continuous `ψ`. -/
theorem continuous_singularBoundaryCutoff {η : E} {α : ℝ} (hα : 0 ≤ α) {ψ : E → ℝ}
    (hψ : Continuous ψ) : Continuous (singularBoundaryCutoff η α ψ) :=
  (((continuous_id.inner continuous_const).max continuous_const).rpow_const
    fun _ ↦ Or.inr hα).mul hψ

/-- Smoothness (`ContDiffOn ℝ n`) of `singularBoundaryCutoff η α ψ` on `halfSpace η`. -/
theorem contDiffOn_singularBoundaryCutoff {η : E} {α : ℝ} {n : WithTop ℕ∞} {ψ : E → ℝ}
    (hψ : ContDiffOn ℝ n ψ (halfSpace η)) :
    ContDiffOn ℝ n (singularBoundaryCutoff η α ψ) (halfSpace η) := by
  have hlin : ContDiff ℝ n (fun x : E ↦ ⟪x, η⟫_ℝ) := by
    convert (innerSL ℝ η : E →L[ℝ] ℝ).contDiff using 1; ext x; exact (real_inner_comm x η).symm
  exact ((ContDiffOn.rpow_const_of_ne hlin.contDiffOn
    fun x hx ↦ (mem_halfSpace_iff.mp hx).ne').mul hψ).congr
    fun x hx ↦ singularBoundaryCutoff_of_mem_halfSpace α ψ hx

end Basic

section Growth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every continuous compactly supported singular boundary-power cutoff (`0 ≤ α`, `0 < s`) belongs
to the exterior growth space `ℒ_s(E)` (`MemGrowthLs s`). -/
theorem memGrowthLs_singularBoundaryCutoff {η : E} {s α : ℝ} (hs : 0 < s) (hα : 0 ≤ α)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hcpt : HasCompactSupport ψ) :
    MemGrowthLs s (singularBoundaryCutoff η α ψ) := by
  have hcont := continuous_singularBoundaryCutoff (η := η) hα hψ
  obtain ⟨C, hC⟩ := (hasCompactSupport_singularBoundaryCutoff (η := η) (α := α)
    hcpt).exists_bound_of_continuous hcont
  exact MemGrowthLs.of_bounded hs hcont.aestronglyMeasurable
    fun x ↦ by simpa [Real.norm_eq_abs] using hC x

end Growth

end SingularCutoff

/-! ### 3. Analytic, Orthogonal-Splitting, and Measure Helpers -/

section Helpers

/-- Subadditivity power bound `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)` for `a, b, p ≥ 0`. -/
theorem rpow_add_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
        · rw [max_eq_left hab]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

/-- Taylor bounds on `[-1/2, 1/2]` for `(1 + t)^α + (1 - t)^α - 2` and `(1 + t)^α - 1`. -/
theorem exists_bound_rpow_half_neighborhood (α : ℝ) :
    (∃ M ≥ (0 : ℝ), ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |(1 + t) ^ α + (1 - t) ^ α - 2| ≤ M * t ^ 2) ∧
    (∃ L ≥ (0 : ℝ), ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |(1 + t) ^ α - 1| ≤ L * |t|) := by
  have hd_add : ∀ q t : ℝ, -1 / 2 ≤ t →
      HasDerivAt (fun x ↦ (1 + x) ^ q) (q * (1 + t) ^ (q - 1)) t := fun q t ht ↦ by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (p := q) (x := 1 + t) (Or.inl (by linarith))).comp t
        ((hasDerivAt_id t).const_add 1)
  have hd_sub : ∀ q t : ℝ, t ≤ 1 / 2 →
      HasDerivAt (fun x ↦ (1 - x) ^ q) (-(q * (1 - t) ^ (q - 1))) t := fun q t ht ↦ by
    simpa [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_rpow_const (p := q) (x := 1 - t) (Or.inl (by linarith))).comp t
        ((hasDerivAt_id t).const_sub 1)
  have hc1 : ContinuousOn (fun t : ℝ ↦ α * (1 + t) ^ (α - 1)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  let L : ℝ := max L₀ 0
  have hL_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |(1 + t) ^ α - 1| ≤ L * |t| := fun t ht ↦ by
    simpa [Real.norm_eq_abs, sub_zero] using
      (convex_Icc (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ↦ (hd_add α x hx.1).hasDerivWithinAt)
        (fun x hx ↦ (hL₀ x hx).trans (le_max_left L₀ 0))
        (x := (0 : ℝ)) ⟨by norm_num, by norm_num⟩ ht
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ α + (1 - t) ^ α - 2
  let f' : ℝ → ℝ := fun t ↦ α * (1 + t) ^ (α - 1) - α * (1 - t) ^ (α - 1)
  let f'' : ℝ → ℝ := fun t ↦ α * (α - 1) * (1 + t) ^ (α - 2) + α * (α - 1) * (1 - t) ^ (α - 2)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (f' t) t := fun t ht ↦ by
    simpa [f, f', sub_eq_add_neg] using
      ((hd_add α t (by linarith [ht.1])).add (hd_sub α t ht.2)).sub_const 2
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have h := ((hd_add (α - 1) t (by linarith [ht.1])).const_mul α).sub
      ((hd_sub (α - 1) t ht.2).const_mul α)
    rwa [show α * ((α - 1) * (1 + t) ^ (α - 1 - 1)) -
        α * -((α - 1) * (1 - t) ^ (α - 1 - 1)) = f'' t by
      dsimp [f'']; rw [show α - 1 - 1 = α - 2 by ring]; ring] at h
  have hc2 : ContinuousOn f'' (Set.Icc (0 : ℝ) (1 / 2)) :=
    (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))).add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (by dsimp; linarith [ht.2])))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hf'_bd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ‖f' t‖ ≤ M * t := fun t ht ↦ by
    simpa [show f' 0 = 0 by simp [f'], Real.norm_eq_abs, abs_of_nonneg ht.1] using
      (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hf' x hx).hasDerivWithinAt) (fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0))
        ⟨le_rfl, by norm_num⟩ ht
  have hM_pos : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), |f u| ≤ M * u ^ 2 := fun u hu ↦ by
    have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) (1 / 2) := Set.Icc_subset_Icc_right hu.2
    simpa [f, show f 0 = 0 by simp [f]; ring, Real.norm_eq_abs, abs_of_nonneg hu.1,
      show M * u * u = M * u ^ 2 by ring] using
      (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hf x (hsub hx)).hasDerivWithinAt)
        (fun x hx ↦ (hf'_bd x (hsub hx)).trans (mul_le_mul_of_nonneg_left hx.2 hM_nn))
        ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
  refine ⟨⟨M, hM_nn, fun t ht ↦ ?_⟩, L, le_max_right _ _, hL_bd⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · exact hM_pos t ⟨ht0, ht.2⟩
  · simpa [f, sub_eq_add_neg, add_comm] using hM_pos (-t) ⟨by linarith, by linarith [ht.1]⟩

/-- Second-difference estimate on closed balls for `ContDiffOn ℝ 2 u U`. -/
theorem abs_second_diff_le_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x z : E} {M : ℝ} (hball : closedBall x ‖z‖ ⊆ U)
    (hbdd : ∀ y ∈ closedBall x ‖z‖, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) :
    |u (x + z) + u (x - z) - 2 * u x| ≤ 2 * M * ‖z‖ ^ 2 := by
  have hu_d : ∀ y ∈ U, DifferentiableAt ℝ u y :=
    fun y hy ↦ (hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hy)
  have hfd_d : ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ u) y := fun y hy ↦
    ((hu.fderiv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hy)
  have hbdd' : ∀ y ∈ closedBall x ‖z‖, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := fun y hy ↦ by
    have hn : ‖iteratedFDeriv ℝ 1 (fderiv ℝ u) y‖ = ‖iteratedFDeriv ℝ 2 u y‖ :=
      norm_iteratedFDeriv_fderiv
    rw [norm_iteratedFDeriv_one] at hn; exact hn ▸ hbdd y hy
  let g : ℝ → ℝ := fun t ↦ u (x + t • z) + u (x - t • z) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • z) - fderiv ℝ u (x - t • z)) z
  have hmp : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ closedBall x ‖z‖ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg z) ht.2
  have hmn : ∀ t ∈ Icc (0 : ℝ) 1, x - t • z ∈ closedBall x ‖z‖ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg z) ht.2
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hl1 : HasDerivAt (fun τ : ℝ ↦ x + τ • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x
    have hl2 : HasDerivAt (fun τ : ℝ ↦ x - τ • z) (-z) t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_sub x
    have hf1 := (hu_d _ (hball (hmp t ht))).hasFDerivAt.comp_hasDerivAt t hl1
    have hf2 := (hu_d _ (hball (hmn t ht))).hasFDerivAt.comp_hasDerivAt t hl2
    rw [map_neg] at hf2
    exact ((by simp [g', sub_eq_add_neg] :
        fderiv ℝ u (x + t • z) z + -fderiv ℝ u (x - t • z) z = g' t) ▸
      (hf1.add hf2).sub_const (2 * u x)).hasDerivWithinAt
  have hM_nn : 0 ≤ M :=
    le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ u) x))
      (hbdd' x (mem_closedBall_self (norm_nonneg z)))
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖z‖ ^ 2 := fun t ht ↦ by
    have hmv := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hfd_d y (hball hy)) hbdd' (hmn t ht) (hmp t ht)
    have hdist : ‖(x + t • z) - (x - t • z)‖ ≤ 2 * ‖z‖ := by
      rw [show (x + t • z) - (x - t • z) = (2 * t) • z by module, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1])]; nlinarith [ht.2, norm_nonneg z]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • z) - fderiv ℝ u (x - t • z)‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
      _ ≤ (M * (2 * ‖z‖)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (hmv.trans (mul_le_mul_of_nonneg_left hdist hM_nn))
            (norm_nonneg z)
      _ = 2 * M * ‖z‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [show g 1 = u (x + z) + u (x - z) - 2 * u x by simp [g],
    show g 0 = 0 by simp [g]; ring, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

/-- Positivity of `1 + ‖x‖ ^ r`. -/
theorem pos_one_add_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (r : ℝ) :
    0 < 1 + ‖x‖ ^ r :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) r))

section MeasureAndSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue-almost every point in a nontrivial finite-dimensional normed space is nonzero. -/
theorem ae_ne_zero [Nontrivial E] : ∀ᵐ z : E ∂volume, z ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : E))

/-- Orthogonal decomposition `ℝ × (ℝ ∙ η)ᗮ ≃ᵐ E` sending `(t, y') ↦ t • η + y'.1`. -/
private def halfSpaceEquiv (η : E) (hη : ‖η‖ = 1) :
    ℝ × ↥(ℝ ∙ η)ᗮ ≃ᵐ E :=
  (MeasurableEquiv.toLp 2 (ℝ × ↥(ℝ ∙ η)ᗮ)).trans
    (((LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton η hη)
      (LinearIsometryEquiv.refl ℝ ↥(ℝ ∙ η)ᗮ)).trans
      (Submodule.orthogonalDecomposition (ℝ ∙ η)).symm).toMeasurableEquiv)

private lemma halfSpaceEquiv_apply (η : E) (hη : ‖η‖ = 1) (p : ℝ × ↥(ℝ ∙ η)ᗮ) :
    halfSpaceEquiv η hη p = p.1 • η + p.2.1 := by
  simp [halfSpaceEquiv, LinearIsometryEquiv.withLpProdCongr]

private lemma measurePreserving_halfSpaceEquiv (η : E) (hη : ‖η‖ = 1) :
    MeasurePreserving (halfSpaceEquiv η hη) volume volume := by
  change MeasurePreserving (((((LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton η hη)
      (LinearIsometryEquiv.refl ℝ ↥(ℝ ∙ η)ᗮ)).trans
      (Submodule.orthogonalDecomposition (ℝ ∙ η)).symm) :
        WithLp 2 (ℝ × ↥(ℝ ∙ η)ᗮ) ≃ₗᵢ[ℝ] E)) ∘ WithLp.toLp 2) volume volume
  exact (LinearIsometryEquiv.measurePreserving _).comp
    (WithLp.volume_preserving_toLp ℝ ↥(ℝ ∙ η)ᗮ)

private lemma inner_halfSpaceEquiv (η : E) (hη : ‖η‖ = 1) (p : ℝ × ↥(ℝ ∙ η)ᗮ) :
    ⟪halfSpaceEquiv η hη p, η⟫_ℝ = p.1 := by
  have horth : ⟪p.2.1, η⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2.2)
  rw [halfSpaceEquiv_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hη, one_pow, mul_one, horth, add_zero]

private lemma norm_sq_halfSpaceEquiv (η : E) (hη : ‖η‖ = 1) (p : ℝ × ↥(ℝ ∙ η)ᗮ) :
    ‖halfSpaceEquiv η hη p‖ ^ 2 = p.1 ^ 2 + ‖p.2.1‖ ^ 2 := by
  have horth : ⟪p.1 • η, p.2.1⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp p.2.2, mul_zero]
  rw [halfSpaceEquiv_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hη, mul_one, sq_abs,
    horth, mul_zero, add_zero]

/-- Integrability of `⟪x, η⟫_ℝ ^ β` on `halfSpace η ∩ ball 0 R` for `β > -1`. -/
theorem integrableOn_inner_rpow_halfSpace_inter_ball {η : E} (hη : ‖η‖ = 1)
    {β R : ℝ} (hβ : -1 < β) (hR : 0 < R) :
    IntegrableOn (fun x : E ↦ ⟪x, η⟫_ℝ ^ β) (halfSpace η ∩ ball (0 : E) R) volume := by
  let Φ := halfSpaceEquiv η hη
  have hS : MeasurableSet (halfSpace η ∩ ball (0 : E) R) :=
    (isOpen_halfSpace η).measurableSet.inter isOpen_ball.measurableSet
  rw [← (measurePreserving_halfSpaceEquiv η hη).integrableOn_comp_preimage Φ.measurableEmbedding]
  have hpre : Φ ⁻¹' (halfSpace η ∩ ball (0 : E) R) ⊆
      Ioo (0 : ℝ) R ×ˢ closedBall (0 : ↥(ℝ ∙ η)ᗮ) R := fun p ⟨hp1, hp2⟩ ↦ by
    have hp_norm : ‖Φ p‖ < R := mem_ball_zero_iff.mp hp2
    have hp_pos : 0 < p.1 := by have := mem_halfSpace_iff.mp hp1; rwa [inner_halfSpaceEquiv] at this
    have hsq := norm_sq_halfSpaceEquiv η hη p
    have hlt2 : ‖Φ p‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (Φ p)]) hp_norm
    have hp1_sq : p.1 ^ 2 < R ^ 2 := by nlinarith [hsq, hlt2, sq_nonneg (‖p.2.1‖ : ℝ)]
    have hp1_lt : p.1 < R := by nlinarith [hp1_sq, hp_pos, hR]
    have hp2_sq : ‖p.2.1‖ ^ 2 ≤ R ^ 2 := by nlinarith [hsq, hlt2, sq_nonneg p.1]
    exact ⟨⟨hp_pos, hp1_lt⟩, mem_closedBall_zero_iff.mpr
      (by change ‖p.2.1‖ ≤ R; nlinarith [hp2_sq, norm_nonneg p.2.1, hR])⟩
  have hf1 : IntegrableOn (fun t : ℝ ↦ t ^ β) (Ioo (0 : ℝ) R) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr hβ
  have hf2 : IntegrableOn (fun _ : ↥(ℝ ∙ η)ᗮ ↦ (1 : ℝ)) (closedBall (0 : ↥(ℝ ∙ η)ᗮ) R) volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have hprod : IntegrableOn (fun p : ℝ × ↥(ℝ ∙ η)ᗮ ↦ p.1 ^ β)
      (Ioo (0 : ℝ) R ×ˢ closedBall (0 : ↥(ℝ ∙ η)ᗮ) R) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hf1.integrable.mul_prod hf2.integrable
  exact (hprod.mono_set hpre).congr_fun
    (fun p _ ↦ by dsimp only [Function.comp_def]; rw [inner_halfSpaceEquiv])
    (hS.preimage Φ.measurable)

/-- Exterior integrability of `‖z‖ ^ p` outside `ball 0 r` for `p < -finrank ℝ E`. -/
theorem integrableOn_norm_rpow_compl_ball [Nontrivial E] {p r : ℝ}
    (hp : p < -(Module.finrank ℝ E : ℝ)) (hr : 0 < r) :
    IntegrableOn (fun z : E ↦ ‖z‖ ^ p) (ball (0 : E) r)ᶜ volume :=
  ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (half_pos hr)).mpr
    hp).mono_set fun z hz ↦ by
      simp only [mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, not_le] at hz ⊢
      linarith

/-- Scaling identity for `∫ z in (ball 0 r)ᶜ, ‖z‖ ^ p`. -/
theorem integral_norm_rpow_compl_ball {p r : ℝ} (hr : 0 < r) :
    ∫ z in (ball (0 : E) r)ᶜ, ‖z‖ ^ p =
      r ^ ((Module.finrank ℝ E : ℝ) + p) * ∫ w in (ball (0 : E) 1)ᶜ, ‖w‖ ^ p := by
  have himg : r • (ball (0 : E) 1)ᶜ = (ball (0 : E) r)ᶜ := by
    ext z; simp only [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_compl_iff, mem_ball_zero_iff,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_eq_div, div_lt_one hr]
  have hsc := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun z : E ↦ ‖z‖ ^ p) (ball (0 : E) 1)ᶜ hr
  rw [himg, show (fun w : E ↦ ‖r • w‖ ^ p) = fun w : E ↦ r ^ p * ‖w‖ ^ p by
    ext w; rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg w)],
    integral_const_mul, smul_eq_mul] at hsc
  have hmul := congrArg (r ^ (Module.finrank ℝ E) * ·) hsc
  have hr_ne : r ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hr.ne'
  calc ∫ z in (ball (0 : E) r)ᶜ, ‖z‖ ^ p
      = r ^ (Module.finrank ℝ E) *
          ((r ^ (Module.finrank ℝ E))⁻¹ * ∫ z in (ball (0 : E) r)ᶜ, ‖z‖ ^ p) := by
          rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
    _ = r ^ (Module.finrank ℝ E) * (r ^ p * ∫ w in (ball (0 : E) 1)ᶜ, ‖w‖ ^ p) := hmul.symm
    _ = r ^ ((Module.finrank ℝ E : ℝ) + p) * ∫ w in (ball (0 : E) 1)ᶜ, ‖w‖ ^ p := by
          rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]

/-- Annular radial integral formula for `‖w‖ ^ p` over `closedBall 0 B \ ball 0 A`. -/
theorem integral_norm_rpow_closedBall_sdiff_ball [Nontrivial E] {p A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    ∫ w in closedBall (0 : E) B \ ball (0 : E) A, ‖w‖ ^ p =
      (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        ∫ r in A..B, r ^ ((Module.finrank ℝ E : ℝ) - 1 + p) := by
  let f : ℝ → ℝ := (Icc A B).indicator (fun r ↦ r ^ p)
  have hconv : ∫ w in closedBall (0 : E) B \ ball (0 : E) A, ‖w‖ ^ p = ∫ w : E, f ‖w‖ := by
    rw [← integral_indicator (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)]
    congr 1; ext w
    by_cases hw : w ∈ closedBall (0 : E) B \ ball (0 : E) A
    · have hw_icc : ‖w‖ ∈ Icc A B := by
        rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hw
        exact ⟨hw.2, hw.1⟩
      simp [f, hw, hw_icc]
    · have hw_not : ‖w‖ ∉ Icc A B := fun h ↦
        hw ⟨mem_closedBall_zero_iff.mpr h.2, by rw [mem_ball_zero_iff, not_lt]; exact h.1⟩
      simp [f, hw, hw_not]
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have heq : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • f r)
      ((Icc A B).indicator (fun r : ℝ ↦ r ^ ((Module.finrank ℝ E : ℝ) - 1 + p))) (Ioi 0) := by
    intro r hr
    by_cases hr_icc : r ∈ Icc A B
    · simp only [f, indicator_of_mem hr_icc, smul_eq_mul]
      rw [← Real.rpow_natCast r (Module.finrank ℝ E - 1), Nat.cast_sub hd, Nat.cast_one,
        ← Real.rpow_add hr]
    · simp [f, hr_icc]
  rw [hconv, integral_fun_norm_addHaar (volume : Measure E) f,
    setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Ioi_iff hAB |>.mpr hA),
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hAB]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- Symmetric second-difference identity when `φ` is continuous and compactly supported and `u` is
locally integrable. -/
theorem integral_symm_second_diff_of_hasCompactSupport
    {u φ : E → ℝ} (hu : LocallyIntegrable u volume) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (z : E) :
    ∫ x : E, u x * (φ (x + z) + φ (x - z) - 2 * φ x) =
      ∫ x : E, φ x * (u (x + z) + u (x - z) - 2 * u x) := by
  obtain ⟨Mφ₀, hMφ₀⟩ := hφc.exists_bound_of_continuous hφ
  have hφ_u_int : ∀ w : E, Integrable (fun x : E ↦ φ x * u (x + w)) volume := fun w ↦ by
    have hK_w : IsCompact ((fun x : E ↦ x + w) '' tsupport φ) :=
      hφc.image (continuous_id.add continuous_const)
    have hu_tr := ((integrable_indicator_iff hK_w.isClosed.measurableSet).mpr
      (hu.integrableOn_isCompact hK_w)).comp_add_right w
    refine (hu_tr.norm.const_mul (max Mφ₀ 0)).mono' (hφ.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume w)))
      (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem (mem_image_of_mem _ hx), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs (φ x) ▸ hMφ₀ x).trans (le_max_left Mφ₀ 0)) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
      exact mul_nonneg (le_max_right Mφ₀ 0) (norm_nonneg _)
  have hi1 := hφ_u_int z
  have hi2 : Integrable (fun x : E ↦ φ x * u (x - z)) volume := by
    simpa [sub_eq_add_neg] using hφ_u_int (-z)
  have hi3 : Integrable (fun x : E ↦ 2 * (φ x * u x)) volume := by
    simpa [add_zero] using (hφ_u_int 0).const_mul 2
  have hj1 : Integrable (fun x : E ↦ u x * φ (x + z)) volume :=
    (hi2.comp_add_right z).congr (.of_forall fun x ↦ by simp [add_sub_cancel_right, mul_comm])
  have hj2 : Integrable (fun x : E ↦ u x * φ (x - z)) volume :=
    (hi1.comp_sub_right z).congr (.of_forall fun x ↦ by simp [sub_add_cancel, mul_comm])
  have hj3 : Integrable (fun x : E ↦ 2 * (u x * φ x)) volume :=
    hi3.congr (.of_forall fun x ↦ by ring)
  have hi12 : Integrable (fun x : E ↦ φ x * u (x + z) + φ x * u (x - z)) volume := hi1.add hi2
  have hj12 : Integrable (fun x : E ↦ u x * φ (x + z) + u x * φ (x - z)) volume := hj1.add hj2
  rw [show (fun x : E ↦ u x * (φ (x + z) + φ (x - z) - 2 * φ x)) =
      fun x : E ↦ (u x * φ (x + z) + u x * φ (x - z)) - 2 * (u x * φ x) by ext x; ring,
    show (fun x : E ↦ φ x * (u (x + z) + u (x - z) - 2 * u x)) =
      fun x : E ↦ (φ x * u (x + z) + φ x * u (x - z)) - 2 * (φ x * u x) by ext x; ring,
    integral_sub hj12 hj3, integral_add hj1 hj2, integral_sub hi12 hi3, integral_add hi1 hi2,
    show (∫ x : E, φ x * u (x + z)) = ∫ x : E, u x * φ (x - z) by
      rw [← integral_sub_right_eq_self (fun y : E ↦ φ y * u (y + z)) z]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [sub_add_cancel, mul_comm]),
    show (∫ x : E, φ x * u (x - z)) = ∫ x : E, u x * φ (x + z) by
      rw [← integral_add_right_eq_self (fun y : E ↦ φ y * u (y - z)) z]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [add_sub_cancel_right, mul_comm]),
    show (∫ x : E, 2 * (u x * φ x)) = ∫ x : E, 2 * (φ x * u x) from
      integral_congr_ae (.of_forall fun x ↦ by ring)]; ring

/-- Product measurability of `(x, z) ↦ g x * conicalOpIntegrand a s h x z`. -/
theorem aestronglyMeasurable_prod_mul_conicalOpIntegrand
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {g h : E → ℝ}
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun p : E × E ↦ g p.1 * conicalOpIntegrand a s h p.1 p.2)
      (volume.prod volume) := by
  set γ : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hden : AEStronglyMeasurable (fun p : E × E ↦ (‖p.2‖ ^ γ)⁻¹) (volume.prod volume) :=
    ((measurable_norm.comp measurable_snd).pow_const γ).inv.aestronglyMeasurable
  have ha_m : AEStronglyMeasurable (fun p : E × E ↦ a (‖p.2‖⁻¹ • p.2)) (volume.prod volume) :=
    ha.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hg_fst : AEStronglyMeasurable (fun p : E × E ↦ g p.1) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hh_fst : AEStronglyMeasurable (fun p : E × E ↦ h p.1) (volume.prod volume) :=
    hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  exact (hg_fst.mul (((((hh.comp_quasiMeasurePreserving (quasiMeasurePreserving_add _ _)).add
    (hh.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub _ _))).sub
    (hh_fst.const_mul 2)).mul hden).mul ha_m)).congr
    (.of_forall fun p ↦ by dsimp only [γ]; simp [conicalOpIntegrand_def, div_eq_mul_inv])

end MeasureAndSplitting

end Helpers

end PaperLib.ConicalNonlocal
