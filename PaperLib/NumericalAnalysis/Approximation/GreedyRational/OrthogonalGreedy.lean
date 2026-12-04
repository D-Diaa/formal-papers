/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Orthogonal Greedy Algorithm, Two-Norm Refinement, and Rational $L^2$ Dictionary

This module develops the abstract Hilbert-space Orthogonal Greedy Algorithm (OGA), two-norm
best-approximation refinement in normed and continuous function spaces via
`PaperLib.Analysis.Normed.BestApproximation`, and the normalized $L^2([a, b])$ single-pole
rational dictionary for greedy rational approximation. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Approximation.ogaSubspace`, `PaperLib.Approximation.ogaApprox`,
  `PaperLib.Approximation.ogaResidual`, `PaperLib.Approximation.IsOGAGreedyStep`: OGA span,
  orthogonal projection approximant, residual, and greedy selection predicate on arbitrary inner
  product spaces over `RCLike 𝕜`.
* `PaperLib.Approximation.poleRat`, `PaperLib.Approximation.rationalDictWeight`,
  `PaperLib.Approximation.poleContinuousMap`, `PaperLib.Approximation.rationalDictAtom`:
  normalized $L^2([a, b])$ single-pole rational dictionary kernels and atoms.

## Main results

* `PaperLib.Approximation.finiteDimensional_ogaSubspace`,
  `PaperLib.Approximation.hasOrthogonalProjection_ogaSubspace`,
  `PaperLib.Approximation.ogaApprox_eq_chebyshevProj`,
  `PaperLib.Approximation.norm_sq_eq_norm_ogaApprox_sq_add_norm_ogaResidual_sq`,
  `PaperLib.Approximation.norm_ogaResidual_le_norm_sub`,
  `PaperLib.Approximation.norm_ogaResidual_antitone`,
  `PaperLib.Approximation.exists_isOGAGreedyStep_of_isCompact`,
  `PaperLib.Approximation.exists_forall_isOGAGreedyStep_of_isCompact`,
  `PaperLib.Approximation.norm_ogaResidual_succ_sq_le`: completeness-free orthogonal projection API,
  monotonicity, compact greedy selection, and single-step squared-residual decay.
* `PaperLib.Approximation.exists_mem_metricProjSet_ogaSubspace`,
  `PaperLib.Approximation.norm_sub_le_of_mem_metricProjSet_ogaSubspace`,
  `PaperLib.Approximation.norm_sub_antitone_of_mem_metricProjSet_ogaSubspace`,
  `PaperLib.Approximation.mem_ogaSubspace_toLp_iff`,
  `PaperLib.Approximation.exists_uniformBest_refinement_of_toLp`,
  `PaperLib.Approximation.exists_uniformBest_refinement`: two-norm refinement from $L^2(\mu)$-OGA
  spans to uniform best approximation in `C(α, ℝ)`.
* `PaperLib.Approximation.integral_poleRat_sq`,
  `PaperLib.Approximation.norm_toLp_rationalDictAtom_eq_one`,
  `PaperLib.Approximation.continuous_toLp_rationalDictAtom`,
  `PaperLib.Approximation.isCompact_rationalDict_toLp`,
  `PaperLib.Approximation.exists_greedyPole_rationalDict`: exact normalization integral via FTC,
  unit $L^2([a, b])$ norm, $L^2$ continuity and compactness, and compact pole maximization.

## References

* R. A. DeVore and V. N. Temlyakov, *Some remarks on greedy algorithms*, Adv. Comput. Math.
  **5** (1996), 173–187, doi:10.1007/bf02124742.
* A. R. Barron, A. Cohen, W. Dahmen, and R. A. DeVore, *Approximation and learning by greedy
  algorithms*, Ann. Statist. **36** (2008), 64–94, doi:10.1214/009053607000000631.
* V. Temlyakov, *Greedy Approximation*, Cambridge University Press, 2011 (2008),
  doi:10.1017/cbo9780511762291.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften, Springer, Berlin, 1993, doi:10.1007/978-3-662-02888-9.

## Tags

orthogonal greedy algorithm, rational approximation, two-norm refinement, Hilbert space,
best approximation
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace PaperLib.Approximation

/-! ### 1. Abstract Hilbert-space Orthogonal Greedy Algorithm -/

section Subspace

variable {𝕜 H : Type*} [Semiring 𝕜] [AddCommMonoid H] [Module 𝕜 H]

/-- The `k`-step OGA approximating subspace `span 𝕜 {g 0, ..., g (k - 1)}` inside `H`. -/
@[expose] def ogaSubspace (g : ℕ → H) (k : ℕ) : Submodule 𝕜 H :=
  Submodule.span 𝕜 (g '' Set.Iio k)

/-- At step `0`, the OGA subspace is trivial (`⊥`). -/
@[simp, grind =]
theorem ogaSubspace_zero (g : ℕ → H) : ogaSubspace (𝕜 := 𝕜) g 0 = ⊥ := by
  simp [ogaSubspace]

/-- The OGA subspaces `k ↦ ogaSubspace g k` are monotone increasing in `k`. -/
theorem ogaSubspace_mono (g : ℕ → H) : Monotone (ogaSubspace (𝕜 := 𝕜) g) :=
  fun _ _ hmn ↦ Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))

/-- Every dictionary element `g j` with `j < k` lies in `ogaSubspace g k`. -/
theorem mem_ogaSubspace_of_lt (g : ℕ → H) {j k : ℕ} (hj : j < k) :
    g j ∈ ogaSubspace (𝕜 := 𝕜) g k :=
  Submodule.subset_span ⟨j, hj, rfl⟩

/-- Incremental update of the OGA subspace: `ogaSubspace g (k + 1) = ogaSubspace g k ⊔ 𝕜 ∙ g k`. -/
theorem ogaSubspace_succ (g : ℕ → H) (k : ℕ) :
    ogaSubspace (𝕜 := 𝕜) g (k + 1) = ogaSubspace (𝕜 := 𝕜) g k ⊔ 𝕜 ∙ g k := by
  have hIio : Set.Iio (k + 1) = insert k (Set.Iio k) := by
    ext j
    simp
  simp only [ogaSubspace, hIio, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Modifying `g` at index `k` preserves `ogaSubspace g k`. -/
theorem ogaSubspace_update_self (g : ℕ → H) (k : ℕ) (v : H) :
    ogaSubspace (𝕜 := 𝕜) (Function.update g k v) k = ogaSubspace (𝕜 := 𝕜) g k := by
  simp only [ogaSubspace]
  congr 1
  exact Set.image_congr fun j hj ↦ Function.update_of_ne (Nat.ne_of_lt hj) v g

/-- Image of an OGA subspace under a `𝕜`-linear map `T` equals the OGA subspace of `T ∘ g`. -/
theorem ogaSubspace_comp_linearMap {H' : Type*} [AddCommMonoid H'] [Module 𝕜 H']
    (T : H →ₗ[𝕜] H') (g : ℕ → H) (k : ℕ) :
    ogaSubspace (𝕜 := 𝕜) (T ∘ g) k = (ogaSubspace (𝕜 := 𝕜) g k).map T := by
  simp only [ogaSubspace, Submodule.map_span, Set.image_comp]

end Subspace

section FiniteDim

variable {𝕜 H : Type*} [DivisionRing 𝕜] [AddCommGroup H] [Module 𝕜 H]

/-- Every `ogaSubspace g k` is finite-dimensional over a division ring `𝕜`. -/
theorem finiteDimensional_ogaSubspace (g : ℕ → H) (k : ℕ) :
    FiniteDimensional 𝕜 (ogaSubspace (𝕜 := 𝕜) g k) :=
  FiniteDimensional.span_of_finite 𝕜 ((Set.finite_Iio k).image g)

/-- Typeclass instance witnessing finite-dimensionality of `ogaSubspace g k`. -/
instance instFiniteDimensionalOgaSubspace (g : ℕ → H) (k : ℕ) :
    FiniteDimensional 𝕜 (ogaSubspace (𝕜 := 𝕜) g k) :=
  finiteDimensional_ogaSubspace g k

end FiniteDim

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every `ogaSubspace g k` in an inner product space over `RCLike 𝕜` admits an orthogonal
projection (without requiring completeness of the ambient space `H`). -/
theorem hasOrthogonalProjection_ogaSubspace (g : ℕ → H) (k : ℕ) :
    (ogaSubspace (𝕜 := 𝕜) g k).HasOrthogonalProjection := by
  have : ProperSpace (ogaSubspace (𝕜 := 𝕜) g k) :=
    FiniteDimensional.proper_rclike 𝕜 (ogaSubspace (𝕜 := 𝕜) g k)
  infer_instance

/-- Typeclass instance equipping `ogaSubspace g k` with an orthogonal projection. -/
instance instHasOrthogonalProjectionOgaSubspace (g : ℕ → H) (k : ℕ) :
    (ogaSubspace (𝕜 := 𝕜) g k).HasOrthogonalProjection :=
  hasOrthogonalProjection_ogaSubspace g k

/-- The `k`-step OGA approximant of `f : H`, defined as the orthogonal projection of `f` onto
`ogaSubspace g k`. -/
@[expose] noncomputable def ogaApprox (g : ℕ → H) (f : H) (k : ℕ) : H :=
  (ogaSubspace (𝕜 := 𝕜) g k).starProjection f

/-- The `k`-step OGA residual `f - ogaApprox g f k`. -/
@[expose] noncomputable def ogaResidual (g : ℕ → H) (f : H) (k : ℕ) : H :=
  f - ogaApprox (𝕜 := 𝕜) g f k

/-- At step `0`, the OGA approximant is `0`. -/
@[simp, grind =]
theorem ogaApprox_zero (g : ℕ → H) (f : H) : ogaApprox (𝕜 := 𝕜) g f 0 = 0 := by
  simp [ogaApprox]

/-- At step `0`, the OGA residual equals the target vector `f`. -/
@[simp, grind =]
theorem ogaResidual_zero (g : ℕ → H) (f : H) : ogaResidual (𝕜 := 𝕜) g f 0 = f := by
  simp [ogaResidual]

/-- The OGA approximant `ogaApprox g f k` lies in `ogaSubspace g k`. -/
@[simp]
theorem ogaApprox_mem (g : ℕ → H) (f : H) (k : ℕ) :
    ogaApprox (𝕜 := 𝕜) g f k ∈ ogaSubspace (𝕜 := 𝕜) g k :=
  Submodule.starProjection_apply_mem _ f

/-- Sum of the OGA approximant and residual equals the target `f`. -/
@[simp]
theorem ogaApprox_add_ogaResidual (g : ℕ → H) (f : H) (k : ℕ) :
    ogaApprox (𝕜 := 𝕜) g f k + ogaResidual (𝕜 := 𝕜) g f k = f := by
  simp [ogaResidual]

/-- Sum of the OGA residual and approximant equals the target `f`. -/
@[simp]
theorem ogaResidual_add_ogaApprox (g : ℕ → H) (f : H) (k : ℕ) :
    ogaResidual (𝕜 := 𝕜) g f k + ogaApprox (𝕜 := 𝕜) g f k = f := by
  simp [ogaResidual]

/-- If `f` already belongs to `ogaSubspace g k`, then `ogaApprox g f k = f`. -/
theorem ogaApprox_eq_self_of_mem {g : ℕ → H} {f : H} {k : ℕ}
    (hf : f ∈ ogaSubspace (𝕜 := 𝕜) g k) : ogaApprox (𝕜 := 𝕜) g f k = f :=
  (ogaSubspace (𝕜 := 𝕜) g k).starProjection_eq_self_iff.mpr hf

/-- Characterization of `ogaApprox g f k`: any `φ ∈ ogaSubspace g k` with `f - φ ⊥ ogaSubspace g k`
equals `ogaApprox g f k`. -/
theorem eq_ogaApprox_of_mem_of_inner_eq_zero {g : ℕ → H} {f φ : H} {k : ℕ}
    (hφ : φ ∈ ogaSubspace (𝕜 := 𝕜) g k)
    (horth : ∀ v ∈ ogaSubspace (𝕜 := 𝕜) g k, ⟪f - φ, v⟫_𝕜 = 0) :
    ogaApprox (𝕜 := 𝕜) g f k = φ :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hφ horth

/-- Updating `g` at index `k` leaves `ogaApprox g f k` unchanged. -/
theorem ogaApprox_update_self (g : ℕ → H) (f : H) (k : ℕ) (v : H) :
    ogaApprox (𝕜 := 𝕜) (Function.update g k v) f k = ogaApprox (𝕜 := 𝕜) g f k := by
  simp only [ogaApprox, ogaSubspace_update_self]

/-- Updating `g` at index `k` leaves `ogaResidual g f k` unchanged. -/
theorem ogaResidual_update_self (g : ℕ → H) (f : H) (k : ℕ) (v : H) :
    ogaResidual (𝕜 := 𝕜) (Function.update g k v) f k = ogaResidual (𝕜 := 𝕜) g f k := by
  simp only [ogaResidual, ogaApprox_update_self]

/-- The OGA residual `ogaResidual g f k` is orthogonal to every element of `ogaSubspace g k`. -/
theorem inner_ogaResidual_eq_zero_of_mem (g : ℕ → H) (f : H) (k : ℕ) {v : H}
    (hv : v ∈ ogaSubspace (𝕜 := 𝕜) g k) :
    ⟪ogaResidual (𝕜 := 𝕜) g f k, v⟫_𝕜 = 0 :=
  Submodule.starProjection_inner_eq_zero f v hv

/-- The OGA residual `ogaResidual g f k` is orthogonal to all previously chosen dictionary
atoms `g j` (`j < k`). -/
theorem inner_ogaResidual_apply_lt (g : ℕ → H) (f : H) {j k : ℕ} (hj : j < k) :
    ⟪ogaResidual (𝕜 := 𝕜) g f k, g j⟫_𝕜 = 0 :=
  inner_ogaResidual_eq_zero_of_mem g f k (mem_ogaSubspace_of_lt g hj)

/-- Pythagorean identity for the OGA orthogonal decomposition `f = ogaApprox + ogaResidual`. -/
theorem norm_sq_eq_norm_ogaApprox_sq_add_norm_ogaResidual_sq (g : ℕ → H) (f : H) (k : ℕ) :
    ‖f‖ ^ 2 = ‖ogaApprox (𝕜 := 𝕜) g f k‖ ^ 2 + ‖ogaResidual (𝕜 := 𝕜) g f k‖ ^ 2 := by
  have horth : ⟪ogaApprox (𝕜 := 𝕜) g f k, ogaResidual (𝕜 := 𝕜) g f k⟫_𝕜 = 0 :=
    inner_eq_zero_symm.mp (inner_ogaResidual_eq_zero_of_mem g f k (ogaApprox_mem g f k))
  conv_lhs => rw [← ogaApprox_add_ogaResidual (𝕜 := 𝕜) g f k]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- Best-$L^2$ property: `ogaResidual g f k` minimizes `‖f - v‖` among all `v ∈ ogaSubspace g k`. -/
theorem norm_ogaResidual_le_norm_sub (g : ℕ → H) (f : H) (k : ℕ) {v : H}
    (hv : v ∈ ogaSubspace (𝕜 := 𝕜) g k) :
    ‖ogaResidual (𝕜 := 𝕜) g f k‖ ≤ ‖f - v‖ := by
  rw [ogaResidual, ogaApprox, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    (⟨v, hv⟩ : ogaSubspace (𝕜 := 𝕜) g k)

/-- Bridge to `PaperLib.Analysis.Normed.BestApproximation`: `ogaApprox g f k` coincides with
the unique Chebyshev metric projection onto `ogaSubspace g k`. -/
theorem ogaApprox_eq_chebyshevProj (g : ℕ → H) (f : H) (k : ℕ)
    (hcheb : NormedSpace.IsChebyshev (ogaSubspace (𝕜 := 𝕜) g k : Set H) :=
      (ogaSubspace (𝕜 := 𝕜) g k).isChebyshev_of_hasOrthogonalProjection) :
    ogaApprox (𝕜 := 𝕜) g f k = NormedSpace.chebyshevProj hcheb f :=
  ((ogaSubspace (𝕜 := 𝕜) g k).chebyshevProj_eq_starProjection hcheb f).symm

/-- Monotonicity of OGA residual norms: `k ↦ ‖ogaResidual g f k‖` is antitone. -/
theorem norm_ogaResidual_antitone (g : ℕ → H) (f : H) :
    Antitone fun k ↦ ‖ogaResidual (𝕜 := 𝕜) g f k‖ := by
  intro m n hmn
  dsimp only
  rw [ogaResidual]
  exact norm_ogaResidual_le_norm_sub g f n (ogaSubspace_mono g hmn (ogaApprox_mem g f m))

/-- Predicate asserting that `g k` is a greedy step from dictionary `dict` at iteration `k`:
`g k ∈ dict` and `g k` maximizes `v ↦ RCLike.re ⟪ogaResidual g f k, v⟫_𝕜` over `dict`. -/
@[expose] def IsOGAGreedyStep (dict : Set H) (g : ℕ → H) (f : H) (k : ℕ) : Prop :=
  g k ∈ dict ∧
    ∀ v ∈ dict, RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, v⟫_𝕜 ≤
      RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, g k⟫_𝕜

/-- Characterization of `PaperLib.Approximation.IsOGAGreedyStep`. -/
theorem isOGAGreedyStep_iff {dict : Set H} {g : ℕ → H} {f : H} {k : ℕ} :
    IsOGAGreedyStep (𝕜 := 𝕜) dict g f k ↔
      g k ∈ dict ∧
        ∀ v ∈ dict, RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, v⟫_𝕜 ≤
          RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, g k⟫_𝕜 := Iff.rfl

/-- A greedy step `g k` belongs to the dictionary `dict`. -/
theorem IsOGAGreedyStep.mem {dict : Set H} {g : ℕ → H} {f : H} {k : ℕ}
    (hg : IsOGAGreedyStep (𝕜 := 𝕜) dict g f k) : g k ∈ dict :=
  hg.1

/-- A greedy step `g k` maximizes `v ↦ RCLike.re ⟪ogaResidual g f k, v⟫_𝕜` over `dict`. -/
theorem IsOGAGreedyStep.le_re_inner {dict : Set H} {g : ℕ → H} {f : H} {k : ℕ}
    (hg : IsOGAGreedyStep (𝕜 := 𝕜) dict g f k) {v : H} (hv : v ∈ dict) :
    RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, v⟫_𝕜 ≤
      RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, g k⟫_𝕜 :=
  hg.2 v hv

/-- Every nonempty compact dictionary `dict ⊆ H` admits a maximizer of
`v ↦ RCLike.re ⟪r, v⟫_𝕜`. -/
theorem exists_max_re_inner_of_isCompact {dict : Set H} (hcomp : IsCompact dict)
    (hne : dict.Nonempty) (r : H) :
    ∃ v ∈ dict, ∀ w ∈ dict, RCLike.re ⟪r, w⟫_𝕜 ≤ RCLike.re ⟪r, v⟫_𝕜 := by
  have hcont : Continuous fun v : H ↦ RCLike.re ⟪r, v⟫_𝕜 :=
    RCLike.continuous_re.comp (continuous_const.inner continuous_id)
  obtain ⟨v, hv_mem, hv_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨v, hv_mem, fun w hw ↦ hv_max hw⟩

/-- On any nonempty compact dictionary `dict`, step `k` admits a greedy selection extending
`g` on `Set.Iio k`. -/
theorem exists_isOGAGreedyStep_of_isCompact {dict : Set H} (hcomp : IsCompact dict)
    (hne : dict.Nonempty) (g : ℕ → H) (f : H) (k : ℕ) :
    ∃ v ∈ dict, IsOGAGreedyStep (𝕜 := 𝕜) dict (Function.update g k v) f k := by
  obtain ⟨v, hv_mem, hv_max⟩ :=
    exists_max_re_inner_of_isCompact (𝕜 := 𝕜) hcomp hne (ogaResidual (𝕜 := 𝕜) g f k)
  refine ⟨v, hv_mem, ?_⟩
  rw [isOGAGreedyStep_iff, Function.update_self, ogaResidual_update_self]
  exact ⟨hv_mem, hv_max⟩

private noncomputable def greedySeqAux {dict : Set H} (hcomp : IsCompact dict)
    (hne : dict.Nonempty) (f : H) (k : ℕ) : H :=
  Classical.choose
    (exists_max_re_inner_of_isCompact (𝕜 := 𝕜) hcomp hne
      (ogaResidual (𝕜 := 𝕜) (fun j ↦ if _hj : j < k then greedySeqAux hcomp hne f j else 0) f k))
termination_by k
decreasing_by all_goals assumption

/-- Every nonempty compact dictionary `dict ⊆ H` and target `f : H` admit an entire greedy
sequence `g : ℕ → H` satisfying `IsOGAGreedyStep dict g f k` for every `k : ℕ`. -/
theorem exists_forall_isOGAGreedyStep_of_isCompact {dict : Set H} (hcomp : IsCompact dict)
    (hne : dict.Nonempty) (f : H) :
    ∃ g : ℕ → H, ∀ k : ℕ, IsOGAGreedyStep (𝕜 := 𝕜) dict g f k := by
  refine ⟨greedySeqAux (𝕜 := 𝕜) hcomp hne f, fun k ↦ ?_⟩
  let g_prev : ℕ → H := fun j ↦ if _hj : j < k then greedySeqAux (𝕜 := 𝕜) hcomp hne f j else 0
  have hspec := Classical.choose_spec
    (exists_max_re_inner_of_isCompact (𝕜 := 𝕜) hcomp hne (ogaResidual (𝕜 := 𝕜) g_prev f k))
  have hgk : greedySeqAux (𝕜 := 𝕜) hcomp hne f k =
      Classical.choose
        (exists_max_re_inner_of_isCompact (𝕜 := 𝕜) hcomp hne (ogaResidual (𝕜 := 𝕜) g_prev f k)) :=
    by rw [greedySeqAux]
  have hsub : ogaSubspace (𝕜 := 𝕜) g_prev k =
      ogaSubspace (𝕜 := 𝕜) (greedySeqAux (𝕜 := 𝕜) hcomp hne f) k := by
    simp only [ogaSubspace]
    congr 1
    exact Set.image_congr fun j (hj : j < k) ↦ by simp [g_prev, hj]
  have hres : ogaResidual (𝕜 := 𝕜) (greedySeqAux (𝕜 := 𝕜) hcomp hne f) f k =
      ogaResidual (𝕜 := 𝕜) g_prev f k := by
    simp only [ogaResidual, ogaApprox, hsub]
  rw [isOGAGreedyStep_iff, hres, hgk]
  exact hspec

/-- Single-step squared-residual contraction for any nonzero atom `g k ≠ 0`:
`‖r_{k+1}‖² ≤ ‖r_k‖² - (Re ⟪r_k, g k⟫ / ‖g k‖)²`. -/
theorem norm_ogaResidual_succ_sq_le (g : ℕ → H) (f : H) (k : ℕ) (hg : g k ≠ 0) :
    ‖ogaResidual (𝕜 := 𝕜) g f (k + 1)‖ ^ 2 ≤
      ‖ogaResidual (𝕜 := 𝕜) g f k‖ ^ 2 -
        (RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, g k⟫_𝕜 / ‖g k‖) ^ 2 := by
  let t : ℝ := RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, g k⟫_𝕜 / ‖g k‖ ^ 2
  let v : H := ogaApprox (𝕜 := 𝕜) g f k + (t : 𝕜) • g k
  have hv_mem : v ∈ ogaSubspace (𝕜 := 𝕜) g (k + 1) := by
    refine Submodule.add_mem _ (ogaSubspace_mono g (Nat.le_succ k) (ogaApprox_mem g f k)) ?_
    exact Submodule.smul_mem _ _ (mem_ogaSubspace_of_lt g (Nat.lt_succ_self k))
  have hle : ‖ogaResidual (𝕜 := 𝕜) g f (k + 1)‖ ≤ ‖f - v‖ :=
    norm_ogaResidual_le_norm_sub g f (k + 1) hv_mem
  have hsq : ‖ogaResidual (𝕜 := 𝕜) g f (k + 1)‖ ^ 2 ≤ ‖f - v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hfv : f - v = ogaResidual (𝕜 := 𝕜) g f k - (t : 𝕜) • g k := by
    simp only [v, ogaResidual]
    abel
  have hgn : ‖g k‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hexp : ‖ogaResidual (𝕜 := 𝕜) g f k - (t : 𝕜) • g k‖ ^ 2 =
      ‖ogaResidual (𝕜 := 𝕜) g f k‖ ^ 2 -
        (RCLike.re ⟪ogaResidual (𝕜 := 𝕜) g f k, g k⟫_𝕜 / ‖g k‖) ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, norm_smul,
      RCLike.norm_ofReal, mul_pow, sq_abs]
    dsimp [t]
    field_simp [hgn]
    ring
  rw [hfv, hexp] at hsq
  exact hsq

end Hilbert

/-! ### 2. Two-Norm Best-Approximation Refinement (Improved OGA) -/

section NormedRefinement

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Any best approximation `φ_best ∈ metricProjSet (ogaSubspace g n) f` improves upon every
element `φ_ref ∈ ogaSubspace g n` in the ambient norm. -/
theorem norm_sub_le_of_mem_metricProjSet_ogaSubspace {g : ℕ → E} {f φ_best φ_ref : E} {n : ℕ}
    (hbest : φ_best ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := 𝕜) g n : Set E) f)
    (href : φ_ref ∈ ogaSubspace (𝕜 := 𝕜) g n) :
    ‖f - φ_best‖ ≤ ‖f - φ_ref‖ := by
  have hne : (ogaSubspace (𝕜 := 𝕜) g n : Set E).Nonempty := ⟨0, (ogaSubspace (𝕜 := 𝕜) g n).zero_mem⟩
  exact ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne).mp hbest).2 φ_ref href

/-- Monotonicity of best-approximation refinement errors: for `m ≤ n`, any best approximation on
`ogaSubspace g n` has error at most that of any best approximation on `ogaSubspace g m`. -/
theorem norm_sub_antitone_of_mem_metricProjSet_ogaSubspace {g : ℕ → E} {f φ_m φ_n : E}
    {m n : ℕ} (hmn : m ≤ n)
    (hm : φ_m ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := 𝕜) g m : Set E) f)
    (hn : φ_n ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := 𝕜) g n : Set E) f) :
    ‖f - φ_n‖ ≤ ‖f - φ_m‖ := by
  have hm_mem : φ_m ∈ ogaSubspace (𝕜 := 𝕜) g m := (NormedSpace.mem_metricProjSet_iff.mp hm).1
  exact norm_sub_le_of_mem_metricProjSet_ogaSubspace hn (ogaSubspace_mono g hmn hm_mem)

end NormedRefinement

section ProperRefinement

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every finite-dimensional OGA subspace `ogaSubspace g n` over a proper nontrivially normed
field `𝕜` is proximinal: `metricProjSet (ogaSubspace g n) f` is always nonempty. -/
theorem exists_mem_metricProjSet_ogaSubspace (g : ℕ → E) (f : E) (n : ℕ) :
    (NormedSpace.metricProjSet (ogaSubspace (𝕜 := 𝕜) g n : Set E) f).Nonempty :=
  (NormedSpace.isProximinal_def _).mp (ogaSubspace (𝕜 := 𝕜) g n).isProximinal_of_finiteDimensional f

end ProperRefinement

section ContinuousToLpBridge

variable {α : Type*} [TopologicalSpace α] [CompactSpace α]

/-- Every element `φ_n ∈ ogaSubspace g n ⊆ C(α, ℝ)` admits a uniform best-approximation
refinement `φ_best ∈ metricProjSet (ogaSubspace g n) f` improving `‖f - φ_n‖`. -/
theorem exists_uniformBest_refinement (g : ℕ → C(α, ℝ)) (f : C(α, ℝ)) {n : ℕ} {φ_n : C(α, ℝ)}
    (hφ : φ_n ∈ ogaSubspace (𝕜 := ℝ) g n) :
    ∃ φ_best ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := ℝ) g n : Set C(α, ℝ)) f,
      ∀ ψ ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := ℝ) g n : Set C(α, ℝ)) f,
        ‖f - ψ‖ ≤ ‖f - φ_n‖ := by
  obtain ⟨φ_best, hbest⟩ := exists_mem_metricProjSet_ogaSubspace (𝕜 := ℝ) g f n
  exact ⟨φ_best, hbest, fun ψ hψ ↦ norm_sub_le_of_mem_metricProjSet_ogaSubspace hψ hφ⟩

variable [MeasurableSpace α] [BorelSpace α]

/-- Membership in `ogaSubspace (ContinuousMap.toLp 2 μ ℝ ∘ g) k ⊆ Lp ℝ 2 μ` holds if and only
if the element is the `L^2` image of some `φ ∈ ogaSubspace g k ⊆ C(α, ℝ)`. -/
theorem mem_ogaSubspace_toLp_iff {μ : Measure α} [IsFiniteMeasure μ]
    (g : ℕ → C(α, ℝ)) (k : ℕ) (u : MeasureTheory.Lp ℝ 2 μ) :
    u ∈ ogaSubspace (𝕜 := ℝ) (ContinuousMap.toLp 2 μ ℝ ∘ g) k ↔
      ∃ φ ∈ ogaSubspace (𝕜 := ℝ) g k, ContinuousMap.toLp 2 μ ℝ φ = u := by
  change u ∈ ogaSubspace (𝕜 := ℝ) ((ContinuousMap.toLp 2 μ ℝ).toLinearMap ∘ g) k ↔ _
  rw [ogaSubspace_comp_linearMap, Submodule.mem_map]
  rfl

/-- **Improved OGA two-norm refinement theorem**: the $L^2(\mu)$ OGA projection
`ogaApprox (toLp ∘ g) (toLp f) n` lifts to a continuous approximant `φ_n ∈ ogaSubspace g n`, and
any uniform best approximation `φ_best ∈ metricProjSet (ogaSubspace g n) f` satisfies
`‖f - φ_best‖ ≤ ‖f - φ_n‖`. -/
theorem exists_uniformBest_refinement_of_toLp (μ : Measure α) [IsFiniteMeasure μ]
    (g : ℕ → C(α, ℝ)) (f : C(α, ℝ)) (n : ℕ) :
    ∃ φ_n ∈ ogaSubspace (𝕜 := ℝ) g n,
      ContinuousMap.toLp 2 μ ℝ φ_n =
        ogaApprox (𝕜 := ℝ) (ContinuousMap.toLp 2 μ ℝ ∘ g) (ContinuousMap.toLp 2 μ ℝ f) n ∧
      ∃ φ_best ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := ℝ) g n : Set C(α, ℝ)) f,
        ∀ ψ ∈ NormedSpace.metricProjSet (ogaSubspace (𝕜 := ℝ) g n : Set C(α, ℝ)) f,
          ‖f - ψ‖ ≤ ‖f - φ_n‖ := by
  obtain ⟨φ_n, hφ_mem, hφ_eq⟩ := (mem_ogaSubspace_toLp_iff g n _).mp
    (ogaApprox_mem (𝕜 := ℝ) (ContinuousMap.toLp 2 μ ℝ ∘ g) (ContinuousMap.toLp 2 μ ℝ f) n)
  obtain ⟨φ_best, hbest, hle⟩ := exists_uniformBest_refinement g f hφ_mem
  exact ⟨φ_n, hφ_mem, hφ_eq, φ_best, hbest, hle⟩

end ContinuousToLpBridge

/-! ### 3. Normalized $L^2([a, b])$ Rational Dictionary -/

section RationalDictionary

/-- Unnormalized single-pole rational kernel `z ↦ (z - p)⁻¹`. -/
@[expose] noncomputable def poleRat (p z : ℝ) : ℝ := (z - p)⁻¹

/-- Positivity of `poleRat p z` when `p < z`. -/
theorem poleRat_pos {p z : ℝ} (hpz : p < z) : 0 < poleRat p z :=
  inv_pos.mpr (sub_pos.mpr hpz)

/-- Non-vanishing of `poleRat p z` when `z ≠ p`. -/
theorem poleRat_ne_zero {p z : ℝ} (hzp : z ≠ p) : poleRat p z ≠ 0 :=
  inv_ne_zero (sub_ne_zero.mpr hzp)

/-- On any set `s : Set ℝ` avoiding the pole `p`, `poleRat p` is continuous. -/
@[fun_prop]
theorem continuousOn_poleRat (p : ℝ) {s : Set ℝ} (hp : p ∉ s) : ContinuousOn (poleRat p) s := by
  intro z hz
  refine ((continuousAt_id.sub continuousAt_const).inv₀ ?_).continuousWithinAt
  exact sub_ne_zero.mpr fun h ↦ hp (by rw [show z = p from h] at hz; exact hz)

/-- The $L^2([a, b])$ normalization weight `(sqrt (1 / (a - p) - 1 / (b - p)))⁻¹` for the
single-pole rational kernel `poleRat p` when `p < a < b`. -/
@[expose] noncomputable def rationalDictWeight (a b p : ℝ) : ℝ :=
  (Real.sqrt (1 / (a - p) - 1 / (b - p)))⁻¹

private theorem inv_sub_inv_pos {a b p : ℝ} (hpa : p < a) (hab : a < b) :
    0 < 1 / (a - p) - 1 / (b - p) :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr hpa) (sub_lt_sub_right hab p))

private theorem inv_sub_inv_nonneg {a b p : ℝ} (hpa : p < a) (hab : a ≤ b) :
    0 ≤ 1 / (a - p) - 1 / (b - p) :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (sub_pos.mpr hpa) (sub_le_sub_right hab p))

/-- Positivity of `rationalDictWeight a b p` when `p < a < b`. -/
theorem rationalDictWeight_pos {a b p : ℝ} (hpa : p < a) (hab : a < b) :
    0 < rationalDictWeight a b p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (inv_sub_inv_pos hpa hab))

/-- Squared normalization weight identity for `p < a` and `a ≤ b`. -/
theorem rationalDictWeight_sq {a b p : ℝ} (hpa : p < a) (hab : a ≤ b) :
    rationalDictWeight a b p ^ 2 = (1 / (a - p) - 1 / (b - p))⁻¹ := by
  rw [rationalDictWeight, inv_pow, Real.sq_sqrt (inv_sub_inv_nonneg hpa hab)]

/-- Exact $L^2([a, b])$ normalization integral for `poleRat p`, proved via the Fundamental
Theorem of Calculus: `∫ z in a..b, (z - p)⁻¹ ^ 2 = 1 / (a - p) - 1 / (b - p)` for `p < a ≤ b`. -/
theorem integral_poleRat_sq {a b p : ℝ} (hpa : p < a) (hab : a ≤ b) :
    ∫ z in a..b, (z - p)⁻¹ ^ 2 = 1 / (a - p) - 1 / (b - p) := by
  have hp_notMem : p ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h ↦ hpa.not_ge h.1
  have hderiv : ∀ z ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -(x - p)⁻¹) ((z - p)⁻¹ ^ 2) z := by
    intro z hz
    have hne : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_notMem (h ▸ hz)
    have hinv := (((hasDerivAt_id z).sub_const p).inv hne).fun_neg
    exact hinv.congr_deriv (by dsimp; field_simp [hne])
  have hint : IntervalIntegrable (fun z : ℝ ↦ (z - p)⁻¹ ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable (fun z hz ↦ ?_)
    have hne : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_notMem (h ▸ hz)
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hne |>.pow 2).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_div]
  ring

/-- The unnormalized pole function `z ↦ (z - p)⁻¹` bundled as a continuous map on `Set.Icc a b`
for any `p ∉ Set.Icc a b`. -/
@[expose] noncomputable def poleContinuousMap (a b p : ℝ) (hp : p ∉ Set.Icc a b) :
    C(Set.Icc a b, ℝ) where
  toFun z := poleRat p z.1
  continuous_toFun :=
    (continuousOn_poleRat p hp).comp_continuous continuous_subtype_val fun z ↦ z.2

/-- Pointwise evaluation formula for `PaperLib.Approximation.poleContinuousMap`. -/
@[simp, grind =]
theorem poleContinuousMap_apply (a b p : ℝ) (hp : p ∉ Set.Icc a b) (z : Set.Icc a b) :
    poleContinuousMap a b p hp z = poleRat p z.1 := rfl

/-- The normalized single-pole rational dictionary atom on `[a, b]` for a pole `p < a`. -/
@[expose] noncomputable def rationalDictAtom (a b p : ℝ) (hp : p < a) : C(Set.Icc a b, ℝ) :=
  rationalDictWeight a b p • poleContinuousMap a b p fun h ↦ hp.not_ge h.1

/-- Pointwise evaluation formula for `PaperLib.Approximation.rationalDictAtom`. -/
@[simp, grind =]
theorem rationalDictAtom_apply (a b p : ℝ) (hp : p < a) (z : Set.Icc a b) :
    rationalDictAtom a b p hp z = rationalDictWeight a b p * poleRat p z.1 := rfl

/-- Subtype Lebesgue measure `(volume : Measure ℝ).comap Subtype.val` on `Set.Icc a b` is
finite. -/
scoped instance instIsFiniteMeasureComapIcc (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)) :=
  ⟨by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩

/-- Every `rationalDictAtom a b p hp` (`p < a < b`) has unit $L^2([a, b])$ norm with respect to
`μ = (volume : Measure ℝ).comap Subtype.val`. -/
theorem norm_toLp_rationalDictAtom_eq_one {a b p : ℝ} (hpa : p < a) (hab : a < b) :
    ‖ContinuousMap.toLp 2 ((volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)) ℝ
      (rationalDictAtom a b p hpa)‖ = 1 := by
  let μ : Measure (Set.Icc a b) := (volume : Measure ℝ).comap Subtype.val
  let u : MeasureTheory.Lp ℝ 2 μ :=
    ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p hpa)
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun z : Set.Icc a b ↦ ⟪u z, u z⟫_ℝ) =ᵐ[μ]
        fun z : Set.Icc a b ↦ rationalDictWeight a b p ^ 2 * (z.1 - p)⁻¹ ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
        (rationalDictAtom a b p hpa)] with z hz
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hz, rationalDictAtom_apply,
        poleRat]
      ring
    rw [integral_congr_ae hae, integral_const_mul,
      integral_subtype_comap measurableSet_Icc (fun z : ℝ ↦ (z - p)⁻¹ ^ 2),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      integral_poleRat_sq hpa hab.le, rationalDictWeight_sq hpa hab.le,
      inv_mul_cancel₀ (inv_sub_inv_pos hpa hab).ne']
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hsq

private theorem continuous_poleContinuousMap_Icc {P_l P_r a b : ℝ} (hPa : P_r < a) :
    Continuous fun p : Set.Icc P_l P_r ↦
      poleContinuousMap a b p.1 (fun h ↦ (p.2.2.trans_lt hPa).not_ge h.1) := by
  have hgap : 0 < a - P_r := sub_pos.mpr hPa
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  refine ⟨ε * (a - P_r) ^ 2, by positivity, fun p hp ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro z
  have hzp : a - P_r ≤ z.1 - p.1 := by linarith [z.2.1, p.2.2]
  have hzp0 : a - P_r ≤ z.1 - p₀.1 := by linarith [z.2.1, p₀.2.2]
  have hzp_pos : 0 < z.1 - p.1 := hgap.trans_le hzp
  have hzp0_pos : 0 < z.1 - p₀.1 := hgap.trans_le hzp0
  have hdiff : poleContinuousMap a b p.1 (fun h ↦ (p.2.2.trans_lt hPa).not_ge h.1) z -
      poleContinuousMap a b p₀.1 (fun h ↦ (p₀.2.2.trans_lt hPa).not_ge h.1) z =
      (p.1 - p₀.1) / ((z.1 - p.1) * (z.1 - p₀.1)) := by
    simp only [poleContinuousMap_apply, poleRat]
    field_simp [hzp_pos.ne', hzp0_pos.ne']
    ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hzp_pos hzp0_pos)]
  have hnum : |p.1 - p₀.1| < ε * (a - P_r) ^ 2 := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hp
  have hden : (a - P_r) ^ 2 ≤ (z.1 - p.1) * (z.1 - p₀.1) := by
    nlinarith
  exact (div_lt_iff₀ (mul_pos hzp_pos hzp0_pos)).mpr (hnum.trans_le (by nlinarith))

private theorem continuous_rationalDictWeight_Icc {P_l P_r a b : ℝ} (hPa : P_r < a)
    (hab : a < b) :
    Continuous fun p : Set.Icc P_l P_r ↦ rationalDictWeight a b p.1 := by
  have hcont_inner : Continuous fun p : Set.Icc P_l P_r ↦ 1 / (a - p.1) - 1 / (b - p.1) := by
    refine Continuous.sub ?_ ?_
    · exact continuous_const.div (continuous_const.sub continuous_subtype_val)
        fun p ↦ sub_ne_zero.mpr (p.2.2.trans_lt hPa).ne'
    · exact continuous_const.div (continuous_const.sub continuous_subtype_val)
        fun p ↦ sub_ne_zero.mpr ((p.2.2.trans_lt hPa).trans hab).ne'
  refine (hcont_inner.sqrt).inv₀ fun p ↦ ?_
  exact (Real.sqrt_pos.mpr (inv_sub_inv_pos (p.2.2.trans_lt hPa) hab)).ne'

/-- Continuity of the $L^2$-embedded rational dictionary family `p ↦ toLp (rationalDictAtom a b p)`
on any compact pole interval `Set.Icc P_l P_r` with `P_r < a < b`, for any finite Borel measure
`μ` on `Set.Icc a b`. -/
@[fun_prop]
theorem continuous_toLp_rationalDictAtom {P_l P_r a b : ℝ} (hPa : P_r < a) (hab : a < b)
    (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ] :
    Continuous fun p : Set.Icc P_l P_r ↦
      ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p.1 (p.2.2.trans_lt hPa)) := by
  have hcont_atom : Continuous fun p : Set.Icc P_l P_r ↦
      rationalDictAtom a b p.1 (p.2.2.trans_lt hPa) :=
    (continuous_rationalDictWeight_Icc hPa hab).smul (continuous_poleContinuousMap_Icc hPa)
  exact (ContinuousMap.toLp 2 μ ℝ).continuous.comp hcont_atom

/-- **Compactness of the rational dictionary image in `Lp ℝ 2 μ`**: for `P_r < a < b` and any
finite Borel measure `μ` on `Set.Icc a b`, the image of `Set.Icc P_l P_r` under
`p ↦ toLp (rationalDictAtom a b p)` is compact in `Lp ℝ 2 μ`. -/
theorem isCompact_rationalDict_toLp {P_l P_r a b : ℝ} (hPa : P_r < a) (hab : a < b)
    (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ] :
    IsCompact {u : MeasureTheory.Lp ℝ 2 μ |
      ∃ (p : ℝ) (hp : p ∈ Set.Icc P_l P_r),
        ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p (hp.2.trans_lt hPa)) = u} := by
  have hcompact : CompactSpace (Set.Icc P_l P_r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have himg : {u : MeasureTheory.Lp ℝ 2 μ |
      ∃ (p : ℝ) (hp : p ∈ Set.Icc P_l P_r),
        ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p (hp.2.trans_lt hPa)) = u} =
      Set.range fun p : Set.Icc P_l P_r ↦
        ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p.1 (p.2.2.trans_lt hPa)) := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  rw [himg]
  exact isCompact_range (continuous_toLp_rationalDictAtom hPa hab μ)

/-- **Existence of an OGA greedy pole**: for `P_l ≤ P_r < a < b`, any finite Borel measure `μ`
on `Set.Icc a b`, and any residual `r : Lp ℝ 2 μ`, there exists a pole `p_star ∈ Set.Icc P_l P_r`
maximizing `⟪r, ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p _)⟫_ℝ` over `Set.Icc P_l P_r`. -/
theorem exists_greedyPole_rationalDict {P_l P_r a b : ℝ} (hP : P_l ≤ P_r) (hPa : P_r < a)
    (hab : a < b) (μ : Measure (Set.Icc a b)) [IsFiniteMeasure μ]
    (r : MeasureTheory.Lp ℝ 2 μ) :
    ∃ (p_star : ℝ) (hp_mem : p_star ∈ Set.Icc P_l P_r),
      ∀ (p : ℝ) (hp : p ∈ Set.Icc P_l P_r),
        ⟪r, ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p (hp.2.trans_lt hPa))⟫_ℝ ≤
          ⟪r, ContinuousMap.toLp 2 μ ℝ
            (rationalDictAtom a b p_star (hp_mem.2.trans_lt hPa))⟫_ℝ := by
  let dict : Set (MeasureTheory.Lp ℝ 2 μ) :=
    {u | ∃ (p : ℝ) (hp : p ∈ Set.Icc P_l P_r),
      ContinuousMap.toLp 2 μ ℝ (rationalDictAtom a b p (hp.2.trans_lt hPa)) = u}
  have hne : dict.Nonempty :=
    ⟨_, ⟨P_l, ⟨le_rfl, hP⟩, rfl⟩⟩
  obtain ⟨u_star, ⟨p_star, hp_mem, rfl⟩, hu_max⟩ :=
    exists_max_re_inner_of_isCompact (𝕜 := ℝ) (isCompact_rationalDict_toLp hPa hab μ) hne r
  exact ⟨p_star, hp_mem, fun p hp ↦ hu_max _ ⟨p, hp, rfl⟩⟩

end RationalDictionary

/-! ### 4. Nontriviality and Sharpness Witnesses -/

section Witnesses

/- Two-atom orthonormal dictionary `{e₀, e₁}` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def ogaWitnessDict : Set (EuclideanSpace ℝ (Fin 2)) :=
  {EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

/- Greedy sequence on `EuclideanSpace ℝ (Fin 2)` selecting `e₁` first and `e₀` thereafter. -/
private noncomputable def ogaWitnessSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  | _ + 1 => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/- Target vector `3 e₀ + 4 e₁` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def ogaWitnessTarget : EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma inner_single_fin2_self (i : Fin 2) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.orthonormal_single.1 i, one_pow]

private lemma inner_single_fin2_ne {i j : Fin 2} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 :=
  EuclideanSpace.orthonormal_single.2 hij

/- Positive witness: `ogaWitnessSeq` satisfies `IsOGAGreedyStep` at step `0` on
`ogaWitnessDict` for `ogaWitnessTarget`. -/
private theorem isOGAGreedyStep_ogaWitness_zero :
    IsOGAGreedyStep (𝕜 := ℝ) ogaWitnessDict ogaWitnessSeq ogaWitnessTarget 0 := by
  rw [isOGAGreedyStep_iff, ogaResidual_zero]
  refine ⟨by simp [ogaWitnessDict, ogaWitnessSeq], fun v hv ↦ ?_⟩
  have h3 : ⟪ogaWitnessTarget, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 3 := by
    simp [ogaWitnessTarget, inner_add_left, inner_smul_left,
      inner_single_fin2_ne (by decide : (1 : Fin 2) ≠ 0)]
  have h4 : ⟪ogaWitnessTarget, ogaWitnessSeq 0⟫_ℝ = 4 := by
    simp [ogaWitnessTarget, ogaWitnessSeq, inner_add_left, inner_smul_left,
      inner_single_fin2_ne (by decide : (0 : Fin 2) ≠ 1)]
  rcases hv with rfl | rfl
  · simp only [RCLike.re_to_real, h3, h4]; norm_num
  · simp only [RCLike.re_to_real]; exact le_rfl

/- Negative witness: selecting `e₀` at step `0` fails `IsOGAGreedyStep` on `ogaWitnessDict`
for `ogaWitnessTarget` since `⟪3 e₀ + 4 e₁, e₀⟫ = 3 < 4 = ⟪3 e₀ + 4 e₁, e₁⟫`. -/
private theorem not_isOGAGreedyStep_bad_witness :
    ¬ IsOGAGreedyStep (𝕜 := ℝ) ogaWitnessDict
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ogaWitnessTarget 0 := by
  intro hstep
  rw [isOGAGreedyStep_iff, ogaResidual_zero] at hstep
  have hle := hstep.2 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp [ogaWitnessDict])
  have h3 : ⟪ogaWitnessTarget, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 3 := by
    simp [ogaWitnessTarget, inner_add_left, inner_smul_left,
      inner_single_fin2_ne (by decide : (1 : Fin 2) ≠ 0)]
  have h4 : ⟪ogaWitnessTarget, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 4 := by
    simp [ogaWitnessTarget, inner_add_left, inner_smul_left,
      inner_single_fin2_ne (by decide : (0 : Fin 2) ≠ 1)]
  simp only [RCLike.re_to_real, h3, h4] at hle
  linarith

/- Concrete OGA projection and strict residual-norm decay witness on `EuclideanSpace ℝ (Fin 2)`:
`‖r₀‖ = 5`, `‖r₁‖ = 3`, `‖r₂‖ = 0`. -/
private theorem ogaWitness_residual_norm_decay :
    ‖ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 0‖ = 5 ∧
      ‖ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 1‖ = 3 ∧
      ‖ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 2‖ = 0 := by
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he01 : ⟪e0, e1⟫_ℝ = 0 := inner_single_fin2_ne (by decide : (0 : Fin 2) ≠ 1)
  have he0 : ‖e0‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq]
    exact inner_single_fin2_self 0
  have he1 : ‖e1‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq]
    exact inner_single_fin2_self 1
  have hr0 : ‖ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 0‖ = 5 := by
    rw [ogaResidual_zero]
    have hsq : ‖ogaWitnessTarget‖ ^ 2 = 25 := by
      have horth : ⟪(3 : ℝ) • e0, (4 : ℝ) • e1⟫_ℝ = 0 := by
        simp [inner_smul_left, inner_smul_right, he01]
      rw [ogaWitnessTarget, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), he0, he1, mul_one]
      norm_num
    nlinarith [norm_nonneg ogaWitnessTarget]
  have hr1 : ‖ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 1‖ = 3 := by
    have hproj1 : ogaApprox (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 1 = (4 : ℝ) • e1 := by
      refine eq_ogaApprox_of_mem_of_inner_eq_zero ?_ ?_
      · exact Submodule.smul_mem _ _ (mem_ogaSubspace_of_lt ogaWitnessSeq (by decide : 0 < 1))
      · intro w hw
        have hsub : ogaWitnessTarget - (4 : ℝ) • e1 = (3 : ℝ) • e0 := by
          dsimp [ogaWitnessTarget, e0, e1]; abel
        rw [hsub]
        have hspan : ogaSubspace (𝕜 := ℝ) ogaWitnessSeq 1 = ℝ ∙ e1 := by
          have hIio : Set.Iio 1 = {0} := by ext; simp
          simp [ogaSubspace, hIio, ogaWitnessSeq, e1]
        rw [hspan, Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        simp [inner_smul_left, inner_smul_right, he01]
    have hres1 : ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 1 = (3 : ℝ) • e0 := by
      rw [ogaResidual, hproj1]
      dsimp [ogaWitnessTarget, e0, e1]; abel
    rw [hres1, norm_smul, he0, Real.norm_of_nonneg (by norm_num), mul_one]
  have hr2 : ‖ogaResidual (𝕜 := ℝ) ogaWitnessSeq ogaWitnessTarget 2‖ = 0 := by
    have hmem2 : ogaWitnessTarget ∈ ogaSubspace (𝕜 := ℝ) ogaWitnessSeq 2 := by
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact mem_ogaSubspace_of_lt ogaWitnessSeq (by decide : 1 < 2)
      · exact mem_ogaSubspace_of_lt ogaWitnessSeq (by decide : 0 < 2)
    rw [ogaResidual, ogaApprox_eq_self_of_mem hmem2, sub_self, norm_zero]
  exact ⟨hr0, hr1, hr2⟩

/- Explicit normalization weight for `[a, b] = [0, 1]` and pole `p = -1`:
`rationalDictWeight 0 1 (-1) = Real.sqrt 2`. -/
private theorem rationalDictWeight_unit_witness :
    rationalDictWeight 0 1 (-1) = Real.sqrt 2 := by
  rw [rationalDictWeight]
  have hnum : (1 / ((0 : ℝ) - (-1)) - 1 / ((1 : ℝ) - (-1))) = 2⁻¹ := by norm_num
  rw [hnum, Real.sqrt_inv, inv_inv]

/- Concrete unit $L^2([0, 1])$ norm witness for `rationalDictAtom 0 1 (-1)`. -/
private theorem norm_toLp_rationalDictAtom_unit_witness :
    ‖ContinuousMap.toLp 2 ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ℝ
      (rationalDictAtom 0 1 (-1) (by norm_num))‖ = 1 :=
  norm_toLp_rationalDictAtom_eq_one (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)

/- Constant single-atom dictionary sequence `g _ = rationalDictAtom 0 1 (-1)` on
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
private noncomputable def unitPoleAtomSeq : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) :=
  fun _ ↦ rationalDictAtom 0 1 (-1) (by norm_num)

/- Uniform best approximation `(4 / (3 * √2)) • g₀ = z ↦ 4 / (3 * (z + 1))` to the constant
function `1` on `[0, 1]`. -/
private noncomputable def uniformWitnessBest : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (4 / (3 * Real.sqrt 2)) • rationalDictAtom 0 1 (-1) (by norm_num)

/- $L^2([0, 1])$ OGA approximant `(√2 * log 2) • g₀ = z ↦ 2 * log 2 / (z + 1)` to the constant
function `1` on `[0, 1]`. -/
private noncomputable def uniformWitnessOGA : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (Real.sqrt 2 * Real.log 2) • rationalDictAtom 0 1 (-1) (by norm_num)

private lemma rationalDictAtom_unit_apply (z : Set.Icc (0 : ℝ) 1) :
    rationalDictAtom 0 1 (-1) (by norm_num) z = Real.sqrt 2 * (z.1 + 1)⁻¹ := by
  rw [rationalDictAtom_apply, rationalDictWeight_unit_witness, poleRat]
  simp [sub_neg_eq_add]

/- The continuous function `uniformWitnessOGA` realizes the $1$-step $L^2([0, 1])$-OGA
projection of `1` onto `span {rationalDictAtom 0 1 (-1)}`. -/
private theorem uniformWitnessOGA_toLp_eq_ogaApprox :
    ContinuousMap.toLp 2 ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ℝ
      uniformWitnessOGA =
    ogaApprox (𝕜 := ℝ)
      (ContinuousMap.toLp 2 ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ℝ ∘
        unitPoleAtomSeq)
      (ContinuousMap.toLp 2 ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) ℝ
        (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) 1 := by
  let μ : Measure (Set.Icc (0 : ℝ) 1) := (volume : Measure ℝ).comap Subtype.val
  let toL2 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    ContinuousMap.toLp 2 μ ℝ
  let g0 := rationalDictAtom 0 1 (-1) (by norm_num)
  symm
  refine eq_ogaApprox_of_mem_of_inner_eq_zero ?_ ?_
  · rw [uniformWitnessOGA, map_smul]
    exact Submodule.smul_mem _ _
      (mem_ogaSubspace_of_lt (toL2 ∘ unitPoleAtomSeq) (by decide : 0 < 1))
  · intro w hw
    have hspan : ogaSubspace (𝕜 := ℝ) (toL2 ∘ unitPoleAtomSeq) 1 = ℝ ∙ toL2 g0 := by
      have hIio : Set.Iio 1 = {0} := by ext; simp
      rw [ogaSubspace, hIio, Set.image_singleton]
      rfl
    rw [hspan, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_smul_right, inner_sub_left]
    have hinner1 : ⟪toL2 (1 : C(Set.Icc (0 : ℝ) 1, ℝ)), toL2 g0⟫_ℝ =
        Real.sqrt 2 * Real.log 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun z : Set.Icc (0 : ℝ) 1 ↦
          ⟪(toL2 (1 : C(Set.Icc (0 : ℝ) 1, ℝ))) z, (toL2 g0) z⟫_ℝ) =ᵐ[μ]
          fun z : Set.Icc (0 : ℝ) 1 ↦ Real.sqrt 2 * (z.1 + 1)⁻¹ := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
          (1 : C(Set.Icc (0 : ℝ) 1, ℝ)),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g0] with z hz1 hzg
        rw [hz1, hzg]
        simpa [RCLike.inner_apply, g0] using rationalDictAtom_unit_apply z
      rw [integral_congr_ae hae, integral_const_mul,
        integral_subtype_comap measurableSet_Icc (fun z : ℝ ↦ (z + 1)⁻¹),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x⁻¹) 1,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 0 + 1) (by norm_num : (0 : ℝ) < 1 + 1)]
      norm_num
    have hnorm1 : ⟪toL2 g0, toL2 g0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_toLp_rationalDictAtom_unit_witness, one_pow]
    have hinner2 : ⟪toL2 uniformWitnessOGA, toL2 g0⟫_ℝ = Real.sqrt 2 * Real.log 2 := by
      rw [uniformWitnessOGA, map_smul, inner_smul_left, hnorm1]
      simp
    dsimp only [toL2] at hinner1 hinner2
    rw [hinner1, hinner2, sub_self, mul_zero]

/- `uniformWitnessBest` is a uniform best approximation to `1` in `ogaSubspace unitPoleAtomSeq 1`
with uniform error `1 / 3`. -/
private theorem uniformWitnessBest_mem_metricProjSet :
    uniformWitnessBest ∈
      NormedSpace.metricProjSet
        (ogaSubspace (𝕜 := ℝ) unitPoleAtomSeq 1 : Set C(Set.Icc (0 : ℝ) 1, ℝ)) 1 ∧
      ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessBest‖ = 1 / 3 := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hval : ∀ z : Set.Icc (0 : ℝ) 1,
      ((1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessBest) z = 1 - 4 / (3 * (z.1 + 1)) := by
    intro z
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, uniformWitnessBest,
      ContinuousMap.smul_apply, smul_eq_mul, rationalDictAtom_unit_apply]
    field_simp [hsqrt_pos.ne']
  have hnorm_best : ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessBest‖ = 1 / 3 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (by norm_num)]
      intro z
      rw [Real.norm_eq_abs, hval z, abs_le]
      have hz0 : (0 : ℝ) ≤ z.1 := z.2.1
      have hz1 : z.1 ≤ 1 := z.2.2
      have hpos : (0 : ℝ) < 3 * (z.1 + 1) := by linarith
      have hlo : (2 : ℝ) / 3 ≤ 4 / (3 * (z.1 + 1)) := (le_div_iff₀ hpos).mpr (by linarith)
      have hhi : 4 / (3 * (z.1 + 1)) ≤ 4 / 3 := (div_le_iff₀ hpos).mpr (by linarith)
      constructor <;> linarith
    · have h0 := ((1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessBest).norm_coe_le_norm
        ⟨0, by norm_num, by norm_num⟩
      rw [hval ⟨0, by norm_num, by norm_num⟩, Real.norm_eq_abs] at h0
      norm_num at h0
      exact h0
  refine ⟨?_, hnorm_best⟩
  have hne : (ogaSubspace (𝕜 := ℝ) unitPoleAtomSeq 1 : Set C(Set.Icc (0 : ℝ) 1, ℝ)).Nonempty :=
    ⟨0, (ogaSubspace (𝕜 := ℝ) unitPoleAtomSeq 1).zero_mem⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne]
  refine ⟨Submodule.smul_mem _ _ (mem_ogaSubspace_of_lt unitPoleAtomSeq (by decide : 0 < 1)),
    fun ψ hψ ↦ ?_⟩
  have hspan : ogaSubspace (𝕜 := ℝ) unitPoleAtomSeq 1 =
      ℝ ∙ rationalDictAtom 0 1 (-1) (by norm_num) := by
    have hIio : Set.Iio 1 = {0} := by ext; simp
    simp [ogaSubspace, hIio, unitPoleAtomSeq]
  rw [hspan, SetLike.mem_coe, Submodule.mem_span_singleton] at hψ
  obtain ⟨c, rfl⟩ := hψ
  rw [hnorm_best]
  by_cases hc : c * Real.sqrt 2 ≤ 4 / 3
  · have h1 := ((1 : C(Set.Icc (0 : ℝ) 1, ℝ)) -
        c • rationalDictAtom 0 1 (-1) (by norm_num)).norm_coe_le_norm
      ⟨1, by norm_num, by norm_num⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      smul_eq_mul, rationalDictAtom_unit_apply, Real.norm_eq_abs] at h1
    have hlow : (1 : ℝ) / 3 ≤ 1 - c * (Real.sqrt 2 * ((1 : ℝ) + 1)⁻¹) := by linarith
    exact hlow.trans ((le_abs_self _).trans h1)
  · push Not at hc
    have h0 := ((1 : C(Set.Icc (0 : ℝ) 1, ℝ)) -
        c • rationalDictAtom 0 1 (-1) (by norm_num)).norm_coe_le_norm
      ⟨0, by norm_num, by norm_num⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      smul_eq_mul, rationalDictAtom_unit_apply, Real.norm_eq_abs] at h0
    have hlow : (1 : ℝ) / 3 ≤ c * (Real.sqrt 2 * ((0 : ℝ) + 1)⁻¹) - 1 := by linarith
    exact hlow.trans ((neg_le_abs _).trans' (by linarith) |>.trans h0)

/- Strict uniform-norm improvement witness on `C(Set.Icc (0 : ℝ) 1, ℝ)`: the uniform best
approximant `uniformWitnessBest` achieves strictly smaller uniform error than the $L^2$-OGA
approximant `uniformWitnessOGA` (`1 / 3 < 2 * log 2 - 1`). -/
private theorem norm_sub_uniformWitnessBest_lt_oga :
    ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessBest‖ <
      ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessOGA‖ := by
  rw [uniformWitnessBest_mem_metricProjSet.2]
  have hexp : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hlog : (2 : ℝ) / 3 < Real.log 2 := by
    have hlt : (2 : ℝ) < Real.log 8 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have h0 := ((1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - uniformWitnessOGA).norm_coe_le_norm
    ⟨0, by norm_num, by norm_num⟩
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, uniformWitnessOGA,
    ContinuousMap.smul_apply, smul_eq_mul, rationalDictAtom_unit_apply, Real.norm_eq_abs] at h0
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0_eval : 1 - Real.sqrt 2 * Real.log 2 * (Real.sqrt 2 * ((0 : ℝ) + 1)⁻¹) =
      1 - 2 * Real.log 2 := by
    calc 1 - Real.sqrt 2 * Real.log 2 * (Real.sqrt 2 * ((0 : ℝ) + 1)⁻¹)
        = 1 - (Real.sqrt 2 * Real.sqrt 2) * Real.log 2 := by ring
      _ = 1 - 2 * Real.log 2 := by rw [hsqrt_sq]
  rw [h0_eval] at h0
  have hgap : (1 : ℝ) / 3 < 2 * Real.log 2 - 1 := by linarith
  exact hgap.trans_le ((neg_le_abs _).trans' (by linarith) |>.trans h0)

end Witnesses

end PaperLib.Approximation
