module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Continuity, Compact-to-Strong Convergence, and Inner-Product Weak Limits

This module establishes the weak-topology operator interface used in one-dimensional weighted
Sobolev compact embeddings:

1. **Weak continuity of bounded linear operators and functionals**: every continuous linear map
   `T : E →L[𝕜] F` preserves weak convergence
   (`PaperLib.ContinuousLinearMap.tendsto_toWeakSpace_comp`), and every continuous linear
   functional `ℓ : StrongDual 𝕜 E` sends weakly convergent filters to convergent scalar filters
   (`PaperLib.ContinuousLinearMap.tendsto_apply_of_tendsto_toWeakSpace`).
2. **Compact operators upgrade weak convergence to strong convergence**: a compact continuous linear
   operator maps every norm-bounded weakly convergent filter
   (`PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace_of_isBounded`) and every weakly
   convergent sequence (`PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace`) to a
   norm-convergent family.
3. **Weak convergence of inner products**: in any real or complex inner product space, weak
   convergence implies convergence of inner products against any fixed test vector in either slot
   (`PaperLib.InnerProductSpace.tendsto_inner_left_of_tendsto_toWeakSpace` and
   `PaperLib.InnerProductSpace.tendsto_inner_right_of_tendsto_toWeakSpace`).
4. **Infinite-dimensional `ℓ²(ℕ)` witness and sharpness**:
   `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM` is a compact diagonal operator on
   `lp (fun _ : ℕ ↦ ℝ) 2`
   (`PaperLib.WeightedSobolevInterval.isCompactOperator_lpTwoDiagInvCLM`) mapping the weakly null
   orthonormal sequence `lp.single 2 n 1` strongly to `0`
   (`PaperLib.WeightedSobolevInterval.tendsto_lpTwoDiagInvCLM_single`), whereas the identity on
   `lp (fun _ : ℕ ↦ ℝ) 2` is not compact
   (`PaperLib.WeightedSobolevInterval.not_isCompactOperator_id_lpTwo`) and `lp.single 2 n 1` fails
   to converge strongly to `0`
   (`PaperLib.WeightedSobolevInterval.not_tendsto_id_lpTwo_single`).

## Main declarations

* `PaperLib.ContinuousLinearMap.tendsto_toWeakSpace_comp`,
  `PaperLib.ContinuousLinearMap.tendsto_apply_of_tendsto_toWeakSpace`
* `PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace_of_isBounded`,
  `PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace`
* `PaperLib.InnerProductSpace.tendsto_inner_left_of_tendsto_toWeakSpace`,
  `PaperLib.InnerProductSpace.tendsto_inner_right_of_tendsto_toWeakSpace`
* `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM`,
  `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM_apply`,
  `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM_single`,
  `PaperLib.WeightedSobolevInterval.isCompactOperator_lpTwoDiagInvCLM`,
  `PaperLib.WeightedSobolevInterval.tendsto_lpTwoDiagInvCLM_single`,
  `PaperLib.WeightedSobolevInterval.not_isCompactOperator_id_lpTwo`,
  `PaperLib.WeightedSobolevInterval.not_tendsto_id_lpTwo_single`
-/

public section

namespace PaperLib

open Filter Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### Weak continuity of continuous linear maps and functionals -/

namespace ContinuousLinearMap

section WeakContinuity

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- Every continuous linear map `T : E →L[𝕜] F` is weakly continuous, i.e., preserves convergence
in `WeakSpace` along any filter. -/
theorem tendsto_toWeakSpace_comp {α : Type*} {l : Filter α} (T : E →L[𝕜] F) {u : α → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 F (T (u n))) l (𝓝 (toWeakSpace 𝕜 F (T x))) :=
  ((WeakSpace.map T).continuous.tendsto (toWeakSpace 𝕜 E x)).comp hu

/-- Every continuous linear functional `ℓ : StrongDual 𝕜 E` maps a weakly convergent filter to a
convergent scalar filter. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {α : Type*} {l : Filter α} (ℓ : StrongDual 𝕜 E)
    {u : α → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ ℓ (u n)) l (𝓝 (ℓ x)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu ℓ

end WeakContinuity

end ContinuousLinearMap

/-! ### Compact operators convert weak convergence to strong convergence -/

namespace IsCompactOperator

section CompactWeakStrong

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A compact continuous linear operator `T : E →L[𝕜] F` sends any norm-bounded weakly convergent
filter `u ⇀ x` to a strongly convergent filter `T (u n) → T x` in `F`. -/
theorem tendsto_of_tendsto_toWeakSpace_of_isBounded {α : Type*} {l : Filter α} {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) {u : α → E} (hbdd : Bornology.IsBounded (range u)) {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ T (u n)) l (𝓝 (T x)) := by
  obtain ⟨K, hK, hTK⟩ := hT.image_subset_compact_of_bounded (f := T.toLinearMap) hbdd
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK
    (Eventually.of_forall fun n ↦ hTK ⟨u n, mem_range_self n, rfl⟩)
    (ContinuousLinearMap.tendsto_toWeakSpace_comp T hu)

/-- Sequence specialization: a compact continuous linear operator `T : E →L[𝕜] F` sends every
weakly convergent sequence `u n ⇀ x` to a strongly convergent sequence `T (u n) → T x` in `F`. -/
theorem tendsto_of_tendsto_toWeakSpace {T : E →L[𝕜] F} (hT : IsCompactOperator T) {u : ℕ → E}
    {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T x)) :=
  IsCompactOperator.tendsto_of_tendsto_toWeakSpace_of_isBounded
    hT hu.isBounded_range_of_toWeakSpace hu

end CompactWeakStrong

end IsCompactOperator

/-! ### Weak convergence of inner products -/

namespace InnerProductSpace

section InnerWeak

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Weak convergence `u ⇀ x` in a real or complex inner product space implies convergence of inner
products `⟪y, u n⟫_𝕜 → ⟪y, x⟫_𝕜` for any fixed `y : E`. -/
theorem tendsto_inner_right_of_tendsto_toWeakSpace {α : Type*} {l : Filter α} {u : α → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) (y : E) :
    Tendsto (fun n ↦ ⟪y, u n⟫_𝕜) l (𝓝 ⟪y, x⟫_𝕜) := by
  simpa only [innerSL_apply_apply] using
    ContinuousLinearMap.tendsto_apply_of_tendsto_toWeakSpace (innerSL 𝕜 y) hu

/-- Weak convergence `u ⇀ x` in a real or complex inner product space implies convergence of inner
products `⟪u n, y⟫_𝕜 → ⟪x, y⟫_𝕜` for any fixed `y : E`. -/
theorem tendsto_inner_left_of_tendsto_toWeakSpace {α : Type*} {l : Filter α} {u : α → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) l (𝓝 (toWeakSpace 𝕜 E x))) (y : E) :
    Tendsto (fun n ↦ ⟪u n, y⟫_𝕜) l (𝓝 ⟪x, y⟫_𝕜) := by
  have h := (continuous_star.tendsto ⟪y, x⟫_𝕜).comp
    (tendsto_inner_right_of_tendsto_toWeakSpace hu y)
  simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using h

end InnerWeak

end InnerProductSpace

/-! ### Active infinite-dimensional witnesses and sharpness counterexamples on `ℓ²(ℕ)` -/

namespace WeightedSobolevInterval

/-- Compact diagonal multiplier `(x_n) ↦ ((n + 1 : ℝ)⁻¹ * x_n)` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def lpTwoDiagInvCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

/-- Coordinatewise action of `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM`. -/
@[simp, grind =]
theorem lpTwoDiagInvCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    lpTwoDiagInvCLM x n = ((n : ℝ) + 1)⁻¹ * x n :=
  lp.diagonalCLM_apply _ x n

/-- Action of `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM` on a standard unit coordinate
vector. -/
@[simp, grind =]
theorem lpTwoDiagInvCLM_single (n : ℕ) (a : ℝ) :
    lpTwoDiagInvCLM (lp.single 2 n a) = lp.single 2 n (((n : ℝ) + 1)⁻¹ * a) :=
  lp.diagonalCLM_single _ n a

/-- `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM` is a compact operator on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompactOperator_lpTwoDiagInvCLM : IsCompactOperator lpTwoDiagInvCLM := by
  refine lp.isCompactOperator_diagonalCLM (p := 2) _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact hlim.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm

private lemma tendsto_toWeakSpace_lp_two_single :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm f
  have hfy (n : ℕ) : f (lp.single 2 n (1 : ℝ)) = y n := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change ⟪y, lp.single 2 n (1 : ℝ)⟫_ℝ = y n
    rw [lp.inner_single_right]
    simp
  have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp y).summable (by norm_num)
  have hsq : Tendsto (fun n : ℕ ↦ (y n) ^ 2) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hsum.tendsto_atTop_zero
  have hy0 : Tendsto (fun n : ℕ ↦ y n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [hfy, map_zero] using hy0

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, the standard basis vectors `lp.single 2 n 1` converge weakly to
`0`, and `PaperLib.WeightedSobolevInterval.lpTwoDiagInvCLM` sends them strongly to `0`. -/
theorem tendsto_lpTwoDiagInvCLM_single :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 n (1 : ℝ)))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      Tendsto (fun n : ℕ ↦ lpTwoDiagInvCLM (lp.single 2 n (1 : ℝ))) atTop (𝓝 0) :=
  ⟨tendsto_toWeakSpace_lp_two_single, by
    simpa only [map_zero] using
      IsCompactOperator.tendsto_of_tendsto_toWeakSpace
        isCompactOperator_lpTwoDiagInvCLM tendsto_toWeakSpace_lp_two_single⟩

/-- **Sharpness counterexample**: although `lp.single 2 n 1 ⇀ 0` weakly in
`lp (fun _ : ℕ ↦ ℝ) 2`, it does not converge strongly to `0`. -/
theorem not_tendsto_id_lpTwo_single :
    ¬ Tendsto (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) atTop (𝓝 0) := by
  intro hlim
  have hnorm : Tendsto (fun n : ℕ ↦ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hlim.norm
  have hconst : Tendsto (fun n : ℕ ↦ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖)
      atTop (𝓝 1) := by
    simp [lp.norm_single]
  exact one_ne_zero (tendsto_nhds_unique hconst hnorm)

/-- **Sharpness counterexample**: the identity operator on `lp (fun _ : ℕ ↦ ℝ) 2` is not
compact, demonstrating the necessity of compactness in
`PaperLib.IsCompactOperator.tendsto_of_tendsto_toWeakSpace`. -/
theorem not_isCompactOperator_id_lpTwo :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  fun hid ↦ not_tendsto_id_lpTwo_single <| by
    simpa only [ContinuousLinearMap.id_apply] using
      IsCompactOperator.tendsto_of_tendsto_toWeakSpace hid tendsto_toWeakSpace_lp_two_single

end WeightedSobolevInterval

end PaperLib
