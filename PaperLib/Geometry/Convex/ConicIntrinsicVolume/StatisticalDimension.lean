/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Statistical Dimension of Closed Convex Cones

This module defines the statistical dimension $\Delta(C)$ (`ProperCone.statisticalDimension`) of a
closed convex cone $C$ in a finite-dimensional real inner product space $E$ and establishes its
core analytic and geometric properties:

1. **Definition and basic bounds**: $\Delta(C) := \sum_{j=0}^{\dim E} j \, \upsilon_j(C)$, with
   $0 \le \Delta(C) \le \dim E$.
2. **Gauss–Bonnet polarity duality**: $\Delta(C) + \Delta(C^\circ) = \dim E$.
3. **Gaussian squared-projection representation and monotonicity**:
   $\Delta(C) = \int_E \|\Pi_C(z)\|^2 \, d\gamma_E(z)$, yielding monotonicity
   $C_1 \le C_2 \implies \Delta(C_1) \le \Delta(C_2)$.
4. **Subspaces, orthogonal invariance, and concrete evaluations**: $\Delta(L) = \dim L$ for every
   linear subspace $L \subseteq E$, invariance under linear isometric equivalences, and exact
   values for $\mathbb{R}_{\ge 0}^n$, `ProperCone.planarRay`, and `ProperCone.planarHalfspace`.

## Main definitions

- `ProperCone.statisticalDimension`: the statistical dimension
  $\Delta(C) = \sum_{j=0}^{\dim E} j \, \upsilon_j(C)$ of a proper cone `C : ProperCone ℝ E`.

## Main results

- `ProperCone.statisticalDimension_nonneg`, `ProperCone.statisticalDimension_le_finrank`:
  basic bounds $0 \le \Delta(C) \le \dim E$.
- `ProperCone.statisticalDimension_add_polar`: Gauss–Bonnet polarity duality
  $\Delta(C) + \Delta(C^\circ) = \dim E$.
- `ProperCone.statisticalDimension_ofSubmodule`, `ProperCone.statisticalDimension_bot`,
  `ProperCone.statisticalDimension_top`: exact evaluation on linear subspaces, `⊥`, and `⊤`.
- `ProperCone.statisticalDimension_eq_integral_norm_sq_proj`: Gaussian squared-projection formula
  $\Delta(C) = \int_E \|\Pi_C(z)\|^2 \, d\gamma_E(z)$.
- `ProperCone.statisticalDimension_mono`: monotonicity under cone inclusion.
- `ProperCone.statisticalDimension_map_linearIsometryEquiv`,
  `ProperCone.statisticalDimension_comap_linearIsometryEquiv`: invariance under linear isometric
  equivalences.
- `ProperCone.statisticalDimension_nonnegOrthant`, `ProperCone.statisticalDimension_planarRay`,
  `ProperCone.statisticalDimension_planarHalfspace`: exact evaluations for the nonnegative
  orthant, planar ray, and planar halfspace.

## References

- D. Amelunxen, M. Lotz, M. B. McCoy, and J. A. Tropp, *Living on the edge: phase transitions in
  convex programs with random data*, Information and Inference **3** (2014), no. 3, 224–294,
  doi:10.1093/imaiai/iau005.
- M. B. McCoy and J. A. Tropp, *From Steiner formulas for cones to concentration of intrinsic
  volumes*, Discrete & Computational Geometry **51** (2014), no. 4, 926–963,
  doi:10.1007/s00454-014-9595-4.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded edition, Cambridge
  University Press, Cambridge, 2014, doi:10.1017/CBO9781139003858.
- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd edition, Cambridge University
  Press, Cambridge, 2004, doi:10.1017/CBO9780511617331.

## Tags

convex cone, conic intrinsic volume, statistical dimension, Gaussian projection, Gauss–Bonnet
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProperCone

section StatisticalDimensionBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **statistical dimension** $\Delta(C) = \sum_{j=0}^{\dim E} j\,\upsilon_j(C)$ of a
proper cone `C : ProperCone ℝ E` in a finite-dimensional real inner product space. -/
@[expose] noncomputable def statisticalDimension (C : ProperCone ℝ E) : ℝ :=
  ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (j : ℝ) * C.conicIntrinsicVolume j

/-- Unfolding identity for `ProperCone.statisticalDimension`. -/
theorem statisticalDimension_def (C : ProperCone ℝ E) :
    C.statisticalDimension =
      ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (j : ℝ) * C.conicIntrinsicVolume j :=
  rfl

/-- The statistical dimension of any proper cone is nonnegative. -/
theorem statisticalDimension_nonneg (C : ProperCone ℝ E) : 0 ≤ C.statisticalDimension := by
  rw [statisticalDimension_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (C.conicIntrinsicVolume_nonneg j)

/-- The statistical dimension of any proper cone in `E` is at most `Module.finrank ℝ E`. -/
theorem statisticalDimension_le_finrank (C : ProperCone ℝ E) :
    C.statisticalDimension ≤ Module.finrank ℝ E := by
  rw [statisticalDimension_def]
  calc
    ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (j : ℝ) * C.conicIntrinsicVolume j
      ≤ ∑ j ∈ Finset.range (Module.finrank ℝ E + 1),
          (Module.finrank ℝ E : ℝ) * C.conicIntrinsicVolume j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : (j : ℝ) ≤ Module.finrank ℝ E :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        exact mul_le_mul_of_nonneg_right hj_le (C.conicIntrinsicVolume_nonneg j)
    _ = (Module.finrank ℝ E : ℝ) := by
        rw [← Finset.mul_sum, C.sum_conicIntrinsicVolume, mul_one]

/-- **Gauss–Bonnet duality for statistical dimension**: for every proper cone `C : ProperCone ℝ E`,
`Δ(C) + Δ(C°) = Module.finrank ℝ E`. -/
theorem statisticalDimension_add_polar (C : ProperCone ℝ E) :
    C.statisticalDimension + C.polar.statisticalDimension = Module.finrank ℝ E := by
  let d : ℕ := Module.finrank ℝ E
  rw [statisticalDimension_def, statisticalDimension_def]
  have hpol :
      ∑ j ∈ Finset.range (d + 1), (j : ℝ) * C.polar.conicIntrinsicVolume j =
        ∑ j ∈ Finset.range (d + 1), ((d - j : ℕ) : ℝ) * C.conicIntrinsicVolume j := by
    rw [← Finset.sum_range_reflect (fun j ↦ (j : ℝ) * C.polar.conicIntrinsicVolume j) (d + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show d + 1 - 1 - j = d - j by omega, C.conicIntrinsicVolume_polar (by omega),
      Nat.sub_sub_self hj_le]
  rw [hpol, ← Finset.sum_add_distrib]
  calc
    ∑ j ∈ Finset.range (d + 1),
        ((j : ℝ) * C.conicIntrinsicVolume j + ((d - j : ℕ) : ℝ) * C.conicIntrinsicVolume j)
      = ∑ j ∈ Finset.range (d + 1), (d : ℝ) * C.conicIntrinsicVolume j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.cast_sub hj_le]; ring
    _ = d := by rw [← Finset.mul_sum, C.sum_conicIntrinsicVolume, mul_one]

/-- The statistical dimension of a linear subspace `L` coincides with `Module.finrank ℝ L`. -/
@[simp]
theorem statisticalDimension_ofSubmodule (L : Submodule ℝ E) :
    (ofSubmodule L).statisticalDimension = Module.finrank ℝ L := by
  rw [statisticalDimension_def]
  have hmem : Module.finrank ℝ L ∈ Finset.range (Module.finrank ℝ E + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le L))
  rw [Finset.sum_eq_single (Module.finrank ℝ L)]
  · simp only [conicIntrinsicVolume_ofSubmodule, ↓reduceIte, mul_one]
  · intro j _ hj
    simp only [conicIntrinsicVolume_ofSubmodule, hj, ↓reduceIte, mul_zero]
  · exact fun h ↦ absurd hmem h

/-- The statistical dimension of `⊥` is `0`. -/
@[simp]
theorem statisticalDimension_bot : (⊥ : ProperCone ℝ E).statisticalDimension = 0 := by
  have hbot : (⊥ : ProperCone ℝ E) = ofSubmodule ⊥ := by ext x; rfl
  rw [hbot, statisticalDimension_ofSubmodule, finrank_bot, Nat.cast_zero]

/-- The statistical dimension of `⊤` is `Module.finrank ℝ E`. -/
@[simp]
theorem statisticalDimension_top :
    (⊤ : ProperCone ℝ E).statisticalDimension = Module.finrank ℝ E := by
  have htop : (⊤ : ProperCone ℝ E) = ofSubmodule ⊤ := by ext x; rfl
  rw [htop, statisticalDimension_ofSubmodule, finrank_top]

end StatisticalDimensionBasic

section GaussianIdentityAndMono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_sq_stdGaussian :
    Integrable (fun z : E ↦ ‖z‖ ^ 2) (ProbabilityTheory.stdGaussian E) := by
  have hmem : MemLp (id : E → E) 2 (ProbabilityTheory.stdGaussian E) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  simpa only [id_eq] using hmem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)

private lemma integrable_norm_sq_proj_stdGaussian (C : ProperCone ℝ E) :
    Integrable (fun z : E ↦ ‖C.proj z‖ ^ 2) (ProbabilityTheory.stdGaussian E) := by
  refine (integrable_norm_sq_stdGaussian (E := E)).mono'
    ((C.continuous_proj.norm.pow 2).measurable.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), C.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq z]
  linarith [sq_nonneg ‖C.polar.proj z‖]

private lemma integrable_id_chiSquaredMeasure_nat (k : ℕ) :
    Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
    exact integrable_dirac (by norm_num)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk_pos 1).mpr
      (by linarith)
    refine h1.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hk_pos] with x _
    exact Real.rpow_one x

/-- **Gaussian projection representation**: the statistical dimension of `C` equals the
expected squared norm of the metric projection `C.proj z` under `stdGaussian E`. -/
theorem statisticalDimension_eq_integral_norm_sq_proj (C : ProperCone ℝ E) :
    C.statisticalDimension = ∫ z : E, ‖C.proj z‖ ^ 2 ∂(ProbabilityTheory.stdGaussian E) := by
  let d : ℕ := Module.finrank ℝ E
  let Φ : E → ℝ × ℝ := fun z ↦ (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2)
  have hΦ_meas : Measurable Φ :=
    ((C.continuous_proj.norm.pow 2).measurable).prodMk
      ((C.polar.continuous_proj.norm.pow 2).measurable)
  let ν : ℕ → Measure (ℝ × ℝ) := fun k ↦
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure ((d - k : ℕ) : ℝ))
  have hsum_int : ∀ k ∈ Finset.range (d + 1),
      Integrable (fun p : ℝ × ℝ ↦ p.1) (ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k) := by
    intro k _
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (d - k))
    exact ((integrable_id_chiSquaredMeasure_nat k).comp_fst
      (ν := TauCeti.Probability.chiSquaredMeasure ((d - k : ℕ) : ℝ))).smul_measure
      ENNReal.ofReal_ne_top
  have hterm_val : ∀ k : ℕ, ∫ p : ℝ × ℝ, p.1 ∂(ν k) = (k : ℝ) := fun k ↦ by
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (d - k))
    dsimp only [ν]
    rw [show (fun p : ℝ × ℝ ↦ p.1) = (fun p : ℝ × ℝ ↦ p.1 * (1 : ℝ)) from
        funext fun p ↦ (mul_one p.1).symm,
      integral_prod_mul (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)),
      TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg k),
      integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]
  calc
    C.statisticalDimension
      = ∑ k ∈ Finset.range (d + 1), (k : ℝ) * C.conicIntrinsicVolume k := rfl
    _ = ∑ k ∈ Finset.range (d + 1), C.conicIntrinsicVolume k * ∫ p : ℝ × ℝ, p.1 ∂(ν k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hterm_val k, mul_comm]
    _ = ∑ k ∈ Finset.range (d + 1),
          ∫ p : ℝ × ℝ, p.1 ∂(ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal (C.conicIntrinsicVolume_nonneg k)]
    _ = ∫ p : ℝ × ℝ, p.1 ∂(∑ k ∈ Finset.range (d + 1),
          ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k) :=
        (MeasureTheory.integral_finsetSum_measure hsum_int).symm
    _ = ∫ p : ℝ × ℝ, p.1 ∂((ProbabilityTheory.stdGaussian E).map Φ) := by
        rw [← C.map_norm_sq_proj_prod_polar_proj_stdGaussian]
    _ = ∫ z : E, ‖C.proj z‖ ^ 2 ∂(ProbabilityTheory.stdGaussian E) :=
        integral_map hΦ_meas.aemeasurable continuous_fst.aestronglyMeasurable

/-- **Monotonicity of statistical dimension**: if `C₁ ≤ C₂`, then
`C₁.statisticalDimension ≤ C₂.statisticalDimension`. -/
@[gcongr]
theorem statisticalDimension_mono {C₁ C₂ : ProperCone ℝ E} (h : C₁ ≤ C₂) :
    C₁.statisticalDimension ≤ C₂.statisticalDimension := by
  rw [C₁.statisticalDimension_eq_integral_norm_sq_proj,
    C₂.statisticalDimension_eq_integral_norm_sq_proj]
  refine integral_mono (integrable_norm_sq_proj_stdGaussian C₁)
    (integrable_norm_sq_proj_stdGaussian C₂) fun z ↦ ?_
  have hdist : ‖z - C₂.proj z‖ ≤ ‖z - C₁.proj z‖ := by
    rw [C₂.norm_sub_proj_eq_iInf]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨C₁.proj z, h (C₁.proj_mem z)⟩ : (C₂ : Set E))
  have hsq : ‖z - C₂.proj z‖ ^ 2 ≤ ‖z - C₁.proj z‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (z - C₂.proj z), norm_nonneg (z - C₁.proj z)]) hdist
  have hz₁ := C₁.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq z
  have hz₂ := C₂.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq z
  rw [show C₁.polar.proj z = z - C₁.proj z from
    eq_sub_of_add_eq' (C₁.add_polar_proj_eq_self z)] at hz₁
  rw [show C₂.polar.proj z = z - C₂.proj z from
    eq_sub_of_add_eq' (C₂.add_polar_proj_eq_self z)] at hz₂
  linarith

end GaussianIdentityAndMono

section LinearIsometryEquivInvariance

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Pushing a proper cone forward along a linear isometric equivalence preserves statistical
dimension. -/
theorem statisticalDimension_map_linearIsometryEquiv (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) :
    (C.map (e : E →L[ℝ] F)).statisticalDimension = C.statisticalDimension := by
  rw [statisticalDimension_def, statisticalDimension_def, e.toLinearEquiv.finrank_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [conicIntrinsicVolume_map_linearIsometryEquiv]

/-- Pulling a proper cone back along a linear isometric equivalence preserves statistical
dimension. -/
theorem statisticalDimension_comap_linearIsometryEquiv (C : ProperCone ℝ F) (e : E ≃ₗᵢ[ℝ] F) :
    (C.comap (e : E →L[ℝ] F)).statisticalDimension = C.statisticalDimension := by
  rw [statisticalDimension_def, statisticalDimension_def, e.toLinearEquiv.finrank_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [conicIntrinsicVolume_comap_linearIsometryEquiv]

end LinearIsometryEquivInvariance

section Examples

/-- Exact evaluation: the statistical dimension of the nonnegative orthant `ℝ₊ⁿ` equals `n / 2`. -/
theorem statisticalDimension_nonnegOrthant (n : ℕ) :
    (nonnegOrthant (Fin n)).statisticalDimension = (n : ℝ) / 2 := by
  have hpol : (nonnegOrthant (Fin n)).polar =
      (nonnegOrthant (Fin n)).map
        ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    let C : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) := nonnegOrthant (Fin n)
    let negE : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.neg ℝ
    ext x
    rw [mem_polar_iff_neg_mem_innerDual, (isSelfDual_nonnegOrthant (Fin n)).innerDual_eq]
    have hcl : IsClosed (negE '' (C : Set (EuclideanSpace ℝ (Fin n)))) :=
      negE.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp C.isClosed
    have himg : (C.toPointedCone.map
          ((negE : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
        Set (EuclideanSpace ℝ (Fin n))) =
        negE '' (C : Set (EuclideanSpace ℝ (Fin n))) := rfl
    rw [mem_map, PointedCone.mem_closure, himg, hcl.closure_eq]
    refine ⟨fun hx ↦ ⟨-x, hx, by simp [negE]⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    change -(-y) ∈ C
    rwa [neg_neg]
  have hpol_dim : (nonnegOrthant (Fin n)).polar.statisticalDimension =
      (nonnegOrthant (Fin n)).statisticalDimension := by
    rw [hpol]
    exact statisticalDimension_map_linearIsometryEquiv _ (LinearIsometryEquiv.neg ℝ)
  have hadd := (nonnegOrthant (Fin n)).statisticalDimension_add_polar
  rw [hpol_dim, finrank_euclideanSpace_fin] at hadd
  linarith

/-- Exact evaluation: the statistical dimension of `ProperCone.planarRay` is `1 / 2`. -/
theorem statisticalDimension_planarRay : planarRay.statisticalDimension = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := conicIntrinsicVolume_planarRay
  rw [statisticalDimension_def, finrank_euclideanSpace_fin, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  norm_num

/-- Exact evaluation: the statistical dimension of `ProperCone.planarHalfspace` is `3 / 2`. -/
theorem statisticalDimension_planarHalfspace : planarHalfspace.statisticalDimension = 3 / 2 := by
  obtain ⟨h0, h1, h2⟩ := conicIntrinsicVolume_planarHalfspace
  rw [statisticalDimension_def, finrank_euclideanSpace_fin, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  norm_num

end Examples

end ProperCone

end
