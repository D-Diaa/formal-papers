module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Rellich–Kondrachov Compactness and Spectral Decomposition of the Neumann Laplacian

For any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), this module establishes global
Rellich–Kondrachov compactness of the Sobolev embedding `W^{1,2}(Ω) ↪ L²(Ω)`, compactness of
closures of `W^{1,2}`-bounded sets in `L²(Ω)`, and the countable orthonormal eigenbasis of the
homogeneous Neumann Laplacian on `L²(Ω)` together with its induced orthonormal Hilbert basis of
`W^{1,2}(Ω)` and Parseval gradient identities.

## Main declarations

* `TauCeti.PDE.denseRange_valueL_two`: `W1p.valueL` (`p = 2`) has dense range in `L²(Ω)` for every
  open subset `Ω` of a finite-dimensional real inner product space.
* `TauCeti.PDE.inner_w1p_eq_neumannForm_one`: the Hilbert inner product on `W^{1,2}(Ω)` equals the
  unit-shifted Neumann form `neumannForm Ω 1`.
* `TauCeti.PDE.isCompactOperator_valueL_of_isSmoothBoundedDomain`: global Rellich–Kondrachov
  compactness of `W1p.valueL : W^{1,2}(Ω) →L[ℝ] L²(Ω)` on any smooth bounded domain (`N ≥ 1`).
* `TauCeti.PDE.isCompact_closure_value_image_of_isBounded`: bounded subsets of `W^{1,2}(Ω)` have
  compact closure in `L²(Ω)`.
* `TauCeti.PDE.hilbertBasisW1pOfNeumannEigenbasis`: the rescaled eigenfunctions
  `(1 + μ_i)^{-1/2} e_i` form an orthonormal `HilbertBasis` of `W^{1,2}(Ω)`.
* `TauCeti.PDE.hasSum_mul_inner_mul_inner_gradient` and
  `TauCeti.PDE.hasSum_mul_inner_sq_norm_gradient_sq`: spectral Parseval identities for
  `⟪∇u, ∇v⟫_{L²}` and `‖∇u‖_{L²}²`.
* `TauCeti.PDE.exists_neumannEigenbasis_of_isSmoothBoundedDomain`: existence of a countable
  orthonormal eigenbasis of the homogeneous Neumann Laplacian on `L²(Ω)` with nonnegative
  eigenvalues and `W^{1,2}` Parseval identities.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Density and Hilbert inner product of `W^{1,2}(Ω)` -/

section GeneralOpen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every open set `Ω` in a finite-dimensional real inner product space, the value inclusion
`W^{1,2}(Ω) →L[ℝ] L²(Ω)` has dense range. -/
theorem denseRange_valueL_two (Ω : Opens E) :
    DenseRange (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  refine (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨(w : W1p volume Ω 2), by rw [W1p.valueL_apply, W1p0.valueL_apply]⟩

/-- The Hilbert inner product on `W^{1,2}(Ω)` equals the unit-shifted Neumann form
`neumannForm Ω 1 u v = ⟪∇u, ∇v⟫_{L²} + ⟪u, v⟫_{L²}`. -/
theorem inner_w1p_eq_neumannForm_one (Ω : Opens E) (u v : W1p volume Ω 2) :
    ⟪u, v⟫_ℝ = neumannForm Ω 1 u v := by
  have hadd := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v)
  have hu := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hv := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v
  have hval : W1p.value (u + v) = W1p.value u + W1p.value v := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  have hgrad : W1p.gradient (u + v) = W1p.gradient u + W1p.gradient v := by
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  rw [hval, hgrad, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at hadd
  rw [neumannForm_apply, one_mul]
  linarith

end GeneralOpen

/-! ### Global Rellich–Kondrachov compactness on smooth bounded domains -/

section RellichKondrachov

variable {N : ℕ}

/-- **Global Rellich–Kondrachov compactness.** On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`),
the Sobolev value embedding `W1p.valueL : W^{1,2}(Ω) →L[ℝ] L²(Ω)` is a compact linear operator. -/
theorem isCompactOperator_valueL_of_isSmoothBoundedDomain (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  obtain ⟨E, hE⟩ := exists_extensionL_of_isSmoothBoundedDomain hN hΩ
  have hloc : IsCompactOperator
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (W1p.restrictL (le_top : Ω ≤ ⊤))) :=
    W1p.isCompactOperator_valueL_restrictL hΩ.isCompact_closure (subset_univ _)
  have hfac : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) =
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (W1p.restrictL (le_top : Ω ≤ ⊤))).comp E := by
    rw [ContinuousLinearMap.comp_assoc, hE, ContinuousLinearMap.comp_id]
  rw [hfac]
  exact hloc.comp_clm E

/-- Every `W^{1,2}(Ω)`-bounded set on a smooth bounded domain (`N ≥ 1`) has compact closure in
`L²(Ω)`. -/
theorem isCompact_closure_value_image_of_isBounded (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S : Set (W1p volume Ω 2)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (W1p.value '' S)) := by
  have hcomp := isCompactOperator_valueL_of_isSmoothBoundedDomain hN hΩ
  have himg : W1p.value '' S =
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2) :
        W1p volume Ω 2 →ₗ[ℝ]
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) '' S := by
    ext y
    simp only [mem_image, ContinuousLinearMap.coe_coe, W1p.valueL_apply]
  rw [himg]
  exact hcomp.isCompact_closure_image_of_bounded hS

end RellichKondrachov

/-! ### Induced `W^{1,2}(Ω)` Hilbert basis and Parseval gradient identities -/

section SpectralBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma orthonormal_rescaled_eigenbasis {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) :
    Orthonormal ℝ (fun i ↦ (Real.sqrt (1 + μ i))⁻¹ • e i) := by
  have hpos : ∀ i, 0 < 1 + μ i := fun i ↦ by linarith [hμ i]
  have hsqpos : ∀ i, 0 < Real.sqrt (1 + μ i) := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  have hinner_e : ∀ i (v : W1p volume Ω 2),
      ⟪e i, v⟫_ℝ = (1 + μ i) * ⟪b i, W1p.value v⟫_ℝ := fun i v ↦ by
    rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul, he_eig i v, he_val i]
    ring
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hnorm_sq : ‖(Real.sqrt (1 + μ i))⁻¹ • e i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        hinner_e i (e i), he_val i, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      have hsq : Real.sqrt (1 + μ i) ^ 2 = 1 + μ i := Real.sq_sqrt (hpos i).le
      field_simp [(hsqpos i).ne']
      exact hsq.symm
    nlinarith [norm_nonneg ((Real.sqrt (1 + μ i))⁻¹ • e i)]
  · simp only [real_inner_smul_left, real_inner_smul_right, hinner_e i (e j), he_val j,
      b.orthonormal.2 hij, mul_zero]

private lemma top_le_span_rescaled_eigenbasis {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) :
    ⊤ ≤ (Submodule.span ℝ (Set.range fun i ↦
      (Real.sqrt (1 + μ i))⁻¹ • e i)).topologicalClosure := by
  have hpos : ∀ i, 0 < 1 + μ i := fun i ↦ by linarith [hμ i]
  have hsqpos : ∀ i, 0 < Real.sqrt (1 + μ i) := fun i ↦ Real.sqrt_pos.mpr (hpos i)
  have hinner_e : ∀ i (v : W1p volume Ω 2),
      ⟪e i, v⟫_ℝ = (1 + μ i) * ⟪b i, W1p.value v⟫_ℝ := fun i v ↦ by
    rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul, he_eig i v, he_val i]
    ring
  suffices h : (Submodule.span ℝ (Set.range fun i ↦
      (Real.sqrt (1 + μ i))⁻¹ • e i)).topologicalClosure = ⊤ from h.ge
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  have hb0 : ∀ i, ⟪b i, W1p.value w⟫_ℝ = 0 := fun i ↦ by
    have hfw : ⟪(Real.sqrt (1 + μ i))⁻¹ • e i, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ w).mp hw _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [real_inner_smul_left, hinner_e i w] at hfw
    have hne : (Real.sqrt (1 + μ i))⁻¹ * (1 + μ i) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hsqpos i).ne') (hpos i).ne'
    exact (mul_eq_zero.mp (by rwa [← mul_assoc] at hfw)).resolve_left hne
  have hval0 : W1p.value w = 0 := by
    apply b.repr.injective
    ext i
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply, hb0 i]
  exact W1p.ext_value (hval0.trans (by rw [← W1p.valueL_apply, map_zero]))

/-- Given an orthonormal `L²(Ω)` eigenbasis `b` with `W^{1,2}(Ω)` lifts `e` and nonnegative
Neumann eigenvalues `μ`, the rescaled eigenfunctions `(1 + μ_i)^{-1/2} e_i` form an orthonormal
`HilbertBasis` of `W^{1,2}(Ω)`. -/
def hilbertBasisW1pOfNeumannEigenbasis {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) :
    HilbertBasis ι ℝ (W1p volume Ω 2) :=
  HilbertBasis.mk
    (orthonormal_rescaled_eigenbasis Ω b e μ hμ he_val he_eig)
    (top_le_span_rescaled_eigenbasis Ω b e μ hμ he_val he_eig)

/-- Evaluation of `hilbertBasisW1pOfNeumannEigenbasis` on index `i`. -/
@[simp]
theorem hilbertBasisW1pOfNeumannEigenbasis_apply {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (i : ι) :
    hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig i =
      (Real.sqrt (1 + μ i))⁻¹ • e i := by
  rw [hilbertBasisW1pOfNeumannEigenbasis, HilbertBasis.coe_mk]

/-- Coefficient formula for `hilbertBasisW1pOfNeumannEigenbasis`:
`f.repr u i = √(1 + μ_i) * ⟪W1p.value u, b i⟫_ℝ`. -/
@[simp]
theorem hilbertBasisW1pOfNeumannEigenbasis_repr_apply {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u : W1p volume Ω 2) (i : ι) :
    (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr u i =
      Real.sqrt (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ := by
  have hpos : 0 < 1 + μ i := by linarith [hμ i]
  have hsqpos : 0 < Real.sqrt (1 + μ i) := Real.sqrt_pos.mpr hpos
  rw [HilbertBasis.repr_apply_apply, hilbertBasisW1pOfNeumannEigenbasis_apply,
    real_inner_smul_left, inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul,
    he_eig i u, he_val i, real_inner_comm (b i) (W1p.value u)]
  have hsq : Real.sqrt (1 + μ i) ^ 2 = 1 + μ i := Real.sq_sqrt hpos.le
  field_simp [hsqpos.ne']
  rw [hsq]
  ring

/-- **Bilinear Parseval gradient identity** for a Neumann eigenbasis:
`∑' i, μ_i * ⟪u, b_i⟫ * ⟪v, b_i⟫ = ⟪∇u, ∇v⟫_{L²}`. -/
theorem hasSum_mul_inner_mul_inner_gradient {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u v : W1p volume Ω 2) :
    HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ)
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  let f := hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig
  have hf := f.hasSum_inner_mul_inner u v
  have hb := b.hasSum_inner_mul_inner (W1p.value u) (W1p.value v)
  have hsub := hf.sub hb
  have hval_sum : ⟪u, v⟫_ℝ - ⟪W1p.value u, W1p.value v⟫_ℝ =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
    rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul]; ring
  rw [hval_sum] at hsub
  refine hsub.congr_fun fun i ↦ ?_
  have hfu : ⟪u, f i⟫_ℝ = Real.sqrt (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ := by
    rw [real_inner_comm, ← HilbertBasis.repr_apply_apply]
    exact hilbertBasisW1pOfNeumannEigenbasis_repr_apply Ω b e μ hμ he_val he_eig u i
  have hfv : ⟪f i, v⟫_ℝ = Real.sqrt (1 + μ i) * ⟪W1p.value v, b i⟫_ℝ := by
    rw [← HilbertBasis.repr_apply_apply]
    exact hilbertBasisW1pOfNeumannEigenbasis_repr_apply Ω b e μ hμ he_val he_eig v i
  have hcomm : ⟪b i, W1p.value v⟫_ℝ = ⟪W1p.value v, b i⟫_ℝ := real_inner_comm _ _
  have hsq : Real.sqrt (1 + μ i) * Real.sqrt (1 + μ i) = 1 + μ i :=
    Real.mul_self_sqrt (by linarith [hμ i])
  symm
  rw [hfu, hfv, hcomm]
  calc Real.sqrt (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ * (Real.sqrt (1 + μ i) * ⟪W1p.value v, b i⟫_ℝ) -
        ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ
      = (Real.sqrt (1 + μ i) * Real.sqrt (1 + μ i)) * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ -
        ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by ring
    _ = (1 + μ i) * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ -
        ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by rw [hsq]
    _ = μ i * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ := by ring

/-- **Quadratic Parseval gradient identity** for a Neumann eigenbasis:
`HasSum (fun i ↦ μ_i * ⟪u, b_i⟫²) ‖∇u‖_{L²}²`. -/
theorem hasSum_mul_inner_sq_norm_gradient_sq {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u : W1p volume Ω 2) :
    HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ ^ 2) (‖W1p.gradient u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (hasSum_mul_inner_mul_inner_gradient Ω b e μ hμ he_val he_eig u u).congr_fun fun i ↦ by
    ring

/-- **Series form of the Parseval gradient identity**:
`‖∇u‖_{L²}² = ∑' i, μ_i * ⟪u, b_i⟫²`. -/
theorem tsum_mul_inner_sq_eq_norm_gradient_sq {ι : Type*} (Ω : Opens E)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, W1p.value (e i) = b i)
    (he_eig : ∀ i (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ)
    (u : W1p volume Ω 2) :
    ∑' i, μ i * ⟪W1p.value u, b i⟫_ℝ ^ 2 = ‖W1p.gradient u‖ ^ 2 :=
  (hasSum_mul_inner_sq_norm_gradient_sq Ω b e μ hμ he_val he_eig u).tsum_eq

end SpectralBasis

/-! ### Existence of a countable Neumann eigenbasis on smooth bounded domains -/

section EigenbasisExistence

private lemma countable_of_compact_orthonormal_eigenbasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : H →L[ℝ] H} (hS : IsCompactOperator S)
    {ι : Type*} (b : HilbertBasis ι ℝ H) (κ : ι → ℝ)
    (hκ_pos : ∀ i, 0 < κ i) (hS_eig : ∀ i, S (b i) = (κ i)⁻¹ • b i) :
    Countable ι := by
  have hfin : ∀ n : ℕ, ({i : ι | κ i ≤ (n + 1 : ℝ)}).Finite := by
    intro n
    set A : Set ι := {i : ι | κ i ≤ (n + 1 : ℝ)}
    have htb : TotallyBounded (S '' (b '' A)) := by
      refine (hS.isCompact_closure_image_closedBall (1 : ℝ)).totallyBounded.subset ?_
      refine subset_trans ?_ subset_closure
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      refine ⟨b i, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, b.orthonormal.1 i]
    set ε : ℝ := (2 * (n + 1 : ℝ))⁻¹
    have hε : 0 < ε := by positivity
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb ε hε
    have hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (n + 1 : ℝ)⁻¹ < dist (S (b i)) (S (b j)) := by
      intro i hi j hj hij
      rw [dist_eq_norm, hS_eig i, hS_eig j]
      have hsq : ‖(κ i)⁻¹ • b i - (κ j)⁻¹ • b j‖ ^ 2 = (κ i)⁻¹ ^ 2 + (κ j)⁻¹ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          b.orthonormal.1 i, b.orthonormal.1 j, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hij,
          mul_zero, mul_zero, mul_zero, sub_zero, sq_abs, sq_abs]
      have hi_inv : (n + 1 : ℝ)⁻¹ ≤ (κ i)⁻¹ :=
        (inv_le_inv₀ (by positivity) (hκ_pos i)).mpr hi
      have hj_inv : (n + 1 : ℝ)⁻¹ ≤ (κ j)⁻¹ :=
        (inv_le_inv₀ (by positivity) (hκ_pos j)).mpr hj
      have hpos_inv : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have hsq_gt : ((n + 1 : ℝ)⁻¹) ^ 2 < ‖(κ i)⁻¹ • b i - (κ j)⁻¹ • b j‖ ^ 2 := by
        rw [hsq]
        nlinarith [sq_nonneg ((κ i)⁻¹ - (n + 1 : ℝ)⁻¹), sq_nonneg ((κ j)⁻¹ - (n + 1 : ℝ)⁻¹)]
      nlinarith [norm_nonneg ((κ i)⁻¹ • b i - (κ j)⁻¹ • b j)]
    have hchoose : ∀ x : A, ∃ y : t, S (b x.1) ∈ Metric.ball (y : H) ε := by
      intro x
      have hmem := ht_cov ⟨b x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
      simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨y, hy, hball⟩ := hmem
      exact ⟨⟨y, hy⟩, hball⟩
    choose g hg using hchoose
    have hginj : Function.Injective g := by
      intro x₁ x₂ hge
      by_contra hne
      have hne' : x₁.1 ≠ x₂.1 := fun h ↦ hne (Subtype.ext h)
      have hlt := hsep x₁.1 x₁.2 x₂.1 x₂.2 hne'
      have htri : dist (S (b x₁.1)) (S (b x₂.1)) < 2 * ε := by
        have h1 : dist (S (b x₁.1)) (g x₁ : H) < ε := Metric.mem_ball.mp (hg x₁)
        have h2 : dist (S (b x₂.1)) (g x₁ : H) < ε := by
          rw [hge]; exact Metric.mem_ball.mp (hg x₂)
        calc dist (S (b x₁.1)) (S (b x₂.1))
            ≤ dist (S (b x₁.1)) (g x₁ : H) + dist (g x₁ : H) (S (b x₂.1)) := dist_triangle ..
          _ = dist (S (b x₁.1)) (g x₁ : H) + dist (S (b x₂.1)) (g x₁ : H) := by
                rw [dist_comm (g x₁ : H) (S (b x₂.1))]
          _ < ε + ε := add_lt_add h1 h2
          _ = 2 * ε := by ring
      have h2ε : 2 * ε = (n + 1 : ℝ)⁻¹ := by
        dsimp only [ε]
        field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have : Finite t := ht_fin.to_subtype
    have : Finite A := Finite.of_injective g hginj
    exact Set.toFinite A
  have huniv : (Set.univ : Set ι) = ⋃ n : ℕ, {i : ι | κ i ≤ (n + 1 : ℝ)} := by
    ext i
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge (κ i)
    exact ⟨n, by linarith⟩
  have hc : (Set.univ : Set ι).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n ↦ (hfin n).countable
  exact countable_univ_iff.mp hc

/-- **Existence of a countable orthonormal Neumann eigenbasis.** On any smooth bounded domain
`Ω ⊂ ℝ^N` (`N ≥ 1`), there exist a countable index type `ι`, an orthonormal `HilbertBasis`
`b` of `L²(Ω)`, eigenfunctions `e : ι → W^{1,2}(Ω)`, and nonnegative eigenvalues `μ : ι → ℝ`
such that `W1p.value (e i) = b i`, `⟪∇(e i), ∇v⟫ = μ_i ⟪e i, v⟫` for all `v ∈ W^{1,2}(Ω)`,
and the bilinear and quadratic Parseval gradient identities hold on `W^{1,2}(Ω)`. -/
theorem exists_neumannEigenbasis_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ (ι : Type) (_ : Countable ι)
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (e : ι → W1p volume Ω 2) (μ : ι → ℝ),
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, W1p.value (e i) = b i) ∧
      (∀ i (v : W1p volume Ω 2),
        ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = μ i * ⟪W1p.value (e i), W1p.value v⟫_ℝ) ∧
      (∀ u : W1p volume Ω 2,
        HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ ^ 2) (‖W1p.gradient u‖ ^ 2)) ∧
      (∀ u v : W1p volume Ω 2,
        HasSum (fun i ↦ μ i * ⟪W1p.value u, b i⟫_ℝ * ⟪W1p.value v, b i⟫_ℝ)
          ⟪W1p.gradient u, W1p.gradient v⟫_ℝ) := by
  have hcoerc := isCoercive_neumannForm Ω one_pos
  have hcomp := isCompactOperator_valueL_of_isSmoothBoundedDomain hN hΩ
  have hdense := denseRange_valueL_two Ω
  have hsymm := neumannForm_symm Ω 1
  obtain ⟨s, b, κ, e, hb, hκ_pos, _, he_val, he_eig, hsum⟩ :=
    hcoerc.exists_hilbertBasis_forall_apply_eq_smul_inner hcomp hdense hsymm
  have hval_b : ∀ i : s, W1p.value (e i) = b i := fun i ↦ by
    have hbi : b i = (i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
      congrFun hb i
    rw [hbi, ← W1p.valueL_apply]
    exact he_val i
  have he_neumann : ∀ (i : s) (v : W1p volume Ω 2),
      ⟪W1p.gradient (e i), W1p.gradient v⟫_ℝ = (κ i - 1) * ⟪W1p.value (e i), W1p.value v⟫_ℝ := by
    intro i v
    have h := he_eig i v
    rw [neumannForm_apply, one_mul, W1p.valueL_apply, W1p.valueL_apply] at h
    linarith
  have hμ_nonneg : ∀ i : s, 0 ≤ κ i - 1 := fun i ↦ by
    have hdiag := he_neumann i (e i)
    rw [real_inner_self_eq_norm_sq, hval_b i, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one] at hdiag
    nlinarith [sq_nonneg ‖W1p.gradient (e i)‖]
  have hS_eig : ∀ i : s,
      hcoerc.formSolutionOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (b i) =
        (κ i)⁻¹ • b i := fun i ↦ by
    classical
    have h1 := hsum (b i)
    have h2 : HasSum (fun x : s ↦ (κ x)⁻¹ • b.repr (b i) x • b x) ((κ i)⁻¹ • b i) := by
      refine (hasSum_ite_eq i ((κ i)⁻¹ • b i)).congr_fun fun x ↦ ?_
      rw [b.repr_self]
      by_cases hxi : x = i
      · subst hxi; simp
      · simp [hxi]
    exact h1.unique h2
  have hcount : Countable s := countable_of_compact_orthonormal_eigenbasis
    (hcoerc.isCompactOperator_formSolutionOperator hcomp) b κ hκ_pos hS_eig
  exact ⟨s, hcount, b, e, fun i ↦ κ i - 1, hμ_nonneg, hval_b, he_neumann,
    fun u ↦ hasSum_mul_inner_sq_norm_gradient_sq Ω b e (fun i ↦ κ i - 1) hμ_nonneg hval_b
      he_neumann u,
    fun u v ↦ hasSum_mul_inner_mul_inner_gradient Ω b e (fun i ↦ κ i - 1) hμ_nonneg hval_b
      he_neumann u v⟩

/-- Any Hilbert space admitting a countable `HilbertBasis` is separable. -/
theorem separableSpace_of_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) : TopologicalSpace.SeparableSpace H := by
  classical
  let evalList : List (ι × ℚ) → H := fun l ↦ (l.map fun p ↦ (p.2 : ℝ) • b p.1).sum
  refine TopologicalSpace.SeparableSpace.of_denseRange evalList (fun x ↦ ?_)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsum := b.hasSum_repr x
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum (ε / 2) (half_pos hε)).exists
  by_cases hs0 : s.Nonempty
  · have hcard : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs0.card_pos
    have hrat : ∀ i : ι, ∃ q : ℚ, dist (q : ℝ) (b.repr x i) < (ε / 2) / (s.card : ℝ) := fun i ↦ by
      have hd := Rat.denseRange_cast (b.repr x i)
      rw [Metric.mem_closure_iff] at hd
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hd _ (div_pos (half_pos hε) hcard)
      rw [dist_comm] at hq
      exact ⟨q, hq⟩
    choose q hq using hrat
    let l : List (ι × ℚ) := s.toList.map fun i ↦ (i, q i)
    refine ⟨evalList l, ⟨l, rfl⟩, ?_⟩
    have hl : evalList l = ∑ i ∈ s, (q i : ℝ) • b i := by
      dsimp only [evalList, l]
      rw [List.map_map, Function.comp_def, ← Finset.sum_map_toList]
    rw [hl]
    calc dist x (∑ i ∈ s, (q i : ℝ) • b i)
        ≤ dist x (∑ i ∈ s, b.repr x i • b i) +
            dist (∑ i ∈ s, b.repr x i • b i) (∑ i ∈ s, (q i : ℝ) • b i) := dist_triangle ..
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add (by rwa [dist_comm]) ?_
          rw [dist_eq_norm, ← Finset.sum_sub_distrib]
          calc ‖∑ i ∈ s, (b.repr x i • b i - (q i : ℝ) • b i)‖
              ≤ ∑ i ∈ s, ‖b.repr x i • b i - (q i : ℝ) • b i‖ := norm_sum_le _ _
            _ = ∑ i ∈ s, dist (q i : ℝ) (b.repr x i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← sub_smul, norm_smul, b.orthonormal.1 i, mul_one, dist_comm, dist_eq_norm]
            _ < ∑ _i ∈ s, (ε / 2) / (s.card : ℝ) :=
                Finset.sum_lt_sum_of_nonempty hs0 fun i _ ↦ hq i
            _ = ε / 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
      _ = ε := add_halves ε
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs0, Finset.sum_empty] at hs
    refine ⟨evalList [], ⟨[], rfl⟩, ?_⟩
    dsimp only [evalList, List.map_nil, List.sum_nil]
    rw [dist_comm]
    exact hs.trans (half_lt_self hε)

/-- On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), `L²(Ω)` is a separable Hilbert space. -/
theorem separableSpace_lp_two_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) := by
  obtain ⟨ι, hcount, b, _, _, _, _, _, _, _⟩ :=
    exists_neumannEigenbasis_of_isSmoothBoundedDomain hN hΩ
  exact separableSpace_of_hilbertBasis b

/-- On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), `W^{1,2}(Ω)` is a separable Hilbert space. -/
theorem separableSpace_w1p_two_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    TopologicalSpace.SeparableSpace (W1p volume Ω 2) := by
  obtain ⟨ι, hcount, b, e, μ, hμ, he_val, he_eig, _, _⟩ :=
    exists_neumannEigenbasis_of_isSmoothBoundedDomain hN hΩ
  exact separableSpace_of_hilbertBasis
    (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig)

end EigenbasisExistence

end TauCeti.PDE
