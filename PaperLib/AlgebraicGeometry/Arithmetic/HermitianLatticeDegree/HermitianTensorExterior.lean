/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicNormedLattice
public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.Complex
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Tensor Products, Exterior Powers, and Determinants of Adelic Hermitian Lattices

This module constructs tensor products, exterior powers, and determinant line bundles on
`HermitianMetric` and `HermitianLattice`, proving:

- `HermitianMetric.tensorProd_realCore_inner`, `HermitianMetric.tensorProd_complexCore_inner`,
  `HermitianMetric.exteriorPower_realCore_inner`, `HermitianMetric.exteriorPower_complexCore_inner`:
  fiberwise inner-product characterizations of tensor-product and exterior-power metrics;
- `HermitianLattice.tensorProd`, `HermitianLattice.tmul_mem_tensorProd_lattice`,
  `HermitianLattice.placeNorm_tensorProd_tmul`: exact multiplicativity of placewise norms on pure
  tensors;
- `HermitianLattice.exteriorPower`, `HermitianLattice.ιMulti_mem_exteriorPower_lattice`,
  `HermitianLattice.placeNorm_exteriorPower_ιMulti_le_prod`: Hadamard's determinant inequality at
  every real and complex infinite place;
- `HermitianLattice.detBundle`: the top exterior power determinant line bundle.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.tensorProd`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.exteriorPower`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.tensorLattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.tensorProd`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.exteriorPowerLattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.exteriorPower`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.detBundle`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.tensorProd_realCore_inner`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.tensorProd_complexCore_inner`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.exteriorPower_realCore_inner`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.exteriorPower_complexCore_inner`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.tmul_mem_tensorProd_lattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.placeNorm_tensorProd_tmul`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.ιMulti_mem_exteriorPower_lattice`, and
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.placeNorm_exteriorPower_ιMulti_le_prod`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain Module NumberField NumberField.InfinitePlace MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace TensorProduct nonZeroDivisors Pointwise

namespace PaperLib.AlgebraicGeometry.Hermitian

section MultilinearHelpers

@[instance_reducible]
private noncomputable def multCoreComap {𝕜 F F' : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup F'] [Module 𝕜 F']
    (c : InnerProductSpace.Core 𝕜 F) (f : F' →ₗ[𝕜] F) (hf : Function.Injective f) :
    InnerProductSpace.Core 𝕜 F' where
  inner x y := c.inner (f x) (f y)
  conj_inner_symm x y := c.conj_inner_symm (f x) (f y)
  re_inner_nonneg x := c.re_inner_nonneg (f x)
  add_left x y z := by rw [map_add, c.add_left]
  smul_left x y r := by rw [map_smul, c.smul_left]
  definite x hx := hf ((c.definite (f x) hx).trans (map_zero f).symm)

@[instance_reducible]
private noncomputable def multCoreOfInner {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] : InnerProductSpace.Core 𝕜 F where
  inner := inner 𝕜
  conj_inner_symm x y := inner_conj_symm (𝕜 := 𝕜) x y
  re_inner_nonneg _ := inner_self_nonneg
  add_left := inner_add_left
  smul_left := inner_smul_left
  definite _ hx := inner_self_eq_zero.mp hx

end MultilinearHelpers

namespace HermitianMetric
section MultilinearMetrics

variable {K V V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- Tensor product `HermitianMetric` on `V₁ ⊗[K] V₂`. -/
noncomputable def tensorProd (M₁ : HermitianMetric K V₁) (M₂ : HermitianMetric K V₂) :
    HermitianMetric K (V₁ ⊗[K] V₂) where
  realCore w :=
    let g := TensorProduct.congr (ArchRealFiber.linearEquiv M₁ w).symm
      (ArchRealFiber.linearEquiv M₂ w).symm
    multCoreComap multCoreOfInner (g.toLinearMap.comp (placeFiberTensor _).toLinearMap)
      (g.injective.comp (placeFiberTensor _).injective)
  complexCore w :=
    let g := TensorProduct.congr (ArchComplexFiber.linearEquiv M₁ w).symm
      (ArchComplexFiber.linearEquiv M₂ w).symm
    multCoreComap multCoreOfInner (g.toLinearMap.comp (placeFiberTensor _).toLinearMap)
      (g.injective.comp (placeFiberTensor _).injective)

/-- Real-place inner product of the tensor product `HermitianMetric`. -/
lemma tensorProd_realCore_inner (M₁ : HermitianMetric K V₁) (M₂ : HermitianMetric K V₂)
    (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) (V₁ ⊗[K] V₂)) :
    ((M₁.tensorProd M₂).realCore w).inner x y =
      inner ℝ
        (TensorProduct.congr (ArchRealFiber.linearEquiv M₁ w).symm
          (ArchRealFiber.linearEquiv M₂ w).symm
          (placeFiberTensor (w.1.embedding_of_isReal w.2) x))
        (TensorProduct.congr (ArchRealFiber.linearEquiv M₁ w).symm
          (ArchRealFiber.linearEquiv M₂ w).symm
          (placeFiberTensor (w.1.embedding_of_isReal w.2) y)) := by
  unfold tensorProd multCoreComap multCoreOfInner; rfl

/-- Complex-place inner product of the tensor product `HermitianMetric`. -/
lemma tensorProd_complexCore_inner (M₁ : HermitianMetric K V₁) (M₂ : HermitianMetric K V₂)
    (w : {w : InfinitePlace K // w.IsComplex})
    (x y : PlaceFiber w.1.embedding (V₁ ⊗[K] V₂)) :
    ((M₁.tensorProd M₂).complexCore w).inner x y =
      inner ℂ
        (TensorProduct.congr (ArchComplexFiber.linearEquiv M₁ w).symm
          (ArchComplexFiber.linearEquiv M₂ w).symm
          (placeFiberTensor w.1.embedding x))
        (TensorProduct.congr (ArchComplexFiber.linearEquiv M₁ w).symm
          (ArchComplexFiber.linearEquiv M₂ w).symm
          (placeFiberTensor w.1.embedding y)) := by
  unfold tensorProd multCoreComap multCoreOfInner; rfl

private lemma multCoreComap_inner {𝕜 F F' : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup F'] [Module 𝕜 F']
    (c : InnerProductSpace.Core 𝕜 F) (f : F' →ₗ[𝕜] F) (hf : Function.Injective f)
    (x y : F') :
    (multCoreComap c f hf).inner x y = c.inner (f x) (f y) := by
  unfold multCoreComap; rfl

private lemma multCoreOfInner_inner {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (x y : F) :
    (multCoreOfInner (𝕜 := 𝕜) (F := F)).inner x y = inner 𝕜 x y := by
  unfold multCoreOfInner; rfl

private noncomputable def exteriorPowerRealMap (M : HermitianMetric K V)
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal}) :
    PlaceFiber (w.1.embedding_of_isReal w.2) (⋀[K]^n V) →ₗ[ℝ]
      ⋀[ℝ]^n (ArchRealFiber M w) :=
  ((ArchRealFiber.linearEquiv M w).symm.exteriorPower n).toLinearMap.comp
    (placeFiberExteriorPower (w.1.embedding_of_isReal w.2) n).toLinearMap

private lemma exteriorPowerRealMap_injective (M : HermitianMetric K V)
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal}) :
    Function.Injective (exteriorPowerRealMap M n w) := by
  unfold exteriorPowerRealMap
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
  exact Function.Injective.comp (LinearEquiv.injective _) (LinearEquiv.injective _)

private lemma exteriorPowerRealMap_apply (M : HermitianMetric K V)
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal})
    (x : PlaceFiber (w.1.embedding_of_isReal w.2) (⋀[K]^n V)) :
    exteriorPowerRealMap M n w x =
      ((ArchRealFiber.linearEquiv M w).symm.exteriorPower n)
        (placeFiberExteriorPower (w.1.embedding_of_isReal w.2) n x) := by
  unfold exteriorPowerRealMap; rfl

@[instance_reducible]
private noncomputable def exteriorPowerRealCore (M : HermitianMetric K V) [FiniteDimensional K V]
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal}) :
    InnerProductSpace.Core ℝ (PlaceFiber (w.1.embedding_of_isReal w.2) (⋀[K]^n V)) :=
  multCoreComap multCoreOfInner (exteriorPowerRealMap M n w)
    (exteriorPowerRealMap_injective M n w)

/-- Exterior power `HermitianMetric` on `⋀[K]^n V`. -/
noncomputable def exteriorPower (M : HermitianMetric K V) [FiniteDimensional K V] (n : ℕ) :
    HermitianMetric K (⋀[K]^n V) where
  realCore w := exteriorPowerRealCore M n w
  complexCore w :=
    let g := (ArchComplexFiber.linearEquiv M w).symm.exteriorPower n
    multCoreComap multCoreOfInner
      (g.toLinearMap.comp (placeFiberExteriorPower w.1.embedding n).toLinearMap)
      (g.injective.comp (placeFiberExteriorPower w.1.embedding n).injective)

/-- Real-place inner product of the $n$-th exterior power `HermitianMetric`. -/
lemma exteriorPower_realCore_inner (M : HermitianMetric K V) [FiniteDimensional K V]
    (n : ℕ) (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) (⋀[K]^n V)) :
    ((M.exteriorPower n).realCore w).inner x y =
      inner ℝ (((ArchRealFiber.linearEquiv M w).symm.exteriorPower n)
          (placeFiberExteriorPower (w.1.embedding_of_isReal w.2) n x))
        (((ArchRealFiber.linearEquiv M w).symm.exteriorPower n)
          (placeFiberExteriorPower (w.1.embedding_of_isReal w.2) n y)) := by
  have hdef : (M.exteriorPower n).realCore w = exteriorPowerRealCore M n w := by
    unfold exteriorPower; rfl
  rw [hdef]
  unfold exteriorPowerRealCore
  rw [multCoreComap_inner, multCoreOfInner_inner, exteriorPowerRealMap_apply,
    exteriorPowerRealMap_apply]

/-- Complex-place inner product of the $n$-th exterior power `HermitianMetric`. -/
lemma exteriorPower_complexCore_inner (M : HermitianMetric K V) [FiniteDimensional K V]
    (n : ℕ) (w : {w : InfinitePlace K // w.IsComplex})
    (x y : PlaceFiber w.1.embedding (⋀[K]^n V)) :
    ((M.exteriorPower n).complexCore w).inner x y =
      inner ℂ (((ArchComplexFiber.linearEquiv M w).symm.exteriorPower n)
          (placeFiberExteriorPower w.1.embedding n x))
        (((ArchComplexFiber.linearEquiv M w).symm.exteriorPower n)
          (placeFiberExteriorPower w.1.embedding n y)) := by
  have hdef : (M.exteriorPower n).complexCore w =
      let g := (ArchComplexFiber.linearEquiv M w).symm.exteriorPower n
      multCoreComap multCoreOfInner
        (g.toLinearMap.comp (placeFiberExteriorPower w.1.embedding n).toLinearMap)
        (g.injective.comp (placeFiberExteriorPower w.1.embedding n).injective) :=
    by unfold exteriorPower; rfl
  rw [hdef, multCoreComap_inner, multCoreOfInner_inner]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]

end MultilinearMetrics
end HermitianMetric

section MultilinearLattices

variable {K V V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]

namespace HermitianLattice

/-- Underlying $\mathcal{O}_K$-lattice of `E₁ ⊗ E₂` generated by pure tensors `v₁ ⊗ₜ v₂`. -/
noncomputable def tensorLattice (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    Submodule (𝓞 K) (V₁ ⊗[K] V₂) :=
  Submodule.span (𝓞 K)
    {z : V₁ ⊗[K] V₂ | ∃ v₁ ∈ E₁.lattice, ∃ v₂ ∈ E₂.lattice, v₁ ⊗ₜ[K] v₂ = z}

lemma tensorLattice_def (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    tensorLattice E₁ E₂ = Submodule.span (𝓞 K)
      {z : V₁ ⊗[K] V₂ | ∃ v₁ ∈ E₁.lattice, ∃ v₂ ∈ E₂.lattice, v₁ ⊗ₜ[K] v₂ = z} := by
  unfold tensorLattice; rfl

private lemma isLattice_tensorLattice (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (tensorLattice E₁ E₂).IsFullLattice K := by
  classical
  obtain ⟨s₁, hs₁⟩ := E₁.isLattice.fg; obtain ⟨s₂, hs₂⟩ := E₂.isLattice.fg
  let s : Finset (V₁ ⊗[K] V₂) := (s₁.product s₂).image fun p ↦ p.1 ⊗ₜ[K] p.2
  have hfg : tensorLattice E₁ E₂ = Submodule.span (𝓞 K) (s : Set (V₁ ⊗[K] V₂)) := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · unfold tensorLattice; rw [Submodule.span_le]
      rintro z ⟨v₁, hv₁, v₂, hv₂, rfl⟩; rw [← hs₁] at hv₁; rw [← hs₂] at hv₂
      induction hv₁ using Submodule.span_induction with
      | mem x₁ hx₁ =>
        induction hv₂ using Submodule.span_induction with
        | mem x₂ hx₂ => exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨(x₁, x₂), Finset.mem_product.mpr ⟨hx₁, hx₂⟩, rfl⟩))
        | zero => simp [TensorProduct.tmul_zero]
        | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c ha
      | zero => simp [TensorProduct.zero_tmul]
      | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [← algebraMap_smul K, ← TensorProduct.smul_tmul', algebraMap_smul]
        exact Submodule.smul_mem _ c ha
    · rintro z hz; obtain ⟨⟨x₁, x₂⟩, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
      exact ⟨x₁, hs₁ ▸ Submodule.subset_span hx₁, x₂, hs₂ ▸ Submodule.subset_span hx₂, rfl⟩
  refine { toIsLattice := Submodule.IsLattice.of_fg K ⟨s, hfg.symm⟩,
           span_eq_top := eq_top_iff.mpr fun z hz ↦ ?_ }
  clear hz
  refine TensorProduct.inductionOn z (fun v₁ v₂ ↦ ?_) (fun x y hx hy ↦ Submodule.add_mem _ hx hy)
  have hv₁ : v₁ ∈ Submodule.span K (E₁.lattice : Set V₁) :=
    E₁.isLattice.span_eq_top ▸ Submodule.mem_top
  have hv₂ : v₂ ∈ Submodule.span K (E₂.lattice : Set V₂) :=
    E₂.isLattice.span_eq_top ▸ Submodule.mem_top
  induction hv₁ using Submodule.span_induction with
  | mem x₁ hx₁ =>
    induction hv₂ using Submodule.span_induction with
    | mem x₂ hx₂ => exact Submodule.subset_span (Submodule.subset_span ⟨x₁, hx₁, x₂, hx₂, rfl⟩)
    | zero => simp [TensorProduct.tmul_zero]
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c ha
  | zero => simp [TensorProduct.zero_tmul]
  | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ c ha

/-- Tensor product $\overline{E}_1 \otimes \overline{E}_2$ of two adelic Hermitian lattices. -/
noncomputable def tensorProd (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    HermitianLattice K (V₁ ⊗[K] V₂) where
  lattice := tensorLattice E₁ E₂
  isLattice := isLattice_tensorLattice E₁ E₂
  metric := E₁.metric.tensorProd E₂.metric

@[simp] lemma tensorProd_lattice (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).lattice = tensorLattice E₁ E₂ := by unfold tensorProd; rfl

@[simp] lemma tensorProd_metric (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.tensorProd E₂).metric = E₁.metric.tensorProd E₂.metric := by unfold tensorProd; rfl

/-- Pure tensors of elements in `E₁.lattice` and `E₂.lattice` lie in
`(E₁.tensorProd E₂).lattice`. -/
lemma tmul_mem_tensorProd_lattice (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    {v₁ : V₁} (hv₁ : v₁ ∈ E₁.lattice) {v₂ : V₂} (hv₂ : v₂ ∈ E₂.lattice) :
    v₁ ⊗ₜ[K] v₂ ∈ (E₁.tensorProd E₂).lattice := Submodule.subset_span ⟨v₁, hv₁, v₂, hv₂, rfl⟩

/-- Exact multiplicativity of placewise norms on pure tensors in `E₁.tensorProd E₂`. -/
@[simp]
lemma placeNorm_tensorProd_tmul (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (w : InfinitePlace K) (v₁ : V₁) (v₂ : V₂) :
    (E₁.tensorProd E₂).placeNorm w (v₁ ⊗ₜ[K] v₂) = E₁.placeNorm w v₁ * E₂.placeNorm w v₂ := by
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw,
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq]
    change ((E₁.metric.tensorProd E₂.metric).realCore ⟨w, hw⟩).inner
      ((1 : _) ⊗ₜ[K] (v₁ ⊗ₜ[K] v₂)) ((1 : _) ⊗ₜ[K] (v₁ ⊗ₜ[K] v₂)) = _
    rw [HermitianMetric.tensorProd_realCore_inner, placeFiberTensor_tmul_tmul,
      real_inner_self_eq_norm_sq, TensorProduct.congr_tmul, TensorProduct.norm_tmul, mul_pow,
      ArchRealFiber.linearEquiv_symm_apply, ArchRealFiber.linearEquiv_symm_apply]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc,
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq]
    change RCLike.re (((E₁.metric.tensorProd E₂.metric).complexCore ⟨w, hc⟩).inner
      ((1 : _) ⊗ₜ[K] (v₁ ⊗ₜ[K] v₂)) ((1 : _) ⊗ₜ[K] (v₁ ⊗ₜ[K] v₂))) = _
    rw [HermitianMetric.tensorProd_complexCore_inner, placeFiberTensor_tmul_tmul,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), TensorProduct.congr_tmul, TensorProduct.norm_tmul, mul_pow,
      ArchComplexFiber.linearEquiv_symm_apply, ArchComplexFiber.linearEquiv_symm_apply]

/-- Underlying $\mathcal{O}_K$-lattice of $\bigwedge^n \overline{E}$ generated by pure wedges. -/
noncomputable def exteriorPowerLattice (E : HermitianLattice K V) (n : ℕ) :
    Submodule (𝓞 K) (⋀[K]^n V) :=
  Submodule.span (𝓞 K)
    {z : ⋀[K]^n V | ∃ v : Fin n → V, (∀ i, v i ∈ E.lattice) ∧ _root_.exteriorPower.ιMulti K n v = z}

lemma exteriorPowerLattice_def (E : HermitianLattice K V) (n : ℕ) :
    exteriorPowerLattice E n = Submodule.span (𝓞 K)
      {z : ⋀[K]^n V | ∃ v : Fin n → V,
        (∀ i, v i ∈ E.lattice) ∧ _root_.exteriorPower.ιMulti K n v = z} := by
  unfold exteriorPowerLattice; rfl

private lemma isLattice_exteriorPowerLattice (E : HermitianLattice K V) (n : ℕ) :
    (exteriorPowerLattice E n).IsFullLattice K := by
  classical
  obtain ⟨s, hs⟩ := E.isLattice.fg
  let S : Finset (⋀[K]^n V) :=
    (Fintype.piFinset fun _ : Fin n ↦ s).image (_root_.exteriorPower.ιMulti K n)
  have hfg : exteriorPowerLattice E n = Submodule.span (𝓞 K) (S : Set (⋀[K]^n V)) := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · unfold exteriorPowerLattice; rw [Submodule.span_le]
      rintro z ⟨v, hv, rfl⟩
      have hrep : ∀ i, ∃ c : V → 𝓞 K, v i = ∑ a ∈ s, c a • a := fun i ↦ by
        obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hs ▸ hv i); exact ⟨c, hc.symm⟩
      choose c hc using hrep
      have hv_eq : v = fun i ↦ ∑ a : s, (algebraMap (𝓞 K) K (c i a)) • (a : V) := by
        ext i; rw [hc i, ← Finset.sum_coe_sort s]; simp [algebraMap_smul]
      rw [hv_eq]
      change (_root_.exteriorPower.ιMulti K n).toMultilinearMap
          (fun i ↦ ∑ a : s, algebraMap (𝓞 K) K (c i a) • (a : V)) ∈ _
      rw [((_root_.exteriorPower.ιMulti K n).toMultilinearMap).map_sum]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      rw [MultilinearMap.map_smul_univ]; simp only [RingHom.id_apply]
      have hprod : (∏ i, algebraMap (𝓞 K) K (c i (r i))) •
            (_root_.exteriorPower.ιMulti K n).toMultilinearMap (fun i ↦ (r i : V)) =
          (∏ i, c i (r i)) • _root_.exteriorPower.ιMulti K n (fun i ↦ (r i : V)) := by
        rw [← map_prod, algebraMap_smul]; rfl
      rw [hprod]
      refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨fun i ↦ (r i : V), Fintype.mem_piFinset.mpr fun i ↦ (r i).2, rfl⟩)))
    · rintro z hz; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨v, fun i ↦ hs ▸ Submodule.subset_span (Fintype.mem_piFinset.mp hv i), rfl⟩
  refine { toIsLattice := Submodule.IsLattice.of_fg K ⟨S, hfg.symm⟩,
           span_eq_top := eq_top_iff.mpr fun z hz ↦ ?_ }
  clear hz
  have htop : z ∈ Submodule.span K
      (Set.range (_root_.exteriorPower.ιMulti K n : (Fin n → V) → ⋀[K]^n V)) := by
    rw [_root_.exteriorPower.ιMulti_span K n V]; exact Submodule.mem_top
  induction htop using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v, rfl⟩ := hv
    have hrep : ∀ i, ∃ t : Finset V, (↑t : Set V) ⊆ (E.lattice : Set V) ∧
        ∃ c : V → K, v i = ∑ a ∈ t, c a • a := fun i ↦ by
      have hvi : v i ∈ Submodule.span K (E.lattice : Set V) :=
        E.isLattice.span_eq_top ▸ Submodule.mem_top
      obtain ⟨t, ht_sub, hvt⟩ := Submodule.mem_span_finite_of_mem_span hvi
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hvt; exact ⟨t, ht_sub, c, hc.symm⟩
    choose t ht c hc using hrep
    have hv_eq : v = fun i ↦ ∑ a : t i, c i a • (a : V) := by
      ext i; exact (hc i).trans (Finset.sum_coe_sort (t i) (fun a ↦ c i a • a)).symm
    rw [hv_eq]
    change (_root_.exteriorPower.ιMulti K n).toMultilinearMap
        (fun i ↦ ∑ a : t i, c i a • (a : V)) ∈ _
    rw [((_root_.exteriorPower.ιMulti K n).toMultilinearMap).map_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_; rw [MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span
      ⟨fun i ↦ (r i : V), fun i ↦ ht i (r i).2, rfl⟩))
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => exact Submodule.smul_mem _ c ha

/-- Exterior power $\bigwedge^n \overline{E}$ of an adelic Hermitian lattice. -/
noncomputable def exteriorPower (E : HermitianLattice K V) (n : ℕ) :
    HermitianLattice K (⋀[K]^n V) where
  lattice := exteriorPowerLattice E n
  isLattice := isLattice_exteriorPowerLattice E n
  metric := let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
            E.metric.exteriorPower n

@[simp] lemma exteriorPower_lattice (E : HermitianLattice K V) (n : ℕ) :
    (E.exteriorPower n).lattice = exteriorPowerLattice E n := by unfold exteriorPower; rfl

@[simp] lemma exteriorPower_metric (E : HermitianLattice K V) (n : ℕ) :
    (E.exteriorPower n).metric =
      let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      E.metric.exteriorPower n := by unfold exteriorPower; rfl

/-- Pure $n$-fold wedges of elements in `E.lattice` lie in `(E.exteriorPower n).lattice`. -/
lemma ιMulti_mem_exteriorPower_lattice (E : HermitianLattice K V) {n : ℕ}
    {v : Fin n → V} (hv : ∀ i, v i ∈ E.lattice) :
    _root_.exteriorPower.ιMulti K n v ∈ (E.exteriorPower n).lattice :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- Hadamard inequality for pure wedge products in $\bigwedge^n \overline{E}$:
$\lVert v_1 \wedge \dots \wedge v_n \rVert_w \le \prod_i \lVert v_i \rVert_w$. -/
theorem placeNorm_exteriorPower_ιMulti_le_prod (E : HermitianLattice K V) (n : ℕ)
    (w : InfinitePlace K) (v : Fin n → V) :
    (E.exteriorPower n).placeNorm w (_root_.exteriorPower.ιMulti K n v) ≤
      ∏ i, E.placeNorm w (v i) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, ← sq_le_sq₀ (norm_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ E.placeNorm_nonneg w (v i)),
      norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq,
      exteriorPower_metric, HermitianMetric.exteriorPower_realCore_inner,
      placeFiberExteriorPower_tmul_ιMulti, ScalarLift.val_one, one_smul,
      LinearEquiv.exteriorPower_apply_ιMulti]
    simp only [Function.comp_def, ArchRealFiber.linearEquiv_symm_apply]
    rw [_root_.exteriorPower.inner_ιMulti_self]
    have hdet := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ)
      (fun i ↦ ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v i))
    rw [RCLike.re_to_real] at hdet
    refine hdet.trans_eq ?_; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ 2) (E.placeNorm_of_isReal hw (v i)).symm
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, ← sq_le_sq₀ (norm_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ E.placeNorm_nonneg w (v i)),
      norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, exteriorPower_metric,
      HermitianMetric.exteriorPower_complexCore_inner, placeFiberExteriorPower_tmul_ιMulti,
      ScalarLift.val_one, one_smul, LinearEquiv.exteriorPower_apply_ιMulti]
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ),
      sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ E.placeNorm_nonneg w (v i))]
    refine (_root_.exteriorPower.norm_ιMulti_le_prod_norm_complex _).trans_eq ?_
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Function.comp_apply, ArchComplexFiber.linearEquiv_symm_apply,
        E.placeNorm_of_isComplex hc (v i)]

/-- Determinant rank-one adelic Hermitian line bundle
$\det \overline{E} := \bigwedge^{\mathrm{rk} E} \overline{E}$. -/
noncomputable def detBundle (E : HermitianLattice K V) :
    HermitianLattice K (⋀[K]^(Module.finrank K V) V) := E.exteriorPower (Module.finrank K V)

lemma detBundle_def (E : HermitianLattice K V) :
    E.detBundle = E.exteriorPower (Module.finrank K V) := by unfold detBundle; rfl

/-- Non-degeneracy witness for `tensorProd`, `exteriorPower`, and `detBundle` over `ℚ²`. -/
private theorem exists_nondegenerate_tensor_exterior_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧ 0 < (E.tensorProd E).covolume ∧ 0 < (E.exteriorPower 2).covolume ∧
      0 < E.detBundle.covolume := by
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    (HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ) |>.comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  refine ⟨E, ?_, covolume_pos _, covolume_pos _, covolume_pos _⟩
  rw [rank_def, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self, mul_one]

end HermitianLattice
end MultilinearLattices
end PaperLib.AlgebraicGeometry.Hermitian
