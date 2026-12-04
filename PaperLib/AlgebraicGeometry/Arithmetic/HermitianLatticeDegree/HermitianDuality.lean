/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Trace.Basic
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.HermitianOperations
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.LinearAlgebra.Dual.Lattice

/-!
# Riesz Duals and Serre Trace Duals of Adelic Hermitian Lattices

This module constructs the dual `HermitianMetric.dual` and `HermitianLattice.dual`, together with
the canonical Serre/trace dual `HermitianLattice.serreDual`, establishing:

- `HermitianLattice.apply_placeNorm_le_dual`: Cauchy–Schwarz pairing inequality at every infinite
  place;
- `HermitianLattice.mem_serreDual_lattice`: characterization of `(E.serreDual).lattice` as the
  $\mathbb{Z}$-trace dual of `E.lattice`;
- `HermitianMetric.dualArchIsometry` and `HermitianLattice.inner_archEmbed_dualArchIsometry`: the
  canonical ambient $\mathbb{R}$-linear isometry intertwining the ambient inner product with
  $\mathrm{Tr}_{K/\mathbb{Q}}(f(v))$;
- `HermitianLattice.serreDual_realLattice_eq_comap_dual`: identification of the embedded real
  lattice of `E.serreDual` with the Euclidean dual lattice `ZLattice.dual E.realLattice`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.dual`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.dualArchIsometry`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.dualLattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.dual`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.inverseDifferentIdeal`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.serreDual`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.dualLattice_def`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.apply_placeNorm_le_dual`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.coe_inverseDifferentIdeal`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.mem_serreDual_lattice`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.inner_archEmbed_dualArchIsometry`, and
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.serreDual_realLattice_eq_comap_dual`.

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

section DualCoreHelpers

@[instance_reducible]
private noncomputable def dualCoreComap {𝕜 F F' : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup F'] [Module 𝕜 F']
    (c : InnerProductSpace.Core 𝕜 F) (f : F' →ₗ[𝕜] F) (hf : Function.Injective f) :
    InnerProductSpace.Core 𝕜 F' :=
  let _ : NormedAddCommGroup F := c.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 F := InnerProductSpace.ofCore c.toCore
  { inner := fun x y ↦ inner 𝕜 (f x) (f y)
    conj_inner_symm := fun x y ↦ inner_conj_symm (𝕜 := 𝕜) (f x) (f y)
    re_inner_nonneg := fun x ↦ inner_self_nonneg
    add_left := fun x y z ↦ by rw [map_add, inner_add_left]
    smul_left := fun x y r ↦ by rw [map_smul, inner_smul_left]
    definite := fun x hx ↦ hf ((inner_self_eq_zero.mp hx).trans (map_zero f).symm) }

private noncomputable def dualRiesz {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F]
    (f : Module.Dual 𝕜 F) : F := (InnerProductSpace.toDual 𝕜 F).symm f.toContinuousLinearMap

private lemma dualRiesz_add {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F] (f g : Module.Dual 𝕜 F) :
    dualRiesz (f + g) = dualRiesz f + dualRiesz g := by simp [dualRiesz]

private lemma dualRiesz_smul {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F]
    (c : 𝕜) (f : Module.Dual 𝕜 F) : dualRiesz (c • f) = starRingEnd 𝕜 c • dualRiesz f := by
  have hc : (c • f).toContinuousLinearMap = c • f.toContinuousLinearMap := by ext x; rfl
  simp [dualRiesz, hc, map_smulₛₗ]

private lemma dualRiesz_inner_apply {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F]
    (f : Module.Dual 𝕜 F) (x : F) : inner 𝕜 (dualRiesz f) x = f x :=
  InnerProductSpace.toDual_symm_apply

private lemma dualRiesz_injective {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F] :
    Function.Injective (dualRiesz (𝕜 := 𝕜) (F := F)) := fun f g h ↦ by
  ext x; rw [← dualRiesz_inner_apply f x, ← dualRiesz_inner_apply g x, h]

@[instance_reducible]
private noncomputable def dualInnerCore {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F] :
    InnerProductSpace.Core 𝕜 (Module.Dual 𝕜 F) where
  inner f g := inner 𝕜 (dualRiesz g) (dualRiesz f)
  conj_inner_symm f g := inner_conj_symm (𝕜 := 𝕜) (dualRiesz g) (dualRiesz f)
  re_inner_nonneg _ := inner_self_nonneg
  add_left f₁ f₂ g := by rw [dualRiesz_add, inner_add_right]
  smul_left f g r := by rw [dualRiesz_smul, inner_smul_right]
  definite f hx := dualRiesz_injective ((inner_self_eq_zero.mp hx).trans (map_zero _).symm)

end DualCoreHelpers

namespace HermitianMetric
section DualMetric

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]

/-- Dual `HermitianMetric` on `Module.Dual K V` induced by Riesz representation at each infinite
place. -/
noncomputable def dual (M : HermitianMetric K V) [FiniteDimensional K V] :
    HermitianMetric K (Module.Dual K V) where
  realCore w :=
    have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
    let e := ((ArchRealFiber.linearEquiv M w).dualMap).toLinearMap.comp
      (placeFiberDual (w.1.embedding_of_isReal w.2)).toLinearMap
    dualCoreComap dualInnerCore e
      ((ArchRealFiber.linearEquiv M w).dualMap.injective.comp (placeFiberDual _).injective)
  complexCore w :=
    have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
    let e := ((ArchComplexFiber.linearEquiv M w).dualMap).toLinearMap.comp
      (placeFiberDual w.1.embedding).toLinearMap
    dualCoreComap dualInnerCore e
      ((ArchComplexFiber.linearEquiv M w).dualMap.injective.comp (placeFiberDual _).injective)

private lemma dual_realCore_inner (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) (Module.Dual K V)) :
    (M.dual.realCore w).inner x y =
      have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
      let e := ((ArchRealFiber.linearEquiv M w).dualMap).toLinearMap.comp
        (placeFiberDual (w.1.embedding_of_isReal w.2)).toLinearMap
      inner ℝ (dualRiesz (e y)) (dualRiesz (e x)) := by unfold dual dualCoreComap dualInnerCore; rfl

private lemma dual_complexCore_inner (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex})
    (x y : PlaceFiber w.1.embedding (Module.Dual K V)) :
    (M.dual.complexCore w).inner x y =
      have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
      let e := ((ArchComplexFiber.linearEquiv M w).dualMap).toLinearMap.comp
        (placeFiberDual w.1.embedding).toLinearMap
      inner ℂ (dualRiesz (e y)) (dualRiesz (e x)) := by
  unfold dual dualCoreComap dualInnerCore; rfl

private noncomputable def dualRealEquiv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal}) :
    ArchRealFiber M.dual w →ₗ[ℝ] ArchRealFiber M w where
  toFun x :=
    have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
    dualRiesz ((ArchRealFiber.linearEquiv M w).dualMap
      (placeFiberDual (w.1.embedding_of_isReal w.2) x.val))
  map_add' x y := by
    have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
    let L := (ArchRealFiber.linearEquiv M w).dualMap
    change dualRiesz (L (placeFiberDual _ (x.val + y.val))) = _
    rw [map_add, map_add, dualRiesz_add]
  map_smul' r x := by
    have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
    change dualRiesz ((ArchRealFiber.linearEquiv M w).dualMap (placeFiberDual _ (r • x.val))) = _
    rw [map_smul, map_smul, dualRiesz_smul, starRingEnd_apply, star_trivial]; rfl

private lemma dualRealEquiv_apply (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber M.dual w) :
    dualRealEquiv M w x =
      have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
      dualRiesz ((ArchRealFiber.linearEquiv M w).dualMap
        (placeFiberDual (w.1.embedding_of_isReal w.2) x.val)) := rfl

private noncomputable def dualRealEquivInv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal}) :
    ArchRealFiber M w → ArchRealFiber M.dual w := fun x ↦
  have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
  ArchRealFiber.of ((placeFiberDual (w.1.embedding_of_isReal w.2)).symm
    ((ArchRealFiber.linearEquiv M w).dualMap.symm
      (InnerProductSpace.toDual ℝ (ArchRealFiber M w) x).toLinearMap))

private lemma dualRealEquiv_left_inv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber M.dual w) :
    dualRealEquivInv M w (dualRealEquiv M w x) = x := by
  have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
  refine ArchRealFiber.ext ?_
  change (placeFiberDual _).symm ((ArchRealFiber.linearEquiv M w).dualMap.symm
    (InnerProductSpace.toDual ℝ (ArchRealFiber M w) (dualRiesz _)).toLinearMap) = x.val
  have hto : (InnerProductSpace.toDual ℝ (ArchRealFiber M w)
      (dualRiesz ((ArchRealFiber.linearEquiv M w).dualMap
        (placeFiberDual (w.1.embedding_of_isReal w.2) x.val)))).toLinearMap =
      (ArchRealFiber.linearEquiv M w).dualMap
        (placeFiberDual (w.1.embedding_of_isReal w.2) x.val) := by
    ext v; change inner ℝ (dualRiesz _) v = _; rw [dualRiesz_inner_apply]
  rw [hto, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private lemma dualRealEquiv_right_inv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal}) (y : ArchRealFiber M w) :
    dualRealEquiv M w (dualRealEquivInv M w y) = y := by
  have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
  refine ArchRealFiber.ext ?_
  change (dualRiesz ((ArchRealFiber.linearEquiv M w).dualMap
    ((placeFiberDual _) ((placeFiberDual _).symm _)))).val = y.val
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact congrArg ArchRealFiber.val ((InnerProductSpace.toDual ℝ _).symm_apply_apply _)

private lemma norm_dualRealEquiv_sq (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber M.dual w) :
    ‖dualRealEquiv M w x‖ ^ 2 = ‖x‖ ^ 2 := by
  have _ : CompleteSpace (ArchRealFiber M w) := FiniteDimensional.completeSpace ℝ _
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
    RCLike.re_to_real]
  rw [dualRealEquiv_apply]
  change inner ℝ (dualRiesz _) (dualRiesz _) = (M.dual.realCore w).inner x.val x.val
  rw [dual_realCore_inner]; rfl

private noncomputable def dualComplexEquiv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) :
    WeightedComplexFiber M.dual w →ₗ[ℝ] WeightedComplexFiber M w where
  toFun x :=
    have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
    WeightedComplexFiber.of (M := M) (w := w)
      (dualRiesz ((ArchComplexFiber.linearEquiv M w).dualMap
        (placeFiberDual w.1.embedding x.val))).val
  map_add' x y := by
    have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
    refine WeightedComplexFiber.ext ?_
    change (dualRiesz ((ArchComplexFiber.linearEquiv M w).dualMap
      (placeFiberDual _ (x.val + y.val)))).val = _
    rw [map_add, map_add, dualRiesz_add]; rfl
  map_smul' r x := by
    have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
    refine WeightedComplexFiber.ext ?_
    have hrc : r • x.val = (r : ℂ) • x.val := by rw [← Complex.coe_algebraMap, algebraMap_smul]
    change (dualRiesz ((ArchComplexFiber.linearEquiv M w).dualMap
      (placeFiberDual _ (r • x.val)))).val = r • (dualRiesz
        ((ArchComplexFiber.linearEquiv M w).dualMap (placeFiberDual _ x.val))).val
    rw [hrc, map_smul, map_smul, dualRiesz_smul, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal]
    change (r : ℂ) • (dualRiesz ((ArchComplexFiber.linearEquiv M w).dualMap
      (placeFiberDual w.1.embedding x.val))).val = _
    rw [← Complex.coe_algebraMap, algebraMap_smul]

private lemma dualComplexEquiv_apply (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) (x : WeightedComplexFiber M.dual w) :
    dualComplexEquiv M w x =
      have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
      WeightedComplexFiber.of (M := M) (w := w)
        (dualRiesz ((ArchComplexFiber.linearEquiv M w).dualMap
          (placeFiberDual w.1.embedding x.val))).val := rfl

private noncomputable def dualComplexEquivInv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) :
    WeightedComplexFiber M w → WeightedComplexFiber M.dual w := fun x ↦
  have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
  WeightedComplexFiber.of ((placeFiberDual w.1.embedding).symm
    ((ArchComplexFiber.linearEquiv M w).dualMap.symm
      (InnerProductSpace.toDual ℂ (ArchComplexFiber M w) (ArchComplexFiber.of x.val)).toLinearMap))

private lemma dualComplexEquiv_left_inv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) (x : WeightedComplexFiber M.dual w) :
    dualComplexEquivInv M w (dualComplexEquiv M w x) = x := by
  have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
  refine WeightedComplexFiber.ext ?_
  let L := (ArchComplexFiber.linearEquiv M w).dualMap (placeFiberDual w.1.embedding x.val)
  change (placeFiberDual w.1.embedding).symm ((ArchComplexFiber.linearEquiv M w).dualMap.symm
    (InnerProductSpace.toDual ℂ (ArchComplexFiber M w) (dualRiesz L)).toLinearMap) = x.val
  have hto : (InnerProductSpace.toDual ℂ (ArchComplexFiber M w) (dualRiesz L)).toLinearMap = L := by
    ext v; change inner ℂ (dualRiesz L) v = L v; rw [dualRiesz_inner_apply]
  rw [hto, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private lemma dualComplexEquiv_right_inv (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) (y : WeightedComplexFiber M w) :
    dualComplexEquiv M w (dualComplexEquivInv M w y) = y := by
  have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
  refine WeightedComplexFiber.ext ?_
  change (dualRiesz ((ArchComplexFiber.linearEquiv M w).dualMap
    ((placeFiberDual _) ((placeFiberDual _).symm _)))).val = y.val
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact congrArg ArchComplexFiber.val ((InnerProductSpace.toDual ℂ _).symm_apply_apply _)

private lemma norm_dualComplexEquiv_sq (M : HermitianMetric K V) [FiniteDimensional K V]
    (w : {w : InfinitePlace K // w.IsComplex}) (x : WeightedComplexFiber M.dual w) :
    ‖dualComplexEquiv M w x‖ ^ 2 = ‖x‖ ^ 2 := by
  have _ : CompleteSpace (ArchComplexFiber M w) := FiniteDimensional.completeSpace ℂ _
  rw [dualComplexEquiv_apply, WeightedComplexFiber.norm_of_sq_eq,
    WeightedComplexFiber.norm_of_sq_eq, norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  let L := (ArchComplexFiber.linearEquiv M w).dualMap (placeFiberDual w.1.embedding x.val)
  change 2 * RCLike.re (inner ℂ (dualRiesz L) (dualRiesz L)) =
    2 * RCLike.re ((M.dual.complexCore w).inner x.val x.val)
  rw [dual_complexCore_inner]; rfl

/-- Canonical `ℝ`-linear isometry `ambientArchSpace M.dual ≃ₗᵢ[ℝ] ambientArchSpace M`
identifying each dual fiber vector with its Riesz representative. -/
noncomputable def dualArchIsometry (M : HermitianMetric K V) [FiniteDimensional K V] :
    ambientArchSpace M.dual ≃ₗᵢ[ℝ] ambientArchSpace M where
  toFun z :=
    ⟨fun w ↦ dualRealEquiv M w (z.realPart w), fun w ↦ dualComplexEquiv M w (z.complexPart w)⟩
  invFun z :=
    ⟨fun w ↦ dualRealEquivInv M w (z.realPart w),
     fun w ↦ dualComplexEquivInv M w (z.complexPart w)⟩
  map_add' x y := ambientArchSpace.ext (funext fun w ↦ map_add (dualRealEquiv M w) _ _)
    (funext fun w ↦ map_add (dualComplexEquiv M w) _ _)
  map_smul' r x := ambientArchSpace.ext (funext fun w ↦ map_smul (dualRealEquiv M w) r _)
    (funext fun w ↦ map_smul (dualComplexEquiv M w) r _)
  left_inv x := ambientArchSpace.ext (funext fun w ↦ dualRealEquiv_left_inv M w _)
    (funext fun w ↦ dualComplexEquiv_left_inv M w _)
  right_inv y := ambientArchSpace.ext (funext fun w ↦ dualRealEquiv_right_inv M w _)
    (funext fun w ↦ dualComplexEquiv_right_inv M w _)
  norm_map' x := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
      ambientArchSpace.norm_sq_eq]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun w _ ↦ norm_dualRealEquiv_sq M w _)
      (Finset.sum_congr rfl fun w _ ↦ norm_dualComplexEquiv_sq M w _)

private lemma dualArchIsometry_realPart (M : HermitianMetric K V) [FiniteDimensional K V]
    (z : ambientArchSpace M.dual) (w : {w : InfinitePlace K // w.IsReal}) :
    (M.dualArchIsometry z).realPart w = dualRealEquiv M w (z.realPart w) := rfl

private lemma dualArchIsometry_complexPart (M : HermitianMetric K V) [FiniteDimensional K V]
    (z : ambientArchSpace M.dual) (w : {w : InfinitePlace K // w.IsComplex}) :
    (M.dualArchIsometry z).complexPart w = dualComplexEquiv M w (z.complexPart w) := rfl

end DualMetric
end HermitianMetric

section InverseDifferent

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse different fractional ideal $\mathfrak{d}_{K/\mathbb{Q}}^{-1}$ as an invertible
fractional ideal of $\mathcal{O}_K$. -/
noncomputable def HermitianLattice.inverseDifferentIdeal :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (Units.mk0 (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K) ▸
      inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)))⁻¹

/-- `inverseDifferentIdeal K` coerces to the trace dual of `1`. -/
lemma HermitianLattice.coe_inverseDifferentIdeal :
    (HermitianLattice.inverseDifferentIdeal K : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [HermitianLattice.inverseDifferentIdeal, Units.val_inv_eq_inv_val, Units.val_mk0,
    coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]

end InverseDifferent

section DualityOperations

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma algebra_trace_eq_sum_infinitePlace
    [Fintype {w : InfinitePlace K // w.IsReal}]
    [Fintype {w : InfinitePlace K // w.IsComplex}] (x : K) :
    Algebra.trace ℚ K x =
      (∑ w : {w : InfinitePlace K // w.IsReal}, w.1.embedding_of_isReal w.2 x) +
        ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * (w.1.embedding x).re := by
  classical
  have htr : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
    have := _root_.trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := x)
    simpa only [eq_ratCast] using this
  have hre : Algebra.trace ℚ K x = ∑ φ : K →+* ℂ, (φ x).re := by
    have h := congrArg Complex.re htr; rw [Complex.ratCast_re, Complex.re_sum] at h
    exact h.trans (Fintype.sum_equiv
      ({ toFun := AlgHom.toRingHom, invFun := RingHom.toRatAlgHom
         left_inv := fun σ ↦ by ext y; rfl
         right_inv := fun φ ↦ by ext y; rfl } : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ)) _ _ fun _ ↦ rfl)
  rw [hre, ← Finset.sum_fiberwise (Finset.univ : Finset (K →+* ℂ)) InfinitePlace.mk
      (fun φ ↦ (φ x).re),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun w ↦ w.IsReal)]
  have h1 : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal),
        ∑ φ ∈ Finset.univ.filter (fun φ ↦ InfinitePlace.mk φ = w), (φ x).re =
      ∑ w : {w : InfinitePlace K // w.IsReal}, w.1.embedding_of_isReal w.2 x := by
    rw [Finset.sum_subtype (p := fun w : InfinitePlace K ↦ w.IsReal)
      (Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal)) (fun _ ↦ by simp)
      (fun w ↦ ∑ φ ∈ Finset.univ.filter (fun φ ↦ InfinitePlace.mk φ = w), (φ x).re)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨φ, hφ⟩ := Finset.card_eq_one.mp
      ((InfinitePlace.card_filter_mk_eq w.1).trans (InfinitePlace.mult_isReal w))
    have hmem : w.1.embedding ∈ ({φ : K →+* ℂ | InfinitePlace.mk φ = w.1} : Finset _) := by
      simp [InfinitePlace.mk_embedding]
    have hφeq : φ = w.1.embedding := by rw [hφ, Finset.mem_singleton] at hmem; exact hmem.symm
    rw [hφ, Finset.sum_singleton, hφeq, ← InfinitePlace.embedding_of_isReal_apply w.2 x,
      Complex.ofReal_re]
  have h2 : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal),
        ∑ φ ∈ Finset.univ.filter (fun φ ↦ InfinitePlace.mk φ = w), (φ x).re =
      ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * (w.1.embedding x).re := by
    rw [Finset.sum_subtype (p := fun w : InfinitePlace K ↦ w.IsComplex)
      (Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal))
      (fun _ ↦ by simp [InfinitePlace.not_isReal_iff_isComplex])
      (fun w ↦ ∑ φ ∈ Finset.univ.filter (fun φ ↦ InfinitePlace.mk φ = w), (φ x).re)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hne : w.1.embedding ≠ ComplexEmbedding.conjugate w.1.embedding := fun heq ↦
      (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)
        (InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr heq.symm))
    have hpair : ({φ : K →+* ℂ | InfinitePlace.mk φ = w.1} : Finset _) =
        {w.1.embedding, ComplexEmbedding.conjugate w.1.embedding} := by
      refine Finset.eq_of_subset_of_card_le (fun φ hφ ↦ ?_)
        (by rw [Finset.card_pair hne, InfinitePlace.card_filter_mk_eq,
          InfinitePlace.mult_isComplex w])
      rw [Finset.mem_filter, ← w.1.mk_embedding, InfinitePlace.mk_eq_iff] at hφ
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hφ.2 with h1 | h2
      · exact Or.inl h1
      · right
        have hconj : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by
          ext y; simp
        rw [← hconj, h2]
    rw [hpair, Finset.sum_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]; ring
  rw [h1, h2]

namespace HermitianLattice

/-- Underlying $\mathcal{O}_K$-dual lattice $\Lambda^\vee \subseteq V^*$. -/
noncomputable def dualLattice (E : HermitianLattice K V) : Submodule (𝓞 K) (Module.Dual K V) :=
  E.lattice.dualLattice K

/-- Definitional characterization of `dualLattice` via `Submodule.dualLattice`. -/
lemma dualLattice_def (E : HermitianLattice K V) :
    dualLattice E = E.lattice.dualLattice K := by unfold dualLattice; rfl

private lemma isLattice_dualLattice (E : HermitianLattice K V) :
    (dualLattice E).IsFullLattice K := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let b0 := Module.finBasis K V
  have hscale : ∀ i, ∃ r : 𝓞 K, r ≠ 0 ∧ r • b0 i ∈ E.lattice := fun i ↦
    Submodule.IsLattice.exists_ne_zero_smul_mem K E.lattice E.isLattice.span_eq_top (b0 i)
  choose r hr0 hrmem using hscale
  let u : Fin (Module.finrank K V) → Kˣ := fun i ↦ Units.mk0 (algebraMap (𝓞 K) K (r i))
    ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr (hr0 i))
  let b := b0.unitsSMul u
  have hb_mem : ∀ i, b i ∈ E.lattice := fun i ↦ by
    rw [Basis.unitsSMul_apply]; change (algebraMap (𝓞 K) K (r i)) • b0 i ∈ E.lattice
    rw [algebraMap_smul]; exact hrmem i
  let M : Submodule (𝓞 K) V := Submodule.span (𝓞 K) (Set.range b)
  have hM_span : Submodule.span K (M : Set V) = ⊤ := by
    rw [eq_top_iff]; rintro v -; have hsp := b.span_eq; rw [eq_top_iff] at hsp
    exact Submodule.span_mono (fun _ hx ↦ Submodule.subset_span (R := 𝓞 K) hx)
      (hsp Submodule.mem_top)
  obtain ⟨D, hD0, hD⟩ :=
    Submodule.IsLattice.exists_ne_zero_forall_smul_mem K M hM_span E.isLattice.fg
  have hupper : dualLattice E ≤ Submodule.span (𝓞 K) (Set.range b.dualBasis) := by
    have hM_le : M ≤ E.lattice := Submodule.span_le.mpr (Set.range_subset_iff.mpr hb_mem)
    rw [dualLattice_def, ← b.dualLattice_span (R := 𝓞 K)]
    exact Submodule.dualLattice_antitone K hM_le
  have hlower : ∀ i, D • b.dualBasis i ∈ dualLattice E := by
    intro i
    rw [dualLattice_def, Submodule.mem_dualLattice]
    intro v hv
    rw [Submodule.mem_one]
    obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hD v hv)
    refine ⟨g i, ?_⟩
    have hmap := congrArg (b.dualBasis i) hg
    rw [Finsupp.sum, map_sum] at hmap
    have hsum : ∑ j ∈ g.support, b.dualBasis i (g j • b j) = algebraMap (𝓞 K) K (g i) := by
      rw [Finset.sum_eq_single i]
      · rw [← algebraMap_smul K, map_smul, Module.Basis.dualBasis_apply, b.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [← algebraMap_smul K, map_smul, Module.Basis.dualBasis_apply, b.repr_self,
          Finsupp.single_eq_of_ne hji.symm, smul_eq_mul, mul_zero]
      · intro hi
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul, map_zero]
    rw [hsum, ← algebraMap_smul K D v, map_smul] at hmap
    rw [LinearMap.smul_apply, ← algebraMap_smul K]
    exact hmap
  have hspan_fg : (Submodule.span (𝓞 K) (Set.range b.dualBasis)).FG :=
    ⟨Finset.univ.image b.dualBasis, by simp [Finset.coe_image]⟩
  let _ : Module.Finite (𝓞 K) (Submodule.span (𝓞 K) (Set.range b.dualBasis)) :=
    Module.Finite.iff_fg.mpr hspan_fg
  let _ : IsNoetherian (𝓞 K) (Submodule.span (𝓞 K) (Set.range b.dualBasis)) := inferInstance
  have _ : IsNoetherian (𝓞 K) (dualLattice E) :=
    isNoetherian_of_injective (Submodule.inclusion hupper) (Submodule.inclusion_injective hupper)
  have hfg : (dualLattice E).FG := (Submodule.fg_top _).mp (IsNoetherian.noetherian ⊤)
  refine { toIsLattice := Submodule.IsLattice.of_fg K hfg
           span_eq_top := eq_top_iff.mpr fun f _ ↦ ?_ }
  have hDne : (algebraMap (𝓞 K) K D) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr hD0
  rw [show f = (algebraMap (𝓞 K) K D)⁻¹ • ((algebraMap (𝓞 K) K D) • f) by
    rw [smul_smul, inv_mul_cancel₀ hDne, one_smul]]
  refine Submodule.smul_mem _ _ ?_
  have hmem_sum : ∑ i, f (b i) • (D • b.dualBasis i) ∈
      Submodule.span K ((dualLattice E : Submodule (𝓞 K) (Module.Dual K V)) : Set _) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hlower i))
  have heq : (algebraMap (𝓞 K) K D) • f = ∑ i, f (b i) • (D • b.dualBasis i) := by
    ext v
    have hfsum : f = ∑ i, f (b i) • b.dualBasis i := by
      ext w
      rw [LinearMap.sum_apply]
      simp_rw [LinearMap.smul_apply, Module.Basis.dualBasis_apply, smul_eq_mul,
        mul_comm (f (b _))]
      conv_lhs => rw [← b.sum_repr w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    conv_lhs => rw [hfsum, Finset.smul_sum]
    simp [smul_comm (algebraMap (𝓞 K) K D), algebraMap_smul]
  rwa [heq]

/-- Dual adelic Hermitian lattice $\overline{E}^\vee$ on `Module.Dual K V`. -/
noncomputable def dual (E : HermitianLattice K V) : HermitianLattice K (Module.Dual K V) where
  lattice := dualLattice E
  isLattice := isLattice_dualLattice E
  metric := let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice; E.metric.dual

/-- The metric component of `E.dual` equals `E.metric.dual`. -/
@[simp] lemma dual_metric (E : HermitianLattice K V) :
    E.dual.metric =
      let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      E.metric.dual := by unfold dual; rfl

/-- Membership characterization of `E.dual.lattice`. -/
lemma mem_dual_lattice (E : HermitianLattice K V) (f : Module.Dual K V) :
    f ∈ E.dual.lattice ↔ ∀ v ∈ E.lattice, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = f v := by
  change f ∈ dualLattice E ↔ _
  rw [dualLattice_def, Submodule.mem_dualLattice]
  simp_rw [Submodule.mem_one]

/-- Double dual compatibility: every `v ∈ E.lattice` lies in `E.dual.dual.lattice` via
`Module.evalEquiv K V`. -/
lemma eval_mem_dual_dual_lattice (E : HermitianLattice K V) {v : V} (hv : v ∈ E.lattice) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    Module.evalEquiv K V v ∈ E.dual.dual.lattice :=
  (mem_dual_lattice E.dual _).mpr fun f hf ↦ (mem_dual_lattice E f).mp hf v hv

/-- Cauchy–Schwarz pairing inequality `w (f v) ≤ E.dual.placeNorm w f * E.placeNorm w v`. -/
theorem apply_placeNorm_le_dual (E : HermitianLattice K V) (w : InfinitePlace K)
    (f : Module.Dual K V) (v : V) :
    w (f v) ≤ E.dual.placeNorm w f * E.placeNorm w v := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  by_cases hw : w.IsReal
  · have _ : CompleteSpace (ArchRealFiber E.metric ⟨w, hw⟩) := FiniteDimensional.completeSpace ℝ _
    let L := (ArchRealFiber.linearEquiv E.metric ⟨w, hw⟩).dualMap
      (placeFiberDual (w.embedding_of_isReal hw) ((1 : _) ⊗ₜ[K] f))
    have hL : L (ArchRealFiber.of ((1 : _) ⊗ₜ[K] v)) =
        (placeFiberDual (w.embedding_of_isReal hw) ((1 : _) ⊗ₜ[K] f)) ((1 : _) ⊗ₜ[K] v) := by
      dsimp only [L]; rw [LinearEquiv.dualMap_apply, ArchRealFiber.linearEquiv_apply]
    have hnorm : w (f v) = ‖L (ArchRealFiber.of ((1 : _) ⊗ₜ[K] v))‖ := by
      rw [hL, placeFiberDual_tmul_tmul, ScalarLift.val_one, mul_one, one_mul,
        ← InfinitePlace.norm_embedding_of_isReal hw (f v)]
    have hle : ‖L (ArchRealFiber.of ((1 : _) ⊗ₜ[K] v))‖ ≤
        ‖dualRiesz L‖ * ‖ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v)‖ := by
      rw [← dualRiesz_inner_apply]; exact norm_inner_le_norm _ _
    have hd : E.dual.placeNorm w f = ‖dualRiesz L‖ := by
      rw [placeNorm_of_isReal _ hw, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq, dual_metric]
      change ((E.metric.dual).realCore ⟨w, hw⟩).inner ((1 : _) ⊗ₜ[K] f) ((1 : _) ⊗ₜ[K] f) =
        ‖dualRiesz L‖ ^ 2
      rw [HermitianMetric.dual_realCore_inner, real_inner_self_eq_norm_sq]; rfl
    rw [hnorm, hd, E.placeNorm_of_isReal hw v]; exact hle
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have _ : CompleteSpace (ArchComplexFiber E.metric ⟨w, hc⟩) :=
      FiniteDimensional.completeSpace ℂ _
    let L := (ArchComplexFiber.linearEquiv E.metric ⟨w, hc⟩).dualMap
      (placeFiberDual w.embedding ((1 : _) ⊗ₜ[K] f))
    have hL : L (ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v)) =
        (placeFiberDual w.embedding ((1 : _) ⊗ₜ[K] f)) ((1 : _) ⊗ₜ[K] v) := by
      dsimp only [L]; rw [LinearEquiv.dualMap_apply, ArchComplexFiber.linearEquiv_apply]
    have hnorm : w (f v) = ‖L (ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v))‖ := by
      rw [hL, placeFiberDual_tmul_tmul, ScalarLift.val_one, mul_one, one_mul,
        ← InfinitePlace.norm_embedding_eq w (f v)]
    have hle : ‖L (ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v))‖ ≤
        ‖dualRiesz L‖ *
          ‖ArchComplexFiber.of (M := E.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] v)‖ := by
      rw [← dualRiesz_inner_apply]; exact norm_inner_le_norm _ _
    have hd : E.dual.placeNorm w f = ‖dualRiesz L‖ := by
      rw [placeNorm_of_isComplex _ hc, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, dual_metric]
      change RCLike.re (((E.metric.dual).complexCore ⟨w, hc⟩).inner ((1 : _) ⊗ₜ[K] f)
        ((1 : _) ⊗ₜ[K] f)) = ‖dualRiesz L‖ ^ 2
      rw [HermitianMetric.dual_complexCore_inner, ← norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
    rw [hnorm, hd, E.placeNorm_of_isComplex hc v]; exact hle

/-- Canonical Serre/trace dual adelic Hermitian lattice
$\overline{E}^\vee \otimes \overline{\omega}_K$ on `Module.Dual K V`, whose lattice consists of
`K`-linear forms taking $\mathbb{Z}$-integral trace values on `E.lattice`. -/
noncomputable def serreDual (E : HermitianLattice K V) : HermitianLattice K (Module.Dual K V) :=
  E.dual.smulFractionalIdeal (inverseDifferentIdeal K)

/-- Definitional expansion of `E.serreDual`. -/
lemma serreDual_def (E : HermitianLattice K V) :
    E.serreDual = E.dual.smulFractionalIdeal (inverseDifferentIdeal K) := by unfold serreDual; rfl

/-- The metric component of `E.serreDual` agrees with `E.metric.dual`. -/
@[simp] lemma serreDual_metric (E : HermitianLattice K V) :
    E.serreDual.metric =
      let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      E.metric.dual := by rw [serreDual_def, smulFractionalIdeal_metric, dual_metric]

/-- The place norm of `E.serreDual` at any infinite place agrees with that of `E.dual`. -/
@[simp] lemma placeNorm_serreDual (E : HermitianLattice K V) (w : InfinitePlace K)
    (f : Module.Dual K V) : E.serreDual.placeNorm w f = E.dual.placeNorm w f := by
  rw [serreDual_def, placeNorm_smulFractionalIdeal]

/-- Characterization of `(E.serreDual).lattice` as the $\mathbb{Z}$-trace dual of `E.lattice`. -/
theorem mem_serreDual_lattice (E : HermitianLattice K V) (f : Module.Dual K V) :
    f ∈ E.serreDual.lattice ↔ ∀ v ∈ E.lattice, ∃ n : ℤ, Algebra.trace ℚ K (f v) = n := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := inverseDifferentIdeal K
  have hIdual : (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := coe_inverseDifferentIdeal K
  let Ltr : Submodule (𝓞 K) (Module.Dual K V) :=
    { carrier := {g : Module.Dual K V | ∀ v ∈ E.lattice, ∃ n : ℤ, Algebra.trace ℚ K (g v) = n}
      zero_mem' := fun _ _ ↦ ⟨0, by simp⟩
      add_mem' := fun {g₁ g₂} h₁ h₂ v hv ↦ by
        obtain ⟨n₁, hn₁⟩ := h₁ v hv; obtain ⟨n₂, hn₂⟩ := h₂ v hv
        exact ⟨n₁ + n₂, by simp [map_add, hn₁, hn₂]⟩
      smul_mem' := fun c {g} hg v hv ↦ by
        have hcg : (c • g) v = g (c • v) := by
          rw [LinearMap.smul_apply, Algebra.smul_def, ← algebraMap_smul K c v, map_smul,
            smul_eq_mul]
        rw [hcg]; exact hg (c • v) (E.lattice.smul_mem c hv) }
  have h1 : (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.dual.lattice ≤ Ltr := by
    refine Submodule.smul_le.mpr fun a ha g hg v hv ↦ ?_
    obtain ⟨r, hr⟩ := (mem_dual_lattice E g).mp hg v hv
    have ha' : a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := hIdual ▸ ha
    have hr' : (algebraMap (𝓞 K) K r : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_one_iff _).mpr ⟨r, rfl⟩
    have hmem := (FractionalIdeal.mem_dual one_ne_zero).mp ha' _ hr'
    rw [Algebra.traceForm_apply] at hmem; obtain ⟨n, hn⟩ := hmem
    refine ⟨n, ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, ← hr, mul_comm, eq_intCast] at *
    exact hn.symm
  have h2 : ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • Ltr ≤
      E.dual.lattice := by
    refine Submodule.smul_le.mpr fun a ha g hg ↦ (mem_dual_lattice E _).mpr fun v hv ↦ ?_
    have hmem1 : (a * g v) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← FractionalIdeal.dual_dual (A := ℤ) (K := ℚ) (1 : FractionalIdeal (𝓞 K)⁰ K), ← hIdual,
        FractionalIdeal.mem_dual (Units.ne_zero I)]
      intro b hb
      have hba : b * a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        have hmul : (I : FractionalIdeal (𝓞 K)⁰ K) *
            ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel]; rfl
        rw [← hmul]; exact FractionalIdeal.mul_mem_mul hb ha
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hba
      rw [Algebra.traceForm_apply, RingHom.mem_range]
      have htr : Algebra.trace ℚ K (a * g v * b) = Algebra.trace ℚ K (g (r • v)) := by
        rw [show a * g v * b = b * a * g v by ring, ← hr, ← smul_eq_mul,
          ← map_smul (g : V →ₗ[K] K), algebraMap_smul K r v]
      obtain ⟨n, hn⟩ := hg (r • v) (E.lattice.smul_mem r hv)
      exact ⟨n, by rw [htr, hn, eq_intCast]⟩
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).mp hmem1
    exact ⟨c, hc.trans (by simp [LinearMap.smul_apply, smul_eq_mul])⟩
  rw [serreDual_def, smulFractionalIdeal_lattice]
  have hLtr : (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.dual.lattice = Ltr := by
    refine le_antisymm h1 ?_
    intro g hg
    have hone : (1 : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
      rw [← FractionalIdeal.coeSubmoduleHom_apply, ← FractionalIdeal.coeSubmoduleHom_apply,
        ← map_mul, ← Units.val_mul, mul_inv_cancel, FractionalIdeal.coeSubmoduleHom_apply]
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
    have hsm : ∀ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule *
        ((I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule,
        x • g ∈ (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.dual.lattice := fun x hx ↦
      Submodule.mul_induction_on hx
        (fun a ha b hb ↦ by
          rw [mul_smul]; exact Submodule.smul_mem_smul ha (h2 (Submodule.smul_mem_smul hb hg)))
        (fun x y hx hy ↦ by rw [add_smul]; exact Submodule.add_mem _ hx hy)
    simpa only [one_smul] using hsm 1 hone
  rw [hLtr]; rfl

/-- Exact Euclidean pairing formula linking `dualArchIsometry` to `Algebra.trace ℚ K`. -/
theorem inner_archEmbed_dualArchIsometry (E : HermitianLattice K V) (v : V)
    (f : Module.Dual K V) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    inner ℝ (E.archEmbed v)
        (HermitianMetric.dualArchIsometry E.metric
          (cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f))) =
      Algebra.trace ℚ K (f v) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  dsimp only; rw [ambientArchSpace.inner_eq, algebra_trace_eq_sum_infinitePlace]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    (Finset.sum_congr rfl fun w _ ↦ ?_)
  · have _ : CompleteSpace (ArchRealFiber E.metric w) := FiniteDimensional.completeSpace ℝ _
    rw [archEmbed_realPart, real_inner_comm, HermitianMetric.dualArchIsometry_realPart,
      HermitianMetric.dualRealEquiv_apply]
    have hval : ((cast (congrArg ambientArchSpace E.dual_metric)
        (E.dual.archEmbed f)).realPart w).val = (1 : _) ⊗ₜ[K] f := by
      rw [ambientArchSpace.cast_realPart E.dual_metric, archEmbed_realPart]
    rw [hval, dualRiesz_inner_apply, LinearEquiv.dualMap_apply, ArchRealFiber.linearEquiv_apply]
    change (placeFiberDual (w.1.embedding_of_isReal w.2) ((1 : _) ⊗ₜ[K] f)) ((1 : _) ⊗ₜ[K] v) = _
    rw [placeFiberDual_tmul_tmul, ScalarLift.val_one, mul_one, one_mul]
  · have _ : CompleteSpace (ArchComplexFiber E.metric w) := FiniteDimensional.completeSpace ℂ _
    rw [archEmbed_complexPart, HermitianMetric.dualArchIsometry_complexPart,
      HermitianMetric.dualComplexEquiv_apply, WeightedComplexFiber.inner_of_eq]
    have hval : ((cast (congrArg ambientArchSpace E.dual_metric)
        (E.dual.archEmbed f)).complexPart w).val = (1 : _) ⊗ₜ[K] f := by
      rw [ambientArchSpace.cast_complexPart E.dual_metric, archEmbed_complexPart]
    rw [hval]
    change 2 * RCLike.re (inner ℂ (ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v))
      (dualRiesz ((ArchComplexFiber.linearEquiv E.metric w).dualMap
        (placeFiberDual w.1.embedding ((1 : _) ⊗ₜ[K] f))))) = _
    rw [← inner_conj_symm (𝕜 := ℂ), RCLike.conj_re, dualRiesz_inner_apply,
      LinearEquiv.dualMap_apply, ArchComplexFiber.linearEquiv_apply]
    change 2 * RCLike.re ((placeFiberDual w.1.embedding ((1 : _) ⊗ₜ[K] f))
      ((1 : _) ⊗ₜ[K] v)) = _
    rw [placeFiberDual_tmul_tmul, ScalarLift.val_one, mul_one, one_mul, RCLike.re_eq_complex_re]

/-- Identification of the real lattice of `E.serreDual` with the Euclidean dual of `E.realLattice`
via `dualArchIsometry`. -/
theorem serreDual_realLattice_eq_comap_dual (E : HermitianLattice K V) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    Submodule.map (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
        E.serreDual_metric).toLinearMap).restrictScalars ℤ) E.serreDual.realLattice =
      ZLattice.comap ℝ (ZLattice.dual E.realLattice)
        (HermitianMetric.dualArchIsometry E.metric).toLinearEquiv.toLinearMap := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let Φ := HermitianMetric.dualArchIsometry E.metric
  have hmem_serre : ∀ x : ambientArchSpace E.metric.dual,
      x ∈ Submodule.map (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
          E.serreDual_metric).toLinearMap).restrictScalars ℤ) E.serreDual.realLattice ↔
        ∃ f ∈ E.serreDual.lattice,
          cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f) = x := by
    intro x; rw [Submodule.mem_map]; constructor
    · rintro ⟨z, hz, rfl⟩; obtain ⟨f, hf, rfl⟩ := (mem_realLattice E.serreDual z).mp hz
      refine ⟨f, hf, ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
        (funext fun w ↦ WeightedComplexFiber.ext ?_)⟩
      · rw [ambientArchSpace.cast_realPart E.dual_metric, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_coe, ambientArchSpace.linearEquivCast_realPart E.serreDual_metric,
          archEmbed_realPart, archEmbed_realPart]
      · rw [ambientArchSpace.cast_complexPart E.dual_metric, LinearMap.coe_restrictScalars,
          LinearEquiv.coe_coe, ambientArchSpace.linearEquivCast_complexPart E.serreDual_metric,
          archEmbed_complexPart, archEmbed_complexPart]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨E.serreDual.archEmbed f, (mem_realLattice E.serreDual _).mpr ⟨f, hf, rfl⟩,
        ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
          (funext fun w ↦ WeightedComplexFiber.ext ?_)⟩
      · rw [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
          ambientArchSpace.linearEquivCast_realPart E.serreDual_metric,
          ambientArchSpace.cast_realPart E.dual_metric, archEmbed_realPart, archEmbed_realPart]
      · rw [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
          ambientArchSpace.linearEquivCast_complexPart E.serreDual_metric,
          ambientArchSpace.cast_complexPart E.dual_metric,
          archEmbed_complexPart, archEmbed_complexPart]
  ext y
  rw [hmem_serre, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    ZLattice.mem_dual]
  constructor
  · rintro ⟨f, hf, rfl⟩ x hx
    obtain ⟨v, hv, rfl⟩ := (mem_realLattice E x).mp hx
    obtain ⟨n, hn⟩ := (mem_serreDual_lattice E f).mp hf v hv
    refine ⟨n, ?_⟩; rw [real_inner_comm]
    change inner ℝ (E.archEmbed v)
      (Φ (cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f))) = (n : ℝ)
    rw [inner_archEmbed_dualArchIsometry E v f, hn, Rat.cast_intCast]
  · intro hy
    let b0 := Module.finBasis K V
    have hscale : ∀ i, ∃ r : 𝓞 K, r ≠ 0 ∧ r • b0 i ∈ E.lattice := fun i ↦
      Submodule.IsLattice.exists_ne_zero_smul_mem K E.lattice E.isLattice.span_eq_top (b0 i)
    choose r hr0 hrmem using hscale
    let u : Fin (Module.finrank K V) → Kˣ := fun i ↦ Units.mk0 (algebraMap (𝓞 K) K (r i))
      ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr (hr0 i))
    let b := b0.unitsSMul u
    have hb_mem : ∀ i, b i ∈ E.lattice := fun i ↦ by
      rw [Basis.unitsSMul_apply]; change (algebraMap (𝓞 K) K (r i)) • b0 i ∈ E.lattice
      rw [algebraMap_smul]; exact hrmem i
    let bK := NumberField.integralBasis K
    have hbK_mem : ∀ k, ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = bK k := fun k ↦
      ⟨RingOfIntegers.basis K k, (NumberField.integralBasis_apply K k).symm⟩
    choose aK haK using hbK_mem
    have hcoeff : ∀ i k, ∃ n : ℤ,
        inner ℝ (Φ y) (E.archEmbed (bK k • b i)) = (n : ℝ) := fun i k ↦ by
      have hmem : bK k • b i ∈ E.lattice := by
        rw [← haK k, algebraMap_smul]; exact E.lattice.smul_mem (aK k) (hb_mem i)
      exact hy _ ((mem_realLattice E _).mpr ⟨_, hmem, rfl⟩)
    choose n hn using hcoeff
    let trMap : K →ₗ[ℚ] Module.Dual ℚ K := Algebra.traceForm ℚ K
    have htr_inj : Function.Injective trMap :=
      LinearMap.ker_eq_bot.mp (_root_.traceForm_nondegenerate ℚ K).ker_eq_bot
    let trEquiv := LinearEquiv.ofBijective trMap ⟨htr_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℚ) (V := K)).symm).mp htr_inj⟩
    let c : Fin (Module.finrank K V) → K := fun i ↦
      trEquiv.symm (∑ k, (n i k : ℚ) • bK.dualBasis k)
    let f : Module.Dual K V := ∑ i, c i • b.dualBasis i
    have hf_trace : ∀ i k, Algebra.trace ℚ K (f (bK k • b i)) = (n i k : ℚ) := fun i k ↦ by
      have hfb : f (b i) = c i := by
        simp [f, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.single_apply]
      rw [map_smul, smul_eq_mul, hfb, mul_comm]
      have hck := congrArg (fun φ ↦ φ (bK k))
        (LinearEquiv.apply_symm_apply trEquiv (∑ m, (n i m : ℚ) • bK.dualBasis m))
      change (trEquiv (c i)) (bK k) = _ at hck
      change trMap (c i) (bK k) = _ at hck
      rw [Algebra.traceForm_apply] at hck
      rw [hck, LinearMap.sum_apply]
      simp [LinearMap.smul_apply, Finsupp.single_apply]
    let E0 : HermitianLattice K V :=
      { lattice := Submodule.span (𝓞 K) (Set.range b)
        isLattice := Submodule.isFullLattice_span (Set.finite_range b) b.span_eq
        metric := E.metric }
    have hE0 : ∀ w : V, E0.archEmbed w = E.archEmbed w := fun w ↦
      ambientArchSpace.ext
        (funext fun _ ↦ ArchRealFiber.ext (by rw [archEmbed_realPart, archEmbed_realPart]))
        (funext fun _ ↦ WeightedComplexFiber.ext
          (by rw [archEmbed_complexPart, archEmbed_complexPart]))
    have hpair_eq : ∀ z ∈ E0.realLattice,
        inner ℝ (Φ y) z =
          inner ℝ (Φ (cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f))) z :=
      fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := (mem_realLattice E0 z).mp hz
      rw [hE0 w]
      conv_rhs => rw [real_inner_comm, inner_archEmbed_dualArchIsometry]
      obtain ⟨g, hgw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
      have hdecomp : w = ∑ i : Fin (Module.finrank K V),
          ∑ k : Free.ChooseBasisIndex ℤ (𝓞 K),
            ((RingOfIntegers.basis K).repr (g i) k) • (bK k • b i) := by
        rw [← hgw, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hgi := ((RingOfIntegers.basis K).sum_repr (g i)).symm
        conv_lhs => rw [hgi, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← algebraMap_smul K (_ • _), map_zsmul, ← Int.cast_smul_eq_zsmul K,
          ← NumberField.integralBasis_apply K k, smul_assoc, Int.cast_smul_eq_zsmul]
      rw [hdecomp]
      simp only [map_sum, map_zsmul, inner_sum, Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hn i k, zsmul_eq_mul,
        Rat.cast_mul, Rat.cast_intCast, hf_trace i k, Rat.cast_intCast]
    have hΦeq :
        Φ y = Φ (cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f)) := by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      have hzero : ∀ x : ambientArchSpace E.metric,
          inner ℝ (Φ y - Φ (cast (congrArg ambientArchSpace E.dual_metric)
            (E.dual.archEmbed f))) x = 0 := fun x ↦ by
        have hx : x ∈ Submodule.span ℝ (E0.realLattice : Set (ambientArchSpace E.metric)) := by
          rw [(instIsZLatticeRealLattice E0).span_top]; exact Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem z hz => rw [inner_sub_left, hpair_eq z hz, sub_self]
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
        | smul _ _ _ hu => rw [inner_smul_right, hu, mul_zero]
      exact hzero _
    have hyf : y = cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f) :=
      Φ.injective hΦeq
    refine ⟨f, (mem_serreDual_lattice E f).mpr fun v hv ↦ ?_, hyf.symm⟩
    obtain ⟨m, hm⟩ := hy (E.archEmbed v) ((mem_realLattice E _).mpr ⟨v, hv, rfl⟩)
    have hm' :
        inner ℝ (E.archEmbed v)
          (Φ (cast (congrArg ambientArchSpace E.dual_metric) (E.dual.archEmbed f))) = (m : ℝ) := by
      rw [real_inner_comm, ← hyf]; exact hm
    rw [inner_archEmbed_dualArchIsometry] at hm'; exact ⟨m, by exact_mod_cast hm'⟩

/-- Non-degeneracy witness for `dual` and `serreDual` over `ℚ²`. -/
private theorem exists_nondegenerate_duality_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧ 0 < E.dual.covolume ∧ 0 < E.serreDual.covolume := by
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    (HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ) |>.comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  refine ⟨E, ?_, covolume_pos _, covolume_pos _⟩
  rw [rank_def, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self, mul_one]

end HermitianLattice
end DualityOperations
end PaperLib.AlgebraicGeometry.Hermitian
