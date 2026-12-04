/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.AdelicNormedLattice

/-!
# Subspaces, Orthogonal Quotients, and Divisor Twists of Adelic Hermitian Lattices

This module constructs functorial subspace restrictions, orthogonal quotient metrics, fractional
ideal scalings, and Arakelov divisor twists on `HermitianMetric` and `HermitianLattice`:

- `HermitianMetric.subspace`, `HermitianMetric.quotient`, `HermitianMetric.twistDivisor`,
  `HermitianMetric.subspaceArchIsometry`: metric restrictions, orthogonal quotient metrics, divisor
  twists, and ambient isometric embeddings;
- `HermitianLattice.smulFractionalIdeal`, `HermitianLattice.twistDivisor`,
  `HermitianLattice.subspace`, `HermitianLattice.quotient`: lattice-level operations preserving the
  full $\mathcal{O}_K$-lattice property, exact subspace norm preservation `placeNorm_subspace`, and
  the quotient norm contraction inequality `placeNorm_quotient_le`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianMetric.subspace`, `HermitianMetric.quotient`,
  `HermitianMetric.twistDivisor`, `HermitianMetric.subspaceArchIsometry`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.smulFractionalIdeal`,
  `HermitianLattice.twistDivisor`, `HermitianLattice.subspace`, `HermitianLattice.quotient`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.ambientArchSpace.cast_realPart`,
  `PaperLib.AlgebraicGeometry.Hermitian.ambientArchSpace.cast_complexPart`: transport lemmas for
  `ambientArchSpace` along metric equalities.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.placeNorm_smulFractionalIdeal`,
  `HermitianLattice.placeNorm_twistDivisor`, `HermitianLattice.placeNorm_subspace`,
  `HermitianLattice.placeNorm_quotient_le`, `HermitianLattice.mem_subspace_lattice`, and
  `HermitianLattice.mem_quotient_lattice`.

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

section CastHelpers

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]

/-- Transporting a real-place coordinate across metric equality via `cast`. -/
lemma ambientArchSpace.cast_realPart {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂)
    (z : ambientArchSpace M₁) (w : {w : InfinitePlace K // w.IsReal}) :
    ((cast (congrArg ambientArchSpace h) z).realPart w).val = (z.realPart w).val := by
  subst h; rfl

/-- Transporting a complex-place coordinate across metric equality via `cast`. -/
lemma ambientArchSpace.cast_complexPart {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂)
    (z : ambientArchSpace M₁) (w : {w : InfinitePlace K // w.IsComplex}) :
    ((cast (congrArg ambientArchSpace h) z).complexPart w).val = (z.complexPart w).val := by
  subst h; rfl

lemma ambientArchSpace.linearEquivCast_realPart {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂)
    (z : ambientArchSpace M₁) (w : {w : InfinitePlace K // w.IsReal}) :
    ((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) h z).realPart w).val =
      (z.realPart w).val := by
  subst h; rfl

lemma ambientArchSpace.linearEquivCast_complexPart {M₁ M₂ : HermitianMetric K V} (h : M₁ = M₂)
    (z : ambientArchSpace M₁) (w : {w : InfinitePlace K // w.IsComplex}) :
    ((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) h z).complexPart w).val =
      (z.complexPart w).val := by
  subst h; rfl

end CastHelpers

section CoreHelpers

@[instance_reducible]
private noncomputable def opCoreComap {𝕜 F F' : Type*} [RCLike 𝕜]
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

@[instance_reducible]
private noncomputable def opCoreOfInner {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] : InnerProductSpace.Core 𝕜 F where
  inner := inner 𝕜
  conj_inner_symm x y := inner_conj_symm (𝕜 := 𝕜) x y
  re_inner_nonneg _ := inner_self_nonneg
  add_left := inner_add_left
  smul_left := inner_smul_left
  definite _ hx := inner_self_eq_zero.mp hx

private noncomputable def quotientCongr {𝕜 E₁ E₂ : Type*} [Field 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    (S : Submodule 𝕜 E₁) (e : E₁ ≃ₗ[𝕜] E₂) :
    (E₁ ⧸ S) ≃ₗ[𝕜] (E₂ ⧸ S.map e.toLinearMap) :=
  LinearEquiv.ofLinearMap (S.mapQ (S.map e.toLinearMap) e.toLinearMap (Submodule.le_comap_map _ _))
    ((S.map e.toLinearMap).mapQ S e.symm.toLinearMap (by rintro _ ⟨x, hx, rfl⟩; simpa using hx))
    (by apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with | H x => simp)
    (by apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with | H x => simp)

private lemma quotientCongr_mk {𝕜 E₁ E₂ : Type*} [Field 𝕜]
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    (S : Submodule 𝕜 E₁) (e : E₁ ≃ₗ[𝕜] E₂) (x : E₁) :
    quotientCongr S e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := rfl

end CoreHelpers

namespace HermitianMetric
section Operations

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]

/-- Restrict a `HermitianMetric` on `V` to a `K`-subspace `U : Submodule K V`. -/
noncomputable def subspace (M : HermitianMetric K V) (U : Submodule K V) :
    HermitianMetric K U where
  realCore w :=
    opCoreComap (M.realCore w) (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype)
      (placeFiberMap_injective _ U.subtype_injective)
  complexCore w :=
    opCoreComap (M.complexCore w) (placeFiberMap w.1.embedding U.subtype)
      (placeFiberMap_injective _ U.subtype_injective)

@[simp] lemma subspace_realCore_inner (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) U) :
    ((M.subspace U).realCore w).inner x y =
      (M.realCore w).inner (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype x)
        (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype y) := by
  unfold subspace opCoreComap; rfl

@[simp] lemma subspace_complexCore_inner (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) (x y : PlaceFiber w.1.embedding U) :
    ((M.subspace U).complexCore w).inner x y =
      (M.complexCore w).inner (placeFiberMap w.1.embedding U.subtype x)
        (placeFiberMap w.1.embedding U.subtype y) := by
  unfold subspace opCoreComap; rfl

/-- The embedded subspace inside the real archimedean fiber `ArchRealFiber M w`. -/
noncomputable def quotientRealSub (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal}) : Submodule ℝ (ArchRealFiber M w) :=
  (LinearMap.range (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype)).map
    (ArchRealFiber.linearEquiv M w).symm.toLinearMap

/-- The embedded subspace inside the complex archimedean fiber `ArchComplexFiber M w`. -/
noncomputable def quotientComplexSub (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) : Submodule ℂ (ArchComplexFiber M w) :=
  (LinearMap.range (placeFiberMap w.1.embedding U.subtype)).map
    (ArchComplexFiber.linearEquiv M w).symm.toLinearMap

/-- Canonical `ℝ`-linear isomorphism identifying the quotient fiber with
`ArchRealFiber M w ⧸ quotientRealSub M U w`. -/
noncomputable def quotientRealEquiv (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal}) :
    PlaceFiber (w.1.embedding_of_isReal w.2) (V ⧸ U) ≃ₗ[ℝ]
      ArchRealFiber M w ⧸ quotientRealSub M U w :=
  (placeFiberQuotient (w.1.embedding_of_isReal w.2) U).trans
    (quotientCongr (LinearMap.range (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype))
      (ArchRealFiber.linearEquiv M w).symm)

/-- Canonical `ℂ`-linear isomorphism identifying the quotient fiber with
`ArchComplexFiber M w ⧸ quotientComplexSub M U w`. -/
noncomputable def quotientComplexEquiv (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    PlaceFiber w.1.embedding (V ⧸ U) ≃ₗ[ℂ] ArchComplexFiber M w ⧸ quotientComplexSub M U w :=
  (placeFiberQuotient w.1.embedding U).trans
    (quotientCongr (LinearMap.range (placeFiberMap w.1.embedding U.subtype))
      (ArchComplexFiber.linearEquiv M w).symm)

lemma quotientRealEquiv_tmul_mk (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsReal}) (a : ScalarLift (w.1.embedding_of_isReal w.2))
    (v : V) :
    quotientRealEquiv M U w (a ⊗ₜ[K] U.mkQ v) =
      Submodule.Quotient.mk (ArchRealFiber.of (M := M) (w := w) (a ⊗ₜ[K] v)) := by
  unfold quotientRealEquiv quotientRealSub
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, placeFiberQuotient_tmul_mk, quotientCongr_mk,
    ArchRealFiber.linearEquiv_symm_apply]

lemma quotientComplexEquiv_tmul_mk (M : HermitianMetric K V) (U : Submodule K V)
    (w : {w : InfinitePlace K // w.IsComplex}) (a : ScalarLift w.1.embedding) (v : V) :
    quotientComplexEquiv M U w (a ⊗ₜ[K] U.mkQ v) =
      Submodule.Quotient.mk (ArchComplexFiber.of (M := M) (w := w) (a ⊗ₜ[K] v)) := by
  unfold quotientComplexEquiv quotientComplexSub
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, placeFiberQuotient_tmul_mk, quotientCongr_mk,
    ArchComplexFiber.linearEquiv_symm_apply]

/-- Induced quotient `HermitianMetric` on `V ⧸ U` via orthogonal complements at every infinite
place. -/
noncomputable def quotient (M : HermitianMetric K V) [FiniteDimensional K V]
    (U : Submodule K V) : HermitianMetric K (V ⧸ U) where
  realCore w :=
    let S := quotientRealSub M U w
    have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
    let e := S.quotientEquivOrthogonal.toLinearMap.comp (quotientRealEquiv M U w).toLinearMap
    opCoreComap opCoreOfInner e
      (S.quotientEquivOrthogonal.injective.comp (quotientRealEquiv M U w).injective)
  complexCore w :=
    let S := quotientComplexSub M U w
    have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ _
    let e := S.quotientEquivOrthogonal.toLinearMap.comp (quotientComplexEquiv M U w).toLinearMap
    opCoreComap opCoreOfInner e
      (S.quotientEquivOrthogonal.injective.comp (quotientComplexEquiv M U w).injective)

lemma quotient_realCore_inner (M : HermitianMetric K V) [FiniteDimensional K V]
    (U : Submodule K V) (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) (V ⧸ U)) :
    ((M.quotient U).realCore w).inner x y =
      let S := quotientRealSub M U w
      have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
      inner ℝ (S.quotientEquivOrthogonal (quotientRealEquiv M U w x))
        (S.quotientEquivOrthogonal (quotientRealEquiv M U w y)) := by
  unfold quotient opCoreComap opCoreOfInner; rfl

lemma quotient_complexCore_inner (M : HermitianMetric K V) [FiniteDimensional K V]
    (U : Submodule K V) (w : {w : InfinitePlace K // w.IsComplex})
    (x y : PlaceFiber w.1.embedding (V ⧸ U)) :
    ((M.quotient U).complexCore w).inner x y =
      let S := quotientComplexSub M U w
      have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ _
      inner ℂ (S.quotientEquivOrthogonal (quotientComplexEquiv M U w x))
        (S.quotientEquivOrthogonal (quotientComplexEquiv M U w y)) := by
  unfold quotient opCoreComap opCoreOfInner; rfl

/-- Twist a `HermitianMetric` by an Arakelov divisor `D`, scaling place `w` by
`exp (-D.infPart w)`. -/
noncomputable def twistDivisor (M : HermitianMetric K V) (D : ArakelovDivisor K) :
    HermitianMetric K V :=
  M.scale (fun w ↦ Real.exp (-D.infPart w)) (fun _ ↦ Real.exp_pos _)

lemma twistDivisor_def (M : HermitianMetric K V) (D : ArakelovDivisor K) :
    M.twistDivisor D = M.scale (fun w ↦ Real.exp (-D.infPart w)) (fun _ ↦ Real.exp_pos _) := by
  unfold twistDivisor; rfl

/-- Canonical `ℝ`-linear isometric embedding of the subspace ambient space into the ambient
space. -/
noncomputable def subspaceArchIsometry (M : HermitianMetric K V) (U : Submodule K V) :
    ambientArchSpace (M.subspace U) →ₗᵢ[ℝ] ambientArchSpace M where
  toFun z :=
    ⟨fun w ↦ ArchRealFiber.of (M := M) (w := w)
        (placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype (z.realPart w).val),
     fun w ↦ WeightedComplexFiber.of (M := M) (w := w)
        (placeFiberMap w.1.embedding U.subtype (z.complexPart w).val)⟩
  map_add' _ _ := by ext w <;> exact map_add _ _ _
  map_smul' r x := by
    ext w
    · exact map_smul _ _ _
    · change placeFiberMap _ U.subtype ((r : ℂ) • (x.complexPart w).val) =
        (r : ℂ) • placeFiberMap _ U.subtype (x.complexPart w).val
      exact map_smul _ _ _
  norm_map' x := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
      ambientArchSpace.norm_sq_eq]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
      (Finset.sum_congr rfl fun w _ ↦ ?_)
    · rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
        RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq,
        subspace_realCore_inner]; rfl
    · rw [WeightedComplexFiber.norm_of_sq_eq, WeightedComplexFiber.norm_of_sq_eq,
        norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq,
        subspace_complexCore_inner]; rfl

@[simp] lemma subspaceArchIsometry_realPart (M : HermitianMetric K V) (U : Submodule K V)
    (z : ambientArchSpace (M.subspace U)) (w : {w : InfinitePlace K // w.IsReal}) :
    ((subspaceArchIsometry M U z).realPart w).val =
      placeFiberMap (w.1.embedding_of_isReal w.2) U.subtype (z.realPart w).val := by
  unfold subspaceArchIsometry; rfl

@[simp] lemma subspaceArchIsometry_complexPart (M : HermitianMetric K V) (U : Submodule K V)
    (z : ambientArchSpace (M.subspace U)) (w : {w : InfinitePlace K // w.IsComplex}) :
    ((subspaceArchIsometry M U z).complexPart w).val =
      placeFiberMap w.1.embedding U.subtype (z.complexPart w).val := by
  unfold subspaceArchIsometry; rfl

end Operations
end HermitianMetric

section LatticeOperations

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma isLattice_smul_fractionalIdeal {Λ : Submodule (𝓞 K) V}
    (hΛ : Submodule.IsFullLattice K Λ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule.IsFullLattice K (((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) • Λ) where
  toIsLattice := Submodule.IsLattice.of_fg K (by
    classical
    obtain ⟨sI, hsI⟩ := FractionalIdeal.fg_unit I; obtain ⟨sΛ, hsΛ⟩ := hΛ.fg
    let S : Finset V := (sI.product sΛ).image fun p ↦ p.1 • p.2
    refine ⟨S, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]; rintro z hz
      obtain ⟨⟨a, v⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      obtain ⟨ha, hv⟩ := Finset.mem_product.mp hp
      exact Submodule.smul_mem_smul (hsI ▸ Submodule.subset_span ha)
        (hsΛ ▸ Submodule.subset_span hv)
    · rw [Submodule.smul_le]; intro a ha v hv; rw [← hsI] at ha; rw [← hsΛ] at hv
      induction ha using Submodule.span_induction with
      | mem x hx =>
        induction hv using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩))
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact Submodule.add_mem _ h₁ h₂
        | smul r _ _ hy => rw [smul_comm]; exact Submodule.smul_mem _ r hy
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [add_smul]; exact Submodule.add_mem _ h₁ h₂
      | smul r _ _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ r hx)
  span_eq_top := by
    obtain ⟨c, hcI, hc0⟩ := (Submodule.ne_bot_iff _).mp
      (FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero I))
    have hmul : ∀ u ∈ Submodule.span K (Λ : Set V),
        c • u ∈ Submodule.span K ((((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) • Λ :
          Submodule (𝓞 K) V) : Set V) := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (Submodule.smul_mem_smul hcI hy)
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
      | smul a _ _ hy => rw [smul_comm]; exact Submodule.smul_mem _ a hy
    rw [eq_top_iff]; rintro x -
    rw [show x = c • (c⁻¹ • x) by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]]
    exact hmul (c⁻¹ • x) (hΛ.span_eq_top ▸ Submodule.mem_top)

namespace HermitianLattice

/-- Scale the underlying $\mathcal{O}_K$-lattice by an invertible fractional ideal `I`. -/
noncomputable def smulFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) : HermitianLattice K V where
  lattice := ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) • E.lattice
  isLattice := isLattice_smul_fractionalIdeal E.isLattice I
  metric := E.metric

@[simp] lemma smulFractionalIdeal_lattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) :
    (E.smulFractionalIdeal I).lattice =
      ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) • E.lattice := by
  unfold smulFractionalIdeal; rfl

@[simp] lemma smulFractionalIdeal_metric (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) :
    (E.smulFractionalIdeal I).metric = E.metric := by unfold smulFractionalIdeal; rfl

@[simp] lemma placeNorm_smulFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) (w : InfinitePlace K) (v : V) :
    (E.smulFractionalIdeal I).placeNorm w v = E.placeNorm w v :=
  placeNorm_eq_of_metric_eq (smulFractionalIdeal_metric I E) w v

/-- Twist an adelic Hermitian lattice `E` by an Arakelov divisor `D`, forming
$\overline{E}(D) := \overline{E} \otimes \overline{\mathcal{O}_K(D)}$ on the same underlying
$K$-vector space `V`. -/
noncomputable def twistDivisor (D : ArakelovDivisor K) (E : HermitianLattice K V) :
    HermitianLattice K V where
  lattice := (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice
  isLattice := isLattice_smul_fractionalIdeal E.isLattice D.fractionalIdeal
  metric := E.metric.twistDivisor D

@[simp] lemma twistDivisor_lattice (D : ArakelovDivisor K) (E : HermitianLattice K V) :
    (E.twistDivisor D).lattice =
      (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule • E.lattice := by
  unfold twistDivisor; rfl

@[simp] lemma twistDivisor_metric (D : ArakelovDivisor K) (E : HermitianLattice K V) :
    (E.twistDivisor D).metric = E.metric.twistDivisor D := by unfold twistDivisor; rfl

@[simp]
lemma placeNorm_twistDivisor (D : ArakelovDivisor K) (E : HermitianLattice K V)
    (w : InfinitePlace K) (v : V) :
    (E.twistDivisor D).placeNorm w v = Real.exp (-D.infPart w) * E.placeNorm w v := by
  have hm : (E.twistDivisor D).metric =
      (E.scaleMetric (fun w ↦ Real.exp (-D.infPart w)) (fun _ ↦ Real.exp_pos _)).metric := by
    rw [twistDivisor_metric, scaleMetric_metric]; rw [HermitianMetric.twistDivisor_def]
  exact (placeNorm_eq_of_metric_eq hm w v).trans
    (E.placeNorm_scaleMetric (fun w ↦ Real.exp (-D.infPart w)) (fun _ ↦ Real.exp_pos _) w v)

/-- Restrict an adelic Hermitian lattice `E` to a `K`-subspace `U : Submodule K V` with
underlying lattice `E.lattice ∩ U`. -/
noncomputable def subspace (E : HermitianLattice K V) (U : Submodule K V) :
    HermitianLattice K U where
  lattice := E.lattice.comap (U.subtype.restrictScalars (𝓞 K))
  isLattice :=
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    let _ : Module.Finite (𝓞 K) E.lattice := Module.Finite.iff_fg.mpr E.isLattice.fg
    let _ : IsNoetherian (𝓞 K) E.lattice := inferInstance
    have hfg : (E.lattice.comap (U.subtype.restrictScalars (𝓞 K))).FG := by
      let e : E.lattice.comap (U.subtype.restrictScalars (𝓞 K)) →ₗ[𝓞 K] E.lattice :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective e := fun a b hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : E.lattice ↦ (z : V)) hab))
      have _ : IsNoetherian (𝓞 K) (E.lattice.comap (U.subtype.restrictScalars (𝓞 K))) :=
        isNoetherian_of_injective e hinj
      exact (Submodule.fg_top _).mp (IsNoetherian.noetherian ⊤)
    { toIsLattice := Submodule.IsLattice.of_fg K hfg
      span_eq_top := eq_top_iff.mpr fun u _ ↦ by
        obtain ⟨r, hr0, hru⟩ :=
          Submodule.IsLattice.exists_ne_zero_smul_mem K E.lattice E.isLattice.span_eq_top (u : V)
        have hrK : (algebraMap (𝓞 K) K r) ≠ 0 :=
          (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr hr0
        rw [show u = (algebraMap (𝓞 K) K r)⁻¹ • (r • u) by
          ext1; change (u : V) = (algebraMap (𝓞 K) K r)⁻¹ • (r • (u : V))
          rw [← algebraMap_smul K r (u : V), smul_smul, inv_mul_cancel₀ hrK, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hru) }
  metric := E.metric.subspace U

@[simp] lemma subspace_lattice (E : HermitianLattice K V) (U : Submodule K V) :
    (E.subspace U).lattice = E.lattice.comap (U.subtype.restrictScalars (𝓞 K)) := by
  unfold subspace; rfl

@[simp] lemma subspace_metric (E : HermitianLattice K V) (U : Submodule K V) :
    (E.subspace U).metric = E.metric.subspace U := by unfold subspace; rfl

lemma mem_subspace_lattice (E : HermitianLattice K V) (U : Submodule K V) (u : U) :
    u ∈ (E.subspace U).lattice ↔ (u : V) ∈ E.lattice := by rw [subspace_lattice]; rfl

/-- Restricting an adelic Hermitian lattice to a subspace preserves placewise norms. -/
@[simp]
lemma placeNorm_subspace (E : HermitianLattice K V) (U : Submodule K V)
    (w : InfinitePlace K) (u : U) :
    (E.subspace U).placeNorm w u = E.placeNorm w (u : V) := by
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
      norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, RCLike.re_to_real,
      ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq, subspace_metric,
      HermitianMetric.subspace_realCore_inner, placeFiberMap_tmul, Submodule.subtype_apply]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq,
      subspace_metric, HermitianMetric.subspace_complexCore_inner, placeFiberMap_tmul,
      Submodule.subtype_apply]

@[simp] lemma globalNormSq_subspace (E : HermitianLattice K V) (U : Submodule K V) (u : U) :
    (E.subspace U).globalNormSq u = E.globalNormSq (u : V) := by simp [globalNormSq_def]

lemma archEmbed_subspace (E : HermitianLattice K V) (U : Submodule K V) (u : U) :
    HermitianMetric.subspaceArchIsometry E.metric U
        (cast (congrArg ambientArchSpace (subspace_metric E U)) ((E.subspace U).archEmbed u)) =
      E.archEmbed (u : V) := by
  refine ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
    (funext fun w ↦ WeightedComplexFiber.ext ?_)
  · rw [HermitianMetric.subspaceArchIsometry_realPart,
      ambientArchSpace.cast_realPart (subspace_metric E U),
      archEmbed_realPart, archEmbed_realPart]
    exact placeFiberMap_tmul (w.1.embedding_of_isReal w.2) U.subtype _ u
  · rw [HermitianMetric.subspaceArchIsometry_complexPart,
      ambientArchSpace.cast_complexPart (subspace_metric E U),
      archEmbed_complexPart, archEmbed_complexPart]
    exact placeFiberMap_tmul w.1.embedding U.subtype _ u

/-- Quotient adelic Hermitian lattice `E / U` on `V ⧸ U` with image lattice and orthogonal
quotient metric. -/
noncomputable def quotient (E : HermitianLattice K V) (U : Submodule K V) :
    HermitianLattice K (V ⧸ U) where
  lattice := E.lattice.map (U.mkQ.restrictScalars (𝓞 K))
  isLattice := Submodule.isFullLattice_map E.lattice U.mkQ U.mkQ_surjective
  metric := let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
            E.metric.quotient U

@[simp] lemma quotient_lattice (E : HermitianLattice K V) (U : Submodule K V) :
    (E.quotient U).lattice = E.lattice.map (U.mkQ.restrictScalars (𝓞 K)) := by unfold quotient; rfl

@[simp] lemma quotient_metric (E : HermitianLattice K V) (U : Submodule K V) :
    (E.quotient U).metric =
      let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
      E.metric.quotient U := by unfold quotient; rfl

lemma mem_quotient_lattice (E : HermitianLattice K V) (U : Submodule K V) (q : V ⧸ U) :
    q ∈ (E.quotient U).lattice ↔ ∃ v ∈ E.lattice, U.mkQ v = q := Submodule.mem_map

/-- Orthogonal quotient projection is norm-nonincreasing at every infinite place `w`. -/
theorem placeNorm_quotient_le (E : HermitianLattice K V) (U : Submodule K V)
    (w : InfinitePlace K) (v : V) :
    (E.quotient U).placeNorm w (U.mkQ v) ≤ E.placeNorm w v := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
      RCLike.re_to_real, ArchRealFiber.inner_of_eq, quotient_metric]
    change ((E.metric.quotient U).realCore ⟨w, hw⟩).inner
      ((1 : _) ⊗ₜ[K] U.mkQ v) ((1 : _) ⊗ₜ[K] U.mkQ v) ≤ _
    let S := HermitianMetric.quotientRealSub E.metric U ⟨w, hw⟩
    have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ _
    let x : ArchRealFiber E.metric ⟨w, hw⟩ := ArchRealFiber.of ((1 : _) ⊗ₜ[K] v)
    rw [HermitianMetric.quotient_realCore_inner, HermitianMetric.quotientRealEquiv_tmul_mk]
    have hq : Submodule.Quotient.mk (p := S) x =
        Submodule.Quotient.mk (p := S) (x - S.starProjection x) :=
      (Submodule.Quotient.eq S).mpr (by simp)
    change inner ℝ (S.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S) x))
        (S.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S) x)) ≤ ‖x‖ ^ 2
    rw [hq, Submodule.quotientEquivOrthogonal_mk _ _ (S.sub_starProjection_mem_orthogonal x),
      real_inner_self_eq_norm_sq]
    change ‖x - S.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [← Submodule.starProjection_orthogonal_val,
      Submodule.norm_sq_eq_add_norm_sq_starProjection x S]
    linarith [sq_nonneg ‖S.starProjection x‖]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      ArchComplexFiber.inner_of_eq, quotient_metric]
    change RCLike.re (((E.metric.quotient U).complexCore ⟨w, hc⟩).inner
      ((1 : _) ⊗ₜ[K] U.mkQ v) ((1 : _) ⊗ₜ[K] U.mkQ v)) ≤ _
    let S := HermitianMetric.quotientComplexSub E.metric U ⟨w, hc⟩
    have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ _
    let x : ArchComplexFiber E.metric ⟨w, hc⟩ := ArchComplexFiber.of ((1 : _) ⊗ₜ[K] v)
    rw [HermitianMetric.quotient_complexCore_inner, HermitianMetric.quotientComplexEquiv_tmul_mk]
    have hq : Submodule.Quotient.mk (p := S) x =
        Submodule.Quotient.mk (p := S) (x - S.starProjection x) :=
      (Submodule.Quotient.eq S).mpr (by simp)
    change RCLike.re (inner ℂ (S.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S) x))
        (S.quotientEquivOrthogonal (Submodule.Quotient.mk (p := S) x))) ≤ ‖x‖ ^ 2
    rw [hq, Submodule.quotientEquivOrthogonal_mk _ _ (S.sub_starProjection_mem_orthogonal x),
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    change ‖x - S.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [← Submodule.starProjection_orthogonal_val,
      Submodule.norm_sq_eq_add_norm_sq_starProjection x S]
    linarith [sq_nonneg ‖S.starProjection x‖]

/-- Non-degeneracy witness for subspace, quotient, and divisor-twist operations over `ℚ`. -/
private theorem exists_nondegenerate_operations_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)) (U : Submodule ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧ (E.subspace U).rank = 1 ∧ (E.quotient U).rank = 1 ∧
      0 < (E.subspace U).covolume ∧ 0 < (E.quotient U).covolume ∧
      0 < (E.twistDivisor 0).covolume := by
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    (HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ) |>.comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  let U : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  have hU_rk : Module.finrank ℚ U = 1 :=
    finrank_span_singleton fun h ↦ by simpa using congrFun h 0
  have hE_rk : E.rank = 2 := by
    rw [rank_def, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_self, mul_one]
  have hQ_rk : (E.quotient U).rank = 1 := by
    rw [rank_def]
    have hadd := Submodule.finrank_quotient_add_finrank U
    rw [hU_rk, Module.finrank_fin_fun] at hadd
    omega
  exact ⟨E, U, hE_rk, by rw [rank_def]; exact hU_rk, hQ_rk, covolume_pos _, covolume_pos _,
    covolume_pos _⟩

end HermitianLattice
end LatticeOperations
end PaperLib.AlgebraicGeometry.Hermitian
