/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Degree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.PlaceFiber
public import TauCeti.Algebra.Module.Lattice

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage

/-!
# Adelic Metrized Lattices over Number Fields

Let $K$ be a number field with ring of integers $\mathcal{O}_K$ and infinite places
$\Sigma_\infty(K)$. An adelic Hermitian lattice $\overline{E} = (V, \Lambda,
\{\lVert\cdot\rVert_w\}_{w
\in \Sigma_\infty(K)})$ over $\mathcal{O}_K$ consists of a finite-dimensional $K$-vector space $V$,
a finitely generated full $\mathcal{O}_K$-lattice $\Lambda \subseteq V$, and a collection of
Euclidean (at real places) and Hermitian (at complex places) inner products on the completed fibers
`PlaceFiber φ V`.

Endowing complex places with the trace-normalized real inner product
$n_w \mathrm{Re}\langle \cdot, \cdot \rangle_w$ ($n_w = [K_w : \mathbb{R}] \in \{1, 2\}$) produces
a finite-dimensional real Hilbert space `ambientArchSpace` in which $\Lambda$ embeds via
`archEmbed` as a full discrete $\mathbb{Z}$-lattice `realLattice`, defining its canonical
covolume `covolume`.

## Main definitions

- In `PaperLib.AlgebraicGeometry.Hermitian`: `HermitianMetric`, `ArchRealFiber`,
  `ArchComplexFiber`, `WeightedComplexFiber`, `ambientArchSpace`, and `HermitianLattice`.
- In `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`: `ambientVolume`, `placeNorm`,
  `globalNormSq`, `archEmbed`, `realLattice`, `covolume`, `comapEquiv`, `ofArakelovDivisor`,
  `trivial`, `scaleMetric`, and `orthSum`.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_pos`: strict positivity of
  covolume.
- Compatibility in `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice`: `placeNorm_comapEquiv`,
  `covolume_comapEquiv`, `placeNorm_ofArakelovDivisor`, `placeNorm_scaleMetric`, and
  `placeNorm_orthSum_sq`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public section

open IsDedekindDomain Module NumberField NumberField.InfinitePlace MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace TensorProduct nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.Hermitian

/-- An archimedean Hermitian metric on a `K`-vector space `V` consists of a real inner product on
each real fiber `PlaceFiber (w.1.embedding_of_isReal w.2) V` and a complex Hermitian inner product
on each complex fiber `PlaceFiber w.1.embedding V`. -/
@[ext]
structure HermitianMetric (K : Type*) (V : Type*) [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] where
  /-- Real Euclidean core at each real infinite place. -/
  realCore : ∀ w : {w : InfinitePlace K // w.IsReal},
    InnerProductSpace.Core ℝ (PlaceFiber (w.1.embedding_of_isReal w.2) V)
  /-- Complex Hermitian core at each complex infinite place. -/
  complexCore : ∀ w : {w : InfinitePlace K // w.IsComplex},
    InnerProductSpace.Core ℂ (PlaceFiber w.1.embedding V)

section HermitianMetric

variable {K V W V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

@[instance_reducible]
private noncomputable def coreComap {𝕜 F F' : Type*} [RCLike 𝕜]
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

private lemma coreComap_inner {𝕜 F F' : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup F'] [Module 𝕜 F']
    (c : InnerProductSpace.Core 𝕜 F) (f : F' →ₗ[𝕜] F) (hf : Function.Injective f)
    (x y : F') :
    (coreComap c f hf).inner x y = c.inner (f x) (f y) := rfl

@[instance_reducible]
private noncomputable def coreOfInner {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] : InnerProductSpace.Core 𝕜 F where
  inner := inner 𝕜
  conj_inner_symm x y := inner_conj_symm (𝕜 := 𝕜) x y
  re_inner_nonneg _ := inner_self_nonneg
  add_left := inner_add_left
  smul_left := inner_smul_left
  definite _ hx := inner_self_eq_zero.mp hx

@[instance_reducible]
private noncomputable def coreScale {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (r : ℝ) (hr : 0 < r) :
    InnerProductSpace.Core 𝕜 F :=
  let _ : NormedAddCommGroup F := c.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 F := InnerProductSpace.ofCore c.toCore
  { inner := fun x y ↦ ((r ^ 2 : ℝ) : 𝕜) * inner 𝕜 x y
    conj_inner_symm := fun x y ↦ by
      rw [map_mul, RCLike.conj_ofReal, inner_conj_symm]
    re_inner_nonneg := fun x ↦ by
      rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (sq_nonneg r) inner_self_nonneg
    add_left := fun x y z ↦ by rw [inner_add_left, mul_add]
    smul_left := fun x y a ↦ by rw [inner_smul_left]; ring
    definite := fun x hx ↦ by
      rw [mul_eq_zero] at hx
      exact inner_self_eq_zero.mp (hx.resolve_left (by exact_mod_cast pow_ne_zero 2 hr.ne')) }

private lemma coreScale_inner {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (c : InnerProductSpace.Core 𝕜 F) (r : ℝ) (hr : 0 < r) (x y : F) :
    (coreScale c r hr).inner x y = ((r ^ 2 : ℝ) : 𝕜) * c.inner x y := rfl

@[instance_reducible]
private noncomputable def coreOrthSum {𝕜 F₁ F₂ : Type*} [RCLike 𝕜]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    (c₁ : InnerProductSpace.Core 𝕜 F₁) (c₂ : InnerProductSpace.Core 𝕜 F₂) :
    InnerProductSpace.Core 𝕜 (F₁ × F₂) :=
  let _ : NormedAddCommGroup F₁ := c₁.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 F₁ := InnerProductSpace.ofCore c₁.toCore
  let _ : NormedAddCommGroup F₂ := c₂.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 F₂ := InnerProductSpace.ofCore c₂.toCore
  { inner := fun x y ↦ inner 𝕜 x.1 y.1 + inner 𝕜 x.2 y.2
    conj_inner_symm := fun x y ↦ by rw [map_add, inner_conj_symm, inner_conj_symm]
    re_inner_nonneg := fun x ↦ by
      rw [map_add]; exact add_nonneg inner_self_nonneg inner_self_nonneg
    add_left := fun x y z ↦ by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
    smul_left := fun x y a ↦ by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left]; ring
    definite := fun x hx ↦ by
      have hre := congrArg RCLike.re hx
      rw [map_add, RCLike.zero_re] at hre
      have h1nn : 0 ≤ RCLike.re (inner 𝕜 x.1 x.1) := inner_self_nonneg
      have h2nn : 0 ≤ RCLike.re (inner 𝕜 x.2 x.2) := inner_self_nonneg
      have h1 : ‖x.1‖ ^ 2 = 0 := by rw [norm_sq_eq_re_inner (𝕜 := 𝕜)]; linarith
      have h2 : ‖x.2‖ ^ 2 = 0 := by rw [norm_sq_eq_re_inner (𝕜 := 𝕜)]; linarith
      ext
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2) }

private lemma coreOrthSum_inner {𝕜 F₁ F₂ : Type*} [RCLike 𝕜]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    (c₁ : InnerProductSpace.Core 𝕜 F₁) (c₂ : InnerProductSpace.Core 𝕜 F₂)
    (x y : F₁ × F₂) :
    (coreOrthSum c₁ c₂).inner x y = c₁.inner x.1 y.1 + c₂.inner x.2 y.2 := rfl

namespace HermitianMetric

/-- Pull back a `HermitianMetric` along a `K`-linear equivalence `e : W ≃ₗ[K] V`. -/
noncomputable def comapLinearEquiv (M : HermitianMetric K V) (e : W ≃ₗ[K] V) :
    HermitianMetric K W where
  realCore w :=
    coreComap (M.realCore w) (placeFiberEquiv (w.1.embedding_of_isReal w.2) e).toLinearMap
      (placeFiberEquiv _ e).injective
  complexCore w :=
    coreComap (M.complexCore w) (placeFiberEquiv w.1.embedding e).toLinearMap
      (placeFiberEquiv _ e).injective

@[simp]
lemma comapLinearEquiv_realCore_inner (M : HermitianMetric K V) (e : W ≃ₗ[K] V)
    (w : {w : InfinitePlace K // w.IsReal}) (x y : PlaceFiber (w.1.embedding_of_isReal w.2) W) :
    ((M.comapLinearEquiv e).realCore w).inner x y =
      (M.realCore w).inner
        (placeFiberEquiv (w.1.embedding_of_isReal w.2) e x)
        (placeFiberEquiv (w.1.embedding_of_isReal w.2) e y) :=
  coreComap_inner _ _ (placeFiberEquiv _ e).injective x y

@[simp]
lemma comapLinearEquiv_complexCore_inner (M : HermitianMetric K V) (e : W ≃ₗ[K] V)
    (w : {w : InfinitePlace K // w.IsComplex}) (x y : PlaceFiber w.1.embedding W) :
    ((M.comapLinearEquiv e).complexCore w).inner x y =
      (M.complexCore w).inner
        (placeFiberEquiv w.1.embedding e x)
        (placeFiberEquiv w.1.embedding e y) :=
  coreComap_inner _ _ (placeFiberEquiv _ e).injective x y

/-- Scale a `HermitianMetric` at each infinite place `w` by a strictly positive factor `r w`. -/
noncomputable def scale (M : HermitianMetric K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : HermitianMetric K V where
  realCore w := coreScale (M.realCore w) (r w.1) (hr w.1)
  complexCore w := coreScale (M.complexCore w) (r w.1) (hr w.1)

@[simp]
lemma scale_realCore_inner (M : HermitianMetric K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) V) :
    ((M.scale r hr).realCore w).inner x y = r w.1 ^ 2 * (M.realCore w).inner x y :=
  coreScale_inner _ _ (hr w.1) x y

@[simp]
lemma scale_complexCore_inner (M : HermitianMetric K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : {w : InfinitePlace K // w.IsComplex})
    (x y : PlaceFiber w.1.embedding V) :
    ((M.scale r hr).complexCore w).inner x y =
      ((r w.1 ^ 2 : ℝ) : ℂ) * (M.complexCore w).inner x y :=
  coreScale_inner _ _ (hr w.1) x y

/-- Canonical `HermitianMetric` on `K` induced by an Arakelov divisor `D : ArakelovDivisor K`,
so that `‖1 ⊗ₜ f‖_w = w f * Real.exp (-D.infPart w)`. -/
noncomputable def ofArakelovDivisor (D : ArakelovDivisor K) : HermitianMetric K K where
  realCore w :=
    coreScale
      (coreComap coreOfInner (placeFiberSelf (w.1.embedding_of_isReal w.2)).toLinearMap
        (placeFiberSelf _).injective)
      (Real.exp (-D.infPart w.1)) (Real.exp_pos _)
  complexCore w :=
    coreScale
      (coreComap coreOfInner (placeFiberSelf w.1.embedding).toLinearMap
        (placeFiberSelf _).injective)
      (Real.exp (-D.infPart w.1)) (Real.exp_pos _)

@[simp]
lemma ofArakelovDivisor_realCore_inner (D : ArakelovDivisor K)
    (w : {w : InfinitePlace K // w.IsReal}) (x y : PlaceFiber (w.1.embedding_of_isReal w.2) K) :
    ((ofArakelovDivisor D).realCore w).inner x y =
      Real.exp (-D.infPart w.1) ^ 2 *
        inner ℝ (placeFiberSelf (w.1.embedding_of_isReal w.2) x)
          (placeFiberSelf (w.1.embedding_of_isReal w.2) y) := by
  unfold ofArakelovDivisor; rfl

@[simp]
lemma ofArakelovDivisor_complexCore_inner (D : ArakelovDivisor K)
    (w : {w : InfinitePlace K // w.IsComplex}) (x y : PlaceFiber w.1.embedding K) :
    ((ofArakelovDivisor D).complexCore w).inner x y =
      ((Real.exp (-D.infPart w.1) ^ 2 : ℝ) : ℂ) *
        inner ℂ (placeFiberSelf w.1.embedding x) (placeFiberSelf w.1.embedding y) := by
  unfold ofArakelovDivisor; rfl

/-- Orthogonal direct sum of two `HermitianMetric`s on `V₁ × V₂`. -/
noncomputable def orthSum (M₁ : HermitianMetric K V₁) (M₂ : HermitianMetric K V₂) :
    HermitianMetric K (V₁ × V₂) where
  realCore w :=
    coreComap (coreOrthSum (M₁.realCore w) (M₂.realCore w))
      (placeFiberProd (w.1.embedding_of_isReal w.2)).toLinearMap
      (placeFiberProd _).injective
  complexCore w :=
    coreComap (coreOrthSum (M₁.complexCore w) (M₂.complexCore w))
      (placeFiberProd w.1.embedding).toLinearMap
      (placeFiberProd _).injective

@[simp]
lemma orthSum_realCore_inner (M₁ : HermitianMetric K V₁) (M₂ : HermitianMetric K V₂)
    (w : {w : InfinitePlace K // w.IsReal})
    (x y : PlaceFiber (w.1.embedding_of_isReal w.2) (V₁ × V₂)) :
    ((M₁.orthSum M₂).realCore w).inner x y =
      (M₁.realCore w).inner (placeFiberProd (w.1.embedding_of_isReal w.2) x).1
          (placeFiberProd (w.1.embedding_of_isReal w.2) y).1 +
        (M₂.realCore w).inner (placeFiberProd (w.1.embedding_of_isReal w.2) x).2
          (placeFiberProd (w.1.embedding_of_isReal w.2) y).2 := by
  unfold orthSum; rfl

@[simp]
lemma orthSum_complexCore_inner (M₁ : HermitianMetric K V₁) (M₂ : HermitianMetric K V₂)
    (w : {w : InfinitePlace K // w.IsComplex}) (x y : PlaceFiber w.1.embedding (V₁ × V₂)) :
    ((M₁.orthSum M₂).complexCore w).inner x y =
      (M₁.complexCore w).inner (placeFiberProd w.1.embedding x).1
          (placeFiberProd w.1.embedding y).1 +
        (M₂.complexCore w).inner (placeFiberProd w.1.embedding x).2
          (placeFiberProd w.1.embedding y).2 := by
  unfold orthSum; rfl

end HermitianMetric

/-! ### Placewise Real, Complex, and Weighted Ambient Euclidean Fibers -/

/-- The real archimedean fiber of `M` at a real place `w`, equipped with its `InnerProductSpace ℝ`
instance. -/
@[ext]
structure ArchRealFiber (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsReal}) :
    Type _ where
  /-- Wrap a vector in `PlaceFiber (w.1.embedding_of_isReal w.2) V`. -/
  of ::
  /-- Underlying vector in `PlaceFiber`. -/
  val : PlaceFiber (w.1.embedding_of_isReal w.2) V

namespace ArchRealFiber

variable (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsReal})

/-- Underlying additive group instance on `ArchRealFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawAddCommGroup :
    AddCommGroup (ArchRealFiber M w) :=
  let h : AddCommGroup (ArchRealFiber M w) :=
    let _ : Zero (ArchRealFiber M w) := ⟨of 0⟩
    let _ : Add (ArchRealFiber M w) := ⟨fun x y ↦ of (x.val + y.val)⟩
    let _ : Neg (ArchRealFiber M w) := ⟨fun x ↦ of (-x.val)⟩
    let _ : Sub (ArchRealFiber M w) := ⟨fun x y ↦ of (x.val - y.val)⟩
    let _ : SMul ℕ (ArchRealFiber M w) := ⟨fun n x ↦ of (n • x.val)⟩
    let _ : SMul ℤ (ArchRealFiber M w) := ⟨fun n x ↦ of (n • x.val)⟩
    Function.Injective.addCommGroup val (fun _ _ h ↦ by ext1; exact h) rfl (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { zero := of 0, add := fun x y ↦ of (x.val + y.val), neg := fun x ↦ of (-x.val),
    sub := fun x y ↦ of (x.val - y.val), nsmul := fun n x ↦ of (n • x.val),
    zsmul := fun n x ↦ of (n • x.val), add_assoc := h.add_assoc, zero_add := h.zero_add,
    add_zero := h.add_zero, nsmul_zero := h.nsmul_zero, nsmul_succ := h.nsmul_succ,
    neg_add_cancel := h.neg_add_cancel, zsmul_zero' := h.zsmul_zero', zsmul_succ' := h.zsmul_succ',
    zsmul_neg' := h.zsmul_neg', sub_eq_add_neg := h.sub_eq_add_neg, add_comm := h.add_comm }

/-- Underlying `ℝ`-module instance on `ArchRealFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawModule :
    @Module ℝ (ArchRealFiber M w) _ (rawAddCommGroup M w).toAddCommMonoid :=
  let _ : AddCommGroup (ArchRealFiber M w) := rawAddCommGroup M w
  { smul := fun r x ↦ of (r • x.val), one_smul := fun _ ↦ by ext1; exact one_smul _ _
    mul_smul := fun _ _ _ ↦ by ext1; exact mul_smul _ _ _
    smul_zero := fun _ ↦ by ext1; exact smul_zero _
    smul_add := fun _ _ _ ↦ by ext1; exact smul_add _ _ _
    add_smul := fun _ _ _ ↦ by ext1; exact add_smul _ _ _
    zero_smul := fun _ ↦ by ext1; exact zero_smul _ _ }

/-- Underlying real inner product core on `ArchRealFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawCore :
    @InnerProductSpace.Core ℝ (ArchRealFiber M w) _ (rawAddCommGroup M w) (rawModule M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w
  { inner := fun x y ↦ (M.realCore w).toCore.inner x.val y.val
    conj_inner_symm := fun x y ↦ (M.realCore w).conj_inner_symm x.val y.val
    re_inner_nonneg := fun x ↦ (M.realCore w).re_inner_nonneg x.val
    add_left := fun x y z ↦ (M.realCore w).add_left x.val y.val z.val
    smul_left := fun x y r ↦ (M.realCore w).smul_left x.val y.val r
    definite := fun x hx ↦ by ext1; exact (M.realCore w).definite x.val hx }

/-- Normed additive group instance on `ArchRealFiber M w`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ArchRealFiber M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w; let h := (rawCore M w).toNormedAddCommGroup
  { toAddCommGroup := rawAddCommGroup M w, norm := h.norm, dist := h.dist, dist_self := h.dist_self,
    dist_comm := h.dist_comm, dist_triangle := h.dist_triangle, edist_dist := h.edist_dist,
    eq_of_dist_eq_zero := h.eq_of_dist_eq_zero, dist_eq := h.dist_eq }

/-- Real inner product space instance on `ArchRealFiber M w`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (ArchRealFiber M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w
  let h := @InnerProductSpace.ofCore _ _ _ (rawAddCommGroup M w) (rawModule M w)
    (rawCore M w).toCore
  { toModule := rawModule M w, inner := (rawCore M w).inner, norm_smul_le := h.norm_smul_le,
    norm_sq_eq_re_inner := h.norm_sq_eq_re_inner, conj_inner_symm := h.conj_inner_symm,
    add_left := h.add_left, smul_left := h.smul_left }

/-- Canonical `ℝ`-linear equivalence `ArchRealFiber M w ≃ₗ[ℝ] PlaceFiber ...`. -/
def linearEquiv : ArchRealFiber M w ≃ₗ[ℝ] PlaceFiber (w.1.embedding_of_isReal w.2) V where
  toFun := val; invFun := of; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma linearEquiv_apply (x : ArchRealFiber M w) : linearEquiv M w x = x.val := by
  unfold linearEquiv; rfl

@[simp] lemma linearEquiv_symm_apply (x : PlaceFiber (w.1.embedding_of_isReal w.2) V) :
    (linearEquiv M w).symm x = of x := by unfold linearEquiv; rfl

/-- Finite dimensionality of `ArchRealFiber M w` over `ℝ` when `V` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional K V] :
    FiniteDimensional ℝ (ArchRealFiber M w) := by
  let e : PlaceFiber (w.1.embedding_of_isReal w.2) V →ₗ[ℝ] ArchRealFiber M w :=
    { toFun := of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective e fun x ↦ ⟨x.val, rfl⟩

/-- Borel measurable space instance on `ArchRealFiber M w`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (ArchRealFiber M w) := borel _

/-- Borel space instance on `ArchRealFiber M w`. -/
instance instBorelSpace : BorelSpace (ArchRealFiber M w) := ⟨rfl⟩

@[simp] lemma inner_of_eq (x y : PlaceFiber (w.1.embedding_of_isReal w.2) V) :
    inner ℝ (of (M := M) (w := w) x) (of (M := M) (w := w) y) = (M.realCore w).inner x y := rfl

@[simp] lemma norm_of_eq (x : PlaceFiber (w.1.embedding_of_isReal w.2) V) :
    ‖of (M := M) (w := w) x‖ =
      let _ : NormedAddCommGroup (PlaceFiber (w.1.embedding_of_isReal w.2) V) :=
        (M.realCore w).toNormedAddCommGroup
      ‖x‖ := by
  let _ : NormedAddCommGroup (PlaceFiber (w.1.embedding_of_isReal w.2) V) :=
    (M.realCore w).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (PlaceFiber (w.1.embedding_of_isReal w.2) V) :=
    InnerProductSpace.ofCore (M.realCore w).toCore
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
    norm_sq_eq_re_inner (𝕜 := ℝ), inner_of_eq]

end ArchRealFiber

/-- The complex archimedean fiber of `M` at a complex place `w`, equipped with its
`InnerProductSpace ℂ` instance. -/
@[ext]
structure ArchComplexFiber (M : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsComplex}) : Type _ where
  /-- Wrap a vector in `PlaceFiber w.1.embedding V`. -/
  of ::
  /-- Underlying vector in `PlaceFiber`. -/
  val : PlaceFiber w.1.embedding V

namespace ArchComplexFiber

variable (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsComplex})

/-- Underlying additive group instance on `ArchComplexFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawAddCommGroup :
    AddCommGroup (ArchComplexFiber M w) :=
  let h : AddCommGroup (ArchComplexFiber M w) :=
    let _ : Zero (ArchComplexFiber M w) := ⟨of 0⟩
    let _ : Add (ArchComplexFiber M w) := ⟨fun x y ↦ of (x.val + y.val)⟩
    let _ : Neg (ArchComplexFiber M w) := ⟨fun x ↦ of (-x.val)⟩
    let _ : Sub (ArchComplexFiber M w) := ⟨fun x y ↦ of (x.val - y.val)⟩
    let _ : SMul ℕ (ArchComplexFiber M w) := ⟨fun n x ↦ of (n • x.val)⟩
    let _ : SMul ℤ (ArchComplexFiber M w) := ⟨fun n x ↦ of (n • x.val)⟩
    Function.Injective.addCommGroup val (fun _ _ h ↦ by ext1; exact h) rfl (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { zero := of 0, add := fun x y ↦ of (x.val + y.val), neg := fun x ↦ of (-x.val),
    sub := fun x y ↦ of (x.val - y.val), nsmul := fun n x ↦ of (n • x.val),
    zsmul := fun n x ↦ of (n • x.val), add_assoc := h.add_assoc, zero_add := h.zero_add,
    add_zero := h.add_zero, nsmul_zero := h.nsmul_zero, nsmul_succ := h.nsmul_succ,
    neg_add_cancel := h.neg_add_cancel, zsmul_zero' := h.zsmul_zero', zsmul_succ' := h.zsmul_succ',
    zsmul_neg' := h.zsmul_neg', sub_eq_add_neg := h.sub_eq_add_neg, add_comm := h.add_comm }

/-- Underlying `ℂ`-module instance on `ArchComplexFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawModule :
    @Module ℂ (ArchComplexFiber M w) _ (rawAddCommGroup M w).toAddCommMonoid :=
  let _ : AddCommGroup (ArchComplexFiber M w) := rawAddCommGroup M w
  { smul := fun r x ↦ of (r • x.val), one_smul := fun _ ↦ by ext1; exact one_smul _ _
    mul_smul := fun _ _ _ ↦ by ext1; exact mul_smul _ _ _
    smul_zero := fun _ ↦ by ext1; exact smul_zero _
    smul_add := fun _ _ _ ↦ by ext1; exact smul_add _ _ _
    add_smul := fun _ _ _ ↦ by ext1; exact add_smul _ _ _
    zero_smul := fun _ ↦ by ext1; exact zero_smul _ _ }

/-- Underlying complex inner product core on `ArchComplexFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawCore :
    @InnerProductSpace.Core ℂ (ArchComplexFiber M w) _ (rawAddCommGroup M w) (rawModule M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w
  { inner := fun x y ↦ (M.complexCore w).toCore.inner x.val y.val
    conj_inner_symm := fun x y ↦ (M.complexCore w).conj_inner_symm x.val y.val
    re_inner_nonneg := fun x ↦ (M.complexCore w).re_inner_nonneg x.val
    add_left := fun x y z ↦ (M.complexCore w).add_left x.val y.val z.val
    smul_left := fun x y r ↦ (M.complexCore w).smul_left x.val y.val r
    definite := fun x hx ↦ by ext1; exact (M.complexCore w).definite x.val hx }

/-- Normed additive group instance on `ArchComplexFiber M w`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ArchComplexFiber M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w; let h := (rawCore M w).toNormedAddCommGroup
  { toAddCommGroup := rawAddCommGroup M w, norm := h.norm, dist := h.dist, dist_self := h.dist_self,
    dist_comm := h.dist_comm, dist_triangle := h.dist_triangle, edist_dist := h.edist_dist,
    eq_of_dist_eq_zero := h.eq_of_dist_eq_zero, dist_eq := h.dist_eq }

/-- Complex inner product space instance on `ArchComplexFiber M w`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (ArchComplexFiber M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w
  let h := @InnerProductSpace.ofCore _ _ _ (rawAddCommGroup M w) (rawModule M w)
    (rawCore M w).toCore
  { toModule := rawModule M w, inner := (rawCore M w).inner, norm_smul_le := h.norm_smul_le,
    norm_sq_eq_re_inner := h.norm_sq_eq_re_inner, conj_inner_symm := h.conj_inner_symm,
    add_left := h.add_left, smul_left := h.smul_left }

/-- Canonical `ℂ`-linear equivalence `ArchComplexFiber M w ≃ₗ[ℂ] PlaceFiber w.1.embedding V`. -/
def linearEquiv : ArchComplexFiber M w ≃ₗ[ℂ] PlaceFiber w.1.embedding V where
  toFun := val; invFun := of; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma linearEquiv_apply (x : ArchComplexFiber M w) : linearEquiv M w x = x.val := by
  unfold linearEquiv; rfl

@[simp] lemma linearEquiv_symm_apply (x : PlaceFiber w.1.embedding V) :
    (linearEquiv M w).symm x = of x := by unfold linearEquiv; rfl

/-- Finite dimensionality of `ArchComplexFiber M w` over `ℂ` when `V` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional K V] :
    FiniteDimensional ℂ (ArchComplexFiber M w) := by
  let e : PlaceFiber w.1.embedding V →ₗ[ℂ] ArchComplexFiber M w :=
    { toFun := of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective e fun x ↦ ⟨x.val, rfl⟩

@[simp] lemma inner_of_eq (x y : PlaceFiber w.1.embedding V) :
    inner ℂ (of (M := M) (w := w) x) (of (M := M) (w := w) y) = (M.complexCore w).inner x y := rfl

@[simp] lemma norm_of_eq (x : PlaceFiber w.1.embedding V) :
    ‖of (M := M) (w := w) x‖ =
      let _ : NormedAddCommGroup (PlaceFiber w.1.embedding V) :=
        (M.complexCore w).toNormedAddCommGroup
      ‖x‖ := by
  let _ : NormedAddCommGroup (PlaceFiber w.1.embedding V) :=
    (M.complexCore w).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (PlaceFiber w.1.embedding V) :=
    InnerProductSpace.ofCore (M.complexCore w).toCore
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), inner_of_eq]

end ArchComplexFiber

/-- The `w.mult`-weighted (`2 * Re ⟪x, y⟫_ℂ`) real Hilbert space at a complex infinite place `w`. -/
@[ext]
structure WeightedComplexFiber (M : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsComplex}) : Type _ where
  /-- Wrap a vector in `PlaceFiber w.1.embedding V`. -/
  of ::
  /-- Underlying vector in `PlaceFiber`. -/
  val : PlaceFiber w.1.embedding V

namespace WeightedComplexFiber

variable (M : HermitianMetric K V) (w : {w : InfinitePlace K // w.IsComplex})

/-- Underlying additive group instance on `WeightedComplexFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawAddCommGroup :
    AddCommGroup (WeightedComplexFiber M w) :=
  let h : AddCommGroup (WeightedComplexFiber M w) :=
    let _ : Zero (WeightedComplexFiber M w) := ⟨of 0⟩
    let _ : Add (WeightedComplexFiber M w) := ⟨fun x y ↦ of (x.val + y.val)⟩
    let _ : Neg (WeightedComplexFiber M w) := ⟨fun x ↦ of (-x.val)⟩
    let _ : Sub (WeightedComplexFiber M w) := ⟨fun x y ↦ of (x.val - y.val)⟩
    let _ : SMul ℕ (WeightedComplexFiber M w) := ⟨fun n x ↦ of (n • x.val)⟩
    let _ : SMul ℤ (WeightedComplexFiber M w) := ⟨fun n x ↦ of (n • x.val)⟩
    Function.Injective.addCommGroup val (fun _ _ h ↦ by ext1; exact h) rfl (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { zero := of 0, add := fun x y ↦ of (x.val + y.val), neg := fun x ↦ of (-x.val),
    sub := fun x y ↦ of (x.val - y.val), nsmul := fun n x ↦ of (n • x.val),
    zsmul := fun n x ↦ of (n • x.val), add_assoc := h.add_assoc, zero_add := h.zero_add,
    add_zero := h.add_zero, nsmul_zero := h.nsmul_zero, nsmul_succ := h.nsmul_succ,
    neg_add_cancel := h.neg_add_cancel, zsmul_zero' := h.zsmul_zero', zsmul_succ' := h.zsmul_succ',
    zsmul_neg' := h.zsmul_neg', sub_eq_add_neg := h.sub_eq_add_neg, add_comm := h.add_comm }

/-- Underlying `ℝ`-module instance on `WeightedComplexFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawModule :
    @Module ℝ (WeightedComplexFiber M w) _ (rawAddCommGroup M w).toAddCommMonoid :=
  let _ : AddCommGroup (WeightedComplexFiber M w) := rawAddCommGroup M w
  { smul := fun r x ↦ of (r • x.val), one_smul := fun _ ↦ by ext1; exact one_smul _ _
    mul_smul := fun _ _ _ ↦ by ext1; exact mul_smul _ _ _
    smul_zero := fun _ ↦ by ext1; exact smul_zero _
    smul_add := fun _ _ _ ↦ by ext1; exact smul_add _ _ _
    add_smul := fun _ _ _ ↦ by ext1; exact add_smul _ _ _
    zero_smul := fun _ ↦ by ext1; exact zero_smul _ _ }

/-- Underlying real inner product core on `WeightedComplexFiber M w`. -/
@[instance_reducible, expose] noncomputable def rawCore :
    @InnerProductSpace.Core ℝ (WeightedComplexFiber M w) _
      (rawAddCommGroup M w) (rawModule M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w
  { inner := fun x y ↦ 2 * RCLike.re (inner ℂ (ArchComplexFiber.of (M := M) (w := w) x.val)
      (ArchComplexFiber.of (M := M) (w := w) y.val))
    conj_inner_symm := fun x y ↦ by
      rw [conj_trivial, ← inner_conj_symm (𝕜 := ℂ) (ArchComplexFiber.of (M := M) (w := w) x.val),
        RCLike.conj_re]
    re_inner_nonneg := fun _ ↦ mul_nonneg zero_le_two inner_self_nonneg
    add_left := fun x y z ↦ by
      change 2 * RCLike.re (inner ℂ
          (ArchComplexFiber.of (M := M) (w := w) x.val +
            ArchComplexFiber.of (M := M) (w := w) y.val)
          (ArchComplexFiber.of (M := M) (w := w) z.val)) = _
      rw [inner_add_left, map_add, mul_add]
    smul_left := fun x y r ↦ by
      change 2 * RCLike.re (inner ℂ
          ((r : ℂ) • ArchComplexFiber.of (M := M) (w := w) x.val)
          (ArchComplexFiber.of (M := M) (w := w) y.val)) = _
      rw [inner_smul_left, Complex.conj_ofReal, RCLike.mul_re, RCLike.re_eq_complex_re,
        RCLike.im_eq_complex_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [conj_trivial]; ring
    definite := fun x hx ↦ by
      have h0 : ‖ArchComplexFiber.of (M := M) (w := w) x.val‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; linarith
      ext1; exact congrArg ArchComplexFiber.val (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)) }

/-- Normed additive group instance on `WeightedComplexFiber M w`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedComplexFiber M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w; let h := (rawCore M w).toNormedAddCommGroup
  { toAddCommGroup := rawAddCommGroup M w, norm := h.norm, dist := h.dist, dist_self := h.dist_self,
    dist_comm := h.dist_comm, dist_triangle := h.dist_triangle, edist_dist := h.edist_dist,
    eq_of_dist_eq_zero := h.eq_of_dist_eq_zero, dist_eq := h.dist_eq }

/-- Real inner product space instance on `WeightedComplexFiber M w`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (WeightedComplexFiber M w) :=
  let _ := rawAddCommGroup M w; let _ := rawModule M w
  let h := @InnerProductSpace.ofCore _ _ _ (rawAddCommGroup M w) (rawModule M w)
    (rawCore M w).toCore
  { toModule := rawModule M w, inner := (rawCore M w).inner, norm_smul_le := h.norm_smul_le,
    norm_sq_eq_re_inner := h.norm_sq_eq_re_inner, conj_inner_symm := h.conj_inner_symm,
    add_left := h.add_left, smul_left := h.smul_left }

/-- Finite dimensionality of `WeightedComplexFiber M w` over `ℝ` when `V` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional K V] :
    FiniteDimensional ℝ (WeightedComplexFiber M w) := by
  let e : PlaceFiber w.1.embedding V →ₗ[ℝ] WeightedComplexFiber M w :=
    { toFun := of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective e fun x ↦ ⟨x.val, rfl⟩

/-- Borel measurable space instance on `WeightedComplexFiber M w`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (WeightedComplexFiber M w) := borel _

/-- Borel space instance on `WeightedComplexFiber M w`. -/
instance instBorelSpace : BorelSpace (WeightedComplexFiber M w) := ⟨rfl⟩

@[simp] lemma inner_of_eq (x y : PlaceFiber w.1.embedding V) :
    inner ℝ (of (M := M) (w := w) x) (of (M := M) (w := w) y) =
      2 * RCLike.re (inner ℂ (ArchComplexFiber.of (M := M) (w := w) x)
        (ArchComplexFiber.of (M := M) (w := w) y)) := rfl

@[simp] lemma norm_of_sq_eq (x : PlaceFiber w.1.embedding V) :
    ‖of (M := M) (w := w) x‖ ^ 2 = 2 * ‖ArchComplexFiber.of (M := M) (w := w) x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl

end WeightedComplexFiber

/-- The global $n_w$-weighted ambient real Hilbert space attached to a `HermitianMetric`. -/
@[ext]
structure ambientArchSpace (M : HermitianMetric K V) : Type _ where
  /-- Component at each real infinite place. -/
  realPart : ∀ w : {w : InfinitePlace K // w.IsReal}, ArchRealFiber M w
  /-- Component at each complex infinite place. -/
  complexPart : ∀ w : {w : InfinitePlace K // w.IsComplex}, WeightedComplexFiber M w

namespace ambientArchSpace

variable (M : HermitianMetric K V)

/-- Underlying additive group instance on `ambientArchSpace M`. -/
@[instance_reducible, expose] noncomputable def rawAddCommGroup :
    AddCommGroup (ambientArchSpace M) :=
  let h : AddCommGroup (ambientArchSpace M) :=
    let _ : Zero (ambientArchSpace M) := ⟨⟨0, 0⟩⟩
    let _ : Add (ambientArchSpace M) :=
      ⟨fun x y ↦ ⟨x.realPart + y.realPart, x.complexPart + y.complexPart⟩⟩
    let _ : Neg (ambientArchSpace M) := ⟨fun x ↦ ⟨-x.realPart, -x.complexPart⟩⟩
    let _ : Sub (ambientArchSpace M) :=
      ⟨fun x y ↦ ⟨x.realPart - y.realPart, x.complexPart - y.complexPart⟩⟩
    let _ : SMul ℕ (ambientArchSpace M) := ⟨fun n x ↦ ⟨n • x.realPart, n • x.complexPart⟩⟩
    let _ : SMul ℤ (ambientArchSpace M) := ⟨fun n x ↦ ⟨n • x.realPart, n • x.complexPart⟩⟩
    Function.Injective.addCommGroup (fun x ↦ (x.realPart, x.complexPart))
      (fun _ _ h ↦ ambientArchSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { zero := ⟨0, 0⟩, add := fun x y ↦ ⟨x.realPart + y.realPart, x.complexPart + y.complexPart⟩,
    neg := fun x ↦ ⟨-x.realPart, -x.complexPart⟩,
    sub := fun x y ↦ ⟨x.realPart - y.realPart, x.complexPart - y.complexPart⟩,
    nsmul := fun n x ↦ ⟨n • x.realPart, n • x.complexPart⟩,
    zsmul := fun n x ↦ ⟨n • x.realPart, n • x.complexPart⟩, add_assoc := h.add_assoc,
    zero_add := h.zero_add, add_zero := h.add_zero, nsmul_zero := h.nsmul_zero,
    nsmul_succ := h.nsmul_succ, neg_add_cancel := h.neg_add_cancel, zsmul_zero' := h.zsmul_zero',
    zsmul_succ' := h.zsmul_succ', zsmul_neg' := h.zsmul_neg',
    sub_eq_add_neg := h.sub_eq_add_neg, add_comm := h.add_comm }

/-- Underlying `ℝ`-module instance on `ambientArchSpace M`. -/
@[instance_reducible, expose] noncomputable def rawModule :
    @Module ℝ (ambientArchSpace M) _ (rawAddCommGroup M).toAddCommMonoid :=
  let _ : AddCommGroup (ambientArchSpace M) := rawAddCommGroup M
  { smul := fun r x ↦ ⟨r • x.realPart, r • x.complexPart⟩,
    one_smul := fun _ ↦ by ext w <;> exact one_smul _ _
    mul_smul := fun _ _ _ ↦ by ext w <;> exact mul_smul _ _ _
    smul_zero := fun _ ↦ by ext w <;> exact smul_zero _
    smul_add := fun _ _ _ ↦ by ext w <;> exact smul_add _ _ _
    add_smul := fun _ _ _ ↦ by ext w <;> exact add_smul _ _ _
    zero_smul := fun _ ↦ by ext w <;> exact zero_smul _ _ }

/-- Underlying real inner product core on `ambientArchSpace M`. -/
@[instance_reducible, expose] noncomputable def rawCore :
    @InnerProductSpace.Core ℝ (ambientArchSpace M) _ (rawAddCommGroup M) (rawModule M) :=
  let _ := rawAddCommGroup M; let _ := rawModule M
  let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  { inner := fun x y ↦
      (∑ w, inner ℝ (x.realPart w) (y.realPart w)) +
        ∑ w, inner ℝ (x.complexPart w) (y.complexPart w)
    conj_inner_symm := fun x y ↦ by simp only [conj_trivial, real_inner_comm]
    re_inner_nonneg := fun x ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
    add_left := fun x y z ↦ by
      change (∑ w, inner ℝ (x.realPart w + y.realPart w) (z.realPart w)) +
          (∑ w, inner ℝ (x.complexPart w + y.complexPart w) (z.complexPart w)) = _
      simp only [inner_add_left, Finset.sum_add_distrib]; ring
    smul_left := fun x y r ↦ by
      change (∑ w, inner ℝ (r • x.realPart w) (y.realPart w)) +
          (∑ w, inner ℝ (r • x.complexPart w) (y.complexPart w)) = _
      simp only [inner_smul_left, conj_trivial, ← Finset.mul_sum]; ring
    definite := fun x hx ↦ by
      change (∑ w, inner ℝ (x.realPart w) (x.realPart w)) +
          (∑ w, inner ℝ (x.complexPart w) (x.complexPart w)) = 0 at hx
      have h1nn : ∀ w, 0 ≤ inner ℝ (x.realPart w) (x.realPart w) := fun _ ↦ real_inner_self_nonneg
      have h2nn : ∀ w, 0 ≤ inner ℝ (x.complexPart w) (x.complexPart w) :=
        fun _ ↦ real_inner_self_nonneg
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun w _ ↦ h1nn w)
        (Finset.sum_nonneg fun w _ ↦ h2nn w)).mp hx
      rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ h1nn w] at h1
      rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ h2nn w] at h2
      exact ambientArchSpace.ext (funext fun w ↦ inner_self_eq_zero.mp (h1 w (Finset.mem_univ w)))
        (funext fun w ↦ inner_self_eq_zero.mp (h2 w (Finset.mem_univ w))) }

/-- Normed additive group instance on `ambientArchSpace M`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ambientArchSpace M) :=
  let _ := rawAddCommGroup M; let _ := rawModule M; let h := (rawCore M).toNormedAddCommGroup
  { toAddCommGroup := rawAddCommGroup M, norm := h.norm, dist := h.dist, dist_self := h.dist_self,
    dist_comm := h.dist_comm, dist_triangle := h.dist_triangle, edist_dist := h.edist_dist,
    eq_of_dist_eq_zero := h.eq_of_dist_eq_zero, dist_eq := h.dist_eq }

/-- Real inner product space instance on `ambientArchSpace M`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (ambientArchSpace M) :=
  let _ := rawAddCommGroup M; let _ := rawModule M
  let h := @InnerProductSpace.ofCore _ _ _ (rawAddCommGroup M) (rawModule M) (rawCore M).toCore
  { toModule := rawModule M, inner := (rawCore M).inner, norm_smul_le := h.norm_smul_le,
    norm_sq_eq_re_inner := h.norm_sq_eq_re_inner, conj_inner_symm := h.conj_inner_symm,
    add_left := h.add_left, smul_left := h.smul_left }

@[simp] lemma smul_realPart (r : ℝ) (x : ambientArchSpace M)
    (w : {w : InfinitePlace K // w.IsReal}) : (r • x).realPart w = r • x.realPart w := rfl

@[simp] lemma smul_complexPart (r : ℝ) (x : ambientArchSpace M)
    (w : {w : InfinitePlace K // w.IsComplex}) : (r • x).complexPart w = r • x.complexPart w := rfl

/-- Finite dimensionality of `ambientArchSpace M` over `ℝ` when `V` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional K V] :
    FiniteDimensional ℝ (ambientArchSpace M) := by
  classical
  let f : (((w : {w : InfinitePlace K // w.IsReal}) → ArchRealFiber M w) ×
      ((w : {w : InfinitePlace K // w.IsComplex}) → WeightedComplexFiber M w)) →ₗ[ℝ]
      ambientArchSpace M :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective f fun x ↦ ⟨(x.realPart, x.complexPart), rfl⟩

/-- Borel measurable space instance on `ambientArchSpace M`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (ambientArchSpace M) := borel _

/-- Borel space instance on `ambientArchSpace M`. -/
instance instBorelSpace : BorelSpace (ambientArchSpace M) := ⟨rfl⟩

/-- Canonical Riemannian measure space instance on `ambientArchSpace M`. -/
noncomputable instance instMeasureSpace [FiniteDimensional K V] :
    MeasureSpace (ambientArchSpace M) := measureSpaceOfInnerProductSpace

lemma inner_eq [Fintype {w : InfinitePlace K // w.IsReal}]
    [Fintype {w : InfinitePlace K // w.IsComplex}] (x y : ambientArchSpace M) :
    inner ℝ x y = (∑ w, inner ℝ (x.realPart w) (y.realPart w)) +
      ∑ w, inner ℝ (x.complexPart w) (y.complexPart w) := by
  let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  change (∑ w : {w : InfinitePlace K // w.IsReal}, inner ℝ (x.realPart w) (y.realPart w)) +
      ∑ w : {w : InfinitePlace K // w.IsComplex}, inner ℝ (x.complexPart w) (y.complexPart w) = _
  congr 1 <;> exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

lemma norm_sq_eq [Fintype {w : InfinitePlace K // w.IsReal}]
    [Fintype {w : InfinitePlace K // w.IsComplex}] (x : ambientArchSpace M) :
    ‖x‖ ^ 2 = (∑ w, ‖x.realPart w‖ ^ 2) + ∑ w, ‖x.complexPart w‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, inner_eq]
  simp only [real_inner_self_eq_norm_sq]

end ambientArchSpace
end HermitianMetric

/-- An adelic Hermitian lattice $\overline{E} = (V, \Lambda, \{\lVert\cdot\rVert_w\})$ over
$\mathcal{O}_K$: a full finitely generated $\mathcal{O}_K$-lattice $\Lambda \subseteq V$ together
with archimedean Euclidean/Hermitian metrics at all infinite places of $K$. -/
@[ext]
structure HermitianLattice (K : Type*) (V : Type*) [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] where
  /-- Underlying full $\mathcal{O}_K$-submodule $\Lambda \subseteq V$. -/
  lattice : Submodule (𝓞 K) V
  /-- Finiteness and full $K$-span condition on $\Lambda$. -/
  isLattice : lattice.IsFullLattice K
  /-- Archimedean metrics on the base-changed fibers $V_w$. -/
  metric : HermitianMetric K V

section Lattice

variable {K V W V₁ V₂ : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
variable [AddCommGroup V₁] [Module K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
variable [AddCommGroup V₂] [Module K V₂] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]

namespace HermitianLattice

/-- Typeclass witness that `E.lattice` is a full `𝓞 K`-lattice in `V`. -/
instance instIsLattice (E : HermitianLattice K V) : E.lattice.IsFullLattice K := E.isLattice

/-- Rank $\mathrm{rk}(E) := \dim_K V$ of the underlying $K$-vector space. -/
noncomputable def rank (_E : HermitianLattice K V) : ℕ := Module.finrank K V

lemma rank_def (E : HermitianLattice K V) : E.rank = Module.finrank K V := by rw [rank]

/-- Placewise archimedean norm $\lVert v \rVert_w$ of `v : V` at an infinite place `w`. -/
noncomputable def placeNorm (E : HermitianLattice K V) (w : InfinitePlace K) (v : V) : ℝ := by
  classical
  exact if hw : w.IsReal then
    ‖ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩)
      ((1 : ScalarLift (w.embedding_of_isReal hw)) ⊗ₜ[K] v)‖
  else
    ‖ArchComplexFiber.of (M := E.metric)
      (w := ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩)
      ((1 : ScalarLift w.embedding) ⊗ₜ[K] v)‖

lemma placeNorm_of_isReal (E : HermitianLattice K V) {w : InfinitePlace K} (hw : w.IsReal)
    (v : V) :
    E.placeNorm w v =
      ‖ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩)
        ((1 : ScalarLift (w.embedding_of_isReal hw)) ⊗ₜ[K] v)‖ := by
  classical
  simp [placeNorm, hw]

lemma placeNorm_of_isComplex (E : HermitianLattice K V) {w : InfinitePlace K}
    (hw : w.IsComplex) (v : V) :
    E.placeNorm w v =
      ‖ArchComplexFiber.of (M := E.metric) (w := ⟨w, hw⟩)
        ((1 : ScalarLift w.embedding) ⊗ₜ[K] v)‖ := by
  classical
  have hn : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [placeNorm, hn]

lemma placeNorm_nonneg (E : HermitianLattice K V) (w : InfinitePlace K) (v : V) :
    0 ≤ E.placeNorm w v := by
  by_cases hw : w.IsReal
  · rw [E.placeNorm_of_isReal hw]; exact norm_nonneg _
  · rw [E.placeNorm_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp hw)]
    exact norm_nonneg _

@[simp] lemma placeNorm_zero (E : HermitianLattice K V) (w : InfinitePlace K) :
    E.placeNorm w 0 = 0 := by
  by_cases hw : w.IsReal
  · rw [E.placeNorm_of_isReal hw, TensorProduct.tmul_zero]; exact norm_zero
  · rw [E.placeNorm_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp hw),
      TensorProduct.tmul_zero]; exact norm_zero

@[simp] lemma placeNorm_neg (E : HermitianLattice K V) (w : InfinitePlace K) (v : V) :
    E.placeNorm w (-v) = E.placeNorm w v := by
  by_cases hw : w.IsReal
  · rw [E.placeNorm_of_isReal hw, E.placeNorm_of_isReal hw, TensorProduct.tmul_neg]
    exact norm_neg _
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [E.placeNorm_of_isComplex hc, E.placeNorm_of_isComplex hc, TensorProduct.tmul_neg]
    exact norm_neg _

lemma placeNorm_eq_of_metric_eq {E₁ E₂ : HermitianLattice K V} (hm : E₁.metric = E₂.metric)
    (w : InfinitePlace K) (v : V) : E₁.placeNorm w v = E₂.placeNorm w v := by
  cases E₁; cases E₂; dsimp only at hm; subst hm; rfl

lemma placeNorm_add_le (E : HermitianLattice K V) (w : InfinitePlace K) (u v : V) :
    E.placeNorm w (u + v) ≤ E.placeNorm w u + E.placeNorm w v := by
  by_cases hw : w.IsReal
  · rw [E.placeNorm_of_isReal hw, E.placeNorm_of_isReal hw, E.placeNorm_of_isReal hw,
      TensorProduct.tmul_add]; exact norm_add_le _ _
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [E.placeNorm_of_isComplex hc, E.placeNorm_of_isComplex hc, E.placeNorm_of_isComplex hc,
      TensorProduct.tmul_add]; exact norm_add_le _ _

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma tmul_smul_K {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜) (k : K) (v : V) :
    (1 : ScalarLift φ) ⊗ₜ[K] (k • v) = (φ k) • ((1 : ScalarLift φ) ⊗ₜ[K] v) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    show algebraMap K (ScalarLift φ) k = (φ k) • (1 : ScalarLift φ) by ext; simp,
    ← TensorProduct.smul_tmul']

@[simp] lemma placeNorm_smul (E : HermitianLattice K V) (w : InfinitePlace K) (k : K) (v : V) :
    E.placeNorm w (k • v) = w k * E.placeNorm w v := by
  by_cases hw : w.IsReal
  · rw [E.placeNorm_of_isReal hw, E.placeNorm_of_isReal hw, tmul_smul_K]
    have hsm : ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩)
        ((w.embedding_of_isReal hw k) • ((1 : _) ⊗ₜ[K] v)) =
        (w.embedding_of_isReal hw k) •
          ArchRealFiber.of (M := E.metric) (w := ⟨w, hw⟩) ((1 : _) ⊗ₜ[K] v) := rfl
    rw [hsm, norm_smul, ← InfinitePlace.norm_embedding_of_isReal hw k]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [E.placeNorm_of_isComplex hc, E.placeNorm_of_isComplex hc, tmul_smul_K]
    have hsm : ArchComplexFiber.of (M := E.metric) (w := ⟨w, hc⟩)
        ((w.embedding k) • ((1 : _) ⊗ₜ[K] v)) =
        (w.embedding k) • ArchComplexFiber.of (M := E.metric) (w := ⟨w, hc⟩) ((1 : _) ⊗ₜ[K] v) :=
      rfl
    rw [hsm, norm_smul, ← InfinitePlace.norm_embedding_eq w k]

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma one_tmul_injective {𝕜 : Type*} [RCLike 𝕜] (φ : K →+* 𝕜)
    (hV : FiniteDimensional K V) :
    Function.Injective fun v : V ↦ (1 : ScalarLift φ) ⊗ₜ[K] v := by
  classical
  let b := Module.finBasis K V
  intro u v huv
  have hdiff : (1 : ScalarLift φ) ⊗ₜ[K] (u - v) = 0 := by
    rw [TensorProduct.tmul_sub, sub_eq_zero]; exact huv
  let b' := b.baseChange (ScalarLift φ)
  have hrep (i : Fin (Module.finrank K V)) : b.repr (u - v) i = 0 := by
    have hi := congrArg (fun z ↦ b'.repr z i) hdiff
    rw [map_zero, Finsupp.zero_apply] at hi
    have hcoeff : b'.repr ((1 : ScalarLift φ) ⊗ₜ[K] (u - v)) i =
        algebraMap K (ScalarLift φ) (b.repr (u - v) i) := by
      conv_lhs =>
        rw [← b.sum_repr (u - v), TensorProduct.tmul_sum, map_sum,
          ← Finsupp.lapply_apply (R := ScalarLift φ) i, map_sum]
      rw [Finset.sum_eq_single i]
      · have hsm : (1 : ScalarLift φ) ⊗ₜ[K] (b.repr (u - v) i • b i) =
            algebraMap K (ScalarLift φ) (b.repr (u - v) i) • b' i := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
            ← TensorProduct.smul_tmul', Basis.baseChange_apply]
        rw [Finsupp.lapply_apply, hsm, map_smul, b'.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_eq_same]
      · intro j _ hji
        have hsm : (1 : ScalarLift φ) ⊗ₜ[K] (b.repr (u - v) j • b j) =
            algebraMap K (ScalarLift φ) (b.repr (u - v) j) • b' j := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul,
            ← TensorProduct.smul_tmul', Basis.baseChange_apply]
        rw [Finsupp.lapply_apply, hsm, map_smul, b'.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_eq_of_ne hji.symm]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hcoeff] at hi
    have hval := congrArg ScalarLift.val hi
    rw [ScalarLift.algebraMap_K_val, ScalarLift.val_zero] at hval
    exact φ.injective (hval.trans (map_zero φ).symm)
  exact sub_eq_zero.mp (b.ext_elem fun i ↦ by rw [hrep i, map_zero, Finsupp.zero_apply])

@[simp] lemma placeNorm_eq_zero_iff (E : HermitianLattice K V) (w : InfinitePlace K) (v : V) :
    E.placeNorm w v = 0 ↔ v = 0 := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_cases hw : w.IsReal
  · rw [E.placeNorm_of_isReal hw, norm_eq_zero] at hv
    have hv' : (1 : ScalarLift (w.embedding_of_isReal hw)) ⊗ₜ[K] v =
        (1 : ScalarLift (w.embedding_of_isReal hw)) ⊗ₜ[K] (0 : V) :=
      (congrArg ArchRealFiber.val hv).trans (TensorProduct.tmul_zero _ _).symm
    exact one_tmul_injective _ ‹_› hv'
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [E.placeNorm_of_isComplex hc, norm_eq_zero] at hv
    have hv' : (1 : ScalarLift w.embedding) ⊗ₜ[K] v =
        (1 : ScalarLift w.embedding) ⊗ₜ[K] (0 : V) :=
      (congrArg ArchComplexFiber.val hv).trans (TensorProduct.tmul_zero _ _).symm
    exact one_tmul_injective _ ‹_› hv'

/-- The $n_w$-weighted global Euclidean norm squared $\sum_w n_w \lVert v \rVert_w^2$. -/
noncomputable def globalNormSq (E : HermitianLattice K V) (v : V) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * E.placeNorm w v ^ 2

lemma globalNormSq_def (E : HermitianLattice K V) (v : V) :
    E.globalNormSq v = ∑ w : InfinitePlace K, (w.mult : ℝ) * E.placeNorm w v ^ 2 := by
  unfold globalNormSq; rfl

@[simp] lemma globalNormSq_zero (E : HermitianLattice K V) : E.globalNormSq 0 = 0 := by
  simp [globalNormSq]

@[simp] lemma globalNormSq_neg (E : HermitianLattice K V) (v : V) :
    E.globalNormSq (-v) = E.globalNormSq v := by simp [globalNormSq]

lemma globalNormSq_nonneg (E : HermitianLattice K V) (v : V) : 0 ≤ E.globalNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

@[simp] lemma globalNormSq_eq_zero_iff (E : HermitianLattice K V) (v : V) :
    E.globalNormSq v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  rw [globalNormSq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)] at hv
  obtain ⟨w, hw⟩ := Finset.univ_nonempty (α := InfinitePlace K)
  have hw0 := hv w hw
  rw [mul_eq_zero] at hw0
  exact (E.placeNorm_eq_zero_iff w v).mp
    (sq_eq_zero_iff.mp (hw0.resolve_left InfinitePlace.mult_coe_ne_zero))

/-- Canonical `ℤ`-linear embedding of `V` into the global $n_w$-weighted ambient Hilbert space. -/
noncomputable def archEmbed (E : HermitianLattice K V) : V →ₗ[ℤ] ambientArchSpace E.metric where
  toFun v :=
    ⟨fun w ↦ ArchRealFiber.of (M := E.metric) (w := w)
        ((1 : ScalarLift (w.1.embedding_of_isReal w.2)) ⊗ₜ[K] v),
     fun w ↦ WeightedComplexFiber.of (M := E.metric) (w := w)
        ((1 : ScalarLift w.1.embedding) ⊗ₜ[K] v)⟩
  map_add' u v := by ext w <;> exact TensorProduct.tmul_add _ _ _
  map_smul' n v := by
    ext w
    · change (1 : ScalarLift _) ⊗ₜ[K] (n • v) = n • ((1 : ScalarLift _) ⊗ₜ[K] v)
      rw [← Int.cast_smul_eq_zsmul K, tmul_smul_K, map_intCast, ← Int.cast_smul_eq_zsmul ℝ]
    · change (1 : ScalarLift _) ⊗ₜ[K] (n • v) = n • ((1 : ScalarLift _) ⊗ₜ[K] v)
      rw [← Int.cast_smul_eq_zsmul K, tmul_smul_K, map_intCast]
      exact Int.cast_smul_eq_zsmul ℂ n _

@[simp] lemma archEmbed_realPart (E : HermitianLattice K V) (v : V)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (E.archEmbed v).realPart w = ArchRealFiber.of (M := E.metric) (w := w)
      ((1 : ScalarLift (w.1.embedding_of_isReal w.2)) ⊗ₜ[K] v) := by unfold archEmbed; rfl

@[simp] lemma archEmbed_complexPart (E : HermitianLattice K V) (v : V)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (E.archEmbed v).complexPart w = WeightedComplexFiber.of (M := E.metric) (w := w)
      ((1 : ScalarLift w.1.embedding) ⊗ₜ[K] v) := by unfold archEmbed; rfl

lemma archEmbed_rat_smul (E : HermitianLattice K V) (q : ℚ) (v : V) :
    E.archEmbed ((q : K) • v) = (q : ℝ) • E.archEmbed v := by
  refine ambientArchSpace.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · simp only [archEmbed_realPart, ambientArchSpace.smul_realPart]; ext1
    change (1 : ScalarLift _) ⊗ₜ[K] ((q : K) • v) = (q : ℝ) • ((1 : ScalarLift _) ⊗ₜ[K] v)
    rw [tmul_smul_K, map_ratCast]
  · simp only [archEmbed_complexPart, ambientArchSpace.smul_complexPart]; ext1
    change (1 : ScalarLift _) ⊗ₜ[K] ((q : K) • v) = (q : ℝ) • ((1 : ScalarLift _) ⊗ₜ[K] v)
    rw [tmul_smul_K, map_ratCast, ← Complex.ofReal_ratCast,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    congr 2

@[simp] lemma norm_archEmbed_sq (E : HermitianLattice K V) (v : V) :
    ‖E.archEmbed v‖ ^ 2 = E.globalNormSq v := by
  classical
  rw [ambientArchSpace.norm_sq_eq]
  simp only [archEmbed_realPart, archEmbed_complexPart, WeightedComplexFiber.norm_of_sq_eq]
  rw [globalNormSq, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (InfinitePlace K))
    (fun w ↦ w.IsReal)]
  have h1 : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal),
        (w.mult : ℝ) * E.placeNorm w v ^ 2 =
      ∑ w : {w : InfinitePlace K // w.IsReal},
        ‖ArchRealFiber.of (M := E.metric) (w := w)
          ((1 : ScalarLift (w.1.embedding_of_isReal w.2)) ⊗ₜ[K] v)‖ ^ 2 := by
    rw [Finset.sum_subtype (p := fun w : InfinitePlace K ↦ w.IsReal)
      (Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal))
      (fun _ ↦ by simp) (fun w ↦ (w.mult : ℝ) * E.placeNorm w v ^ 2)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [InfinitePlace.mult_isReal w, Nat.cast_one, one_mul, E.placeNorm_of_isReal w.2]
  have h2 : ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal),
        (w.mult : ℝ) * E.placeNorm w v ^ 2 =
      ∑ w : {w : InfinitePlace K // w.IsComplex},
        2 * ‖ArchComplexFiber.of (M := E.metric) (w := w)
          ((1 : ScalarLift w.1.embedding) ⊗ₜ[K] v)‖ ^ 2 := by
    rw [Finset.sum_subtype (p := fun w : InfinitePlace K ↦ w.IsComplex)
      (Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal))
      (fun _ ↦ by simp [InfinitePlace.not_isReal_iff_isComplex])
      (fun w ↦ (w.mult : ℝ) * E.placeNorm w v ^ 2)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [InfinitePlace.mult_isComplex w, Nat.cast_ofNat, E.placeNorm_of_isComplex w.2]
  rw [h1, h2]

lemma archEmbed_injective (E : HermitianLattice K V) : Function.Injective E.archEmbed := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsq : E.globalNormSq v = 0 := by
    rw [← E.norm_archEmbed_sq, hv, norm_zero, zero_pow two_ne_zero]
  exact (E.globalNormSq_eq_zero_iff v).mp hsq

/-- The embedded $\mathbb{Z}$-lattice $\iota(\Lambda) \subseteq \mathrm{ambientArchSpace}(E)$. -/
noncomputable def realLattice (E : HermitianLattice K V) :
    Submodule ℤ (ambientArchSpace E.metric) :=
  (E.lattice.restrictScalars ℤ).map E.archEmbed

lemma mem_realLattice (E : HermitianLattice K V) (x : ambientArchSpace E.metric) :
    x ∈ E.realLattice ↔ ∃ v ∈ E.lattice, E.archEmbed v = x :=
  Submodule.mem_map

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private lemma coord_eq_zero_of_sum_tmul_eq_zero {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (φ : K →+* 𝕜) (b : Basis ι K V) (f : ι → 𝕜)
    (hf : ∑ j : ι, f j • ((1 : ScalarLift φ) ⊗ₜ[K] b j) = 0) (i : ι) : f i = 0 := by
  let bw := b.baseChange (ScalarLift φ)
  have hsm : ∀ k, f k • ((1 : ScalarLift φ) ⊗ₜ[K] b k) = ScalarLift.of (f k) • bw k :=
    fun k ↦ (ScalarLift.smul_module_eq_val_smul (ScalarLift.of (φ := φ) (f k))
      ((1 : ScalarLift φ) ⊗ₜ[K] b k)).symm.trans (by rw [Basis.baseChange_apply])
  have hi := congrArg (fun z ↦ bw.repr z i) hf
  rw [map_zero, Finsupp.zero_apply, map_sum, ← Finsupp.lapply_apply (R := ScalarLift φ) i,
    map_sum, Finset.sum_eq_single i] at hi
  · rw [Finsupp.lapply_apply, hsm, map_smul, bw.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_eq_same] at hi
    exact congrArg ScalarLift.val hi
  · intro j _ hji
    rw [Finsupp.lapply_apply, hsm, map_smul, bw.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_eq_of_ne hji.symm]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

private noncomputable def coordArchEquiv (E : HermitianLattice K V) {ι : Type*} [Fintype ι]
    (b : Basis ι K V) : (ι → mixedEmbedding.mixedSpace K) ≃ₗ[ℝ] ambientArchSpace E.metric :=
  let toArch : (ι → mixedEmbedding.mixedSpace K) →ₗ[ℝ] ambientArchSpace E.metric :=
    { toFun := fun x ↦
        ⟨fun w ↦ ArchRealFiber.of (M := E.metric) (w := w)
            (∑ i : ι, (x i).1 w • ((1 : ScalarLift (w.1.embedding_of_isReal w.2)) ⊗ₜ[K] b i)),
         fun w ↦ WeightedComplexFiber.of (M := E.metric) (w := w)
            (∑ i : ι, (x i).2 w • ((1 : ScalarLift w.1.embedding) ⊗ₜ[K] b i))⟩
      map_add' := fun x y ↦ ambientArchSpace.ext
        (funext fun w ↦ ArchRealFiber.ext (by
          change (∑ i, ((x + y) i).1 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)) =
            (∑ i, (x i).1 w • _) + ∑ i, (y i).1 w • _
          simp only [Pi.add_apply, Prod.fst_add, add_smul, Finset.sum_add_distrib]))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          change (∑ i, ((x + y) i).2 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)) =
            (∑ i, (x i).2 w • _) + ∑ i, (y i).2 w • _
          simp only [Pi.add_apply, Prod.snd_add, add_smul, Finset.sum_add_distrib]))
      map_smul' := fun r x ↦ ambientArchSpace.ext
        (funext fun w ↦ ArchRealFiber.ext (by
          change (∑ i, ((r • x) i).1 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)) =
            r • ∑ i, (x i).1 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)
          simp only [Pi.smul_apply, Prod.smul_fst, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_assoc r ((x i).1 w) _))
        (funext fun w ↦ WeightedComplexFiber.ext (by
          change (∑ i, ((r • x) i).2 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)) =
            r • ∑ i, (x i).2 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)
          simp only [Pi.smul_apply, Prod.smul_snd, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_assoc r ((x i).2 w) _)) }
  have hbij : Function.Bijective toArch := by
    classical
    have hinj : LinearMap.ker toArch = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      ext i w
      · exact coord_eq_zero_of_sum_tmul_eq_zero (w.1.embedding_of_isReal w.2) b
          (fun j ↦ (x j).1 w) (congrArg (fun z ↦ (z.realPart w).val) hx) i
      · exact coord_eq_zero_of_sum_tmul_eq_zero w.1.embedding b
          (fun j ↦ (x j).2 w) (congrArg (fun z ↦ (z.complexPart w).val) hx) i
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    have hfin_dom : Module.finrank ℝ (ι → mixedEmbedding.mixedSpace K) =
        Fintype.card ι * Module.finrank ℚ K := by
      rw [Module.finrank_pi_fintype, mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    have hfin_cod : Module.finrank ℝ (ambientArchSpace E.metric) =
        Fintype.card ι * Module.finrank ℚ K := by
      let e0 : ambientArchSpace E.metric ≃ₗ[ℝ]
          ((w : {w : InfinitePlace K // w.IsReal}) → ArchRealFiber E.metric w) ×
          ((w : {w : InfinitePlace K // w.IsComplex}) → WeightedComplexFiber E.metric w) :=
        { toFun := fun x ↦ (x.realPart, x.complexPart), invFun := fun p ↦ ⟨p.1, p.2⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [e0.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      have hreal : ∀ w : {w : InfinitePlace K // w.IsReal},
          Module.finrank ℝ (ArchRealFiber E.metric w) = Fintype.card ι := fun w ↦ by
        rw [(ArchRealFiber.linearEquiv E.metric w).finrank_eq,
          ← Module.finrank_mul_finrank ℝ (ScalarLift (w.1.embedding_of_isReal w.2)),
          (ScalarLift.algEquiv (φ := w.1.embedding_of_isReal w.2)).toLinearEquiv.finrank_eq,
          Module.finrank_self ℝ, one_mul, Module.finrank_eq_card_basis (b.baseChange _)]
      have hcplx : ∀ w : {w : InfinitePlace K // w.IsComplex},
          Module.finrank ℝ (WeightedComplexFiber E.metric w) = 2 * Fintype.card ι := fun w ↦ by
        let e : WeightedComplexFiber E.metric w ≃ₗ[ℝ] PlaceFiber w.1.embedding V :=
          { toFun := WeightedComplexFiber.val, invFun := WeightedComplexFiber.of
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        rw [e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ (PlaceFiber w.1.embedding V),
          Complex.finrank_real_complex, ← Module.finrank_mul_finrank ℂ (ScalarLift w.1.embedding),
          (ScalarLift.algEquiv (φ := w.1.embedding)).toLinearEquiv.finrank_eq,
          Module.finrank_self ℂ, one_mul, Module.finrank_eq_card_basis (b.baseChange _)]
      simp_rw [hreal, hcplx, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
      change Fintype.card {w : InfinitePlace K // w.IsReal} * Fintype.card ι +
          Fintype.card {w : InfinitePlace K // w.IsComplex} * (2 * Fintype.card ι) = _
      change InfinitePlace.nrRealPlaces K * Fintype.card ι +
          InfinitePlace.nrComplexPlaces K * (2 * Fintype.card ι) = _
      linear_combination (Fintype.card ι : ℕ) * hcard
    have hinj' := LinearMap.ker_eq_bot.mp hinj
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_dom.trans hfin_cod.symm)).mp hinj'⟩
  LinearEquiv.ofBijective toArch hbij

private lemma coordArchEquiv_mixedEmbedding (E : HermitianLattice K V) {ι : Type*} [Fintype ι]
    (b : Basis ι K V) (v : V) :
    coordArchEquiv E b (fun i ↦ mixedEmbedding K (b.repr v i)) = E.archEmbed v := by
  refine ambientArchSpace.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · rw [archEmbed_realPart]; ext1
    change ∑ i, (mixedEmbedding K (b.repr v i)).1 w • ((1 : _) ⊗ₜ[K] b i) = _
    conv_rhs => rw [(b.sum_repr v).symm, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mixedEmbedding.mixedEmbedding_apply_isReal, ← tmul_smul_K]
  · rw [archEmbed_complexPart]; ext1
    change ∑ i, (mixedEmbedding K (b.repr v i)).2 w • ((1 : _) ⊗ₜ[K] b i) = _
    conv_rhs => rw [(b.sum_repr v).symm, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mixedEmbedding.mixedEmbedding_apply_isComplex, ← tmul_smul_K]

/-- Discreteness of the embedded `ℤ`-lattice `E.realLattice` inside `ambientArchSpace`. -/
instance instDiscreteTopologyRealLattice (E : HermitianLattice K V) :
    DiscreteTopology E.realLattice := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let b := Module.finBasis K V
  let Λcoord : Submodule (𝓞 K) (Fin (Module.finrank K V) → K) :=
    E.lattice.map (b.equivFun.toLinearMap.restrictScalars (𝓞 K))
  have hlat : Λcoord.IsFullLattice K :=
    Submodule.isFullLattice_map E.lattice b.equivFun.toLinearMap b.equivFun.surjective
  have _ : Module.Finite (𝓞 K) Λcoord := Module.Finite.iff_fg.mpr hlat.fg
  let Φ := (coordArchEquiv E b).toContinuousLinearEquiv
  have hmem : ∀ x : E.realLattice, Φ.symm x.1 ∈ Λcoord.mixedImage := by
    rintro ⟨x, hx⟩
    obtain ⟨v, hv, rfl⟩ := (mem_realLattice E x).mp hx
    rw [Submodule.mem_mixedImage]
    refine ⟨b.equivFun v, ⟨v, hv, rfl⟩, ?_⟩
    exact (coordArchEquiv E b).eq_symm_apply.mpr (coordArchEquiv_mixedEmbedding E b v)
  exact DiscreteTopology.of_continuous_injective
    (f := fun x : E.realLattice ↦ (⟨Φ.symm x.1, hmem x⟩ : Λcoord.mixedImage))
    ((Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _)
    fun _ _ h ↦ Subtype.ext (Φ.symm.injective (congrArg Subtype.val h))

/-- Full-rank `ℤ`-lattice structure (`IsZLattice ℝ`) of `E.realLattice` in `ambientArchSpace`. -/
instance instIsZLatticeRealLattice (E : HermitianLattice K V) :
    IsZLattice ℝ E.realLattice := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let b := Module.finBasis K V
  let Λcoord : Submodule (𝓞 K) (Fin (Module.finrank K V) → K) :=
    E.lattice.map (b.equivFun.toLinearMap.restrictScalars (𝓞 K))
  have hlat : Λcoord.IsFullLattice K :=
    Submodule.isFullLattice_map E.lattice b.equivFun.toLinearMap b.equivFun.surjective
  have _ : Module.Finite (𝓞 K) Λcoord := Module.Finite.iff_fg.mpr hlat.fg
  have hzl : IsZLattice ℝ Λcoord.mixedImage := Submodule.isZLattice_mixedImage hlat.span_eq_top
  refine ⟨?_⟩
  have hspan := hzl.span_top
  ext x; simp only [Submodule.mem_top, iff_true]
  have hx : (coordArchEquiv E b).symm x ∈ Submodule.span ℝ (Λcoord.mixedImage : Set _) :=
    hspan ▸ Submodule.mem_top
  have hind : ∀ y ∈ Submodule.span ℝ (Λcoord.mixedImage : Set _),
      coordArchEquiv E b y ∈ Submodule.span ℝ (E.realLattice : Set (ambientArchSpace E.metric))
        := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_mixedImage.mp hz
      exact Submodule.subset_span ((mem_realLattice E _).mpr
        ⟨v, hv, (coordArchEquiv_mixedEmbedding E b v).symm⟩)
    | zero => simp
    | add u v _ _ hu hv =>
      rw [(coordArchEquiv E b).map_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      have hsm : coordArchEquiv E b (r • u) = r • coordArchEquiv E b u := by
        refine ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
          (funext fun w ↦ WeightedComplexFiber.ext ?_)
        · change ∑ i, ((r • u) i).1 w • ((1 : ScalarLift _) ⊗ₜ[K] b i) =
            r • ∑ i, (u i).1 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)
          simp only [Pi.smul_apply, Prod.smul_fst, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_assoc r ((u i).1 w) _
        · change ∑ i, ((r • u) i).2 w • ((1 : ScalarLift _) ⊗ₜ[K] b i) =
            r • ∑ i, (u i).2 w • ((1 : ScalarLift _) ⊗ₜ[K] b i)
          simp only [Pi.smul_apply, Prod.smul_snd, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_assoc r ((u i).2 w) _
      rw [hsm]; exact Submodule.smul_mem _ r hu
  simpa using hind ((coordArchEquiv E b).symm x) hx

/-- Canonical Riemannian volume measure on `ambientArchSpace M`, normalized by giving unit
volume to any orthonormal basis cube. -/
noncomputable def ambientVolume (M : HermitianMetric K V) [FiniteDimensional K V] :
    Measure (ambientArchSpace M) := volume

omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
lemma ambientVolume_def (M : HermitianMetric K V) [FiniteDimensional K V] :
    ambientVolume M = volume := by unfold ambientVolume; rfl

/-- Canonical covolume $\mathrm{covol}(\overline{E}) := \mathrm{covol}(\iota(\Lambda))$ of an
adelic Hermitian lattice in its $n_w$-weighted ambient Euclidean space. -/
noncomputable def covolume (E : HermitianLattice K V) : ℝ :=
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  ZLattice.covolume E.realLattice (ambientVolume E.metric)

lemma covolume_def (E : HermitianLattice K V) :
    let _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    E.covolume = ZLattice.covolume E.realLattice (ambientVolume E.metric) := by unfold covolume; rfl

/-- The covolume of every adelic Hermitian lattice is strictly positive. -/
lemma covolume_pos (E : HermitianLattice K V) : 0 < E.covolume := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [covolume_def]; exact ZLattice.covolume_pos E.realLattice volume

/-! ### Basic Constructions on Adelic Hermitian Lattices -/

/-- Pull back a `HermitianLattice` along a `K`-linear equivalence `e : W ≃ₗ[K] V`. -/
noncomputable def comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    HermitianLattice K W where
  lattice := E.lattice.comap (e.toLinearMap.restrictScalars (𝓞 K))
  isLattice := by
    have heq : E.lattice.comap (e.toLinearMap.restrictScalars (𝓞 K)) =
        E.lattice.map (e.symm.toLinearMap.restrictScalars (𝓞 K)) := by
      ext w
      simp only [Submodule.mem_comap, Submodule.mem_map, LinearMap.coe_restrictScalars,
        LinearEquiv.coe_coe]
      exact ⟨fun hw ↦ ⟨e w, hw, e.symm_apply_apply w⟩,
        fun ⟨v, hv, hvw⟩ ↦ by rwa [← hvw, e.apply_symm_apply]⟩
    rw [heq]
    exact Submodule.isFullLattice_map E.lattice e.symm.toLinearMap e.symm.surjective
  metric := E.metric.comapLinearEquiv e

@[simp]
lemma comapEquiv_lattice (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).lattice = E.lattice.comap (e.toLinearMap.restrictScalars (𝓞 K)) := by
  unfold comapEquiv; rfl

@[simp]
lemma comapEquiv_metric (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).metric = E.metric.comapLinearEquiv e := by
  unfold comapEquiv; rfl

@[simp]
lemma placeNorm_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) (w : InfinitePlace K)
    (x : W) : (E.comapEquiv e).placeNorm w x = E.placeNorm w (e x) := by
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℝ),
      norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, RCLike.re_to_real,
      ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq]
    change ((E.metric.comapLinearEquiv e).realCore ⟨w, hw⟩).inner _ _ = _
    rw [HermitianMetric.comapLinearEquiv_realCore_inner, placeFiberEquiv_tmul]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
    change RCLike.re (((E.metric.comapLinearEquiv e).complexCore ⟨w, hc⟩).inner _ _) = _
    rw [HermitianMetric.comapLinearEquiv_complexCore_inner, placeFiberEquiv_tmul]

private noncomputable def archEquivOfLinearEquiv (M : HermitianMetric K V) (e : W ≃ₗ[K] V) :
    ambientArchSpace (M.comapLinearEquiv e) ≃ₗᵢ[ℝ] ambientArchSpace M where
  toFun z :=
    ⟨fun w ↦ ArchRealFiber.of (M := M) (w := w)
        (placeFiberEquiv (w.1.embedding_of_isReal w.2) e (z.realPart w).val),
     fun w ↦ WeightedComplexFiber.of (M := M) (w := w)
        (placeFiberEquiv w.1.embedding e (z.complexPart w).val)⟩
  invFun z :=
    ⟨fun w ↦ ArchRealFiber.of (M := M.comapLinearEquiv e) (w := w)
        ((placeFiberEquiv (w.1.embedding_of_isReal w.2) e).symm (z.realPart w).val),
     fun w ↦ WeightedComplexFiber.of (M := M.comapLinearEquiv e) (w := w)
        ((placeFiberEquiv w.1.embedding e).symm (z.complexPart w).val)⟩
  map_add' x y := by ext w <;> exact map_add _ _ _
  map_smul' r x := by
    ext w
    · exact map_smul _ _ _
    · change (placeFiberEquiv _ e) ((r : ℂ) • (x.complexPart w).val) =
        (r : ℂ) • (placeFiberEquiv _ e) (x.complexPart w).val
      exact map_smul _ _ _
  left_inv x := by ext w <;> exact LinearEquiv.symm_apply_apply _ _
  right_inv y := by ext w <;> exact LinearEquiv.apply_symm_apply _ _
  norm_map' x := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
      ambientArchSpace.norm_sq_eq]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
        RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq]
      change ((M.comapLinearEquiv e).realCore w).inner _ _ = _
      rw [HermitianMetric.comapLinearEquiv_realCore_inner]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [WeightedComplexFiber.norm_of_sq_eq, WeightedComplexFiber.norm_of_sq_eq,
        norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
      change 2 * RCLike.re (((M.comapLinearEquiv e).complexCore w).inner _ _) = _
      rw [HermitianMetric.comapLinearEquiv_complexCore_inner]

/-- Pullback along a `K`-linear equivalence preserves covolume. -/
theorem covolume_comapEquiv (E : HermitianLattice K V) (e : W ≃ₗ[K] V) :
    (E.comapEquiv e).covolume = E.covolume := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have _ : FiniteDimensional K W := e.symm.finiteDimensional
  let f : ambientArchSpace (E.comapEquiv e).metric ≃ₗᵢ[ℝ] ambientArchSpace E.metric :=
    archEquivOfLinearEquiv E.metric e
  have hlat : (E.comapEquiv e).realLattice =
      ZLattice.comap ℝ E.realLattice f.toLinearEquiv.toLinearMap := by
    ext x
    rw [mem_realLattice, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage,
      SetLike.mem_coe, mem_realLattice]
    simp only [comapEquiv_lattice, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨w, hw, rfl⟩; refine ⟨e w, hw, ?_⟩
      refine ambientArchSpace.ext (funext fun u ↦ ArchRealFiber.ext ?_)
        (funext fun u ↦ WeightedComplexFiber.ext ?_)
      · exact (placeFiberEquiv_tmul _ e (1 : _) w).symm
      · exact (placeFiberEquiv_tmul _ e (1 : _) w).symm
    · rintro ⟨v, hv, hfv⟩; refine ⟨e.symm v, by rwa [e.apply_symm_apply], ?_⟩
      apply f.injective; rw [← hfv]
      refine ambientArchSpace.ext (funext fun u ↦ ArchRealFiber.ext ?_)
        (funext fun u ↦ WeightedComplexFiber.ext ?_)
      · rw [archEmbed_realPart]; change placeFiberEquiv _ e ((1 : _) ⊗ₜ[K] e.symm v) = _
        rw [placeFiberEquiv_tmul, e.apply_symm_apply]
      · rw [archEmbed_complexPart]; change placeFiberEquiv _ e ((1 : _) ⊗ₜ[K] e.symm v) = _
        rw [placeFiberEquiv_tmul, e.apply_symm_apply]
  rw [covolume_def, covolume_def, hlat]
  exact ZLattice.covolume_comap E.realLattice volume volume
    (e := f.toContinuousLinearEquiv) f.measurePreserving

/-- Rank-one adelic Hermitian lattice $\mathcal{O}_K(D)$ attached to an Arakelov divisor `D`. -/
noncomputable def ofArakelovDivisor (D : ArakelovDivisor K) : HermitianLattice K K where
  lattice := (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule
  isLattice :=
    { toIsLattice := Submodule.IsLattice.of_fg K (FractionalIdeal.fg_unit D.fractionalIdeal)
      span_eq_top := eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero D.fractionalIdeal))
        rw [show x = (x * a⁻¹) • a by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ ha0]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ha) }
  metric := HermitianMetric.ofArakelovDivisor D

@[simp] lemma ofArakelovDivisor_lattice (D : ArakelovDivisor K) :
    (ofArakelovDivisor D).lattice =
      (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
  unfold ofArakelovDivisor; rfl

@[simp] lemma ofArakelovDivisor_metric (D : ArakelovDivisor K) :
    (ofArakelovDivisor D).metric = HermitianMetric.ofArakelovDivisor D := by
  unfold ofArakelovDivisor; rfl

@[simp]
lemma placeNorm_ofArakelovDivisor (D : ArakelovDivisor K) (w : InfinitePlace K) (f : K) :
    (ofArakelovDivisor D).placeNorm w f = D.archNormAt w f := by
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, D.archNormAt_def, ← sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (apply_nonneg w f) (Real.exp_nonneg _)),
      norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq]
    change ((HermitianMetric.ofArakelovDivisor D).realCore ⟨w, hw⟩).inner _ _ = _
    rw [HermitianMetric.ofArakelovDivisor_realCore_inner, placeFiberSelf_tmul,
      ScalarLift.val_one, one_mul, real_inner_self_eq_norm_sq,
      ← InfinitePlace.norm_embedding_of_isReal hw f]; ring
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, D.archNormAt_def, ← sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (apply_nonneg w f) (Real.exp_nonneg _)),
      norm_sq_eq_re_inner (𝕜 := ℂ), ArchComplexFiber.inner_of_eq]
    change RCLike.re (((HermitianMetric.ofArakelovDivisor D).complexCore ⟨w, hc⟩).inner _ _) = _
    rw [HermitianMetric.ofArakelovDivisor_complexCore_inner, placeFiberSelf_tmul,
      ScalarLift.val_one, one_mul]
    change RCLike.re ((↑(Real.exp (-D.infPart w) ^ 2) : ℂ) *
      inner ℂ (w.embedding f) (w.embedding f)) = _
    rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), ← InfinitePlace.norm_embedding_eq w f]; ring

@[simp]
lemma globalNormSq_ofArakelovDivisor (D : ArakelovDivisor K) (f : K) :
    (ofArakelovDivisor D).globalNormSq f =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * D.archNormAt w f ^ 2 := by
  simp [globalNormSq]

/-- Scale the archimedean norms of `E` at each place `w` by `r w > 0`. -/
noncomputable def scaleMetric (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : HermitianLattice K V where
  lattice := E.lattice; isLattice := E.isLattice; metric := E.metric.scale r hr

@[simp] lemma scaleMetric_lattice (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : (E.scaleMetric r hr).lattice = E.lattice := by unfold scaleMetric; rfl

@[simp] lemma scaleMetric_metric (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : (E.scaleMetric r hr).metric = E.metric.scale r hr := by
  unfold scaleMetric; rfl

@[simp]
lemma placeNorm_scaleMetric (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : InfinitePlace K) (v : V) :
    (E.scaleMetric r hr).placeNorm w v = r w * E.placeNorm w v := by
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw,
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hr w).le (norm_nonneg _)), mul_pow,
      norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ),
      RCLike.re_to_real, RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq]
    change ((E.metric.scale r hr).realCore ⟨w, hw⟩).inner _ _ = _
    rw [HermitianMetric.scale_realCore_inner]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc,
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hr w).le (norm_nonneg _)), mul_pow,
      norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
    change RCLike.re (((E.metric.scale r hr).complexCore ⟨w, hc⟩).inner _ _) = _
    rw [HermitianMetric.scale_complexCore_inner]
    change ((↑(r w ^ 2) : ℂ) * _).re = r w ^ 2 * _
    rw [Complex.re_ofReal_mul]; rfl

/-- Orthogonal direct sum $\overline{E}_1 \oplus \overline{E}_2$ of two adelic Hermitian
lattices. -/
noncomputable def orthSum (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    HermitianLattice K (V₁ × V₂) where
  lattice := E₁.lattice.prod E₂.lattice
  isLattice := Submodule.IsFullLattice.prod _ _
  metric := E₁.metric.orthSum E₂.metric

@[simp] lemma orthSum_lattice (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.orthSum E₂).lattice = E₁.lattice.prod E₂.lattice := by unfold orthSum; rfl

@[simp] lemma orthSum_metric (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂) :
    (E₁.orthSum E₂).metric = E₁.metric.orthSum E₂.metric := by unfold orthSum; rfl

/-- Pythagorean identity for placewise norms on orthogonal direct sums `E₁.orthSum E₂`. -/
lemma placeNorm_orthSum_sq (E₁ : HermitianLattice K V₁) (E₂ : HermitianLattice K V₂)
    (w : InfinitePlace K) (v₁ : V₁) (v₂ : V₂) :
    (E₁.orthSum E₂).placeNorm w (v₁, v₂) ^ 2 = E₁.placeNorm w v₁ ^ 2 + E₂.placeNorm w v₂ ^ 2 := by
  by_cases hw : w.IsReal
  · rw [placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw, placeNorm_of_isReal _ hw,
      norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ),
      RCLike.re_to_real, RCLike.re_to_real, RCLike.re_to_real,
      ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq]
    change ((E₁.metric.orthSum E₂.metric).realCore ⟨w, hw⟩).inner _ _ = _
    rw [HermitianMetric.orthSum_realCore_inner, placeFiberProd_tmul]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc, placeNorm_of_isComplex _ hc,
      norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq]
    change RCLike.re (((E₁.metric.orthSum E₂.metric).complexCore ⟨w, hc⟩).inner _ _) = _
    rw [HermitianMetric.orthSum_complexCore_inner, placeFiberProd_tmul, map_add]

end HermitianLattice
end Lattice

/-- The trivial rank-one adelic Hermitian lattice $\mathcal{O}_K = \mathcal{O}_K(0)$. -/
noncomputable def HermitianLattice.trivial (K : Type*) [Field K] [NumberField K] :
    HermitianLattice K K := HermitianLattice.ofArakelovDivisor 0

lemma HermitianLattice.trivial_def (K : Type*) [Field K] [NumberField K] :
    HermitianLattice.trivial K = HermitianLattice.ofArakelovDivisor 0 := by unfold trivial; rfl
end PaperLib.AlgebraicGeometry.Hermitian
