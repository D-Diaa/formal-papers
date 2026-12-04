/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Separability of Reproducing Kernel Hilbert Spaces and the Gaussian Kernel

This module proves separability of Kolmogorov spaces and reproducing kernel Hilbert spaces (`RKHS`)
associated with jointly continuous kernels over separable topological domains, together with the
specialization to the real Gaussian radial kernel:

1. **Separability of Kolmogorov spaces** (`Matrix.PosSemidef.separableSpace_kolmogorovSpace`):
   for any separable topological space `α`, scalar field `𝕜` (`[RCLike 𝕜]`), and jointly continuous
   positive-semidefinite kernel `K : α → α → 𝕜`, `Matrix.PosSemidef.KolmogorovSpace hK` is
   separable.
2. **Separability of general scalar and vector RKHSs** (`RKHS.separableSpace_of_continuous_kerFun`,
   `RKHS.separableSpace_of_continuous_rclikeScalarKernel`,
   `RKHS.separableSpace_of_continuous_opKernel`):
   any scalar RKHS over a separable space `α` whose reproducing kernel is jointly continuous (with
   dense span of kernel sections `RKHS.kerFun H x 1`, which holds automatically for every
   `RKHS 𝕜 H α 𝕜`) is separable via `Matrix.PosSemidef.kolmogorovEquiv`; the same holds for
   vector-valued RKHSs `RKHS 𝕜 H α V` when `V` is separable and `RKHS.kernel H` is jointly
   continuous.
3. **Real Gaussian radial kernel RKHS specialization** (`RKHS.continuous_radialGaussianKernel`,
   `RKHS.posSemidef_radialGaussianKernel`, `RKHS.radialGaussianKernelSpace`,
   `RKHS.radialGaussianKernelFeature`, `RKHS.inner_radialGaussianKernelFeature`,
   `RKHS.norm_radialGaussianKernelFeature`, `RKHS.continuous_radialGaussianKernelFeature`,
   `RKHS.separableSpace_radialGaussianKernelSpace`):
   specializing `RadialBasis.gaussianKernel` from
   `PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic` and lifting positive
   semidefiniteness from `Matrix.posSemidef_rexp_neg_mul_sq_norm_comp` via `SeparationQuotient V`,
   yielding unit-norm continuous feature maps (injective when `V` is normed and `0 < t`) and
   separable Gaussian RKHSs over every separable seminormed real inner-product space `V` for all
   `t ≥ 0`.
4. **Witnesses on `ℝ`**: nontrivial, separable, 2-point linearly independent witness at `t = 1 / 2`,
   contrasted with feature collapse at `t = 0` and failure of positive semidefiniteness at
   `t = -(1 / 2)`.

## Main declarations

* `Matrix.PosSemidef.separableSpace_kolmogorovSpace`: separability of `KolmogorovSpace hK`.
* `RKHS.separableSpace_of_continuous_kerFun`, `RKHS.topologicalClosure_span_kerFun_one`,
  `RKHS.separableSpace_of_continuous_rclikeScalarKernel`,
  `RKHS.separableSpace_of_continuous_opKernel`:
  separability of scalar and vector RKHSs from joint kernel continuity.
* `RKHS.continuous_radialGaussianKernel`, `RKHS.posSemidef_radialGaussianKernel`,
  `RKHS.radialGaussianKernelSpace`, `RKHS.radialGaussianKernelFeature`,
  `RKHS.radialGaussianKernelFeature_def`, `RKHS.inner_radialGaussianKernelFeature`,
  `RKHS.norm_radialGaussianKernelFeature`, `RKHS.norm_radialGaussianKernelFeature_sub_sq`,
  `RKHS.continuous_radialGaussianKernelFeature`, `RKHS.radialGaussianKernelFeature_dense`,
  `RKHS.radialGaussianKernelFeature_injective`, `RKHS.separableSpace_radialGaussianKernelSpace`:
  real Gaussian radial-kernel RKHS specialization on `RadialBasis.gaussianKernel`.
* `RKHS.radialGaussianKernelSpace_real_half_witness`,
  `RKHS.radialGaussianKernelSpace_real_half_rkhs_witness`,
  `RKHS.radialGaussianKernel_real_zero_and_neg_half_witness`: positive and boundary/negative
  witnesses on `ℝ`.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace

/-! ### 1. Separability of Kolmogorov spaces -/

namespace Matrix.PosSemidef

/-- If `α` is a separable topological space and `K : α → α → 𝕜` is a jointly continuous
positive-semidefinite scalar kernel over `𝕜` (`[RCLike 𝕜]`), then its canonical Kolmogorov
Hilbert space `Matrix.PosSemidef.KolmogorovSpace hK` is separable. -/
theorem separableSpace_kolmogorovSpace {𝕜 α : Type*} [RCLike 𝕜] [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] {K : α → α → 𝕜} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) :
    TopologicalSpace.SeparableSpace (Matrix.PosSemidef.KolmogorovSpace hK) := by
  have hsep : TopologicalSpace.IsSeparable
      (Set.range (Matrix.PosSemidef.kolmogorovFeature hK)) :=
    TopologicalSpace.isSeparable_range (Matrix.PosSemidef.continuous_kolmogorovFeature hK hKc)
  have hspan : TopologicalSpace.IsSeparable
      (Submodule.span 𝕜 (Set.range (Matrix.PosSemidef.kolmogorovFeature hK)) :
        Set (Matrix.PosSemidef.KolmogorovSpace hK)) :=
    hsep.span
  have hdense : Dense
      (Submodule.span 𝕜 (Set.range (Matrix.PosSemidef.kolmogorovFeature hK)) :
        Set (Matrix.PosSemidef.KolmogorovSpace hK)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (Matrix.PosSemidef.kolmogorovFeature_dense hK)
  exact hdense.isSeparable_iff.mp hspan

end Matrix.PosSemidef

/-! ### 2. Separability of reproducing kernel Hilbert spaces -/

namespace RKHS

section ScalarRKHS

/-- If a scalar reproducing kernel Hilbert space `H` over a separable space `α` has a jointly
continuous kernel `(x, y) ↦ RKHS.kernel H x y 1` and the scalar kernel sections
`x ↦ RKHS.kerFun H x 1` span a dense subspace of `H`, then `H` is separable. -/
theorem separableSpace_of_continuous_kerFun {𝕜 H α : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H α 𝕜]
    [TopologicalSpace α] [TopologicalSpace.SeparableSpace α]
    (hKc : Continuous (Function.uncurry fun x y : α ↦ RKHS.kernel H x y 1))
    (hdense :
      (Submodule.span 𝕜 (Set.range fun x : α ↦ RKHS.kerFun H x 1)).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨hpsd, hinner⟩ := TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) fun _ _ ↦ rfl
  have := Matrix.PosSemidef.separableSpace_kolmogorovSpace hpsd hKc
  let e := Matrix.PosSemidef.kolmogorovEquiv hpsd (fun x ↦ RKHS.kerFun H x 1) hinner hdense
  exact e.surjective.denseRange.separableSpace e.continuous

/-- In any scalar reproducing kernel Hilbert space `RKHS 𝕜 H α 𝕜`, the scalar kernel sections
`x ↦ RKHS.kerFun H x 1` already have dense `𝕜`-linear span in `H`. -/
theorem topologicalClosure_span_kerFun_one {𝕜 H α : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H α 𝕜] :
    (Submodule.span 𝕜 (Set.range fun x : α ↦ RKHS.kerFun H x 1)).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span 𝕜 {RKHS.kerFun H x z | (x : α) (z : 𝕜)} ≤
        Submodule.span 𝕜 (Set.range fun x : α ↦ RKHS.kerFun H x 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, z, rfl⟩
    have hmul : RKHS.kerFun H x z = z • RKHS.kerFun H x 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hmul]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨x, rfl⟩)
  exact top_unique ((RKHS.kerFun_dense H).symm ▸ Submodule.topologicalClosure_mono hspan)

/-- Any scalar reproducing kernel Hilbert space `RKHS 𝕜 H α 𝕜` over a separable space `α` with
jointly continuous scalar kernel `(x, y) ↦ RKHS.kernel H x y 1` is separable. -/
theorem separableSpace_of_continuous_rclikeScalarKernel {𝕜 H α : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H α 𝕜]
    [TopologicalSpace α] [TopologicalSpace.SeparableSpace α]
    (hKc : Continuous (Function.uncurry fun x y : α ↦ RKHS.kernel H x y 1)) :
    TopologicalSpace.SeparableSpace H :=
  separableSpace_of_continuous_kerFun hKc topologicalClosure_span_kerFun_one

end ScalarRKHS

section VectorRKHS

/-- Any vector-valued reproducing kernel Hilbert space `RKHS 𝕜 H α V` over a separable domain `α`
and separable target Hilbert space `V` with jointly continuous operator kernel
`(x, y) ↦ RKHS.kernel H x y` is separable. -/
theorem separableSpace_of_continuous_opKernel {𝕜 H α V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H α V]
    [TopologicalSpace α] [TopologicalSpace.SeparableSpace α]
    (hKc : Continuous fun p : α × α ↦ RKHS.kernel H p.1 p.2) :
    TopologicalSpace.SeparableSpace H := by
  have hker : Continuous (RKHS.kerFun H) :=
    (RKHS.continuous_kernel_iff_continuous_kerFun H).mp hKc
  have hmap : Continuous fun p : α × V ↦ RKHS.kerFun H p.1 p.2 :=
    (hker.comp continuous_fst).clm_apply continuous_snd
  have hrange : TopologicalSpace.IsSeparable
      (Set.range fun p : α × V ↦ RKHS.kerFun H p.1 p.2) :=
    TopologicalSpace.isSeparable_range hmap
  have hset : {RKHS.kerFun H x v | (x : α) (v : V)} =
      Set.range fun p : α × V ↦ RKHS.kerFun H p.1 p.2 := by
    ext f
    simp [Set.mem_range, Prod.exists]
  have hspan : TopologicalSpace.IsSeparable
      (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : α) (v : V)} : Set H) := by
    rw [hset]
    exact hrange.span
  have hdense : Dense (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : α) (v : V)} : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (RKHS.kerFun_dense H)
  exact hdense.isSeparable_iff.mp hspan

end VectorRKHS

/-! ### 3. Real Gaussian radial kernel RKHS specialization -/

section RadialGaussianKernel

/-- Joint continuity of `RadialBasis.gaussianKernel t` on `V × V` for any seminormed additive
commutative group `V`. -/
theorem continuous_radialGaussianKernel {V : Type*} [SeminormedAddCommGroup V] (t : ℝ) :
    Continuous (Function.uncurry (RadialBasis.gaussianKernel t (E := V))) := by
  have heq : Function.uncurry (RadialBasis.gaussianKernel t (E := V)) =
      fun p : V × V ↦ Real.exp (-t * ‖p.1 - p.2‖ ^ 2) := by
    ext p
    exact RadialBasis.gaussianKernel_def t p.1 p.2
  rw [heq]
  fun_prop

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positive semidefiniteness of `RadialBasis.gaussianKernel t` for `0 ≤ t` on any seminormed real
inner-product space `V`, lifted from `SeparationQuotient V` via
`Matrix.posSemidef_rexp_neg_mul_sq_norm_comp`. -/
theorem posSemidef_radialGaussianKernel {t : ℝ} (ht : 0 ≤ t) :
    Matrix.PosSemidef (RadialBasis.gaussianKernel t (E := V)) := by
  have heq :
      RadialBasis.gaussianKernel t (E := V) =
        fun a b : V ↦
          Real.exp (-(t * ‖(SeparationQuotient.mk a : SeparationQuotient V) -
            SeparationQuotient.mk b‖ ^ 2)) := by
    ext a b
    rw [RadialBasis.gaussianKernel_def, ← SeparationQuotient.mk_sub,
      SeparationQuotient.norm_mk, neg_mul]
  rw [heq]
  exact Matrix.posSemidef_rexp_neg_mul_sq_norm_comp
    (SeparationQuotient.mk : V → SeparationQuotient V) ht

variable (V) in
/-- The canonical reproducing kernel Hilbert space (Kolmogorov space) of the real Gaussian radial
kernel `RadialBasis.gaussianKernel t` on `V` for `0 ≤ t`. -/
noncomputable abbrev radialGaussianKernelSpace {t : ℝ} (ht : 0 ≤ t) :=
  Matrix.PosSemidef.KolmogorovSpace (posSemidef_radialGaussianKernel (V := V) ht)

/-- The canonical feature map sending `x : V` to its reproducing kernel feature vector in
`RKHS.radialGaussianKernelSpace V ht`. -/
noncomputable def radialGaussianKernelFeature {t : ℝ} (ht : 0 ≤ t) (x : V) :
    radialGaussianKernelSpace V ht :=
  Matrix.PosSemidef.kolmogorovFeature (posSemidef_radialGaussianKernel (V := V) ht) x

/-- Definitional formula for `RKHS.radialGaussianKernelFeature`. -/
theorem radialGaussianKernelFeature_def {t : ℝ} (ht : 0 ≤ t) (x : V) :
    radialGaussianKernelFeature ht x =
      Matrix.PosSemidef.kolmogorovFeature (posSemidef_radialGaussianKernel (V := V) ht) x := by
  rfl

/-- Inner products of Gaussian feature vectors recover `RadialBasis.gaussianKernel`. -/
@[simp]
theorem inner_radialGaussianKernelFeature {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    ⟪radialGaussianKernelFeature ht x, radialGaussianKernelFeature ht y⟫_ℝ =
      RadialBasis.gaussianKernel t x y := by
  rw [radialGaussianKernelFeature_def, radialGaussianKernelFeature_def]
  exact Matrix.PosSemidef.inner_kolmogorovFeature
    (posSemidef_radialGaussianKernel (V := V) ht) x y

/-- Every Gaussian radial-kernel feature vector has unit norm in
`RKHS.radialGaussianKernelSpace V ht`. -/
@[simp]
theorem norm_radialGaussianKernelFeature {t : ℝ} (ht : 0 ≤ t) (x : V) :
    ‖radialGaussianKernelFeature ht x‖ = 1 := by
  have hsq : ‖radialGaussianKernelFeature ht x‖ ^ 2 = 1 := by
    rw [radialGaussianKernelFeature_def, Matrix.PosSemidef.norm_kolmogorovFeature_sq,
      RCLike.re_to_real, RadialBasis.gaussianKernel_self]
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (radialGaussianKernelFeature ht x)])

/-- Squared norm distance between two Gaussian radial-kernel feature vectors. -/
theorem norm_radialGaussianKernelFeature_sub_sq {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    ‖radialGaussianKernelFeature ht x - radialGaussianKernelFeature ht y‖ ^ 2 =
      2 - 2 * RadialBasis.gaussianKernel t x y := by
  rw [radialGaussianKernelFeature_def, radialGaussianKernelFeature_def,
    Matrix.PosSemidef.norm_kolmogorovFeature_sub_sq, RCLike.re_to_real, RCLike.re_to_real,
    RCLike.re_to_real, RadialBasis.gaussianKernel_self, RadialBasis.gaussianKernel_self]
  ring

/-- Continuity of the Gaussian feature map `x ↦ RKHS.radialGaussianKernelFeature ht x`. -/
theorem continuous_radialGaussianKernelFeature {t : ℝ} (ht : 0 ≤ t) :
    Continuous (radialGaussianKernelFeature (V := V) ht) := by
  have heq : radialGaussianKernelFeature (V := V) ht =
      Matrix.PosSemidef.kolmogorovFeature (posSemidef_radialGaussianKernel (V := V) ht) :=
    funext fun x ↦ radialGaussianKernelFeature_def ht x
  rw [heq]
  exact Matrix.PosSemidef.continuous_kolmogorovFeature
    (posSemidef_radialGaussianKernel (V := V) ht) (continuous_radialGaussianKernel t)

/-- The Gaussian feature vectors span a dense subspace of
`RKHS.radialGaussianKernelSpace V ht`. -/
theorem radialGaussianKernelFeature_dense {t : ℝ} (ht : 0 ≤ t) :
    (Submodule.span ℝ (Set.range (radialGaussianKernelFeature (V := V) ht))).topologicalClosure =
      ⊤ := by
  have heq : radialGaussianKernelFeature (V := V) ht =
      Matrix.PosSemidef.kolmogorovFeature (posSemidef_radialGaussianKernel (V := V) ht) :=
    funext fun x ↦ radialGaussianKernelFeature_def ht x
  rw [heq]
  exact Matrix.PosSemidef.kolmogorovFeature_dense (posSemidef_radialGaussianKernel (V := V) ht)

/-- If `V` is a separable seminormed real inner-product space and `0 ≤ t`, then the Gaussian
Hilbert space `RKHS.radialGaussianKernelSpace V ht` is separable. -/
theorem separableSpace_radialGaussianKernelSpace [TopologicalSpace.SeparableSpace V]
    {t : ℝ} (ht : 0 ≤ t) :
    TopologicalSpace.SeparableSpace (radialGaussianKernelSpace V ht) :=
  Matrix.PosSemidef.separableSpace_kolmogorovSpace (posSemidef_radialGaussianKernel (V := V) ht)
    (continuous_radialGaussianKernel t)

end RadialGaussianKernel

section RadialGaussianKernelInjective

/-- For strictly positive rate `0 < t` on a normed real inner-product space, the Gaussian feature
map is injective on `V`. -/
theorem radialGaussianKernelFeature_injective {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {t : ℝ} (ht : 0 < t) :
    Function.Injective (radialGaussianKernelFeature (V := V) ht.le) := by
  intro x y hxy
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : RadialBasis.gaussianKernel t x y < 1 := by
    rw [RadialBasis.gaussianKernel_def, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
    exact mul_pos ht (sq_pos_of_pos hpos)
  have hsq := norm_radialGaussianKernelFeature_sub_sq ht.le x y
  rw [hxy, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

end RadialGaussianKernelInjective

/-! ### 4. Concrete witnesses on `ℝ` -/

section Witnesses

/-- Concrete nontrivial separable Gaussian RKHS witness on `ℝ` at `t = 1 / 2`:
`radialGaussianKernelSpace ℝ ht` is separable and nontrivial, `radialGaussianKernelFeature ht` is
injective with unit-norm vectors, `radialGaussianKernelFeature ht 0` and
`radialGaussianKernelFeature ht 1` are linearly independent with inner product
`Real.exp (-(1 / 2))`. -/
theorem radialGaussianKernelSpace_real_half_witness :
    let ht : (0 : ℝ) ≤ 1 / 2 := by norm_num
    TopologicalSpace.SeparableSpace (radialGaussianKernelSpace ℝ ht) ∧
      Nontrivial (radialGaussianKernelSpace ℝ ht) ∧
      Function.Injective (radialGaussianKernelFeature (V := ℝ) ht) ∧
      LinearIndependent ℝ
        ![radialGaussianKernelFeature ht (0 : ℝ), radialGaussianKernelFeature ht 1] ∧
      ⟪radialGaussianKernelFeature ht (0 : ℝ), radialGaussianKernelFeature ht 1⟫_ℝ =
        Real.exp (-(1 / 2)) ∧
      ‖radialGaussianKernelFeature ht (0 : ℝ)‖ = 1 := by
  intro ht
  have hsep : TopologicalSpace.SeparableSpace (radialGaussianKernelSpace ℝ ht) :=
    separableSpace_radialGaussianKernelSpace ht
  have hnorm0 : ‖radialGaussianKernelFeature ht (0 : ℝ)‖ = 1 :=
    norm_radialGaussianKernelFeature ht 0
  have hne0 : radialGaussianKernelFeature ht (0 : ℝ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm0
    exact zero_ne_one hnorm0
  have hnontriv : Nontrivial (radialGaussianKernelSpace ℝ ht) := ⟨⟨_, 0, hne0⟩⟩
  have hinj : Function.Injective (radialGaussianKernelFeature (V := ℝ) ht) :=
    radialGaussianKernelFeature_injective (by norm_num : (0 : ℝ) < 1 / 2)
  have hinner01 :
      ⟪radialGaussianKernelFeature ht (0 : ℝ), radialGaussianKernelFeature ht 1⟫_ℝ =
        Real.exp (-(1 / 2)) := by
    rw [inner_radialGaussianKernelFeature, RadialBasis.gaussianKernel_def]
    norm_num
  have hli :
      LinearIndependent ℝ
        ![radialGaussianKernelFeature ht (0 : ℝ), radialGaussianKernelFeature ht 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v ↦ ⟪radialGaussianKernelFeature ht (0 : ℝ), v⟫_ℝ) hg
    have h1 := congrArg (fun v ↦ ⟪radialGaussianKernelFeature ht (1 : ℝ), v⟫_ℝ) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right,
      real_inner_smul_right, inner_radialGaussianKernelFeature, RadialBasis.gaussianKernel_self,
      inner_zero_right, mul_one] at h0 h1
    rw [RadialBasis.gaussianKernel_symm (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ)] at h1
    have h01_val :
        RadialBasis.gaussianKernel (1 / 2 : ℝ) (0 : ℝ) (1 : ℝ) = Real.exp (-(1 / 2)) := by
      rw [RadialBasis.gaussianKernel_def]
      norm_num
    rw [h01_val] at h0 h1
    have hexp_lt : Real.exp (-(1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
    have hsub : (g 0 - g 1) * (1 - Real.exp (-(1 / 2))) = 0 := by linarith
    have hg01 : g 0 = g 1 := by
      rcases mul_eq_zero.mp hsub with hdiff | hfac
      · exact sub_eq_zero.mp hdiff
      · linarith
    have hadd : g 0 * (1 + Real.exp (-(1 / 2))) = 0 := by
      rw [← hg01] at h0
      linarith
    have hg0 : g 0 = 0 := by
      rcases mul_eq_zero.mp hadd with hg0 | hfac
      · exact hg0
      · linarith
    have hg1 : g 1 = 0 := hg01.symm.trans hg0
    intro i
    fin_cases i <;> assumption
  exact ⟨hsep, hnontriv, hinj, hli, hinner01, hnorm0⟩

/-- Concrete RKHS witness instantiating `RKHS.separableSpace_of_continuous_kerFun` on the
`OfKernel` reproducing kernel Hilbert space of
`RadialBasis.gaussianKernel (1 / 2) (E := ℝ)`. -/
theorem radialGaussianKernelSpace_real_half_rkhs_witness :
    let ht : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let _ : Fact (TauCeti.positiveDefiniteKernelOperator
        (RadialBasis.gaussianKernel (1 / 2) (E := ℝ))).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
        (posSemidef_radialGaussianKernel (V := ℝ) ht)⟩
    TopologicalSpace.SeparableSpace
      (RKHS.OfKernel
        (TauCeti.positiveDefiniteKernelOperator
          (RadialBasis.gaussianKernel (1 / 2) (E := ℝ)))) := by
  intro ht _
  let H := RKHS.OfKernel
    (TauCeti.positiveDefiniteKernelOperator (RadialBasis.gaussianKernel (1 / 2) (E := ℝ)))
  have hker : (fun x y : ℝ ↦ RKHS.kernel H x y 1) =
      RadialBasis.gaussianKernel (1 / 2) (E := ℝ) := by
    ext x y
    rw [RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply
        (RadialBasis.gaussianKernel (1 / 2) (E := ℝ)) x y 1, mul_one]
  have hKc : Continuous (Function.uncurry fun x y : ℝ ↦ RKHS.kernel H x y 1) := by
    rw [hker]
    exact continuous_radialGaussianKernel (1 / 2)
  exact RKHS.separableSpace_of_continuous_kerFun (H := H) hKc
    RKHS.topologicalClosure_span_kerFun_one

/-- Boundary and parameter-sharpness witness on `ℝ`: at `t = 0`, all Gaussian feature vectors
collapse to a single vector
(`radialGaussianKernelFeature ht₀ 0 = radialGaussianKernelFeature ht₀ 1`), whereas at
`t = -(1 / 2) < 0` the kernel `RadialBasis.gaussianKernel (-(1 / 2))` fails positive
semidefiniteness. -/
theorem radialGaussianKernel_real_zero_and_neg_half_witness :
    (let ht₀ : (0 : ℝ) ≤ 0 := le_rfl
    radialGaussianKernelFeature ht₀ (0 : ℝ) = radialGaussianKernelFeature ht₀ 1) ∧
      ¬ Matrix.PosSemidef (RadialBasis.gaussianKernel (-(1 / 2)) (E := ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro ht₀
    have hsq := norm_radialGaussianKernelFeature_sub_sq ht₀ (0 : ℝ) 1
    have hk0 : RadialBasis.gaussianKernel (0 : ℝ) (0 : ℝ) (1 : ℝ) = 1 := by
      rw [RadialBasis.gaussianKernel_def]
      norm_num
    rw [hk0] at hsq
    have hnorm :
        ‖radialGaussianKernelFeature ht₀ (0 : ℝ) - radialGaussianKernelFeature ht₀ 1‖ = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hpsd
    have heq : RadialBasis.gaussianKernel (-(1 / 2)) (E := ℝ) =
        fun a b : ℝ ↦ Real.exp (-(-(1 / 2 : ℝ) * ‖a - b‖ ^ 2)) := by
      ext a b
      rw [RadialBasis.gaussianKernel_def, neg_mul]
    rw [heq] at hpsd
    exact Matrix.not_posSemidef_rexp_neg_mul_sq_norm_of_neg (V := ℝ) (by norm_num) hpsd

end Witnesses

end RKHS
