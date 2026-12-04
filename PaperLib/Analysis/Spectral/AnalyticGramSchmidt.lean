/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-Analytic Gram–Schmidt Orthonormalization and Frame Matrices in Complex Hilbert Spaces

Real-analyticity of the complex inner product `⟪u t, v t⟫_ℂ`, nonzero norms `‖u t‖`, complex
scalar multiplication `c t • u t`, unnormalized and normalized complex Gram–Schmidt
orthonormalization `InnerProductSpace.gramSchmidt ℂ` and `InnerProductSpace.gramSchmidtNormed ℂ`
for families `x : ι → ℝ → H` of `AnalyticOnNhd ℝ` maps into a complex Hilbert space `H`, and
real-analyticity and Hermitianness of Gram/frame matrices `(i, j) ↦ ⟪u i t, T t (u j t)⟫_ℂ`.

## Main declarations

* `analyticAt_inner_real`, `analyticAt_norm_real_of_ne_zero`: real inner-product and nonzero-norm
  real-analyticity.
* `analyticAt_inner_complex`, `analyticAt_norm_complex_of_ne_zero`,
  `analyticAt_complex_smul`, `analyticAt_conj_comp`: complex inner-product, nonzero-norm,
  complex scalar-multiplication, and complex-conjugation real-analyticity.
* `analyticOnNhd_gramSchmidt_complex`, `analyticOnNhd_gramSchmidtNormed_complex`: real-analytic
  complex Gram–Schmidt orthogonalization and orthonormalization preserving complex spans.
* `analyticOnNhd_frameMatrix`, `isHermitian_frameMatrix_of_isSymmetric`,
  `isHermitian_frameMatrix`: real-analyticity and Hermitian symmetry of the Gram/frame matrix
  `Matrix.of fun i j ↦ ⟪u i t, T t (u j t)⟫_ℂ`.
* Witnesses on `EuclideanSpace ℂ (Fin 2)`: positive real-analytic orthonormal frame witness and
  sharpness witness showing failure of analyticity at a point of linear dependence.
-/

public section

noncomputable section

open Complex Filter Metric Set Submodule Topology
open scoped InnerProductSpace Matrix

section RealAndComplexInner

private def realInnerBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun r y ↦ by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ by ext y; exact inner_add_left x₁ x₂ y
      map_smul' := fun r x ↦ by ext y; simp [inner_smul_left] }
    1 fun x y ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) x y

private lemma realInnerBilin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : realInnerBilin E x y = ⟪x, y⟫_ℝ := rfl

/-- Real-analyticity of the real inner product `t ↦ ⟪u t, v t⟫_ℝ`. -/
theorem analyticAt_inner_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} {p : ℝ} (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun t ↦ ⟪u t, v t⟫_ℝ) p := by
  simpa only [realInnerBilin_apply] using
    ((realInnerBilin E).analyticAt_bilinear (u p, v p)).comp₂ hu hv

/-- Real-analyticity of the nonzero norm `t ↦ ‖u t‖` in a real inner product space. -/
theorem analyticAt_norm_real_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℝ → E} {p : ℝ} (hu : AnalyticAt ℝ u p) (hne : u p ≠ 0) :
    AnalyticAt ℝ (fun t ↦ ‖u t‖) p := by
  have hx : 0 < ⟪u p, u p⟫_ℝ := @real_inner_self_pos E _ _ _ |>.mpr hne
  have hsqrt : AnalyticAt ℝ Real.sqrt ⟪u p, u p⟫_ℝ :=
    (((analyticAt_log hx).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr <| by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      dsimp only [Pi.mul_apply]
      rw [← Real.rpow_def_of_pos hs, ← Real.sqrt_eq_rpow]
  refine (hsqrt.comp_of_eq (analyticAt_inner_real hu hu) rfl).congr
    (Eventually.of_forall fun t ↦ ?_)
  change Real.sqrt ⟪u t, u t⟫_ℝ = ‖u t‖
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private def complexInnerBilin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] : H →L[ℝ] H →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℂ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun r y ↦ by
            simp only [RingHom.id_apply, ← algebraMap_smul ℂ r y, inner_smul_right,
              Complex.coe_algebraMap, Complex.real_smul] }
      map_add' := fun x₁ x₂ ↦ by ext y; exact inner_add_left x₁ x₂ y
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, ← algebraMap_smul ℂ r x, inner_smul_left, Complex.coe_algebraMap,
          Complex.conj_ofReal, Complex.real_smul] }
    1 fun x y ↦ by simpa using norm_inner_le_norm (𝕜 := ℂ) x y

private lemma complexInnerBilin_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] (x y : H) : complexInnerBilin H x y = ⟪x, y⟫_ℂ := rfl

/-- Real-analyticity of the complex inner product `t ↦ ⟪u t, v t⟫_ℂ` for `AnalyticAt ℝ` curves
into a complex inner product space. -/
theorem analyticAt_inner_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] {u v : ℝ → H} {p : ℝ}
    (hu : AnalyticAt ℝ u p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun t ↦ ⟪u t, v t⟫_ℂ) p := by
  simpa only [complexInnerBilin_apply] using
    ((complexInnerBilin H).analyticAt_bilinear (u p, v p)).comp₂ hu hv

/-- Real-analyticity of complex conjugation composed with a real-analytic complex-valued curve. -/
theorem analyticAt_conj_comp {f : ℝ → ℂ} {p : ℝ} (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun t ↦ starRingEnd ℂ (f t)) p :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f p)).comp_of_eq hf rfl

/-- Real-analyticity of complex scalar multiplication `t ↦ c t • u t` for real-analytic `c : ℝ → ℂ`
and `u : ℝ → H`. -/
theorem analyticAt_complex_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] {c : ℝ → ℂ} {u : ℝ → H} {p : ℝ}
    (hc : AnalyticAt ℝ c p) (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun t ↦ c t • u t) p :=
  (((ContinuousLinearMap.lsmul ℂ ℂ (E := H)).bilinearRestrictScalars ℝ).analyticAt_bilinear
    (c p, u p)).comp₂ hc hu

/-- Real-analyticity of the nonzero norm `t ↦ ‖u t‖` in a complex inner product space. -/
theorem analyticAt_norm_complex_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {u : ℝ → H} {p : ℝ} (hu : AnalyticAt ℝ u p) (hne : u p ≠ 0) :
    AnalyticAt ℝ (fun t ↦ ‖u t‖) p := by
  have hre : AnalyticAt ℝ (fun t ↦ (⟪u t, u t⟫_ℂ).re) p :=
    (Complex.reCLM.analyticAt _).comp_of_eq (analyticAt_inner_complex hu hu) rfl
  have hre_sq : ∀ x : H, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x ↦ by
    simpa [RCLike.re] using (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hx : 0 < (⟪u p, u p⟫_ℂ).re := by
    rw [hre_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsqrt : AnalyticAt ℝ Real.sqrt (⟪u p, u p⟫_ℂ).re :=
    (((analyticAt_log hx).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr <| by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      dsimp only [Pi.mul_apply]
      rw [← Real.rpow_def_of_pos hs, ← Real.sqrt_eq_rpow]
  refine (hsqrt.comp_of_eq hre rfl).congr (Eventually.of_forall fun t ↦ ?_)
  change Real.sqrt (⟪u t, u t⟫_ℂ).re = ‖u t‖
  rw [hre_sq, Real.sqrt_sq (norm_nonneg _)]

end RealAndComplexInner

section ComplexGramSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- **Real-analytic complex Gram–Schmidt orthogonalization**: given `AnalyticOnNhd ℝ` curves
`x : ι → ℝ → H` that are `ℂ`-linearly independent at every `p ∈ I`, the unnormalized complex
Gram–Schmidt vectors `InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k` are `AnalyticOnNhd ℝ` on
`I`, mutually orthogonal, everywhere nonzero, and span the same complex subspace at every
`p ∈ I`. -/
theorem analyticOnNhd_gramSchmidt_complex {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {I : Set ℝ} {x : ι → ℝ → H} (hx : ∀ i, AnalyticOnNhd ℝ (x i) I)
    (hli : ∀ p ∈ I, LinearIndependent ℂ (fun i ↦ x i p)) :
    (∀ k : ι, AnalyticOnNhd ℝ
      (fun p ↦ InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k) I) ∧
    (∀ p ∈ I, Pairwise fun a b ↦
      ⟪InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) a,
        InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) b⟫_ℂ = 0) ∧
    (∀ p ∈ I, ∀ k : ι, InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k ≠ 0) ∧
    (∀ p ∈ I, Submodule.span ℂ (Set.range fun k ↦
        InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k) =
      Submodule.span ℂ (Set.range fun k ↦ x k p)) := by
  have han : ∀ k : ι, AnalyticOnNhd ℝ
      (fun p ↦ InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k) I := by
    intro k
    refine WellFounded.induction (C := fun k ↦ AnalyticOnNhd ℝ
        (fun p ↦ InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k) I)
      (IsWellOrder.wf (r := (· < · : ι → ι → Prop))) k fun k ih p hp ↦ ?_
    have hterm : ∀ i ∈ Finset.Iio k, AnalyticAt ℝ
        (fun q ↦ (⟪InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i, x k q⟫_ℂ /
          ⟪InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i,
            InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i⟫_ℂ) •
          InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i) p := fun i hi ↦ by
      have hi_an := ih i (Finset.mem_Iio.mp hi) p hp
      have hi_ne : InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j p) i ≠ 0 :=
        InnerProductSpace.gramSchmidt_ne_zero i (hli p hp)
      have hden : ⟪InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j p) i,
          InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j p) i⟫_ℂ ≠ 0 :=
        inner_self_ne_zero.mpr hi_ne
      exact analyticAt_complex_smul
        ((analyticAt_inner_complex hi_an (hx k p hp)).div
          (analyticAt_inner_complex hi_an hi_an) hden)
        hi_an
    have hsub := (hx k p hp).sub
      (Finset.analyticAt_fun_sum (Finset.Iio k) fun i hi ↦ hterm i hi)
    refine hsub.congr (Eventually.of_forall fun q ↦ ?_)
    change x k q - ∑ i ∈ Finset.Iio k,
        (⟪InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i, x k q⟫_ℂ /
          ⟪InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i,
            InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i⟫_ℂ) •
          InnerProductSpace.gramSchmidt ℂ (fun j ↦ x j q) i =
      InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i q) k
    rw [InnerProductSpace.gramSchmidt_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.starProjection_singleton, RCLike.ofReal_pow,
      ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  exact ⟨han,
    fun p _ ↦ InnerProductSpace.gramSchmidt_pairwise_orthogonal ℂ _,
    fun p hp k ↦ InnerProductSpace.gramSchmidt_ne_zero k (hli p hp),
    fun p _ ↦ InnerProductSpace.span_gramSchmidt ℂ _⟩

/-- **Real-analytic complex Gram–Schmidt orthonormalization**: given `AnalyticOnNhd ℝ` curves
`x : ι → ℝ → H` that are `ℂ`-linearly independent at every `p ∈ I`, the normalized complex
Gram–Schmidt vectors `InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i p) k` are
`AnalyticOnNhd ℝ` on `I`, orthonormal at every `p ∈ I`, and span the same complex subspace at
every `p ∈ I`. -/
theorem analyticOnNhd_gramSchmidtNormed_complex {ι : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] {I : Set ℝ} {x : ι → ℝ → H}
    (hx : ∀ i, AnalyticOnNhd ℝ (x i) I) (hli : ∀ p ∈ I, LinearIndependent ℂ (fun i ↦ x i p)) :
    (∀ k : ι, AnalyticOnNhd ℝ
      (fun p ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i p) k) I) ∧
    (∀ p ∈ I, Orthonormal ℂ (fun k ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i p) k)) ∧
    (∀ p ∈ I, Submodule.span ℂ (Set.range fun k ↦
        InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i p) k) =
      Submodule.span ℂ (Set.range fun k ↦ x k p)) := by
  have hgs := analyticOnNhd_gramSchmidt_complex hx hli
  refine ⟨fun k p hp ↦ ?_,
    fun p hp ↦ InnerProductSpace.gramSchmidtNormed_orthonormal (hli p hp),
    fun p hp ↦ (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ)
      (fun i ↦ x i p)).trans (hgs.2.2.2 p hp)⟩
  have hk_an := hgs.1 k p hp
  have hk_ne := hgs.2.2.1 p hp k
  have hnorm_ne : ‖InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i p) k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hk_ne
  have hinv_an : AnalyticAt ℝ
      (fun q ↦ (‖InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i q) k‖)⁻¹) p :=
    (analyticAt_norm_complex_of_ne_zero hk_an hk_ne).inv hnorm_ne
  refine (hinv_an.smul hk_an).congr (Eventually.of_forall fun q ↦ ?_)
  change ‖InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i q) k‖⁻¹ •
      InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i q) k =
    InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i q) k
  rw [InnerProductSpace.gramSchmidtNormed, ← map_inv₀ (algebraMap ℝ ℂ), algebraMap_smul]

end ComplexGramSchmidt

section FrameMatrix

private def clmEvalBilin (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] : (H →L[ℂ] H) →L[ℝ] H →L[ℝ] H :=
  LinearMap.mkContinuous₂
    { toFun := fun T ↦
        { toFun := fun x ↦ T x
          map_add' := fun x₁ x₂ ↦ T.map_add x₁ x₂
          map_smul' := fun r x ↦ by
            rw [RingHom.id_apply, ← algebraMap_smul ℂ r x, map_smul, algebraMap_smul] }
      map_add' := fun T₁ T₂ ↦ by ext x; simp
      map_smul' := fun r T ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply] }
    1 fun T x ↦ by simpa using T.le_opNorm x

private lemma clmEvalBilin_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] (T : H →L[ℂ] H) (x : H) :
    clmEvalBilin H T x = T x := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]

/-- Real-analyticity of evaluation `t ↦ T t (u t)` for real-analytic `T : ℝ → (H →L[ℂ] H)` and
`u : ℝ → H`. -/
theorem analyticAt_clm_apply_complex {T : ℝ → (H →L[ℂ] H)} {u : ℝ → H} {p : ℝ}
    (hT : AnalyticAt ℝ T p) (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun t ↦ T t (u t)) p := by
  simpa only [clmEvalBilin_apply] using
    ((clmEvalBilin H).analyticAt_bilinear (T p, u p)).comp₂ hT hu

/-- The Gram/frame matrix `(i, j) ↦ ⟪u i t, T t (u j t)⟫_ℂ` of a real-analytic operator family `T`
in a real-analytic frame `u` is entrywise `AnalyticOnNhd ℝ`. -/
theorem analyticOnNhd_frameMatrix {m : ℕ} {I : Set ℝ}
    {T : ℝ → (H →L[ℂ] H)} (hT : AnalyticOnNhd ℝ T I)
    {u : Fin m → ℝ → H} (hu : ∀ j, AnalyticOnNhd ℝ (u j) I) (i j : Fin m) :
    AnalyticOnNhd ℝ (fun t ↦ ⟪u i t, T t (u j t)⟫_ℂ) I := fun t ht ↦
  analyticAt_inner_complex (hu i t ht) (analyticAt_clm_apply_complex (hT t ht) (hu j t ht))

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- If `T` is symmetric (`(T : H →ₗ[ℂ] H).IsSymmetric`), then its frame matrix
`Matrix.of fun i j ↦ ⟪u i, T (u j)⟫_ℂ` is Hermitian. -/
theorem isHermitian_frameMatrix_of_isSymmetric {m : ℕ} {T : H →L[ℂ] H}
    (hT : (T : H →ₗ[ℂ] H).IsSymmetric) (u : Fin m → H) :
    (Matrix.of fun i j ↦ ⟪u i, T (u j)⟫_ℂ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_def, inner_conj_symm]
  exact hT (u i) (u j)

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- If `T` is self-adjoint on a complete complex inner product space, then its frame matrix
`Matrix.of fun i j ↦ ⟪u i, T (u j)⟫_ℂ` is Hermitian. -/
theorem isHermitian_frameMatrix [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (u : Fin m → H) :
    (Matrix.of fun i j ↦ ⟪u i, T (u j)⟫_ℂ).IsHermitian :=
  isHermitian_frameMatrix_of_isSymmetric (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT)
    u

end FrameMatrix

section Witnesses

private noncomputable def witnessVec0 (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, Complex.I * (t : ℂ)]

private noncomputable def witnessVec1 (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![Complex.I * (t : ℂ), 2]

private lemma analyticOnNhd_witnessVec0 : AnalyticOnNhd ℝ witnessVec0 univ := by
  intro t _
  have hc : AnalyticAt ℝ (fun s : ℝ ↦ (![1, Complex.I * (s : ℂ)] : Fin 2 → ℂ)) t := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap.analyticAt
    _).comp_of_eq hc rfl

private lemma analyticOnNhd_witnessVec1 : AnalyticOnNhd ℝ witnessVec1 univ := by
  intro t _
  have hc : AnalyticAt ℝ (fun s : ℝ ↦ (![Complex.I * (s : ℂ), 2] : Fin 2 → ℂ)) t := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)
    · exact analyticAt_const
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap.analyticAt
    _).comp_of_eq hc rfl

private lemma linearIndependent_witnessVec (t : ℝ) :
    LinearIndependent ℂ ![witnessVec0 t, witnessVec1 t] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    witnessVec0, witnessVec1] at h0 h1
  have hdet : (2 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < 2 + t ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hc0 : c 0 = 0 := by
    have heq : ((2 : ℂ) + (t : ℂ) ^ 2) * c 0 =
        2 * (c 0 * 1 + c 1 * (Complex.I * (t : ℂ))) -
          Complex.I * (t : ℂ) * (c 0 * (Complex.I * (t : ℂ)) + c 1 * 2) := by
      calc ((2 : ℂ) + (t : ℂ) ^ 2) * c 0
          = (2 - (Complex.I * (t : ℂ)) ^ 2) * c 0 := by
              rw [mul_pow, Complex.I_sq]; ring
        _ = 2 * (c 0 * 1 + c 1 * (Complex.I * (t : ℂ))) -
              Complex.I * (t : ℂ) * (c 0 * (Complex.I * (t : ℂ)) + c 1 * 2) := by ring
    rw [h0, h1, mul_zero, mul_zero, sub_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hdet
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_mul, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by norm_num)
  fin_cases i <;> assumption

/-- **Positive witness** on `EuclideanSpace ℂ (Fin 2)`: real-analytic Gram–Schmidt
orthonormalization of two linearly independent complex vectors produces an `AnalyticOnNhd ℝ`
orthonormal basis on `ℝ`. -/
theorem gramSchmidtNormed_complex_witness :
    let x : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2) :=
      ![fun t ↦ WithLp.toLp 2 ![1, Complex.I * (t : ℂ)],
        fun t ↦ WithLp.toLp 2 ![Complex.I * (t : ℂ), 2]]
    (∀ k : Fin 2, AnalyticOnNhd ℝ
      (fun t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) k) univ) ∧
    (∀ t : ℝ, Orthonormal ℂ (fun k ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) k)) ∧
    (∀ t : ℝ, Submodule.span ℂ (Set.range fun k ↦
        InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) k) = ⊤) := by
  intro x
  have hx : ∀ i : Fin 2, AnalyticOnNhd ℝ (x i) univ := fun i ↦ by
    fin_cases i
    · exact analyticOnNhd_witnessVec0
    · exact analyticOnNhd_witnessVec1
  have hli : ∀ t ∈ (univ : Set ℝ), LinearIndependent ℂ (fun i ↦ x i t) := fun t _ ↦ by
    convert linearIndependent_witnessVec t using 1
    ext i j; fin_cases i <;> rfl
  obtain ⟨han, horth, hspan⟩ := analyticOnNhd_gramSchmidtNormed_complex hx hli
  refine ⟨han, fun t ↦ horth t (mem_univ t), fun t ↦ ?_⟩
  rw [hspan t (mem_univ t)]
  refine Submodule.eq_top_of_finrank_eq ?_
  have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range fun k ↦ x k t)) = 2 := by
    rw [finrank_span_eq_card (hli t (mem_univ t)), Fintype.card_fin]
  simpa [finrank_euclideanSpace_fin] using hfin

/-- **Sharpness witness**: if linear independence fails at `t = 0`, `gramSchmidtNormed ℂ` is
neither analytic nor continuous at `t = 0` (the second vector jumps from `![0, -1]` for `t < 0`
to `0` at `t = 0` and `![0, 1]` for `t > 0`). -/
theorem gramSchmidtNormed_complex_not_analyticAt_of_dependent :
    let x : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2) :=
      ![fun _ ↦ WithLp.toLp 2 ![1, 0], fun t ↦ WithLp.toLp 2 ![1, (t : ℂ)]]
    (∀ i : Fin 2, AnalyticOnNhd ℝ (x i) univ) ∧
    ¬ LinearIndependent ℂ (fun i ↦ x i 0) ∧
    ¬ AnalyticAt ℝ (fun t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) 1) 0 := by
  intro x
  have hx : ∀ i : Fin 2, AnalyticOnNhd ℝ (x i) univ := fun i t _ ↦ by
    fin_cases i
    · exact analyticAt_const
    · have hc : AnalyticAt ℝ (fun s : ℝ ↦ (![1, (s : ℂ)] : Fin 2 → ℂ)) t := by
        rw [analyticAt_pi_iff]
        intro j
        fin_cases j
        · exact analyticAt_const
        · exact Complex.ofRealCLM.analyticAt t
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
        |>.analyticAt _).comp_of_eq hc rfl
  have hdep : ¬ LinearIndependent ℂ (fun i ↦ x i 0) := by
    intro hli
    have heq : x 0 0 = x 1 0 := by
      ext j; fin_cases j <;> simp [x]
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![1, -1]
      (by simp [Fin.sum_univ_two, heq]) 0
    simp at hcoeff
  have hgs_val : ∀ t : ℝ,
      InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i t) 1 = WithLp.toLp 2 ![0, (t : ℂ)] := by
    intro t
    have h0 : InnerProductSpace.gramSchmidt ℂ (fun i ↦ x i t) 0 = x 0 t := by
      rw [← bot_eq_zero, InnerProductSpace.gramSchmidt_bot]
    have hIio : (Finset.Iio (1 : Fin 2)) = {0} := by decide
    have hnorm0 : ‖x 0 t‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x, Fin.sum_univ_two]
    have hinner01 : ⟪x 0 t, x 1 t⟫_ℂ = 1 := by
      simp [x, PiLp.inner_apply, Fin.sum_univ_two]
    rw [InnerProductSpace.gramSchmidt_def, hIio, Finset.sum_singleton, h0,
      Submodule.starProjection_singleton, hnorm0, one_pow, RCLike.ofReal_one, div_one,
      hinner01, one_smul]
    ext j; fin_cases j <;> simp [x]
  have hnot : ¬ AnalyticAt ℝ
      (fun t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) 1) 0 := by
    intro han
    have hcont : ContinuousAt
        (fun t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i t) 1 1) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ).continuous.continuousAt.comp
        han.continuousAt
    have h0val : InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ x i 0) 1 1 = 0 := by
      rw [InnerProductSpace.gramSchmidtNormed, hgs_val 0]
      simp
    have hlim : Tendsto (fun _ : ℝ ↦ (1 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [h0val] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      rw [InnerProductSpace.gramSchmidtNormed, hgs_val t]
      have hnorm : ‖WithLp.toLp 2 (![0, (t : ℂ)] : Fin 2 → ℂ)‖ = t := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.sqrt_sq ht0.le]
      rw [hnorm, PiLp.smul_apply, WithLp.ofLp_toLp]
      simp [ht0.ne']
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨hx, hdep, hnot⟩

end Witnesses

end
