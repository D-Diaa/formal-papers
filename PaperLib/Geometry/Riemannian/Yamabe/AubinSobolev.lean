/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Aubin's Almost-Sharp Sobolev Inequality and Subcritical Compactness

On a compact smooth boundaryless Riemannian manifold `(M, g)` of dimension `n = finrank ℝ E > 2`,
let `pₙ = TauCeti.Yamabe.criticalExponent n = 2n / (n - 2)`,
`aₙ = TauCeti.Yamabe.conformalCoefficient n = 4(n - 1) / (n - 2)`, and
`Y(Sⁿ) = TauCeti.Yamabe.sphereYamabeConstant n` denote the Yamabe constant of the round sphere.
This module establishes:

1. **Orthonormalized chart distortion** (`exists_orthonormalChart_distortion`): around every point
   `p ∈ M`, a coordinate diffeomorphism `ψ_p = (extChartAt I p).symm ∘ A_p` from an open ball in
   `ℝⁿ` with `1 - δ ≤ J_p ≤ 1 + δ` and `‖fderiv ℝ (w ∘ ψ_p) y‖ ≤ (1 + δ) ‖mgradient I w (ψ_p y)‖`.
2. **Quadratic smooth partition of unity** (`exists_quadratic_smoothPartitionOfUnity`): smooth
   functions `η_i` subordinate to a finite open cover with `∑_i η_i² = 1`.
3. **Aubin's `(1 + ε)`-Sobolev inequality** (`exists_aubin_sobolev_smooth`,
   `exists_aubin_sobolev_sobolevH1`), together with `H¹(M) ↪ L^q(M)` for `1 ≤ q ≤ pₙ`
   (`memLp_criticalExponent_of_sobolevH1`, `memLp_of_le_criticalExponent`) and the global
   critical Sobolev bound (`exists_critical_sobolev_bound_sobolevH1`).
4. **`L^q` continuity and subcritical Rellich–Kondrachov compactness**: continuity of
   `u ↦ eLpNorm (toLp u) (ofReal q) dV` and `u ↦ ∫ |toLp u|^q dV` for `1 ≤ q ≤ pₙ`
   (`continuous_eLpNorm_of_le_criticalExponent`,
   `continuous_integral_abs_rpow_of_le_criticalExponent`), and weak `H¹` / strong `L²` / strong
   `L^q` / a.e. subsequence extraction for bounded sequences in `H¹(M)` when `1 ≤ q < pₙ`
   (`exists_subseq_tendsto_weak_and_Lp_of_bounded`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ConformalGeometry.exists_orthonormalChart_distortion`
* `PaperLib.ConformalGeometry.exists_quadratic_smoothPartitionOfUnity`
* `PaperLib.ConformalGeometry.exists_aubin_sobolev_smooth`
* `PaperLib.ConformalGeometry.memLp_criticalExponent_of_sobolevH1`
* `PaperLib.ConformalGeometry.memLp_of_le_criticalExponent`
* `PaperLib.ConformalGeometry.exists_aubin_sobolev_sobolevH1`
* `PaperLib.ConformalGeometry.exists_critical_sobolev_bound_sobolevH1`
* `PaperLib.ConformalGeometry.continuous_eLpNorm_of_le_criticalExponent`
* `PaperLib.ConformalGeometry.continuous_integral_abs_rpow_of_le_criticalExponent`
* `PaperLib.ConformalGeometry.exists_subseq_tendsto_weak_and_Lp_of_bounded`

## References

* T. Aubin, *Nonlinear Analysis on Manifolds. Monge–Ampère Equations*, Grundlehren der
  mathematischen Wissenschaften, vol. 252, Springer-Verlag, New York, 1982.
  doi:10.1007/978-1-4612-5734-9
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. (N.S.) 17 (1987),
  no. 1, 37–91. doi:10.1090/s0273-0979-1987-15514-5
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics, vol. 5, American Mathematical Society, Providence, RI, 2000.
  doi:10.1090/cln/005
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TauCeti.Yamabe TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace PaperLib.ConformalGeometry

/-! ### Section 1: Orthonormalized Coordinate Distortion -/

section ChartDistortion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Bound on `‖T v‖` from entrywise closeness of the Gram matrix of `T` to the identity matrix. -/
private theorem norm_le_of_gram_close {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (T : EuclideanSpace ℝ (Fin n) →L[ℝ] V) {δ ε₁ : ℝ}
    (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hbound : (n : ℝ) * ε₁ ≤ (1 + δ) ^ 2 - 1)
    (hgram : ∀ i j : Fin n,
      |inner ℝ (T (EuclideanSpace.basisFun (Fin n) ℝ i))
          (T (EuclideanSpace.basisFun (Fin n) ℝ j)) -
        (if i = j then (1 : ℝ) else 0)| ≤ ε₁)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖T v‖ ≤ (1 + δ) * ‖v‖ := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : v = ∑ i : Fin n, v i • b i := by
    ext j; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hTv : T v = ∑ i : Fin n, v i • T (b i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul T (v i) (b i)
  have hnorm_sq : ‖T v‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * inner ℝ (T (b i)) (T (b j)) := by
    rw [← real_inner_self_eq_norm_sq, hTv, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]; ring
  have hv_sq : ∑ i : Fin n, (v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hdiag : ∑ i : Fin n, ∑ j : Fin n, v i * v j * (if i = j then (1 : ℝ) else 0) = ‖v‖ ^ 2 := by
    rw [← hv_sq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  have hdiff : ‖T v‖ ^ 2 - ‖v‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (inner ℝ (T (b i)) (T (b j)) - (if i = j then (1 : ℝ) else 0)) := by
    rw [hnorm_sq, ← hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ |v i|)
    simpa only [Finset.card_univ, Fintype.card_fin, sq_abs, hv_sq] using h1
  have herr : ‖T v‖ ^ 2 - ‖v‖ ^ 2 ≤ ε₁ * (∑ i : Fin n, |v i|) ^ 2 := by
    rw [hdiff]
    calc ∑ i : Fin n, ∑ j : Fin n,
            v i * v j * (inner ℝ (T (b i)) (T (b j)) - (if i = j then (1 : ℝ) else 0))
        ≤ ∑ i : Fin n, ∑ j : Fin n, |v i| * |v j| * ε₁ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            calc v i * v j * (inner ℝ (T (b i)) (T (b j)) - (if i = j then (1 : ℝ) else 0))
                ≤ |v i * v j * (inner ℝ (T (b i)) (T (b j)) - (if i = j then (1 : ℝ) else 0))| :=
                  le_abs_self _
              _ = |v i| * |v j| *
                    |inner ℝ (T (b i)) (T (b j)) - (if i = j then (1 : ℝ) else 0)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ |v i| * |v j| * ε₁ :=
                  mul_le_mul_of_nonneg_left (hgram i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ε₁ * (∑ i : Fin n, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq_le : ‖T v‖ ^ 2 ≤ ((1 + δ) * ‖v‖) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcs hε₁
    have h2 : ε₁ * ((n : ℝ) * ‖v‖ ^ 2) ≤ ((1 + δ) ^ 2 - 1) * ‖v‖ ^ 2 := by
      have : ε₁ * ((n : ℝ) * ‖v‖ ^ 2) = ((n : ℝ) * ε₁) * ‖v‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    nlinarith
  have hnn : 0 ≤ (1 + δ) * ‖v‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (T v)]

/-- Constant section `y ↦ ⟨y, v⟩` of the tangent bundle of a normed space is continuous. -/
private theorem continuous_totalSpaceMk_normedSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : F) :
    Continuous (fun y : F ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, F) F)) := by
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F)) (0 : F)
  have h := e.continuousOn_symm.comp_continuous
    (continuous_id.prodMk (continuous_const (y := v))) (fun _ ↦ by simp [e])
  refine h.congr fun y ↦ ?_
  have he : (e ⟨y, v⟩).2 = v := by simp [e]
  have hsymm : e.symm y v = v := by
    conv_lhs => rw [← he]
    exact e.symm_apply_apply_mk (by simp [e]) v
  change Bundle.TotalSpace.mk y (e.symm y v) = ⟨y, v⟩
  rw [hsymm]

/-- **Orthonormalized local chart with prescribed small metric distortion.**
For every point `p : M` and distortion parameter `δ ∈ (0, 1)`, there exist an open neighborhood
`U ∋ p`, an open Euclidean ball `B = ball y₀ r ⊆ ℝⁿ`, and a linear equivalence `A : ℝⁿ ≃L[ℝ] E`
such that `ψ = (extChartAt I p).symm ∘ A` maps `B` diffeomorphically onto `U`, with Riemannian
Jacobian in `[1 - δ, 1 + δ]` and Euclidean gradient norm bounded by `(1 + δ) ‖∇_g w‖`. -/
theorem exists_orthonormalChart_distortion (p : M) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ (U : Set M) (y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))) (r : ℝ)
      (A : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E),
      IsOpen U ∧ p ∈ U ∧ 0 < r ∧
        (let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M :=
          fun y ↦ (extChartAt I p).symm (A y)
        let B : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) := Metric.ball y₀ r
        A '' B ⊆ (extChartAt I p).target ∧
        ψ '' B = U ∧
        Set.InjOn ψ B ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ ψ B ∧
        (∀ y ∈ B,
          1 - δ ≤ riemannianJacobian (I := I)
            (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis ψ y ∧
          riemannianJacobian (I := I)
            (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis ψ y ≤ 1 + δ) ∧
        (∀ y ∈ B, ∀ w : M → ℝ, MDifferentiableAt I 𝓘(ℝ) w (ψ y) →
          ‖fderiv ℝ (w ∘ ψ) y‖ ≤ (1 + δ) * ‖mgradient I w (ψ y)‖)) := by
  let n := finrank ℝ E; let F := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ; have hdim : finrank ℝ (TangentSpace I p) = n := rfl
  let eTan : F ≃ₗᵢ[ℝ] TangentSpace I p :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim)).repr.symm
  let A : F ≃L[ℝ] E := eTan.toLinearEquiv.toContinuousLinearEquiv
  let y₀ : F := A.symm (extChartAt I p p); let ψ : F → M := fun y ↦ (extChartAt I p).symm (A y)
  let D : Set F := A ⁻¹' (extChartAt I p).target
  have hD_open : IsOpen D := (isOpen_extChartAt_target p).preimage A.continuous
  have hy₀_A : A y₀ = extChartAt I p p := A.apply_symm_apply _
  have hy₀_mem : y₀ ∈ D := by simp only [D, mem_preimage, hy₀_A]; exact mem_extChartAt_target p
  have hψ_y₀ : ψ y₀ = p := by
    dsimp only [ψ]; rw [hy₀_A, (extChartAt I p).left_inv (mem_extChartAt_source p)]
  have hψ_smooth_D : ContMDiffOn 𝓘(ℝ, F) I ∞ ψ D :=
    (contMDiffOn_extChartAt_symm p).comp A.contDiff.contMDiff.contMDiffOn (fun _ hy ↦ hy)
  have hψ_at_y₀ : ContMDiffAt 𝓘(ℝ, F) I ∞ ψ y₀ :=
    hψ_smooth_D.contMDiffAt (hD_open.mem_nhds hy₀_mem)
  have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p) :=
    ((contMDiffOn_extChartAt_symm p (n := 1)).mdifferentiableOn one_ne_zero _
      (mem_extChartAt_target p)).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hmfSymm (v : E) :
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I p p)).symm v) : E) = v := by
    have h1 : (extChartAt I p) ∘ (extChartAt I p).symm =ᶠ[𝓝 (extChartAt I p p)] id := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz
      exact (extChartAt I p).right_inv hz
    have hmd_ext : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) p :=
      mdifferentiableAt_extChartAt (mem_chart_source H p)
    have hcomp_id := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E)) (extChartAt I p p)
      (by simpa [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hmd_ext) hmd_symm
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extChartAt I p) ∘ (extChartAt I p).symm) (extChartAt I p p) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm (extChartAt I p p))).comp
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p)) at hcomp_id
    rw [h1.mfderiv_eq, mfderiv_id, (extChartAt I p).left_inv (mem_extChartAt_source p),
      mfderiv_extChartAt_self] at hcomp_id
    have hv := congrArg (fun L ↦
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I p p)).symm v) : E)) hcomp_id
    exact hv.symm
  have hmf_y₀ (v : F) :
      (mfderiv 𝓘(ℝ, F) I ψ y₀ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm v) : E) =
        (eTan v : E) := by
    have hmd1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (A y₀) := by
      simpa only [hy₀_A] using hmd_symm
    have hmd2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) A y₀ := A.differentiable.mdifferentiable y₀
    have hcomp : mfderiv 𝓘(ℝ, F) I ψ y₀ =
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (A y₀)).comp
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) A y₀) := mfderiv_comp y₀ hmd1 hmd2
    have hmfA : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) A y₀ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A y₀)).symm (A v) := by
      rw [mfderiv_eq_fderiv, A.hasFDerivAt.fderiv]; simp
    have hval := congrArg (fun L ↦
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm v) : E)) hcomp
    rw [ContinuousLinearMap.comp_apply, hmfA] at hval
    have hsymm_v : (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (A y₀)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (A y₀)).symm (A v)) : E) = A v := by
      rw [hy₀_A]; exact hmfSymm (A v)
    rw [hval, hsymm_v]; rfl
  have hgram_y₀ (i j : Fin n) :
      inner ℝ (mfderiv 𝓘(ℝ, F) I ψ y₀ (b i)) (mfderiv 𝓘(ℝ, F) I ψ y₀ (b j)) =
        if i = j then (1 : ℝ) else 0 := by
    have hcast : ∀ {x : M} (_hx : x = p) (u v : TangentSpace I x),
        (u : E) = (eTan (b i) : E) → (v : E) = (eTan (b j) : E) →
        inner ℝ u v = inner ℝ (eTan (b i)) (eTan (b j)) := by
      rintro x rfl u v hu hv; rw [hu, hv]
    change inner ℝ (mfderiv 𝓘(ℝ, F) I ψ y₀ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (b i)))
        (mfderiv 𝓘(ℝ, F) I ψ y₀ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (b j))) = _
    rw [hcast hψ_y₀ _ _ (hmf_y₀ (b i)) (hmf_y₀ (b j)), eTan.inner_map_map]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  have hJ_y₀ : riemannianJacobian (I := I) b.toBasis ψ y₀ = 1 := by
    have hG : Matrix.gram ℝ (fun i : Fin n ↦ mfderiv 𝓘(ℝ, F) I ψ y₀ (b.toBasis i)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; rw [Matrix.gram_apply, Matrix.one_apply, OrthonormalBasis.coe_toBasis]
      exact hgram_y₀ i j
    rw [riemannianJacobian_eq_sqrt_det_gram, hG, Matrix.det_one, Real.sqrt_one]
  have hJ_cont : ContinuousAt (riemannianJacobian (I := I) b.toBasis ψ) y₀ :=
    (continuousOn_riemannianJacobian (I := I) b.toBasis (hψ_smooth_D.of_le (by simp))
      hD_open).continuousAt (hD_open.mem_nhds hy₀_mem)
  have hJ_ev : ∀ᶠ y in 𝓝 y₀,
      1 - δ ≤ riemannianJacobian (I := I) b.toBasis ψ y ∧
      riemannianJacobian (I := I) b.toBasis ψ y ≤ 1 + δ := by
    have hmem : Set.Ioo (1 - δ) (1 + δ) ∈ 𝓝 (riemannianJacobian (I := I) b.toBasis ψ y₀) := by
      rw [hJ_y₀]; exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hJ_cont.preimage_mem_nhds hmem] with y hy using ⟨hy.1.le, hy.2.le⟩
  let ε₁ : ℝ := ((1 + δ) ^ 2 - 1) / ((n : ℝ) + 1)
  have hε₁_pos : 0 < ε₁ := by
    have : 0 < (1 + δ) ^ 2 - 1 := by nlinarith
    positivity
  have hε₁_bound : (n : ℝ) * ε₁ ≤ (1 + δ) ^ 2 - 1 := by
    have : 0 ≤ (1 + δ) ^ 2 - 1 := by nlinarith
    dsimp only [ε₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith
  have hgram_cont (i j : Fin n) :
      ContinuousAt (fun y : F ↦
        inner ℝ (mfderiv 𝓘(ℝ, F) I ψ y (b i)) (mfderiv 𝓘(ℝ, F) I ψ y (b j))) y₀ := by
    have hsec (k : Fin n) : ContinuousAt
        (fun y : F ↦ (⟨ψ y, mfderiv 𝓘(ℝ, F) I ψ y (b k)⟩ : TangentBundle I M)) y₀ :=
      ((hψ_at_y₀.of_le (by simp)).continuousAt_tangentMap le_rfl).comp
        (continuous_totalSpaceMk_normedSpace (b k)).continuousAt
    exact (hsec i).inner_bundle (hsec j)
  have hgram_ev : ∀ᶠ y in 𝓝 y₀, ∀ i j : Fin n,
      |inner ℝ (mfderiv 𝓘(ℝ, F) I ψ y (b i)) (mfderiv 𝓘(ℝ, F) I ψ y (b j)) -
        (if i = j then (1 : ℝ) else 0)| ≤ ε₁ := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hmem : Set.Ioo ((if i = j then (1 : ℝ) else 0) - ε₁)
        ((if i = j then (1 : ℝ) else 0) + ε₁) ∈
        𝓝 (inner ℝ (mfderiv 𝓘(ℝ, F) I ψ y₀ (b i)) (mfderiv 𝓘(ℝ, F) I ψ y₀ (b j))) := by
      rw [hgram_y₀ i j]; exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [(hgram_cont i j).preimage_mem_nhds hmem] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hall : ∀ᶠ y in 𝓝 y₀, y ∈ D ∧
      (1 - δ ≤ riemannianJacobian (I := I) b.toBasis ψ y ∧
        riemannianJacobian (I := I) b.toBasis ψ y ≤ 1 + δ) ∧
      (∀ i j : Fin n,
        |inner ℝ (mfderiv 𝓘(ℝ, F) I ψ y (b i)) (mfderiv 𝓘(ℝ, F) I ψ y (b j)) -
          (if i = j then (1 : ℝ) else 0)| ≤ ε₁) :=
    Filter.Eventually.and (hD_open.mem_nhds hy₀_mem) (hJ_ev.and hgram_ev)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let B : Set F := Metric.ball y₀ r
  let U : Set M := ψ '' B
  have hBsubD : B ⊆ D := fun y hy ↦ (hball y hy).1
  have hAB : A '' B ⊆ (extChartAt I p).target := by rintro _ ⟨y, hy, rfl⟩; exact hBsubD hy
  have hUeq : U = (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (A '' B) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(extChartAt I p).map_target (hBsubD hy), ?_⟩
      rw [mem_preimage, (extChartAt I p).right_inv (hBsubD hy)]; exact ⟨y, hy, rfl⟩
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨y, hy, by dsimp only [ψ]; rw [hxy, (extChartAt I p).left_inv hx]⟩
  have hUopen : IsOpen U := by
    rw [hUeq]; exact isOpen_extChartAt_preimage' p (A.toHomeomorph.isOpenMap _ isOpen_ball)
  have hpU : p ∈ U := ⟨y₀, mem_ball_self hr, hψ_y₀⟩
  have hInj : Set.InjOn ψ B := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h1 := congrArg (extChartAt I p) heq
    dsimp only [ψ] at h1
    rw [(extChartAt I p).right_inv (hBsubD hy₁), (extChartAt I p).right_inv (hBsubD hy₂)] at h1
    exact A.injective h1
  have hψ_smooth_B : ContMDiffOn 𝓘(ℝ, F) I ∞ ψ B := hψ_smooth_D.mono hBsubD
  refine ⟨U, y₀, r, A, hUopen, hpU, hr, hAB, rfl, hInj, hψ_smooth_B,
    fun y hy ↦ (hball y hy).2.1, fun y hy w hw ↦ ?_⟩
  have hψ_md : MDifferentiableAt 𝓘(ℝ, F) I ψ y :=
    ((hψ_smooth_B.of_le (by simp)).mdifferentiableOn one_ne_zero y hy).mdifferentiableAt
      (isOpen_ball.mem_nhds hy)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let T : F →L[ℝ] TangentSpace I (ψ y) :=
    (mfderiv 𝓘(ℝ, F) I ψ y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  have hval : fderiv ℝ (w ∘ ψ) y v = inner ℝ (mgradient I w (ψ y)) (T v) := by
    have h1 : fderiv ℝ (w ∘ ψ) y v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (ψ y)))
        ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (w ∘ ψ) y) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)) := by
      rw [mfderiv_eq_fderiv]; simp
    have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (w ∘ ψ) y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) =
        mfderiv I 𝓘(ℝ) w (ψ y) (T v) := by
      rw [mfderiv_comp (I := 𝓘(ℝ, F)) (I' := I) (I'' := 𝓘(ℝ)) y hw hψ_md]; rfl
    rw [h1, h2]; exact (inner_mgradient (I := I) (T v)).symm
  rw [hval, Real.norm_eq_abs]
  have hTv : ‖T v‖ ≤ (1 + δ) * ‖v‖ :=
    norm_le_of_gram_close T hδ0.le hε₁_pos.le hε₁_bound (hball y hy).2.2 v
  calc |inner ℝ (mgradient I w (ψ y)) (T v)|
      ≤ ‖mgradient I w (ψ y)‖ * ‖T v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖mgradient I w (ψ y)‖ * ((1 + δ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hTv (norm_nonneg _)
    _ = (1 + δ) * ‖mgradient I w (ψ y)‖ * ‖v‖ := by ring

end ChartDistortion

/-! ### Section 2: Quadratic Smooth Partition of Unity -/

section QuadraticPOU

/-- **Quadratic smooth partition of unity** on a compact smooth Hausdorff manifold.
Given a finite nonempty open cover `{U_i}_{i ∈ ι}` of `M`, there exist smooth functions
`η_i ∈ C^∞(M)` with `η_i ≥ 0`, `tsupport (η_i) ⊆ U_i`, and `∑_i (η_i x)² = 1` everywhere. -/
theorem exists_quadratic_smoothPartitionOfUnity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M]
    {ι : Type*} [Fintype ι] [Nonempty ι] (U : ι → Set M)
    (hUopen : ∀ i, IsOpen (U i)) (hUcov : (univ : Set M) ⊆ ⋃ i, U i) :
    ∃ η : ι → C^∞⟮I, M; ℝ⟯,
      (∀ i x, 0 ≤ η i x) ∧
      (∀ i, tsupport (η i : M → ℝ) ⊆ U i) ∧
      (∀ x : M, ∑ i : ι, (η i x) ^ 2 = 1) := by
  obtain ⟨ρ, hρsub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUopen hUcov
  let S : M → ℝ := fun x ↦ ∑ j : ι, (ρ j x) ^ 2
  have hS_pos (x : M) : 0 < S x := by
    have hsum1 : ∑ j : ι, ρ j x = 1 := by
      have h1 := ρ.sum_eq_one (mem_univ x); rwa [finsum_eq_sum_of_fintype] at h1
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun j ↦ ρ j x)
    rw [hsum1, one_pow, Finset.card_univ] at hcs
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hS_smooth : ContMDiff I 𝓘(ℝ) ∞ S := ContMDiff.sum fun j _ ↦ (ρ j).contMDiff.pow 2
  have hsqrt_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.sqrt (S x)) := fun x ↦
    ((contDiffAt_id.sqrt (hS_pos x).ne').contMDiffAt).comp x (hS_smooth x)
  let η : ι → C^∞⟮I, M; ℝ⟯ := fun i ↦
    ⟨fun x ↦ ρ i x / Real.sqrt (S x),
      (ρ i).contMDiff.div₀ hsqrt_smooth fun x ↦ (Real.sqrt_pos.mpr (hS_pos x)).ne'⟩
  refine ⟨η, fun i x ↦ div_nonneg (ρ.nonneg i x) (Real.sqrt_nonneg _), fun i ↦ ?_, fun x ↦ ?_⟩
  · have hsupp : Function.support (η i : M → ℝ) = Function.support (ρ i : M → ℝ) := by
      ext x; simp only [Function.mem_support, η, ContMDiffMap.coeFn_mk, div_ne_zero_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Real.sqrt_pos.mpr (hS_pos x)).ne'⟩⟩
    rw [tsupport, hsupp]; exact hρsub i
  · calc ∑ i : ι, (η i x) ^ 2
        = ∑ i : ι, (ρ i x) ^ 2 / (Real.sqrt (S x)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ div_pow _ _ 2
      _ = (∑ i : ι, (ρ i x) ^ 2) / (Real.sqrt (S x)) ^ 2 := (Finset.sum_div _ _ _).symm
      _ = S x / S x := by rw [Real.sq_sqrt (hS_pos x).le]
      _ = 1 := div_self (hS_pos x).ne'

end QuadraticPOU

/-! ### Section 3: Aubin's `(1 + ε)`-Sobolev Inequality -/

section AubinInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Any `C¹` function with compact support on a normed space is globally Lipschitz. -/
private theorem exists_lipschitzWith_of_contDiff_hasCompactSupport
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (hfc.fderiv ℝ).norm
  refine ⟨C.toNNReal,
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun x ↦ ?_⟩
  exact Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans (hC 0)) |>.mpr
    (by simpa only [coe_nnNorm, Real.norm_of_nonneg (norm_nonneg _)] using hC x)

/-- Finite sum of continuous real-valued functions is continuous. -/
private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite sum of integrable real-valued functions is integrable. -/
private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Integral of a finite sum of integrable real-valued functions equals the sum of integrals. -/
private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [I.Boundaryless] [T2Space M] in
/-- Single-chart sharp Sobolev estimate for a smooth function supported inside an
orthonormalized chart neighborhood with metric distortion `δ`. -/
private theorem chart_sobolev_bound (hn : 2 < finrank ℝ E)
    {p : M} {U : Set M} {y₀ : EuclideanSpace ℝ (Fin (finrank ℝ E))} {r : ℝ}
    {A : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hAB : A '' Metric.ball y₀ r ⊆ (extChartAt I p).target)
    (hU : (fun y ↦ (extChartAt I p).symm (A y)) '' Metric.ball y₀ r = U)
    (hInj : Set.InjOn (fun y ↦ (extChartAt I p).symm (A y)) (Metric.ball y₀ r))
    (hSmooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞
      (fun y ↦ (extChartAt I p).symm (A y)) (Metric.ball y₀ r))
    (hJac : ∀ y ∈ Metric.ball y₀ r,
      1 - δ ≤ riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis
        (fun y ↦ (extChartAt I p).symm (A y)) y ∧
      riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis
        (fun y ↦ (extChartAt I p).symm (A y)) y ≤ 1 + δ)
    (hGrad : ∀ y ∈ Metric.ball y₀ r, ∀ w : M → ℝ, MDifferentiableAt I 𝓘(ℝ) w
      ((extChartAt I p).symm (A y)) →
      ‖fderiv ℝ (w ∘ fun y ↦ (extChartAt I p).symm (A y)) y‖ ≤
        (1 + δ) * ‖mgradient I w ((extChartAt I p).symm (A y))‖)
    (v : C^∞⟮I, M; ℝ⟯) (hv : tsupport (v : M → ℝ) ⊆ U) :
    sphereYamabeConstant (finrank ℝ E) *
        (∫ x, |v x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
          (2 / criticalExponent (finrank ℝ E)) ≤
      (1 + δ) ^ (2 / criticalExponent (finrank ℝ E)) * (1 + δ) ^ 2 * (1 - δ)⁻¹ *
        conformalCoefficient (finrank ℝ E) *
        ∫ x, ‖mgradient I v x‖ ^ 2 ∂riemannianVolume I M := by
  classical
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  let B : Set F := Metric.ball y₀ r; let ψ : F → M := fun y ↦ (extChartAt I p).symm (A y)
  let pn := criticalExponent (finrank ℝ E); let dV := riemannianVolume I M
  have hpn_pos : 0 < pn := criticalExponent_pos hn
  have hdimF : finrank ℝ F = finrank ℝ E := finrank_euclideanSpace_fin
  have hK_compact : IsCompact (tsupport (v : M → ℝ)) := isClosed_closure.isCompact
  have hU_sub_src : U ⊆ (extChartAt I p).source := fun x hx ↦ by
    rw [← hU] at hx; obtain ⟨y, hy, rfl⟩ := hx
    exact (extChartAt I p).map_target (hAB ⟨y, hy, rfl⟩)
  let φ_inv : M → F := fun x ↦ A.symm (extChartAt I p x)
  let K' : Set F := φ_inv '' tsupport (v : M → ℝ)
  have hφ_cont : ContinuousOn φ_inv (tsupport (v : M → ℝ)) :=
    A.symm.continuous.comp_continuousOn ((continuousOn_extChartAt p).mono (hv.trans hU_sub_src))
  have hK'_compact : IsCompact K' := hK_compact.image_of_continuousOn hφ_cont
  have hK'_sub_B : K' ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := hv hx; rw [← hU] at hxU; obtain ⟨y, hy, rfl⟩ := hxU
    have hback : φ_inv (ψ y) = y := by
      dsimp only [φ_inv, ψ]; rw [(extChartAt I p).right_inv (hAB ⟨y, hy, rfl⟩), A.symm_apply_apply]
    rwa [hback]
  let w : F → ℝ := fun y ↦ if y ∈ B then v (ψ y) else 0
  have hw_zero_of_notMem_K' : ∀ y, y ∉ K' → w y = 0 := fun y hyK' ↦ by
    dsimp only [w]
    split_ifs with hyB
    · by_contra hne
      have hback : φ_inv (ψ y) = y := by
        dsimp only [φ_inv, ψ]
        rw [(extChartAt I p).right_inv (hAB ⟨y, hyB, rfl⟩), A.symm_apply_apply]
      exact hyK' ⟨ψ y, subset_tsupport _ hne, hback⟩
    · rfl
  have hw_cpt : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hK'_compact fun y hy ↦ by
      by_contra hnot; exact hy (hw_zero_of_notMem_K' y hnot)
  have hw_contDiff : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyB : y ∈ B
    · have hev : w =ᶠ[𝓝 y] v ∘ ψ := by
        filter_upwards [isOpen_ball.mem_nhds hyB] with z hz
        simp only [w, B, hz, ↓reduceIte, Function.comp_apply]
      have hcm : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 1 (v ∘ ψ) y :=
        (v.contMDiff.of_le (by simp) (ψ y)).comp y
          ((hSmooth.of_le (by simp)).contMDiffAt (isOpen_ball.mem_nhds hyB))
      exact (contMDiffAt_iff_contDiffAt.mp hcm).congr_of_eventuallyEq hev
    · have hev : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK'_compact.isClosed.isOpen_compl.mem_nhds
          (fun h ↦ hyB (hK'_sub_B h))] with z hz
        exact hw_zero_of_notMem_K' z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  obtain ⟨Kw, hKw⟩ := exists_lipschitzWith_of_contDiff_hasCompactSupport hw_contDiff hw_cpt
  have hEuc := sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral_fderiv_sq
    (F := F) (by simpa [hdimF] using hn) hKw hw_cpt
  rw [hdimF] at hEuc
  have hψ_md : ∀ y ∈ B, MDifferentiableAt 𝓘(ℝ, F) I ψ y := fun y hy ↦
    ((hSmooth.of_le (by simp)).mdifferentiableOn one_ne_zero y hy).mdifferentiableAt
      (isOpen_ball.mem_nhds hy)
  have hLp_eq : ∫ x, |v x| ^ pn ∂dV = ∫ x in U, |v x| ^ pn ∂dV := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hv h)
    rw [hv0, abs_zero, Real.zero_rpow hpn_pos.ne']
  have hLp_pull : ∫ x in U, |v x| ^ pn ∂dV =
      ∫ y in B, riemannianJacobian (I := I) b.toBasis ψ y * |v (ψ y)| ^ pn := by
    rw [← hU]
    have hch := b.toBasis.setIntegral_riemannianVolume_image_of_injOn (I := I) (M := M) hdimF
      isOpen_ball.measurableSet hInj hψ_md (fun x ↦ |v x| ^ pn)
    simpa only [b.addHaar_eq_volume, smul_eq_mul] using hch
  have hw_rpow_eq : ∫ y : F, |w y| ^ pn = ∫ y in B, |v (ψ y)| ^ pn := by
    have h1 : ∫ y : F, |w y| ^ pn = ∫ y in B, |w y| ^ pn :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        simp only [w, hy, ↓reduceIte, abs_zero, Real.zero_rpow hpn_pos.ne']).symm
    rw [h1]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ by
      simp only [w, B, hy, ↓reduceIte]
  have hw_int : IntegrableOn (fun y : F ↦ |v (ψ y)| ^ pn) B volume := by
    have hcont : Continuous (fun y : F ↦ |w y| ^ pn) :=
      (hw_contDiff.continuous.abs).rpow_const fun _ ↦ Or.inr hpn_pos.le
    have hsupp : HasCompactSupport (fun y : F ↦ |w y| ^ pn) :=
      hw_cpt.comp_left (g := fun t : ℝ ↦ |t| ^ pn)
        (by rw [abs_zero, Real.zero_rpow hpn_pos.ne'])
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn.congr_fun
      (fun y hy ↦ by simp only [w, B, hy, ↓reduceIte]) isOpen_ball.measurableSet
  have hLp_le : ∫ x, |v x| ^ pn ∂dV ≤ (1 + δ) * ∫ y : F, |w y| ^ pn := by
    rw [hLp_eq, hLp_pull, hw_rpow_eq, ← integral_const_mul]
    have hJ_int : IntegrableOn
        (fun y : F ↦ riemannianJacobian (I := I) b.toBasis ψ y * |v (ψ y)| ^ pn) B volume := by
      have hJ_cont : ContinuousOn (riemannianJacobian (I := I) b.toBasis ψ) B :=
        continuousOn_riemannianJacobian (I := I) b.toBasis (hSmooth.of_le (by simp)) isOpen_ball
      refine (hw_int.const_mul (1 + δ)).mono'
        ((hJ_cont.aestronglyMeasurable isOpen_ball.measurableSet).mul hw_int.aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (riemannianJacobian_nonneg _ _ _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
      exact mul_le_mul_of_nonneg_right (hJac y hy).2 (Real.rpow_nonneg (abs_nonneg _) _)
    exact setIntegral_mono_on hJ_int (hw_int.const_mul (1 + δ)) isOpen_ball.measurableSet
      fun y hy ↦ mul_le_mul_of_nonneg_right (hJac y hy).2 (Real.rpow_nonneg (abs_nonneg _) _)
  have hLp_rpow_le : (∫ x, |v x| ^ pn ∂dV) ^ (2 / pn) ≤
      (1 + δ) ^ (2 / pn) * (∫ y : F, |w y| ^ pn) ^ (2 / pn) := by
    have hnn1 : 0 ≤ ∫ x, |v x| ^ pn ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hnn2 : 0 ≤ ∫ y : F, |w y| ^ pn :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ x, |v x| ^ pn ∂dV) ^ (2 / pn)
        ≤ ((1 + δ) * ∫ y : F, |w y| ^ pn) ^ (2 / pn) :=
          Real.rpow_le_rpow hnn1 hLp_le (by positivity)
      _ = (1 + δ) ^ (2 / pn) * (∫ y : F, |w y| ^ pn) ^ (2 / pn) := Real.mul_rpow (by linarith) hnn2
  have hfderiv_eq : ∫ y : F, ‖fderiv ℝ w y‖ ^ 2 = ∫ y in B, ‖fderiv ℝ (v ∘ ψ) y‖ ^ 2 := by
    have h1 : ∫ y : F, ‖fderiv ℝ w y‖ ^ 2 = ∫ y in B, ‖fderiv ℝ w y‖ ^ 2 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      have hev : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK'_compact.isClosed.isOpen_compl.mem_nhds
          (fun h ↦ hy (hK'_sub_B h))] with z hz
        exact hw_zero_of_notMem_K' z hz
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
    rw [h1]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    have hev : w =ᶠ[𝓝 y] v ∘ ψ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [w, B, hz, ↓reduceIte, Function.comp_apply]
    rw [hev.fderiv_eq]
  have hgrad_pull : ∫ x in U, ‖mgradient I v x‖ ^ 2 ∂dV =
      ∫ y in B, riemannianJacobian (I := I) b.toBasis ψ y * ‖mgradient I v (ψ y)‖ ^ 2 := by
    rw [← hU]
    have hch := b.toBasis.setIntegral_riemannianVolume_image_of_injOn (I := I) (M := M) hdimF
      isOpen_ball.measurableSet hInj hψ_md (fun x ↦ ‖mgradient I v x‖ ^ 2)
    simpa only [b.addHaar_eq_volume, smul_eq_mul] using hch
  have hgrad_int_M : Integrable (fun x ↦ ‖mgradient I v x‖ ^ 2) dV :=
    ((continuous_norm_mgradient
      (v.contMDiff.of_le (by simp))).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad_int_U : IntegrableOn
      (fun y : F ↦ riemannianJacobian (I := I) b.toBasis ψ y * ‖mgradient I v (ψ y)‖ ^ 2)
      B volume := by
    have hiff := b.toBasis.integrableOn_riemannianVolume_image_iff_of_injOn (I := I) (M := M)
      hdimF isOpen_ball.measurableSet hInj hψ_md (fun x ↦ ‖mgradient I v x‖ ^ 2)
    rw [hU, b.addHaar_eq_volume] at hiff
    simpa only [smul_eq_mul] using hiff.mp hgrad_int_M.integrableOn
  have hfderiv_int : IntegrableOn (fun y : F ↦ ‖fderiv ℝ (v ∘ ψ) y‖ ^ 2) B volume := by
    have hcont : Continuous (fun y : F ↦ ‖fderiv ℝ w y‖ ^ 2) :=
      ((hw_contDiff.continuous_fderiv one_ne_zero).norm).pow 2
    have hsupp : HasCompactSupport (fun y : F ↦ ‖fderiv ℝ w y‖ ^ 2) :=
      (hw_cpt.fderiv ℝ).comp_left (g := fun L : F →L[ℝ] ℝ ↦ ‖L‖ ^ 2) (by simp)
    refine (hcont.integrable_of_hasCompactSupport hsupp).integrableOn.congr_fun
      (fun y hy ↦ ?_) isOpen_ball.measurableSet
    have hev : w =ᶠ[𝓝 y] v ∘ ψ := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [w, B, hz, ↓reduceIte, Function.comp_apply]
    dsimp only; rw [hev.fderiv_eq]
  have hgrad_le : ∫ y : F, ‖fderiv ℝ w y‖ ^ 2 ≤
      (1 + δ) ^ 2 * (1 - δ)⁻¹ * ∫ x, ‖mgradient I v x‖ ^ 2 ∂dV := by
    rw [hfderiv_eq]
    have hstep1 : ∫ y in B, ‖fderiv ℝ (v ∘ ψ) y‖ ^ 2 ≤
        (1 + δ) ^ 2 * (1 - δ)⁻¹ *
          ∫ y in B, riemannianJacobian (I := I) b.toBasis ψ y * ‖mgradient I v (ψ y)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hfderiv_int (hgrad_int_U.const_mul _) isOpen_ball.measurableSet
        fun y hy ↦ ?_
      have h1 := hGrad y hy v ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero (ψ y))
      have h2 : ‖fderiv ℝ (v ∘ ψ) y‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖mgradient I v (ψ y)‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2; rwa [mul_pow] at this
      have h4 : ‖mgradient I v (ψ y)‖ ^ 2 ≤
          (1 - δ)⁻¹ * (riemannianJacobian (I := I) b.toBasis ψ y * ‖mgradient I v (ψ y)‖ ^ 2) := by
        rw [inv_mul_eq_div, le_div_iff₀' (by linarith)]
        exact mul_le_mul_of_nonneg_right (hJac y hy).1 (sq_nonneg _)
      calc ‖fderiv ℝ (v ∘ ψ) y‖ ^ 2
          ≤ (1 + δ) ^ 2 * ‖mgradient I v (ψ y)‖ ^ 2 := h2
        _ ≤ (1 + δ) ^ 2 * ((1 - δ)⁻¹ *
              (riemannianJacobian (I := I) b.toBasis ψ y * ‖mgradient I v (ψ y)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = (1 + δ) ^ 2 * (1 - δ)⁻¹ *
              (riemannianJacobian (I := I) b.toBasis ψ y * ‖mgradient I v (ψ y)‖ ^ 2) := by ring
    have hstep2 : ∫ x in U, ‖mgradient I v x‖ ^ 2 ∂dV ≤ ∫ x, ‖mgradient I v x‖ ^ 2 ∂dV :=
      setIntegral_le_integral hgrad_int_M (.of_forall fun _ ↦ sq_nonneg _)
    calc ∫ y in B, ‖fderiv ℝ (v ∘ ψ) y‖ ^ 2
        ≤ (1 + δ) ^ 2 * (1 - δ)⁻¹ * ∫ x in U, ‖mgradient I v x‖ ^ 2 ∂dV := by
          rwa [← hgrad_pull] at hstep1
      _ ≤ (1 + δ) ^ 2 * (1 - δ)⁻¹ * ∫ x, ‖mgradient I v x‖ ^ 2 ∂dV :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
  have hYpos : 0 < sphereYamabeConstant (finrank ℝ E) := sphereYamabeConstant_pos (by omega)
  have hapos : 0 < conformalCoefficient (finrank ℝ E) := conformalCoefficient_pos hn
  calc sphereYamabeConstant (finrank ℝ E) * (∫ x, |v x| ^ pn ∂dV) ^ (2 / pn)
      ≤ sphereYamabeConstant (finrank ℝ E) *
          ((1 + δ) ^ (2 / pn) * (∫ y : F, |w y| ^ pn) ^ (2 / pn)) :=
        mul_le_mul_of_nonneg_left hLp_rpow_le hYpos.le
    _ = (1 + δ) ^ (2 / pn) *
          (sphereYamabeConstant (finrank ℝ E) * (∫ y : F, |w y| ^ pn) ^ (2 / pn)) := by ring
    _ ≤ (1 + δ) ^ (2 / pn) *
          (conformalCoefficient (finrank ℝ E) * ∫ y : F, ‖fderiv ℝ w y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hEuc (by positivity)
    _ ≤ (1 + δ) ^ (2 / pn) * (conformalCoefficient (finrank ℝ E) *
          ((1 + δ) ^ 2 * (1 - δ)⁻¹ * ∫ x, ‖mgradient I v x‖ ^ 2 ∂dV)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_le hapos.le) (by positivity)
    _ = (1 + δ) ^ (2 / pn) * (1 + δ) ^ 2 * (1 - δ)⁻¹ * conformalCoefficient (finrank ℝ E) *
          ∫ x, ‖mgradient I v x‖ ^ 2 ∂dV := by ring

/-- Pointwise Young inequality `‖a + b‖² ≤ (1 + θ) ‖a‖² + (1 + θ⁻¹) ‖b‖²` for `θ > 0`. -/
private theorem norm_add_sq_le_young {V : Type*} [SeminormedAddCommGroup V]
    {θ : ℝ} (hθ : 0 < θ) (a b : V) :
    ‖a + b‖ ^ 2 ≤ (1 + θ) * ‖a‖ ^ 2 + (1 + θ⁻¹) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hsq : 0 ≤ θ⁻¹ * (θ * ‖a‖ - ‖b‖) ^ 2 := mul_nonneg (inv_nonneg.mpr hθ.le) (sq_nonneg _)
  have hid : (1 + θ) * ‖a‖ ^ 2 + (1 + θ⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 =
      θ⁻¹ * (θ * ‖a‖ - ‖b‖) ^ 2 := by field_simp [hθ.ne']; ring
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- `L^{p/2}` triangle inequality for a quadratic partition of unity `∑ η_i² = 1`:
`(∫ |u|^p)^(2/p) ≤ ∑_i (∫ |η_i u|^p)^(2/p)` when `p > 2`. -/
private theorem rpow_integral_abs_le_sum_quadratic_pou {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 2 < p) (η : ι → C^∞⟮I, M; ℝ⟯) (hsum : ∀ x, ∑ i : ι, (η i x) ^ 2 = 1)
    (u : C^∞⟮I, M; ℝ⟯) :
    (∫ x, |u x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
      ∑ i : ι, (∫ x, |(η i x * u x)| ^ p ∂riemannianVolume I M) ^ (2 / p) := by
  set dV := riemannianVolume I M; set q : ℝ := p / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hqge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
  have heLp_sq (f : C^∞⟮I, M; ℝ⟯) :
      eLpNorm (fun x ↦ (f x) ^ 2) (ENNReal.ofReal q) dV =
        ENNReal.ofReal ((∫ x, |f x| ^ p ∂dV) ^ (2 / p)) := by
    have hmem : MemLp (fun x ↦ (f x) ^ 2) (ENNReal.ofReal q) dV :=
      ((map_continuous f).pow 2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
    congr 1; rw [show q⁻¹ = 2 / p by dsimp only [q]; field_simp]; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |f x| 2,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1; dsimp only [q]; push_cast; ring
  have hfun_eq : (fun x ↦ (u x) ^ 2) = ∑ i : ι, fun x ↦ (η i x * u x) ^ 2 := by
    ext x; simp only [Finset.sum_apply, mul_pow, ← Finset.sum_mul, hsum x, one_mul]
  have htri : eLpNorm (fun x ↦ (u x) ^ 2) (ENNReal.ofReal q) dV ≤
      ∑ i : ι, eLpNorm (fun x ↦ (η i x * u x) ^ 2) (ENNReal.ofReal q) dV := by
    rw [hfun_eq]; exact eLpNorm_sum_le hqge1
  rw [heLp_sq u] at htri
  have hrhs : ∑ i : ι, eLpNorm (fun x ↦ (η i x * u x) ^ 2) (ENNReal.ofReal q) dV =
      ENNReal.ofReal (∑ i : ι, (∫ x, |η i x * u x| ^ p ∂dV) ^ (2 / p)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _]
    exact Finset.sum_congr rfl fun i _ ↦ heLp_sq (η i * u)
  rw [hrhs] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)).mp htri

/-- **Aubin's `(1 + ε)`-Sobolev inequality for smooth functions.**
On any compact smooth boundaryless Riemannian manifold `(M, g)` of dimension `n > 2`, for every
`ε > 0` there exists `C ≥ 0` such that for all `u ∈ C^∞(M)`,
`Y(Sⁿ) (∫ |u|^{pₙ} dV)^{2/pₙ} ≤ (1 + ε) aₙ ∫ ‖∇u‖² dV + C ∫ u² dV`. -/
theorem exists_aubin_sobolev_smooth (hn : 2 < finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮I, M; ℝ⟯,
      sphereYamabeConstant (finrank ℝ E) *
          (∫ x, |u x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
            (2 / criticalExponent (finrank ℝ E)) ≤
        (1 + ε) * conformalCoefficient (finrank ℝ E) *
            ∫ x, ‖mgradient I u x‖ ^ 2 ∂riemannianVolume I M +
          C * ∫ x, (u x) ^ 2 ∂riemannianVolume I M := by
  let n := finrank ℝ E; let pn := criticalExponent n; let dV := riemannianVolume I M
  by_cases hM : IsEmpty M
  · refine ⟨0, le_rfl, fun u ↦ ?_⟩
    have h0 : (0 : ℝ) ^ (2 / criticalExponent (finrank ℝ E)) = 0 :=
      Real.zero_rpow (div_pos two_pos (criticalExponent_pos hn)).ne'
    simp only [integral_of_isEmpty, h0, mul_zero, add_zero, le_rfl]
  have : Nonempty M := not_isEmpty_iff.mp hM
  have hpn_gt2 : 2 < pn := two_lt_criticalExponent hn
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (2 / pn) * (1 + t) ^ 2 * (1 - t)⁻¹ * (1 + t)
  have hg_cont : ContinuousAt g 0 :=
    ((((continuousAt_const.add continuousAt_id).rpow continuousAt_const
        (Or.inl (by norm_num))).mul ((continuousAt_const.add continuousAt_id).pow 2)).mul
      ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num))).mul
      (continuousAt_const.add continuousAt_id)
  have hg0 : g 0 = 1 := by simp [g]
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg_cont.preimage_mem_nhds (Iio_mem_nhds (by linarith : g 0 < 1 + ε)))
  let δ : ℝ := min (1 / 4) (r₀ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hr₀)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hgδ : g δ ≤ 1 + ε := (hr₀_sub δ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact (min_le_right _ _).trans_lt (half_lt_self hr₀))).le
  choose U y₀ r A hUopen hpU hr hAB hU hInj hSmooth hJac hGrad using
    fun p : M ↦ exists_orthonormalChart_distortion (I := I) p hδ0 hδ1
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun p _ ↦ (hUopen p).mem_nhds (hpU p)
  have ht_ne : t.Nonempty := by
    obtain ⟨p₀⟩ := ‹Nonempty M›
    have hmem : p₀ ∈ ⋃ p ∈ t, U p := ht (mem_univ p₀)
    rw [mem_iUnion₂] at hmem; obtain ⟨p, hp, _⟩ := hmem; exact ⟨p, hp⟩
  have : Nonempty t := ht_ne.to_subtype
  have hcov_sub : (univ : Set M) ⊆ ⋃ i : t, U i.1 := fun x hx ↦ by
    have h1 := ht hx; rw [mem_iUnion₂] at h1; obtain ⟨p, hp, hxp⟩ := h1
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨η, -, hηsupp, hηsum⟩ := exists_quadratic_smoothPartitionOfUnity (I := I)
    (fun i : t ↦ U i.1) (fun i ↦ hUopen i.1) hcov_sub
  have hsum_grad_cont : Continuous (fun x : M ↦ ∑ i : t, ‖mgradient I (η i) x‖ ^ 2) :=
    continuous_finset_sum_real Finset.univ fun i _ ↦
      (continuous_norm_mgradient ((η i).contMDiff.of_le (by simp))).pow 2
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hsum_grad_cont.continuousOn
  let B : ℝ := max B₀ 0
  have hB_le (x : M) : ∑ i : t, ‖mgradient I (η i) x‖ ^ 2 ≤ B := by
    have h1 := hB₀ x (mem_univ x)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  let K : ℝ := (1 + δ) ^ (2 / pn) * (1 + δ) ^ 2 * (1 - δ)⁻¹
  have hK_nn : 0 ≤ K := by positivity
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hapos : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have hYpos : 0 < sphereYamabeConstant n := sphereYamabeConstant_pos (by omega)
  let C : ℝ := K * conformalCoefficient n * (1 + δ⁻¹) * B
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  have hstep1 : sphereYamabeConstant n * (∫ x, |u x| ^ pn ∂dV) ^ (2 / pn) ≤
      ∑ i : t, sphereYamabeConstant n * (∫ x, |η i x * u x| ^ pn ∂dV) ^ (2 / pn) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rpow_integral_abs_le_sum_quadratic_pou hpn_gt2 η hηsum u)
      hYpos.le
  have hstep2 (i : t) :
      sphereYamabeConstant n * (∫ x, |η i x * u x| ^ pn ∂dV) ^ (2 / pn) ≤
        K * conformalCoefficient n * ∫ x, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ∂dV :=
    chart_sobolev_bound hn hδ0 hδ1 (hAB i.1) (hU i.1) (hInj i.1) (hSmooth i.1)
      (hJac i.1) (hGrad i.1) (η i * u)
      ((tsupport_mul_subset_left (f := (η i : M → ℝ)) (g := (u : M → ℝ))).trans (hηsupp i))
  have hgrad_int (i : t) :
      Integrable (fun x ↦ ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2) dV :=
    ((continuous_norm_mgradient
      ((η i * u).contMDiff.of_le (by simp))).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu_grad_int : Integrable (fun x ↦ ‖mgradient I u x‖ ^ 2) dV :=
    ((continuous_norm_mgradient
      (u.contMDiff.of_le (by simp))).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu_sq_int : Integrable (fun x ↦ (u x) ^ 2) dV :=
    ((map_continuous u).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpointwise (x : M) :
      ∑ i : t, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ≤
        (1 + δ) * ‖mgradient I u x‖ ^ 2 + (1 + δ⁻¹) * B * (u x) ^ 2 := by
    have hterm (i : t) :
        ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ≤
          (1 + δ) * (η i x) ^ 2 * ‖mgradient I u x‖ ^ 2 +
            (1 + δ⁻¹) * ‖mgradient I (η i) x‖ ^ 2 * (u x) ^ 2 := by
      have hmul : mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x =
          η i x • mgradient I u x + u x • mgradient I (η i) x :=
        congrFun (mgradient_mul (I := I)
          (((η i).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)) x
      rw [hmul]
      have hy := norm_add_sq_le_young hδ0 (η i x • mgradient I u x) (u x • mgradient I (η i) x)
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy; linarith
    calc ∑ i : t, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2
        ≤ ∑ i : t, ((1 + δ) * (η i x) ^ 2 * ‖mgradient I u x‖ ^ 2 +
            (1 + δ⁻¹) * ‖mgradient I (η i) x‖ ^ 2 * (u x) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (1 + δ) * (∑ i : t, (η i x) ^ 2) * ‖mgradient I u x‖ ^ 2 +
            (1 + δ⁻¹) * (∑ i : t, ‖mgradient I (η i) x‖ ^ 2) * (u x) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> rw [Finset.mul_sum, Finset.sum_mul]
      _ = (1 + δ) * ‖mgradient I u x‖ ^ 2 +
            (1 + δ⁻¹) * (∑ i : t, ‖mgradient I (η i) x‖ ^ 2) * (u x) ^ 2 := by
          rw [hηsum x, mul_one]
      _ ≤ (1 + δ) * ‖mgradient I u x‖ ^ 2 + (1 + δ⁻¹) * B * (u x) ^ 2 := by gcongr; exact hB_le x
  have hsum_int : ∑ i : t, ∫ x, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ∂dV ≤
      (1 + δ) * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV + (1 + δ⁻¹) * B * ∫ x, (u x) ^ 2 ∂dV := by
    rw [← integral_finset_sum_real Finset.univ fun i _ ↦ hgrad_int i]
    calc ∫ x, ∑ i : t, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ∂dV
        ≤ ∫ x, ((1 + δ) * ‖mgradient I u x‖ ^ 2 + (1 + δ⁻¹) * B * (u x) ^ 2) ∂dV :=
          integral_mono (integrable_finset_sum_real Finset.univ fun i _ ↦ hgrad_int i)
            ((hu_grad_int.const_mul _).add (hu_sq_int.const_mul _)) hpointwise
      _ = (1 + δ) * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV + (1 + δ⁻¹) * B * ∫ x, (u x) ^ 2 ∂dV := by
          rw [integral_add (hu_grad_int.const_mul _) (hu_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hKδ : K * (1 + δ) ≤ 1 + ε := hgδ
  have hgrad_nn : 0 ≤ ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV := integral_nonneg fun _ ↦ sq_nonneg _
  calc sphereYamabeConstant n * (∫ x, |u x| ^ pn ∂dV) ^ (2 / pn)
      ≤ ∑ i : t, K * conformalCoefficient n *
          ∫ x, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ∂dV :=
        hstep1.trans (Finset.sum_le_sum fun i _ ↦ hstep2 i)
    _ = K * conformalCoefficient n *
          ∑ i : t, ∫ x, ‖mgradient I (η i * u : C^∞⟮I, M; ℝ⟯) x‖ ^ 2 ∂dV :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ K * conformalCoefficient n *
          ((1 + δ) * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV + (1 + δ⁻¹) * B * ∫ x, (u x) ^ 2 ∂dV) :=
        mul_le_mul_of_nonneg_left hsum_int (mul_nonneg hK_nn hapos.le)
    _ = (K * (1 + δ)) * conformalCoefficient n * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV +
          C * ∫ x, (u x) ^ 2 ∂dV := by dsimp only [C]; ring
    _ ≤ (1 + ε) * conformalCoefficient n * ∫ x, ‖mgradient I u x‖ ^ 2 ∂dV +
          C * ∫ x, (u x) ^ 2 ∂dV := by gcongr

omit [I.Boundaryless] [T2Space M] in
/-- Density extraction: every `u ∈ H¹(M)` is the limit of a sequence of smooth functions. -/
private theorem exists_seq_ofSmooth_tendsto (u : SobolevH1 I M) :
    ∃ s : ℕ → C^∞⟮I, M; ℝ⟯, Tendsto (fun k ↦ SobolevH1.ofSmooth (s k)) atTop (𝓝 u) := by
  have hmem : u ∈ closure (range (SobolevH1.ofSmooth (I := I) (M := M))) := by
    rw [SobolevH1.denseRange_ofSmooth.closure_eq]; exact mem_univ u
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs using hf
  exact ⟨s, by simpa only [hs] using hlim⟩

omit [I.Boundaryless] [T2Space M] in
/-- Fatou extension of a smooth Aubin Sobolev inequality to an `eLpNorm` bound on
`SobolevH1 I M`. -/
private theorem eLpNorm_criticalExponent_toLp_le_of_smooth (hn : 2 < finrank ℝ E)
    {ε C : ℝ}
    (hSmooth : ∀ s : C^∞⟮I, M; ℝ⟯,
      sphereYamabeConstant (finrank ℝ E) *
          (∫ x, |s x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
            (2 / criticalExponent (finrank ℝ E)) ≤
        (1 + ε) * conformalCoefficient (finrank ℝ E) *
            ∫ x, ‖mgradient I s x‖ ^ 2 ∂riemannianVolume I M +
          C * ∫ x, (s x) ^ 2 ∂riemannianVolume I M)
    (u : SobolevH1 I M) :
    eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal (criticalExponent (finrank ℝ E)))
        (riemannianVolume I M) ≤
      ENNReal.ofReal (Real.sqrt
        ((sphereYamabeConstant (finrank ℝ E))⁻¹ *
          ((1 + ε) * conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u u +
            C * ‖SobolevH1.toLp u‖ ^ 2))) := by
  set n := finrank ℝ E; set pn := criticalExponent n; set dV := riemannianVolume I M
  set α := sphereYamabeConstant n
  have hpn : 0 < pn := criticalExponent_pos hn
  have hα : 0 < α := sphereYamabeConstant_pos (by omega)
  obtain ⟨s, hs⟩ := exists_seq_ofSmooth_tendsto u
  have hL2 : Tendsto (fun k ↦ SobolevH1.toLp (SobolevH1.ofSmooth (s k))) atTop
      (𝓝 (SobolevH1.toLp u)) := (SobolevH1.toLp.continuous.tendsto u).comp hs
  obtain ⟨φ, hφ, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hae_s : ∀ᵐ x ∂dV, Tendsto (fun k ↦ s (φ k) x) atTop (𝓝 (SobolevH1.toLp u x)) := by
    have hall : ∀ᵐ x ∂dV, ∀ k, SobolevH1.toLp (SobolevH1.ofSmooth (s (φ k))) x = s (φ k) x :=
      ae_all_iff.2 fun k ↦ SobolevH1.toLp_ofSmooth_ae_eq (s (φ k))
    filter_upwards [hae_sub, hall] with x hx hk using hx.congr hk
  have hfatou : eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal pn) dV ≤
      atTop.liminf (fun k ↦ eLpNorm (s (φ k) : M → ℝ) (ENNReal.ofReal pn) dV) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (map_continuous (s (φ k))).aestronglyMeasurable)
      (SobolevH1.toLp u) (Lp.aestronglyMeasurable _) hae_s
  let E_H1 (w : SobolevH1 I M) : ℝ :=
    α⁻¹ * ((1 + ε) * conformalCoefficient n * SobolevH1.dirichletForm w w +
      C * ‖SobolevH1.toLp w‖ ^ 2)
  have hterm (k : ℕ) : eLpNorm (s (φ k) : M → ℝ) (ENNReal.ofReal pn) dV ≤
      ENNReal.ofReal (Real.sqrt (E_H1 (SobolevH1.ofSmooth (s (φ k))))) := by
    have hmem : MemLp (s (φ k) : M → ℝ) (ENNReal.ofReal pn) dV :=
      (map_continuous (s (φ k))).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hpn).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpn.le]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have hD : SobolevH1.dirichletForm (SobolevH1.ofSmooth (s (φ k)))
        (SobolevH1.ofSmooth (s (φ k))) = ∫ x, ‖mgradient I (s (φ k)) x‖ ^ 2 ∂dV := by
      rw [SobolevH1.dirichletForm_ofSmooth]; simp only [real_inner_self_eq_norm_sq]; rfl
    have hL : ‖SobolevH1.toLp (SobolevH1.ofSmooth (s (φ k)))‖ ^ 2 = ∫ x, (s (φ k) x) ^ 2 ∂dV := by
      rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]; simp only [sq]; rfl
    dsimp only [E_H1]; rw [hD, hL]
    have hnn : 0 ≤ ∫ x, |s (φ k) x| ^ pn ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsq : ((∫ x, ‖s (φ k) x‖ ^ pn ∂dV) ^ pn⁻¹) ^ 2 =
        (∫ x, |s (φ k) x| ^ pn ∂dV) ^ (2 / pn) := by
      simp only [Real.norm_eq_abs]
      rw [← Real.rpow_natCast (_ ^ pn⁻¹) 2, ← Real.rpow_mul hnn,
        show pn⁻¹ * (2 : ℕ) = 2 / pn by push_cast; ring]
    rw [hsq, inv_mul_eq_div, le_div_iff₀' hα]; exact hSmooth (s (φ k))
  have hDlim : Tendsto (fun k ↦ SobolevH1.dirichletForm (SobolevH1.ofSmooth (s (φ k)))
      (SobolevH1.ofSmooth (s (φ k)))) atTop (𝓝 (SobolevH1.dirichletForm u u)) :=
    ((SobolevH1.dirichletForm.continuous₂.comp
      (continuous_id.prodMk continuous_id)).tendsto u).comp (hs.comp hφ.tendsto_atTop)
  have hLlim : Tendsto (fun k ↦ ‖SobolevH1.toLp (SobolevH1.ofSmooth (s (φ k)))‖ ^ 2) atTop
      (𝓝 (‖SobolevH1.toLp u‖ ^ 2)) := ((hL2.comp hφ.tendsto_atTop).norm).pow 2
  have hRHS_lim : Tendsto (fun k ↦ ENNReal.ofReal (Real.sqrt (E_H1
        (SobolevH1.ofSmooth (s (φ k)))))) atTop (𝓝 (ENNReal.ofReal (Real.sqrt (E_H1 u)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp
      (((hDlim.const_mul _).add (hLlim.const_mul _)).const_mul _))
  refine hfatou.trans ?_
  calc atTop.liminf (fun k ↦ eLpNorm (s (φ k) : M → ℝ) (ENNReal.ofReal pn) dV)
      ≤ atTop.liminf (fun k ↦ ENNReal.ofReal (Real.sqrt (E_H1 (SobolevH1.ofSmooth (s (φ k)))))) :=
        liminf_le_liminf (.of_forall hterm)
    _ = ENNReal.ofReal (Real.sqrt (E_H1 u)) := hRHS_lim.liminf_eq

/-- Every `u ∈ H¹(M)` on a compact smooth boundaryless Riemannian manifold of dimension `n > 2`
belongs to `L^{pₙ}(M, dV)` for the critical Sobolev exponent `pₙ = 2n / (n - 2)`. -/
theorem memLp_criticalExponent_of_sobolevH1 (hn : 2 < finrank ℝ E) (u : SobolevH1 I M) :
    MemLp (SobolevH1.toLp u) (ENNReal.ofReal (criticalExponent (finrank ℝ E)))
      (riemannianVolume I M) := by
  obtain ⟨_, _, hSmooth⟩ := exists_aubin_sobolev_smooth (I := I) (M := M) hn zero_lt_one
  exact memLp_iff.mpr
    ((eLpNorm_criticalExponent_toLp_le_of_smooth hn hSmooth u).trans_lt ENNReal.ofReal_lt_top)

/-- Every `u ∈ H¹(M)` on a compact smooth boundaryless Riemannian manifold of dimension `n > 2`
belongs to `L^q(M, dV)` for every `1 ≤ q ≤ pₙ`. -/
theorem memLp_of_le_criticalExponent (hn : 2 < finrank ℝ E) {q : ℝ} (_hq1 : 1 ≤ q)
    (hqp : q ≤ criticalExponent (finrank ℝ E)) (u : SobolevH1 I M) :
    MemLp (SobolevH1.toLp u) (ENNReal.ofReal q) (riemannianVolume I M) :=
  (memLp_criticalExponent_of_sobolevH1 hn u).mono_exponent (ENNReal.ofReal_le_ofReal hqp)

/-- **Aubin's `(1 + ε)`-Sobolev inequality on `H¹(M)`.**
On any compact smooth boundaryless Riemannian manifold `(M, g)` of dimension `n > 2`, for every
`ε > 0` there exists `C ≥ 0` such that for all `u ∈ H¹(M)`,
`Y(Sⁿ) (∫ |toLp u|^{pₙ} dV)^{2/pₙ} ≤ (1 + ε) aₙ D(u, u) + C ∫ (toLp u)² dV`. -/
theorem exists_aubin_sobolev_sobolevH1 (hn : 2 < finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH1 I M,
      sphereYamabeConstant (finrank ℝ E) *
          (∫ x, |SobolevH1.toLp u x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
            (2 / criticalExponent (finrank ℝ E)) ≤
        (1 + ε) * conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u u +
          C * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume I M := by
  obtain ⟨C, hC, hSmooth⟩ := exists_aubin_sobolev_smooth (I := I) (M := M) hn hε
  refine ⟨C, hC, fun u ↦ ?_⟩
  set n := finrank ℝ E; set pn := criticalExponent n; set dV := riemannianVolume I M
  set α := sphereYamabeConstant n
  have hpn : 0 < pn := criticalExponent_pos hn
  have hα : 0 < α := sphereYamabeConstant_pos (by omega)
  have hapos : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have hle := eLpNorm_criticalExponent_toLp_le_of_smooth hn hSmooth u
  have hmem := memLp_criticalExponent_of_sobolevH1 hn u
  rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hpn).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpn.le] at hle
  have hreal : (∫ x, ‖SobolevH1.toLp u x‖ ^ pn ∂dV) ^ pn⁻¹ ≤
      Real.sqrt (α⁻¹ * ((1 + ε) * conformalCoefficient n * SobolevH1.dirichletForm u u +
        C * ‖SobolevH1.toLp u‖ ^ 2)) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hle
  have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ pn ∂dV :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrhs_nn : 0 ≤ α⁻¹ * ((1 + ε) * conformalCoefficient n * SobolevH1.dirichletForm u u +
      C * ‖SobolevH1.toLp u‖ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr hα.le)
      (add_nonneg (mul_nonneg (by positivity) (SobolevH1.dirichletForm_self_nonneg u))
        (mul_nonneg hC (sq_nonneg _)))
  have hsq : ((∫ x, |SobolevH1.toLp u x| ^ pn ∂dV) ^ pn⁻¹) ^ 2 ≤
      α⁻¹ * ((1 + ε) * conformalCoefficient n * SobolevH1.dirichletForm u u +
        C * ‖SobolevH1.toLp u‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _)
      (by simpa only [Real.norm_eq_abs] using hreal) 2
    rwa [Real.sq_sqrt hrhs_nn] at h1
  have hpow : ((∫ x, |SobolevH1.toLp u x| ^ pn ∂dV) ^ pn⁻¹) ^ 2 =
      (∫ x, |SobolevH1.toLp u x| ^ pn ∂dV) ^ (2 / pn) := by
    rw [← Real.rpow_natCast (_ ^ pn⁻¹) 2, ← Real.rpow_mul hnn,
      show pn⁻¹ * (2 : ℕ) = 2 / pn by push_cast; ring]
  have hL2 : ‖SobolevH1.toLp u‖ ^ 2 = ∫ x, (SobolevH1.toLp u x) ^ 2 ∂dV := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
  rw [hpow, hL2, inv_mul_eq_div, le_div_iff₀' hα] at hsq
  exact hsq

/-- **Global critical Sobolev bound on `H¹(M)`**: there exists `C > 0` such that every
`v ∈ H¹(M)` belongs to `L^{pₙ}(M, dV)` and satisfies
`(∫ |toLp v|^{pₙ} dV)^{2/pₙ} ≤ C * (∫ (toLp v)² dV + dirichletForm v v)`. -/
theorem exists_critical_sobolev_bound_sobolevH1 (hn : 2 < finrank ℝ E) :
    ∃ C > 0, ∀ v : SobolevH1 I M,
      MemLp (SobolevH1.toLp v) (ENNReal.ofReal (criticalExponent (finrank ℝ E)))
          (riemannianVolume I M) ∧
        (∫ x, |SobolevH1.toLp v x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M) ^
            (2 / criticalExponent (finrank ℝ E)) ≤
          C * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume I M +
            SobolevH1.dirichletForm v v) := by
  obtain ⟨C₀, _, hAubin⟩ := exists_aubin_sobolev_sobolevH1 (I := I) (M := M) hn zero_lt_one
  set n := finrank ℝ E; set α := sphereYamabeConstant n
  have hα : 0 < α := sphereYamabeConstant_pos (by omega)
  have hapos : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  let M₀ : ℝ := max ((1 + 1) * conformalCoefficient n) C₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨α⁻¹ * M₀, by positivity, fun v ↦ ⟨memLp_criticalExponent_of_sobolevH1 hn v, ?_⟩⟩
  have hD_nn := SobolevH1.dirichletForm_self_nonneg v
  have hL_nn : 0 ≤ ∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume I M :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : (1 + 1) * conformalCoefficient n * SobolevH1.dirichletForm v v +
      C₀ * ∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume I M ≤
      M₀ * (∫ x, (SobolevH1.toLp v x) ^ 2 ∂riemannianVolume I M +
        SobolevH1.dirichletForm v v) := by
    rw [mul_add]
    have ha := mul_le_mul_of_nonneg_right (le_max_left ((1 + 1) * conformalCoefficient n) C₀) hD_nn
    have hb := mul_le_mul_of_nonneg_right (le_max_right ((1 + 1) * conformalCoefficient n) C₀) hL_nn
    linarith
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' hα]
  exact (hAubin v).trans h2

/-! ### Section 4: `L^q` Continuity and Subcritical Rellich–Kondrachov Compactness -/

/-- Uniform Lipschitz bound for `toLp : H¹(M) → L^q(M, dV)` for every `1 ≤ q ≤ pₙ`. -/
private theorem exists_eLpNorm_toLp_sub_le_of_le_criticalExponent (hn : 2 < finrank ℝ E)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : SobolevH1 I M,
      (eLpNorm (fun x ↦ SobolevH1.toLp u x - SobolevH1.toLp v x) (ENNReal.ofReal q)
        (riemannianVolume I M)).toReal ≤ K * ‖u - v‖ := by
  set n := finrank ℝ E; set pn := criticalExponent n; set dV := riemannianVolume I M
  have hpn : 0 < pn := criticalExponent_pos hn
  have hqpos : 0 < q := by linarith
  obtain ⟨C, hC, hSob⟩ := exists_critical_sobolev_bound_sobolevH1 (I := I) (M := M) hn
  let Vpow : ℝ := ((dV univ) ^ (1 / q - 1 / pn)).toReal
  refine ⟨Real.sqrt C * Vpow, mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg, fun u v ↦ ?_⟩
  have hsub_ae : (fun x ↦ SobolevH1.toLp u x - SobolevH1.toLp v x) =ᵐ[dV]
      SobolevH1.toLp (u - v) := by
    rw [map_sub]; exact (Lp.coeFn_sub (SobolevH1.toLp u) (SobolevH1.toLp v)).symm
  rw [eLpNorm_congr_ae hsub_ae]
  have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := dV)
    (f := (SobolevH1.toLp (u - v) : M → ℝ))
    (ENNReal.ofReal_le_ofReal hqp) (Lp.aestronglyMeasurable _)
  rw [ENNReal.toReal_ofReal hqpos.le, ENNReal.toReal_ofReal hpn.le] at hmono
  have hmem_p : MemLp (SobolevH1.toLp (u - v)) (ENNReal.ofReal pn) dV := (hSob (u - v)).1
  have hfin2 : (dV univ) ^ (1 / q - 1 / pn) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hqpos hqp))
      (measure_ne_top dV univ)
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hmem_p.eLpNorm_ne_top hfin2) hmono
  rw [ENNReal.toReal_mul] at htoReal
  have hp_bound : (eLpNorm (SobolevH1.toLp (u - v)) (ENNReal.ofReal pn) dV).toReal ≤
      Real.sqrt C * ‖u - v‖ := by
    rw [hmem_p.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hpn).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpn.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ← Real.sqrt_sq (norm_nonneg (u - v)), ← Real.sqrt_mul hC.le]
    refine Real.le_sqrt_of_sq_le ?_
    have hnn : 0 ≤ ∫ x, |SobolevH1.toLp (u - v) x| ^ pn ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsq : ((∫ x, ‖SobolevH1.toLp (u - v) x‖ ^ pn ∂dV) ^ pn⁻¹) ^ 2 =
        (∫ x, |SobolevH1.toLp (u - v) x| ^ pn ∂dV) ^ (2 / pn) := by
      simp only [Real.norm_eq_abs]
      rw [← Real.rpow_natCast (_ ^ pn⁻¹) 2, ← Real.rpow_mul hnn,
        show pn⁻¹ * (2 : ℕ) = 2 / pn by push_cast; ring]
    have hL2 : ∫ x, (SobolevH1.toLp (u - v) x) ^ 2 ∂dV = ‖SobolevH1.toLp (u - v)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
    have hsob_uv := (hSob (u - v)).2
    rw [hL2, add_comm, ← SobolevH1.norm_sq_eq_dirichletForm_add] at hsob_uv
    rwa [hsq]
  calc (eLpNorm (SobolevH1.toLp (u - v)) (ENNReal.ofReal q) dV).toReal
      ≤ (eLpNorm (SobolevH1.toLp (u - v)) (ENNReal.ofReal pn) dV).toReal * Vpow := htoReal
    _ ≤ (Real.sqrt C * ‖u - v‖) * Vpow :=
        mul_le_mul_of_nonneg_right hp_bound ENNReal.toReal_nonneg
    _ = Real.sqrt C * Vpow * ‖u - v‖ := by ring

/-- **Continuity of the `L^q` seminorm on `H¹(M)`** for every `1 ≤ q ≤ pₙ`. -/
theorem continuous_eLpNorm_of_le_criticalExponent (hn : 2 < finrank ℝ E)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    Continuous (fun u : SobolevH1 I M ↦
      eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) (riemannianVolume I M)) := by
  set dV := riemannianVolume I M
  have hqge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  obtain ⟨K, hK0, hLip⟩ := exists_eLpNorm_toLp_sub_le_of_le_criticalExponent (I := I) (M := M)
    hn hq1 hqp
  have hreal_cont : Continuous (fun u : SobolevH1 I M ↦
      (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV).toReal) := by
    refine Metric.continuous_iff.2 fun u ε hε ↦ ⟨ε / (K + 1), by positivity, fun v hv ↦ ?_⟩
    have htri (a b : SobolevH1 I M) :
        (eLpNorm (SobolevH1.toLp a) (ENNReal.ofReal q) dV).toReal -
          (eLpNorm (SobolevH1.toLp b) (ENNReal.ofReal q) dV).toReal ≤ K * ‖a - b‖ := by
      have h1 : eLpNorm (SobolevH1.toLp a) (ENNReal.ofReal q) dV ≤
          eLpNorm (SobolevH1.toLp b) (ENNReal.ofReal q) dV +
            eLpNorm (fun x ↦ SobolevH1.toLp a x - SobolevH1.toLp b x) (ENNReal.ofReal q) dV := by
        have heq : (SobolevH1.toLp a : M → ℝ) =
            (SobolevH1.toLp b : M → ℝ) + fun x ↦ SobolevH1.toLp a x - SobolevH1.toLp b x := by
          ext x; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hqge1
      have hfin1 := (memLp_of_le_criticalExponent hn hq1 hqp b).eLpNorm_ne_top
      have hfin2 := ((memLp_of_le_criticalExponent hn hq1 hqp a).sub
        (memLp_of_le_criticalExponent hn hq1 hqp b)).eLpNorm_ne_top
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
      rw [ENNReal.toReal_add hfin1 hfin2] at h2
      have hLip' : (eLpNorm ((SobolevH1.toLp a : M → ℝ) - (SobolevH1.toLp b : M → ℝ))
          (ENNReal.ofReal q) dV).toReal ≤ K * ‖a - b‖ := hLip a b
      linarith
    have hdist : |(eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal q) dV).toReal -
        (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV).toReal| ≤ K * ‖v - u‖ := by
      have h1 := htri v u; have h2 := htri u v; rw [norm_sub_rev] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hv
    calc |(eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal q) dV).toReal -
          (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV).toReal|
        ≤ K * ‖v - u‖ := hdist
      _ ≤ (K + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have heq : (fun u : SobolevH1 I M ↦ eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV) =
      fun u ↦ ENNReal.ofReal ((eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV).toReal) :=
    funext fun u ↦ (ENNReal.ofReal_toReal
      (memLp_of_le_criticalExponent hn hq1 hqp u).eLpNorm_ne_top).symm
  rw [heq]; exact ENNReal.continuous_ofReal.comp hreal_cont

/-- **Continuity of `u ↦ ∫ |toLp u|^q dV` on `H¹(M)`** for every `1 ≤ q ≤ pₙ`. -/
theorem continuous_integral_abs_rpow_of_le_criticalExponent (hn : 2 < finrank ℝ E)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ criticalExponent (finrank ℝ E)) :
    Continuous (fun u : SobolevH1 I M ↦
      ∫ x, |SobolevH1.toLp u x| ^ q ∂riemannianVolume I M) := by
  set dV := riemannianVolume I M
  have hqpos : 0 < q := by linarith
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hqpos).ne'
  have hqtop : ENNReal.ofReal q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hreal_cont : Continuous (fun u : SobolevH1 I M ↦
      (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous
      (continuous_eLpNorm_of_le_criticalExponent hn hq1 hqp)
      fun u ↦ (memLp_of_le_criticalExponent hn hq1 hqp u).eLpNorm_ne_top
  have heq : (fun u : SobolevH1 I M ↦ ∫ x, |SobolevH1.toLp u x| ^ q ∂dV) =
      fun u ↦ ((eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal q) dV).toReal) ^ q := by
    ext u
    have hmem := memLp_of_le_criticalExponent hn hq1 hqp u
    have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ q ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [hmem.eLpNorm_eq_integral_rpow_norm hq0 hqtop, ENNReal.toReal_ofReal hqpos.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp only [Real.norm_eq_abs]
    rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hqpos.ne', Real.rpow_one]
  rw [heq]; exact (Real.continuous_rpow_const hqpos.le).comp hreal_cont

/-- **Subcritical Rellich–Kondrachov compactness on closed Riemannian manifolds.**
For `1 ≤ q < pₙ`, every bounded sequence in `H¹(M)` admits a subsequence converging weakly in
`H¹(M)`, strongly in `L²(M)`, strongly in `L^q(M)`, and almost everywhere to `toLp w`. -/
theorem exists_subseq_tendsto_weak_and_Lp_of_bounded (hn : 2 < finrank ℝ E)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : q < criticalExponent (finrank ℝ E))
    {u : ℕ → SobolevH1 I M} {C : ℝ} (hbdd : ∀ k, ‖u k‖ ≤ C) :
    ∃ (w : SobolevH1 I M) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (SobolevH1 I M) (u (φ j))) atTop
        (𝓝 (toWeakSpace ℝ (SobolevH1 I M) w)) ∧
      Tendsto (fun j ↦ SobolevH1.toLp (u (φ j))) atTop (𝓝 (SobolevH1.toLp w)) ∧
      Tendsto (fun j ↦ ∫ x, |SobolevH1.toLp (u (φ j)) x - SobolevH1.toLp w x| ^ q
        ∂riemannianVolume I M) atTop (𝓝 0) ∧
      ∀ᵐ x ∂riemannianVolume I M,
        Tendsto (fun j ↦ SobolevH1.toLp (u (φ j)) x) atTop (𝓝 (SobolevH1.toLp w x)) := by
  set n := finrank ℝ E; set pn := criticalExponent n; set dV := riemannianVolume I M
  have hpn : 0 < pn := criticalExponent_pos hn
  have hqpos : 0 < q := by linarith
  obtain ⟨w, φ, hφ, hweak, hL2, hae⟩ :=
    SobolevH1.exists_subseq_tendsto_weak_and_toLp_of_bounded hbdd
  refine ⟨w, φ, hφ, hweak, hL2, ?_, hae⟩
  have hL2_zero : Tendsto (fun j ↦ ‖SobolevH1.toLp (u (φ j) - w)‖) atTop (𝓝 0) := by
    simpa only [map_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hL2
  have hsub_int (j : ℕ) :
      ∫ x, |SobolevH1.toLp (u (φ j)) x - SobolevH1.toLp w x| ^ q ∂riemannianVolume I M =
        ∫ x, |SobolevH1.toLp (u (φ j) - w) x| ^ q ∂dV := by
    refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_sub (SobolevH1.toLp (u (φ j))) (SobolevH1.toLp w)).symm] with x hx
    rw [map_sub, ← hx]; rfl
  simp_rw [hsub_int]
  by_cases hq2 : q ≤ 2
  · let Vpow : ℝ := ((dV univ) ^ (1 / q - 1 / 2)).toReal
    have hle (j : ℕ) : ∫ x, |SobolevH1.toLp (u (φ j) - w) x| ^ q ∂dV ≤
        (‖SobolevH1.toLp (u (φ j) - w)‖ * Vpow) ^ q := by
      have hmem := memLp_of_le_criticalExponent hn hq1 hqp.le (u (φ j) - w)
      have hq2' : ENNReal.ofReal q ≤ 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq2
      have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := dV)
        (f := (SobolevH1.toLp (u (φ j) - w) : M → ℝ)) hq2' (Lp.aestronglyMeasurable _)
      rw [ENNReal.toReal_ofReal hqpos.le, ENNReal.toReal_ofNat] at hmono
      have hfin2 : (dV univ) ^ (1 / q - 1 / 2) ≠ (∞ : ℝ≥0∞) :=
        ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hqpos hq2))
          (measure_ne_top dV univ)
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hfin2) hmono
      rw [ENNReal.toReal_mul, ← Lp.norm_def] at htoReal
      have hnn : 0 ≤ ∫ x, |SobolevH1.toLp (u (φ j) - w) x| ^ q ∂dV :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have heq : ∫ x, |SobolevH1.toLp (u (φ j) - w) x| ^ q ∂dV =
          ((eLpNorm (SobolevH1.toLp (u (φ j) - w)) (ENNReal.ofReal q) dV).toReal) ^ q := by
        rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hqpos).ne'
          ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hqpos.le,
          ENNReal.toReal_ofReal (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
        simp only [Real.norm_eq_abs]
        rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hqpos.ne', Real.rpow_one]
      rw [heq]; exact Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal hqpos.le
    refine squeeze_zero (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hle ?_
    have h0 : Tendsto (fun j ↦ (‖SobolevH1.toLp (u (φ j) - w)‖ * Vpow) ^ q) atTop
        (𝓝 ((0 * Vpow) ^ q)) :=
      ((Real.continuous_rpow_const hqpos.le).tendsto _).comp (hL2_zero.mul_const Vpow)
    simpa only [zero_mul, Real.zero_rpow hqpos.ne'] using h0
  · have hq2 : 2 < q := lt_of_not_ge hq2
    obtain ⟨Csob, hCsob, hSob⟩ := exists_critical_sobolev_bound_sobolevH1 (I := I) (M := M) hn
    let r : ℝ := (pn - 2) / (pn - q); let s : ℝ := (pn - 2) / (q - 2)
    let a : ℝ := 2 * (pn - q) / (pn - 2); let b : ℝ := pn * (q - 2) / (pn - 2)
    have hpn_sub2 : 0 < pn - 2 := by linarith
    have hpn_subq : 0 < pn - q := by linarith
    have hq_sub2 : 0 < q - 2 := by linarith
    have hr1 : 1 < r := by dsimp only [r]; rw [one_lt_div hpn_subq]; linarith
    have hs1 : 1 < s := by dsimp only [s]; rw [one_lt_div hq_sub2]; linarith
    have hconj : r.HolderConjugate s := Real.holderConjugate_iff.mpr ⟨hr1, by
      dsimp only [r, s]; field_simp [hpn_sub2.ne', hpn_subq.ne', hq_sub2.ne']; ring⟩
    have hab : a + b = q := by dsimp only [a, b]; field_simp [hpn_sub2.ne']; ring
    have har : a * r = 2 := by dsimp only [a, r]; field_simp [hpn_sub2.ne', hpn_subq.ne']
    have hbs : b * s = pn := by dsimp only [b, s]; field_simp [hpn_sub2.ne', hq_sub2.ne']
    let M_p : ℝ := (Csob * (C + ‖w‖) ^ 2) ^ (pn / 2)
    have hbound (j : ℕ) : ∫ x, |SobolevH1.toLp (u (φ j) - w) x| ^ q ∂dV ≤
        (‖SobolevH1.toLp (u (φ j) - w)‖ ^ 2) ^ (1 / r) * M_p ^ (1 / s) := by
      let f : M → ℝ := fun x ↦ SobolevH1.toLp (u (φ j) - w) x
      have hfm : AEStronglyMeasurable f dV := Lp.aestronglyMeasurable _
      have hmemp : MemLp f (ENNReal.ofReal pn) dV := (hSob (u (φ j) - w)).1
      have hfm_abs : AEMeasurable (fun x ↦ |f x|) dV :=
        (continuous_abs.comp_aestronglyMeasurable hfm).aemeasurable
      have hfa_mem : MemLp (fun x ↦ |f x| ^ a) (ENNReal.ofReal r) dV := by
        rw [← integrable_norm_rpow_iff (hfm_abs.pow_const a).aestronglyMeasurable
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by linarith)]
        have hi2 : Integrable (fun x ↦ |f x| ^ (2 : ℝ)) dV := by
          simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using
            (Lp.memLp (SobolevH1.toLp (u (φ j) - w))).integrable_norm_rpow
              (by norm_num) (by norm_num)
        exact hi2.congr (.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), har])
      have hfb_mem : MemLp (fun x ↦ |f x| ^ b) (ENNReal.ofReal s) dV := by
        rw [← integrable_norm_rpow_iff (hfm_abs.pow_const b).aestronglyMeasurable
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by linarith)]
        have hip : Integrable (fun x ↦ |f x| ^ pn) dV := by
          simpa only [ENNReal.toReal_ofReal hpn.le, Real.norm_eq_abs] using
            hmemp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpn).ne' ENNReal.ofReal_ne_top
        exact hip.congr (.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), hbs])
      have hsplit : (fun x ↦ |f x| ^ q) = fun x ↦ |f x| ^ a * |f x| ^ b :=
        funext fun x ↦ by rw [← Real.rpow_add' (abs_nonneg _) (by linarith), hab]
      change ∫ x, |f x| ^ q ∂dV ≤ _; rw [hsplit]
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hfa_mem hfb_mem
      have hint_a : ∫ x, (|f x| ^ a) ^ r ∂dV = ‖SobolevH1.toLp (u (φ j) - w)‖ ^ 2 := by
        have h1 : (fun x ↦ (|f x| ^ a) ^ r) = fun x ↦ (f x) ^ 2 :=
          funext fun x ↦ by rw [← Real.rpow_mul (abs_nonneg _), har, Real.rpow_two, sq_abs]
        rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
      have hint_b : ∫ x, (|f x| ^ b) ^ s ∂dV ≤ M_p := by
        have h1 : (fun x ↦ (|f x| ^ b) ^ s) = fun x ↦ |f x| ^ pn :=
          funext fun x ↦ by rw [← Real.rpow_mul (abs_nonneg _), hbs]
        rw [h1]
        have hL2_j : ∫ x, (f x) ^ 2 ∂dV = ‖SobolevH1.toLp (u (φ j) - w)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
        have hnorm_j : ‖u (φ j) - w‖ ≤ C + ‖w‖ :=
          (norm_sub_le _ _).trans (add_le_add (hbdd (φ j)) le_rfl)
        have hsob_le : (∫ x, |f x| ^ pn ∂dV) ^ (2 / pn) ≤ Csob * (C + ‖w‖) ^ 2 := by
          calc (∫ x, |f x| ^ pn ∂dV) ^ (2 / pn)
              ≤ Csob * (∫ x, (f x) ^ 2 ∂dV +
                  SobolevH1.dirichletForm (u (φ j) - w) (u (φ j) - w)) := (hSob (u (φ j) - w)).2
            _ = Csob * ‖u (φ j) - w‖ ^ 2 := by
                rw [hL2_j, add_comm, ← SobolevH1.norm_sq_eq_dirichletForm_add]
            _ ≤ Csob * (C + ‖w‖) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_j 2) hCsob.le
        have hnn_p : 0 ≤ ∫ x, |f x| ^ pn ∂dV :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        calc ∫ x, |f x| ^ pn ∂dV
            = ((∫ x, |f x| ^ pn ∂dV) ^ (2 / pn)) ^ (pn / 2) := by
              rw [← Real.rpow_mul hnn_p, show (2 / pn) * (pn / 2) = 1 by field_simp [hpn.ne'],
                Real.rpow_one]
          _ ≤ (Csob * (C + ‖w‖) ^ 2) ^ (pn / 2) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hnn_p _) hsob_le (by positivity)
      rw [hint_a] at hhold
      exact hhold.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg
          (Real.rpow_nonneg (abs_nonneg _) _) _) hint_b (by positivity))
        (Real.rpow_nonneg (sq_nonneg _) _))
    refine squeeze_zero (fun j ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hbound ?_
    have h0 : Tendsto (fun j ↦ (‖SobolevH1.toLp (u (φ j) - w)‖ ^ 2) ^ (1 / r) * M_p ^ (1 / s))
        atTop (𝓝 (((0 : ℝ) ^ 2) ^ (1 / r) * M_p ^ (1 / s))) :=
      (((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / r)).tendsto _).comp
        (hL2_zero.pow 2)).mul_const _
    simpa only [zero_pow two_ne_zero, Real.zero_rpow (by positivity : (1 / r : ℝ) ≠ 0),
      zero_mul] using h0

end AubinInequality

/-! ### Non-degenerate Witness on the Round 3-Sphere -/

/-- Non-degenerate witness instantiating Aubin's `(1 + ε)`-Sobolev inequality on `S³` with the
constant function `u ≡ 1`. -/
private theorem aubin_sobolev_witness_sphere_three :
    let S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    let u₀ : SobolevH1 (𝓡 3) S3 := SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ))
    0 < ∫ x, |SobolevH1.toLp u₀ x| ^ criticalExponent 3 ∂riemannianVolume (𝓡 3) S3 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH1 (𝓡 3) S3,
        sphereYamabeConstant 3 *
            (∫ x, |SobolevH1.toLp u x| ^ criticalExponent 3 ∂riemannianVolume (𝓡 3) S3) ^
              (2 / criticalExponent 3) ≤
          (1 + 1) * conformalCoefficient 3 * SobolevH1.dirichletForm u u +
            C * ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 3) S3) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hn : 2 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by rw [hdim]; norm_num
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨?_, ?_⟩
  · set S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    set u₀ : SobolevH1 (𝓡 3) S3 := SobolevH1.ofSmooth (ContMDiffMap.const (1 : ℝ))
    have hcongr : ∫ x, |SobolevH1.toLp u₀ x| ^ criticalExponent 3 ∂riemannianVolume (𝓡 3) S3 =
        ∫ _ : S3, (1 : ℝ) ∂riemannianVolume (𝓡 3) S3 := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (ContMDiffMap.const (1 : ℝ))] with x hx
      rw [hx]; change |(1 : ℝ)| ^ criticalExponent 3 = 1; simp
    rw [hcongr, integral_const, smul_eq_mul, mul_one]
    have : Nonempty S3 := nonempty_unitSphere 3 (EuclideanSpace ℝ (Fin 4))
    have hpos : 0 < riemannianTotalVolume (𝓡 3) S3 := riemannianTotalVolume_pos
    have hvol : (riemannianVolume (𝓡 3) S3).real univ = riemannianTotalVolume (𝓡 3) S3 := by
      rw [Measure.real, ← ofReal_riemannianTotalVolume, ENNReal.toReal_ofReal hpos.le]
    rwa [hvol]
  · simpa only [hdim] using
      exists_aubin_sobolev_sobolevH1 (I := 𝓡 3)
        (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hn zero_lt_one

end PaperLib.ConformalGeometry

end
