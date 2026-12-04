module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SphereCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# Pick Invariant Smoothness and Calabi's Differential Inequality

Defines the squared Pick norm `IsHyperbolicAffineSphere.pickNormSq` (`|A|²`), proves basis
independence, `‖A(X, Y)‖ ≤ √(|A|²) ‖X‖ ‖Y‖`, vanishing for `n = 1`, `C^∞` smoothness,
and Calabi's differential inequality:
`Δ_g (|A|²) ≥ (2 / n) |A|⁴ - 2 (n + 1) λ |A|²`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set Topology VectorField
open scoped Bundle ContDiff Manifold

namespace TauCeti

section PickNorm

variable {n : ℕ} {M V : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}

/-- Squared Hilbert-Schmidt norm `|A|²` of the Pick tensor of a hyperbolic affine sphere. -/
noncomputable def IsHyperbolicAffineSphere.pickNormSq
    (hS : IsHyperbolicAffineSphere n f ν lam) (q : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)
  ∑ i, ∑ j, ‖hS.pickTensor q (b i) (b j)‖ ^ 2

theorem IsHyperbolicAffineSphere.pickNormSq_nonneg
    (hS : IsHyperbolicAffineSphere n f ν lam) (q : M) :
    0 ≤ hS.pickNormSq q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma finrank_tangentSpace_eq (q : M) :
    Module.finrank ℝ (TangentSpace (𝓡 n) q) = n := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
  exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)

private noncomputable def orthonormalBasisOfOrthonormal {q : M}
    {v : Fin n → TangentSpace (𝓡 n) q} (hv : Orthonormal ℝ v) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) q) := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) q) := by
    rw [Fintype.card_fin, finrank_tangentSpace_eq]
  have hlin : LinearIndependent ℝ v := hv.linearIndependent
  let bas := basisOfLinearIndependentOfCardEqFinrank' v hlin hcard
  have hbas : Orthonormal ℝ bas := by
    simpa only [bas, coe_basisOfLinearIndependentOfCardEqFinrank'] using hv
  exact bas.toOrthonormalBasis hbas

omit [IsManifold (𝓡 n) ∞ M] in
private lemma orthonormalBasisOfOrthonormal_apply {q : M}
    {v : Fin n → TangentSpace (𝓡 n) q} (hv : Orthonormal ℝ v) (i : Fin n) :
    orthonormalBasisOfOrthonormal hv i = v i := by
  simp only [orthonormalBasisOfOrthonormal, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

omit [IsManifold (𝓡 n) ∞ M] in
private lemma sum_inner_sq_eq_norm_sq {ι : Type*} [Fintype ι] {q : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) q)) (v : TangentSpace (𝓡 n) q) :
    ∑ k, inner ℝ v (b k) ^ 2 = ‖v‖ ^ 2 := by
  simpa only [sq, real_inner_comm (b _), real_inner_self_eq_norm_sq] using
    b.sum_inner_mul_inner v v

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mdifferentiableAt_fun_sum {ι : Type*} (s : Finset ι) {g : ι → M → ℝ} {q : M}
    (hg : ∀ i ∈ s, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (g i) q) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun r ↦ ∑ i ∈ s, g i r) q := by
  simpa only [Finset.sum_fn] using MDifferentiableAt.sum (t := s) hg

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mvfderiv_fun_sum₃ {ι : Type*} [Fintype ι] {F : ι → ι → ι → M → ℝ}
    {q : M} (hF : ∀ i j k, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (F i j k) q)
    (v : TangentSpace (𝓡 n) q) :
    mvfderiv (𝓡 n) (fun r ↦ ∑ i, ∑ j, ∑ k, F i j k r) q v =
      ∑ i, ∑ j, ∑ k, mvfderiv (𝓡 n) (F i j k) q v := by
  rw [mvfderiv_fun_sum (I := 𝓡 n) (fun i _ ↦
    mdifferentiableAt_fun_sum Finset.univ fun j _ ↦
      mdifferentiableAt_fun_sum Finset.univ fun k _ ↦ hF i j k),
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_fun_sum (I := 𝓡 n) (fun j _ ↦
    mdifferentiableAt_fun_sum Finset.univ fun k _ ↦ hF i j k),
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mvfderiv_fun_sum (I := 𝓡 n) (fun k _ ↦ hF i j k), FunLike.coe_sum, Finset.sum_apply]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mdifferentiableAt_fun_add {g₁ g₂ : M → ℝ} {q : M}
    (h₁ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g₁ q)
    (h₂ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g₂ q) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun r ↦ g₁ r + g₂ r) q :=
  h₁.add h₂

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mdifferentiableAt_fun_sub {g₁ g₂ : M → ℝ} {q : M}
    (h₁ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g₁ q)
    (h₂ : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g₂ q) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun r ↦ g₁ r - g₂ r) q :=
  h₁.sub h₂

section WithMetricReg

variable [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

/-- Basis-independent formula for `|A|²` as a triple sum of cubic-form components. -/
theorem IsHyperbolicAffineSphere.pickNormSq_eq_sum_inner_orthonormalBasis
    (hS : IsHyperbolicAffineSphere n f ν lam) {ι : Type*} [Fintype ι] (q : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) q)) :
    hS.pickNormSq q = ∑ i, ∑ j, ∑ k, inner ℝ (hS.pickTensor q (b i) (b j)) (b k) ^ 2 := by
  let b0 := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)
  have hstep1 : ∀ i, ∑ j, ‖hS.pickTensor q (b0 i) (b0 j)‖ ^ 2 =
      ∑ j, ∑ k, inner ℝ (hS.pickTensor q (b0 i) (b0 j)) (b k) ^ 2 := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ (sum_inner_sq_eq_norm_sq b _).symm
  have hstep2 : ∀ i, ∑ j, ∑ k, inner ℝ (hS.pickTensor q (b0 i) (b0 j)) (b k) ^ 2 =
      ∑ j', ∑ k, inner ℝ (hS.pickTensor q (b0 i) (b j')) (b k) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc ∑ j, inner ℝ (hS.pickTensor q (b0 i) (b0 j)) (b k) ^ 2
        = ∑ j, inner ℝ (hS.pickTensor q (b0 i) (b k)) (b0 j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hS.inner_pickTensor_symm q (b0 i) (b0 j) (b k), real_inner_comm]
      _ = ‖hS.pickTensor q (b0 i) (b k)‖ ^ 2 := sum_inner_sq_eq_norm_sq b0 _
      _ = ∑ j', inner ℝ (hS.pickTensor q (b0 i) (b k)) (b j') ^ 2 :=
          (sum_inner_sq_eq_norm_sq b _).symm
      _ = ∑ j', inner ℝ (hS.pickTensor q (b0 i) (b j')) (b k) ^ 2 :=
          Finset.sum_congr rfl fun j' _ ↦ by
            rw [real_inner_comm, ← hS.inner_pickTensor_symm q (b0 i) (b j') (b k)]
  have hstep3 : ∑ i, ∑ j', ∑ k, inner ℝ (hS.pickTensor q (b0 i) (b j')) (b k) ^ 2 =
      ∑ i', ∑ j', ∑ k, inner ℝ (hS.pickTensor q (b i') (b j')) (b k) ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc ∑ i, inner ℝ (hS.pickTensor q (b0 i) (b j')) (b k) ^ 2
        = ∑ i, inner ℝ (hS.pickTensor q (b j') (b k)) (b0 i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hS.pickTensor_comm q (b0 i) (b j'),
              hS.inner_pickTensor_symm q (b j') (b0 i) (b k), real_inner_comm]
      _ = ‖hS.pickTensor q (b j') (b k)‖ ^ 2 := sum_inner_sq_eq_norm_sq b0 _
      _ = ∑ i', inner ℝ (hS.pickTensor q (b j') (b k)) (b i') ^ 2 :=
          (sum_inner_sq_eq_norm_sq b _).symm
      _ = ∑ i', inner ℝ (hS.pickTensor q (b i') (b j')) (b k) ^ 2 :=
          Finset.sum_congr rfl fun i' _ ↦ by
            rw [real_inner_comm, ← hS.inner_pickTensor_symm q (b j') (b i') (b k),
              hS.pickTensor_comm q (b j') (b i')]
  calc hS.pickNormSq q
      = ∑ i, ∑ j, ‖hS.pickTensor q (b0 i) (b0 j)‖ ^ 2 := rfl
    _ = ∑ i, ∑ j, ∑ k, inner ℝ (hS.pickTensor q (b0 i) (b0 j)) (b k) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hstep1 i
    _ = ∑ i, ∑ j', ∑ k, inner ℝ (hS.pickTensor q (b0 i) (b j')) (b k) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hstep2 i
    _ = ∑ i', ∑ j', ∑ k, inner ℝ (hS.pickTensor q (b i') (b j')) (b k) ^ 2 := hstep3

/-- Basis-independent formula for `|A|²` as `∑ i, ∑ j, ‖A(b i, b j)‖²`. -/
theorem IsHyperbolicAffineSphere.pickNormSq_eq_sum_orthonormalBasis
    (hS : IsHyperbolicAffineSphere n f ν lam) {ι : Type*} [Fintype ι] (q : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) q)) :
    hS.pickNormSq q = ∑ i, ∑ j, ‖hS.pickTensor q (b i) (b j)‖ ^ 2 := by
  rw [hS.pickNormSq_eq_sum_inner_orthonormalBasis q b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_inner_sq_eq_norm_sq b _

/-- Operator norm bound for the Pick tensor: `‖A_p(X, Y)‖ ≤ √(|A_p|²) ‖X‖ ‖Y‖`. -/
theorem IsHyperbolicAffineSphere.norm_pickTensor_le
    (hS : IsHyperbolicAffineSphere n f ν lam) (p : M) (X Y : TangentSpace (𝓡 n) p) :
    ‖hS.pickTensor p X Y‖ ≤ Real.sqrt (hS.pickNormSq p) * ‖X‖ * ‖Y‖ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  have hX : X = ∑ i, inner ℝ (b i) X • b i := (b.sum_repr' X).symm
  have hY : Y = ∑ j, inner ℝ (b j) Y • b j := (b.sum_repr' Y).symm
  have hA : hS.pickTensor p X Y =
      ∑ i, ∑ j, (inner ℝ (b i) X * inner ℝ (b j) Y) • hS.pickTensor p (b i) (b j) := by
    conv_lhs => rw [hX, hY]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hnorm1 : ‖hS.pickTensor p X Y‖ ≤
      ∑ i, |inner ℝ (b i) X| *
        ∑ j, |inner ℝ (b j) Y| * ‖hS.pickTensor p (b i) (b j)‖ := by
    rw [hA]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
  have hinner_j : ∀ i,
      ∑ j, |inner ℝ (b j) Y| * ‖hS.pickTensor p (b i) (b j)‖ ≤
        ‖Y‖ * Real.sqrt (∑ j, ‖hS.pickTensor p (b i) (b j)‖ ^ 2) := fun i ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ |inner ℝ (b j) Y|) (fun j ↦ ‖hS.pickTensor p (b i) (b j)‖)
    have hYsq : ∑ j, |inner ℝ (b j) Y| ^ 2 = ‖Y‖ ^ 2 := by
      have hsq : ∀ j, |inner ℝ (b j) Y| ^ 2 = inner ℝ Y (b j) ^ 2 := fun j ↦ by
        rw [sq_abs, real_inner_comm]
      simp_rw [hsq]
      exact sum_inner_sq_eq_norm_sq b Y
    rw [hYsq] at hcs
    have hlhs_nn : 0 ≤ ∑ j, |inner ℝ (b j) Y| * ‖hS.pickTensor p (b i) (b j)‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hrhs_nn : 0 ≤ ‖Y‖ * Real.sqrt (∑ j, ‖hS.pickTensor p (b i) (b j)‖ ^ 2) :=
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine (sq_le_sq₀ hlhs_nn hrhs_nn).mp ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    exact hcs
  let rowNorm (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p))) : ℝ :=
    Real.sqrt (∑ j, ‖hS.pickTensor p (b i) (b j)‖ ^ 2)
  have hnorm2 : ‖hS.pickTensor p X Y‖ ≤ ‖Y‖ * ∑ i, |inner ℝ (b i) X| * rowNorm i := by
    refine hnorm1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |inner ℝ (b i) X| * ∑ j, |inner ℝ (b j) Y| * ‖hS.pickTensor p (b i) (b j)‖
        ≤ |inner ℝ (b i) X| * (‖Y‖ * rowNorm i) :=
          mul_le_mul_of_nonneg_left (hinner_j i) (abs_nonneg _)
      _ = ‖Y‖ * (|inner ℝ (b i) X| * rowNorm i) := by ring
  have houter :
      ∑ i, |inner ℝ (b i) X| * rowNorm i ≤ Real.sqrt (hS.pickNormSq p) * ‖X‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ |inner ℝ (b i) X|) rowNorm
    have hXsq : ∑ i, |inner ℝ (b i) X| ^ 2 = ‖X‖ ^ 2 := by
      have hsq : ∀ i, |inner ℝ (b i) X| ^ 2 = inner ℝ X (b i) ^ 2 := fun i ↦ by
        rw [sq_abs, real_inner_comm]
      simp_rw [hsq]
      exact sum_inner_sq_eq_norm_sq b X
    have hAsq : ∑ i, rowNorm i ^ 2 = hS.pickNormSq p := by
      have hsq : ∀ i, rowNorm i ^ 2 = ∑ j, ‖hS.pickTensor p (b i) (b j)‖ ^ 2 := fun i ↦
        Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      simp_rw [hsq]
      exact (hS.pickNormSq_eq_sum_orthonormalBasis p b).symm
    rw [hXsq, hAsq] at hcs
    have hlhs_nn : 0 ≤ ∑ i, |inner ℝ (b i) X| * rowNorm i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ Real.sqrt (hS.pickNormSq p) * ‖X‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    refine (sq_le_sq₀ hlhs_nn hrhs_nn).mp ?_
    rw [mul_pow, Real.sq_sqrt (hS.pickNormSq_nonneg p), mul_comm]
    exact hcs
  calc ‖hS.pickTensor p X Y‖
      ≤ ‖Y‖ * ∑ i, |inner ℝ (b i) X| * rowNorm i := hnorm2
    _ ≤ ‖Y‖ * (Real.sqrt (hS.pickNormSq p) * ‖X‖) :=
        mul_le_mul_of_nonneg_left houter (norm_nonneg _)
    _ = Real.sqrt (hS.pickNormSq p) * ‖X‖ * ‖Y‖ := by ring

omit [T2Space M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
/-- In dimension `n = 1`, apolarity forces the Pick tensor to vanish identically. -/
theorem IsHyperbolicAffineSphere.pickTensor_eq_zero_of_eq_one
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : n = 1) (p : M)
    (X Y : TangentSpace (𝓡 n) p) :
    hS.pickTensor p X Y = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 n) p) = 1 := by
    rw [finrank_tangentSpace_eq, hn]
  let b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 n) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex (finCongr hfin)
  have htr : inner ℝ (b 0) (hS.pickTensor p X (b 0)) = 0 := by
    have h1 := LinearMap.trace_eq_sum_inner (hS.pickTensor p X).toLinearMap b
    rw [hS.trace_pickTensor p X, Fin.sum_univ_one] at h1
    simpa only [ContinuousLinearMap.coe_coe] using h1.symm
  have hAb0 : hS.pickTensor p X (b 0) = 0 := by
    rw [← b.sum_repr' (hS.pickTensor p X (b 0)), Fin.sum_univ_one, htr, zero_smul]
  rw [← b.sum_repr' Y, Fin.sum_univ_one, map_smul, hAb0, smul_zero]

/-- Given `1 ≤ n`, any orthonormal basis at `p` extends to a global smooth family of vector fields
that is orthonormal on a neighborhood of `p` and has zero Levi-Civita derivative at `p`. -/
private lemma exists_smooth_normal_frame (hn : 1 ≤ n) (p : M)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)) :
    ∃ E : Fin n → Π q : M, TangentSpace (𝓡 n) q,
      (∀ i, CMDiff ∞ (T% (E i))) ∧
      (∀ i, E i p = b i) ∧
      (∀ i, CovariantDerivative.leviCivitaConnection (𝓡 n) M (E i) p = 0) ∧
      (∀ᶠ q in 𝓝 p, Orthonormal ℝ (fun i ↦ E i q)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨r, -, hnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := 𝓡 n) p
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.mp hnorm.image_mem_nhds
  let NF := TauCeti.Manifold.normalOrthonormalFrame (𝓡 n) M p (Metric.ball 0 r) b
  let E : Fin n → Π q : M, TangentSpace (𝓡 n) q := fun i ↦ (ρ : M → ℝ) • NF i
  have hE_sm : ∀ i, CMDiff ∞ (T% (E i)) := fun i ↦
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport
      hnorm.isOpen_image hρ (hnorm.contMDiffOn_normalOrthonormalFrame b i)
  have hE_eq : ∀ i, E i =ᶠ[𝓝 p] NF i := fun i ↦
    ρ.eventuallyEq_one.mono fun q hq ↦ by
      simp only [E, Pi.smul_apply', hq, Pi.one_apply, one_smul]; rfl
  have hEp : ∀ i, E i p = b i := fun i ↦ by
    rw [(hE_eq i).eq_of_nhds]
    exact hnorm.normalOrthonormalFrame_self b i
  have hEnabla :
      ∀ i, CovariantDerivative.leviCivitaConnection (𝓡 n) M (E i) p = 0 := fun i ↦ by
    have hnf_md : MDiffAt (T% (NF i)) p :=
      ((hnorm.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
        hnorm.image_mem_nhds).mdifferentiableAt (by simp)
    rw [(CovariantDerivative.leviCivitaConnection (𝓡 n) M).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq ((hE_sm i p).mdifferentiableAt (by simp)) hnf_md Filter.univ_mem
        (hE_eq i)]
    exact hnorm.leviCivitaConnection_normalOrthonormalFrame_self b i
  have hEorth : ∀ᶠ q in 𝓝 p, Orthonormal ℝ (fun i ↦ E i q) := by
    filter_upwards [ρ.eventuallyEq_one, hnorm.image_mem_nhds] with q hqρ hqimg
    simpa only [E, NF, Pi.smul_apply', hqρ, Pi.one_apply, one_smul] using
      hnorm.orthonormal_normalOrthonormalFrame b hqimg
  exact ⟨E, hE_sm, hEp, hEnabla, hEorth⟩

/-- The squared Pick norm `|A|²` is smooth (`C^∞`) on `M`. -/
theorem IsHyperbolicAffineSphere.contMDiff_pickNormSq
    (hS : IsHyperbolicAffineSphere n f ν lam) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ hS.pickNormSq := by
  by_cases hn0 : n = 0
  · have hzero : hS.pickNormSq = fun _ ↦ (0 : ℝ) := by
      funext q
      have hfin : Module.finrank ℝ (TangentSpace (𝓡 n) q) = 0 := by
        rw [finrank_tangentSpace_eq, hn0]
      let b : OrthonormalBasis (Fin 0) ℝ (TangentSpace (𝓡 n) q) :=
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)).reindex (finCongr hfin)
      rw [hS.pickNormSq_eq_sum_orthonormalBasis q b]
      simp
    rw [hzero]
    exact contMDiff_const
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    intro p
    let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex
        (finCongr (finrank_tangentSpace_eq p))
    obtain ⟨E, hE, -, -, hEorth⟩ := exists_smooth_normal_frame hn p b
    let g : M → ℝ := fun q ↦
      ∑ i, ∑ j, ∑ k, inner ℝ (hS.pickTensor q (E i q) (E j q)) (E k q) ^ 2
    have hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g := by
      refine ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ContMDiff.sum fun k _ ↦ ?_
      have hA : CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (E i q) (E j q))) :=
        hS.contMDiff_pickTensor_apply (hE i) (hE j)
      have hin : ContMDiff (𝓡 n) 𝓘(ℝ) ∞
          (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (E j q)) (E k q)) :=
        ContMDiff.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
          (E := fun x ↦ TangentSpace (𝓡 n) x) hA (hE k)
      exact hin.pow 2
    have heq : hS.pickNormSq =ᶠ[𝓝 p] g := by
      filter_upwards [hEorth] with q hq
      let bq := orthonormalBasisOfOrthonormal hq
      rw [hS.pickNormSq_eq_sum_inner_orthonormalBasis q bq]
      simp only [g, bq, orthonormalBasisOfOrthonormal_apply]
    exact (hg p).congr_of_eventuallyEq heq

/-- Differentiating `q ↦ ⟪A_q(U q, Y q), Z q⟫` at a zero `p` of `U`. -/
private lemma mvfderiv_inner_pickTensor_of_eq_zero
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n)
    {U Y Z : Π q : M, TangentSpace (𝓡 n) q}
    (hU : CMDiff ∞ (T% U)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {p : M} (hUp : U p = 0) (X : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ inner ℝ (hS.pickTensor q (U q) (Y q)) (Z q)) p X =
      inner ℝ (hS.pickTensor p
        (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (Y p)) (Z p) := by
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex
      (finCongr (finrank_tangentSpace_eq p))
  obtain ⟨E, hE, hEp, -, hEorth⟩ := exists_smooth_normal_frame hn p b
  let c (m : Fin n) (q : M) : ℝ := inner ℝ (U q) (E m q)
  let a (m : Fin n) (q : M) : ℝ := inner ℝ (hS.pickTensor q (E m q) (Y q)) (Z q)
  have hc_md : ∀ m, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (c m) p := fun m ↦
    ((hU p).mdifferentiableAt (by simp)).inner_bundle ((hE m p).mdifferentiableAt (by simp))
  have ha_md : ∀ m, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (a m) p := fun m ↦
    (((hS.contMDiff_pickTensor_apply (hE m) hY) p).mdifferentiableAt (by simp)).inner_bundle
      ((hZ p).mdifferentiableAt (by simp))
  have heq : (fun q ↦ inner ℝ (hS.pickTensor q (U q) (Y q)) (Z q)) =ᶠ[𝓝 p]
      fun q ↦ ∑ m, c m q * a m q := by
    filter_upwards [hEorth] with q hq
    let bq := orthonormalBasisOfOrthonormal hq
    have hUq : U q = ∑ m, c m q • E m q := by
      have h1 := (bq.sum_repr' (U q)).symm
      simpa only [bq, orthonormalBasisOfOrthonormal_apply, c, real_inner_comm (E _ q)] using h1
    conv_lhs => rw [hUq]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, sum_inner, real_inner_smul_left, a]
  rw [heq.mvfderiv_eq,
    mvfderiv_fun_sum (I := 𝓡 n) (u := Finset.univ)
      (f := fun m q ↦ c m q * a m q) (fun m _ ↦ (hc_md m).mul (ha_md m)),
    FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ m : Fin n,
      mvfderiv (𝓡 n) (fun q ↦ c m q * a m q) p X =
        inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (b m) *
          inner ℝ (hS.pickTensor p (b m) (Y p)) (Z p) := fun m ↦ by
    rw [mvfderiv_fun_mul (hc_md m) (ha_md m)]
    have hcp : c m p = 0 := by simp [c, hUp]
    have hdc : mvfderiv (𝓡 n) (c m) p X =
        inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (b m) := by
      obtain ⟨V', _, hV'p⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n)) ∞ X
      have hmc :=
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
          V' ((hU p).mdifferentiableAt (by simp)) ((hE m p).mdifferentiableAt (by simp))
      dsimp only at hmc
      rw [hV'p, hUp, hEp, inner_zero_left, add_zero] at hmc
      exact hmc
    simp only [add_apply, smul_apply, smul_eq_mul, hcp, zero_mul, zero_add, hdc, a, hEp]
    ring
  simp_rw [hterm]
  have hrec : ∑ m, inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (b m) •
      b m = CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X := by
    simpa only [real_inner_comm (b _)] using
      b.sum_repr' (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X)
  calc ∑ m, inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (b m) *
          inner ℝ (hS.pickTensor p (b m) (Y p)) (Z p)
      = ∑ m, inner ℝ (hS.pickTensor p
          (inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (b m) • b m)
          (Y p)) (Z p) := Finset.sum_congr rfl fun m _ ↦ by
            simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left]
    _ = inner ℝ (hS.pickTensor p
          (∑ m,
            inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (b m) • b m)
          (Y p)) (Z p) := by
            simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, sum_inner]
    _ = inner ℝ (hS.pickTensor p
          (CovariantDerivative.leviCivitaConnection (𝓡 n) M U p X) (Y p)) (Z p) := by
            rw [hrec]

/-- Pure finite-sum algebraic identity underlying Calabi's `Δ|A|²` estimate. -/
private lemma quartic_pick_identity {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (lam : ℝ)
    (h12 : ∀ a b c, T a b c = T b a c)
    (h23 : ∀ a b c, T a b c = T a c b)
    (htr : ∀ c, ∑ a, T a a c = 0) :
    let normSq : ℝ := ∑ i, ∑ j, ∑ k, T i j k ^ 2
    let B (a b : Fin n) : ℝ := ∑ r, ∑ s, T a r s * T b r s
    let C (i l j k : Fin n) : ℝ := ∑ r, (T i j r * T l r k - T l j r * T i r k)
    let term (l i j k : Fin n) : ℝ :=
      lam * (T l j l * (if i = k then (1 : ℝ) else 0) -
          T l j i * (if l = k then (1 : ℝ) else 0)) -
        (∑ r, ∑ s, T l j r * T i r s * T l s k - ∑ r, ∑ s, T l j r * T l r s * T i s k) -
      (lam * (T i j k - (if i = l then (1 : ℝ) else 0) * T l j k) -
        (∑ r, ∑ s, T i l r * T l r s * T s j k - ∑ r, ∑ s, T l l r * T i r s * T s j k)) -
      (lam * ((if l = j then (1 : ℝ) else 0) * T l i k -
          (if i = j then (1 : ℝ) else 0) * T l l k) -
        (∑ r, ∑ s, T i j r * T l r s * T l s k - ∑ r, ∑ s, T l j r * T i r s * T l s k))
    ∑ l, ∑ i, ∑ j, ∑ k, T i j k * term l i j k =
      -(((n : ℝ) + 1) * lam * normSq) + ∑ a, ∑ b, B a b ^ 2 +
        ∑ i, ∑ l, ∑ j, ∑ k, C i l j k ^ 2 := by
  intro normSq B C term
  have h13 : ∀ a b c, T a b c = T c b a := fun a b c ↦ by rw [h12, h23, h12]
  have hcyc : ∀ a b c, T a b c = T b c a := fun a b c ↦ by rw [h12, h23]
  let SB : ℝ := ∑ a, ∑ b, B a b ^ 2
  let Q : ℝ := ∑ l, ∑ i, ∑ j, ∑ k, ∑ r, ∑ s, T i j k * (T l j r * T i r s * T l s k)
  have hCsq : ∑ i, ∑ l, ∑ j, ∑ k, C i l j k ^ 2 = 2 * SB - 2 * Q := by
    have hexp : ∀ i l j k, C i l j k ^ 2 =
        ∑ r, ∑ s, (T i j r * T l r k * (T i j s * T l s k) +
          T l j r * T i r k * (T l j s * T i s k) -
          T i j r * T l r k * (T l j s * T i s k) -
          T l j r * T i r k * (T i j s * T l s k)) := fun i l j k ↦ by
      simp only [C, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hP1 : ∑ i, ∑ l, ∑ j, ∑ k, ∑ r, ∑ s,
        T i j r * T l r k * (T i j s * T l s k) = SB := by
      have hrew : ∀ r s,
          ∑ i, ∑ l, ∑ j, ∑ k, T i j r * T l r k * (T i j s * T l s k) = B r s ^ 2 :=
        fun r s ↦ by
          have h1 : B r s = ∑ i, ∑ j, T i j r * T i j s :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [h13 r i j, h13 s i j, h12 j i r, h12 j i s]
          have h2 : B r s = ∑ l, ∑ k, T l r k * T l s k :=
            Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [h12 r l k, h12 s l k]
          rw [sq]
          nth_rw 1 [h1]
          nth_rw 1 [h2]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      dsimp only [SB]
      simp_rw [← hrew]
      conv_lhs =>
        arg 2; ext i; arg 2; ext l; arg 2; ext j; rw [Finset.sum_comm]
        arg 2; ext r; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i; arg 2; ext l; rw [Finset.sum_comm]
        arg 2; ext r; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_comm]
        arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    have hP2 : ∑ i, ∑ l, ∑ j, ∑ k, ∑ r, ∑ s,
        T l j r * T i r k * (T l j s * T i s k) = SB := by
      rw [Finset.sum_comm]; exact hP1
    have hQ1 : ∑ i, ∑ l, ∑ j, ∑ k, ∑ r, ∑ s,
        T i j r * T l r k * (T l j s * T i s k) = Q := by
      dsimp only [Q]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        rw [h23 l k s]; ring
    have hQ2 : ∑ i, ∑ l, ∑ j, ∑ k, ∑ r, ∑ s,
        T l j r * T i r k * (T i j s * T l s k) = Q := by
      rw [Finset.sum_comm]; exact hQ1
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hP1, hP2, hQ1, hQ2]
    ring
  have hlam1a : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * (T l j l * (if i = k then (1 : ℝ) else 0)) = 0 := by
    have h1 : ∀ l j, ∑ i, ∑ k, T i j k * (T l j l * (if i = k then (1 : ℝ) else 0)) =
        T l j l * ∑ i, T i i j := fun l j ↦ by
      have hinner : ∀ i, ∑ k, T i j k * (T l j l * (if i = k then (1 : ℝ) else 0)) =
          T l j l * T i i j := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp [h23 i j i]; ring
        · intro k _ hki; simp [hki.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner, ← Finset.mul_sum]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    simp_rw [h1, htr, mul_zero, Finset.sum_const_zero]
  have hlam1b : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * (T l j i * (if l = k then (1 : ℝ) else 0)) = normSq := by
    have h1 : ∀ i j k, ∑ l, T i j k * (T l j i * (if l = k then (1 : ℝ) else 0)) =
        T i j k ^ 2 := fun i j k ↦ by
      rw [Finset.sum_eq_single k]
      · simp [h13 k j i, sq]
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    simp_rw [h1]; rfl
  have hlam2a : ∑ l : Fin n, ∑ i, ∑ j, ∑ k, T i j k * T i j k = (n : ℝ) * normSq := by
    simp only [← sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, normSq]
  have hlam2b : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ((if i = l then (1 : ℝ) else 0) * T l j k) = normSq := by
    have h1 : ∀ i j k, ∑ l, T i j k * ((if i = l then (1 : ℝ) else 0) * T l j k) =
        T i j k ^ 2 := fun i j k ↦ by
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro l _ hli; simp [hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    simp_rw [h1]; rfl
  have hlam3a : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ((if l = j then (1 : ℝ) else 0) * T l i k) = normSq := by
    have h1 : ∀ i j k, ∑ l, T i j k * ((if l = j then (1 : ℝ) else 0) * T l i k) =
        T i j k ^ 2 := fun i j k ↦ by
      rw [Finset.sum_eq_single j]
      · simp [h12 j i k, sq]
      · intro l _ hlj; simp [hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    simp_rw [h1]; rfl
  have hlam3b : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ((if i = j then (1 : ℝ) else 0) * T l l k) = 0 := by
    have h1 : ∀ i j k, ∑ l, T i j k * ((if i = j then (1 : ℝ) else 0) * T l l k) = 0 :=
      fun i j k ↦ by
        simp_rw [← mul_assoc, ← Finset.mul_sum, htr, mul_zero]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    simp_rw [h1, Finset.sum_const_zero]
  have hSB1 : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ∑ r, ∑ s, T l j r * T l r s * T i s k = SB := by
    have hrew : ∀ j s,
        ∑ l, ∑ i, ∑ k, ∑ r, T i j k * (T l j r * T l r s * T i s k) = B j s ^ 2 :=
      fun j s ↦ by
        have h1 : B j s = ∑ i, ∑ k, T i j k * T i s k :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [h12 j i k, h12 s i k]
        have h2 : B j s = ∑ l, ∑ r, T l j r * T l r s :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by
            rw [h12 j l r, hcyc s l r]
        rw [sq]
        nth_rw 1 [h2]
        nth_rw 1 [h1]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext l; arg 2; ext i; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ hrew j s
  have hSB2 : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ∑ r, ∑ s, T i l r * T l r s * T s j k = SB := by
    have hrew : ∀ i s,
        ∑ l, ∑ j, ∑ k, ∑ r, T i j k * (T i l r * T l r s * T s j k) = B i s ^ 2 :=
      fun i s ↦ by
        have h1 : B i s = ∑ j, ∑ k, T i j k * T s j k := rfl
        have h2 : B i s = ∑ l, ∑ r, T i l r * T l r s :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by
            rw [hcyc s l r]
        rw [sq]
        nth_rw 1 [h2]
        nth_rw 1 [h1]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; ext l; arg 2; ext j; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ hrew i s
  have hSB2_tr : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ∑ r, ∑ s, T l l r * T i r s * T s j k = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; arg 2; ext r; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦
        Finset.sum_eq_zero fun s _ ↦ ?_
    have hfac : ∀ l, T i j k * (T l l r * T i r s * T s j k) =
        (T i j k * T i r s * T s j k) * T l l r := fun l ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum, htr, mul_zero]
  have hSB3 : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ∑ r, ∑ s, T i j r * T l r s * T l s k = SB := by
    have hrew : ∀ k r,
        ∑ l, ∑ i, ∑ j, ∑ s, T i j k * (T i j r * T l r s * T l s k) = B k r ^ 2 :=
      fun k r ↦ by
        have h1 : B k r = ∑ i, ∑ j, T i j k * T i j r :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [h13 k i j, h13 r i j, h12 j i k, h12 j i r]
        have h2 : B k r = ∑ l, ∑ s, T l r s * T l s k :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ by
            rw [h13 k l s, h12 s l k, h12 r l s, mul_comm]
        rw [sq]
        nth_rw 1 [h2]
        nth_rw 1 [h1]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; ext l; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => arg 2; ext l; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ hrew k r
  have hQ_eq : ∑ l, ∑ i, ∑ j, ∑ k,
      T i j k * ∑ r, ∑ s, T l j r * T i r s * T l s k = Q := by
    simp_rw [Finset.mul_sum]; rfl
  have hsplit : ∀ l i j k, T i j k * term l i j k =
      lam * (T i j k * (T l j l * (if i = k then (1 : ℝ) else 0))) -
      lam * (T i j k * (T l j i * (if l = k then (1 : ℝ) else 0))) -
      T i j k * ∑ r, ∑ s, T l j r * T i r s * T l s k +
      T i j k * ∑ r, ∑ s, T l j r * T l r s * T i s k -
      lam * (T i j k * T i j k) +
      lam * (T i j k * ((if i = l then (1 : ℝ) else 0) * T l j k)) +
      T i j k * ∑ r, ∑ s, T i l r * T l r s * T s j k -
      T i j k * ∑ r, ∑ s, T l l r * T i r s * T s j k -
      lam * (T i j k * ((if l = j then (1 : ℝ) else 0) * T l i k)) +
      lam * (T i j k * ((if i = j then (1 : ℝ) else 0) * T l l k)) +
      T i j k * ∑ r, ∑ s, T i j r * T l r s * T l s k -
      T i j k * ∑ r, ∑ s, T l j r * T i r s * T l s k := fun l i j k ↦ by
    dsimp only [term]; ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlam1a, hlam1b, hlam2a, hlam2b, hlam3a, hlam3b, hQ_eq, hSB1, hSB2, hSB2_tr, hSB3, hCsq]
  ring

section CalabiHelpers

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)] in
private lemma mvfderiv_mul_mvfderiv_eq {g : M → ℝ}
    {V : Π q : M, TangentSpace (𝓡 n) q} {p : M} {v : TangentSpace (𝓡 n) p}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g) (hV : CMDiff ∞ (T% V)) (hVp : V p = v) :
    mvfderiv (𝓡 n) (fun q ↦ 2 * g q * mvfderiv (𝓡 n) g q (V q)) p v =
      2 * mvfderiv (𝓡 n) g p v ^ 2 +
      2 * (g p * mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) g q (V q)) p v) := by
  have hdg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun q ↦ mvfderiv (𝓡 n) g q (V q)) :=
    (hg.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hV
  have hmd1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g p := (hg p).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q ↦ mvfderiv (𝓡 n) g q (V q)) p :=
    (hdg p).mdifferentiableAt (by simp)
  have h2g : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun q ↦ 2 * g q) p :=
    mdifferentiableAt_const.mul hmd1
  rw [mvfderiv_fun_mul h2g hmd2,
    mvfderiv_fun_mul mdifferentiableAt_const hmd1, mvfderiv_const]
  simp only [add_apply, smul_apply, smul_eq_mul, smul_zero, add_zero, hVp]
  ring

omit [T2Space M] in
private lemma hessian_eq_of_eventuallyEq_sum_sq₃ {ι : Type*} [Fintype ι]
    {g : M → ℝ} {h : ι → ι → ι → M → ℝ} {V : Π q : M, TangentSpace (𝓡 n) q}
    {p : M} {v : TangentSpace (𝓡 n) p} (hg : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 g p)
    (hh : ∀ i j k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (h i j k)) (hV : CMDiff ∞ (T% V))
    (hVp : V p = v)
    (hVnabla : CovariantDerivative.leviCivitaConnection (𝓡 n) M V p = 0)
    (heq : g =ᶠ[𝓝 p] fun q ↦ ∑ i, ∑ j, ∑ k, h i j k q ^ 2) :
    TauCeti.Manifold.hessian (𝓡 n) g p v v =
      2 * ∑ i, ∑ j, ∑ k, mvfderiv (𝓡 n) (h i j k) p v ^ 2 +
      2 * ∑ i, ∑ j, ∑ k, h i j k p *
        mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (V q)) p v := by
  have hdg : (fun q ↦ mvfderiv (𝓡 n) (fun r ↦ ∑ i, ∑ j, ∑ k, h i j k r ^ 2) q (V q)) =
      fun q ↦ ∑ i, ∑ j, ∑ k, 2 * h i j k q * mvfderiv (𝓡 n) (h i j k) q (V q) := by
    funext q
    have hsq_md : ∀ i j k, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun r ↦ h i j k r ^ 2) q :=
      fun i j k ↦ ((hh i j k).pow 2 q).mdifferentiableAt (by simp)
    rw [mvfderiv_fun_sum₃ hsq_md (V q)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have hmd := (hh i j k q).mdifferentiableAt (by simp)
    simp only [pow_two, mvfderiv_fun_mul hmd hmd, add_apply, smul_apply, smul_eq_mul]
    ring
  have hhess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub (I := 𝓡 n) p hg V V
    ((hV p).mdifferentiableAt (by simp))
  rw [hVp, hVnabla, zero_apply, map_zero, sub_zero] at hhess
  have hder_eq : (fun q ↦ mvfderiv (𝓡 n) g q (V q)) =ᶠ[𝓝 p]
      fun q ↦ mvfderiv (𝓡 n) (fun r ↦ ∑ i, ∑ j, ∑ k, h i j k r ^ 2) q (V q) :=
    heq.eventuallyEq_nhds.mono fun q hq ↦ by dsimp only; rw [hq.mvfderiv_eq]
  rw [hhess, hder_eq.mvfderiv_eq, hdg]
  have hprod_md : ∀ i j k, MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun q ↦ 2 * h i j k q * mvfderiv (𝓡 n) (h i j k) q (V q)) p := fun i j k ↦ by
    have hdh := ((hh i j k).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hV
    exact (mdifferentiableAt_const.mul ((hh i j k p).mdifferentiableAt (by simp))).mul
      ((hdh p).mdifferentiableAt (by simp))
  rw [mvfderiv_fun_sum₃ hprod_md v]
  have hstep : ∀ i j k,
      mvfderiv (𝓡 n) (fun q ↦ 2 * h i j k q * mvfderiv (𝓡 n) (h i j k) q (V q)) p v =
        2 * mvfderiv (𝓡 n) (h i j k) p v ^ 2 +
        2 * (h i j k p * mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (V q)) p v) :=
    fun i j k ↦ mvfderiv_mul_mvfderiv_eq (hh i j k) hV hVp
  have h1 : (∑ i, ∑ j, ∑ k,
      mvfderiv (𝓡 n) (fun q ↦ 2 * h i j k q * mvfderiv (𝓡 n) (h i j k) q (V q)) p v) =
      (∑ i, ∑ j, ∑ k, 2 * mvfderiv (𝓡 n) (h i j k) p v ^ 2) +
      (∑ i, ∑ j, ∑ k, 2 * (h i j k p *
        mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (V q)) p v)) := by
    simp only [hstep, Finset.sum_add_distrib]
  rw [h1]
  simp only [Finset.mul_sum]

/-- Helper 1: Hessian of `pickNormSq` along a normal frame at `p`. -/
private lemma hessian_pickNormSq_normal_frame
    (hS : IsHyperbolicAffineSphere n f ν lam) {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)}
    {E : Fin n → Π q : M, TangentSpace (𝓡 n) q}
    (hE : ∀ i, CMDiff ∞ (T% (E i)))
    (hEp : ∀ i, E i p = b i)
    (hEnabla : ∀ i, CovariantDerivative.leviCivitaConnection (𝓡 n) M (E i) p = 0)
    (hEorth : ∀ᶠ q in 𝓝 p, Orthonormal ℝ (fun i ↦ E i q)) (l : Fin n) :
    let h (i j k : Fin n) (q : M) : ℝ :=
      inner ℝ (hS.pickTensor q (E i q) (E j q)) (E k q)
    TauCeti.Manifold.hessian (𝓡 n) hS.pickNormSq p (b l) (b l) =
      2 * ∑ i, ∑ j, ∑ k, mvfderiv (𝓡 n) (h i j k) p (b l) ^ 2 +
      2 * ∑ i, ∑ j, ∑ k, h i j k p *
        mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (E l q)) p (b l) := by
  intro h
  have hh_sm : ∀ i j k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (h i j k) := fun i j k ↦
    ContMDiff.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
      (E := fun x ↦ TangentSpace (𝓡 n) x) (hS.contMDiff_pickTensor_apply (hE i) (hE j)) (hE k)
  have hg_eq : hS.pickNormSq =ᶠ[𝓝 p] fun q ↦ ∑ i, ∑ j, ∑ k, h i j k q ^ 2 := by
    filter_upwards [hEorth] with q hq
    let bq := orthonormalBasisOfOrthonormal hq
    rw [hS.pickNormSq_eq_sum_inner_orthonormalBasis q bq]
    simp only [h, bq, orthonormalBasisOfOrthonormal_apply]
  exact hessian_eq_of_eventuallyEq_sum_sq₃ ((hS.contMDiff_pickNormSq p).of_le (by simp))
    hh_sm (hE l) (hEp l) (hEnabla l) hg_eq

/-- Helper 2: Second covariant derivative of the Pick components at a normal-frame point, after
canceling the skew-symmetric frame rotation terms. -/
private lemma sum_mvfderiv_h_eq_sum_mvfderiv_D
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)}
    {E : Fin n → Π q : M, TangentSpace (𝓡 n) q}
    (hE : ∀ i, CMDiff ∞ (T% (E i)))
    (hEp : ∀ i, E i p = b i)
    (hEnabla : ∀ i, CovariantDerivative.leviCivitaConnection (𝓡 n) M (E i) p = 0)
    (hEorth : ∀ᶠ q in 𝓝 p, Orthonormal ℝ (fun i ↦ E i q)) (l : Fin n) :
    let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
    let h (i j k : Fin n) (q : M) : ℝ :=
      inner ℝ (hS.pickTensor q (E i q) (E j q)) (E k q)
    let D (i j k u : Fin n) (q : M) : ℝ :=
      inner ℝ (nabla (fun r ↦ hS.pickTensor r (E i r) (E j r)) q (E u q) -
        hS.pickTensor q (nabla (E i) q (E u q)) (E j q) -
        hS.pickTensor q (E i q) (nabla (E j) q (E u q))) (E k q)
    ∑ i, ∑ j, ∑ k, h i j k p *
        mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (E l q)) p (b l) =
      ∑ i, ∑ j, ∑ k, h i j k p * mvfderiv (𝓡 n) (D l j k i) p (b l) := by
  intro nabla h D
  have hA_sm : ∀ i j, CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (E i q) (E j q))) :=
    fun i j ↦ hS.contMDiff_pickTensor_apply (hE i) (hE j)
  have hE_nabla_sm : ∀ i u, CMDiff ∞ (T% (fun q ↦ nabla (E i) q (E u q))) :=
    fun i u ↦ nabla.contMDiff_apply (hE u) (hE i)
  have hD_sm : ∀ i j k u, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (D i j k u) := fun i j k u ↦
    ContMDiff.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
      (E := fun x ↦ TangentSpace (𝓡 n) x)
      (((nabla.contMDiff_apply (hE u) (hA_sm i j)).sub_section
        (hS.contMDiff_pickTensor_apply (hE_nabla_sm i u) (hE j))).sub_section
        (hS.contMDiff_pickTensor_apply (hE i) (hE_nabla_sm j u))) (hE k)
  have hdh : ∀ i j k q, mvfderiv (𝓡 n) (h i j k) q (E l q) =
      D i j k l q +
        inner ℝ (hS.pickTensor q (nabla (E i) q (E l q)) (E j q)) (E k q) +
        inner ℝ (hS.pickTensor q (E i q) (nabla (E j) q (E l q))) (E k q) +
        inner ℝ (hS.pickTensor q (E i q) (E j q)) (nabla (E k) q (E l q)) := fun i j k q ↦ by
    have hmc :=
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
        (E l) ((hA_sm i j q).mdifferentiableAt (by simp)) ((hE k q).mdifferentiableAt (by simp))
    dsimp only at hmc
    simp only [h, D, nabla, inner_sub_left] at hmc ⊢
    linarith
  let M_mat (a m : Fin n) : ℝ :=
    inner ℝ (nabla (fun q ↦ nabla (E a) q (E l q)) p (b l)) (b m)
  have hM_skew : ∀ a m, M_mat a m + M_mat m a = 0 := fun a m ↦ by
    have hconst : (fun q ↦ inner ℝ (E a q) (E m q)) =ᶠ[𝓝 p]
        fun _ ↦ if a = m then (1 : ℝ) else 0 :=
      hEorth.mono fun q hq ↦ orthonormal_iff_ite.mp hq a m
    have hd1 :
        (fun q ↦ mvfderiv (𝓡 n) (fun r ↦ inner ℝ (E a r) (E m r)) q (E l q)) =ᶠ[𝓝 p]
          fun _ ↦ (0 : ℝ) :=
      hconst.eventuallyEq_nhds.mono fun q hq ↦ by
        dsimp only; rw [hq.mvfderiv_eq, mvfderiv_const]; rfl
    have hd1_eq : (fun q ↦ mvfderiv (𝓡 n) (fun r ↦ inner ℝ (E a r) (E m r)) q (E l q)) =
        fun q ↦ inner ℝ (nabla (E a) q (E l q)) (E m q) +
          inner ℝ (E a q) (nabla (E m) q (E l q)) := funext fun q ↦
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
        (E l) ((hE a q).mdifferentiableAt (by simp)) ((hE m q).mdifferentiableAt (by simp))
    have h0 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ (nabla (E a) q (E l q)) (E m q) +
          inner ℝ (E a q) (nabla (E m) q (E l q))) p (b l) = 0 := by
      rw [← hd1_eq, hd1.mvfderiv_eq, mvfderiv_const]; rfl
    have hmd1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (nabla (E a) q (E l q)) (E m q)) p :=
      ((hE_nabla_sm a l p).mdifferentiableAt (by simp)).inner_bundle
        ((hE m p).mdifferentiableAt (by simp))
    have hmd2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (E a q) (nabla (E m) q (E l q))) p :=
      ((hE a p).mdifferentiableAt (by simp)).inner_bundle
        ((hE_nabla_sm m l p).mdifferentiableAt (by simp))
    have hmc1 :=
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
        (E l) ((hE_nabla_sm a l p).mdifferentiableAt (by simp))
        ((hE m p).mdifferentiableAt (by simp))
    have hmc2 :=
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
        (E l) ((hE a p).mdifferentiableAt (by simp))
        ((hE_nabla_sm m l p).mdifferentiableAt (by simp))
    dsimp only at hmc1 hmc2
    simp only [nabla, hEp, hEnabla, zero_apply, inner_zero_right, add_zero] at hmc1
    simp only [nabla, hEp, hEnabla, zero_apply, inner_zero_left, zero_add] at hmc2
    rw [mvfderiv_fun_add hmd1 hmd2, add_apply, hmc1, hmc2, real_inner_comm _ (b a)] at h0
    exact h0
  have hterm : ∀ i j k,
      mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (E l q)) p (b l) =
        mvfderiv (𝓡 n) (D l j k i) p (b l) +
        ∑ m, M_mat i m * h m j k p +
        ∑ m, M_mat j m * h i m k p +
        ∑ m, M_mat k m * h i j m p := fun i j k ↦ by
    have hfun : (fun q ↦ mvfderiv (𝓡 n) (h i j k) q (E l q)) =
        fun q ↦ D i j k l q +
          inner ℝ (hS.pickTensor q (nabla (E i) q (E l q)) (E j q)) (E k q) +
          inner ℝ (hS.pickTensor q (E i q) (nabla (E j) q (E l q))) (E k q) +
          inner ℝ (hS.pickTensor q (E i q) (E j q)) (nabla (E k) q (E l q)) :=
      funext (hdh i j k)
    have hmd0 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (D i j k l) p :=
      (hD_sm i j k l p).mdifferentiableAt (by simp)
    have hmd1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (hS.pickTensor q (nabla (E i) q (E l q)) (E j q)) (E k q)) p :=
      ((hS.contMDiff_pickTensor_apply (hE_nabla_sm i l) (hE j) p).mdifferentiableAt
        (by simp)).inner_bundle ((hE k p).mdifferentiableAt (by simp))
    have hmd2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (nabla (E j) q (E l q))) (E k q)) p :=
      ((hS.contMDiff_pickTensor_apply (hE i) (hE_nabla_sm j l) p).mdifferentiableAt
        (by simp)).inner_bundle ((hE k p).mdifferentiableAt (by simp))
    have hmd3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (E j q)) (nabla (E k) q (E l q))) p :=
      ((hA_sm i j p).mdifferentiableAt (by simp)).inner_bundle
        ((hE_nabla_sm k l p).mdifferentiableAt (by simp))
    rw [hfun,
      mvfderiv_fun_add (mdifferentiableAt_fun_add (mdifferentiableAt_fun_add hmd0 hmd1) hmd2) hmd3,
      mvfderiv_fun_add (mdifferentiableAt_fun_add hmd0 hmd1) hmd2,
      mvfderiv_fun_add hmd0 hmd1]
    simp only [add_apply]
    have hDeq : D i j k l = D l j k i := funext fun q ↦ by
      simp only [D, nabla]; rw [hS.codazzi_pickTensor (hE l) (hE i) (hE j) q]
    have ht1 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ (hS.pickTensor q (nabla (E i) q (E l q)) (E j q)) (E k q)) p (b l) =
        ∑ m, M_mat i m * h m j k p := by
      rw [mvfderiv_inner_pickTensor_of_eq_zero hS hn (hE_nabla_sm i l) (hE j) (hE k)
        (by simp [nabla, hEnabla])]
      have hrec := (b.sum_repr' (nabla (fun q ↦ nabla (E i) q (E l q)) p (b l))).symm
      conv_lhs => rw [hrec]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, sum_inner, real_inner_smul_left]
      simp only [h, hEp, M_mat, real_inner_comm (b _)]
    have ht2 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (nabla (E j) q (E l q))) (E k q)) p (b l) =
        ∑ m, M_mat j m * h i m k p := by
      have hcomm : (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (nabla (E j) q (E l q))) (E k q)) =
          fun q ↦ inner ℝ (hS.pickTensor q (nabla (E j) q (E l q)) (E i q)) (E k q) :=
        funext fun q ↦ by rw [hS.pickTensor_comm]
      rw [hcomm, mvfderiv_inner_pickTensor_of_eq_zero hS hn (hE_nabla_sm j l) (hE i) (hE k)
        (by simp [nabla, hEnabla])]
      have hrec := (b.sum_repr' (nabla (fun q ↦ nabla (E j) q (E l q)) p (b l))).symm
      conv_lhs => rw [hrec]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, sum_inner, real_inner_smul_left]
      simp only [h, hEp, M_mat, real_inner_comm (b _), hS.pickTensor_comm p _ (b i)]
    have ht3 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (E j q)) (nabla (E k) q (E l q))) p (b l) =
        ∑ m, M_mat k m * h i j m p := by
      have hsym : (fun q ↦ inner ℝ (hS.pickTensor q (E i q) (E j q)) (nabla (E k) q (E l q))) =
          fun q ↦ inner ℝ (hS.pickTensor q (nabla (E k) q (E l q)) (E i q)) (E j q) :=
        funext fun q ↦ by
          rw [hS.inner_pickTensor_symm, hS.pickTensor_comm q (E i q), real_inner_comm]
      rw [hsym, mvfderiv_inner_pickTensor_of_eq_zero hS hn (hE_nabla_sm k l) (hE i) (hE j)
        (by simp [nabla, hEnabla])]
      have hrec := (b.sum_repr' (nabla (fun q ↦ nabla (E k) q (E l q)) p (b l))).symm
      conv_lhs => rw [hrec]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, sum_inner, real_inner_smul_left]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [h, hEp, M_mat, real_inner_comm (b m)]
      rw [hS.pickTensor_comm p (b m) (b i), hS.inner_pickTensor_symm p (b i) (b m) (b j)]
    rw [hDeq, ht1, ht2, ht3]
  have hskew_cancel : ∀ (F : Fin n → Fin n → ℝ), (∀ a m, F a m = F m a) →
      ∑ a, ∑ m, M_mat a m * F a m = 0 := fun F hF ↦ by
    have h1 : (∑ a, ∑ m, M_mat a m * F a m) + (∑ a, ∑ m, M_mat a m * F a m) = 0 := by
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hF m a, ← add_mul, hM_skew a m, zero_mul]
    linarith
  have hc1 : ∑ i, ∑ j, ∑ k, h i j k p * ∑ m, M_mat i m * h m j k p = 0 := by
    have hrew : ∑ i, ∑ j, ∑ k, h i j k p * ∑ m, M_mat i m * h m j k p =
        ∑ i, ∑ m, M_mat i m * (∑ j, ∑ k, h i j k p * h m j k p) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact hskew_cancel _ fun a m ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hc2 : ∑ i, ∑ j, ∑ k, h i j k p * ∑ m, M_mat j m * h i m k p = 0 := by
    have hrew : ∑ i, ∑ j, ∑ k, h i j k p * ∑ m, M_mat j m * h i m k p =
        ∑ j, ∑ m, M_mat j m * (∑ i, ∑ k, h i j k p * h i m k p) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact hskew_cancel _ fun a m ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hc3 : ∑ i, ∑ j, ∑ k, h i j k p * ∑ m, M_mat k m * h i j m p = 0 := by
    have hrew : ∑ i, ∑ j, ∑ k, h i j k p * ∑ m, M_mat k m * h i j m p =
        ∑ k, ∑ m, M_mat k m * (∑ i, ∑ j, h i j k p * h i j m p) := by
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact hskew_cancel _ fun a m ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  rw [hc1, hc2, hc3, add_zero, add_zero, add_zero]

/-- Helper 3: Vanishing of the trace derivative `∑ l, d(D l j k l)_p(b i) = 0`. -/
private lemma sum_mvfderiv_trace_D_eq_zero
    (hS : IsHyperbolicAffineSphere n f ν lam) {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)}
    {E : Fin n → Π q : M, TangentSpace (𝓡 n) q}
    (hE : ∀ i, CMDiff ∞ (T% (E i)))
    (hEorth : ∀ᶠ q in 𝓝 p, Orthonormal ℝ (fun i ↦ E i q)) (i j k : Fin n) :
    let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
    let D (a b' c u : Fin n) (q : M) : ℝ :=
      inner ℝ (nabla (fun r ↦ hS.pickTensor r (E a r) (E b' r)) q (E u q) -
        hS.pickTensor q (nabla (E a) q (E u q)) (E b' q) -
        hS.pickTensor q (E a q) (nabla (E b') q (E u q))) (E c q)
    ∑ l, mvfderiv (𝓡 n) (D l j k l) p (b i) = 0 := by
  intro nabla D
  have hA_sm : ∀ a b', CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (E a q) (E b' q))) :=
    fun a b' ↦ hS.contMDiff_pickTensor_apply (hE a) (hE b')
  have hE_nabla_sm : ∀ a u, CMDiff ∞ (T% (fun q ↦ nabla (E a) q (E u q))) :=
    fun a u ↦ nabla.contMDiff_apply (hE u) (hE a)
  have hD_sm : ∀ a b' c u, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (D a b' c u) := fun a b' c u ↦
    ContMDiff.inner_bundle (IB := 𝓡 n) (F := EuclideanSpace ℝ (Fin n))
      (E := fun x ↦ TangentSpace (𝓡 n) x)
      (((nabla.contMDiff_apply (hE u) (hA_sm a b')).sub_section
        (hS.contMDiff_pickTensor_apply (hE_nabla_sm a u) (hE b'))).sub_section
        (hS.contMDiff_pickTensor_apply (hE a) (hE_nabla_sm b' u))) (hE c)
  have htr_D_zero : (fun q ↦ ∑ l, D l j k l q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hEorth.eventually_nhds] with q hq_nhds
    have hq : Orthonormal ℝ (fun m ↦ E m q) := hq_nhds.self_of_nhds
    let bq := orthonormalBasisOfOrthonormal hq
    have hsym_D : ∀ l, D l j k l q = D l l k j q := fun l ↦ by
      have h12 : D l j k l q = D j l k l q := by
        have hAeq : (fun r ↦ hS.pickTensor r (E l r) (E j r)) =
            fun r ↦ hS.pickTensor r (E j r) (E l r) :=
          funext fun r ↦ hS.pickTensor_comm r (E l r) (E j r)
        simp only [D, hAeq, hS.pickTensor_comm q (E l q), hS.pickTensor_comm q (E j q)]
        rw [sub_right_comm]
      have h14 : D j l k l q = D l l k j q := by
        simp only [D, nabla]
        rw [hS.codazzi_pickTensor (hE l) (hE j) (hE l) q]
      exact h12.trans h14
    simp_rw [hsym_D]
    have hsum_cov : ∑ l, (nabla (fun r ↦ hS.pickTensor r (E l r) (E l r)) q (E j q) -
        hS.pickTensor q (nabla (E l) q (E j q)) (E l q) -
        hS.pickTensor q (E l q) (nabla (E l) q (E j q))) = 0 := by
      have hsum_A_zero :
          (fun r ↦ ∑ l, hS.pickTensor r (E l r) (E l r)) =ᶠ[𝓝 q] fun _ ↦ 0 :=
        hq_nhds.mono fun r hr ↦ by
          change (∑ l, hS.pickTensor r (E l r) (E l r) : TangentSpace (𝓡 n) r) = 0
          simpa only [orthonormalBasisOfOrthonormal_apply] using
            hS.sum_pickTensor_orthonormalBasis r (orthonormalBasisOfOrthonormal hr)
      have hnabla_sum :
          ∑ l, nabla (fun r ↦ hS.pickTensor r (E l r) (E l r)) q (E j q) = 0 := by
        have hlin : ∑ l, nabla (fun r ↦ hS.pickTensor r (E l r) (E l r)) q (E j q) =
            nabla (fun r ↦ ∑ l, hS.pickTensor r (E l r) (E l r)) q (E j q) := by
          have hadd := TauCeti.Manifold.covariantDerivative_sum
            nabla.isCovariantDerivativeOnUniv (x := q) (Set.mem_univ q) (s := Finset.univ)
            (τ := fun l r ↦ hS.pickTensor r (E l r) (E l r))
            (fun l _ ↦ (hA_sm l l q).mdifferentiableAt (by simp))
          simpa only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_fn] using
            (congrArg (fun L ↦ L (E j q)) hadd).symm
        have hzero_md : MDiffAt (T% (fun r : M ↦ (0 : TangentSpace (𝓡 n) r))) q :=
          (contMDiff_zeroSection ℝ (fun r : M ↦ TangentSpace (𝓡 n) r) (n := ∞)
            q).mdifferentiableAt (by simp)
        have hsum_md : MDiffAt (T% (fun r ↦ ∑ l, hS.pickTensor r (E l r) (E l r))) q := by
          have hsm : CMDiff ∞ (T% (fun r ↦ ∑ l, hS.pickTensor r (E l r) (E l r))) := by
            simpa only [Finset.sum_fn] using ContMDiff.sum_section (s := Finset.univ)
              (fun l _ ↦ hA_sm l l)
          exact (hsm q).mdifferentiableAt (by simp)
        rw [hlin, nabla.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hsum_md hzero_md
          Filter.univ_mem hsum_A_zero]
        exact congrArg (fun L ↦ L (E j q))
          (nabla.isCovariantDerivativeOnUniv.zero (x := q) (Set.mem_univ q))
      have homega_skew : ∀ l m, inner ℝ (nabla (E l) q (E j q)) (E m q) +
          inner ℝ (nabla (E m) q (E j q)) (E l q) = 0 := fun l m ↦ by
        have hconst : (fun r ↦ inner ℝ (E l r) (E m r)) =ᶠ[𝓝 q]
            fun _ ↦ if l = m then (1 : ℝ) else 0 :=
          hq_nhds.mono fun r hr ↦ orthonormal_iff_ite.mp hr l m
        have h0 : mvfderiv (𝓡 n) (fun r ↦ inner ℝ (E l r) (E m r)) q (E j q) = 0 := by
          rw [hconst.mvfderiv_eq, mvfderiv_const]; rfl
        have hmc :=
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
            (E j) ((hE l q).mdifferentiableAt (by simp)) ((hE m q).mdifferentiableAt (by simp))
        dsimp only at hmc
        rw [hmc, real_inner_comm _ (E l q)] at h0
        exact h0
      have hsum_omega : ∑ l, hS.pickTensor q (nabla (E l) q (E j q)) (E l q) = 0 := by
        have hexp : ∑ l, hS.pickTensor q (nabla (E l) q (E j q)) (E l q) =
            ∑ l, ∑ m, inner ℝ (nabla (E l) q (E j q)) (E m q) •
              hS.pickTensor q (E m q) (E l q) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hrec : nabla (E l) q (E j q) =
              ∑ m, inner ℝ (nabla (E l) q (E j q)) (E m q) • E m q := by
            simpa only [bq, orthonormalBasisOfOrthonormal_apply, real_inner_comm (E _ q)] using
              (bq.sum_repr' (nabla (E l) q (E j q))).symm
          conv_lhs => rw [hrec]
          simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply]
        rw [hexp]
        have h2 : (2 : ℝ) • ∑ l, ∑ m, inner ℝ (nabla (E l) q (E j q)) (E m q) •
            hS.pickTensor q (E m q) (E l q) = 0 := by
          rw [two_smul]
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [hS.pickTensor_comm q (E l q) (E m q), ← add_smul, homega_skew l m, zero_smul]
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      have hsum_omega' : ∑ l, hS.pickTensor q (E l q) (nabla (E l) q (E j q)) = 0 :=
        (Finset.sum_congr rfl fun l _ ↦ hS.pickTensor_comm q _ _).trans hsum_omega
      simp only [Finset.sum_sub_distrib, hnabla_sum, hsum_omega, hsum_omega', sub_zero]
    simp only [D, ← sum_inner, hsum_cov, inner_zero_left]
  have h0 : mvfderiv (𝓡 n) (fun q ↦ ∑ l, D l j k l q) p (b i) = 0 := by
    rw [htr_D_zero.mvfderiv_eq, mvfderiv_const]; rfl
  rw [mvfderiv_fun_sum (I := 𝓡 n) (fun l _ ↦ (hD_sm l j k l p).mdifferentiableAt (by simp)),
    FunLike.coe_sum, Finset.sum_apply] at h0
  exact h0

/-- Helper 4: Ricci commutator identity for `D l j k i` at a normal-frame point `p`. -/
private lemma mvfderiv_D_commutator
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) {p : M}
    {b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p)}
    {E : Fin n → Π q : M, TangentSpace (𝓡 n) q}
    (hE : ∀ i, CMDiff ∞ (T% (E i)))
    (hEp : ∀ i, E i p = b i)
    (hEnabla : ∀ i, CovariantDerivative.leviCivitaConnection (𝓡 n) M (E i) p = 0)
    (l i j k : Fin n) :
    let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
    let D (a b' c u : Fin n) (q : M) : ℝ :=
      inner ℝ (nabla (fun r ↦ hS.pickTensor r (E a r) (E b' r)) q (E u q) -
        hS.pickTensor q (nabla (E a) q (E u q)) (E b' q) -
        hS.pickTensor q (E a q) (nabla (E b') q (E u q))) (E c q)
    mvfderiv (𝓡 n) (D l j k i) p (b l) - mvfderiv (𝓡 n) (D l j k l) p (b i) =
      inner ℝ (nabla.curvatureTensor p (b l) (b i) (hS.pickTensor p (b l) (b j))) (b k) -
      inner ℝ (hS.pickTensor p (nabla.curvatureTensor p (b l) (b i) (b l)) (b j)) (b k) -
      inner ℝ (hS.pickTensor p (b l) (nabla.curvatureTensor p (b l) (b i) (b j))) (b k) := by
  intro nabla D
  have hA_sm : ∀ a b', CMDiff ∞ (T% (fun q ↦ hS.pickTensor q (E a q) (E b' q))) :=
    fun a b' ↦ hS.contMDiff_pickTensor_apply (hE a) (hE b')
  have hE_nabla_sm : ∀ a u, CMDiff ∞ (T% (fun q ↦ nabla (E a) q (E u q))) :=
    fun a u ↦ nabla.contMDiff_apply (hE u) (hE a)
  have hbr_zero : mlieBracket (𝓡 n) (E l) (E i) p = 0 := by
    have htf := (CovariantDerivative.torsion_eq_zero_iff nabla).1
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).2
      ((hE l p).mdifferentiableAt (by simp)) ((hE i p).mdifferentiableAt (by simp))
    rw [← htf, hEnabla, hEnabla, zero_apply, zero_apply, sub_self]
  have hdD : ∀ u v : Fin n, mvfderiv (𝓡 n) (D l j k u) p (b v) =
      inner ℝ (nabla (fun q ↦ nabla (fun r ↦ hS.pickTensor r (E l r) (E j r)) q (E u q)) p
          (b v)) (b k) -
      inner ℝ (hS.pickTensor p
          (nabla (fun q ↦ nabla (E l) q (E u q)) p (b v)) (b j)) (b k) -
      inner ℝ (hS.pickTensor p (b l)
          (nabla (fun q ↦ nabla (E j) q (E u q)) p (b v))) (b k) := fun u v ↦ by
    have hfun : D l j k u = fun q ↦
        inner ℝ (nabla (fun r ↦ hS.pickTensor r (E l r) (E j r)) q (E u q)) (E k q) -
        inner ℝ (hS.pickTensor q (nabla (E l) q (E u q)) (E j q)) (E k q) -
        inner ℝ (hS.pickTensor q (E l q) (nabla (E j) q (E u q))) (E k q) :=
      funext fun q ↦ by simp only [D, inner_sub_left]
    have hS1 : CMDiff ∞
        (T% (fun q ↦ nabla (fun r ↦ hS.pickTensor r (E l r) (E j r)) q (E u q))) :=
      nabla.contMDiff_apply (hE u) (hA_sm l j)
    have hm1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ
          (nabla (fun r ↦ hS.pickTensor r (E l r) (E j r)) q (E u q)) (E k q)) p :=
      ((hS1 p).mdifferentiableAt (by simp)).inner_bundle ((hE k p).mdifferentiableAt (by simp))
    have hm2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (hS.pickTensor q (nabla (E l) q (E u q)) (E j q)) (E k q)) p :=
      ((hS.contMDiff_pickTensor_apply (hE_nabla_sm l u) (hE j) p).mdifferentiableAt
        (by simp)).inner_bundle ((hE k p).mdifferentiableAt (by simp))
    have hm3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ)
        (fun q ↦ inner ℝ (hS.pickTensor q (E l q) (nabla (E j) q (E u q))) (E k q)) p :=
      ((hS.contMDiff_pickTensor_apply (hE l) (hE_nabla_sm j u) p).mdifferentiableAt
        (by simp)).inner_bundle ((hE k p).mdifferentiableAt (by simp))
    rw [hfun, mvfderiv_fun_sub (mdifferentiableAt_fun_sub hm1 hm2) hm3, mvfderiv_fun_sub hm1 hm2]
    simp only [sub_apply]
    have ht1 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ
          (nabla (fun r ↦ hS.pickTensor r (E l r) (E j r)) q (E u q)) (E k q)) p (b v) =
        inner ℝ (nabla (fun q ↦ nabla (fun r ↦ hS.pickTensor r (E l r) (E j r)) q (E u q)) p
          (b v)) (b k) := by
      have hmc :=
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq
          (E v) ((hS1 p).mdifferentiableAt (by simp)) ((hE k p).mdifferentiableAt (by simp))
      dsimp only at hmc
      simp only [hEp, hEnabla, zero_apply, inner_zero_right, add_zero] at hmc
      exact hmc
    have ht2 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ (hS.pickTensor q (nabla (E l) q (E u q)) (E j q)) (E k q)) p (b v) =
        inner ℝ (hS.pickTensor p
          (nabla (fun q ↦ nabla (E l) q (E u q)) p (b v)) (b j)) (b k) := by
      simpa only [hEp] using mvfderiv_inner_pickTensor_of_eq_zero hS hn (hE_nabla_sm l u)
        (hE j) (hE k) (by simp [nabla, hEnabla]) (b v)
    have ht3 : mvfderiv (𝓡 n)
        (fun q ↦ inner ℝ (hS.pickTensor q (E l q) (nabla (E j) q (E u q))) (E k q)) p (b v) =
        inner ℝ (hS.pickTensor p (b l)
          (nabla (fun q ↦ nabla (E j) q (E u q)) p (b v))) (b k) := by
      have hsw : (fun q ↦ inner ℝ (hS.pickTensor q (E l q) (nabla (E j) q (E u q))) (E k q)) =
          fun q ↦ inner ℝ (hS.pickTensor q (nabla (E j) q (E u q)) (E l q)) (E k q) :=
        funext fun q ↦ by rw [hS.pickTensor_comm]
      rw [hsw]
      simpa only [hEp, hS.pickTensor_comm p _ (b l)] using
        mvfderiv_inner_pickTensor_of_eq_zero hS hn (hE_nabla_sm j u)
          (hE l) (hE k) (by simp [nabla, hEnabla]) (b v)
    rw [ht1, ht2, ht3]
  have hcurv_eq : ∀ {S : Π q : M, TangentSpace (𝓡 n) q}, CMDiff ∞ (T% S) →
      nabla (fun q ↦ nabla S q (E i q)) p (b l) - nabla (fun q ↦ nabla S q (E l q)) p (b i) =
        nabla.curvatureTensor p (b l) (b i) (S p) := fun {S} hS' ↦ by
    have hc := nabla.curvatureTensor_apply p (hE l) (hE i) hS'
    rw [hEp, hEp] at hc
    rw [hc, CovariantDerivative.curvatureOperator_apply, hEp, hEp, hbr_zero, map_zero, sub_zero]
  rw [hdD i l, hdD l i]
  have h1 := hcurv_eq (hA_sm l j)
  have h2 := hcurv_eq (hE l)
  have h3 := hcurv_eq (hE j)
  simp only [hEp] at h1 h2 h3
  rw [← h1, ← h2, ← h3, inner_sub_left, map_sub, sub_apply, inner_sub_left, map_sub,
    inner_sub_left]
  ring

end CalabiHelpers

/-- **Calabi's differential inequality for the squared Pick norm**:
`Δ_g (|A|²) ≥ (2 / n) |A|⁴ - 2 (n + 1) λ |A|²`. -/
theorem IsHyperbolicAffineSphere.laplaceBeltrami_pickNormSq_ge
    (hS : IsHyperbolicAffineSphere n f ν lam) (hn : 1 ≤ n) (p : M) :
    (2 / (n : ℝ)) * (hS.pickNormSq p) ^ 2 - 2 * ((n : ℝ) + 1) * lam * hS.pickNormSq p ≤
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) hS.pickNormSq p := by
  let nabla := CovariantDerivative.leviCivitaConnection (𝓡 n) M
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex
      (finCongr (finrank_tangentSpace_eq p))
  obtain ⟨E, hE, hEp, hEnabla, hEorth⟩ := exists_smooth_normal_frame hn p b
  let h (i j k : Fin n) (q : M) : ℝ := inner ℝ (hS.pickTensor q (E i q) (E j q)) (E k q)
  let D (a b' c u : Fin n) (q : M) : ℝ :=
    inner ℝ (nabla (fun r ↦ hS.pickTensor r (E a r) (E b' r)) q (E u q) -
      hS.pickTensor q (nabla (E a) q (E u q)) (E b' q) -
      hS.pickTensor q (E a q) (nabla (E b') q (E u q))) (E c q)
  let T (u v w : Fin n) : ℝ := h u v w p
  have hT12 : ∀ u v w, T u v w = T v u w := fun u v w ↦ by
    simp only [T, h, hS.pickTensor_comm]
  have hT23 : ∀ u v w, T u v w = T u w v := fun u v w ↦ by
    dsimp only [T, h]; rw [hS.inner_pickTensor_symm, real_inner_comm]
  have hTtr : ∀ w, ∑ u, T u u w = 0 := fun w ↦ by
    simp only [T, h, hEp, ← sum_inner, hS.sum_pickTensor_orthonormalBasis p b, inner_zero_left]
  have hA_exp : ∀ u v : Fin n,
      hS.pickTensor p (b u) (b v) = ∑ r, T u v r • b r := fun u v ↦ by
    simpa only [T, h, hEp, real_inner_comm (b _)] using
      (b.sum_repr' (hS.pickTensor p (b u) (b v))).symm
  have hAA_in : ∀ u v w z : Fin n,
      inner ℝ (hS.pickTensor p (b u) (hS.pickTensor p (b v) (b w))) (b z) =
        ∑ r, T v w r * T u r z := fun u v w z ↦ by
    rw [hA_exp v w, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, real_inner_smul_left]; simp only [T, h, hEp]
  have hAAA_in : ∀ u v w x z : Fin n,
      inner ℝ (hS.pickTensor p (b u) (hS.pickTensor p (b v) (hS.pickTensor p (b w) (b x))))
        (b z) = ∑ r, ∑ s, T w x r * T v r s * T u s z := fun u v w x z ↦ by
    rw [hA_exp w x, map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_left, hAA_in u v r z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hAA_left : ∀ u v w x z : Fin n,
      inner ℝ (hS.pickTensor p (hS.pickTensor p (b u) (hS.pickTensor p (b v) (b w))) (b x))
        (b z) = ∑ r, ∑ s, T v w r * T u r s * T s x z := fun u v w x z ↦ by
    rw [hA_exp v w, map_sum]
    simp only [map_smul, map_sum, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hA_exp u r]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by
      rw [mul_assoc]; simp only [T, h, hEp]
  have hcomm_T : ∀ l i j k,
      mvfderiv (𝓡 n) (D l j k i) p (b l) - mvfderiv (𝓡 n) (D l j k l) p (b i) =
        lam * (T l j l * (if i = k then (1 : ℝ) else 0) -
            T l j i * (if l = k then (1 : ℝ) else 0)) -
          (∑ r, ∑ s, T l j r * T i r s * T l s k - ∑ r, ∑ s, T l j r * T l r s * T i s k) -
        (lam * (T i j k - (if i = l then (1 : ℝ) else 0) * T l j k) -
          (∑ r, ∑ s, T i l r * T l r s * T s j k - ∑ r, ∑ s, T l l r * T i r s * T s j k)) -
        (lam * ((if l = j then (1 : ℝ) else 0) * T l i k -
            (if i = j then (1 : ℝ) else 0) * T l l k) -
          (∑ r, ∑ s, T i j r * T l r s * T l s k -
            ∑ r, ∑ s, T l j r * T i r s * T l s k)) := fun l i j k ↦ by
    rw [mvfderiv_D_commutator hS hn hE hEp hEnabla l i j k,
      hS.curvatureTensor_leviCivita p (b l) (b i) (hS.pickTensor p (b l) (b j)),
      hS.curvatureTensor_leviCivita p (b l) (b i) (b l),
      hS.curvatureTensor_leviCivita p (b l) (b i) (b j)]
    have hb_in : ∀ u v : Fin n, inner ℝ (b u) (b v) = if u = v then (1 : ℝ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    have hT_in : ∀ u v w : Fin n, inner ℝ (b w) (hS.pickTensor p (b u) (b v)) = T u v w :=
      fun u v w ↦ by simp only [T, h, hEp, real_inner_comm]
    have hT_def : ∀ u v w : Fin n, inner ℝ (hS.pickTensor p (b u) (b v)) (b w) = T u v w :=
      fun u v w ↦ by simp only [T, h, hEp]
    simp only [map_sub, map_smul, sub_apply, smul_apply, inner_sub_left,
      real_inner_smul_left, hb_in, hT_in, hT_def, hAAA_in, hAA_left, ite_true]
    ring
  have hnormSq_eq : hS.pickNormSq p = ∑ i, ∑ j, ∑ k, T i j k ^ 2 := by
    rw [hS.pickNormSq_eq_sum_inner_orthonormalBasis p b]
    simp only [T, h, hEp]
  have hlap : TauCeti.Manifold.laplaceBeltrami (𝓡 n) hS.pickNormSq p =
      2 * ∑ l, ∑ i, ∑ j, ∑ k, mvfderiv (𝓡 n) (h i j k) p (b l) ^ 2 +
      2 * ∑ l, ∑ i, ∑ j, ∑ k, T i j k *
        (mvfderiv (𝓡 n) (D l j k i) p (b l) - mvfderiv (𝓡 n) (D l j k l) p (b i)) := by
    rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) _ p b]
    simp_rw [hessian_pickNormSq_normal_frame hS hE hEp hEnabla hEorth,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mvfderiv_h_eq_sum_mvfderiv_D hS hn hE hEp hEnabla hEorth]
    have hsub0 :
        ∑ l, ∑ i, ∑ j, ∑ k, T i j k * mvfderiv (𝓡 n) (D l j k l) p (b i) = 0 := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ by
          rw [← Finset.mul_sum, sum_mvfderiv_trace_D_eq_zero hS hE hEorth i j k, mul_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsub0, sub_zero]
    rfl
  rw [hlap]
  have hgrad_nn : 0 ≤ ∑ l, ∑ i, ∑ j, ∑ k, mvfderiv (𝓡 n) (h i j k) p (b l) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hquart := quartic_pick_identity T lam hT12 hT23 hTtr
  dsimp only at hquart
  have hcomm_sum : ∑ l, ∑ i, ∑ j, ∑ k, T i j k *
      (mvfderiv (𝓡 n) (D l j k i) p (b l) - mvfderiv (𝓡 n) (D l j k l) p (b i)) =
      -(((n : ℝ) + 1) * lam * ∑ i, ∑ j, ∑ k, T i j k ^ 2) +
      ∑ a, ∑ b', (∑ r, ∑ s, T a r s * T b' r s) ^ 2 +
      ∑ i, ∑ l, ∑ j, ∑ k, (∑ r, (T i j r * T l r k - T l j r * T i r k)) ^ 2 := by
    simp_rw [hcomm_T]; exact hquart
  rw [hcomm_sum, ← hnormSq_eq]
  let B (a b' : Fin n) : ℝ := ∑ r, ∑ s, T a r s * T b' r s
  have hBdiag : ∑ a, B a a ^ 2 ≤ ∑ a, ∑ b', B a b' ^ 2 :=
    Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (fun b' _ ↦ sq_nonneg (B a b')) (Finset.mem_univ a)
  have hBsum : ∑ a, B a a = hS.pickNormSq p := by
    rw [hnormSq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ (sq _).symm
  have hCS : (hS.pickNormSq p) ^ 2 ≤ (n : ℝ) * ∑ a, B a a ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
      (fun a ↦ B a a)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hBsum] using h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_ge : (hS.pickNormSq p) ^ 2 / (n : ℝ) ≤ ∑ a, ∑ b', B a b' ^ 2 := by
    rw [div_le_iff₀ hn_pos]
    linarith [mul_le_mul_of_nonneg_left hBdiag hn_pos.le]
  have hC_nn : 0 ≤ ∑ i, ∑ l, ∑ j, ∑ k,
      (∑ r, (T i j r * T l r k - T l j r * T i r k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2div : (2 / (n : ℝ)) * (hS.pickNormSq p) ^ 2 =
      2 * ((hS.pickNormSq p) ^ 2 / (n : ℝ)) := by
    ring
  linarith

end WithMetricReg

end PickNorm

end TauCeti
