/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Symmetric-Part Operator, Hilbert--Schmidt Norm, and Whole-Space Korn Inequality

standard Lean axioms Hilbert--Schmidt operator algebra (`symPartL`, `eucHsSq`) and the
whole-space Korn
inequality `‖∇ v‖² ≤ 2 ‖ε(v)‖²` on `H¹(ℝ^d; ℝ^d)`, lifted to globally Lipschitz compactly
supported fields and `C^∞_c` fields on arbitrary finite-dimensional real inner product spaces.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProduct InnerProductSpace LineDeriv
  NNReal RealInnerProductSpace TestFunction

/-! ### Section 1: Symmetric-Part Operator and Hilbert--Schmidt Squared Norm -/

section SymPart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The symmetric part `symPartL T = (1 / 2) • (T + T†)` as a continuous linear endomorphism of
`V →L[ℝ] V`. -/
def symPartL : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ (1 / 2 : ℝ) • (T + T†)
      map_add' := fun A B ↦ by
        simp only [map_add]
        module
      map_smul' := fun c T ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial, smul_add,
          smul_comm c (1 / 2 : ℝ)] }
    1
    fun T ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have h1 : ‖T + T†‖ ≤ ‖T‖ + ‖T†‖ := norm_add_le T (T†)
      have h2 : ‖T†‖ = ‖T‖ := LinearIsometryEquiv.norm_map _ T
      linarith

@[simp]
theorem symPartL_apply (T : V →L[ℝ] V) : symPartL T = (1 / 2 : ℝ) • (T + T†) := by
  simp [symPartL]

theorem symPartL_inner (T : V →L[ℝ] V) (v w : V) :
    ⟪symPartL T v, w⟫_ℝ = (1 / 2 : ℝ) * (⟪T v, w⟫_ℝ + ⟪v, T w⟫_ℝ) := by
  simp only [symPartL_apply, smul_apply, add_apply, inner_smul_left, inner_add_left,
    RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left]

theorem symPartL_inner_self (T : V →L[ℝ] V) (v : V) :
    ⟪v, symPartL T v⟫_ℝ = ⟪v, T v⟫_ℝ := by
  rw [real_inner_comm, symPartL_inner, real_inner_comm (T v) v]
  ring

theorem norm_symPartL_le (T : V →L[ℝ] V) : ‖symPartL T‖ ≤ ‖T‖ := by
  rw [symPartL_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖T + T†‖ ≤ ‖T‖ + ‖T†‖ := norm_add_le T (T†)
  have h2 : ‖T†‖ = ‖T‖ := LinearIsometryEquiv.norm_map _ T
  linarith

theorem symPartL_adjoint_comp_comp (A T : V →L[ℝ] V) :
    symPartL (A†.comp (T.comp A)) = A†.comp ((symPartL T).comp A) := by
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  simp only [symPartL_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, inner_smul_left,
    inner_add_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left]

theorem symPartL_conj_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (U : V ≃ₗᵢ[ℝ] W) (T : V →L[ℝ] V) :
    symPartL ((U : V →L[ℝ] W).comp (T.comp (U.symm : W →L[ℝ] V))) =
      (U : V →L[ℝ] W).comp ((symPartL T).comp (U.symm : W →L[ℝ] V)) := by
  have hU (v : V) : (U : V →L[ℝ] W) v = U v := rfl
  have hUs (w : W) : (U.symm : W →L[ℝ] V) w = U.symm w := rfl
  ext w₁
  refine ext_inner_right ℝ fun w₂ ↦ ?_
  rw [symPartL_inner]
  simp only [ContinuousLinearMap.comp_apply, hU, hUs]
  have h1 : ⟪U (T (U.symm w₁)), w₂⟫_ℝ = ⟪T (U.symm w₁), U.symm w₂⟫_ℝ := by
    simpa using U.inner_map_map (T (U.symm w₁)) (U.symm w₂)
  have h2 : ⟪w₁, U (T (U.symm w₂))⟫_ℝ = ⟪U.symm w₁, T (U.symm w₂)⟫_ℝ := by
    simpa using U.inner_map_map (U.symm w₁) (T (U.symm w₂))
  have h3 : ⟪U (symPartL T (U.symm w₁)), w₂⟫_ℝ = ⟪symPartL T (U.symm w₁), U.symm w₂⟫_ℝ := by
    simpa using U.inner_map_map (symPartL T (U.symm w₁)) (U.symm w₂)
  rw [h1, h2, h3, symPartL_inner]

end SymPart

section HSNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The squared Hilbert--Schmidt (Frobenius) norm of a continuous linear endomorphism
`T : V →L[ℝ] V` on a finite-dimensional real inner product space. -/
def eucHsSq (T : V →L[ℝ] V) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ V), ‖T (stdOrthonormalBasis ℝ V j)‖ ^ 2

@[simp]
theorem eucHsSq_zero : eucHsSq (0 : V →L[ℝ] V) = 0 := by
  simp [eucHsSq]

@[simp]
theorem hsNormSq_neg (T : V →L[ℝ] V) : eucHsSq (-T) = eucHsSq T := by
  simp [eucHsSq]

@[simp]
theorem hsNormSq_smul (c : ℝ) (T : V →L[ℝ] V) :
    eucHsSq (c • T) = c ^ 2 * eucHsSq T := by
  simp only [eucHsSq, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Finset.mul_sum]

theorem eucHsSq_nonneg (T : V →L[ℝ] V) : 0 ≤ eucHsSq T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem continuous_eucHsSq : Continuous (eucHsSq (V := V)) := by
  unfold eucHsSq
  fun_prop

private theorem sum_norm_sq_orthonormalBasis_eq_adjoint {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (T : V →L[ℝ] V) :
    ∑ j : κ, ‖T (e j)‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ V), ‖(T†) (stdOrthonormalBasis ℝ V i)‖ ^ 2 := by
  let b₀ := stdOrthonormalBasis ℝ V
  calc ∑ j : κ, ‖T (e j)‖ ^ 2
      = ∑ j : κ, ∑ i : Fin (Module.finrank ℝ V), ⟪b₀ i, T (e j)⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (b₀.sum_sq_inner_right (T (e j))).symm
    _ = ∑ i : Fin (Module.finrank ℝ V), ∑ j : κ, ⟪b₀ i, T (e j)⟫_ℝ ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin (Module.finrank ℝ V), ∑ j : κ, ⟪(T†) (b₀ i), e j⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ i : Fin (Module.finrank ℝ V), ‖(T†) (b₀ i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ e.sum_sq_inner_left ((T†) (b₀ i))

theorem hsNormSq_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (T : V →L[ℝ] V) :
    eucHsSq T = ∑ j : ι, ‖T (b j)‖ ^ 2 :=
  (sum_norm_sq_orthonormalBasis_eq_adjoint (stdOrthonormalBasis ℝ V) T).trans
    (sum_norm_sq_orthonormalBasis_eq_adjoint b T).symm

theorem hsNormSq_conj_linearIsometryEquiv
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (U : V ≃ₗᵢ[ℝ] W) (T : V →L[ℝ] V) :
    eucHsSq ((U : V →L[ℝ] W).comp (T.comp (U.symm : W →L[ℝ] V))) = eucHsSq T := by
  have hU (v : V) : (U : V →L[ℝ] W) v = U v := rfl
  have hUs (w : W) : (U.symm : W →L[ℝ] V) w = U.symm w := rfl
  let bW := stdOrthonormalBasis ℝ W
  let bV : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ V := bW.map U.symm
  rw [eucHsSq, hsNormSq_eq_sum_orthonormalBasis bV]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, hU, hUs, LinearIsometryEquiv.norm_map,
    bV, bW, OrthonormalBasis.map_apply]

theorem hsNormSq_le_finrank_mul_opNorm_sq (T : V →L[ℝ] V) :
    eucHsSq T ≤ (Module.finrank ℝ V : ℝ) * ‖T‖ ^ 2 := by
  rw [eucHsSq]
  calc ∑ j : Fin (Module.finrank ℝ V), ‖T (stdOrthonormalBasis ℝ V j)‖ ^ 2
      ≤ ∑ _j : Fin (Module.finrank ℝ V), ‖T‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          have h1 : ‖T (stdOrthonormalBasis ℝ V j)‖ ≤ ‖T‖ * ‖stdOrthonormalBasis ℝ V j‖ :=
            T.le_opNorm _
          rw [(stdOrthonormalBasis ℝ V).orthonormal.1 j, mul_one] at h1
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Module.finrank ℝ V : ℝ) * ‖T‖ ^ 2 := by simp

theorem opNorm_sq_le_eucHsSq (T : V →L[ℝ] V) :
    ‖T‖ ^ 2 ≤ eucHsSq T := by
  let b := stdOrthonormalBasis ℝ V
  have hbound : ‖T‖ ≤ Real.sqrt (eucHsSq T) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
    rw [mul_pow, Real.sq_sqrt (eucHsSq_nonneg T)]
    have hv_eq : T v = ∑ j : Fin (Module.finrank ℝ V), ⟪b j, v⟫_ℝ • T (b j) := by
      conv_lhs => rw [← b.sum_repr' v]
      simp only [map_sum, map_smul]
    have hnorm : ‖T v‖ ≤ ∑ j : Fin (Module.finrank ℝ V), |⟪b j, v⟫_ℝ| * ‖T (b j)‖ := by
      rw [hv_eq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])
    calc ‖T v‖ ^ 2
        ≤ (∑ j : Fin (Module.finrank ℝ V), |⟪b j, v⟫_ℝ| * ‖T (b j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ j : Fin (Module.finrank ℝ V), |⟪b j, v⟫_ℝ| ^ 2) *
            (∑ j : Fin (Module.finrank ℝ V), ‖T (b j)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ‖v‖ ^ 2 * eucHsSq T := by
          simp_rw [sq_abs]
          rw [b.sum_sq_inner_right v, eucHsSq]
      _ = eucHsSq T * ‖v‖ ^ 2 := mul_comm _ _
  calc ‖T‖ ^ 2 ≤ (Real.sqrt (eucHsSq T)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = eucHsSq T := Real.sq_sqrt (eucHsSq_nonneg T)

theorem eucHsSq_add_le (A B : V →L[ℝ] V) :
    eucHsSq (A + B) ≤ 2 * eucHsSq A + 2 * eucHsSq B := by
  simp only [eucHsSq, add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have htri := norm_add_le (A (stdOrthonormalBasis ℝ V j)) (B (stdOrthonormalBasis ℝ V j))
  have hsq : ‖A (stdOrthonormalBasis ℝ V j) + B (stdOrthonormalBasis ℝ V j)‖ ^ 2 ≤
      (‖A (stdOrthonormalBasis ℝ V j)‖ + ‖B (stdOrthonormalBasis ℝ V j)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A (stdOrthonormalBasis ℝ V j)‖ - ‖B (stdOrthonormalBasis ℝ V j)‖)]

theorem hsNormSq_smulRight_innerSL (a b : V) :
    eucHsSq ((innerSL ℝ b).smulRight a) = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ V
  simp only [eucHsSq, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.sum_mul, e.sum_sq_inner_left b, mul_comm]

theorem hsNormSq_symPartL_le (T : V →L[ℝ] V) :
    eucHsSq (symPartL T) ≤ eucHsSq T := by
  let b := stdOrthonormalBasis ℝ V
  have hadj_hs : eucHsSq (T†) = eucHsSq T := by
    calc eucHsSq (T†)
        = ∑ j, ∑ i, ⟪b i, (T†) (b j)⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ (b.sum_sq_inner_right _).symm
      _ = ∑ i, ∑ j, ⟪b i, (T†) (b j)⟫_ℝ ^ 2 := Finset.sum_comm
      _ = ∑ i, ∑ j, ⟪T (b i), b j⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ∑ i, ‖T (b i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ b.sum_sq_inner_left _
      _ = eucHsSq T := rfl
  rw [symPartL_apply, hsNormSq_smul]
  have h := eucHsSq_add_le T (T†)
  rw [hadj_hs] at h
  linarith

theorem hsNormSq_finset_sum_le {ι : Type*} (s : Finset ι)
    (T : ι → V →L[ℝ] V) :
    eucHsSq (∑ i ∈ s, T i) ≤ (s.card : ℝ) * ∑ i ∈ s, eucHsSq (T i) := by
  simp only [eucHsSq, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : ‖∑ i ∈ s, T i (stdOrthonormalBasis ℝ V j)‖ ≤
      ∑ i ∈ s, ‖T i (stdOrthonormalBasis ℝ V j)‖ := norm_sum_le _ _
  calc ‖∑ i ∈ s, T i (stdOrthonormalBasis ℝ V j)‖ ^ 2
      ≤ (∑ i ∈ s, (1 : ℝ) * ‖T i (stdOrthonormalBasis ℝ V j)‖) ^ 2 := by
        simp only [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * (∑ i ∈ s, ‖T i (stdOrthonormalBasis ℝ V j)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i ∈ s, (s.card : ℝ) * ‖T i (stdOrthonormalBasis ℝ V j)‖ ^ 2 := by
        simp [Finset.mul_sum]

end HSNorm

/-! ### Section 2: Whole-Space Korn Inequality -/

section WholeSpaceKorn

private theorem w1pPartialDerivL_ofTestFunctionₗ_top_ae {d : ℕ} (j : Fin d)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x =
        (∂_{EuclideanSpace.single j (1 : ℝ)} φ : 𝓓((⊤ : Opens _), ℝ)) x := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  filter_upwards [w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens _)) 2 φ] with x hx1 hx2
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have hgrad : ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ej⟫_ℝ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ej := by
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L ej)
      (toDual_gradient (f := (φ : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, ← TestFunction.lineDerivOp_apply_eq_fderiv]

private theorem integral_lineDerivOp_mul_testFunction_top {d : ℕ}
    (α β : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (∂_{v} α : 𝓓((⊤ : Opens _), ℝ)) x * β x =
      -∫ x, α x * (∂_{v} β : 𝓓((⊤ : Opens _), ℝ)) x := by
  have hweak := (hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn v
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul α
  have h1 : ∀ x, lineDeriv ℝ (α : EuclideanSpace ℝ (Fin d) → ℝ) x v • β x =
      (∂_{v} α : 𝓓((⊤ : Opens _), ℝ)) x * β x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have h2 : ∀ x, α x • innerSL ℝ (∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x) v =
      α x * (∂_{v} β : 𝓓((⊤ : Opens _), ℝ)) x := fun x ↦ by
    rw [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, innerSL_apply_apply]
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L v)
      (toDual_gradient (f := (β : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    have hgrad : ⟪∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ =
        fderiv ℝ (β : EuclideanSpace ℝ (Fin d) → ℝ) x v := by
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    rw [hgrad]
  simpa only [h1, h2] using hibp

private theorem inner_w1pPartialDerivL_swap_top {d : ℕ} (i j : Fin d)
    (w₁ w₂ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    ⟪w1pPartialDerivL j w₁, w1pPartialDerivL i w₂⟫_ℝ =
      ⟪w1pPartialDerivL i w₁, w1pPartialDerivL j w₂⟫_ℝ := by
  have htest (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      ⟪w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
          w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
          w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ := by
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hinner_eq (a b : Fin d) :
        ⟪w1pPartialDerivL a (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
            w1pPartialDerivL b (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
          ∫ x, (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓((⊤ : Opens _), ℝ)) x *
            (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓((⊤ : Opens _), ℝ)) x := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪w1pPartialDerivL a (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x,
            w1pPartialDerivL b (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) x⟫_ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)]
          fun x ↦ (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓((⊤ : Opens _), ℝ)) x *
            (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓((⊤ : Opens _), ℝ)) x := by
        filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_top_ae a φ,
          w1pPartialDerivL_ofTestFunctionₗ_top_ae b ψ] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hae]
      simp only [Opens.coe_top, Measure.restrict_univ]
    rw [hinner_eq j i, hinner_eq i j]
    calc ∫ x, (∂_{ej} φ : 𝓓((⊤ : Opens _), ℝ)) x * (∂_{ei} ψ : 𝓓((⊤ : Opens _), ℝ)) x
        = -∫ x, φ x * (∂_{ej} (∂_{ei} ψ) : 𝓓((⊤ : Opens _), ℝ)) x :=
          integral_lineDerivOp_mul_testFunction_top φ (∂_{ei} ψ) ej
      _ = -∫ x, φ x * (∂_{ei} (∂_{ej} ψ) : 𝓓((⊤ : Opens _), ℝ)) x := by
          rw [TestFunction.lineDerivOp_comm ψ ej ei]
      _ = ∫ x, (∂_{ei} φ : 𝓓((⊤ : Opens _), ℝ)) x * (∂_{ej} ψ : 𝓓((⊤ : Opens _), ℝ)) x :=
          (integral_lineDerivOp_mul_testFunction_top φ (∂_{ej} ψ) ei).symm
  have hstep1 (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      ⟪w1pPartialDerivL j w₁, w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i w₁, w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ := by
    let s₁ : Set (W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) := {u₁ |
      ⟪w1pPartialDerivL j u₁, w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
      ⟪w1pPartialDerivL i u₁, w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ}
    have hs₁ : IsClosed s₁ :=
      isClosed_eq
        (Continuous.inner (w1pPartialDerivL j).continuous continuous_const)
        (Continuous.inner (w1pPartialDerivL i).continuous continuous_const)
    exact w1p0Submodule_subset_of_isClosed hs₁ (fun φ ↦ htest φ ψ)
      (W1p.mem_w1p0Submodule_top (by simp) w₁)
  let s₂ : Set (W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) := {u₂ |
    ⟪w1pPartialDerivL j w₁, w1pPartialDerivL i u₂⟫_ℝ =
    ⟪w1pPartialDerivL i w₁, w1pPartialDerivL j u₂⟫_ℝ}
  have hs₂ : IsClosed s₂ :=
    isClosed_eq
      (Continuous.inner continuous_const (w1pPartialDerivL i).continuous)
      (Continuous.inner continuous_const (w1pPartialDerivL j).continuous)
  exact w1p0Submodule_subset_of_isClosed hs₂ hstep1 (W1p.mem_w1p0Submodule_top (by simp) w₂)

private theorem two_mul_sum_symm_sq {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Fin d → Fin d → H) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) +
        ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, A j i⟫_ℝ := by
  have hterm (i j : Fin d) :
      2 * ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖A i j‖ ^ 2 + ⟪A i j, A j i⟫_ℝ + (1 / 2 : ℝ) * ‖A j i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real]; ring
  have h1 : 2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) * ‖A i j‖ ^ 2 + ⟪A i j, A j i⟫_ℝ + (1 / 2 : ℝ) * ‖A j i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  have hswap : ∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 :=
    Finset.sum_comm
  rw [h1]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]; ring

private theorem two_mul_sum_symm_sq_eq_of_swap {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Fin d → Fin d → H)
    (hswap : ∀ i j : Fin d, ⟪A i j, A j i⟫_ℝ = ⟪A i i, A j j⟫_ℝ) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) + ‖∑ i : Fin d, A i i‖ ^ 2 := by
  rw [two_mul_sum_symm_sq, ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hswap i j

private theorem two_mul_norm_sobolevSymmStrainL_sq_eq_of_swap {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH1Vec Ω)
    (hswap : ∀ i j : Fin d,
      ⟪w1pPartialDerivL j (v i), w1pPartialDerivL i (v j)⟫_ℝ =
        ⟪w1pPartialDerivL i (v i), w1pPartialDerivL j (v j)⟫_ℝ) :
    2 * ‖sobolevSymmStrainL v‖ ^ 2 = ‖sobolevGradL v‖ ^ 2 + ‖sobolevDivL v‖ ^ 2 := by
  have hL : ‖sobolevSymmStrainL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ‖(1 / 2 : ℝ) • (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevSymmStrainL_apply]
  have hR : ‖sobolevGradL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialDerivL j (v i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevGradL_apply]
  rw [hL, hR, sobolevDivL_apply]
  exact two_mul_sum_symm_sq_eq_of_swap (fun i j ↦ w1pPartialDerivL j (v i)) hswap

/-- **Whole-space Korn inequality on `H¹(ℝ^d; ℝ^d)`**: `‖∇ v‖² ≤ 2 ‖ε(v)‖²`. -/
theorem norm_sobolevGradL_sq_le_two_mul_symmStrain_top {d : ℕ}
    (v : SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    ‖sobolevGradL v‖ ^ 2 ≤ 2 * ‖sobolevSymmStrainL v‖ ^ 2 := by
  have hid := two_mul_norm_sobolevSymmStrainL_sq_eq_of_swap v fun i j ↦
    inner_w1pPartialDerivL_swap_top i j (v i) (v j)
  linarith [sq_nonneg ‖sobolevDivL v‖]

/-- **Whole-space Korn inequality for globally Lipschitz compactly supported fields** on any
finite-dimensional real inner product space `V`. -/
theorem integral_hsNormSq_le_two_mul_symPart_of_lipschitz
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {M : ℝ≥0} {w : V → V} {D : V → V →L[ℝ] V}
    (hlip : LipschitzWith M w) (hcpt : HasCompactSupport w)
    (hD : ∀ᵐ x ∂volume, HasFDerivAt w (D x) x)
    (hD_meas : AEStronglyMeasurable D volume)
    (hD_bd : ∀ᵐ x ∂volume, ‖D x‖ ≤ (M : ℝ)) :
    ∫ x : V, eucHsSq (D x) ≤ 2 * ∫ x : V, eucHsSq (symPartL (D x)) := by
  let n : ℕ := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V := b.repr.symm
  have hU_apply (y : EuclideanSpace ℝ (Fin n)) :
      (U : EuclideanSpace ℝ (Fin n) →L[ℝ] V) y = U y := rfl
  have hU_single (i : Fin n) : U (EuclideanSpace.single i (1 : ℝ)) = b i := by
    simp [U]
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  have hD_ae_zero : ∀ᵐ x ∂volume, x ∉ tsupport w → D x = 0 := by
    filter_upwards [hD] with x hx hnot
    have hev : w =ᶠ[𝓝 x] fun _ ↦ (0 : V) :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport w).isOpen_compl.mem_nhds hnot)
        fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
    rw [← hx.fderiv, hev.fderiv_eq, fderiv_const_apply]
  have hcoord_mem (i : Fin n) :
      ∃ v_i : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2,
        W1p.value v_i =ᵐ[volume] (fun y ↦ ⟪b i, w (U y)⟫_ℝ) ∧
        W1p.gradient v_i =ᵐ[volume]
          fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
            ((innerSL ℝ (b i)).comp ((D (U y)).comp (U : EuclideanSpace ℝ (Fin n) →L[ℝ] V))) := by
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪b i, w (U y)⟫_ℝ
    let Df : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      fun y ↦ (innerSL ℝ (b i)).comp ((D (U y)).comp (U : EuclideanSpace ℝ (Fin n) →L[ℝ] V))
    have hf_cont : Continuous f :=
      continuous_const.inner (hlip.continuous.comp U.continuous)
    have hf_cpt : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact
        (U.toHomeomorph.isCompact_preimage.mpr hcpt.isCompact) fun y hy ↦ ?_
      change U y ∈ tsupport w
      by_contra hnot
      exact hy (by simp [f, image_eq_zero_of_notMem_tsupport hnot])
    have hf_mem :
        MemLp f 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact hf_cont.memLp_of_hasCompactSupport hf_cpt
    have hDf_meas : AEStronglyMeasurable Df volume := by
      let compOp : (V →L[ℝ] V) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) V ℝ) (innerSL ℝ (b i))).comp
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) V V).flip
            (U : EuclideanSpace ℝ (Fin n) →L[ℝ] V))
      have hcomp_eq : Df = fun y ↦ compOp (D (U y)) := by
        funext y; ext v; rfl
      rw [hcomp_eq]
      exact compOp.continuous.comp_aestronglyMeasurable
        (hD_meas.comp_measurePreserving hmp)
    have hDf_mem :
        MemLp Df 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      let K : Set (EuclideanSpace ℝ (Fin n)) := U ⁻¹' tsupport w
      have hK_cpt : IsCompact K := U.toHomeomorph.isCompact_preimage.mpr hcpt.isCompact
      have hK_meas : MeasurableSet K := hK_cpt.measurableSet
      have hbound : ∀ᵐ y ∂volume, ‖Df y‖ ≤ K.indicator (fun _ ↦ (M : ℝ)) y := by
        filter_upwards [hmp.quasiMeasurePreserving.ae hD_bd,
          hmp.quasiMeasurePreserving.ae hD_ae_zero] with y hbd hzero
        by_cases hyK : y ∈ K
        · rw [Set.indicator_of_mem hyK]
          refine ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg fun v ↦ ?_
          change |⟪b i, D (U y) (U v)⟫_ℝ| ≤ (M : ℝ) * ‖v‖
          calc |⟪b i, D (U y) (U v)⟫_ℝ|
              ≤ ‖b i‖ * ‖D (U y) (U v)‖ := abs_real_inner_le_norm _ _
            _ = ‖D (U y) (U v)‖ := by rw [b.orthonormal.1 i, one_mul]
            _ ≤ ‖D (U y)‖ * ‖U v‖ := (D (U y)).le_opNorm _
            _ ≤ (M : ℝ) * ‖v‖ := by
                rw [U.norm_map]; exact mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
        · rw [Set.indicator_of_notMem hyK]
          have h0 : D (U y) = 0 := hzero hyK
          simp [Df, h0]
      have hind_mem : MemLp (K.indicator (fun _ ↦ (M : ℝ))) 2 volume :=
        memLp_indicator_const 2 hK_meas.nullMeasurableSet (M : ℝ) (Or.inr hK_cpt.measure_lt_top.ne)
      exact hind_mem.mono' hDf_meas hbound
    have hf_lip : LocallyLipschitzOn ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) f := by
      have hL : LipschitzWith M f := by
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        rw [Real.dist_eq, ← inner_sub_right]
        calc |⟪b i, w (U y₁) - w (U y₂)⟫_ℝ|
            ≤ ‖b i‖ * ‖w (U y₁) - w (U y₂)‖ := abs_real_inner_le_norm _ _
          _ = dist (w (U y₁)) (w (U y₂)) := by rw [b.orthonormal.1 i, one_mul, dist_eq_norm]
          _ ≤ (M : ℝ) * dist (U y₁) (U y₂) := hlip.dist_le_mul _ _
          _ = (M : ℝ) * dist y₁ y₂ := by rw [U.isometry.dist_eq]
      exact hL.locallyLipschitz.locallyLipschitzOn
    have hweak : HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) f Df := by
      refine hf_lip.hasWeakFDerivOn ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae hD] with y hy _
      exact (innerSL ℝ (b i)).hasFDerivAt.comp y
        (hy.comp y (U : EuclideanSpace ℝ (Fin n) →L[ℝ] V).hasFDerivAt)
    obtain ⟨v_i, hv_val, hv_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf_mem hDf_mem hweak
    simp only [Opens.coe_top, Measure.restrict_univ] at hv_val hv_grad
    exact ⟨v_i, hv_val, hv_grad⟩
  choose v _ hv_grad using hcoord_mem
  let vVec : SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := WithLp.toLp 2 v
  have hpart_ae (i j : Fin n) :
      ∀ᵐ y ∂volume, w1pPartialDerivL j (vVec i) y = ⟪b i, D (U y) (b j)⟫_ℝ := by
    have h1 := w1pPartialDerivL_apply_ae j (vVec i)
    simp only [Opens.coe_top, Measure.restrict_univ] at h1
    filter_upwards [h1, hv_grad i] with y hy1 hy2
    change w1pPartialDerivL j (v i) y = ⟪b i, D (U y) (b j)⟫_ℝ
    rw [show w1pPartialDerivL j (v i) y = ⟪W1p.gradient (v i) y, EuclideanSpace.single j 1⟫_ℝ
      from hy1, hy2, InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hU_apply, hU_single]
  have hgrad_eq : ‖sobolevGradL vVec‖ ^ 2 = ∫ x : V, eucHsSq (D x) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin n, ‖(sobolevGradL vVec) i‖ ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∫ y : EuclideanSpace ℝ (Fin n), ⟪b i, D (U y) (b j)⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sobolevGradL_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine integral_congr_ae ?_
      filter_upwards [hpart_ae i j] with y hy
      rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hint_ij (i j : Fin n) :
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪b i, D (U y) (b j)⟫_ℝ ^ 2) volume := by
      have hLp := (Lp.memLp (w1pPartialDerivL j (vVec i))).integrable_sq
      simp only [Opens.coe_top, Measure.restrict_univ] at hLp
      refine hLp.congr ?_
      filter_upwards [hpart_ae i j] with y hy
      rw [hy]
    rw [hsum]
    have hpush : (∑ i : Fin n, ∑ j : Fin n,
          ∫ y : EuclideanSpace ℝ (Fin n), ⟪b i, D (U y) (b j)⟫_ℝ ^ 2) =
        ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n, ⟪b i, D (U y) (b j)⟫_ℝ ^ 2 := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_ij i j).symm
    rw [hpush]
    have hpt (y : EuclideanSpace ℝ (Fin n)) :
        ∑ i : Fin n, ∑ j : Fin n, ⟪b i, D (U y) (b j)⟫_ℝ ^ 2 = eucHsSq (D (U y)) := by
      rw [Finset.sum_comm, eucHsSq]
      exact Finset.sum_congr rfl fun j _ ↦ b.sum_sq_inner_right (D (U y) (b j))
    simp_rw [hpt]
    exact hmp.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ eucHsSq (D x))
  have hsym_eq : ‖sobolevSymmStrainL vVec‖ ^ 2 = ∫ x : V, eucHsSq (symPartL (D x)) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsym_ae (i j : Fin n) :
        ∀ᵐ y ∂volume,
          ((1 / 2 : ℝ) • (w1pPartialDerivL j (vVec i) + w1pPartialDerivL i (vVec j))) y =
            ⟪b i, symPartL (D (U y)) (b j)⟫_ℝ := by
      have h1 := Lp.coeFn_smul (1 / 2 : ℝ)
        (w1pPartialDerivL j (vVec i) + w1pPartialDerivL i (vVec j))
      have h2 := Lp.coeFn_add (w1pPartialDerivL j (vVec i)) (w1pPartialDerivL i (vVec j))
      simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2
      filter_upwards [h1, h2, hpart_ae i j, hpart_ae j i] with y hy1 hy2 hij hji
      rw [hy1, Pi.smul_apply, hy2, Pi.add_apply, hij, hji, smul_eq_mul,
        real_inner_comm (symPartL (D (U y)) (b j)) (b i), symPartL_inner,
        real_inner_comm (b i) (D (U y) (b j))]
    have hsum : (∑ i : Fin n, ‖(sobolevSymmStrainL vVec) i‖ ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ y : EuclideanSpace ℝ (Fin n), ⟪b i, symPartL (D (U y)) (b j)⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sobolevSymmStrainL_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine integral_congr_ae ?_
      filter_upwards [hsym_ae i j] with y hy
      rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hint_ij (i j : Fin n) :
        Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          ⟪b i, symPartL (D (U y)) (b j)⟫_ℝ ^ 2) volume := by
      have hLp := (Lp.memLp
        ((1 / 2 : ℝ) • (w1pPartialDerivL j (vVec i) + w1pPartialDerivL i (vVec j)))).integrable_sq
      simp only [Opens.coe_top, Measure.restrict_univ] at hLp
      refine hLp.congr ?_
      filter_upwards [hsym_ae i j] with y hy
      rw [hy]
    rw [hsum]
    have hpush : (∑ i : Fin n, ∑ j : Fin n,
          ∫ y : EuclideanSpace ℝ (Fin n), ⟪b i, symPartL (D (U y)) (b j)⟫_ℝ ^ 2) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n, ∑ j : Fin n, ⟪b i, symPartL (D (U y)) (b j)⟫_ℝ ^ 2 := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_ij i j).symm
    rw [hpush]
    have hpt (y : EuclideanSpace ℝ (Fin n)) :
        ∑ i : Fin n, ∑ j : Fin n, ⟪b i, symPartL (D (U y)) (b j)⟫_ℝ ^ 2 =
          eucHsSq (symPartL (D (U y))) := by
      rw [Finset.sum_comm, eucHsSq]
      exact Finset.sum_congr rfl fun j _ ↦ b.sum_sq_inner_right (symPartL (D (U y)) (b j))
    simp_rw [hpt]
    exact hmp.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ eucHsSq (symPartL (D x)))
  rw [← hgrad_eq, ← hsym_eq]
  exact norm_sobolevGradL_sq_le_two_mul_symmStrain_top vVec

/-- **Whole-space Korn inequality for `C^∞_c` vector fields** on any finite-dimensional real
inner product space `V`. -/
theorem integral_hsNormSq_le_two_mul_symPart_of_contDiff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {u : V → V} (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) :
    ∫ x : V, eucHsSq (fderiv ℝ u x) ≤ 2 * ∫ x : V, eucHsSq (symPartL (fderiv ℝ u x)) := by
  have hfd_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hfd_cpt : HasCompactSupport (fderiv ℝ u) := hcpt.fderiv ℝ
  obtain ⟨M₀, hM₀⟩ := hfd_cont.bounded_above_of_compact_support hfd_cpt
  let M : ℝ≥0 := Real.toNNReal (max M₀ 0)
  have hbd : ∀ x : V, ‖fderiv ℝ u x‖ ≤ (M : ℝ) := fun x ↦ by
    have hx := hM₀ x
    simp only [M, Real.coe_toNNReal _ (le_max_right M₀ 0)]
    exact hx.trans (le_max_left M₀ 0)
  have hlip : LipschitzWith M u :=
    lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp)) fun x ↦ by
      exact_mod_cast hbd x
  exact integral_hsNormSq_le_two_mul_symPart_of_lipschitz hlip hcpt
    (ae_of_all _ fun x ↦ (hu.differentiable (by simp) x).hasFDerivAt)
    hfd_cont.aestronglyMeasurable (ae_of_all _ hbd)

end WholeSpaceKorn

end TauCeti.PDE
