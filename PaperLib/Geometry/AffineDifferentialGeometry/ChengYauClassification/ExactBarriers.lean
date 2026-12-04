module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exact Monge–Ampère Barriers and Classical Comparison for the Cheng–Yau Equation

Under standard Lean axioms, exact radial-potential solutions to the Cheng–Yau Monge–Ampère
equation
`(-u(x)) ^ (n + 2) * det (D² u(x)) = 1` on Euclidean balls and open simplices in
`EuclideanSpace ℝ (Fin n)`, supporting-simplex barriers at boundary points of arbitrary bounded
open convex domains, and the classical Monge–Ampère comparison principle.

## Main declarations

- `TauCeti.ballBarrier`, `TauCeti.chengYauPDE_ballBarrier`: exact ball solution
  `y ↦ -R^(-1/(n+1)) √(R² - ‖y - x₀‖²)` on `ball x₀ R`.
- `TauCeti.openStandardSimplex`, `TauCeti.simplexBarrier`, `TauCeti.chengYauPDE_simplexBarrier`:
  exact standard-simplex solution `x ↦ -√(n+1) ((1 - ∑ xᵢ) ∏ xᵢ)^(1/(n+1))`.
- `TauCeti.exists_supportingSimplex_barrier`: for any bounded open convex domain `Ω` and boundary
  point `z ∈ frontier Ω`, an explicit affine-simplex barrier `v ≤ 0` solving the Cheng–Yau PDE on
  a simplex containing `Ω` with `v z = 0`.
- `TauCeti.le_of_chengYau_ge_of_le_frontier`: classical comparison principle for `C²` negative
  strictly convex solutions.
-/

@[expose] public section

open Filter Metric Module Set Topology InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti

section LinearAlgebraHelpers

variable {n : ℕ}

/-- Matrix determinant of a linear endomorphism on `EuclideanSpace ℝ (Fin n)` equals its
coordinate matrix determinant in the standard orthonormal basis. -/
lemma det_toLinearMap_eq_matrixDet (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    T.det = (Matrix.of fun i j : Fin n ↦
      ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ).det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hM : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap =
      Matrix.of fun i j : Fin n ↦
        ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
    ext i j
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, hM]

/-- For symmetric positive definite `A` and symmetric `B` with `⟪A v, v⟫ ≤ ⟪B v, v⟫` for all `v`,
we have `0 < A.det ≤ B.det`. -/
lemma det_pos_and_le_of_posDef_of_le
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAsym : A.toLinearMap.IsSymmetric) (hBsym : B.toLinearMap.IsSymmetric)
    (hApos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪A v, v⟫_ℝ)
    (hAB : ∀ v : EuclideanSpace ℝ (Fin n), ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ) :
    0 < A.det ∧ A.det ≤ B.det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let MA : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ⟪A (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ
  let MB : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ⟪B (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ
  have hMA_herm : MA.IsHermitian := by
    ext i j
    simp only [MA, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [real_inner_comm]
    exact (hAsym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).symm
  have hMB_herm : MB.IsHermitian := by
    ext i j
    simp only [MB, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [real_inner_comm]
    exact (hBsym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).symm
  have hquad : ∀ (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (x : Fin n → ℝ),
      star x ⬝ᵥ (Matrix.of fun i j ↦
        ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ).mulVec x =
      ⟪T ((WithLp.equiv 2 (Fin n → ℝ)).symm x),
        (WithLp.equiv 2 (Fin n → ℝ)).symm x⟫_ℝ := by
    intro T x
    let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
    have hv : v = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [v, EuclideanSpace.single, Pi.single_apply]
    calc star x ⬝ᵥ (Matrix.of fun i j ↦
            ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ).mulVec x
        = ∑ i : Fin n, x i * ∑ j : Fin n,
            ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ * x j := by
          simp [dotProduct, Matrix.mulVec]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ⟪x j • T (EuclideanSpace.single j 1), x i • EuclideanSpace.single i 1⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_left, inner_smul_right]
          simp [mul_comm, mul_left_comm]
      _ = ⟪T v, v⟫_ℝ := by
          conv_rhs => rw [hv]
          rw [map_sum, sum_inner, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
  have hMA_pd : MA.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hMA_herm, fun x hx ↦ ?_⟩
    rw [hquad A x]
    refine hApos _ ?_
    intro hzero
    apply hx
    have := congrArg (WithLp.equiv 2 (Fin n → ℝ)) hzero
    simpa using this
  have hBA_psd : (MB - MA).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMB_herm.sub hMA_herm, fun x ↦ ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad B x, hquad A x]
    exact sub_nonneg.mpr (hAB _)
  have hdetA : 0 < MA.det := hMA_pd.det_pos
  rw [det_toLinearMap_eq_matrixDet A, det_toLinearMap_eq_matrixDet B]
  refine ⟨hdetA, ?_⟩
  -- Factor `MB = S * (1 + S⁻¹ * (MB - MA) * S⁻¹) * S` via `S = MA^{1/2}`:
  -- `MA⁻¹ * MB` is similar to `1 + S⁻¹ * (MB - MA) * S⁻¹`, whose eigenvalues are all ≥ 1.
  let Q := hMA_pd.isHermitian.eigenvectorUnitary
  let ev := hMA_pd.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hMA_pd.eigenvalues_pos
  let DinvHalf : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (ev i))⁻¹
  let Sinv : Matrix (Fin n) (Fin n) ℝ := (Q : Matrix (Fin n) (Fin n) ℝ) * DinvHalf
  have hSinv_conj : Sinvᴴ * MA * Sinv = 1 := by
    have hspec := hMA_pd.isHermitian.spectral_theorem
    have hMA_eq : MA = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal ev *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
      simpa [Q, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
    have hQmul : (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
    have hDinv_h : DinvHalfᴴ = DinvHalf := by
      ext i j
      simp only [DinvHalf, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    calc Sinvᴴ * MA * Sinv
        = DinvHalf * ((Q : Matrix (Fin n) (Fin n) ℝ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal ev *
            ((Q : Matrix (Fin n) (Fin n) ℝ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℝ)) * DinvHalf := by
          simp only [Sinv, Matrix.conjTranspose_mul, hDinv_h, hMA_eq, Matrix.mul_assoc]
      _ = DinvHalf * Matrix.diagonal ev * DinvHalf := by
          rw [hQmul, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by
          ext i j
          simp only [DinvHalf, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
            Matrix.one_apply]
          by_cases hij : i = j
          · subst hij
            have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i :=
              Real.mul_self_sqrt (hev_pos i).le
            have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
            simp only [↓reduceIte]
            field_simp [hne]
            linarith [hsq]
          · simp [hij]
  let C : Matrix (Fin n) (Fin n) ℝ := Sinvᴴ * (MB - MA) * Sinv
  have hC_psd : C.PosSemidef := by
    simpa [C, Matrix.mul_assoc] using hBA_psd.conjTranspose_mul_mul_same Sinv
  have h1C_pd : (1 + C).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.add hC_psd.isHermitian, fun x hx ↦ ?_⟩
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have hCnn : 0 ≤ star x ⬝ᵥ C.mulVec x :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 x
    have hxpos : 0 < star x ⬝ᵥ x := by
      have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨i, hi⟩ := hne
      calc (0 : ℝ) < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : Fin n, x j * x j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
        _ = star x ⬝ᵥ x := rfl
    linarith
  have hdet_1C : 1 ≤ (1 + C).det := by
    rw [h1C_pd.isHermitian.det_eq_prod_eigenvalues]
    have heig_ge : ∀ i : Fin n, 1 ≤ h1C_pd.isHermitian.eigenvalues i := fun i ↦ by
      let u := h1C_pd.isHermitian.eigenvectorBasis i
      have hu_norm : star (u : Fin n → ℝ) ⬝ᵥ (u : Fin n → ℝ) = 1 := by
        have h1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
          h1C_pd.isHermitian.eigenvectorBasis.orthonormal.1 i
        have h2 : ∑ j : Fin n, (u j) ^ 2 = 1 := by
          have hsq := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin n))
          rw [h1, one_pow] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
        simpa [dotProduct, sq] using h2
      have hmul : (1 + C).mulVec (u : Fin n → ℝ) =
          h1C_pd.isHermitian.eigenvalues i • (u : Fin n → ℝ) :=
        h1C_pd.isHermitian.mulVec_eigenvectorBasis i
      have hdot : star (u : Fin n → ℝ) ⬝ᵥ (1 + C).mulVec (u : Fin n → ℝ) =
          h1C_pd.isHermitian.eigenvalues i := by
        rw [hmul, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
      have hCnn : 0 ≤ star (u : Fin n → ℝ) ⬝ᵥ C.mulVec (u : Fin n → ℝ) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 _
      rw [← hdot, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hu_norm]
      linarith
    have hprod_ge : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, h1C_pd.isHermitian.eigenvalues i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        have ha1 := heig_ge a
        nlinarith
    exact hprod_ge Finset.univ
  have hSinv_MB : Sinvᴴ * MB * Sinv = 1 + C := by
    calc Sinvᴴ * MB * Sinv = Sinvᴴ * (MA + (MB - MA)) * Sinv := by rw [add_sub_cancel]
      _ = Sinvᴴ * MA * Sinv + Sinvᴴ * (MB - MA) * Sinv := by
        rw [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + C := by rw [hSinv_conj]
  have hdet_Sinv_sq : Sinv.det ^ 2 * MA.det = 1 := by
    have h1 := congrArg Matrix.det hSinv_conj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    simp only [star_trivial] at h1
    nlinarith
  have hdet_Sinv_pos : 0 < Sinv.det ^ 2 := by nlinarith
  have hdet_MB : Sinv.det ^ 2 * MB.det = (1 + C).det := by
    have h1 := congrArg Matrix.det hSinv_MB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h1
    simp only [star_trivial] at h1
    nlinarith
  nlinarith

/-- Symmetry of the Hessian operator `fderiv ℝ (∇ u) x` for a `C²` function on an open set. -/
lemma isSymmetric_fderiv_gradient_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (fderiv ℝ (∇ u) x).toLinearMap.IsSymmetric := by
  intro v w
  have huAt : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hgrad_eq : ∇ u = fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ u y) := rfl
  have hfg : fderiv ℝ (∇ u) x =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ u) x) := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (huAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
    rw [hgrad_eq]
    let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    exact (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (∇ u) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ u) x a b := fun a b ↦ by
    rw [hfg, ContinuousLinearMap.comp_apply]
    exact InnerProductSpace.toDual_symm_apply
  change ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ = ⟪v, fderiv ℝ (∇ u) x w⟫_ℝ
  rw [hinner v w, real_inner_comm, hinner w v]
  exact huAt.isSymmSndFDerivAt (by norm_num) v w

/-- At a local maximum `x₀` of a `C²` function `g` on an open set, the second derivative is
negative semidefinite: `⟪fderiv ℝ (∇ g) x₀ v, v⟫ ≤ 0`. -/
lemma inner_fderiv_gradient_nonpos_of_isLocalMax {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hmax : IsLocalMax g x₀)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (∇ g) x₀ v, v⟫_ℝ ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ g (x₀ + t • v)
  have hline_cont : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
  have hφ_max : IsLocalMax φ 0 := by
    rw [IsLocalMax, IsMaxFilter] at hmax ⊢
    have h0 : x₀ + (0 : ℝ) • v = x₀ := by simp
    have htend : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝 0) (𝓝 x₀) := by
      simpa [h0] using hline_cont.tendsto (0 : ℝ)
    simpa only [φ, h0] using htend.eventually hmax
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (⟪∇ g (x₀ + t • v), v⟫_ℝ) t := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • v ∈ Ω :=
      (hline_cont.tendsto 0).eventually (by simpa using hΩ.mem_nhds hx₀)
    filter_upwards [hmem] with t ht
    have hdg : HasGradientAt g (∇ g (x₀ + t • v)) (x₀ + t • v) :=
      ((hg.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasGradientAt
    have hdl : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hc := hdg.hasFDerivAt.comp_hasDerivAt t hdl
    exact hc
  have hd1_eq : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ ⟪∇ g (x₀ + t • v), v⟫_ℝ :=
    hd1.mono fun t ht ↦ ht.deriv
  have hd2 : HasDerivAt (deriv φ) ⟪fderiv ℝ (∇ g) x₀ v, v⟫_ℝ 0 := by
    have hgAt : ContDiffAt ℝ 2 g x₀ := hg.contDiffAt (hΩ.mem_nhds hx₀)
    have hgrad_diff : DifferentiableAt ℝ (∇ g) x₀ := by
      change DifferentiableAt ℝ
        (fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ g y)) x₀
      let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      exact (L.differentiableAt (x := fderiv ℝ g x₀)).comp x₀
        ((hgAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num))
    have hdl : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have hgrad_at0 : HasFDerivAt (∇ g) (fderiv ℝ (∇ g) x₀) (x₀ + (0 : ℝ) • v) := by
      simpa using hgrad_diff.hasFDerivAt
    have hcomp := hgrad_at0.comp_hasDerivAt (0 : ℝ) hdl
    have hinner := hcomp.inner ℝ (hasDerivAt_const (0 : ℝ) v)
    simp only [inner_zero_right, zero_add] at hinner
    exact hinner.congr_of_eventuallyEq hd1_eq
  have hd1_zero : deriv φ 0 = 0 := hφ_max.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hd_strict : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv φ t := by
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv φ t - deriv φ 0)) (𝓝[≠] 0)
        (𝓝 ⟪fderiv ℝ (∇ g) x₀ v, v⟫_ℝ) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field] using hd2
    have hlim' : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv φ t - deriv φ 0)) (𝓝[>] 0)
        (𝓝 ⟪fderiv ℝ (∇ g) x₀ v, v⟫_ℝ) :=
      hlim.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
    have hev := hlim'.eventually (lt_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    rw [hd1_zero, sub_zero, inv_mul_eq_div, div_pos_iff_of_pos_right htpos] at ht
    exact ht
  obtain ⟨δ, hδ_pos, hδ_max, hδ_deriv, hδ_diff⟩ :
      ∃ δ > 0, (∀ t ∈ Ioo 0 δ, φ t ≤ φ 0) ∧ (∀ t ∈ Ioo 0 δ, 0 < deriv φ t) ∧
        (∀ t ∈ Icc 0 δ, DifferentiableAt ℝ φ t) := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ≤ φ 0 :=
      nhdsWithin_le_nhds hφ_max
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
      hd1.mono fun t ht ↦ ht.differentiableAt
    obtain ⟨δ₁, hδ₁, hM₁⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and hd_strict)
    obtain ⟨δ₂, hδ₂, hM₂⟩ := Metric.eventually_nhds_iff.mp h2
    refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂), ?_, ?_, ?_⟩
    · intro t ht
      have ht1 : t ∈ ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left _ _)
      exact (hM₁ ⟨ht1, ht.1⟩).1
    · intro t ht
      have ht1 : t ∈ ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left _ _)
      exact (hM₁ ⟨ht1, ht.1⟩).2
    · intro t ht
      refine hM₂ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hδ₂)
  have hcont_Icc : ContinuousOn φ (Icc 0 (δ / 2)) := fun t ht ↦
    (hδ_diff t ⟨ht.1, ht.2.trans (half_lt_self hδ_pos).le⟩).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ φ (Ioo 0 (δ / 2)) := fun t ht ↦
    (hδ_diff t ⟨ht.1.le, ht.2.le.trans (half_lt_self hδ_pos).le⟩).differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ (half_pos hδ_pos) hcont_Icc hdiff_Ioo
  have hc_pos : 0 < deriv φ c := hδ_deriv c ⟨hc.1, hc.2.trans (half_lt_self hδ_pos)⟩
  have hle : φ (δ / 2) ≤ φ 0 := hδ_max (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hslope_le : (φ (δ / 2) - φ 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

end LinearAlgebraHelpers

/-! ### Classical Monge–Ampère comparison principle -/

section ClassicalComparison

variable {n : ℕ}

/-- **Classical Monge–Ampère comparison principle for the Cheng–Yau equation.**
If `u₁, u₂` are continuous on `closure Ω` (with `Ω` bounded open), `C²` and strictly negative on
`Ω`, `u₁` has strictly positive definite Hessian on `Ω`, `u₁ ≤ u₂` on `frontier Ω`, and
`(-u₂ x) ^ (n + 2) * det (D² u₂ x) ≤ (-u₁ x) ^ (n + 2) * det (D² u₁ x)` on `Ω`, then `u₁ ≤ u₂`
everywhere on `closure Ω`. -/
theorem le_of_chengYau_ge_of_le_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc₁ : ContinuousOn u₁ (closure Ω)) (hc₂ : ContinuousOn u₂ (closure Ω))
    (hcd₁ : ContDiffOn ℝ 2 u₁ Ω) (hcd₂ : ContDiffOn ℝ 2 u₂ Ω)
    (hneg₁ : ∀ x ∈ Ω, u₁ x < 0) (hneg₂ : ∀ x ∈ Ω, u₂ x < 0)
    (hpd₁ : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u₁) x v, v⟫_ℝ)
    (hbdry : ∀ z ∈ frontier Ω, u₁ z ≤ u₂ z)
    (hpde : ∀ x ∈ Ω, (-u₂ x) ^ (n + 2) * (fderiv ℝ (∇ u₂) x).det ≤
      (-u₁ x) ^ (n + 2) * (fderiv ℝ (∇ u₁) x).det) :
    ∀ x ∈ closure Ω, u₁ x ≤ u₂ x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁, hgt⟩ := hnot
  have hne : (closure Ω).Nonempty := ⟨x₁, hx₁⟩
  have hcomp : IsCompact (closure Ω) := hbdd.isCompact_closure
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne (hc₁.sub hc₂)
  have hpos : 0 < u₁ x₀ - u₂ x₀ := lt_of_lt_of_le (sub_pos.mpr hgt) (hmax hx₁)
  have hx₀_mem : x₀ ∈ Ω := by
    by_contra hnotΩ
    have hfr : x₀ ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hx₀, hnotΩ⟩
    linarith [hbdry x₀ hfr]
  have hloc : IsLocalMax (fun y ↦ u₁ y - u₂ y) x₀ := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [hΩ.mem_nhds hx₀_mem] with y hy
    exact hmax (subset_closure hy)
  have hgrad_sub : ∇ (fun y ↦ u₁ y - u₂ y) =ᶠ[𝓝 x₀] fun y ↦ ∇ u₁ y - ∇ u₂ y := by
    filter_upwards [hΩ.mem_nhds hx₀_mem] with y hy
    have hd1 := ((hcd₁.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasGradientAt
    have hd2 := ((hcd₂.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)).hasGradientAt
    have hsub : HasGradientAt (fun z ↦ u₁ z - u₂ z) (∇ u₁ y - ∇ u₂ y) y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact hd1.hasFDerivAt.sub hd2.hasFDerivAt
    exact hsub.gradient
  have hfderiv_sub : fderiv ℝ (∇ (fun y ↦ u₁ y - u₂ y)) x₀ =
      fderiv ℝ (∇ u₁) x₀ - fderiv ℝ (∇ u₂) x₀ := by
    rw [hgrad_sub.fderiv_eq]
    let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    have hd1 : DifferentiableAt ℝ (∇ u₁) x₀ :=
      (L.differentiableAt (x := fderiv ℝ u₁ x₀)).comp x₀
        (((hcd₁.contDiffAt (hΩ.mem_nhds hx₀_mem)).fderiv_right (m := (1 : ℕ))
          (by norm_num)).differentiableAt (by norm_num))
    have hd2 : DifferentiableAt ℝ (∇ u₂) x₀ :=
      (L.differentiableAt (x := fderiv ℝ u₂ x₀)).comp x₀
        (((hcd₂.contDiffAt (hΩ.mem_nhds hx₀_mem)).fderiv_right (m := (1 : ℕ))
          (by norm_num)).differentiableAt (by norm_num))
    exact fderiv_sub hd1 hd2
  have hhess_le : ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪fderiv ℝ (∇ u₁) x₀ v, v⟫_ℝ ≤ ⟪fderiv ℝ (∇ u₂) x₀ v, v⟫_ℝ := fun v ↦ by
    have hnp := inner_fderiv_gradient_nonpos_of_isLocalMax hΩ (hcd₁.sub hcd₂) hx₀_mem hloc v
    rw [hfderiv_sub, sub_apply, inner_sub_left] at hnp
    linarith
  have hdet := det_pos_and_le_of_posDef_of_le
    (isSymmetric_fderiv_gradient_of_contDiffOn hΩ hcd₁ hx₀_mem)
    (isSymmetric_fderiv_gradient_of_contDiffOn hΩ hcd₂ hx₀_mem)
    (hpd₁ x₀ hx₀_mem) hhess_le
  have hneg1_pos : 0 < -u₁ x₀ := neg_pos.mpr (hneg₁ x₀ hx₀_mem)
  have hneg_lt : -u₁ x₀ < -u₂ x₀ := by linarith
  have hpow_lt : (-u₁ x₀) ^ (n + 2) < (-u₂ x₀) ^ (n + 2) :=
    pow_lt_pow_left₀ hneg_lt hneg1_pos.le (by omega)
  have hprod_lt :
      (-u₁ x₀) ^ (n + 2) * (fderiv ℝ (∇ u₁) x₀).det <
        (-u₂ x₀) ^ (n + 2) * (fderiv ℝ (∇ u₂) x₀).det := by
    calc (-u₁ x₀) ^ (n + 2) * (fderiv ℝ (∇ u₁) x₀).det
        < (-u₂ x₀) ^ (n + 2) * (fderiv ℝ (∇ u₁) x₀).det :=
          mul_lt_mul_of_pos_right hpow_lt hdet.1
      _ ≤ (-u₂ x₀) ^ (n + 2) * (fderiv ℝ (∇ u₂) x₀).det :=
          mul_le_mul_of_nonneg_left hdet.2 (pow_nonneg (neg_pos.mpr (hneg₂ x₀ hx₀_mem)).le _)
  linarith [hpde x₀ hx₀_mem]

end ClassicalComparison

/-! ### Exact ball barrier -/

section BallBarrier

variable {n : ℕ}

/-- Exact radial solution `y ↦ -R^(-1/(n+1)) √(R² - ‖y - x₀‖²)` of the Cheng–Yau Monge–Ampère
equation `(-w)^(n+2) det (D² w) = 1` on `ball x₀ R` vanishing on `sphere x₀ R`. -/
noncomputable def ballBarrier (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(R ^ (-(1 / ((n : ℝ) + 1)))) * Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)

lemma ballBarrier_apply (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballBarrier x₀ R y = -(R ^ (-(1 / ((n : ℝ) + 1)))) * Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) := rfl

lemma ballBarrier_center (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ballBarrier x₀ R x₀ = -(R ^ ((n : ℝ) / ((n : ℝ) + 1))) := by
  rw [ballBarrier_apply, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq hR.le, neg_mul]
  congr 1
  calc R ^ (-(1 / ((n : ℝ) + 1))) * R
      = R ^ (-(1 / ((n : ℝ) + 1))) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = R ^ (-(1 / ((n : ℝ) + 1)) + 1) := (Real.rpow_add hR _ _).symm
    _ = R ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
        congr 1
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']
        ring

lemma ballBarrier_neg {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ ball x₀ R) : ballBarrier x₀ R y < 0 := by
  have hsub : 0 < R ^ 2 - ‖y - x₀‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - x₀)]
  rw [ballBarrier_apply, neg_mul, neg_lt_zero]
  exact mul_pos (Real.rpow_pos_of_pos hR _) (Real.sqrt_pos.mpr hsub)

lemma ballBarrier_eq_zero_of_mem_sphere {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hy : y ∈ sphere x₀ R) : ballBarrier x₀ R y = 0 := by
  rw [mem_sphere, dist_eq_norm] at hy
  simp [ballBarrier_apply, hy]

lemma continuousOn_ballBarrier (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ContinuousOn (ballBarrier x₀ R) (closedBall x₀ R) := by
  unfold ballBarrier
  fun_prop

lemma contDiffOn_ballBarrier (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ ∞ (ballBarrier x₀ R) (ball x₀ R) := by
  intro y hy
  have hsub : R ^ 2 - ‖y - x₀‖ ^ 2 ≠ 0 := by
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - x₀)]
  have hsub_cd : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀) y :=
    contDiffAt_id.sub contDiffAt_const
  have hnorm_cd : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖z - x₀‖ ^ 2) y := by
    have hinner : (fun z : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖z - x₀‖ ^ 2) =
        fun z ↦ R ^ 2 - ⟪z - x₀, z - x₀⟫_ℝ := by
      ext z; rw [real_inner_self_eq_norm_sq]
    rw [hinner]
    exact contDiffAt_const.sub (hsub_cd.inner ℝ hsub_cd)
  have hsqrt : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (R ^ 2 - ‖z - x₀‖ ^ 2)) y :=
    (Real.contDiffAt_sqrt hsub).comp y hnorm_cd
  exact (contDiffAt_const.mul hsqrt).contDiffWithinAt

private lemma hasFDerivAt_ballQuad (x₀ y : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖z - x₀‖ ^ 2)
      ((-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (y - x₀)) y := by
  have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub (hasFDerivAt_const (𝕜 := ℝ) x₀ y)
    rwa [sub_zero] at h
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z - x₀, z - x₀⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (y - x₀)) y := by
    convert hid.inner ℝ hid using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm]
    ring
  have h2 : (fun z : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖z - x₀‖ ^ 2) =
      fun z ↦ R ^ 2 - ⟪z - x₀, z - x₀⟫_ℝ := by
    ext z; rw [real_inner_self_eq_norm_sq]
  rw [h2]
  convert (hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) y).sub h1 using 1
  ext v; simp [smul_eq_mul]

lemma gradient_ballBarrier {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hy : y ∈ ball x₀ R) :
    ∇ (ballBarrier x₀ R) y =
      (R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)) • (y - x₀) := by
  have hsub : 0 < R ^ 2 - ‖y - x₀‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - x₀)]
  have hq := hasFDerivAt_ballQuad x₀ y R
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)))
      (R ^ 2 - ‖y - x₀‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsub.ne'
  have hcomp := (hsqrt.comp_hasFDerivAt y hq).const_mul (-(R ^ (-(1 / ((n : ℝ) + 1)))))
  have hgrad : HasGradientAt (ballBarrier x₀ R)
      ((R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)) • (y - x₀)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    · ext v; rfl
    · ext v
      change ⟪(R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)) • (y - x₀), v⟫_ℝ = _
      simp only [inner_smul_left, RCLike.conj_to_real, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      have hne : Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
      field_simp [hne]
  exact hgrad.gradient

lemma fderiv_gradient_ballBarrier_apply {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hy : y ∈ ball x₀ R) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (∇ (ballBarrier x₀ R)) y v =
      (R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)) • v +
      (R ^ (-(1 / ((n : ℝ) + 1))) * ⟪y - x₀, v⟫_ℝ /
        (Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)) ^ 3) • (y - x₀) := by
  have hsub : 0 < R ^ 2 - ‖y - x₀‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - x₀)]
  have hsqrt_pos : 0 < Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) := Real.sqrt_pos.mpr hsub
  have hev : ∇ (ballBarrier x₀ R) =ᶠ[𝓝 y] fun z ↦
      (R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖z - x₀‖ ^ 2)) • (z - x₀) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact gradient_ballBarrier hz
  let c : ℝ := R ^ (-(1 / ((n : ℝ) + 1)))
  have hq := hasFDerivAt_ballQuad x₀ y R
  have hinv_sqrt : HasDerivAt (fun t : ℝ ↦ c / Real.sqrt t)
      (-(c / (2 * (Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)) ^ 3))) (R ^ 2 - ‖y - x₀‖ ^ 2) := by
    have hs := (Real.hasDerivAt_sqrt hsub.ne').inv hsqrt_pos.ne'
    have hcm := hs.const_mul c
    have hfun : (fun t : ℝ ↦ c / Real.sqrt t) = fun t ↦ c * (Real.sqrt t)⁻¹ :=
      funext fun t ↦ div_eq_mul_inv c (Real.sqrt t)
    rw [hfun]
    convert hcm using 1
    field_simp [hsqrt_pos.ne']
  have hscalar := hinv_sqrt.comp_hasFDerivAt y hq
  have hvec : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub (hasFDerivAt_const (𝕜 := ℝ) x₀ y)
    rwa [sub_zero] at h
  have htot := hscalar.smul hvec
  rw [hev.fderiv_eq]
  change fderiv ℝ
    (((fun t : ℝ ↦ c / Real.sqrt t) ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖z - x₀‖ ^ 2) •
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x₀)) y v = _
  rw [htot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, Function.comp_apply,
    smul_eq_mul, c]
  congr 1
  congr 1
  field_simp [hsqrt_pos.ne']

lemma inner_fderiv_gradient_ballBarrier_pos {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hy : y ∈ ball x₀ R) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ (∇ (ballBarrier x₀ R)) y v, v⟫_ℝ := by
  have hsub : 0 < R ^ 2 - ‖y - x₀‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - x₀)]
  have hsqrt_pos : 0 < Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) := Real.sqrt_pos.mpr hsub
  have hc_pos : 0 < R ^ (-(1 / ((n : ℝ) + 1))) := Real.rpow_pos_of_pos hR _
  rw [fderiv_gradient_ballBarrier_apply hy v, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have h1 : 0 < R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) * ‖v‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ R ^ (-(1 / ((n : ℝ) + 1))) * ⟪y - x₀, v⟫_ℝ /
      Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) ^ 3 * ⟪y - x₀, v⟫_ℝ := by
    have hmul : R ^ (-(1 / ((n : ℝ) + 1))) * ⟪y - x₀, v⟫_ℝ /
        Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) ^ 3 * ⟪y - x₀, v⟫_ℝ =
      R ^ (-(1 / ((n : ℝ) + 1))) / Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2) ^ 3 * ⟪y - x₀, v⟫_ℝ ^ 2 := by
      ring
    rw [hmul]
    positivity
  linarith

/-- **Exact Cheng–Yau PDE for `ballBarrier`**: on `ball x₀ R`,
`(-ballBarrier x₀ R y) ^ (n + 2) * det (D² (ballBarrier x₀ R) y) = 1`. -/
theorem chengYauPDE_ballBarrier {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hy : y ∈ ball x₀ R) :
    (-ballBarrier x₀ R y) ^ (n + 2) * (fderiv ℝ (∇ (ballBarrier x₀ R)) y).det = 1 := by
  have hsub : 0 < R ^ 2 - ‖y - x₀‖ ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - x₀)]
  let r : ℝ := Real.sqrt (R ^ 2 - ‖y - x₀‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsub
  have hr_sq : r ^ 2 = R ^ 2 - ‖y - x₀‖ ^ 2 := Real.sq_sqrt hsub.le
  let c : ℝ := R ^ (-(1 / ((n : ℝ) + 1)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hR _
  let u : Fin n → ℝ := fun i ↦ (y - x₀) i / r
  have hM : (Matrix.of fun i j : Fin n ↦
      ⟪fderiv ℝ (∇ (ballBarrier x₀ R)) y (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ) =
      (c / r) • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit u) := by
    ext i j
    rw [Matrix.of_apply, fderiv_gradient_ballBarrier_apply hy, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, EuclideanSpace.inner_single_right, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fintype.sum_unique, smul_eq_mul, u, c, r]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, mul_one]; field_simp [hr_pos.ne']
    · simp only [h, ↓reduceIte, mul_zero, zero_add]; field_simp [hr_pos.ne']
  have hdet_eq : (fderiv ℝ (∇ (ballBarrier x₀ R)) y).det =
      (c / r) ^ n * (1 + u ⬝ᵥ u) := by
    rw [det_toLinearMap_eq_matrixDet, hM, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hu_dot : 1 + u ⬝ᵥ u = R ^ 2 / r ^ 2 := by
    have hnorm_sq : ∑ i : Fin n, ((y - x₀) i) ^ 2 = ‖y - x₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hdot : u ⬝ᵥ u = ‖y - x₀‖ ^ 2 / r ^ 2 := by
      simp only [dotProduct, u, ← hnorm_sq, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot]
    field_simp [hr_pos.ne']
    linarith [hr_sq]
  have hneg_w : -ballBarrier x₀ R y = c * r := by
    simp [ballBarrier_apply, c, r]
  have hc_pow : c ^ (2 * n + 2) * R ^ 2 = 1 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc c ^ (2 * n + 2) * R ^ 2
        = (R ^ (-(1 / ((n : ℝ) + 1)))) ^ ((2 * n + 2 : ℕ) : ℝ) * R ^ (2 : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_two]
      _ = R ^ (-(1 / ((n : ℝ) + 1)) * ((2 * n + 2 : ℕ) : ℝ)) * R ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hR.le]
      _ = R ^ (-(1 / ((n : ℝ) + 1)) * ((2 * n + 2 : ℕ) : ℝ) + 2) :=
          (Real.rpow_add hR _ _).symm
      _ = R ^ (0 : ℝ) := by
          congr 1
          push_cast
          field_simp [hpos.ne']
          ring
      _ = 1 := Real.rpow_zero R
  rw [hneg_w, hdet_eq, hu_dot]
  calc (c * r) ^ (n + 2) * ((c / r) ^ n * (R ^ 2 / r ^ 2))
      = c ^ (2 * n + 2) * R ^ 2 * (r ^ (n + 2) / (r ^ n * r ^ 2)) := by
        rw [mul_pow, div_pow]; ring
    _ = 1 * 1 := by
        rw [hc_pow, ← pow_add, div_self (pow_pos hr_pos _).ne']
    _ = 1 := mul_one 1

/-- Comparison with `ballBarrier`: if `u` is a smooth strictly convex negative solution of the
Cheng–Yau PDE on `ball x₀ R` with `u ≤ 0` on `sphere x₀ R`, then `u ≤ ballBarrier x₀ R` on
`closedBall x₀ R`, and in particular `-u x₀ ≥ R^(n/(n+1))`. -/
theorem le_ballBarrier_of_chengYauPDE
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn u (closedBall x₀ R))
    (hcd : ContDiffOn ℝ 2 u (ball x₀ R))
    (hneg : ∀ y ∈ ball x₀ R, u y < 0)
    (hpd : ∀ y ∈ ball x₀ R, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < ⟪fderiv ℝ (∇ u) y v, v⟫_ℝ)
    (hbdry : ∀ z ∈ sphere x₀ R, u z ≤ 0)
    (hpde : ∀ y ∈ ball x₀ R, (-u y) ^ (n + 2) * (fderiv ℝ (∇ u) y).det = 1) :
    ∀ y ∈ closedBall x₀ R, u y ≤ ballBarrier x₀ R y := by
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have hfr : frontier (ball x₀ R) = sphere x₀ R := frontier_ball x₀ hR.ne'
  have hcmp := le_of_chengYau_ge_of_le_frontier isOpen_ball isBounded_ball
    (hcl ▸ hc) (hcl ▸ continuousOn_ballBarrier x₀ R)
    hcd ((contDiffOn_ballBarrier x₀ hR).of_le (by simp))
    hneg (fun y hy ↦ ballBarrier_neg hR hy) hpd
    (fun z hz ↦ by
      rw [hfr] at hz
      rw [ballBarrier_eq_zero_of_mem_sphere hz]
      exact hbdry z hz)
    (fun y hy ↦ by
      rw [chengYauPDE_ballBarrier hR hy, hpde y hy])
  intro y hy
  exact hcmp y (hcl ▸ hy)

theorem neg_ge_rpow_of_ball_subset_chengYauPDE
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn u (closedBall x₀ R))
    (hcd : ContDiffOn ℝ 2 u (ball x₀ R))
    (hneg : ∀ y ∈ ball x₀ R, u y < 0)
    (hpd : ∀ y ∈ ball x₀ R, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < ⟪fderiv ℝ (∇ u) y v, v⟫_ℝ)
    (hbdry : ∀ z ∈ sphere x₀ R, u z ≤ 0)
    (hpde : ∀ y ∈ ball x₀ R, (-u y) ^ (n + 2) * (fderiv ℝ (∇ u) y).det = 1) :
    R ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤ -u x₀ := by
  have hle := le_ballBarrier_of_chengYauPDE hR hc hcd hneg hpd hbdry hpde x₀
    (mem_closedBall_self hR.le)
  rw [ballBarrier_center x₀ hR] at hle
  linarith

end BallBarrier

/-! ### Exact standard-simplex barrier and supporting-simplex barriers -/

section SimplexBarrier

variable {n : ℕ}

/-- The open standard `n`-simplex `{x ∈ ℝⁿ | ∀ i, 0 < x i ∧ ∑ i, x i < 1}`. -/
def openStandardSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 < x i) ∧ ∑ i : Fin n, x i < 1}

@[simp] lemma mem_openStandardSimplex_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openStandardSimplex n ↔ (∀ i : Fin n, 0 < x i) ∧ ∑ i : Fin n, x i < 1 := Iff.rfl

lemma isOpen_openStandardSimplex (n : ℕ) : IsOpen (openStandardSimplex n) := by
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hsum : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, x i := by fun_prop
  exact h1.inter (isOpen_lt hsum continuous_const)

/-- Product of all `n + 1` barycentric coordinates on the standard `n`-simplex:
`(1 - ∑ i, x i) * ∏ i, x i`. -/
def simplexProd (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ∑ i : Fin n, x i) * ∏ i : Fin n, x i

lemma simplexProd_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openStandardSimplex n) :
    0 < simplexProd x :=
  mul_pos (sub_pos.mpr hx.2) (Finset.prod_pos fun i _ ↦ hx.1 i)

lemma simplexProd_nonneg {x : EuclideanSpace ℝ (Fin n)}
    (hx1 : ∀ i : Fin n, 0 ≤ x i) (hx2 : ∑ i : Fin n, x i ≤ 1) :
    0 ≤ simplexProd x :=
  mul_nonneg (sub_nonneg.mpr hx2) (Finset.prod_nonneg fun i _ ↦ hx1 i)

/-- Exact solution `x ↦ -√(n + 1) * ((1 - ∑ i, x i) * ∏ i, x i)^(1/(n + 1))` of the Cheng–Yau
Monge–Ampère equation `(-v)^(n+2) det (D² v) = 1` on `openStandardSimplex n`. -/
noncomputable def simplexBarrier (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.sqrt ((n : ℝ) + 1) * (simplexProd x) ^ (1 / ((n : ℝ) + 1))

lemma simplexBarrier_apply (x : EuclideanSpace ℝ (Fin n)) :
    simplexBarrier x = -Real.sqrt ((n : ℝ) + 1) * (simplexProd x) ^ (1 / ((n : ℝ) + 1)) := rfl

lemma simplexBarrier_neg {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openStandardSimplex n) :
    simplexBarrier x < 0 := by
  rw [simplexBarrier_apply, neg_mul, neg_lt_zero]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (simplexProd_pos hx) _)

lemma simplexBarrier_nonpos {x : EuclideanSpace ℝ (Fin n)}
    (hx1 : ∀ i : Fin n, 0 ≤ x i) (hx2 : ∑ i : Fin n, x i ≤ 1) :
    simplexBarrier x ≤ 0 := by
  rw [simplexBarrier_apply, neg_mul, neg_nonpos]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (simplexProd_nonneg hx1 hx2) _)

lemma simplexBarrier_eq_zero_of_prod_zero {x : EuclideanSpace ℝ (Fin n)} (h0 : simplexProd x = 0) :
    simplexBarrier x = 0 := by
  rw [simplexBarrier_apply, h0, Real.zero_rpow (by positivity), mul_zero]

lemma continuous_simplexBarrier (n : ℕ) : Continuous (simplexBarrier (n := n)) := by
  unfold simplexBarrier simplexProd
  have hprod : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 - ∑ i : Fin n, x i) * ∏ i : Fin n, x i := by fun_prop
  exact continuous_const.mul (hprod.rpow_const fun _ ↦ Or.inr (by positivity))

private lemma simplexBarrier_eq_exp_on {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openStandardSimplex n) :
    simplexBarrier x = -Real.sqrt ((n : ℝ) + 1) *
      Real.exp ((1 / ((n : ℝ) + 1)) *
        (Real.log (1 - ∑ i : Fin n, x i) + ∑ i : Fin n, Real.log (x i))) := by
  rw [simplexBarrier_apply]
  congr 1
  have hx0 : 0 < 1 - ∑ i : Fin n, x i := sub_pos.mpr hx.2
  have hprod : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ ↦ hx.1 i
  rw [Real.rpow_def_of_pos (simplexProd_pos hx), simplexProd,
    Real.log_mul hx0.ne' hprod.ne', Real.log_prod fun i _ ↦ (hx.1 i).ne', mul_comm]

lemma contDiffOn_simplexBarrier (n : ℕ) :
    ContDiffOn ℝ ∞ (simplexBarrier (n := n)) (openStandardSimplex n) := by
  intro x hx
  have hev : simplexBarrier =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin n) ↦
      -Real.sqrt ((n : ℝ) + 1) *
        Real.exp ((1 / ((n : ℝ) + 1)) *
          (Real.log (1 - ∑ i : Fin n, y i) + ∑ i : Fin n, Real.log (y i))) := by
    filter_upwards [(isOpen_openStandardSimplex n).mem_nhds hx] with y hy
    exact simplexBarrier_eq_exp_on hy
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  have hlog0 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.log (1 - ∑ i : Fin n, y i)) x := by
    have hsum : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ∑ i : Fin n, y i) x :=
      contDiffAt_const.sub
        (ContDiffAt.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt)
    exact hsum.log (sub_pos.mpr hx.2).ne'
  have hlogi : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, Real.log (y i)) x :=
    ContDiffAt.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).log (hx.1 i).ne'
  exact contDiffAt_const.mul ((contDiffAt_const.mul (hlog0.add hlogi)).exp)

/-- Auxiliary vector field `i ↦ (x i)⁻¹ - (1 - ∑ k, x k)⁻¹` appearing in `∇ simplexBarrier`. -/
noncomputable def simplexGradDir (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ (x i)⁻¹ - (1 - ∑ k : Fin n, x k)⁻¹

lemma gradient_simplexBarrier {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openStandardSimplex n) :
    ∇ simplexBarrier x = ((1 / ((n : ℝ) + 1)) * simplexBarrier x) • simplexGradDir x := by
  have hev : simplexBarrier =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin n) ↦
      -Real.sqrt ((n : ℝ) + 1) *
        Real.exp ((1 / ((n : ℝ) + 1)) *
          (Real.log (1 - ∑ i : Fin n, y i) + ∑ i : Fin n, Real.log (y i))) := by
    filter_upwards [(isOpen_openStandardSimplex n).mem_nhds hx] with y hy
    exact simplexBarrier_eq_exp_on hy
  have hx0 : 1 - ∑ i : Fin n, x i ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hsum_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ∑ i : Fin n, y i)
      (-(∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i)
        (∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    exact ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).fun_sub hs).congr_fderiv (by simp)
  have hlog0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 - ∑ i : Fin n, y i))
      ((1 - ∑ i : Fin n, x i)⁻¹ • (-(∑ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i))) x :=
    hsum_fderiv.log hx0
  have hlogi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, Real.log (y i))
      (∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.log (hx.1 i).ne'
  have hexp := ((hlog0.fun_add hlogi).const_mul (1 / ((n : ℝ) + 1))).exp.const_mul
    (-Real.sqrt ((n : ℝ) + 1))
  have htot := hexp.congr_of_eventuallyEq hev
  have hgrad : HasGradientAt simplexBarrier
      (((1 / ((n : ℝ) + 1)) * simplexBarrier x) • simplexGradDir x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine htot.congr_fderiv ?_
    ext v
    change _ = ⟪((1 / ((n : ℝ) + 1)) * simplexBarrier x) • simplexGradDir x, v⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, simplexBarrier_eq_exp_on hx]
    have hinner_dir : ⟪simplexGradDir x, v⟫_ℝ =
        ∑ i : Fin n, ((x i)⁻¹ - (1 - ∑ k : Fin n, x k)⁻¹) * v i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [simplexGradDir, mul_comm]
    have hproj : ∀ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i v = v i := fun _ ↦ rfl
    rw [hinner_dir]
    simp only [smul_apply, add_apply, neg_apply, sum_apply, hproj, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  exact hgrad.gradient

lemma fderiv_gradient_simplexBarrier_apply {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openStandardSimplex n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (∇ simplexBarrier) x v) i =
      (1 / ((n : ℝ) + 1)) * (-simplexBarrier x) *
        (v i / (x i) ^ 2 + (∑ k : Fin n, v k) / (1 - ∑ k : Fin n, x k) ^ 2 -
          (1 / ((n : ℝ) + 1)) * ((x i)⁻¹ - (1 - ∑ k : Fin n, x k)⁻¹) *
            ∑ k : Fin n, ((x k)⁻¹ - (1 - ∑ j : Fin n, x j)⁻¹) * v k) := by
  let α : ℝ := 1 / ((n : ℝ) + 1)
  have hev : ∇ simplexBarrier =ᶠ[𝓝 x] fun y ↦ (α * simplexBarrier y) • simplexGradDir y := by
    filter_upwards [(isOpen_openStandardSimplex n).mem_nhds hx] with y hy
    exact gradient_simplexBarrier hy
  have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ α * simplexBarrier y)
      (α • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((α * simplexBarrier x) • simplexGradDir x)) x := by
    have hcd := (contDiffOn_simplexBarrier n).contDiffAt
      ((isOpen_openStandardSimplex n).mem_nhds hx)
    have hdg : HasFDerivAt simplexBarrier
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ simplexBarrier x)) x :=
      (hcd.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
    rw [gradient_simplexBarrier hx] at hdg
    exact hdg.const_mul α
  have hx0 : 1 - ∑ k : Fin n, x k ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hdir_coord : ∀ j : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j)⁻¹ - (1 - ∑ k : Fin n, y k)⁻¹)
        (-((x j) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j -
          ((1 - ∑ k : Fin n, x k) ^ 2)⁻¹ • ∑ k : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    fun j ↦ by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j)⁻¹)
          (-((x j) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
        (hasDerivAt_inv (hx.1 j).ne').comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
      have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ∑ k : Fin n, y k)
          (-(∑ k : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k)) x := by
        have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, y k)
            (∑ k : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k) x :=
          HasFDerivAt.fun_sum fun k _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
        exact ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).fun_sub hs).congr_fderiv (by simp)
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ∑ k : Fin n, y k)⁻¹)
          (((1 - ∑ k : Fin n, x k) ^ 2)⁻¹ • ∑ k : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k) x :=
        ((hasDerivAt_inv hx0).comp_hasFDerivAt x hsum).congr_fderiv (by ext w; simp)
      exact h1.fun_sub h2
  have hdir_pi := hasFDerivAt_pi.mpr hdir_coord
  let eL : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  have hdir : HasFDerivAt simplexGradDir
      (eL.comp (ContinuousLinearMap.pi fun j ↦
        -((x j) ^ 2)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j -
          ((1 - ∑ k : Fin n, x k) ^ 2)⁻¹ • ∑ k : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k)) x :=
    eL.hasFDerivAt.comp x hdir_pi
  have htot := hsc.fun_smul hdir
  rw [hev.fderiv_eq, htot.fderiv]
  have hproj : ∀ k : Fin n, EuclideanSpace.proj (𝕜 := ℝ) k v = v k := fun _ ↦ rfl
  have heL_apply : ∀ g : Fin n → ℝ, (eL g) i = g i := fun _ ↦ rfl
  have hdir_i : (simplexGradDir x) i = (x i)⁻¹ - (1 - ∑ k : Fin n, x k)⁻¹ := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, PiLp.add_apply, PiLp.smul_apply, heL_apply,
    ContinuousLinearMap.pi_apply, sub_apply, sum_apply, hproj, hdir_i,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hinner_dir : ⟪(α * simplexBarrier x) • simplexGradDir x, v⟫_ℝ =
      α * simplexBarrier x * ∑ k : Fin n, ((x k)⁻¹ - (1 - ∑ j : Fin n, x j)⁻¹) * v k := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [simplexGradDir, mul_comm]
  rw [hinner_dir]
  simp only [α, div_eq_mul_inv]
  ring

/-- Strict positive definiteness of the Hessian of `simplexBarrier` on `openStandardSimplex n`. -/
lemma inner_fderiv_gradient_simplexBarrier_pos {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openStandardSimplex n) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ (∇ simplexBarrier) x v, v⟫_ℝ := by
  let α : ℝ := 1 / ((n : ℝ) + 1)
  let x₀ : ℝ := 1 - ∑ k : Fin n, x k
  have hx₀ : 0 < x₀ := sub_pos.mpr hx.2
  let ξ : Fin n → ℝ := fun i ↦ v i / x i
  let w : Fin n → ℝ := fun i ↦ x i / x₀
  have hw_pos : ∀ i, 0 < w i := fun i ↦ div_pos (hx.1 i) hx₀
  let s : ℝ := ∑ i : Fin n, ξ i
  let t : ℝ := ∑ i : Fin n, w i * ξ i
  have hsum_v : ∑ i : Fin n, v i / x₀ = t := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, ξ]; field_simp [(hx.1 i).ne', hx₀.ne']
  have hsum_diff : ∑ i : Fin n, ((x i)⁻¹ - x₀⁻¹) * v i = s - t := by
    rw [← hsum_v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ξ]; field_simp [(hx.1 i).ne', hx₀.ne']
  have hquad : ⟪fderiv ℝ (∇ simplexBarrier) x v, v⟫_ℝ =
      α * (-simplexBarrier x) * ((∑ i : Fin n, ξ i ^ 2 + t ^ 2) - α * (s - t) ^ 2) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm : ∀ i : Fin n,
        (fderiv ℝ (∇ simplexBarrier) x v) i * v i =
          α * (-simplexBarrier x) *
            (ξ i ^ 2 + (w i * ξ i) * t - α * (((x i)⁻¹ - x₀⁻¹) * v i) * (s - t)) := fun i ↦ by
      rw [fderiv_gradient_simplexBarrier_apply hx v i]
      have h2 : (∑ k : Fin n, v k) / x₀ = t := by rw [Finset.sum_div]; exact hsum_v
      have hv_sum : ∑ k : Fin n, v k = x₀ * t := by rw [← h2]; field_simp [hx₀.ne']
      change α * (-simplexBarrier x) *
          (v i / (x i) ^ 2 + (∑ k : Fin n, v k) / x₀ ^ 2 -
            α * ((x i)⁻¹ - x₀⁻¹) * (∑ k : Fin n, ((x k)⁻¹ - x₀⁻¹) * v k)) * v i = _
      rw [hsum_diff, hv_sum]
      simp only [ξ, w]
      field_simp [(hx.1 i).ne', hx₀.ne']
    calc ∑ i : Fin n, (fderiv ℝ (∇ simplexBarrier) x v) i * star (v i)
        = ∑ i : Fin n, (fderiv ℝ (∇ simplexBarrier) x v) i * v i :=
          Finset.sum_congr rfl fun i _ ↦ by simp
      _ = ∑ i : Fin n, α * (-simplexBarrier x) *
            (ξ i ^ 2 + (w i * ξ i) * t - α * (((x i)⁻¹ - x₀⁻¹) * v i) * (s - t)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = α * (-simplexBarrier x) *
            ((∑ i : Fin n, ξ i ^ 2 + (∑ i : Fin n, w i * ξ i) * t) -
              α * (∑ i : Fin n, ((x i)⁻¹ - x₀⁻¹) * v i) * (s - t)) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
      _ = α * (-simplexBarrier x) * ((∑ i : Fin n, ξ i ^ 2 + t ^ 2) - α * (s - t) ^ 2) := by
          rw [hsum_diff]; ring
  have hsos : ((n : ℝ) + 1) * (∑ i : Fin n, ξ i ^ 2 + t ^ 2) - (s - t) ^ 2 =
      ∑ i : Fin n, (ξ i + t) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (ξ i - ξ j) ^ 2 := by
    have h1 : ∑ i : Fin n, (ξ i + t) ^ 2 = ∑ i : Fin n, ξ i ^ 2 + 2 * t * s + (n : ℝ) * t ^ 2 := by
      have hexp : ∀ i : Fin n, (ξ i + t) ^ 2 = ξ i ^ 2 + 2 * t * ξ i + t ^ 2 := fun i ↦ by ring
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, (ξ i - ξ j) ^ 2 =
        2 * (n : ℝ) * ∑ i : Fin n, ξ i ^ 2 - 2 * s ^ 2 := by
      have hexp : ∀ i j : Fin n, (ξ i - ξ j) ^ 2 = ξ i ^ 2 - 2 * ξ i * ξ j + ξ j ^ 2 :=
        fun i j ↦ by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, s]
      ring
    rw [h1, h2]; ring
  have hstrict : 0 < ((n : ℝ) + 1) * (∑ i : Fin n, ξ i ^ 2 + t ^ 2) - (s - t) ^ 2 := by
    rw [hsos]
    have hsq1 : 0 ≤ ∑ i : Fin n, (ξ i + t) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (ξ i - ξ j) ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    by_contra hle
    push Not at hle
    have hz1 : ∑ i : Fin n, (ξ i + t) ^ 2 = 0 := by linarith
    have hall : ∀ i : Fin n, ξ i + t = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (ξ j + t)).mp hz1 i
        (Finset.mem_univ i))
    have ht_eq : t * (1 + ∑ i : Fin n, w i) = 0 := by
      have h1 : t = -(t * ∑ i : Fin n, w i) := by
        calc t = ∑ i : Fin n, w i * ξ i := rfl
          _ = ∑ i : Fin n, -(t * w i) := Finset.sum_congr rfl fun i _ ↦ by
              rw [show ξ i = -t by linarith [hall i]]; ring
          _ = -(t * ∑ i : Fin n, w i) := by rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    have hw_sum_pos : 0 < 1 + ∑ i : Fin n, w i := by
      have : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ ↦ (hw_pos i).le
      linarith
    have ht0 : t = 0 := (mul_eq_zero.mp ht_eq).resolve_right hw_sum_pos.ne'
    apply hv; ext i
    exact (div_eq_zero_iff.mp (show v i / x i = 0 by linarith [hall i])).resolve_right (hx.1 i).ne'
  rw [hquad]
  have hbr : 0 < (∑ i : Fin n, ξ i ^ 2 + t ^ 2) - α * (s - t) ^ 2 := by
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ((n : ℝ) + 1) * ((∑ i : Fin n, ξ i ^ 2 + t ^ 2) - α * (s - t) ^ 2) =
        ((n : ℝ) + 1) * (∑ i : Fin n, ξ i ^ 2 + t ^ 2) - (s - t) ^ 2 := by
      simp only [α]; field_simp [hnp.ne']
    nlinarith
  exact mul_pos (mul_pos (by positivity) (neg_pos.mpr (simplexBarrier_neg hx))) hbr

/-- **Exact Cheng–Yau PDE for `simplexBarrier`**: on `openStandardSimplex n`,
`(-simplexBarrier x) ^ (n + 2) * det (D² (simplexBarrier) x) = 1`. -/
theorem chengYauPDE_simplexBarrier {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openStandardSimplex n) :
    (-simplexBarrier x) ^ (n + 2) * (fderiv ℝ (∇ simplexBarrier) x).det = 1 := by
  let α : ℝ := 1 / ((n : ℝ) + 1)
  let x₀ : ℝ := 1 - ∑ k : Fin n, x k
  have hx₀ : 0 < x₀ := sub_pos.mpr hx.2
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let c : ℝ := α * (-simplexBarrier x)
  let w : Fin n → ℝ := fun i ↦ x i / x₀
  let z : Fin n → ℝ := fun i ↦ 1 - w i
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ x i
  let H : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      ⟪fderiv ℝ (∇ simplexBarrier) x (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun i a ↦ if a = 0 then w i else -α * z i
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    Matrix.of fun a j ↦ if a = 0 then w j else z j
  have hDHD : D * H * D = c • (1 + U * V) := by
    ext i j
    simp only [D, H, U, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.isValue, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    rw [fderiv_gradient_simplexBarrier_apply hx (EuclideanSpace.single j 1) i]
    have hsum1 : ∑ k : Fin n, (EuclideanSpace.single j (1 : ℝ)) k = 1 := by
      simp [EuclideanSpace.single]
    have hsum2 : ∑ k : Fin n, ((x k)⁻¹ - (1 - ∑ m : Fin n, x m)⁻¹) *
        (EuclideanSpace.single j (1 : ℝ)) k = (x j)⁻¹ - x₀⁻¹ := by
      have hterm : ∀ k : Fin n, ((x k)⁻¹ - (1 - ∑ m : Fin n, x m)⁻¹) *
          (EuclideanSpace.single j (1 : ℝ)) k =
          if k = j then (x j)⁻¹ - x₀⁻¹ else 0 := fun k ↦ by
        simp only [EuclideanSpace.single, x₀]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
      simp
    rw [hsum1, hsum2]
    change x i * (c * ((EuclideanSpace.single j (1 : ℝ)) i / x i ^ 2 + 1 / x₀ ^ 2 -
        α * ((x i)⁻¹ - x₀⁻¹) * ((x j)⁻¹ - x₀⁻¹))) * x j =
      c * ((if i = j then 1 else 0) + (w i * w j + -α * z i * z j))
    simp only [EuclideanSpace.single, w, z]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, PiLp.ofLp_single, Pi.single_eq_same]
      field_simp [(hx.1 i).ne', hx₀.ne']; ring
    · simp only [hij, ↓reduceIte, PiLp.ofLp_single, Pi.single_eq_of_ne hij]
      field_simp [(hx.1 i).ne', (hx.1 j).ne', hx₀.ne']; ring
  have hdet_1UV : (1 + U * V).det = α / x₀ ^ 2 := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
    let W : ℝ := ∑ i : Fin n, w i
    let Q : ℝ := ∑ i : Fin n, w i ^ 2
    have hW1 : 1 + W = x₀⁻¹ := by
      have hsum : W = (∑ i : Fin n, x i) / x₀ := by simp only [W, w, Finset.sum_div]
      have h1 : x₀ + ∑ i : Fin n, x i = 1 := by simp [x₀]
      rw [hsum, one_add_div hx₀.ne', h1, one_div]
    have h00 : (1 + V * U : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 + Q := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, U, V, Matrix.of_apply,
        ↓reduceIte, Q, sq]
    have h01 : (1 + V * U : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -α * (W - Q) := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, U, V, Matrix.of_apply,
        Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, zero_add]
      have hterm : ∀ i : Fin n, w i * (-α * z i) = -α * (w i - w i ^ 2) := fun i ↦ by
        simp only [z]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h10 : (1 + V * U : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = W - Q := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, U, V, Matrix.of_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, zero_add]
      have hterm : ∀ i : Fin n, z i * w i = w i - w i ^ 2 := fun i ↦ by simp only [z]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]
    have h11 : (1 + V * U : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 - α * ((n : ℝ) - 2 * W + Q) := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, U, V, Matrix.of_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte]
      have hterm : ∀ i : Fin n, z i * (-α * z i) = -α * (1 - 2 * w i + w i ^ 2) := fun i ↦ by
        simp only [z]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
      ring
    rw [h00, h01, h10, h11]
    have hαn : 1 - α * (n : ℝ) = α := by simp only [α]; field_simp [hnp.ne']; ring
    calc (1 + Q) * (1 - α * ((n : ℝ) - 2 * W + Q)) - (-α * (W - Q)) * (W - Q)
        = (1 + Q) * ((1 - α * (n : ℝ)) + α * (2 * W - Q)) + α * (W - Q) ^ 2 := by ring
      _ = (1 + Q) * (α + α * (2 * W - Q)) + α * (W - Q) ^ 2 := by rw [hαn]
      _ = α * (1 + W) ^ 2 := by ring
      _ = α / x₀ ^ 2 := by rw [hW1, inv_pow, div_eq_mul_inv]
  have hdet_D : D.det = ∏ i : Fin n, x i := Matrix.det_diagonal
  have hdet_H : H.det = c ^ n * α / (simplexProd x) ^ 2 := by
    have h1 := congrArg Matrix.det hDHD
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hdet_1UV, hdet_D] at h1
    have hprod_ne : (∏ i : Fin n, x i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hx.1 i).ne'
    have h2 : H.det * (simplexProd x) ^ 2 = c ^ n * α := by
      have hsp : simplexProd x = x₀ * ∏ i : Fin n, x i := rfl
      rw [hsp, mul_pow]
      have h3 : (∏ i : Fin n, x i) * H.det * (∏ i : Fin n, x i) * x₀ ^ 2 = c ^ n * α := by
        rw [h1]; field_simp [hx₀.ne']
      linear_combination h3
    rw [eq_div_iff (pow_pos (simplexProd_pos hx) 2).ne']
    exact h2
  have hneg_pow : (-simplexBarrier x) ^ (2 * n + 2) =
      ((n : ℝ) + 1) ^ (n + 1) * (simplexProd x) ^ 2 := by
    have hsp_pos : 0 < simplexProd x := simplexProd_pos hx
    have hneg : -simplexBarrier x = Real.sqrt ((n : ℝ) + 1) * (simplexProd x) ^ α := by
      simp [simplexBarrier_apply, α]
    rw [hneg, mul_pow]
    have h1 : (Real.sqrt ((n : ℝ) + 1)) ^ (2 * n + 2) = ((n : ℝ) + 1) ^ (n + 1) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, Real.sq_sqrt hnp.le]
    have h2 : ((simplexProd x) ^ α) ^ (2 * n + 2) = (simplexProd x) ^ 2 := by
      calc ((simplexProd x) ^ α) ^ (2 * n + 2)
          = ((simplexProd x) ^ α) ^ ((2 * n + 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (simplexProd x) ^ (α * ((2 * n + 2 : ℕ) : ℝ)) :=
            (Real.rpow_mul hsp_pos.le _ _).symm
        _ = (simplexProd x) ^ (2 : ℝ) := by
            congr 1; simp only [α]; push_cast; field_simp [hnp.ne']
        _ = (simplexProd x) ^ 2 := Real.rpow_two _
    rw [h1, h2]
  rw [det_toLinearMap_eq_matrixDet, show (Matrix.of fun i j : Fin n ↦
      ⟪fderiv ℝ (∇ simplexBarrier) x (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ) = H from rfl, hdet_H]
  calc (-simplexBarrier x) ^ (n + 2) * (c ^ n * α / simplexProd x ^ 2)
      = α ^ (n + 1) * (-simplexBarrier x) ^ (2 * n + 2) / simplexProd x ^ 2 := by
        simp only [c, mul_pow]
        rw [show 2 * n + 2 = (n + 2) + n by omega, pow_add, pow_succ]
        ring
    _ = α ^ (n + 1) * (((n : ℝ) + 1) ^ (n + 1) * simplexProd x ^ 2) / simplexProd x ^ 2 := by
        rw [hneg_pow]
    _ = (α * ((n : ℝ) + 1)) ^ (n + 1) * (simplexProd x ^ 2 / simplexProd x ^ 2) := by
        rw [mul_pow]; ring
    _ = 1 := by
        rw [show α * ((n : ℝ) + 1) = 1 by simp only [α]; field_simp [hnp.ne'],
          div_self (pow_pos (simplexProd_pos hx) 2).ne']
        simp

/-- **Supporting-simplex barrier at any boundary point of a bounded open convex domain.**
For `n ≥ 1`, any bounded open convex set `Ω ⊆ ℝⁿ`, and any boundary point `z ∈ frontier Ω`,
there exists a continuous function `v : ℝⁿ → ℝ` that is `C^∞`, negative, strictly convex, and
solves the Cheng–Yau PDE `(-v)^(n+2) det(D²v) = 1` on `Ω`, satisfies `v ≤ 0` on `closure Ω`,
and vanishes at `z` (`v z = 0`). -/
theorem exists_supportingSimplex_barrier (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v ∧
      ContDiffOn ℝ ∞ v Ω ∧
      (∀ x ∈ Ω, v x < 0) ∧
      (∀ x ∈ closure Ω, v x ≤ 0) ∧
      v z = 0 ∧
      (∀ x ∈ Ω, ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → 0 < ⟪fderiv ℝ (∇ v) x w, w⟫_ℝ) ∧
      (∀ x ∈ Ω, (-v x) ^ (n + 2) * (fderiv ℝ (∇ v) x).det = 1) := by
  have hz_not_mem : z ∉ Ω := by
    rw [frontier, hΩ_open.interior_eq] at hz; exact hz.2
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hΩ_conv hΩ_open hz_not_mem
  let u₀ : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ
  have hu₀_inner : ∀ x ∈ Ω, 0 < ⟪u₀, x - z⟫_ℝ := fun x hx ↦ by
    have hlt := hℓ x hx
    have hlin : ⟪u₀, x - z⟫_ℝ = ℓ x - ℓ z := by
      change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ, x - z⟫_ℝ = _
      rw [InnerProductSpace.toDual_symm_apply, map_sub]
    linarith
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball z
  let M : ℝ := max R₀ 1 + 1
  have hM_pos : 0 < M := by positivity
  have hM_lt : ∀ x ∈ Ω, ‖x - z‖ < M := fun x hx ↦ by
    have h1 : ‖x - z‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hR₀ hx
    linarith [le_max_left R₀ 1]
  have hM_le_cl : ∀ x ∈ closure Ω, ‖x - z‖ ≤ M := fun x hx ↦ by
    have hsub : Ω ⊆ closedBall z M := fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact (hM_lt y hy).le
    simpa [mem_closedBall, dist_eq_norm] using closure_minimal hsub isClosed_closedBall hx
  by_cases hΩ_ne : Ω.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hΩ_ne
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by have := hu₀_inner x₁ hx₁; simp [h0] at this
    let u : EuclideanSpace ℝ (Fin n) := ‖u₀‖⁻¹ • u₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
    have hu_pos : ∀ x ∈ Ω, 0 < ⟪u, x - z⟫_ℝ := fun x hx ↦ by
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀_ne)) (hu₀_inner x hx)
    have hu_nonneg_cl : ∀ x ∈ closure Ω, 0 ≤ ⟪u, x - z⟫_ℝ := fun x hx ↦ by
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪u, y - z⟫_ℝ := by fun_prop
      exact closure_minimal (fun y hy ↦ (hu_pos y hy).le) (isClosed_le continuous_const hcont) hx
    let i₀ : Fin n := ⟨0, hn⟩
    have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ u) := by
      refine ⟨fun _ ↦ hu_norm, fun ⟨i, hi⟩ ⟨j, hj⟩ hne ↦ ?_⟩
      simp only [mem_singleton_iff] at hi hj
      exact (hne (Subtype.ext (hi.trans hj.symm))).elim
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b i₀ = u := hb i₀ rfl
    let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
    have hQclm : ∀ y : EuclideanSpace ℝ (Fin n), Q.toContinuousLinearMap y = Q y := fun _ ↦ rfl
    have hQsclm : ∀ y : EuclideanSpace ℝ (Fin n), Q.symm.toContinuousLinearMap y = Q.symm y :=
      fun _ ↦ rfl
    have hQ0 : ∀ y : EuclideanSpace ℝ (Fin n), Q y i₀ = ⟪u, y⟫_ℝ := fun y ↦ by
      change b.repr y i₀ = ⟪u, y⟫_ℝ
      rw [OrthonormalBasis.repr_apply_apply, hb0]
    let s : ℝ := ((2 * (n : ℝ) + 2) * M)⁻¹
    have hs_pos : 0 < s := by positivity
    have hsM : s * M = 1 / (2 * (n : ℝ) + 2) := by simp only [s]; field_simp [hM_pos.ne']
    let a : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if i = i₀ then 0 else 1 / (2 * (n : ℝ) + 2)
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ s • Q (x - z) + a
    let c : ℝ := s ^ (-(n : ℝ) / ((n : ℝ) + 1))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hs_pos _
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c * simplexBarrier (Φ x)
    have hcoord_le : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n), |Q y i| ≤ ‖y‖ := fun y i ↦ by
      calc |Q y i| = ‖Q y i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Q y‖ := PiLp.norm_apply_le (Q y) i
        _ = ‖y‖ := Q.norm_map y
    have hsum_a : ∑ i : Fin n, a i = ((n : ℝ) - 1) / (2 * (n : ℝ) + 2) := by
      have ha_eq : ∀ i : Fin n, a i = if i = i₀ then 0 else 1 / (2 * (n : ℝ) + 2) := fun _ ↦ rfl
      simp only [ha_eq, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul]
      have hcard_ne : (Finset.univ.filter fun i : Fin n ↦ ¬i = i₀).card = n - 1 := by
        have h1 : (Finset.univ.filter fun i : Fin n ↦ ¬i = i₀) = Finset.univ.erase i₀ := by
          ext i; simp [Finset.mem_erase]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      rw [hcard_ne, Nat.cast_sub hn, Nat.cast_one]; ring
    have hΦ_sum_lt : ∀ x : EuclideanSpace ℝ (Fin n), ‖x - z‖ ≤ M → ∑ i : Fin n, Φ x i < 1 :=
      fun x hxM ↦ by
        have hsum_Φ : ∑ i : Fin n, Φ x i = ∑ i : Fin n, a i + s * ∑ i : Fin n, Q (x - z) i := by
          simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          ring
        rw [hsum_Φ, hsum_a]
        have hsum_Q : ∑ i : Fin n, Q (x - z) i ≤ (n : ℝ) * M := by
          calc ∑ i : Fin n, Q (x - z) i
              ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦
                (le_abs_self _).trans ((hcoord_le (x - z) i).trans hxM)
            _ = (n : ℝ) * M := by simp
        have h1 : s * ∑ i : Fin n, Q (x - z) i ≤ (n : ℝ) / (2 * (n : ℝ) + 2) := by
          calc s * ∑ i : Fin n, Q (x - z) i ≤ s * ((n : ℝ) * M) :=
                mul_le_mul_of_nonneg_left hsum_Q hs_pos.le
            _ = (n : ℝ) * (s * M) := by ring
            _ = (n : ℝ) / (2 * (n : ℝ) + 2) := by rw [hsM]; ring
        have h2 : ((n : ℝ) - 1) / (2 * (n : ℝ) + 2) + (n : ℝ) / (2 * (n : ℝ) + 2) < 1 := by
          rw [← add_div, div_lt_one (by positivity)]; linarith
        linarith
    have hΦ_maps : ∀ x ∈ Ω, Φ x ∈ openStandardSimplex n := fun x hx ↦ by
      refine ⟨fun i ↦ ?_, hΦ_sum_lt x (hM_lt x hx).le⟩
      by_cases hi : i = i₀
      · subst hi
        change 0 < s * Q (x - z) i₀ + a i₀
        rw [hQ0 (x - z), show a i₀ = 0 by simp [a], add_zero]
        exact mul_pos hs_pos (hu_pos x hx)
      · change 0 < s * Q (x - z) i + a i
        rw [show a i = 1 / (2 * (n : ℝ) + 2) by simp [a, hi]]
        have hbound : -M < Q (x - z) i := by
          have := abs_le.mp (hcoord_le (x - z) i); linarith [hM_lt x hx]
        nlinarith [hsM]
    have hΦ_cl : ∀ x ∈ closure Ω, (∀ i : Fin n, 0 ≤ Φ x i) ∧ ∑ i : Fin n, Φ x i ≤ 1 :=
      fun x hx ↦ by
        refine ⟨fun i ↦ ?_, (hΦ_sum_lt x (hM_le_cl x hx)).le⟩
        by_cases hi : i = i₀
        · subst hi
          change 0 ≤ s * Q (x - z) i₀ + a i₀
          rw [hQ0 (x - z), show a i₀ = 0 by simp [a], add_zero]
          exact mul_nonneg hs_pos.le (hu_nonneg_cl x hx)
        · change 0 ≤ s * Q (x - z) i + a i
          rw [show a i = 1 / (2 * (n : ℝ) + 2) by simp [a, hi]]
          have hbound : -M ≤ Q (x - z) i := by
            have := abs_le.mp (hcoord_le (x - z) i); linarith [hM_le_cl x hx]
          nlinarith [hsM]
    have hΦ_fderiv : ∀ x : EuclideanSpace ℝ (Fin n),
        HasFDerivAt Φ (s • Q.toContinuousLinearMap) x := fun x ↦ by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        ((hasFDerivAt_id (𝕜 := ℝ) x).fun_sub (hasFDerivAt_const (𝕜 := ℝ) z x)).congr_fderiv
          (by simp)
      have hQcomp : HasFDerivAt (fun y ↦ Q (y - z)) Q.toContinuousLinearMap x :=
        (Q.toContinuousLinearMap.hasFDerivAt.comp x hsub).congr_fderiv (by ext w; simp)
      exact ((hQcomp.const_smul s).fun_add (hasFDerivAt_const (𝕜 := ℝ) a x)).congr_fderiv
        (by ext w; simp)
    have hgrad_v : ∀ x ∈ Ω, ∇ v x = (c * s) • Q.symm (∇ simplexBarrier (Φ x)) := fun x hx ↦ by
      have hcd := (contDiffOn_simplexBarrier n).contDiffAt
        ((isOpen_openStandardSimplex n).mem_nhds (hΦ_maps x hx))
      have hdg : HasFDerivAt simplexBarrier
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ simplexBarrier (Φ x)))
          (Φ x) :=
        (hcd.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
      have hcomp := (hdg.comp x (hΦ_fderiv x)).const_mul c
      have hgv : HasGradientAt v ((c * s) • Q.symm (∇ simplexBarrier (Φ x))) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine hcomp.congr_fderiv ?_
        ext w
        change _ = ⟪(c * s) • Q.symm (∇ simplexBarrier (Φ x)), w⟫_ℝ
        simp only [inner_smul_left, RCLike.conj_to_real, smul_apply,
          ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
          inner_smul_right, hQclm]
        rw [← Q.inner_map_map (Q.symm (∇ simplexBarrier (Φ x))) w, Q.apply_symm_apply]
        ring
      exact hgv.gradient
    have hfderiv_v : ∀ x ∈ Ω,
        fderiv ℝ (∇ v) x =
          (c * s ^ 2) • (Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ simplexBarrier) (Φ x)).comp Q.toContinuousLinearMap)) := fun x hx ↦ by
      have hev : ∇ v =ᶠ[𝓝 x] fun y ↦ (c * s) • Q.symm (∇ simplexBarrier (Φ y)) := by
        filter_upwards [hΩ_open.mem_nhds hx] with y hy
        exact hgrad_v y hy
      have hdg_diff : DifferentiableAt ℝ (∇ simplexBarrier) (Φ x) := by
        let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
        have hcd := (contDiffOn_simplexBarrier n).contDiffAt
          ((isOpen_openStandardSimplex n).mem_nhds (hΦ_maps x hx))
        exact (L.differentiableAt (x := fderiv ℝ simplexBarrier (Φ x))).comp (Φ x)
          ((hcd.fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt (by simp))
      have h1 := hdg_diff.hasFDerivAt.comp x (hΦ_fderiv x)
      have h2 := (Q.symm.toContinuousLinearMap.hasFDerivAt.comp x h1).const_smul (c * s)
      rw [hev.fderiv_eq]
      change fderiv ℝ ((c * s) • (Q.symm.toContinuousLinearMap ∘ ∇ simplexBarrier ∘ Φ)) x = _
      rw [h2.fderiv]
      ext w i
      simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul,
        PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨v, (continuous_simplexBarrier n).comp (by fun_prop) |>.const_mul c, ?_,
      fun x hx ↦ mul_neg_of_pos_of_neg hc_pos (simplexBarrier_neg (hΦ_maps x hx)),
      fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos hc_pos.le
        (simplexBarrier_nonpos (hΦ_cl x hx).1 (hΦ_cl x hx).2),
      ?_, fun x hx w hw ↦ ?_, fun x hx ↦ ?_⟩
    · have hΦ_cd : ContDiff ℝ ∞ Φ :=
        ((Q.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul s).add
          contDiff_const
      exact contDiffOn_const.mul ((contDiffOn_simplexBarrier n).comp hΦ_cd.contDiffOn hΦ_maps)
    · have hΦz : Φ z = a := by simp [Φ]
      have hprod0 : simplexProd a = 0 := by
        unfold simplexProd
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [a]), mul_zero]
      simp [v, hΦz, simplexBarrier_eq_zero_of_prod_zero hprod0]
    · rw [hfderiv_v x hx]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_left, RCLike.conj_to_real,
        hQclm, hQsclm]
      rw [← Q.inner_map_map (Q.symm _) w, Q.apply_symm_apply]
      have hQw_ne : Q w ≠ 0 := fun h0 ↦ hw (Q.injective (by simpa using h0))
      exact mul_pos (mul_pos hc_pos (sq_pos_of_pos hs_pos))
        (inner_fderiv_gradient_simplexBarrier_pos (hΦ_maps x hx) hQw_ne)
    · rw [hfderiv_v x hx]
      have hdet_conj :
          (Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ simplexBarrier) (Φ x)).comp Q.toContinuousLinearMap)).det =
          (fderiv ℝ (∇ simplexBarrier) (Φ x)).det := by
        let T := (fderiv ℝ (∇ simplexBarrier) (Φ x)).toLinearMap
        change LinearMap.det (Q.symm.toLinearEquiv.toLinearMap.comp
          (T.comp Q.toLinearEquiv.toLinearMap)) = LinearMap.det T
        rw [LinearMap.det_comp, LinearMap.det_comp]
        have hQinv : LinearMap.det Q.symm.toLinearEquiv.toLinearMap *
            LinearMap.det Q.toLinearEquiv.toLinearMap = 1 := by
          rw [← LinearMap.det_comp]
          have h1 : Q.symm.toLinearEquiv.toLinearMap.comp Q.toLinearEquiv.toLinearMap =
              LinearMap.id := by ext y; simp
          rw [h1, LinearMap.det_id]
        linear_combination (LinearMap.det T) * hQinv
      have hdet_v : (fderiv ℝ (∇ v) x).det =
          (c * s ^ 2) ^ n * (fderiv ℝ (∇ simplexBarrier) (Φ x)).det := by
        rw [hfderiv_v x hx]
        change LinearMap.det ((c * s ^ 2) • _) = _
        rw [LinearMap.det_smul, finrank_euclideanSpace_fin]
        exact congrArg ((c * s ^ 2) ^ n * ·) hdet_conj
      rw [← hfderiv_v x hx, hdet_v]
      have hcs : c ^ (2 * n + 2) * s ^ (2 * n) = 1 := by
        have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc c ^ (2 * n + 2) * s ^ (2 * n)
            = (s ^ (-(n : ℝ) / ((n : ℝ) + 1))) ^ ((2 * n + 2 : ℕ) : ℝ) *
                s ^ ((2 * n : ℕ) : ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_natCast]
          _ = s ^ (-(n : ℝ) / ((n : ℝ) + 1) * ((2 * n + 2 : ℕ) : ℝ)) *
                s ^ ((2 * n : ℕ) : ℝ) := by rw [← Real.rpow_mul hs_pos.le]
          _ = s ^ (-(n : ℝ) / ((n : ℝ) + 1) * ((2 * n + 2 : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ)) :=
              (Real.rpow_add hs_pos _ _).symm
          _ = s ^ (0 : ℝ) := by congr 1; push_cast; field_simp [hnp.ne']; ring
          _ = 1 := Real.rpow_zero s
      have hpde := chengYauPDE_simplexBarrier (hΦ_maps x hx)
      calc (-v x) ^ (n + 2) * ((c * s ^ 2) ^ n * (fderiv ℝ (∇ simplexBarrier) (Φ x)).det)
          = (c ^ (2 * n + 2) * s ^ (2 * n)) *
              ((-simplexBarrier (Φ x)) ^ (n + 2) *
                (fderiv ℝ (∇ simplexBarrier) (Φ x)).det) := by
            simp only [v, mul_pow]
            rw [show 2 * n + 2 = (n + 2) + n by omega, pow_add, ← pow_mul]; ring
        _ = 1 := by rw [hcs, hpde, mul_one]
  · rw [Set.not_nonempty_iff_eq_empty] at hΩ_ne
    subst hΩ_ne; simp at hz

end SimplexBarrier

end TauCeti
