module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone

import PaperLib.Geometry.AffineDifferentialGeometry.RadialHomeomorphism
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Alternating.Curry
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper

/-!
# Radial-Graph Diffeomorphism and Monge–Ampère Uniqueness for Hyperbolic Affine Spheres

Pure-proof under standard Lean axioms of geometric uniqueness (`Set.range f₁ = Set.range f₂`) for
Blaschke-normalized
hyperbolic affine spheres of equal curvature parameter `lam > 0` asymptotic to the same sharp open
convex cone `C ⊆ V`.

## Proof strategy

1. Fix a dual functional `φ₀ ∈ openDualCone C` and affine hyperplane slice `Ω ⊆ ℝⁿ` modeling
   `C ∩ {φ₀ = 1}`.
2. Show the radial projection `proj : M → Ω` has injective differential everywhere (via `ν(df) = 0`
   and `ν(f) = lam⁻¹`), hence is a `C^∞` local diffeomorphism by the manifold inverse function
   theorem, and is proper over `Ω` (via `isProperMap_asymptoticProj`), hence a covering map.
3. Since `Ω` is convex, lift the identity on `Ω` through any basepoint `p₀ : M` to obtain a smooth
   global section `s : Ω → M` with radial-graph potential `u(x) = -(φ₀ (f (s x)))⁻¹ < 0`,
   continuously extending by `0` to `frontier Ω`.
4. Differentiate `u(x) • f(s x) = -(v₀ + A x)` twice and pair with the conormal `ν(s x)` to obtain
   the exact Hessian identity `D²u(x) = lam * (-u(x)) * g_s(x)` and Monge–Ampère determinant
   equation `det(D²u(x)) = κ² * lam^(n + 2) * (-u(x))^(-(n + 2))` from Blaschke normalization.
5. Apply the elliptic maximum principle (via the second-derivative test and Löwner monotonicity
   `det A ≤ det (A + D)` for `A > 0`, `D ≥ 0`) on `closure Ω` to conclude `u₁ = u₂` on `Ω`,
   yielding `Set.range f₁ = Set.range f₂`.

## Main declarations

- `TauCeti.cheng_yau_uniqueness_range_of_radialGraph`: proved under standard Lean axioms,
  geometric uniqueness theorem for
  Blaschke-normalized hyperbolic affine spheres asymptotic to a sharp open convex cone.
-/

@[expose] public section

open Bornology Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix Submodule

namespace TauCeti

/-! ### Section 1: Determinant monotonicity and alternating volume identities -/

section LinearAlgebraHelpers

/-- Löwner monotonicity of the determinant: if `A` is symmetric positive definite and `D` is
symmetric positive semidefinite, then `A.det ≤ (A + D).det`. -/
private lemma det_le_det_add_of_posDef_posSemidef {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hD : D.PosSemidef) : A.det ≤ (A + D).det := by
  let hAh : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hAh.eigenvectorUnitary
  let ev : Fin n → ℝ := hAh.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i ↦ hA.eigenvalues_pos i
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (ev i))⁻¹
  let Q : Matrix (Fin n) (Fin n) ℝ := U * S
  have hU_diag : Uᵀ * A * U = Matrix.diagonal ev := by
    have hspec := hAh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hspec
  have hS_tr : Sᵀ = S := Matrix.diagonal_transpose _
  have hQAQ : Qᵀ * A * Q = 1 := by
    calc Qᵀ * A * Q = Sᵀ * (Uᵀ * A * U) * S := by
          simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S * Matrix.diagonal ev * S := by rw [hS_tr, hU_diag]
      _ = Matrix.diagonal fun i ↦ (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ := by
          simp [S, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1; funext i
          calc (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹
              = ev i * ((Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹) := by ring
            _ = ev i * (Real.sqrt (ev i) * Real.sqrt (ev i))⁻¹ := by rw [mul_inv]
            _ = ev i * (ev i)⁻¹ := by rw [Real.mul_self_sqrt (hev_pos i).le]
            _ = 1 := mul_inv_cancel₀ (hev_pos i).ne'
  have hdetA_pos : 0 < A.det := by
    rw [hAh.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ ↦ by simpa [ev] using hev_pos i
  have hdetQ_sq : Q.det ^ 2 * A.det = 1 := by
    have h1 := congrArg Matrix.det hQAQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    linarith [sq Q.det]
  let M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * D * Q
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same Q
  let hMh : M.IsHermitian := hM.isHermitian
  let Vm : Matrix (Fin n) (Fin n) ℝ := hMh.eigenvectorUnitary
  let μ : Fin n → ℝ := hMh.eigenvalues
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ hM.eigenvalues_nonneg i
  have hVm_star : (star Vm : Matrix (Fin n) (Fin n) ℝ) = Vmᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hVm_mul : Vm * Vmᵀ = 1 := by
    rw [← hVm_star]
    exact Unitary.coe_mul_star_self hMh.eigenvectorUnitary
  have hM_spec : M = Vm * Matrix.diagonal μ * Vmᵀ := by
    have hspec := hMh.spectral_theorem
    simpa [Vm, μ, Unitary.conjStarAlgAut_apply, hVm_star, Matrix.mul_assoc] using hspec
  have hone_add_M : 1 + M = Vm * Matrix.diagonal (fun i ↦ 1 + μ i) * Vmᵀ := by
    have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.diagonal μ =
        Matrix.diagonal (fun i ↦ 1 + μ i) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_add]
    calc 1 + M = Vm * 1 * Vmᵀ + Vm * Matrix.diagonal μ * Vmᵀ := by
          rw [Matrix.mul_one, hVm_mul, hM_spec]
      _ = Vm * (1 + Matrix.diagonal μ) * Vmᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = Vm * Matrix.diagonal (fun i ↦ 1 + μ i) * Vmᵀ := by rw [hdiag]
  have hprod_ge_one : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, (1 + μ i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons]
      nlinarith [hμ_nonneg a]
  have hdet_one_add_M : 1 ≤ (1 + M).det := by
    rw [hone_add_M, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdetVm : Vm.det * Vmᵀ.det = 1 := by
      rw [← Matrix.det_mul, hVm_mul, Matrix.det_one]
    calc (1 : ℝ) ≤ ∏ i : Fin n, (1 + μ i) := hprod_ge_one Finset.univ
      _ = (Vm.det * Vmᵀ.det) * ∏ i : Fin n, (1 + μ i) := by rw [hdetVm, one_mul]
      _ = Vm.det * (∏ i : Fin n, (1 + μ i)) * Vmᵀ.det := by ring
  have hQADQ : Qᵀ * (A + D) * Q = 1 + M := by
    rw [Matrix.mul_add, Matrix.add_mul, hQAQ]
  have hdet_rel : (1 + M).det = Q.det ^ 2 * (A + D).det := by
    rw [← hQADQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hmul : A.det * 1 ≤ A.det * (Q.det ^ 2 * (A + D).det) :=
    mul_le_mul_of_nonneg_left (hdet_rel ▸ hdet_one_add_M) hdetA_pos.le
  nlinarith

/-- Adding multiples of the last argument of `Fin.snoc` to the first `n` arguments leaves an
alternating map unchanged. -/
private lemma alternatingMap_snoc_add_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (w : Fin n → V) (v : V) (c : Fin n → ℝ) :
    vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ w i + c i • v) v) =
      vol (Fin.snoc (α := fun _ ↦ V) w v) := by
  have hstep : ∀ (S : Finset (Fin n)),
      vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ if i ∈ S then w i + c i • v else w i) v) =
        vol (Fin.snoc (α := fun _ ↦ V) w v) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      let u : Fin n → V := fun i ↦ if i ∈ s then w i + c i • v else w i
      have hupd : Fin.snoc (α := fun _ ↦ V)
            (fun i ↦ if i ∈ Finset.cons a s has then w i + c i • v else w i) v =
          Function.update (Fin.snoc (α := fun _ ↦ V) u v) a.castSucc (w a + c a • v) := by
        funext j
        cases j using Fin.lastCases with
        | last => simp [(Fin.castSucc_ne_last a).symm]
        | cast i =>
          by_cases hia : i = a
          · subst hia; simp
          · simp [u, hia, Fin.castSucc_inj]
      have hupd0 : Function.update (Fin.snoc (α := fun _ ↦ V) u v) a.castSucc (w a) =
          Fin.snoc (α := fun _ ↦ V) u v := by
        funext j
        cases j using Fin.lastCases with
        | last => simp [(Fin.castSucc_ne_last a).symm]
        | cast i =>
          by_cases hia : i = a
          · subst hia; simp [u, has]
          · simp [hia, Fin.castSucc_inj]
      rw [hupd, vol.map_update_add, vol.map_update_smul, hupd0]
      have hzero : vol (Function.update (Fin.snoc (α := fun _ ↦ V) u v) a.castSucc v) = 0 :=
        vol.map_eq_zero_of_eq _ (i := a.castSucc) (j := Fin.last n)
          (by simp [(Fin.castSucc_ne_last a).symm]) (Fin.castSucc_ne_last a)
      rw [hzero, smul_zero, add_zero]
      exact ih
  simpa using hstep Finset.univ

/-- Adding a linear combination of the first `n` arguments of `Fin.snoc` to the last argument leaves
an alternating map unchanged. -/
private lemma alternatingMap_snoc_last_add_sum {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (w : Fin n → V) (v : V) (d : Fin n → ℝ) :
    vol (Fin.snoc (α := fun _ ↦ V) w (v + ∑ i : Fin n, d i • w i)) =
      vol (Fin.snoc (α := fun _ ↦ V) w v) := by
  have hupd : Fin.snoc (α := fun _ ↦ V) w (v + ∑ i : Fin n, d i • w i) =
      Function.update (Fin.snoc (α := fun _ ↦ V) w v) (Fin.last n)
        (v + ∑ i : Fin n, d i • w i) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last i]
  have hupd0 : Function.update (Fin.snoc (α := fun _ ↦ V) w v) (Fin.last n) v =
      Fin.snoc (α := fun _ ↦ V) w v := by
    funext j
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last i]
  rw [hupd, vol.map_update_add, hupd0, vol.map_update_sum]
  have hsum_zero : ∑ i : Fin n,
      vol (Function.update (Fin.snoc (α := fun _ ↦ V) w v) (Fin.last n) (d i • w i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [vol.map_update_smul]
    have hz : vol (Function.update (Fin.snoc (α := fun _ ↦ V) w v) (Fin.last n) (w i)) = 0 :=
      vol.map_eq_zero_of_eq _ (i := i.castSucc) (j := Fin.last n)
        (by simp [Fin.castSucc_ne_last i]) (Fin.castSucc_ne_last i)
    rw [hz, smul_zero]
  rw [hsum_zero, add_zero]

/-- Scaling the first `n` arguments of `Fin.snoc` by `r` and the last by `s` multiplies an
alternating map by `r ^ n * s`. -/
private lemma alternatingMap_snoc_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (b : Fin n → V) (v₀ : V) (r s : ℝ) :
    vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ r • b i) (s • v₀)) =
      (r ^ n * s) * vol (Fin.snoc (α := fun _ ↦ V) b v₀) := by
  let c : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ r) s
  have hvec : Fin.snoc (α := fun _ ↦ V) (fun i ↦ r • b i) (s • v₀) =
      fun j ↦ c j • Fin.snoc (α := fun _ ↦ V) b v₀ j := by
    funext j
    cases j using Fin.lastCases with
    | last => simp [c]
    | cast i => simp [c]
  rw [hvec, vol.map_smul_univ, smul_eq_mul, Fin.prod_univ_castSucc]
  simp [c]

end LinearAlgebraHelpers

/-! ### Section 2: Second-derivative test and Monge–Ampère comparison principle -/

section MongeAmpereMaximumPrinciple

/-- One-dimensional second-derivative test at a local minimum. -/
private lemma second_deriv_nonneg_of_isLocalMin_real {φ : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin φ 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (deriv φ t) t)
    (h2 : HasDerivAt (deriv φ) a 0) : 0 ≤ a := by
  have hd0 : deriv φ 0 = 0 := hmin.deriv_eq_zero
  by_contra ha_lt
  push Not at ha_lt
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv φ t - deriv φ 0)) (𝓝[≠] 0) (𝓝 a) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp h2
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [slope_def_field, sub_zero, div_eq_inv_mul]
  have hneg_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (deriv φ t - deriv φ 0) < 0 :=
    hslope.eventually (gt_mem_nhds ha_lt)
  rw [eventually_nhdsWithin_iff] at hneg_ev
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      φ 0 ≤ φ t ∧ HasDerivAt φ (deriv φ t) t ∧
        (t ≠ 0 → t⁻¹ * (deriv φ t - deriv φ 0) < 0) :=
    hmin.and (hdiff.and hneg_ev)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  have hmem : ∀ t ∈ Icc (0 : ℝ) (δ / 2), dist t 0 < δ := fun t ht ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, hδ_pos]
  have hcont : ContinuousOn φ (Icc 0 (δ / 2)) := fun t ht ↦
    (hδ (hmem t ht)).2.1.continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ioo (0 : ℝ) (δ / 2), HasDerivAt φ (deriv φ t) t := fun t ht ↦
    (hδ (hmem t ⟨ht.1.le, ht.2.le⟩)).2.1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (half_pos hδ_pos) hcont hder
  have hc_lt_zero : deriv φ c < 0 := by
    have hc_prop := (hδ (hmem c ⟨hc_mem.1.le, hc_mem.2.le⟩)).2.2 hc_mem.1.ne'
    rw [hd0, sub_zero] at hc_prop
    exact (mul_neg_iff.mp hc_prop).elim (fun h ↦ h.2) (fun h ↦ by linarith [inv_pos.mpr hc_mem.1])
  have hslope_nonneg : 0 ≤ (φ (δ / 2) - φ 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr (hδ (hmem (δ / 2) ⟨(half_pos hδ_pos).le, le_rfl⟩)).1)
      (by linarith [hδ_pos])
  linarith

/-- Coordinate Hessian matrix of `u : EuclideanSpace ℝ (Fin n) → ℝ` with respect to the standard
orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
private noncomputable def hessianMatrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.basisFun (Fin n) ℝ j)) x
    (EuclideanSpace.basisFun (Fin n) ℝ i)

/-- At a local minimum of a smooth difference `u₁ - u₂` inside an open set `Ω`, the difference of
Hessian matrices is positive semidefinite (provided it is symmetric). -/
private lemma hessianMatrix_sub_posSemidef_of_isLocalMin {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ ∞ u₁ Ω) (hu₂ : ContDiffOn ℝ ∞ u₂ Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (hmin : IsLocalMin (fun x ↦ u₁ x - u₂ x) x₀)
    (hsym : (hessianMatrix u₁ x₀ - hessianMatrix u₂ x₀).IsHermitian) :
    (hessianMatrix u₁ x₀ - hessianMatrix u₂ x₀).PosSemidef := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let wfun : E → ℝ := fun x ↦ u₁ x - u₂ x
  have hw_smooth : ContDiffOn ℝ ∞ wfun Ω := hu₁.sub hu₂
  have hw_at : ContDiffAt ℝ ∞ wfun x₀ := hw_smooth.contDiffAt (hΩ.mem_nhds hx₀)
  have hH_sub : hessianMatrix wfun x₀ = hessianMatrix u₁ x₀ - hessianMatrix u₂ x₀ := by
    ext i j
    have hu₁_at : ContDiffAt ℝ ∞ u₁ x₀ := hu₁.contDiffAt (hΩ.mem_nhds hx₀)
    have hu₂_at : ContDiffAt ℝ ∞ u₂ x₀ := hu₂.contDiffAt (hΩ.mem_nhds hx₀)
    have hfderiv_eq : (fun z ↦ fderiv ℝ wfun z (e j)) =ᶠ[𝓝 x₀]
        fun z ↦ fderiv ℝ u₁ z (e j) - fderiv ℝ u₂ z (e j) := by
      filter_upwards [hΩ.mem_nhds hx₀] with z hz
      have h1 : DifferentiableAt ℝ u₁ z :=
        (hu₁.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ u₂ z :=
        (hu₂.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
      have hsub := fderiv_fun_sub h1 h2
      simpa [wfun] using congrArg (fun L : E →L[ℝ] ℝ ↦ L (e j)) hsub
    have hd1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u₁ z (e j)) x₀ :=
      ((hu₁_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const (e j))
    have hd2 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ u₂ z (e j)) x₀ :=
      ((hu₂_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const (e j))
    have hfd_sub := fderiv_fun_sub hd1 hd2
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (e i)) hfd_sub
    change fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ (e i) =
      hessianMatrix u₁ x₀ i j - hessianMatrix u₂ x₀ i j
    rw [hfderiv_eq.fderiv_eq]
    exact hval
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
  let y : E := WithLp.toLp 2 v
  have hy_decomp : y = ∑ j : Fin n, v j • e j := by
    ext k
    simp [y, e, Finset.sum_apply, Pi.single_apply]
  let γ : ℝ → E := fun t ↦ x₀ + t • y
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ y t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x₀
  let φ : ℝ → ℝ := wfun ∘ γ
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hφ_min : IsLocalMin φ 0 := by
    have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa only [hγ0] using (hγ_deriv 0).continuousAt.tendsto
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), wfun x₀ ≤ wfun (γ t) := htend.eventually hmin
    simpa [IsLocalMin, IsMinFilter, φ, hγ0] using h1
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω :=
    ((hγ_deriv 0).continuousAt.tendsto.eventually (by simpa [γ] using hΩ.mem_nhds hx₀))
  have hφ_hasDeriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (fderiv ℝ wfun (γ t) y) t := by
    filter_upwards [hγ_mem] with t ht
    have hwd : DifferentiableAt ℝ wfun (γ t) :=
      (hw_smooth.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
    exact hwd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hφ_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv φ t = fderiv ℝ wfun (γ t) y :=
    hφ_hasDeriv.mono fun _ ht ↦ ht.deriv
  have hφ_diff : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (deriv φ t) t :=
    hφ_hasDeriv.mono fun _ ht ↦ ht.deriv ▸ ht
  have h2_each : ∀ j : Fin n,
      HasDerivAt (fun t ↦ fderiv ℝ wfun (γ t) (e j))
        (fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ y) 0 := fun j ↦ by
    have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ :=
      ((hw_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const (e j))
    have hfd : HasFDerivAt (fun z ↦ fderiv ℝ wfun z (e j))
        (fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀) (γ 0) := by
      simpa only [hγ0] using hd.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hγ_deriv 0)
  have h2_sum : HasDerivAt (fun t ↦ ∑ j : Fin n, v j * fderiv ℝ wfun (γ t) (e j))
      (∑ j : Fin n, v j * fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ y) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ (h2_each j).const_mul (v j)
  have hφ_deriv_sum : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv φ t = ∑ j : Fin n, v j * fderiv ℝ wfun (γ t) (e j) := by
    filter_upwards [hφ_deriv_ev] with t ht
    rw [ht, hy_decomp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have h2_φ : HasDerivAt (deriv φ)
      (∑ j : Fin n, v j * fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ y) 0 :=
    h2_sum.congr_of_eventuallyEq hφ_deriv_sum
  have hnonneg := second_deriv_nonneg_of_isLocalMin_real hφ_min hφ_diff h2_φ
  have hquad : ∑ j : Fin n, v j * fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ y =
      star v ⬝ᵥ (hessianMatrix wfun x₀ *ᵥ v) := by
    have hline : ∀ j : Fin n, fderiv ℝ (fun z ↦ fderiv ℝ wfun z (e j)) x₀ y =
        ∑ i : Fin n, v i * hessianMatrix wfun x₀ i j := fun j ↦ by
      rw [hy_decomp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]; rfl
    simp_rw [hline, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hH_sub, ← hquad]
  exact hnonneg

/-- Elliptic Monge–Ampère comparison principle on a bounded open domain `Ω ⊆ ℝⁿ`: two negative
strictly convex `C^∞` solutions vanishing continuously on `frontier Ω` of
`det(D²u(x)) = c * (-u(x))⁻¹ ^ (n + 2)` (`c > 0`) coincide everywhere on `Ω`. -/
private lemma eq_of_mongeAmpere_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompact (closure Ω))
    {c : ℝ} (hc : 0 < c) {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont₁ : ContinuousOn u₁ (closure Ω)) (hcont₂ : ContinuousOn u₂ (closure Ω))
    (hfr₁ : ∀ x ∈ frontier Ω, u₁ x = 0) (hfr₂ : ∀ x ∈ frontier Ω, u₂ x = 0)
    (hneg₁ : ∀ x ∈ Ω, u₁ x < 0) (hneg₂ : ∀ x ∈ Ω, u₂ x < 0)
    (hsmooth₁ : ContDiffOn ℝ ∞ u₁ Ω) (hsmooth₂ : ContDiffOn ℝ ∞ u₂ Ω)
    (hpd₁ : ∀ x ∈ Ω, (hessianMatrix u₁ x).PosDef) (hpd₂ : ∀ x ∈ Ω, (hessianMatrix u₂ x).PosDef)
    (hma₁ : ∀ x ∈ Ω, (hessianMatrix u₁ x).det = c * (-u₁ x)⁻¹ ^ (n + 2))
    (hma₂ : ∀ x ∈ Ω, (hessianMatrix u₂ x).det = c * (-u₂ x)⁻¹ ^ (n + 2)) :
    ∀ x ∈ Ω, u₁ x = u₂ x := by
  have hle : ∀ {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn w₁ (closure Ω) → ContinuousOn w₂ (closure Ω) →
      (∀ x ∈ frontier Ω, w₁ x = 0) → (∀ x ∈ frontier Ω, w₂ x = 0) →
      (∀ x ∈ Ω, w₁ x < 0) → (∀ x ∈ Ω, w₂ x < 0) →
      ContDiffOn ℝ ∞ w₁ Ω → ContDiffOn ℝ ∞ w₂ Ω →
      (∀ x ∈ Ω, (hessianMatrix w₁ x).PosDef) → (∀ x ∈ Ω, (hessianMatrix w₂ x).PosDef) →
      (∀ x ∈ Ω, (hessianMatrix w₁ x).det = c * (-w₁ x)⁻¹ ^ (n + 2)) →
      (∀ x ∈ Ω, (hessianMatrix w₂ x).det = c * (-w₂ x)⁻¹ ^ (n + 2)) →
      ∀ x ∈ Ω, w₂ x ≤ w₁ x := by
    intro w₁ w₂ hc₁ hc₂ hfb₁ hfb₂ hn₁ hn₂ hs₁ hs₂ hp₁ hp₂ hm₁ hm₂ x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hΩ_comp.exists_isMinOn ⟨x, subset_closure hx⟩ (hc₁.sub hc₂)
    have hdiff_neg : w₁ x₀ - w₂ x₀ < 0 := by
      have h1 : w₁ x₀ - w₂ x₀ ≤ w₁ x - w₂ x := hx₀_min (subset_closure hx)
      linarith
    have hx₀_mem : x₀ ∈ Ω := by
      by_contra hx₀_not
      have hx₀_fr : x₀ ∈ frontier Ω := ⟨hx₀_cl, by rwa [hΩ_open.interior_eq]⟩
      rw [hfb₁ x₀ hx₀_fr, hfb₂ x₀ hx₀_fr, sub_self] at hdiff_neg
      exact lt_irrefl 0 hdiff_neg
    have hloc_min : IsLocalMin (fun z ↦ w₁ z - w₂ z) x₀ := by
      filter_upwards [hΩ_open.mem_nhds hx₀_mem] with z hz
      exact hx₀_min (subset_closure hz)
    have hsym : (hessianMatrix w₁ x₀ - hessianMatrix w₂ x₀).IsHermitian :=
      (hp₁ x₀ hx₀_mem).isHermitian.sub (hp₂ x₀ hx₀_mem).isHermitian
    have hpsd : (hessianMatrix w₁ x₀ - hessianMatrix w₂ x₀).PosSemidef :=
      hessianMatrix_sub_posSemidef_of_isLocalMin hΩ_open hs₁ hs₂ hx₀_mem hloc_min hsym
    have hdet_le : (hessianMatrix w₂ x₀).det ≤ (hessianMatrix w₁ x₀).det := by
      have hsum : hessianMatrix w₂ x₀ + (hessianMatrix w₁ x₀ - hessianMatrix w₂ x₀) =
          hessianMatrix w₁ x₀ := add_sub_cancel _ _
      simpa [hsum] using det_le_det_add_of_posDef_posSemidef (hp₂ x₀ hx₀_mem) hpsd
    rw [hm₁ x₀ hx₀_mem, hm₂ x₀ hx₀_mem] at hdet_le
    have hinv_lt : (-w₁ x₀)⁻¹ < (-w₂ x₀)⁻¹ := by
      have hp1 : 0 < -w₁ x₀ := neg_pos.mpr (hn₁ x₀ hx₀_mem)
      have hp2 : 0 < -w₂ x₀ := neg_pos.mpr (hn₂ x₀ hx₀_mem)
      exact (inv_lt_inv₀ hp1 hp2).mpr (by linarith)
    have hpow_lt : (-w₁ x₀)⁻¹ ^ (n + 2) < (-w₂ x₀)⁻¹ ^ (n + 2) :=
      pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr (neg_nonneg.mpr (hn₁ x₀ hx₀_mem).le)) (by positivity)
    have hstrict : c * (-w₁ x₀)⁻¹ ^ (n + 2) < c * (-w₂ x₀)⁻¹ ^ (n + 2) :=
      mul_lt_mul_of_pos_left hpow_lt hc
    linarith
  intro x hx
  exact le_antisymm
    (hle hcont₂ hcont₁ hfr₂ hfr₁ hneg₂ hneg₁ hsmooth₂ hsmooth₁ hpd₂ hpd₁ hma₂ hma₁ x hx)
    (hle hcont₁ hcont₂ hfr₁ hfr₂ hneg₁ hneg₂ hsmooth₁ hsmooth₂ hpd₁ hpd₂ hma₁ hma₂ x hx)

end MongeAmpereMaximumPrinciple

/-! ### Section 3: Cross-section frame, nonemptiness, and covering map -/

section CrossSectionAndCovering

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Reconstruction identity for the radial projection onto the affine slice `{φ₀ = 1}`. -/
private lemma crossSection_reconstruct {φ₀ : StrongDual ℝ V} {v₀ : V}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] V} {P : V →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAP : ∀ w, A (P w) + φ₀ w • v₀ = w) {w : V} (hw : φ₀ w ≠ 0) :
    v₀ + A ((φ₀ w)⁻¹ • P w) = (φ₀ w)⁻¹ • w := by
  have h1 : A (P w) = w - φ₀ w • v₀ := eq_sub_of_add_eq (hAP w)
  calc v₀ + A ((φ₀ w)⁻¹ • P w)
      = v₀ + (φ₀ w)⁻¹ • (w - φ₀ w • v₀) := by rw [map_smul, h1]
    _ = v₀ + (φ₀ w)⁻¹ • w - ((φ₀ w)⁻¹ * φ₀ w) • v₀ := by
        rw [smul_sub, smul_smul, add_sub_assoc]
    _ = (φ₀ w)⁻¹ • w := by rw [inv_mul_cancel₀ hw, one_smul, add_sub_cancel_left]

/-- Construction of an affine cross-section frame `(φ₀, v₀, A, P)` for a sharp open convex cone
`C ⊆ V` in an `(n + 1)`-dimensional real normed space `V`. -/
private lemma exists_crossSection_frame [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {C : Set V} (hC : IsSharpConvexCone C) :
    ∃ (φ₀ : StrongDual ℝ V) (v₀ : V)
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] V) (P : V →L[ℝ] EuclideanSpace ℝ (Fin n)),
      φ₀ ∈ openDualCone C ∧ v₀ ∈ C ∧ φ₀ v₀ = 1 ∧
      (∀ x, φ₀ (A x) = 0) ∧ (∀ x, P (A x) = x) ∧ (∀ w, A (P w) + φ₀ w • v₀ = w) := by
  obtain ⟨φ₀, hφ₀⟩ := nonempty_openDualCone hC
  obtain ⟨v₀, hv₀C, hv₀1⟩ := hC.nonempty_coneCrossSection hφ₀
  have hv₀_one : φ₀ v₀ = 1 := hv₀1
  let W : Submodule ℝ V := LinearMap.ker φ₀.toLinearMap
  have hsurj : Surjective φ₀.toLinearMap := fun r ↦
    ⟨r • v₀, by change φ₀ (r • v₀) = r; rw [map_smul, hv₀_one, smul_eq_mul, mul_one]⟩
  have hfinW : Module.finrank ℝ W = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ₀.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim] at hrk
    dsimp only [W]
    omega
  let eW : EuclideanSpace ℝ (Fin n) ≃L[ℝ] W :=
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin n)) W
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).trans hfinW.symm)).toContinuousLinearEquiv
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] V := W.subtypeL.comp eW.toContinuousLinearMap
  let projWLin : V →ₗ[ℝ] W :=
    LinearMap.codRestrict W (LinearMap.id - φ₀.toLinearMap.smulRight v₀) fun w ↦ by
      change φ₀ (w - φ₀ w • v₀) = 0
      rw [map_sub, map_smul, hv₀_one, smul_eq_mul, mul_one, sub_self]
  let P : V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    eW.symm.toContinuousLinearMap.comp projWLin.toContinuousLinearMap
  refine ⟨φ₀, v₀, A, P, hφ₀, hv₀C, hv₀_one, ?_, ?_, ?_⟩
  · intro x; exact (eW x).2
  · intro x
    have hAx0 : φ₀ (A x) = 0 := (eW x).2
    have hproj : projWLin (A x) = eW x := by
      apply Subtype.ext
      change A x - φ₀ (A x) • v₀ = (eW x : V)
      rw [hAx0, zero_smul, sub_zero]; rfl
    change eW.symm (projWLin (A x)) = x
    rw [hproj, eW.symm_apply_apply]
  · intro w
    have h1 : (eW (eW.symm (projWLin w)) : V) = w - φ₀ w • v₀ := by
      rw [eW.apply_symm_apply]; rfl
    change (eW (eW.symm (projWLin w)) : V) + φ₀ w • v₀ = w
    rw [h1, sub_add_cancel]

/-- Lower bound `m * ‖v‖ ≤ φ₀ v` on `closure C` for any `φ₀ ∈ openDualCone C`. -/
private lemma exists_pos_lower_bound_on_closure [FiniteDimensional ℝ V] {C : Set V}
    (hC : IsSharpConvexCone C) {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ closure C, m * ‖v‖ ≤ φ₀ v := by
  obtain ⟨v₀, hv₀⟩ := hC.nonempty
  have hv₀0 : v₀ ≠ 0 := hC.ne_zero hv₀
  have hu₀_mem : ‖v₀‖⁻¹ • v₀ ∈ closure C ∩ sphere (0 : V) 1 :=
    ⟨hC.closure_smul_mem (subset_closure hv₀) (inv_nonneg.mpr (norm_nonneg _)),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀0)])⟩
  have hK_comp : IsCompact (closure C ∩ sphere (0 : V) 1) :=
    (isCompact_sphere (0 : V) 1).inter_left isClosed_closure
  obtain ⟨u₀, hu₀, hmin⟩ := hK_comp.exists_isMinOn
    ⟨‖v₀‖⁻¹ • v₀, hu₀_mem⟩ φ₀.continuous.continuousOn
  have hm_pos : 0 < φ₀ u₀ := hφ₀ (ne_zero_of_mem_sphere one_ne_zero ⟨u₀, hu₀.2⟩) hu₀.1
  refine ⟨φ₀ u₀, hm_pos, fun v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hunit : ‖v‖⁻¹ • v ∈ closure C ∩ sphere (0 : V) 1 :=
      ⟨hC.closure_smul_mem hv (inv_nonneg.mpr hn.le),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
    have hle : φ₀ u₀ ≤ φ₀ (‖v‖⁻¹ • v) := hmin hunit
    rw [map_smul, smul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hn.le
    rw [mul_comm (‖v‖⁻¹) (φ₀ v), mul_assoc, inv_mul_cancel₀ hn.ne', mul_one] at hmul
    exact hmul

/-- The cross-section basis `Fin.snoc (fun i ↦ A (e i)) v₀` has nonzero `vol`-evaluation whenever
`vol ≠ 0`. -/
private lemma abs_vol_frame_pos
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {φ₀ : StrongDual ℝ V} {v₀ : V}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] V} {P : V →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hv₀1 : φ₀ v₀ = 1) (hφ₀A : ∀ x, φ₀ (A x) = 0)
    (hPA : ∀ x, P (A x) = x) (hAP : ∀ w, A (P w) + φ₀ w • v₀ = w) :
    0 < |vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ A (EuclideanSpace.basisFun (Fin n) ℝ i)) v₀)| := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let b : Fin n → V := fun i ↦ A (e i)
  let bV : Fin (n + 1) → V := Fin.snoc (α := fun _ ↦ V) b v₀
  have hli : LinearIndependent ℝ bV := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [bV, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last n) = 0 := by
      have hφ := congrArg φ₀ hc
      rw [map_zero, map_add, map_sum, map_smul, hv₀1, smul_eq_mul, mul_one] at hφ
      have hsum0 : ∑ i : Fin n, φ₀ (c i.castSucc • b i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_eq_mul, hφ₀A, mul_zero]
      linarith
    rw [hlast, zero_smul, add_zero] at hc
    have hA0 : A (∑ i : Fin n, c i.castSucc • e i) = 0 := by
      simpa [b, map_sum, map_smul] using hc
    have hE0 : ∑ i : Fin n, c i.castSucc • e i = 0 := by
      simpa [hPA, map_zero] using congrArg P hA0
    have hcast : ∀ i : Fin n, c i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp e.toBasis.linearIndependent (fun i ↦ c i.castSucc) hE0
    intro j
    cases j using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hcast i
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bV) := by
    intro w _
    rw [← hAP w]
    have hPw : P w = ∑ i : Fin n, (P w i) • e i := by
      ext k; simp [e, Finset.sum_apply, Pi.single_apply]
    have hAPw : A (P w) = ∑ i : Fin n, (P w i) • b i := by
      conv_lhs => rw [hPw]
      simp [b, map_sum, map_smul]
    rw [hAPw]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨i.castSucc, by simp [bV]⟩
    · exact Submodule.subset_span ⟨Fin.last n, by simp [bV]⟩
  let bas : Module.Basis (Fin (n + 1)) ℝ V := Module.Basis.mk hli hspan
  have hbas_coe : (bas : Fin (n + 1) → V) = bV := by ext j; exact Module.Basis.mk_apply hli hspan j
  have hne : vol bV ≠ 0 := by
    rw [← hbas_coe]
    exact (vol.map_basis_ne_zero_iff bas).mpr hvol
  exact abs_pos.mpr hne

/-- Any manifold admitting a map asymptotic to a sharp open convex cone `C` in dimension `n + 1`
(`n ≥ 1`) is nonempty (since `frontier C \ {0}` is nonempty and equals `rayAccumulationSet f`). -/
private lemma nonempty_of_isAsymptoticToCone [FiniteDimensional ℝ V] (hn : 1 ≤ n)
    {C : Set V} (hC : IsSharpConvexCone C)
    {φ₀ : StrongDual ℝ V} {v₀ : V}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] V} {P : V →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hφ₀ : φ₀ ∈ openDualCone C) (hv₀C : v₀ ∈ C) (hv₀1 : φ₀ v₀ = 1)
    (hφ₀A : ∀ x, φ₀ (A x) = 0) (hPA : ∀ x, P (A x) = x)
    {M : Type*} [TopologicalSpace M] {f : M → V} (hasymp : IsAsymptoticToCone C f) :
    Nonempty M := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ω : Set E := {x : E | v₀ + A x ∈ C}
  have hΩ_open : IsOpen Ω := hC.isOpen.preimage (continuous_const.add A.continuous)
  have h0_Ω : (0 : E) ∈ Ω := by simpa [Ω] using hv₀C
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
    (hC.isBounded_coneCrossSection hφ₀)
  have hΩ_bdd : ∀ x ∈ Ω, ‖x‖ ≤ ‖P‖ * (R + ‖v₀‖) := fun x hx ↦ by
    have hmem : v₀ + A x ∈ coneCrossSection C φ₀ :=
      ⟨hx, by change φ₀ (v₀ + A x) = 1; rw [map_add, hv₀1, hφ₀A, add_zero]⟩
    have hnorm : ‖v₀ + A x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
    have hAx : ‖A x‖ ≤ R + ‖v₀‖ := by
      calc ‖A x‖ = ‖(v₀ + A x) - v₀‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖v₀ + A x‖ + ‖v₀‖ := norm_sub_le _ _
        _ ≤ R + ‖v₀‖ := by linarith
    calc ‖x‖ = ‖P (A x)‖ := by rw [hPA]
      _ ≤ ‖P‖ * ‖A x‖ := P.le_opNorm (A x)
      _ ≤ ‖P‖ * (R + ‖v₀‖) := mul_le_mul_of_nonneg_left hAx (norm_nonneg P)
  let e₀ : E := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • e₀ ∈ Ω}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa [S] using h0_Ω⟩
  have hS_bdd : BddAbove S := ⟨‖P‖ * (R + ‖v₀‖), fun t ht ↦ by
    have h1 := hΩ_bdd (t • e₀) ht.2
    rwa [norm_smul, Real.norm_of_nonneg ht.1, he₀_norm, mul_one] at h1⟩
  let tstar : ℝ := sSup S
  have htstar_nonneg : 0 ≤ tstar := le_csSup hS_bdd ⟨le_rfl, by simpa using h0_Ω⟩
  have htstar_cl : tstar • e₀ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self tstar hε)
    have ht_le : t ≤ tstar := le_csSup hS_bdd htS
    refine ⟨t • e₀, htS.2, ?_⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht_le)]
    linarith
  have htstar_not : tstar • e₀ ∉ Ω := by
    intro hmem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open (tstar • e₀) hmem
    have hin : (tstar + δ / 2) • e₀ ∈ Ω := hball <| by
      rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one]
      have hsub : tstar + δ / 2 - tstar = δ / 2 := by ring
      rw [hsub, Real.norm_of_nonneg (half_pos hδ_pos).le]
      linarith
    have hle : tstar + δ / 2 ≤ tstar :=
      le_csSup hS_bdd ⟨by linarith, hin⟩
    linarith
  let vstar : V := v₀ + A (tstar • e₀)
  have hvstar_ne : vstar ≠ 0 := fun h0 ↦ by
    have h1 : φ₀ vstar = 1 := by simp [vstar, map_add, hv₀1, hφ₀A]
    simp [h0] at h1
  have hvstar_cl : vstar ∈ closure C :=
    closure_mono (by rintro w ⟨x, hx, rfl⟩; exact hx)
      (image_closure_subset_closure_image (continuous_const.add A.continuous)
        ⟨tstar • e₀, htstar_cl, rfl⟩)
  have hvstar_fr : vstar ∈ frontier C := ⟨hvstar_cl, by rwa [hC.isOpen.interior_eq]⟩
  have hvstar_acc : vstar ∈ rayAccumulationSet f := by
    rw [hasymp.rayAccumulationSet_eq]; exact ⟨hvstar_ne, hvstar_fr⟩
  obtain ⟨p, -, -, -, -⟩ := hvstar_acc.2 Filter.univ_mem isCompact_empty
  exact ⟨p⟩

/-- Properties of the radial projection `proj : M → E` onto the affine cross-section `Ω`:
it is a smooth local diffeomorphism whose restriction over `Ω` is a covering map, so through any
basepoint `p₀ : M` there exists a global smooth section `s : E → M` on `Ω`. -/
private lemma exists_smooth_section_of_sphere [FiniteDimensional ℝ V]
    {C : Set V} (hC : IsSharpConvexCone C)
    {φ₀ : StrongDual ℝ V} {v₀ : V}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] V} {P : V →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hφ₀ : φ₀ ∈ openDualCone C) (hv₀1 : φ₀ v₀ = 1)
    (hφ₀A : ∀ x, φ₀ (A x) = 0) (hAP : ∀ w, A (P w) + φ₀ w • v₀ = w)
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hasymp : IsAsymptoticToCone C f)
    (p₀ : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ω : Set E := {x : E | v₀ + A x ∈ C}
    let proj : M → E := fun p ↦ (φ₀ (f p))⁻¹ • P (f p)
    ∃ s : E → M,
      s (proj p₀) = p₀ ∧
      (∀ x ∈ Ω, proj (s x) = x) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ s Ω := by
  intro E Ω proj
  let projV : V → E := fun w ↦ (φ₀ w)⁻¹ • P w
  have hφ₀_pos : ∀ w ∈ C, 0 < φ₀ w := fun w hw ↦ hφ₀ (hC.ne_zero hw) (subset_closure hw)
  have hproj_mem : ∀ p : M, proj p ∈ Ω := fun p ↦ by
    have hp_pos : 0 < φ₀ (f p) := hφ₀_pos (f p) (hasymp.mem_cone p)
    change v₀ + A (projV (f p)) ∈ C
    rw [crossSection_reconstruct hAP hp_pos.ne']
    exact hC.smul_mem (hasymp.mem_cone p) (inv_pos.mpr hp_pos)
  have hprojV_smooth : ∀ w ∈ C, ContDiffAt ℝ ∞ projV w := fun w hw ↦
    ((φ₀.contDiff.contDiffAt.inv (hφ₀_pos w hw).ne').smul P.contDiff.contDiffAt)
  have hproj_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ proj := fun p ↦
    ((contMDiffAt_iff_contDiffAt.mpr (hprojV_smooth (f p) (hasymp.mem_cone p)))).comp p
      (hS.contMDiff_imm p)
  have hprojV_fderiv : ∀ w ∈ C, ∀ dw : V,
      A (fderiv ℝ projV w dw) = (φ₀ w)⁻¹ • (dw - (φ₀ dw / φ₀ w) • w) := fun w hw dw ↦ by
    have hw0 : φ₀ w ≠ 0 := (hφ₀_pos w hw).ne'
    have hinv : HasFDerivAt (fun z : V ↦ (φ₀ z)⁻¹) ((-(φ₀ w ^ 2)⁻¹) • φ₀) w := by
      have h1 := (hasDerivAt_inv hw0).comp_hasFDerivAt w φ₀.hasFDerivAt
      convert h1 using 1
      ext z
      simp
    have hfd := hinv.smul P.hasFDerivAt
    have happly : fderiv ℝ projV w dw = (φ₀ w)⁻¹ • P dw + (-(φ₀ w ^ 2)⁻¹ * φ₀ dw) • P w := by
      have hfd_eq := hfd.fderiv
      change fderiv ℝ projV w = _ at hfd_eq
      have h1 := congrArg (fun L : V →L[ℝ] E ↦ L dw) hfd_eq
      simpa [ContinuousLinearMap.smulRight_apply] using h1
    have hAPw : A (P w) = w - φ₀ w • v₀ := eq_sub_of_add_eq (hAP w)
    have hAPdw : A (P dw) = dw - φ₀ dw • v₀ := eq_sub_of_add_eq (hAP dw)
    rw [happly, map_add, map_smul, map_smul, hAPw, hAPdw]
    have hv0 : -((φ₀ w)⁻¹ * φ₀ dw) - (-(φ₀ w ^ 2)⁻¹ * φ₀ dw) * φ₀ w = 0 := by
      field_simp [hw0]; ring
    have hcw : -(φ₀ w ^ 2)⁻¹ * φ₀ dw = -((φ₀ w)⁻¹ * (φ₀ dw / φ₀ w)) := by
      field_simp [hw0]
    calc (φ₀ w)⁻¹ • (dw - φ₀ dw • v₀) + (-(φ₀ w ^ 2)⁻¹ * φ₀ dw) • (w - φ₀ w • v₀)
        = (φ₀ w)⁻¹ • dw + (-(φ₀ w ^ 2)⁻¹ * φ₀ dw) • w +
            (-((φ₀ w)⁻¹ * φ₀ dw) - (-(φ₀ w ^ 2)⁻¹ * φ₀ dw) * φ₀ w) • v₀ := by
          rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_smul, neg_smul]; abel
      _ = (φ₀ w)⁻¹ • (dw - (φ₀ dw / φ₀ w) • w) := by
          rw [hv0, zero_smul, add_zero, hcw, neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul]
  have hproj_inj : ∀ p : M, Injective (mfderiv (𝓡 n) (𝓡 n) proj p) := fun p X₁ X₂ hX ↦ by
    have hX0 : mfderiv (𝓡 n) (𝓡 n) proj p (X₁ - X₂) = 0 := by
      rw [map_sub, hX, sub_self]
    have hmvf : mvfderiv (𝓡 n) proj p (X₁ - X₂) = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply]; exact hX0
    have hchain : mvfderiv (𝓡 n) proj p (X₁ - X₂) =
        fderiv ℝ projV (f p) (mvfderiv (𝓡 n) f p (X₁ - X₂)) :=
      TauCeti.mvfderiv_comp_apply_of_differentiableAt
        ((hprojV_smooth (f p) (hasymp.mem_cone p)).differentiableAt (by simp))
        ((hS.contMDiff_imm p).mdifferentiableAt (by simp)) (X₁ - X₂)
    rw [hchain] at hmvf
    have hA0 := congrArg A hmvf
    rw [map_zero, hprojV_fderiv (f p) (hasymp.mem_cone p)] at hA0
    have hp_pos : 0 < φ₀ (f p) := hφ₀_pos (f p) (hasymp.mem_cone p)
    have hsub0 : mvfderiv (𝓡 n) f p (X₁ - X₂) -
        (φ₀ (mvfderiv (𝓡 n) f p (X₁ - X₂)) / φ₀ (f p)) • f p = 0 :=
      (smul_eq_zero.mp hA0).resolve_left (inv_ne_zero hp_pos.ne')
    have hdw_eq : mvfderiv (𝓡 n) f p (X₁ - X₂) =
        (φ₀ (mvfderiv (𝓡 n) f p (X₁ - X₂)) / φ₀ (f p)) • f p := sub_eq_zero.mp hsub0
    have hν0 : (φ₀ (mvfderiv (𝓡 n) f p (X₁ - X₂)) / φ₀ (f p)) * lam⁻¹ = 0 := by
      have h1 := congrArg (ν p) hdw_eq
      rw [hS.conormal_mvfderiv, map_smul, hS.conormal_imm, smul_eq_mul] at h1
      exact h1.symm
    have hfrac0 : φ₀ (mvfderiv (𝓡 n) f p (X₁ - X₂)) / φ₀ (f p) = 0 :=
      (mul_eq_zero.mp hν0).resolve_right (inv_ne_zero hS.lam_pos.ne')
    rw [hfrac0, zero_smul] at hdw_eq
    have hXsub : X₁ - X₂ = 0 := hS.injective_mvfderiv p (by rw [hdw_eq, map_zero])
    exact sub_eq_zero.mp hXsub
  have hproj_locDiff : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj := fun p ↦
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) hproj_smooth.contMDiffOn
      isOpen_univ (mem_univ p) BoundarylessManifold.isInteriorPoint (by simp) (hproj_inj p) rfl
  have hΩ_open : IsOpen Ω := hC.isOpen.preimage (continuous_const.add A.continuous)
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    change v₀ + A (a • x + b • y) ∈ C
    have hcomb : v₀ + A (a • x + b • y) = a • (v₀ + A x) + b • (v₀ + A y) := by
      calc v₀ + A (a • x + b • y)
          = (a + b) • v₀ + (a • A x + b • A y) := by rw [hab, one_smul, map_add, map_smul, map_smul]
        _ = a • (v₀ + A x) + b • (v₀ + A y) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hC.convex hx hy ha hb hab
  have hpre_comp : ∀ K ⊆ Ω, IsCompact K → IsCompact (proj ⁻¹' K) := fun K hKΩ hK ↦ by
    let ιΩ : Ω → coneCrossSection C φ₀ := fun x ↦
      ⟨v₀ + A x.1, x.2, by change φ₀ (v₀ + A x.1) = 1; rw [map_add, hv₀1, hφ₀A, add_zero]⟩
    have hιΩ_cont : Continuous ιΩ :=
      (continuous_const.add (A.continuous.comp continuous_subtype_val)).subtype_mk _
    let ψ : coneCrossSection C φ₀ ≃ₜ projectivizeCone C :=
      hC.coneCrossSectionHomeomorphProjectivizeCone hφ₀
    let KΩ : Set Ω := Subtype.val ⁻¹' K
    have hKΩ_comp : IsCompact KΩ := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr hKΩ]
      exact hK
    let KP : Set (projectivizeCone C) := (ψ ∘ ιΩ) '' KΩ
    have hKP_comp : IsCompact KP := hKΩ_comp.image (ψ.continuous.comp hιΩ_cont)
    let projCone : M → projectivizeCone C := fun p ↦
      ⟨Projectivization.mk ℝ (f p) (hC.ne_zero (hasymp.mem_cone p)),
        mk_mem_projectivizeCone_of_mem (hC.ne_zero (hasymp.mem_cone p)) (hasymp.mem_cone p)⟩
    have hproj_comp : IsCompact (projCone ⁻¹' KP) :=
      (isProperMap_asymptoticProj hC hasymp).isCompact_preimage hKP_comp
    have hsub : proj ⁻¹' K ⊆ projCone ⁻¹' KP := fun p hp ↦ by
      refine ⟨⟨proj p, hproj_mem p⟩, hp, Subtype.ext ?_⟩
      change Projectivization.mk ℝ (v₀ + A (proj p)) _ =
        Projectivization.mk ℝ (f p) _
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨(φ₀ (f p))⁻¹,
        (crossSection_reconstruct hAP (hφ₀_pos (f p) (hasymp.mem_cone p)).ne').symm⟩
    exact hproj_comp.of_isClosed_subset (hK.isClosed.preimage hproj_smooth.continuous) hsub
  have hcov_on : IsCoveringMapOn proj Ω :=
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hΩ_open
      hproj_locDiff.isLocalHomeomorph.isLocalHomeomorphOn hpre_comp
  have hcov : IsCoveringMap (Ω.restrictPreimage proj) := hcov_on.isCoveringMap_restrictPreimage
  obtain ⟨F, ⟨hFp₀, hFcomp⟩, -⟩ := hcov.existsUnique_continuousMap_lifts_of_convex hΩ_conv
    (ContinuousMap.id Ω) ⟨proj p₀, hproj_mem p₀⟩ ⟨p₀, hproj_mem p₀⟩ rfl
  classical
  let s : E → M := fun x ↦ if hx : x ∈ Ω then (F ⟨x, hx⟩).1 else p₀
  have hs_p₀ : s (proj p₀) = p₀ := by
    simp only [s, hproj_mem p₀, ↓reduceDIte]
    exact congrArg Subtype.val hFp₀
  have hprojs : ∀ x ∈ Ω, proj (s x) = x := fun x hx ↦ by
    have h1 := congrArg (fun g : Ω → Ω ↦ (g ⟨x, hx⟩).1) hFcomp
    simpa [s, hx] using h1
  have hs_contOn : ContinuousOn s Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hreq : Ω.domRestrict s = Subtype.val ∘ F := by
      funext x; change s x.1 = (F x).1; simp [s, x.2]
    rw [hreq]
    exact continuous_subtype_val.comp F.continuous
  have hprojs_smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (proj ∘ s) Ω :=
    contMDiffOn_id.congr fun x hx ↦ hprojs x hx
  exact ⟨s, hs_p₀, hprojs, hprojs_smooth.of_comp_isLocalDiffeomorph hproj_locDiff hs_contOn⟩

end CrossSectionAndCovering

/-! ### Section 4: Radial-graph potential and Monge–Ampère equation -/

section RadialGraphPotential

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Given a Blaschke-normalized hyperbolic affine sphere `(f, ν, lam)` asymptotic to `C` and any
basepoint `p₀ : M`, construct its global radial-graph section `s : E → M` through `p₀` and
potential `u : E → ℝ` satisfying the Monge–Ampère equation on `Ω` and vanishing continuously on
`frontier Ω`. -/
private lemma exists_radialGraph_potential [FiniteDimensional ℝ V]
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))}
    {C : Set V} (hC : IsSharpConvexCone C)
    {φ₀ : StrongDual ℝ V} {v₀ : V}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] V} {P : V →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hφ₀ : φ₀ ∈ openDualCone C) (hv₀1 : φ₀ v₀ = 1)
    (hφ₀A : ∀ x, φ₀ (A x) = 0) (hAP : ∀ w, A (P w) + φ₀ w • v₀ = w)
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) (p₀ : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let Ω : Set E := {x : E | v₀ + A x ∈ C}
    let κ : ℝ := |vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ A (e i)) v₀)|
    ∃ (s : E → M) (u : E → ℝ),
      s ((φ₀ (f p₀))⁻¹ • P (f p₀)) = p₀ ∧
      (∀ x ∈ Ω, u x < 0) ∧
      (∀ x ∈ Ω, f (s x) = (-u x)⁻¹ • (v₀ + A x)) ∧
      ContinuousOn u (closure Ω) ∧
      (∀ x ∈ frontier Ω, u x = 0) ∧
      ContDiffOn ℝ ∞ u Ω ∧
      (∀ x ∈ Ω, (hessianMatrix u x).PosDef) ∧
      (∀ x ∈ Ω, (hessianMatrix u x).det = (κ ^ 2 * lam ^ (n + 2)) * (-u x)⁻¹ ^ (n + 2)) := by
  intro E e Ω κ
  let proj : M → E := fun p ↦ (φ₀ (f p))⁻¹ • P (f p)
  obtain ⟨s, hs_p₀, hprojs, hs_smooth⟩ :=
    exists_smooth_section_of_sphere hC hφ₀ hv₀1 hφ₀A hAP hS hasymp p₀
  have hΩ_open : IsOpen Ω := hC.isOpen.preimage (continuous_const.add A.continuous)
  have hφ₀_pos : ∀ w ∈ C, 0 < φ₀ w := fun w hw ↦ hφ₀ (hC.ne_zero hw) (subset_closure hw)
  let g : E → V := f ∘ s
  let η : E → StrongDual ℝ V := ν ∘ s
  let u_raw : E → ℝ := fun x ↦ -(φ₀ (g x))⁻¹
  classical
  let u : E → ℝ := fun x ↦ if x ∈ Ω then u_raw x else 0
  have hu_eq : ∀ x ∈ Ω, u x = u_raw x := fun x hx ↦ by simp [u, hx]
  have hu_neg : ∀ x ∈ Ω, u x < 0 := fun x hx ↦ by
    rw [hu_eq x hx]
    exact neg_lt_zero.mpr (inv_pos.mpr (hφ₀_pos (g x) (hasymp.mem_cone (s x))))
  have hu_raw_neg : ∀ x ∈ Ω, u_raw x < 0 := fun x hx ↦ hu_eq x hx ▸ hu_neg x hx
  have hg_pos_eq : ∀ x ∈ Ω, f (s x) = (-u x)⁻¹ • (v₀ + A x) := fun x hx ↦ by
    have hp : 0 < φ₀ (g x) := hφ₀_pos (g x) (hasymp.mem_cone (s x))
    have h1 : v₀ + A x = (φ₀ (g x))⁻¹ • g x := by
      conv_lhs => rw [← hprojs x hx]
      exact crossSection_reconstruct hAP hp.ne'
    have hneg_inv : (-u x)⁻¹ = φ₀ (g x) := by
      rw [hu_eq x hx]; simp [u_raw]
    rw [hneg_inv, h1, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]; rfl
  have hug_eq : ∀ x ∈ Ω, u_raw x • g x = -(v₀ + A x) := fun x hx ↦ by
    have hp : 0 < φ₀ (g x) := hφ₀_pos (g x) (hasymp.mem_cone (s x))
    have h1 : v₀ + A x = (φ₀ (g x))⁻¹ • g x := by
      conv_lhs => rw [← hprojs x hx]
      exact crossSection_reconstruct hAP hp.ne'
    rw [h1]; simp [u_raw, neg_smul]
  have hg_smooth : ContDiffOn ℝ ∞ g Ω :=
    contMDiffOn_iff_contDiffOn.mp (hS.contMDiff_imm.comp_contMDiffOn hs_smooth)
  have hη_smooth : ContDiffOn ℝ ∞ η Ω :=
    contMDiffOn_iff_contDiffOn.mp (hS.contMDiff_conormal.comp_contMDiffOn hs_smooth)
  have hu_raw_smooth : ContDiffOn ℝ ∞ u_raw Ω := fun x hx ↦
    ((φ₀.contDiff.contDiffWithinAt.comp x (hg_smooth x hx) (mapsTo_univ _ _)).inv
      (hφ₀_pos (g x) (hasymp.mem_cone (s x))).ne').neg
  have hu_smooth : ContDiffOn ℝ ∞ u Ω := hu_raw_smooth.congr hu_eq
  have hu_fr : ∀ x ∈ frontier Ω, u x = 0 := fun x hx ↦ by
    have hnot : x ∉ Ω := by simpa [hΩ_open.interior_eq] using hx.2
    simp [u, hnot]
  have hproj_cont : Continuous proj := by
    have hproj_at : ∀ p : M, ContinuousAt proj p := fun p ↦
      (((φ₀.continuous.continuousAt.comp (hS.contMDiff_imm.continuous.continuousAt)).inv₀
        (hφ₀_pos (f p) (hasymp.mem_cone p)).ne').smul
        (P.continuous.continuousAt.comp hS.contMDiff_imm.continuous.continuousAt))
    exact continuous_iff_continuousAt.mpr hproj_at
  have hu_contOn : ContinuousOn u (closure Ω) := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · exact ((hu_smooth.continuousOn.continuousAt (hΩ_open.mem_nhds hyΩ)).continuousWithinAt)
    · rw [ContinuousWithinAt, show u y = 0 from by simp [u, hyΩ], Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_on_closure hC hφ₀
      let R : ℝ := (m * ε)⁻¹ + 1
      obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.mp
        (hasymp.tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R))
      have hprojK_closed : IsClosed (proj '' K) := (hK_comp.image hproj_cont).isClosed
      have hy_not_projK : y ∉ proj '' K := by
        rintro ⟨p, -, rfl⟩
        have hp_pos : 0 < φ₀ (f p) := hφ₀_pos (f p) (hasymp.mem_cone p)
        have hmem : proj p ∈ Ω := by
          change v₀ + A ((φ₀ (f p))⁻¹ • P (f p)) ∈ C
          rw [crossSection_reconstruct hAP hp_pos.ne']
          exact hC.smul_mem (hasymp.mem_cone p) (inv_pos.mpr hp_pos)
        exact hyΩ hmem
      have hU_nhds : (proj '' K)ᶜ ∈ 𝓝 y := hprojK_closed.isOpen_compl.mem_nhds hy_not_projK
      filter_upwards [nhdsWithin_le_nhds hU_nhds] with x hxU
      by_cases hxΩ : x ∈ Ω
      · have hsx_notK : s x ∉ K := fun hsxK ↦ hxU ⟨s x, hsxK, hprojs x hxΩ⟩
        have hnorm : R ≤ ‖g x‖ := hK_out hsx_notK
        have hφ_ge : m * R ≤ φ₀ (g x) :=
          (mul_le_mul_of_nonneg_left hnorm hm_pos.le).trans
            (hm_le (g x) (subset_closure (hasymp.mem_cone (s x))))
        have hφ_gt : ε⁻¹ < φ₀ (g x) := by
          have hmR : m * R = ε⁻¹ + m := by
            dsimp only [R]; field_simp [hm_pos.ne', hε.ne']
          linarith
        have hinv_lt : (φ₀ (g x))⁻¹ < ε := by
          have h1 := inv_strictAnti₀ (inv_pos.mpr hε) hφ_gt
          simpa [inv_inv] using h1
        rw [Real.dist_eq, sub_zero, hu_eq x hxΩ, abs_neg,
          abs_of_pos (inv_pos.mpr (hφ₀_pos (g x) (hasymp.mem_cone (s x))))]
        exact hinv_lt
      · rw [show u x = 0 from by simp [u, hxΩ], dist_self]; exact hε
  -- Chain-rule formulas on Ω for g = f ∘ s and η = ν ∘ s
  have hdg_chain : ∀ z ∈ Ω, ∀ Y : E,
      fderiv ℝ g z Y = mvfderiv (𝓡 n) f (s z) (mfderiv (𝓡 n) (𝓡 n) s z Y) := fun z hz Y ↦ by
    have h1 : fderiv ℝ g z Y = mvfderiv (𝓡 n) g z Y :=
      (TauCeti.mvfderiv_eq_fderiv_apply g z Y).symm
    rw [h1]
    exact mvfderiv_comp_apply z ((hS.contMDiff_imm (s z)).mdifferentiableAt (by simp))
      ((hs_smooth.contMDiffAt (hΩ_open.mem_nhds hz)).mdifferentiableAt (by simp)) Y
  have hdη_chain : ∀ z ∈ Ω, ∀ X : E,
      fderiv ℝ η z X = mvfderiv (𝓡 n) ν (s z) (mfderiv (𝓡 n) (𝓡 n) s z X) := fun z hz X ↦ by
    have h1 : fderiv ℝ η z X = mvfderiv (𝓡 n) η z X :=
      (TauCeti.mvfderiv_eq_fderiv_apply η z X).symm
    rw [h1]
    exact mvfderiv_comp_apply z ((hS.contMDiff_conormal (s z)).mdifferentiableAt (by simp))
      ((hs_smooth.contMDiffAt (hΩ_open.mem_nhds hz)).mdifferentiableAt (by simp)) X
  -- First derivative of u_raw • g = -(v₀ + A ·)
  have hfirst : ∀ z ∈ Ω, ∀ Y : E,
      fderiv ℝ u_raw z Y • g z + u_raw z • fderiv ℝ g z Y = -A Y := fun z hz Y ↦ by
    have hu_d : DifferentiableAt ℝ u_raw z :=
      (hu_raw_smooth.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt (by simp)
    have hg_d : DifferentiableAt ℝ g z :=
      (hg_smooth.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt (by simp)
    have hfd_lhs := hu_d.hasFDerivAt.smul hg_d.hasFDerivAt
    have hfd_rhs : HasFDerivAt (fun w ↦ -(v₀ + A w)) (-A) z :=
      (A.hasFDerivAt.const_add v₀).neg
    have hev : (fun w ↦ u_raw w • g w) =ᶠ[𝓝 z] fun w ↦ -(v₀ + A w) := by
      filter_upwards [hΩ_open.mem_nhds hz] with w hw
      exact hug_eq w hw
    have hfeq : fderiv ℝ (fun w ↦ u_raw w • g w) z = fderiv ℝ (fun w ↦ -(v₀ + A w)) z :=
      hev.fderiv_eq
    have h1 := hfd_lhs.fderiv
    change fderiv ℝ (fun w ↦ u_raw w • g w) z = _ at h1
    rw [h1, hfd_rhs.fderiv] at hfeq
    simpa [ContinuousLinearMap.smulRight_apply, add_comm] using
      congrArg (fun L : E →L[ℝ] V ↦ L Y) hfeq
  -- Second derivative identity: D_X D_Y u_raw x = (lam * (-u_raw x)) * ⟪ds_x X, ds_x Y⟫
  have hsecond : ∀ x ∈ Ω, ∀ X Y : E,
      fderiv ℝ (fun z ↦ fderiv ℝ u_raw z Y) x X =
        (lam * (-u_raw x)) * inner ℝ (mfderiv (𝓡 n) (𝓡 n) s x X) (mfderiv (𝓡 n) (𝓡 n) s x Y) := by
    intro x hx X Y
    let duY : E → ℝ := fun z ↦ fderiv ℝ u_raw z Y
    let dgY : E → V := fun z ↦ fderiv ℝ g z Y
    have hu_at : ContDiffAt ℝ ∞ u_raw x := hu_raw_smooth.contDiffAt (hΩ_open.mem_nhds hx)
    have hg_at : ContDiffAt ℝ ∞ g x := hg_smooth.contDiffAt (hΩ_open.mem_nhds hx)
    have hη_at : ContDiffAt ℝ ∞ η x := hη_smooth.contDiffAt (hΩ_open.mem_nhds hx)
    have hduY_d : DifferentiableAt ℝ duY x :=
      ((hu_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const Y)
    have hdgY_d : DifferentiableAt ℝ dgY x :=
      ((hg_at.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const Y)
    have hu_d : DifferentiableAt ℝ u_raw x := hu_at.differentiableAt (by simp)
    have hg_d : DifferentiableAt ℝ g x := hg_at.differentiableAt (by simp)
    have hη_d : DifferentiableAt ℝ η x := hη_at.differentiableAt (by simp)
    have hfd_sum :=
      (hduY_d.hasFDerivAt.smul hg_d.hasFDerivAt).add (hu_d.hasFDerivAt.smul hdgY_d.hasFDerivAt)
    have hev_const : (fun z ↦ duY z • g z + u_raw z • dgY z) =ᶠ[𝓝 x] fun _ ↦ -A Y := by
      filter_upwards [hΩ_open.mem_nhds hx] with z hz
      exact hfirst z hz Y
    have h2eq0 : fderiv ℝ duY x X • g x + duY x • fderiv ℝ g x X +
        (fderiv ℝ u_raw x X • dgY x + u_raw x • fderiv ℝ dgY x X) = 0 := by
      have h0 : fderiv ℝ (fun z ↦ duY z • g z + u_raw z • dgY z) x = 0 := by
        rw [hev_const.fderiv_eq, fderiv_const_apply]
      have h1 := hfd_sum.fderiv
      change fderiv ℝ (fun z ↦ duY z • g z + u_raw z • dgY z) x = _ at h1
      rw [h1] at h0
      have happ := congrArg (fun L : E →L[ℝ] V ↦ L X) h0
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply] at happ
      rw [add_comm (duY x • fderiv ℝ g x X), add_comm (u_raw x • fderiv ℝ dgY x X)] at happ
      exact happ
    -- Differentiate z ↦ η z (dgY z) = 0 at x
    have hηdgY_zero : (fun z ↦ η z (dgY z)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hΩ_open.mem_nhds hx] with z hz
      change ν (s z) (fderiv ℝ g z Y) = 0
      rw [hdg_chain z hz Y, hS.conormal_mvfderiv]
    have hη_dgY_deriv : η x (fderiv ℝ dgY x X) + (fderiv ℝ η x X) (dgY x) = 0 := by
      have h0 : fderiv ℝ (fun z ↦ η z (dgY z)) x = 0 := by
        rw [hηdgY_zero.fderiv_eq, fderiv_const_apply]
      rw [fderiv_clm_apply hη_d hdgY_d] at h0
      have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L X) h0
      simpa [ContinuousLinearMap.flip_apply] using happ
    have hη_fderiv_dgY : η x (fderiv ℝ dgY x X) =
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) s x X) (mfderiv (𝓡 n) (𝓡 n) s x Y) := by
      have hpair : (fderiv ℝ η x X) (dgY x) =
          -inner ℝ (mfderiv (𝓡 n) (𝓡 n) s x X) (mfderiv (𝓡 n) (𝓡 n) s x Y) := by
        dsimp only [dgY]
        rw [hdη_chain x hx X, hdg_chain x hx Y, hS.dconormal_df]
      linarith
    have hpair0 := congrArg (η x) h2eq0
    rw [map_zero, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hpair0
    have hηgx : η x (g x) = lam⁻¹ := hS.conormal_imm (s x)
    have hηdgX : η x (fderiv ℝ g x X) = 0 := by
      change ν (s x) (fderiv ℝ g x X) = 0
      rw [hdg_chain x hx X, hS.conormal_mvfderiv]
    have hηdgY : η x (dgY x) = 0 := by
      change ν (s x) (fderiv ℝ g x Y) = 0
      rw [hdg_chain x hx Y, hS.conormal_mvfderiv]
    rw [hηgx, hηdgX, hηdgY, hη_fderiv_dgY, mul_zero, mul_zero, add_zero, zero_add] at hpair0
    have hlam0 : lam ≠ 0 := hS.lam_pos.ne'
    have hmul_lam := congrArg (fun r ↦ lam * r) hpair0
    field_simp [hlam0] at hmul_lam
    linarith
  -- Transfer Hessian from u_raw to u on Ω
  have hH_eq : ∀ x ∈ Ω, ∀ i j : Fin n,
      hessianMatrix u x i j =
        (lam * (-u x)) * inner ℝ (mfderiv (𝓡 n) (𝓡 n) s x (e i))
          (mfderiv (𝓡 n) (𝓡 n) s x (e j)) := fun x hx i j ↦ by
    have hev_du : (fun z ↦ fderiv ℝ u z (e j)) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ u_raw z (e j) := by
      filter_upwards [hΩ_open.mem_nhds hx] with z hz
      have hze : u =ᶠ[𝓝 z] u_raw := by
        filter_upwards [hΩ_open.mem_nhds hz] with w hw
        exact hu_eq w hw
      rw [hze.fderiv_eq]
    rw [hessianMatrix, hev_du.fderiv_eq, hsecond x hx (e i) (e j), hu_eq x hx]
  -- PosDef and Monge-Ampère determinant at every x ∈ Ω
  have hpd_and_det : ∀ x ∈ Ω,
      (hessianMatrix u x).PosDef ∧
      (hessianMatrix u x).det = (κ ^ 2 * lam ^ (n + 2)) * (-u x)⁻¹ ^ (n + 2) := by
    intro x hx
    let p : M := s x
    let eM : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
    let Xvec : Fin n → TangentSpace (𝓡 n) p := fun i ↦ mfderiv (𝓡 n) (𝓡 n) s x (e i)
    let B : Matrix (Fin n) (Fin n) ℝ := eM.toBasis.toMatrix Xvec
    have hB_entry : ∀ k i : Fin n, B k i = inner ℝ (eM k) (Xvec i) := fun k i ↦ by
      simp [B, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    have hGram : ∀ i j : Fin n, (Bᵀ * B) i j = inner ℝ (Xvec i) (Xvec j) := fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hB_entry]
      conv_rhs => rw [← eM.sum_repr' (Xvec i), ← eM.sum_repr' (Xvec j)]
      simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp eM.orthonormal, mul_comm]
    have hH_factor : hessianMatrix u x = (lam * (-u x)) • (Bᵀ * B) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, hGram]
      exact hH_eq x hx i j
    -- Compute |B.det| via Blaschke normalization and column operations on vol
    let α : AlternatingMap ℝ (TangentSpace (𝓡 n) p) ℝ (Fin n) :=
      ((vol.domDomCongr (finRotate (n + 1))).curryLeft (lam • f p)).compLinearMap
        (mvfderiv (𝓡 n) f p).toLinearMap
    have hα_snoc : ∀ w : Fin n → TangentSpace (𝓡 n) p,
        vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ mvfderiv (𝓡 n) f p (w i)) (lam • f p)) = α w :=
      fun w ↦ by
        rw [Fin.snoc_eq_cons_rotate]
        simp only [α, AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
          AlternatingMap.domDomCongr_apply]
        rfl
    have habs_vol_X : |vol (Fin.snoc (α := fun _ ↦ V)
        (fun i ↦ fderiv ℝ g x (e i)) (lam • g x))| = |B.det| := by
      have hfn : (fun i ↦ fderiv ℝ g x (e i)) = fun i ↦ mvfderiv (𝓡 n) f p (Xvec i) :=
        funext fun i ↦ hdg_chain x hx (e i)
      rw [hfn, show lam • g x = lam • f p from rfl, hα_snoc Xvec,
        α.eq_smul_basis_det eM.toBasis, smul_apply, smul_eq_mul, Basis.det_apply, abs_mul,
        OrthonormalBasis.coe_toBasis, ← hα_snoc eM, hB p eM, one_mul]
    -- Compute vol(D_{e_i} g x, ..., lam • g x) using column operations
    have hneg_u_pos : 0 < -u x := neg_pos.mpr (hu_neg x hx)
    have hu_ne : u_raw x ≠ 0 := (hu_raw_neg x hx).ne
    have hlam_ne : lam ≠ 0 := hS.lam_pos.ne'
    let r : ℝ := (-u x)⁻¹
    let sc : ℝ := lam * (-u x)⁻¹
    let γ : Fin n → ℝ := fun i ↦ -(u_raw x * lam)⁻¹ * fderiv ℝ u_raw x (e i)
    have hdg_decomp : ∀ i : Fin n,
        fderiv ℝ g x (e i) = r • A (e i) + γ i • (lam • g x) := fun i ↦ by
      have hf1 := hfirst x hx (e i)
      have hmul := congrArg (fun v : V ↦ (u_raw x)⁻¹ • v) hf1
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hu_ne, one_smul] at hmul
      have h1 : fderiv ℝ g x (e i) =
          (u_raw x)⁻¹ • (-A (e i)) - ((u_raw x)⁻¹ * fderiv ℝ u_raw x (e i)) • g x :=
        eq_sub_of_add_eq' hmul
      rw [h1, smul_neg, ← neg_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 1
      · congr 1
        exact (by dsimp only [r]; rw [hu_eq x hx]; exact inv_neg.symm : -(u_raw x)⁻¹ = r)
      · congr 1; dsimp only [γ]; field_simp [hu_ne, hlam_ne]
    have hlamg_decomp : lam • g x = sc • v₀ + ∑ i : Fin n, (lam * x i) • (r • A (e i)) := by
      have hx_sum : x = ∑ i : Fin n, x i • e i := by
        ext k; simp [e, Finset.sum_apply, Pi.single_apply]
      have hAx : A x = ∑ i : Fin n, x i • A (e i) := by
        conv_lhs => rw [hx_sum]
        simp [map_sum, map_smul]
      have hg_eq : g x = r • (v₀ + A x) := hg_pos_eq x hx
      rw [hg_eq, hAx, smul_add, smul_add, smul_smul, Finset.smul_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1; dsimp only [r]; ring
    have hvol_eval :
        vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ fderiv ℝ g x (e i)) (lam • g x)) =
          (r ^ n * sc) * vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ A (e i)) v₀) := by
      rw [show (fun i ↦ fderiv ℝ g x (e i)) = fun i ↦ r • A (e i) + γ i • (lam • g x) from
          funext hdg_decomp,
        alternatingMap_snoc_add_smul vol (fun i ↦ r • A (e i)) (lam • g x) γ,
        hlamg_decomp,
        alternatingMap_snoc_last_add_sum vol (fun i ↦ r • A (e i)) (sc • v₀) (fun i ↦ lam * x i),
        alternatingMap_snoc_smul vol (fun i ↦ A (e i)) v₀ r sc]
    have habs_Bdet : |B.det| = (lam * (-u x)⁻¹ ^ (n + 1)) * κ := by
      rw [← habs_vol_X, hvol_eval, abs_mul,
        abs_of_pos (mul_pos (pow_pos (inv_pos.mpr hneg_u_pos) n)
          (mul_pos hS.lam_pos (inv_pos.mpr hneg_u_pos)))]
      dsimp only [r, sc, κ]
      rw [pow_succ]; ring
    have hB_inj : Injective (Matrix.mulVec B) := by
      intro v₁ v₂ hv
      have hX_inj : ∀ v : Fin n → ℝ, B *ᵥ v = 0 → v = 0 := fun v hv0 ↦ by
        let eT : Fin n → TangentSpace (𝓡 n) x := fun i ↦ e i
        let y : TangentSpace (𝓡 n) x := WithLp.toLp 2 v
        have hy_sum : y = ∑ i : Fin n, v i • eT i := by
          change (WithLp.toLp 2 v : E) = ∑ i : Fin n, v i • e i
          ext k; simp [e, Finset.sum_apply, Pi.single_apply]
        have hsy : mfderiv (𝓡 n) (𝓡 n) s x y = 0 := by
          apply eM.repr.injective
          ext k
          rw [map_zero, PiLp.zero_apply, OrthonormalBasis.repr_apply_apply, hy_sum, map_sum,
            inner_sum]
          have hmv := congrFun hv0 k
          simp only [Matrix.mulVec, dotProduct, hB_entry, Pi.zero_apply] at hmv
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmv
          rw [map_smul, inner_smul_right, mul_comm]
        have hprojs_id : (mfderiv (𝓡 n) (𝓡 n) (proj ∘ s) x y : E) = (y : E) := by
          have hev : (proj ∘ s) =ᶠ[𝓝 x] id := by
            filter_upwards [hΩ_open.mem_nhds hx] with z hz
            exact hprojs z hz
          rw [hev.mfderiv_eq, mfderiv_id]; rfl
        have hproj_mdiff : MDifferentiableAt (𝓡 n) (𝓡 n) proj (s x) := by
          have hprojV_sm : ContDiffAt ℝ ∞ (fun w ↦ (φ₀ w)⁻¹ • P w) (f (s x)) :=
            ((φ₀.contDiff.contDiffAt.inv (hφ₀_pos (f (s x)) (hasymp.mem_cone (s x))).ne').smul
              P.contDiff.contDiffAt)
          exact ((contMDiffAt_iff_contDiffAt.mpr hprojV_sm).comp (s x)
            (hS.contMDiff_imm (s x))).mdifferentiableAt (by simp)
        have hs_mdiff : MDifferentiableAt (𝓡 n) (𝓡 n) s x :=
          (hs_smooth.contMDiffAt (hΩ_open.mem_nhds hx)).mdifferentiableAt (by simp)
        have hcomp : (mfderiv (𝓡 n) (𝓡 n) (proj ∘ s) x y : E) =
            (mfderiv (𝓡 n) (𝓡 n) proj (s x) (mfderiv (𝓡 n) (𝓡 n) s x y) : E) :=
          congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] E ↦ L y)
            (mfderiv_comp x hproj_mdiff hs_mdiff)
        have hy0E : (WithLp.toLp 2 v : E) = 0 := by
          rw [hsy, map_zero] at hcomp
          exact hprojs_id.symm.trans hcomp
        funext k
        simpa [PiLp.zero_apply] using congrArg (fun z : E ↦ z k) hy0E
      have hsub := hX_inj (v₁ - v₂) (by rw [Matrix.mulVec_sub, hv, sub_self])
      exact sub_eq_zero.mp hsub
    have hH_herm : (hessianMatrix u x).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [Matrix.transpose_apply, hH_eq x hx, real_inner_comm]
    have hH_pd : (hessianMatrix u x).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun v hv0 ↦ ?_
      have hBv_ne : B *ᵥ v ≠ 0 := fun h0 ↦ hv0 (hB_inj (by rw [h0, Matrix.mulVec_zero]))
      have hsum_pos : 0 < ∑ k : Fin n, (B *ᵥ v) k ^ 2 := by
        obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hBv_ne
        exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
          ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
      have hquad_eq : star v ⬝ᵥ (hessianMatrix u x *ᵥ v) =
          (lam * (-u x)) * ∑ k : Fin n, (B *ᵥ v) k ^ 2 := by
        rw [hH_factor, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, star_trivial, sq]
      rw [hquad_eq]
      exact mul_pos (mul_pos hS.lam_pos hneg_u_pos) hsum_pos
    have hH_det : (hessianMatrix u x).det = (κ ^ 2 * lam ^ (n + 2)) * (-u x)⁻¹ ^ (n + 2) := by
      rw [hH_factor, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]
      have hBsq : B.det * B.det = (lam * (-u x)⁻¹ ^ (n + 1) * κ) ^ 2 := by
        calc B.det * B.det = |B.det| ^ 2 := by rw [sq_abs, sq]
          _ = (lam * (-u x)⁻¹ ^ (n + 1) * κ) ^ 2 := by rw [habs_Bdet]
      rw [hBsq]
      have hnu_ne : -u x ≠ 0 := hneg_u_pos.ne'
      have hpow_cancel : (-u x) ^ n * ((-u x)⁻¹ ^ (n + 1)) ^ 2 = (-u x)⁻¹ ^ (n + 2) := by
        rw [← pow_mul, inv_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hnu_ne),
          eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hnu_ne), ← pow_add]
        congr 1; omega
      calc (lam * (-u x)) ^ n * (lam * (-u x)⁻¹ ^ (n + 1) * κ) ^ 2
          = (κ ^ 2 * (lam ^ n * lam ^ 2)) * ((-u x) ^ n * ((-u x)⁻¹ ^ (n + 1)) ^ 2) := by
            rw [mul_pow, mul_pow, mul_pow]; ring
        _ = (κ ^ 2 * lam ^ (n + 2)) * (-u x)⁻¹ ^ (n + 2) := by
            rw [← pow_add, hpow_cancel]
    exact ⟨hH_pd, hH_det⟩
  exact ⟨s, u, hs_p₀, hu_neg, hg_pos_eq, hu_contOn, hu_fr, hu_smooth,
    fun x hx ↦ (hpd_and_det x hx).1, fun x hx ↦ (hpd_and_det x hx).2⟩

end RadialGraphPotential

/-! ### Section 5: Geometric uniqueness of hyperbolic affine spheres -/

section UniquenessTheorem

/-- One-sided range inclusion for two Blaschke-normalized hyperbolic affine spheres of equal
curvature parameter `lam` asymptotic to `C`. -/
private lemma range_subset_of_radialGraph
    {n : ℕ} (hn : 1 ≤ n) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {M₁ M₂ : Type*}
    [MetricSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [IsManifold (𝓡 n) ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [IsManifold (𝓡 n) ∞ M₂] [RiemannianBundle (fun x : M₂ ↦ TangentSpace (𝓡 n) x)]
    {f₁ : M₁ → V} {ν₁ : M₁ → StrongDual ℝ V} {f₂ : M₂ → V} {ν₂ : M₂ → StrongDual ℝ V} {lam : ℝ}
    (hS₁ : IsHyperbolicAffineSphere n f₁ ν₁ lam) (hB₁ : IsBlaschkeNormalized vol f₁ lam)
    (hasymp₁ : IsAsymptoticToCone C f₁)
    (hS₂ : IsHyperbolicAffineSphere n f₂ ν₂ lam) (hB₂ : IsBlaschkeNormalized vol f₂ lam)
    (hasymp₂ : IsAsymptoticToCone C f₂) :
    Set.range f₁ ⊆ Set.range f₂ := by
  obtain ⟨φ₀, v₀, A, P, hφ₀, hv₀C, hv₀1, hφ₀A, hPA, hAP⟩ :=
    exists_crossSection_frame hdim hC
  let E := EuclideanSpace ℝ (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let Ω : Set E := {x : E | v₀ + A x ∈ C}
  let κ : ℝ := |vol (Fin.snoc (α := fun _ ↦ V) (fun i ↦ A (e i)) v₀)|
  have hκ_pos : 0 < κ := abs_vol_frame_pos hvol hv₀1 hφ₀A hPA hAP
  have hc_pos : 0 < κ ^ 2 * lam ^ (n + 2) := mul_pos (sq_pos_of_pos hκ_pos) (pow_pos hS₁.lam_pos _)
  have hΩ_open : IsOpen Ω := hC.isOpen.preimage (continuous_const.add A.continuous)
  have hΩ_comp : IsCompact (closure Ω) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp
      (hC.isBounded_coneCrossSection hφ₀)
    have hΩ_bdd : IsBounded Ω := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
      refine ⟨‖P‖ * (R + ‖v₀‖), fun x hx ↦ mem_closedBall_zero_iff.mpr ?_⟩
      have hmem : v₀ + A x ∈ coneCrossSection C φ₀ :=
        ⟨hx, by change φ₀ (v₀ + A x) = 1; rw [map_add, hv₀1, hφ₀A, add_zero]⟩
      have hnorm : ‖v₀ + A x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      have hAx : ‖A x‖ ≤ R + ‖v₀‖ := by
        calc ‖A x‖ = ‖(v₀ + A x) - v₀‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖v₀ + A x‖ + ‖v₀‖ := norm_sub_le _ _
          _ ≤ R + ‖v₀‖ := by linarith
      calc ‖x‖ = ‖P (A x)‖ := by rw [hPA]
        _ ≤ ‖P‖ * ‖A x‖ := P.le_opNorm (A x)
        _ ≤ ‖P‖ * (R + ‖v₀‖) := mul_le_mul_of_nonneg_left hAx (norm_nonneg P)
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  obtain ⟨p₂₀⟩ := nonempty_of_isAsymptoticToCone hn hC hφ₀ hv₀C hv₀1 hφ₀A hPA hasymp₂
  have hφ₀_pos : ∀ w ∈ C, 0 < φ₀ w := fun w hw ↦ hφ₀ (hC.ne_zero hw) (subset_closure hw)
  obtain ⟨s₂, u₂, -, hu₂_neg, hf₂_eq, hu₂_cont, hu₂_fr, hu₂_sm, hu₂_pd, hu₂_ma⟩ :=
    exists_radialGraph_potential hC hφ₀ hv₀1 hφ₀A hAP hS₂ hB₂ hasymp₂ p₂₀
  rintro _ ⟨p, rfl⟩
  obtain ⟨s₁, u₁, hs₁_p, hu₁_neg, hf₁_eq, hu₁_cont, hu₁_fr, hu₁_sm, hu₁_pd, hu₁_ma⟩ :=
    exists_radialGraph_potential hC hφ₀ hv₀1 hφ₀A hAP hS₁ hB₁ hasymp₁ p
  have hu_eq : ∀ x ∈ Ω, u₁ x = u₂ x :=
    eq_of_mongeAmpere_eq hΩ_open hΩ_comp hc_pos hu₁_cont hu₂_cont hu₁_fr hu₂_fr
      hu₁_neg hu₂_neg hu₁_sm hu₂_sm hu₁_pd hu₂_pd hu₁_ma hu₂_ma
  let x : E := (φ₀ (f₁ p))⁻¹ • P (f₁ p)
  have hxΩ : x ∈ Ω := by
    have hp_pos : 0 < φ₀ (f₁ p) := hφ₀_pos (f₁ p) (hasymp₁.mem_cone p)
    change v₀ + A x ∈ C
    rw [crossSection_reconstruct hAP hp_pos.ne']
    exact hC.smul_mem (hasymp₁.mem_cone p) (inv_pos.mpr hp_pos)
  refine ⟨s₂ x, ?_⟩
  calc f₂ (s₂ x) = (-u₂ x)⁻¹ • (v₀ + A x) := hf₂_eq x hxΩ
    _ = (-u₁ x)⁻¹ • (v₀ + A x) := by rw [hu_eq x hxΩ]
    _ = f₁ (s₁ x) := (hf₁_eq x hxΩ).symm
    _ = f₁ p := by rw [hs₁_p]

/-- **standard Lean axioms Geometric Uniqueness of Hyperbolic Affine Spheres**:
Any two Blaschke-normalized hyperbolic affine spheres `(f₁, ν₁, lam)` and `(f₂, ν₂, lam)` of the
same curvature parameter `lam > 0` in `(V, vol)` asymptotic to the same sharp open convex cone
`C ⊆ V` have identical hypersurface image `Set.range f₁ = Set.range f₂`. -/
theorem cheng_yau_uniqueness_range_of_radialGraph
    {n : ℕ} (hn : 1 ≤ n) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {M₁ M₂ : Type*}
    [MetricSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [IsManifold (𝓡 n) ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [IsManifold (𝓡 n) ∞ M₂] [RiemannianBundle (fun x : M₂ ↦ TangentSpace (𝓡 n) x)]
    {f₁ : M₁ → V} {ν₁ : M₁ → StrongDual ℝ V} {f₂ : M₂ → V} {ν₂ : M₂ → StrongDual ℝ V} {lam : ℝ}
    (hS₁ : IsHyperbolicAffineSphere n f₁ ν₁ lam) (hB₁ : IsBlaschkeNormalized vol f₁ lam)
    (hasymp₁ : IsAsymptoticToCone C f₁)
    (hS₂ : IsHyperbolicAffineSphere n f₂ ν₂ lam) (hB₂ : IsBlaschkeNormalized vol f₂ lam)
    (hasymp₂ : IsAsymptoticToCone C f₂) :
    Set.range f₁ = Set.range f₂ :=
  Set.Subset.antisymm
    (range_subset_of_radialGraph hn hdim hvol hC hS₁ hB₁ hasymp₁ hS₂ hB₂ hasymp₂)
    (range_subset_of_radialGraph hn hdim hvol hC hS₂ hB₂ hasymp₂ hS₁ hB₁ hasymp₁)

end UniquenessTheorem

end TauCeti
