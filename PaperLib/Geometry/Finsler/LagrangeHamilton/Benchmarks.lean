module

public import PaperLib.Geometry.Finsler.LagrangeHamilton.JacobiDeviation

import PaperLib.Geometry.Finsler.LagrangeHamilton.HorizontalBracket
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Variational Prolongation, Curl--Torsion, and Jacobi Stability Benchmarks

Canonical geometric and dynamical benchmarks for least-squares Lagrangians on
`EuclideanSpace ℝ (Fin n)`: the gyroscopic Lorentz-force and effective-potential decomposition of
the Euler--Lagrange prolongation, constant-drift affine-line prolongations, symmetric linear vector
fields `X(x) = A x` with nonnegative real deviation spectrum, curl-free gradient vector fields
`X = ∇V`, planar uniform rotations, the planar quadratic vortex with nonvanishing Cartan
`d`-torsion and non-integrable horizontal distribution, and the contrast between exponential
Lyapunov stability and variational Jacobi stability.

## Main definitions

- `gradientField`, `planarUniformRotation`, `planarQuadraticVortex`.

## Main results

- **Lorentz-force decomposition & constant-drift prolongation**:
  `partialDeriv_norm_sq_vectorField`, `lagrangianSemispray_leastSquaresLagrangian_eq_lorentz_sub`,
  `semispray_ode_leastSquaresLagrangian_iff_lorentzForce`,
  `lagrangianSemispray_leastSquaresLagrangian_const`,
  `affineLine_solves_constDrift_leastSquaresLagrangian`.
- **Symmetric linear least-squares systems**:
  `lagrangianNonlinearConn_leastSquaresLagrangian_symmLinear`,
  `lagrangianSemispray_leastSquaresLagrangian_symmLinear`,
  `eulerLagrange_leastSquaresLagrangian_symmLinear_iff`,
  `eigenvalue_sq_isSymm_im_eq_zero_and_re_nonneg`,
  `eigenvalue_kccDeviationMatrix_leastSquaresLagrangian_symmLinear`.
- **Gradient fields, uniform rotations & planar quadratic vortex**:
  `isSymm_jacobianMatrix_gradientField`, `lagrangianNonlinearConn_gradientField`,
  `electromagneticMatrix_gradientField`, `yangMillsEnergy_gradientField`,
  `lagrangianDTorsion_gradientField`, `lagrangianSemispray_gradientField`,
  `lagrangianNonlinearConn_planarUniformRotation`,
  `electromagneticMatrix_planarUniformRotation`, `yangMillsEnergy_planarUniformRotation`,
  `lagrangianDTorsion_planarUniformRotation`,
  `contDiff_planarQuadraticVortex`, `jacobianMatrix_planarQuadraticVortex`,
  `lagrangianNonlinearConn_planarQuadraticVortex`,
  `lagrangianNonlinearConn_planarQuadraticVortex_zero_one`,
  `yangMillsEnergy_planarQuadraticVortex`, `lagrangianDTorsion_planarQuadraticVortex`,
  `not_horizDeriv_comm_eq_zero_planarQuadraticVortex`.
- **Lyapunov vs. variational Jacobi stability**:
  `linearSink_lyapunov_and_jacobi_instability`,
  `lagrangianSemispray_harmonicOscillatorLagrangian`.

## References

- R. Miron and M. Anastasiei, *The Geometry of Lagrange Spaces: Theory and Applications*,
  Springer Netherlands, 1994, DOI `10.1007/978-94-011-0788-4`, ISBN `9789401043380`.
- C. Udrişte, *Geometric Dynamics*, Springer Netherlands, 2000,
  DOI `10.1007/978-94-011-4187-1`, ISBN `9789401058223`.
- C. G. Böhmer, T. Harko, and S. V. Sabau, *Jacobi stability analysis of dynamical
  systems—applications in gravitation and cosmology*, Adv. Theor. Math. Phys. 16(4) (2012),
  1145–1196, DOI `10.4310/atmp.2012.v16.n4.a2`.
-/

public section

open Filter Function Matrix
open scoped ContDiff Topology

namespace PaperLib.LagrangeHamilton

private abbrev coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i

private theorem single_coord {n : ℕ} (k i : Fin n) :
    (EuclideanSpace.single k (1 : ℝ)) i = if i = k then 1 else 0 := by
  simp [EuclideanSpace.single]

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

/-! ### 1. Lorentz-Force Decomposition and Constant-Drift Prolongation -/

section LorentzAndConstDrift

variable {n : ℕ}

/-- Coordinate partial derivative `∂(‖X(z)‖²) / ∂x^k = 2 ∑_j J_X(x)_{jk} X^j(x)` at any
differentiable point `x` of `X`. -/
theorem partialDeriv_norm_sq_vectorField
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x) (k : Fin n) :
    FinslerGeometry.partialDeriv (fun z ↦ ‖X z‖ ^ 2) x k =
      2 * ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j k * X x j := by
  have hfun : (fun z ↦ ‖X z‖ ^ 2) = fun z ↦ ∑ j : Fin n, coordCLM j (X z) * coordCLM j (X z) := by
    ext z
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sq]
  have hd : HasFDerivAt (fun z ↦ ∑ j : Fin n, coordCLM j (X z) * coordCLM j (X z))
      (∑ j : Fin n, (2 * X x j) • ((coordCLM j).comp (fderiv ℝ X x))) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hj : HasFDerivAt (fun z ↦ coordCLM j (X z)) ((coordCLM j).comp (fderiv ℝ X x)) x :=
      (coordCLM j).hasFDerivAt.comp x hX.hasFDerivAt
    simpa only [PiLp.proj_apply, ← add_smul, ← two_mul] using hj.fun_mul hj
  rw [FinslerGeometry.partialDeriv_apply, hfun, hd.fderiv, Finset.mul_sum]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul,
    FinslerGeometry.jacobianMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of `lagrangianSemispray (leastSquaresLagrangian X)` into its skew-symmetric
magnetic-like coupling and `-(1 / 4)` times the gradient of `‖X‖²`. -/
theorem lagrangianSemispray_leastSquaresLagrangian_eq_lorentz_sub
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    lagrangianSemispray (leastSquaresLagrangian X) x y k =
      -(1 / 2 : ℝ) * ∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) * y j -
        (1 / 4 : ℝ) * FinslerGeometry.partialDeriv (fun z ↦ ‖X z‖ ^ 2) x k := by
  rw [lagrangianSemispray_leastSquaresLagrangian hX y k, partialDeriv_norm_sq_vectorField hX k]
  ring

/-- **Lorentz-Force Decomposition of the Semispray ODE.** When `X` is differentiable at `q t`, the
least-squares semispray equation `q''^k + 2 G_X^k(q, q') = 0` is equivalent to the gyroscopic plus
effective-potential force law `q''^k = ∑_j (J_{kj} - J_{jk}) q'^j + (1 / 2) ∂_k ‖X‖²(q)`. -/
theorem semispray_ode_leastSquaresLagrangian_iff_lorentzForce
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (k : Fin n) :
    deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 ↔
      deriv (deriv q) t k =
        ∑ j : Fin n,
            (FinslerGeometry.jacobianMatrix X (q t) k j -
              FinslerGeometry.jacobianMatrix X (q t) j k) * deriv q t j +
          (1 / 2 : ℝ) * FinslerGeometry.partialDeriv (fun z ↦ ‖X z‖ ^ 2) (q t) k := by
  rw [lagrangianSemispray_leastSquaresLagrangian_eq_lorentz_sub hX (deriv q t) k]
  constructor <;> intro h <;> linarith

/-- For a constant drift field `X(x) = v₀`, the canonical least-squares semispray vanishes
identically. -/
theorem lagrangianSemispray_leastSquaresLagrangian_const
    (v₀ x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianSemispray (leastSquaresLagrangian fun _ ↦ v₀) x y = 0 := by
  ext k
  have hX : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v₀) x :=
    differentiableAt_const v₀
  have hJ : ∀ a b : Fin n,
      FinslerGeometry.jacobianMatrix (fun _ : EuclideanSpace ℝ (Fin n) ↦ v₀) x a b = 0 :=
    fun a b ↦ by simp [FinslerGeometry.jacobianMatrix_apply]
  rw [lagrangianSemispray_leastSquaresLagrangian hX y k]
  simp only [hJ, sub_self, zero_mul, Finset.sum_const_zero, zero_add, mul_zero, PiLp.zero_apply]

/-- For a constant drift `X(x) = v₀`, every affine line `q(t) = x₀ + t • w₀` solves the
Euler--Lagrange and semispray equations of `leastSquaresLagrangian`, while on `[a, b]` (`a < b`)
zero action singles out the integral-curve velocity `w₀ = v₀`. -/
theorem affineLine_solves_constDrift_leastSquaresLagrangian
    (v₀ x₀ w₀ : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a < b) :
    (∀ (t : ℝ) (k : Fin n),
        deriv (deriv (fun s : ℝ ↦ x₀ + s • w₀)) t k +
          2 * lagrangianSemispray (leastSquaresLagrangian fun _ ↦ v₀)
            (x₀ + t • w₀) (deriv (fun s : ℝ ↦ x₀ + s • w₀) t) k = 0) ∧
      (TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian fun _ ↦ v₀)
          (fun s : ℝ ↦ x₀ + s • w₀) a b = 0 ↔ w₀ = v₀) := by
  have hderiv : deriv (fun s : ℝ ↦ x₀ + s • w₀) = fun _ ↦ w₀ := by
    ext s i
    have hd : HasDerivAt (fun r : ℝ ↦ x₀ + r • w₀) w₀ s := by
      simpa using (hasDerivAt_id s).smul_const w₀ |>.const_add x₀
    rw [hd.deriv]
  refine ⟨fun t k ↦ ?_, ?_⟩
  · rw [lagrangianSemispray_leastSquaresLagrangian_const, hderiv, deriv_const]
    simp
  · have hq1 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 (fun s : ℝ ↦ x₀ + s • w₀) t := fun t _ ↦
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    rw [lagrangianAction_leastSquaresLagrangian_eq_zero_iff hab continuous_const hq1]
    simp only [hderiv]
    exact ⟨fun h ↦ h a ⟨le_rfl, hab.le⟩, fun h _ _ ↦ h⟩

end LorentzAndConstDrift

/-! ### 2. Symmetric Linear Systems and Nonnegative Real Deviation Spectrum -/

section SymmetricLinear

variable {n : ℕ}

private theorem linearField_eq_clm (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (A.mulVec z.ofLp)) = L ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        FinslerGeometry.jacobianMatrix
          (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (A.mulVec w.ofLp)) z = A := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin n, ∑ j : Fin n, A i j • (coordCLM j).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hXL : (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (A.mulVec z.ofLp)) = L := by
    ext z i
    simp [L, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
  refine ⟨L, hXL, fun z ↦ ?_⟩
  ext i j
  rw [FinslerGeometry.jacobianMatrix_apply, hXL, L.fderiv]
  simp [L, EuclideanSpace.single, Pi.single_apply]

/-- For a symmetric matrix `A` (`A.IsSymm`), the linear vector field `X(z) = A z` has vanishing
canonical nonlinear connection `N_X = 0` everywhere on `ℝⁿ × ℝⁿ`. -/
theorem lagrangianNonlinearConn_leastSquaresLagrangian_symmLinear
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn
        (lagrangianSemispray
          (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp))) x y = 0 := by
  obtain ⟨L, hXL, hJ⟩ := linearField_eq_clm A
  have hd : DifferentiableAt ℝ (fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)) x := by
    rw [hXL]; exact L.differentiableAt
  exact (lagrangianNonlinearConn_leastSquaresLagrangian_eq_zero_iff hd y).mpr (by rwa [hJ x])

/-- For a symmetric matrix `A` (`A.IsSymm`), the canonical semispray of
`L_X(x, y) = ‖y - A x‖²` equals `-(1 / 2) • A² x`, independent of `y`. -/
theorem lagrangianSemispray_leastSquaresLagrangian_symmLinear
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianSemispray
        (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)) x y =
      -(1 / 2 : ℝ) • WithLp.toLp 2 ((A * A).mulVec x.ofLp) := by
  obtain ⟨L, hXL, hJ⟩ := linearField_eq_clm A
  have hd : DifferentiableAt ℝ (fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)) x := by
    rw [hXL]; exact L.differentiableAt
  ext k
  rw [lagrangianSemispray_leastSquaresLagrangian hd y k, hJ x]
  have hskew : ∀ j : Fin n, (A k j - A j k) * y j = 0 := fun j ↦ by
    have hkj : A k j = A j k := by simpa using congrFun (congrFun hA j) k
    rw [hkj, sub_self, zero_mul]
  simp only [hskew, Finset.sum_const_zero, zero_add, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hrk : A r k = A k r := by simpa using congrFun (congrFun hA k) r
  rw [hrk, mul_assoc]

/-- Along any `C²` curve `q` at `t`, the coordinate Euler--Lagrange equations of
`L_X(x, y) = ‖y - A x‖²` (`A.IsSymm`) are equivalent to `q''(t) - A² q(t) = 0`. -/
theorem eulerLagrange_leastSquaresLagrangian_symmLinear_iff
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    (∀ k : Fin n,
        posPartial (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp))
            (q t) (deriv q t) k -
          deriv (fun s ↦
            velPartial (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp))
              (q s) (deriv q s) k) t = 0) ↔
      deriv (deriv q) t - WithLp.toLp 2 ((A * A).mulVec (q t).ofLp) = 0 := by
  obtain ⟨L, hXL, -⟩ := linearField_eq_clm A
  have hd : DifferentiableAt ℝ (fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)) (q t) := by
    rw [hXL]; exact L.differentiableAt
  rw [eulerLagrange_coord_iff_semispray_leastSquaresLagrangian hd hq]
  constructor
  · intro h
    ext k
    have hk := h k
    rw [lagrangianSemispray_leastSquaresLagrangian_symmLinear hA (q t) (deriv q t)] at hk
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  · intro h k
    have hk := congrFun (congrArg WithLp.ofLp h) k
    rw [lagrangianSemispray_leastSquaresLagrangian_symmLinear hA (q t) (deriv q t)]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply, PiLp.smul_apply,
      smul_eq_mul] at hk ⊢
    linarith

/-- **Nonnegative Real Spectrum of `A²` for Real Symmetric `A`.** If `A` is a real symmetric
`n × n` matrix (`A.IsSymm`), every complex eigenvalue `μ` of `(A * A).map (algebraMap ℝ ℂ)`
satisfies `μ.im = 0` and `0 ≤ μ.re`. -/
theorem eigenvalue_sq_isSymm_im_eq_zero_and_re_nonneg
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((A * A).map (algebraMap ℝ ℂ))) μ) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv.2
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have hmap : (A * A).map (algebraMap ℝ ℂ) = Ac * Ac := Matrix.map_mul
  have heig : ∀ i : Fin n, ((Ac * Ac).mulVec v) i = μ * v i := fun i ↦ by
    have h := congrFun hv.apply_eq_smul i
    rwa [Matrix.toLin'_apply, hmap, Pi.smul_apply, smul_eq_mul] at h
  let Nv : ℝ := ∑ i : Fin n, Complex.normSq (v i)
  let w : Fin n → ℂ := Ac.mulVec v
  let Nw : ℝ := ∑ k : Fin n, Complex.normSq (w k)
  have hNv_pos : 0 < Nv := by
    have hi₀_pos : 0 < Complex.normSq (v i₀) := Complex.normSq_pos.mpr hi₀
    have hle : Complex.normSq (v i₀) ≤ Nv :=
      Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀)
    exact hi₀_pos.trans_le hle
  have hNw_nonneg : 0 ≤ Nw := Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg (w k)
  have hstar_v : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hS1 : ∑ i : Fin n, star (v i) * ((Ac * Ac).mulVec v) i = μ * (Nv : ℂ) := by
    simp only [heig, Nv, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hstar_v (v i)]
    ring
  have hS2 : ∑ i : Fin n, star (v i) * ((Ac * Ac).mulVec v) i = (Nw : ℂ) := by
    simp only [Nw, Complex.ofReal_sum]
    have hw_norm : ∀ k : Fin n, (Complex.normSq (w k) : ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, star (v i) * (Ac i k * Ac k j * v j) := fun k ↦ by
      rw [← hstar_v (w k)]
      simp only [w, Matrix.mulVec, dotProduct, star_sum, star_mul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hAc_symm : star (Ac k i) = Ac i k := by
        have hki : A k i = A i k := by simpa using congrFun (congrFun hA i) k
        simp [Ac, hki]
      rw [hAc_symm]
      ring
    simp_rw [hw_norm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
  have heq : μ * (Nv : ℂ) = (Nw : ℂ) := hS1.symm.trans hS2
  have him := congrArg Complex.im heq
  have hre := congrArg Complex.re heq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.mul_re, sub_zero] at him hre
  exact ⟨(mul_eq_zero.mp him).resolve_right hNv_pos.ne',
    nonneg_of_mul_nonneg_left (hre ▸ hNw_nonneg) hNv_pos⟩

/-- Every complex eigenvalue `μ` of the KCC deviation matrix of `leastSquaresLagrangian` for a
symmetric linear field `X(z) = A z` (`A.IsSymm`) is real and nonnegative (`μ.im = 0 ∧ 0 ≤ μ.re`). -/
theorem eigenvalue_kccDeviationMatrix_leastSquaresLagrangian_symmLinear
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin'
        ((kccDeviationMatrix
            (lagrangianSemispray
              (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp)))
            (lagrangianNonlinearConn
              (lagrangianSemispray
                (leastSquaresLagrangian fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp))))
            x y).map (algebraMap ℝ ℂ))) μ) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  rw [kccDeviationMatrix_leastSquaresLagrangian_symmLinear hA x y] at hμ
  exact eigenvalue_sq_isSymm_im_eq_zero_and_re_nonneg hA hμ

end SymmetricLinear

/-! ### 3. Gradient Vector Fields, Planar Rotations, and the Planar Quadratic Vortex -/

section GradientRotationVortex

variable {n : ℕ}

/-- Coordinate Euclidean gradient vector field `(∇V)^i(x) = ∂V / ∂x^i(x)` of a scalar potential
`V : EuclideanSpace ℝ (Fin n) → ℝ`. -/
noncomputable def gradientField
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ FinslerGeometry.partialDeriv V x i

/-- Definitional formula for `PaperLib.LagrangeHamilton.gradientField`. -/
theorem gradientField_def (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradientField V x = WithLp.toLp 2 fun i ↦ FinslerGeometry.partialDeriv V x i := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.gradientField`. -/
@[grind =]
theorem gradientField_apply (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradientField V x i = FinslerGeometry.partialDeriv V x i := by rfl

private theorem hasFDerivAt_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x) :
    HasFDerivAt (gradientField V)
      (∑ i : Fin n,
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ V) x)).smulRight (EuclideanSpace.single i (1 : ℝ))) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsum : gradientField V = fun z ↦
      ∑ i : Fin n, gradientField V z i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun z ↦ euclideanSpace_eq_sum_single (gradientField V z)
  rw [hsum]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hi : HasFDerivAt (fun z ↦ gradientField V z i)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ V) x)) x := by
    change HasFDerivAt (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
      fderiv ℝ V) _ x
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      hdf.hasFDerivAt
  exact hi.smul_const (EuclideanSpace.single i (1 : ℝ))

/-- When `V` is `C²` at `x`, the Jacobian matrix of `gradientField V` at `x` is symmetric. -/
theorem isSymm_jacobianMatrix_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x) :
    (FinslerGeometry.jacobianMatrix (gradientField V) x).IsSymm := by
  have hentry : ∀ i j : Fin n,
      FinslerGeometry.jacobianMatrix (gradientField V) x i j =
        fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    intro i j
    rw [FinslerGeometry.jacobianMatrix_apply, (hasFDerivAt_gradientField hV).fderiv]
    simp [EuclideanSpace.single, Pi.single_apply]
  ext i j
  rw [Matrix.transpose_apply, hentry j i, hentry i j]
  exact (hV.isSymmSndFDerivAt (by simp)).eq _ _

/-- For a `C²` potential `V` at `x`, `gradientField V` has vanishing canonical nonlinear connection
`N_X(x, y) = 0`. -/
theorem lagrangianNonlinearConn_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x) (y : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn
        (lagrangianSemispray (leastSquaresLagrangian (gradientField V))) x y = 0 :=
  (lagrangianNonlinearConn_leastSquaresLagrangian_eq_zero_iff
    (hasFDerivAt_gradientField hV).differentiableAt y).mpr (isSymm_jacobianMatrix_gradientField hV)

/-- For a `C²` potential `V` at `x`, `gradientField V` has vanishing electromagnetic-like tensor. -/
theorem electromagneticMatrix_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x) (y : EuclideanSpace ℝ (Fin n)) :
    electromagneticMatrix
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (gradientField V)))) x y = 0 := by
  rw [electromagneticMatrix_def, lagrangianNonlinearConn_gradientField hV y, neg_zero]

/-- For a `C²` potential `V` at `x`, `gradientField V` has zero Lagrangian Yang--Mills energy. -/
theorem yangMillsEnergy_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x) (y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (gradientField V)))) x y = 0 :=
  (yangMillsEnergy_eq_zero_iff _ x y).mpr (lagrangianNonlinearConn_gradientField hV y)

/-- For a `C²` potential `V` at `x`, `gradientField V` has vanishing Cartan `d`-torsion
`R^i_{jk}(x, y) = 0` for all `i, j, k`. -/
theorem lagrangianDTorsion_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x)
    (y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    lagrangianDTorsion
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (gradientField V)))) x y i j k = 0 := by
  let N := lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian (gradientField V)))
  have hzero_hd : ∀ a b m : Fin n, horizDeriv N (fun p ↦ N p.1 p.2 a b) x y m = 0 := by
    intro a b m
    have hev_pos : (fun z ↦ N z y a b) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV.eventually (by simp)] with z hz
      dsimp only [N]
      rw [lagrangianNonlinearConn_gradientField hz y]
      rfl
    have hfun_vel : (fun v ↦ N x v a b) = fun _ ↦ (0 : ℝ) := by
      ext v
      dsimp only [N]
      rw [lagrangianNonlinearConn_gradientField hV v]
      rfl
    rw [horizDeriv_apply, posPartial_apply, FinslerGeometry.partialDeriv_apply, hev_pos.fderiv_eq,
      fderiv_const_apply, zero_apply, zero_sub]
    simp [velPartial_apply, FinslerGeometry.partialDeriv_apply, hfun_vel]
  rw [lagrangianDTorsion_apply, hzero_hd i j k, hzero_hd i k j, sub_self]

/-- For a `C²` potential `V` at `x`, the canonical least-squares semispray of `gradientField V`
simplifies to the pure potential term `G_X^k(x, y) = -(1 / 4) ∂_k ‖∇V(x)‖²`. -/
theorem lagrangianSemispray_gradientField {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hV : ContDiffAt ℝ 2 V x)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    lagrangianSemispray (leastSquaresLagrangian (gradientField V)) x y k =
      -(1 / 4 : ℝ) * FinslerGeometry.partialDeriv (fun z ↦ ‖gradientField V z‖ ^ 2) x k := by
  have hd := (hasFDerivAt_gradientField hV).differentiableAt
  have hsymm := isSymm_jacobianMatrix_gradientField hV
  rw [lagrangianSemispray_leastSquaresLagrangian_eq_lorentz_sub hd y k]
  have hskew : ∑ j : Fin n,
      (FinslerGeometry.jacobianMatrix (gradientField V) x k j -
        FinslerGeometry.jacobianMatrix (gradientField V) x j k) * y j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hkj : FinslerGeometry.jacobianMatrix (gradientField V) x k j =
          FinslerGeometry.jacobianMatrix (gradientField V) x j k := by
        simpa using congrFun (congrFun hsymm j) k
      rw [hkj, sub_self, zero_mul]
  rw [hskew, mul_zero, zero_sub, neg_mul]

/-- Planar uniform rotation field `X(x₀, x₁) = (-ω₀ x₁, ω₀ x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarUniformRotation (ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ω₀ • planarRotationField x

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarUniformRotation`. -/
theorem planarUniformRotation_def (ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarUniformRotation ω₀ x = ω₀ • planarRotationField x := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.planarUniformRotation`. -/
@[grind =]
theorem planarUniformRotation_apply (ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarUniformRotation ω₀ x i = ω₀ * (![-x 1, x 0] : Fin 2 → ℝ) i := by
  simp [planarUniformRotation_def, planarRotationField_apply]

/-- Canonical nonlinear connection `[[0, ω₀], [-ω₀, 0]]` of `planarUniformRotation ω₀`. -/
theorem lagrangianNonlinearConn_planarUniformRotation
    (ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    lagrangianNonlinearConn
        (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀))) x y =
      Matrix.of ![![(0 : ℝ), ω₀], ![-ω₀, 0] ] := by
  have hfn : planarUniformRotation ω₀ = fun z ↦ ω₀ • planarRotationField z := by rfl
  have hd : DifferentiableAt ℝ (planarUniformRotation ω₀) x := by
    rw [hfn]; exact (contDiff_planarRotationField.differentiable (by simp) x).const_smul ω₀
  have hJ : FinslerGeometry.jacobianMatrix (planarUniformRotation ω₀) x =
      ω₀ • FinslerGeometry.jacobianMatrix planarRotationField x := by
    ext i j
    have hf : HasFDerivAt (planarUniformRotation ω₀)
        (ω₀ • fderiv ℝ planarRotationField x) x := by
      rw [hfn]
      exact (contDiff_planarRotationField.differentiable (by simp) x).hasFDerivAt.const_smul ω₀
    rw [FinslerGeometry.jacobianMatrix_apply, hf.fderiv]
    simp [FinslerGeometry.jacobianMatrix_apply]
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hd y, hJ, jacobianMatrix_planarRotationField]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> dsimp [Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Electromagnetic-like tensor `[[0, -ω₀], [ω₀, 0]]` of `planarUniformRotation ω₀`. -/
theorem electromagneticMatrix_planarUniformRotation
    (ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    electromagneticMatrix
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀)))) x y =
      Matrix.of ![![(0 : ℝ), -ω₀], ![ω₀, 0] ] := by
  rw [electromagneticMatrix_def, lagrangianNonlinearConn_planarUniformRotation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Lagrangian Yang--Mills energy `ω₀²` (strictly positive whenever `ω₀ ≠ 0`) of
`planarUniformRotation ω₀`. -/
theorem yangMillsEnergy_planarUniformRotation
    (ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    yangMillsEnergy
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀)))) x y =
      ω₀ ^ 2 ∧
      (ω₀ ≠ 0 → 0 < yangMillsEnergy
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀)))) x y) := by
  have heq : yangMillsEnergy
      (lagrangianNonlinearConn
        (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀)))) x y =
      ω₀ ^ 2 := by
    rw [yangMillsEnergy_eq_sum_sq, lagrangianNonlinearConn_planarUniformRotation, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact ⟨heq, fun hω ↦ heq ▸ sq_pos_of_ne_zero hω⟩

/-- Vanishing Cartan `d`-torsion `R^i_{jk} = 0` of `planarUniformRotation ω₀`. -/
theorem lagrangianDTorsion_planarUniformRotation
    (ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) (i j k : Fin 2) :
    lagrangianDTorsion
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀))))
        x y i j k = 0 := by
  let N := lagrangianNonlinearConn
    (lagrangianSemispray (leastSquaresLagrangian (planarUniformRotation ω₀)))
  have hconst : ∀ z v, N z v = Matrix.of ![![(0 : ℝ), ω₀], ![-ω₀, 0] ] :=
    lagrangianNonlinearConn_planarUniformRotation ω₀
  have hhd : ∀ a b m : Fin 2, horizDeriv N (fun p ↦ N p.1 p.2 a b) x y m = 0 := fun a b m ↦ by
    have hfn : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ N p.1 p.2 a b) =
        fun _ ↦ (Matrix.of ![![(0 : ℝ), ω₀], ![-ω₀, 0] ] : Matrix (Fin 2) (Fin 2) ℝ) a b := by
      ext p; rw [hconst]
    rw [hfn, horizDeriv_apply]
    simp [posPartial_apply, velPartial_apply, FinslerGeometry.partialDeriv_apply]
  rw [lagrangianDTorsion_apply, hhd i j k, hhd i k j, sub_self]

/-- Planar quadratic vortex field `X(x₀, x₁) = (-(x₁)², (x₀)²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarQuadraticVortex (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 1) ^ 2, (x 0) ^ 2]

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarQuadraticVortex`. -/
theorem planarQuadraticVortex_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarQuadraticVortex x = WithLp.toLp 2 ![-(x 1) ^ 2, (x 0) ^ 2] := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.planarQuadraticVortex`. -/
@[grind =]
theorem planarQuadraticVortex_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarQuadraticVortex x i = (![-(x 1) ^ 2, (x 0) ^ 2] : Fin 2 → ℝ) i := by rfl

/-- `planarQuadraticVortex` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarQuadraticVortex : ContDiff ℝ ∞ planarQuadraticVortex := by
  have hsum : planarQuadraticVortex = fun x ↦
      (-(coordCLM (1 : Fin 2) x) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((coordCLM (0 : Fin 2) x) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x i
    fin_cases i <;> simp [planarQuadraticVortex_apply, EuclideanSpace.single]
  rw [hsum]
  exact (((coordCLM 1).contDiff.pow 2).neg.smul contDiff_const).add
    (((coordCLM 0).contDiff.pow 2).smul contDiff_const)

/-- Jacobian matrix `[[0, -2 x₁], [2 x₀, 0]]` of `planarQuadraticVortex`. -/
theorem jacobianMatrix_planarQuadraticVortex (x : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.jacobianMatrix planarQuadraticVortex x =
      Matrix.of ![![(0 : ℝ), -2 * x 1], ![2 * x 0, 0] ] := by
  have hd : HasFDerivAt planarQuadraticVortex
      (((-2 * x 1) • coordCLM (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((2 * x 0) • coordCLM (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
    have hsum : planarQuadraticVortex = fun z ↦
        (-(coordCLM (1 : Fin 2) z * coordCLM (1 : Fin 2) z)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (coordCLM (0 : Fin 2) z * coordCLM (0 : Fin 2) z) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext z i
      fin_cases i <;> simp [planarQuadraticVortex_apply, EuclideanSpace.single, sq]
    rw [hsum]
    have h1 : HasFDerivAt (fun z ↦ -(coordCLM (1 : Fin 2) z * coordCLM (1 : Fin 2) z))
        ((-2 * x 1) • coordCLM (1 : Fin 2)) x := by
      convert ((coordCLM (1 : Fin 2)).hasFDerivAt.fun_mul
        (coordCLM (1 : Fin 2)).hasFDerivAt).fun_neg using 1
      ext v
      simp only [PiLp.proj_apply, smul_apply, neg_apply, add_apply, smul_eq_mul]
      ring
    have h0 : HasFDerivAt (fun z ↦ coordCLM (0 : Fin 2) z * coordCLM (0 : Fin 2) z)
        ((2 * x 0) • coordCLM (0 : Fin 2)) x := by
      convert (coordCLM (0 : Fin 2)).hasFDerivAt.fun_mul (coordCLM (0 : Fin 2)).hasFDerivAt using 1
      ext v
      simp only [PiLp.proj_apply, smul_apply, add_apply, smul_eq_mul]
      ring
    exact (h1.smul_const _).add (h0.smul_const _)
  ext i j
  rw [FinslerGeometry.jacobianMatrix_apply, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

/-- Canonical nonlinear connection `[[0, x₀ + x₁], [-(x₀ + x₁), 0]]` of `planarQuadraticVortex`. -/
theorem lagrangianNonlinearConn_planarQuadraticVortex (x y : EuclideanSpace ℝ (Fin 2)) :
    lagrangianNonlinearConn
        (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex)) x y =
      Matrix.of ![![(0 : ℝ), x 0 + x 1], ![-(x 0 + x 1), 0] ] := by
  have hd : DifferentiableAt ℝ planarQuadraticVortex x :=
    contDiff_planarQuadraticVortex.differentiable (by simp) x
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hd y, jacobianMatrix_planarQuadraticVortex]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> dsimp [Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Explicit upper-right component `(N_X)^0_1(x, y) = x 0 + x 1` of `planarQuadraticVortex`. -/
theorem lagrangianNonlinearConn_planarQuadraticVortex_zero_one
    (x y : EuclideanSpace ℝ (Fin 2)) :
    lagrangianNonlinearConn
        (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex)) x y 0 1 =
      x 0 + x 1 := by
  rw [lagrangianNonlinearConn_planarQuadraticVortex]
  simp

/-- Lagrangian Yang--Mills energy `(x 0 + x 1) ^ 2` of `planarQuadraticVortex`. -/
theorem yangMillsEnergy_planarQuadraticVortex (x y : EuclideanSpace ℝ (Fin 2)) :
    yangMillsEnergy
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex))) x y =
      (x 0 + x 1) ^ 2 := by
  rw [yangMillsEnergy_eq_sum_sq, lagrangianNonlinearConn_planarQuadraticVortex, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Nonvanishing Cartan `d`-torsion components `R^0_{01} = -1` and `R^1_{01} = -1` of
`planarQuadraticVortex`. -/
theorem lagrangianDTorsion_planarQuadraticVortex (x y : EuclideanSpace ℝ (Fin 2)) :
    lagrangianDTorsion
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex))) x y 0 0 1 = -1 ∧
      lagrangianDTorsion
        (lagrangianNonlinearConn
          (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex))) x y 1 0 1 = -1 := by
  have hX2 : ContDiffAt ℝ 2 planarQuadraticVortex x :=
    (contDiff_planarQuadraticVortex.of_le (by simp)).contDiffAt
  have hfun : (fun z ↦ lagrangianNonlinearConn
      (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex)) z 0 0 1) =
      fun z ↦ coordCLM (0 : Fin 2) z + coordCLM (1 : Fin 2) z := by
    ext z; exact lagrangianNonlinearConn_planarQuadraticVortex_zero_one z 0
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      coordCLM (0 : Fin 2) z + coordCLM (1 : Fin 2) z)
      (coordCLM (0 : Fin 2) + coordCLM (1 : Fin 2)) x :=
    (coordCLM 0).hasFDerivAt.add (coordCLM 1).hasFDerivAt
  rw [lagrangianDTorsion_leastSquaresLagrangian_eq_neg_partialDeriv hX2 y 0 0 1,
    lagrangianDTorsion_leastSquaresLagrangian_eq_neg_partialDeriv hX2 y 1 0 1, hfun,
    FinslerGeometry.partialDeriv_apply, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  simp [EuclideanSpace.single]

/-- **Non-Integrability Witness.** At every tangent point `(x, y)` of `ℝ²`, the horizontal
distribution induced by `planarQuadraticVortex` fails Frobenius integrability. -/
theorem not_horizDeriv_comm_eq_zero_planarQuadraticVortex (x y : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∀ f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffAt ℝ 2 f (x, y) →
        horizDeriv
            (lagrangianNonlinearConn
              (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex)))
            (fun p ↦ horizDeriv
              (lagrangianNonlinearConn
                (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex))) f p.1 p.2 1)
            x y 0 -
          horizDeriv
            (lagrangianNonlinearConn
              (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex)))
            (fun p ↦ horizDeriv
              (lagrangianNonlinearConn
                (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex))) f p.1 p.2 0)
            x y 1 = 0 := by
  let N := lagrangianNonlinearConn
    (lagrangianSemispray (leastSquaresLagrangian planarQuadraticVortex))
  have hN : ∀ i m : Fin 2, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ N p.1 p.2 i m) (x, y) := by
    intro i m
    have hfn : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ N p.1 p.2 i m) =
        fun p ↦ (Matrix.of ![![(0 : ℝ), p.1 0 + p.1 1], ![-(p.1 0 + p.1 1), 0] ] :
          Matrix (Fin 2) (Fin 2) ℝ) i m := by
      ext p; dsimp only [N]; rw [lagrangianNonlinearConn_planarQuadraticVortex]
    rw [hfn]
    have h01 : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          coordCLM (0 : Fin 2) p.1 + coordCLM (1 : Fin 2) p.1) (x, y) :=
      ((coordCLM 0).differentiableAt.comp (x, y) differentiableAt_fst).add
        ((coordCLM 1).differentiableAt.comp (x, y) differentiableAt_fst)
    fin_cases i <;> fin_cases m
    · exact differentiableAt_const 0
    · exact h01
    · exact h01.neg
    · exact differentiableAt_const 0
  rw [horizDeriv_comm_eq_zero_iff hN 0 1]
  intro hall
  have h0 := hall 0
  rw [(lagrangianDTorsion_planarQuadraticVortex x y).1] at h0
  norm_num at h0

end GradientRotationVortex

/-! ### 4. Lyapunov Stability Versus Variational Jacobi Stability -/

section LyapunovVsJacobi

variable {n : ℕ}

/-- **Lyapunov Stability vs. Variational Jacobi Instability of a Linear Sink.** For `0 < α` in
positive dimension `[NeZero n]`, the linear sink `X(x) = -α • x` has:
1. Exponentially decaying integral curves `t ↦ exp(-α t) • x₀` tending to `0` as `t → +∞`,
2. Exponentially diverging Euler--Lagrange modes `t ↦ exp(-α t) • c₁ + exp(α t) • c₂` solving the
   prolonged semispray equation, and
3. Constant positive-definite KCC deviation matrix `α² • 1`, hence global Jacobi instability. -/
theorem linearSink_lyapunov_and_jacobi_instability [NeZero n] {α : ℝ} (hα : 0 < α)
    (x₀ c₁ c₂ x y : EuclideanSpace ℝ (Fin n)) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-α * s) • x₀)
        (-α • (Real.exp (-α * t) • x₀)) t) ∧
      Tendsto (fun t : ℝ ↦ ‖Real.exp (-α * t) • x₀‖) atTop (𝓝 0) ∧
      (∀ (t : ℝ) (k : Fin n),
        deriv (deriv (fun s ↦ Real.exp (-α * s) • c₁ + Real.exp (α * s) • c₂)) t k +
          2 * lagrangianSemispray (leastSquaresLagrangian fun z ↦ -α • z)
            (Real.exp (-α * t) • c₁ + Real.exp (α * t) • c₂)
            (deriv (fun s ↦ Real.exp (-α * s) • c₁ + Real.exp (α * s) • c₂) t) k = 0) ∧
      kccDeviationMatrix
          (lagrangianSemispray (leastSquaresLagrangian fun z ↦ -α • z))
          (lagrangianNonlinearConn
            (lagrangianSemispray (leastSquaresLagrangian fun z ↦ -α • z))) x y =
        (α ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      ¬ IsJacobiStableAt
          (kccDeviationMatrix
            (lagrangianSemispray (leastSquaresLagrangian fun z ↦ -α • z))
            (lagrangianNonlinearConn
              (lagrangianSemispray (leastSquaresLagrangian fun z ↦ -α • z)))) x y := by
  let A : Matrix (Fin n) (Fin n) ℝ := (-α) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hXA : (fun z : EuclideanSpace ℝ (Fin n) ↦ -α • z) =
      fun z ↦ WithLp.toLp 2 (A.mulVec z.ofLp) := by
    ext z i; simp [A, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hA_sq : A * A = (α ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [A]
    rw [smul_mul_smul_comm, one_mul, neg_mul_neg, ← sq]
  have hexp_m : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
  have hexp_p : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
  refine ⟨fun t ↦ ?_, ?_, fun t k ↦ ?_, ?_, ?_⟩
  · simpa [smul_smul, neg_mul] using (hexp_m t).smul_const x₀
  · have hnorm : (fun t : ℝ ↦ ‖Real.exp (-α * t) • x₀‖) =
        fun t ↦ Real.exp (-α * t) * ‖x₀‖ := by
      ext t; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hnorm, ← zero_mul ‖x₀‖]
    have hlin : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    exact (Real.tendsto_exp_atBot.comp hlin).mul_const ‖x₀‖
  · let q : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ Real.exp (-α * s) • c₁ + Real.exp (α * s) • c₂
    have hq1 : ∀ s : ℝ, HasDerivAt q
        ((-α * Real.exp (-α * s)) • c₁ + (α * Real.exp (α * s)) • c₂) s :=
      fun s ↦ ((hexp_m s).smul_const c₁).add ((hexp_p s).smul_const c₂)
    have hdq : deriv q = fun s ↦ (-α * Real.exp (-α * s)) • c₁ + (α * Real.exp (α * s)) • c₂ :=
      funext fun s ↦ (hq1 s).deriv
    have hq2 : HasDerivAt (deriv q) ((α ^ 2) • q t) t := by
      rw [hdq]
      have hm2 : HasDerivAt (fun s ↦ -α * Real.exp (-α * s)) (α ^ 2 * Real.exp (-α * t)) t := by
        simpa [sq, mul_assoc] using (hexp_m t).const_mul (-α)
      have hp2 : HasDerivAt (fun s ↦ α * Real.exp (α * s)) (α ^ 2 * Real.exp (α * t)) t := by
        simpa [sq, mul_assoc] using (hexp_p t).const_mul α
      refine ((hm2.smul_const c₁).add (hp2.smul_const c₂)).congr_deriv ?_
      ext i
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hq2.deriv, hXA, lagrangianSemispray_leastSquaresLagrangian_symmLinear hA, hA_sq]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply]
    ring
  · rw [hXA, kccDeviationMatrix_leastSquaresLagrangian_symmLinear hA x y, hA_sq]
  · rw [hXA]
    exact not_isJacobiStableAt_leastSquaresLagrangian_symmLinear hA x y

/-- The canonical semispray of the standard mechanical harmonic-oscillator Lagrangian
`L(x, y) = ‖y‖² - ω₀² ‖x‖²` coincides with `harmonicOscillatorSemispray ω₀`. -/
theorem lagrangianSemispray_harmonicOscillatorLagrangian
    (ω₀ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianSemispray (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.2‖ ^ 2 - ω₀ ^ 2 * ‖p.1‖ ^ 2) x y =
      harmonicOscillatorSemispray ω₀ x y := by
  let L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ ‖p.2‖ ^ 2 - ω₀ ^ 2 * ‖p.1‖ ^ 2
  have hvel : ∀ (z v : EuclideanSpace ℝ (Fin n)) (k : Fin n),
      velPartial L z v k = 2 * v k := by
    intro z v k
    have hfun : (fun u ↦ L (z, u)) =
        fun u ↦ ∑ j : Fin n, coordCLM j u * coordCLM j u - ω₀ ^ 2 * ‖z‖ ^ 2 := by
      ext u; dsimp only [L]; rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]
    have hd : HasFDerivAt (fun u ↦ ∑ j : Fin n, coordCLM j u * coordCLM j u - ω₀ ^ 2 * ‖z‖ ^ 2)
        (∑ j : Fin n, (2 * v j) • coordCLM j) v := by
      refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).sub_const _
      simpa only [PiLp.proj_apply, ← add_smul, ← two_mul] using
        (coordCLM j).hasFDerivAt.fun_mul (coordCLM j).hasFDerivAt
    rw [velPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    simp [EuclideanSpace.single]
  have hmix : ∀ j k : Fin n, mixedPartial L x y j k = 0 := fun j k ↦ by
    have hfun : (fun z ↦ velPartial L z y k) = fun _ ↦ 2 * y k := funext fun z ↦ hvel z y k
    rw [mixedPartial_apply, hfun]
    simp [FinslerGeometry.partialDeriv_apply]
  have hpos : ∀ k : Fin n, posPartial L x y k = -(2 * ω₀ ^ 2 * x k) := fun k ↦ by
    have hfun : (fun z ↦ L (z, y)) =
        fun z ↦ ‖y‖ ^ 2 - ω₀ ^ 2 * ∑ j : Fin n, coordCLM j z * coordCLM j z := by
      ext z; dsimp only [L]; nth_rw 2 [EuclideanSpace.real_norm_sq_eq]; simp [sq]
    have hsq : HasFDerivAt (fun z ↦ ∑ j : Fin n, coordCLM j z * coordCLM j z)
        (∑ j : Fin n, (2 * x j) • coordCLM j) x := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      simpa only [PiLp.proj_apply, ← add_smul, ← two_mul] using
        (coordCLM j).hasFDerivAt.fun_mul (coordCLM j).hasFDerivAt
    have hd := (hsq.const_mul (ω₀ ^ 2)).const_sub (‖y‖ ^ 2)
    rw [posPartial_apply, hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
    simp only [neg_apply, smul_apply, sum_apply, PiLp.proj_apply, single_coord, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  change lagrangianSemispray L x y = harmonicOscillatorSemispray ω₀ x y
  ext k
  rw [lagrangianSemispray_apply, harmonicOscillatorSemispray_apply, hpos k]
  simp only [hmix, zero_mul, Finset.sum_const_zero, zero_sub, neg_neg]
  ring

end LyapunovVsJacobi

end PaperLib.LagrangeHamilton
