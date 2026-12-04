/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.DynamicalSystem
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.ClosedBallConvergence
import PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.PolyhedralConvergence

/-!
# Convergence Corollaries, Strongly Convex Base Case, and Sharpness for DCA

This module builds on
`PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.ClosedBallConvergence` and
`PaperLib.Optimization.Nonconvex.IndefiniteQuadratic.PolyhedralConvergence` to provide:

1. **Standard corollaries for explicit and implicit DCA sequences from arbitrary starting points**:
   - `PaperLib.Optimization.tendsto_explicitDCASeq_of_isConvexPolyhedron`,
     `PaperLib.Optimization.rpow_eventually_le_explicitDCASeq_of_isConvexPolyhedron`,
     `PaperLib.Optimization.nonempty_kktPointSet_closedBall`,
     `PaperLib.Optimization.tendsto_implicitDCASeq_of_isConvexPolyhedron`,
     `PaperLib.Optimization.rpow_eventually_le_implicitDCASeq_of_isConvexPolyhedron`.
2. **Constructive strongly convex base case and sharpness counterexamples**:
   - `PaperLib.Optimization.tendsto_explicitDCASeq_of_stronglyConvex`: contraction proof of global
     $R$-linear convergence (`Optimization.ConvergesRLinearlyTo`) of
     `PaperLib.Optimization.explicitDCASeq` on `EuclideanSpace ℝ ι` (`[Nonempty ι]`) when `Q` is
     symmetric positive definite (`0 < hQ.minEigenvalue`) and `hQ.maxEigenvalue < ρ`, establishing
     uniqueness of the KKT limit point and the explicit contraction bound
     `‖explicitDCASeq Q q C ρ x0 k - xBar‖ ≤ ‖x0 - xBar‖ * (1 - hQ.minEigenvalue / ρ) ^ k`.
   - `PaperLib.Optimization.not_tendsto_explicitDCASeq_of_rho_le_largestEigenvalue`: concrete 1D
     counterexample (`Q = 1`, `C = Metric.closedBall 0 1`, `ρ = 1 / 2 ≤ hQ.maxEigenvalue`,
     `x0 = 1`) showing `x^k = (-1)^k x^0` and divergence.
   - `PaperLib.Optimization.not_tendsto_implicitDCASeq_of_not_exists_minOn`: concrete 1D
     counterexample on the unbounded polyhedron `C = {x | 0 ≤ x 0}` (`Q = -1`,
     `ρ = 2 > -hQ.minEigenvalue`, `x0 = 1`) showing `Optimization.quadProgObjective Q q` is
     unbounded below on `C` (no global minimizer exists) while `x^k = 2^k x^0` diverges.

## Main results

- `PaperLib.Optimization.tendsto_explicitDCASeq_of_isConvexPolyhedron`,
  `PaperLib.Optimization.rpow_eventually_le_explicitDCASeq_of_isConvexPolyhedron`,
  `PaperLib.Optimization.nonempty_kktPointSet_closedBall`,
  `PaperLib.Optimization.tendsto_implicitDCASeq_of_isConvexPolyhedron`,
  `PaperLib.Optimization.rpow_eventually_le_implicitDCASeq_of_isConvexPolyhedron`.
- `PaperLib.Optimization.tendsto_explicitDCASeq_of_stronglyConvex`,
  `PaperLib.Optimization.not_tendsto_explicitDCASeq_of_rho_le_largestEigenvalue`,
  `PaperLib.Optimization.not_tendsto_implicitDCASeq_of_not_exists_minOn`.

## References

- Hoai An Le Thi and Tao Pham Dinh, *Solving a Class of Linearly Constrained Indefinite
  Quadratic Problems by D.C. Algorithms*, Journal of Global Optimization, 1997,
  DOI `10.1023/a:1008288411710`.
- Tao Pham Dinh and Hoai An Le Thi, *Convex analysis approach to d.c. programming: Theory,
  Algorithm and Applications*, Acta Mathematica Vietnamica, 1997.
- Hoai An Le Thi and Tao Pham Dinh, *The DC (Difference of Convex Functions) Programming and
  DCA Revisited with DC Models of Real World Nonconvex Optimization Problems*, Annals of
  Operations Research, 2005, DOI `10.1007/s10479-004-5022-1`.
- Hoang Ngoc Tuan and Nguyen Dong Yen, *Convergence of Pham Dinh–Le Thi's algorithm for the
  trust-region subproblem*, Journal of Global Optimization, 55 (2013), 337–347,
  DOI `10.1007/s10898-011-9820-0`.
- Hoang Ngoc Tuan, *Linear convergence of a type of DCA sequences in nonconvex quadratic
  programming*, Journal of Mathematical Analysis and Applications 423 (2015), 1311–1319.
- T. H. Cuong, Y. Lim, and N. D. Yen, *On a solution method in indefinite quadratic programming
  under linear constraints*, Optimization 73 (2024), 1087–1112.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix NNReal
open Optimization

namespace PaperLib.Optimization

/-! ### 1. Convergence Corollaries -/

section DCAConvergenceCorollaries

private lemma explicitDCASeq_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) (k : ℕ) :
    explicitDCASeq Q q C ρ x0 (k + 1) =
      explicitDCASeq Q q C ρ (explicitDCAStep Q q C ρ x0) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [explicitDCASeq_succ, ih, explicitDCASeq_succ]

private lemma implicitDCASeq_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) (C : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (x0 : EuclideanSpace ℝ ι) (k : ℕ) :
    implicitDCASeq Q q C ρ x0 (k + 1) =
      implicitDCASeq Q q C ρ (implicitDCAStep Q q C ρ x0) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [implicitDCASeq_succ, ih, implicitDCASeq_succ]

private lemma convergesRLinearlyTo_of_succ {H : Type*} [PseudoMetricSpace H]
    {x : ℕ → H} {xBar : H} (h : ConvergesRLinearlyTo (fun k ↦ x (k + 1)) xBar) :
    ConvergesRLinearlyTo x xBar := by
  rcases h with ⟨μ, hμ, c, _hc, k₀, hk₀⟩
  refine convergesRLinearlyTo_of_eventually_le hμ.1 hμ.2 (C := c / μ)
    (eventually_atTop.mpr ⟨k₀ + 1, fun k hk ↦ ?_⟩)
  have hk1 : k₀ ≤ k - 1 := by omega
  have hsub : (k - 1) + 1 = k := by omega
  have hbound : dist (x k) xBar ≤ c * μ ^ (k - 1) := by
    simpa [hsub] using hk₀ (k - 1) hk1
  calc dist (x k) xBar ≤ c * μ ^ (k - 1) := hbound
    _ = (c / μ) * μ ^ k := by
      conv_rhs => rw [← hsub, pow_succ]
      field_simp [hμ.1.ne']

private lemma convergesRLinearlyTo_explicitDCASeq_of_isConvexPolyhedron
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : hQ.maxEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ xBar ∈ kktPointSet Q q C, ConvergesRLinearlyTo (explicitDCASeq Q q C ρ x0) xBar := by
  have hx1 : explicitDCAStep Q q C ρ x0 ∈ C := explicitDCAStep_mem Q q hne hclosed hconv ρ x0
  obtain ⟨xBar, hxBar, hrlin⟩ :=
    tuan_dca_explicit_polyhedral_rLinear hQ q hne hclosed hconv hpoly hρ_pos hρ_eig hexists_min hx1
  have heq : (fun k ↦ explicitDCASeq Q q C ρ x0 (k + 1)) =
      explicitDCASeq Q q C ρ (explicitDCAStep Q q C ρ x0) :=
    funext (explicitDCASeq_add_one Q q C ρ x0)
  rw [← heq] at hrlin
  exact ⟨xBar, hxBar, convergesRLinearlyTo_of_succ hrlin⟩

private lemma convergesRLinearlyTo_implicitDCASeq_of_isConvexPolyhedron
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -hQ.minEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ xBar ∈ kktPointSet Q q C, ConvergesRLinearlyTo (implicitDCASeq Q q C ρ x0) xBar := by
  have hρ_sym : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ := by
    have heig : (Matrix.isHermitian_symPart Q).minEigenvalue = hQ.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr (symPart_eq_self_of_isHermitian hQ)
        (Matrix.isHermitian_symPart Q) hQ
    linarith
  have hx1 : implicitDCAStep Q q C ρ x0 ∈ C :=
    implicitDCAStep_mem Q q hne hclosed hconv hρ_sym x0
  obtain ⟨xBar, hxBar, hrlin⟩ :=
    cuong_lim_yen_dca_implicit_polyhedral_rLinear hQ q hne hclosed hconv hpoly hρ_pos hρ_eig
      hexists_min hx1
  have heq : (fun k ↦ implicitDCASeq Q q C ρ x0 (k + 1)) =
      implicitDCASeq Q q C ρ (implicitDCAStep Q q C ρ x0) :=
    funext (implicitDCASeq_add_one Q q C ρ x0)
  rw [← heq] at hrlin
  exact ⟨xBar, hxBar, convergesRLinearlyTo_of_succ hrlin⟩

/-- Sequence convergence of explicit DCA on nonempty polyhedral convex sets from any starting
point `x0 : EuclideanSpace ℝ (Fin n)`, under global minimizer existence and
`hQ.maxEigenvalue < ρ`. -/
theorem tendsto_explicitDCASeq_of_isConvexPolyhedron
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : hQ.maxEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ xBar ∈ kktPointSet Q q C, Tendsto (explicitDCASeq Q q C ρ x0) atTop (𝓝 xBar) := by
  obtain ⟨xBar, hxBar, hrlin⟩ :=
    convergesRLinearlyTo_explicitDCASeq_of_isConvexPolyhedron
      hQ q hne hclosed hconv hpoly hρ_pos hρ_eig hexists_min x0
  exact ⟨xBar, hxBar, hrlin.tendsto⟩

/-- Root-test exponential decay bound for explicit DCA on nonempty polyhedral convex sets from
any starting point `x0 : EuclideanSpace ℝ (Fin n)`. -/
theorem rpow_eventually_le_explicitDCASeq_of_isConvexPolyhedron
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : hQ.maxEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ xBar ∈ kktPointSet Q q C,
      ∃ r < (1 : ℝ), ∀ᶠ k : ℕ in atTop,
        ‖explicitDCASeq Q q C ρ x0 k - xBar‖ ^ (1 / (k : ℝ)) ≤ r := by
  obtain ⟨xBar, hxBar, hrlin⟩ :=
    convergesRLinearlyTo_explicitDCASeq_of_isConvexPolyhedron
      hQ q hne hclosed hconv hpoly hρ_pos hρ_eig hexists_min x0
  exact ⟨xBar, hxBar, (convergesRLinearlyTo_iff_rpow_eventually_le _ xBar).mp hrlin⟩

/-- Nonemptiness of the KKT point set on closed Euclidean balls of positive radius (`n ≥ 1`)
obtained as the limit of explicit DCA trajectories from `0`. -/
theorem nonempty_kktPointSet_closedBall
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (kktPointSet Q q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).Nonempty := by
  let ρ : ℝ := max 1 (hQ.maxEigenvalue + 1)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hρ_eig : hQ.maxEigenvalue < ρ := lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 r :=
    Metric.mem_closedBall_self hr.le
  obtain ⟨xBar, hxBar, -⟩ :=
    tuan_yen_dca_explicit_closedBall_tendsto hQ q hr hρ_pos hρ_eig h0
  exact ⟨xBar, hxBar⟩

/-- Sequence convergence of implicit DCA on nonempty polyhedral convex sets from any starting
point `x0 : EuclideanSpace ℝ (Fin n)`, under global minimizer existence and
`-hQ.minEigenvalue < ρ`. -/
theorem tendsto_implicitDCASeq_of_isConvexPolyhedron
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -hQ.minEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ xBar ∈ kktPointSet Q q C, Tendsto (implicitDCASeq Q q C ρ x0) atTop (𝓝 xBar) := by
  obtain ⟨xBar, hxBar, hrlin⟩ :=
    convergesRLinearlyTo_implicitDCASeq_of_isConvexPolyhedron
      hQ q hne hclosed hconv hpoly hρ_pos hρ_eig hexists_min x0
  exact ⟨xBar, hxBar, hrlin.tendsto⟩

/-- Root-test exponential decay bound for implicit DCA on nonempty polyhedral convex sets from
any starting point `x0 : EuclideanSpace ℝ (Fin n)`. -/
theorem rpow_eventually_le_implicitDCASeq_of_isConvexPolyhedron
    {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hpoly : TauCeti.IsConvexPolyhedron C) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -hQ.minEigenvalue < ρ)
    (hexists_min : ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ xBar ∈ kktPointSet Q q C,
      ∃ r < (1 : ℝ), ∀ᶠ k : ℕ in atTop,
        ‖implicitDCASeq Q q C ρ x0 k - xBar‖ ^ (1 / (k : ℝ)) ≤ r := by
  obtain ⟨xBar, hxBar, hrlin⟩ :=
    convergesRLinearlyTo_implicitDCASeq_of_isConvexPolyhedron
      hQ q hne hclosed hconv hpoly hρ_pos hρ_eig hexists_min x0
  exact ⟨xBar, hxBar, (convergesRLinearlyTo_iff_rpow_eventually_le _ xBar).mp hrlin⟩

end DCAConvergenceCorollaries

/-! ### 2. Constructive Base Case and Sharpness Counterexamples -/

section BaseCaseAndSharpness

private lemma contract_sub_of_posDef_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (hlam_pos : 0 < hQ.minEigenvalue)
    {ρ : ℝ} (hρ_eig : hQ.maxEigenvalue < ρ) (v : EuclideanSpace ℝ ι) :
    ‖v - ρ⁻¹ • Matrix.toEuclideanLin Q v‖ ≤ (1 - hQ.minEigenvalue / ρ) * ‖v‖ := by
  have hρ_pos : 0 < ρ :=
    (hlam_pos.trans_le hQ.minEigenvalue_le_maxEigenvalue).trans hρ_eig
  set lamMin : ℝ := hQ.minEigenvalue
  set U : Matrix ι ι ℝ := (hQ.eigenvectorUnitary : Matrix ι ι ℝ)
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    simpa [U, hstar] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, hstar] using Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal hQ.eigenvalues * Uᵀ := by
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hQ.spectral_theorem
  have hdot_orth : ∀ z : ι → ℝ, dotProduct (U *ᵥ z) (U *ᵥ z) = dotProduct z z := by
    intro z
    calc
      dotProduct (U *ᵥ z) (U *ᵥ z)
          = dotProduct (z ᵥ* Uᵀ) (U *ᵥ z) := by rw [← Matrix.vecMul_transpose U z]
      _ = dotProduct z (Uᵀ *ᵥ (U *ᵥ z)) := (dotProduct_mulVec _ _ _).symm
      _ = dotProduct z ((Uᵀ * U) *ᵥ z) := by rw [mulVec_mulVec]
      _ = dotProduct z z := by rw [hUtU, one_mulVec]
  let c : ι → ℝ := Uᵀ *ᵥ v.ofLp
  let d : ι → ℝ := fun i ↦ (1 - hQ.eigenvalues i / ρ) * c i
  have hvec_eq : (v - ρ⁻¹ • Matrix.toEuclideanLin Q v).ofLp = U *ᵥ d := by
    have hv_eq : v.ofLp = U *ᵥ c := by
      dsimp [c]
      rw [mulVec_mulVec, hUU, one_mulVec]
    have hQv_eq :
        (Matrix.toEuclideanLin Q v).ofLp =
          U *ᵥ (fun i ↦ hQ.eigenvalues i * c i) := by
      have h1 : (Matrix.toEuclideanLin Q v).ofLp = Q *ᵥ v.ofLp := by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [h1]
      calc
        Q *ᵥ v.ofLp
            = (U * (Matrix.diagonal hQ.eigenvalues * Uᵀ)) *ᵥ v.ofLp := by
              conv_lhs => rw [hspec]
              rw [Matrix.mul_assoc]
        _ = U *ᵥ (Matrix.diagonal hQ.eigenvalues *ᵥ c) := by
              dsimp [c]
              rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = U *ᵥ (fun i ↦ hQ.eigenvalues i * c i) := by
              congr 1
              ext i
              simp [mulVec_diagonal]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hv_eq, hQv_eq]
    simp only [mulVec, dotProduct, d, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hθ_nonneg : 0 ≤ 1 - lamMin / ρ := by
    have hle1 : lamMin / ρ ≤ 1 := by
      rw [div_le_one hρ_pos]
      exact hQ.minEigenvalue_le_maxEigenvalue.trans hρ_eig.le
    linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hθ_nonneg (norm_nonneg _)), mul_pow]
  have hnorm_lhs :
      ‖v - ρ⁻¹ • Matrix.toEuclideanLin Q v‖ ^ 2 = ∑ i : ι, (d i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hdot :
        dotProduct (v - ρ⁻¹ • Matrix.toEuclideanLin Q v).ofLp
          (v - ρ⁻¹ • Matrix.toEuclideanLin Q v).ofLp = ∑ i : ι, (d i) ^ 2 := by
      rw [hvec_eq, hdot_orth]
      simp [dotProduct, pow_two]
    simpa [dotProduct, pow_two] using hdot
  have hnorm_rhs : ‖v‖ ^ 2 = ∑ i : ι, (c i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hv_eq : v.ofLp = U *ᵥ c := by
      dsimp [c]
      rw [mulVec_mulVec, hUU, one_mulVec]
    have hdot : dotProduct v.ofLp v.ofLp = ∑ i : ι, (c i) ^ 2 := by
      rw [hv_eq, hdot_orth]
      simp [dotProduct, pow_two]
    simpa [dotProduct, pow_two] using hdot
  rw [hnorm_lhs, hnorm_rhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig_ge : lamMin ≤ hQ.eigenvalues i := hQ.minEigenvalue_le_eigenvalues i
  have heig_le : hQ.eigenvalues i ≤ hQ.maxEigenvalue := hQ.eigenvalues_le_maxEigenvalue i
  have h1_nonneg : 0 ≤ 1 - hQ.eigenvalues i / ρ := by
    have hdiv_le : hQ.eigenvalues i / ρ ≤ 1 := (div_le_one hρ_pos).mpr (heig_le.trans hρ_eig.le)
    linarith
  have h1_le : 1 - hQ.eigenvalues i / ρ ≤ 1 - lamMin / ρ := by
    have hdiv_ge : lamMin / ρ ≤ hQ.eigenvalues i / ρ :=
      div_le_div_of_nonneg_right heig_ge hρ_pos.le
    linarith
  have hsq_le : (1 - hQ.eigenvalues i / ρ) ^ 2 ≤ (1 - lamMin / ρ) ^ 2 :=
    pow_le_pow_left₀ h1_nonneg h1_le 2
  dsimp [d]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

/-- **Constructive strongly convex base case (under standard Lean axioms)**: when `Q` is symmetric
positive definite (`0 < hQ.minEigenvalue`), `hQ.maxEigenvalue < ρ`, and `C` is a nonempty closed
convex set, the explicit DCA sequence `explicitDCASeq Q q C ρ x0` converges $R$-linearly (with
contraction factor `1 - hQ.minEigenvalue / ρ < 1` and explicit bound
`‖explicitDCASeq Q q C ρ x0 k - xBar‖ ≤ ‖x0 - xBar‖ * (1 - hQ.minEigenvalue / ρ) ^ k`) to the
unique Karush–Kuhn–Tucker point `xBar ∈ kktPointSet Q q C` for any starting point `x0`. -/
theorem tendsto_explicitDCASeq_of_stronglyConvex
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian)
    (hlam_pos : 0 < hQ.minEigenvalue)
    (q : EuclideanSpace ℝ ι) {C : Set (EuclideanSpace ℝ ι)}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {ρ : ℝ} (hρ_eig : hQ.maxEigenvalue < ρ)
    (x0 : EuclideanSpace ℝ ι) :
    ∃ xBar ∈ kktPointSet Q q C,
      (∀ y ∈ kktPointSet Q q C, y = xBar) ∧
      ConvergesRLinearlyTo (explicitDCASeq Q q C ρ x0) xBar ∧
      1 - hQ.minEigenvalue / ρ < 1 ∧
      ∀ k : ℕ, ‖explicitDCASeq Q q C ρ x0 k - xBar‖ ≤
        ‖x0 - xBar‖ * (1 - hQ.minEigenvalue / ρ) ^ k := by
  have hρ_pos : 0 < ρ :=
    (hlam_pos.trans_le hQ.minEigenvalue_le_maxEigenvalue).trans hρ_eig
  have hsm :
      GameTheory.IsStronglyMonotoneOperatorOn C hQ.minEigenvalue
        (fun x ↦ Matrix.toEuclideanLin Q x + q) := by
    intro x _ y _
    have hdiff :
        (Matrix.toEuclideanLin Q x + q) - (Matrix.toEuclideanLin Q y + q) =
          Matrix.toEuclideanLin Q (x - y) := by
      rw [map_sub]
      abel
    rw [hdiff]
    have hray := hQ.minEigenvalue_mul_norm_sq_le_re_inner (x - y)
    rwa [RCLike.re_to_real, real_inner_comm] at hray
  let LLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin Q
  let LCont : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    ⟨LLin, LLin.continuous_of_finiteDimensional⟩
  let lamMin : ℝ := hQ.minEigenvalue
  have hlip : ∀ x ∈ C, ∀ y ∈ C,
      ‖(Matrix.toEuclideanLin Q x + q) - (Matrix.toEuclideanLin Q y + q)‖ ≤
        max lamMin ‖LCont‖ * ‖x - y‖ := by
    intro x _ y _
    have hsub :
        (Matrix.toEuclideanLin Q x + q) - (Matrix.toEuclideanLin Q y + q) = LCont (x - y) := by
      change (Matrix.toEuclideanLin Q x + q) - (Matrix.toEuclideanLin Q y + q) = LLin (x - y)
      rw [map_sub]
      abel
    rw [hsub]
    exact (LCont.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (le_max_right lamMin ‖LCont‖) (norm_nonneg _))
  obtain ⟨xBar, hxBar_vi, hxBar_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hne hclosed.isComplete hconv hlam_pos (le_max_left lamMin ‖LCont‖) hsm hlip
  have hxBar_kkt : xBar ∈ kktPointSet Q q C :=
    (isKKTPoint_iff_isVariationalInequalitySol Q q C xBar).mpr hxBar_vi
  have hkkt_uniq : ∀ y ∈ kktPointSet Q q C, y = xBar := fun y hy ↦
    hxBar_uniq y ((isKKTPoint_iff_isVariationalInequalitySol Q q C y).mp hy)
  have hfix : explicitDCAStep Q q C ρ xBar = xBar := by
    rw [explicitDCAStep_def]
    refine ((eq_metricProj_iff hne hclosed hconv).mpr ⟨hxBar_kkt.mem, fun y hy ↦ ?_⟩).symm
    rw [sub_sub_cancel_left, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
      neg_nonpos]
    exact mul_nonneg (inv_nonneg.mpr hρ_pos.le) (hxBar_kkt.inner_nonneg hy)
  let θ : ℝ := 1 - hQ.minEigenvalue / ρ
  have hθ_lt : θ < 1 := by
    have hdiv_pos : 0 < hQ.minEigenvalue / ρ := div_pos hlam_pos hρ_pos
    linarith
  have hθ_pos : 0 < θ := by
    have hdiv_lt : hQ.minEigenvalue / ρ < 1 := by
      rw [div_lt_one hρ_pos]
      exact hQ.minEigenvalue_le_maxEigenvalue.trans_lt hρ_eig
    linarith
  have hstep_contr : ∀ x, ‖explicitDCAStep Q q C ρ x - xBar‖ ≤ θ * ‖x - xBar‖ := by
    intro x
    nth_rw 1 [← hfix]
    have hproj := (lipschitzWith_one_metricProj C).dist_le_mul
      (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q))
      (xBar - ρ⁻¹ • (Matrix.toEuclideanLin Q xBar + q))
    have hdiff :
        (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)) -
            (xBar - ρ⁻¹ • (Matrix.toEuclideanLin Q xBar + q)) =
          (x - xBar) - ρ⁻¹ • Matrix.toEuclideanLin Q (x - xBar) := by
      rw [map_sub, smul_add, smul_add, smul_sub]
      abel
    have hnorm_proj :
        ‖explicitDCAStep Q q C ρ x - explicitDCAStep Q q C ρ xBar‖ ≤
          ‖(x - xBar) - ρ⁻¹ • Matrix.toEuclideanLin Q (x - xBar)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, explicitDCAStep_def, explicitDCAStep_def]
      calc
        dist (metricProj C (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q)))
            (metricProj C (xBar - ρ⁻¹ • (Matrix.toEuclideanLin Q xBar + q)))
            ≤ (1 : ℝ≥0) * dist (x - ρ⁻¹ • (Matrix.toEuclideanLin Q x + q))
                (xBar - ρ⁻¹ • (Matrix.toEuclideanLin Q xBar + q)) := hproj
        _ = ‖(x - xBar) - ρ⁻¹ • Matrix.toEuclideanLin Q (x - xBar)‖ := by
              rw [NNReal.coe_one, one_mul, dist_eq_norm, hdiff]
    exact hnorm_proj.trans (contract_sub_of_posDef_le hQ hlam_pos hρ_eig (x - xBar))
  have hgeom : ∀ k : ℕ, ‖explicitDCASeq Q q C ρ x0 k - xBar‖ ≤ ‖x0 - xBar‖ * θ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [explicitDCASeq_succ, pow_succ]
      calc
        ‖explicitDCAStep Q q C ρ (explicitDCASeq Q q C ρ x0 k) - xBar‖
            ≤ θ * ‖explicitDCASeq Q q C ρ x0 k - xBar‖ := hstep_contr _
        _ ≤ θ * (‖x0 - xBar‖ * θ ^ k) := mul_le_mul_of_nonneg_left ih hθ_pos.le
        _ = ‖x0 - xBar‖ * (θ ^ k * θ) := by ring
  have hrlin : ConvergesRLinearlyTo (explicitDCASeq Q q C ρ x0) xBar :=
    convergesRLinearlyTo_of_eventually_le hθ_pos hθ_lt
      (Eventually.of_forall fun k ↦ by simpa only [dist_eq_norm] using hgeom k)
  exact ⟨xBar, hxBar_kkt, hkkt_uniq, hrlin, hθ_lt, hgeom⟩

/-- **Sharpness counterexample for the spectral condition `hQ.maxEigenvalue < ρ`
(under standard Lean axioms)**: for `n = 1`, `Q = 1` (`hQ.maxEigenvalue = 1`), `q = 0`,
`C = Metric.closedBall 0 1`, `ρ = 1 / 2` (`0 < ρ` and `ρ ≤ hQ.maxEigenvalue`), and
`x0 = WithLp.toLp 2 (fun _ ↦ 1) ∈ C`, the explicit DCA sequence satisfies `x^k = (-1)^k • x^0`
and does not converge to any limit. -/
theorem not_tendsto_explicitDCASeq_of_rho_le_largestEigenvalue :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hQ : Q.IsHermitian := Matrix.isHermitian_one
    let q : EuclideanSpace ℝ (Fin 1) := 0
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ρ : ℝ := 1 / 2
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    0 < ρ ∧ ρ ≤ hQ.maxEigenvalue ∧ x0 ∈ C ∧
      (∀ k : ℕ, explicitDCASeq Q q C ρ x0 k = ((-1 : ℝ) ^ k) • x0) ∧
      ¬ ∃ xBar : EuclideanSpace ℝ (Fin 1),
        Tendsto (explicitDCASeq Q q C ρ x0) atTop (𝓝 xBar) := by
  intro Q hQ q C ρ x0
  have hnorm_x0 : ‖x0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [x0]
  have hx0_mem : x0 ∈ C := by
    simp [C, Metric.mem_closedBall, dist_zero_right, hnorm_x0]
  have hρ_le : ρ ≤ hQ.maxEigenvalue := by
    have hge := hQ.re_inner_le_maxEigenvalue_mul_norm_sq x0
    rw [RCLike.re_to_real, real_inner_comm] at hge
    have hid : Matrix.toEuclideanLin Q x0 = x0 := by
      simp [Q, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hid, real_inner_self_eq_norm_sq, hnorm_x0, one_pow, mul_one] at hge
    dsimp [ρ]
    linarith
  have hstep_neg : ∀ u ∈ C, explicitDCAStep Q q C ρ u = -u := by
    intro u hu
    have hneg_mem : -u ∈ C := by
      simpa [C, Metric.mem_closedBall, dist_zero_right, norm_neg] using hu
    have hu_eq : u - ρ⁻¹ • (Matrix.toEuclideanLin Q u + q) = -u := by
      have hid : Matrix.toEuclideanLin Q u = u := by
        simp [Q, Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hq0 : q = 0 := rfl
      rw [hid, hq0, add_zero]
      ext i
      simp [ρ]
      ring
    rw [explicitDCAStep_def, hu_eq, metricProj_eq_self hneg_mem]
  have hseq : ∀ k : ℕ, explicitDCASeq Q q C ρ x0 k = ((-1 : ℝ) ^ k) • x0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [explicitDCASeq_succ, ih]
      have hmemk : ((-1 : ℝ) ^ k) • x0 ∈ C := by
        simp [C, Metric.mem_closedBall, dist_zero_right, norm_smul, hnorm_x0]
      rw [hstep_neg _ hmemk, pow_succ, mul_smul, neg_one_smul, smul_neg]
  refine ⟨by norm_num [ρ], hρ_le, hx0_mem, hseq, ?_⟩
  rintro ⟨xBar, hxBar⟩
  have heven : Tendsto (fun m : ℕ ↦ explicitDCASeq Q q C ρ x0 (2 * m)) atTop (𝓝 xBar) :=
    hxBar.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hodd : Tendsto (fun m : ℕ ↦ explicitDCASeq Q q C ρ x0 (2 * m + 1)) atTop (𝓝 xBar) :=
    hxBar.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have heven_eq : (fun m : ℕ ↦ explicitDCASeq Q q C ρ x0 (2 * m)) = fun _ ↦ x0 := by
    ext m
    rw [hseq, pow_mul, neg_one_sq, one_pow, one_smul]
  have hodd_eq : (fun m : ℕ ↦ explicitDCASeq Q q C ρ x0 (2 * m + 1)) = fun _ ↦ -x0 := by
    ext m
    rw [hseq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_smul]
  rw [heven_eq] at heven
  rw [hodd_eq] at hodd
  have hx_eq : xBar = x0 := tendsto_nhds_unique heven tendsto_const_nhds
  have hx_eq' : xBar = -x0 := tendsto_nhds_unique hodd tendsto_const_nhds
  have hx0_zero : x0 = 0 := by
    have h2 : x0 + x0 = 0 := by
      have : x0 = -x0 := hx_eq.symm.trans hx_eq'
      calc
        x0 + x0 = (-x0) + x0 := by nth_rw 1 [this]
        _ = 0 := neg_add_cancel x0
    have h2' : (2 : ℝ) • x0 = 0 := by
      rw [two_smul]
      exact h2
    exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
  rw [hx0_zero, norm_zero] at hnorm_x0
  norm_num at hnorm_x0

/-- **Sharpness counterexample for the global solution existence hypothesis
(under standard Lean axioms)**: on the unbounded polyhedral convex set `C = {x | 0 ≤ x 0}`
in `EuclideanSpace ℝ (Fin 1)`, with `Q = -1`, `q = 0`, and `ρ = 2 > -hQ.minEigenvalue`,
`quadProgObjective Q q` is unbounded below on `C` (hence admits no global minimizer on `C`),
and the implicit DCA sequence starting at `x0 = 1 ∈ C` satisfies `x^k = 2^k • x^0` and
diverges. -/
theorem not_tendsto_implicitDCASeq_of_not_exists_minOn :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
    let hQ : Q.IsHermitian := Matrix.isHermitian_one.neg
    let q : EuclideanSpace ℝ (Fin 1) := 0
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
    let ρ : ℝ := 2
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ TauCeti.IsConvexPolyhedron C ∧
      0 < ρ ∧ -hQ.minEigenvalue < ρ ∧ x0 ∈ C ∧
      ¬ BddBelow (quadProgObjective Q q '' C) ∧
      (¬ ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar) ∧
      (∀ k : ℕ, implicitDCASeq Q q C ρ x0 k = ((2 : ℝ) ^ k) • x0) ∧
      ¬ ∃ xBar : EuclideanSpace ℝ (Fin 1),
        Tendsto (implicitDCASeq Q q C ρ x0) atTop (𝓝 xBar) := by
  intro Q hQ q C ρ x0
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      left_inv := fun x ↦ by
        ext i
        fin_cases i
        rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
      continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id) }
  let g : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := (-e.toContinuousLinearMap).toContinuousAffineMap
  have hC_eq : C = {x | g x ≤ 0} := by
    ext x
    change 0 ≤ x 0 ↔ -x 0 ≤ 0
    exact neg_nonpos.symm
  have hpoly : TauCeti.IsConvexPolyhedron C := by
    rw [hC_eq]
    exact TauCeti.isConvexPolyhedron_setOf_le g
  have hclosed : IsClosed C := hpoly.isClosed
  have hconv : Convex ℝ C := hpoly.convex
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ C ↔ 0 ≤ x 0 := fun _ ↦ Iff.rfl
  have hnorm_x0 : ‖x0‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [x0]
  have hx0_mem : x0 ∈ C := (hmem_iff x0).mpr zero_le_one
  have hne : C.Nonempty := ⟨x0, hx0_mem⟩
  have hQ_neg : ∀ w : EuclideanSpace ℝ (Fin 1), Matrix.toEuclideanLin Q w = -w := by
    intro w
    simp [Q, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hspec_eq : hQ.minEigenvalue = -1 :=
    (Matrix.IsHermitian.minEigenvalue_neg (Matrix.isHermitian_one (n := Fin 1) (α := ℝ))).trans
      (congrArg Neg.neg Matrix.IsHermitian.maxEigenvalue_one)
  have hρ_eig : -hQ.minEigenvalue < ρ := by
    rw [hspec_eq]
    dsimp [ρ]
    norm_num
  have hnot_bdd : ¬ BddBelow (quadProgObjective Q q '' C) := by
    rintro ⟨M, hM⟩
    let m : ℝ := max 1 (2 * |M| + 2)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ m)
    have hyC : y ∈ C := (hmem_iff y).mpr (le_trans zero_le_one (le_max_left _ _))
    have hy_val : quadProgObjective Q q y = -(1 / 2 : ℝ) * m ^ 2 := by
      rw [quadProgObjective_apply]
      have hq0 : ⟪q, y⟫_ℝ = 0 := by
        change ⟪(0 : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ = 0
        exact inner_zero_left y
      rw [hq0, add_zero, hQ_neg, inner_neg_right, real_inner_self_eq_norm_sq,
        PiLp.norm_sq_eq_of_L2]
      simp [y, pow_two]
    have hM_le : M ≤ quadProgObjective Q q y := hM ⟨y, hyC, rfl⟩
    rw [hy_val] at hM_le
    nlinarith [le_max_left (1 : ℝ) (2 * |M| + 2), le_max_right (1 : ℝ) (2 * |M| + 2),
      neg_le_abs M]
  have hno_min : ¬ ∃ xStar ∈ C, IsMinOn (quadProgObjective Q q) C xStar := by
    rintro ⟨xStar, _hxStar, hmin⟩
    exact hnot_bdd ⟨quadProgObjective Q q xStar, fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hmin hy⟩
  have hstep : ∀ u : EuclideanSpace ℝ (Fin 1), 0 ≤ u 0 →
      implicitDCAStep Q q C ρ u = (2 : ℝ) • u := by
    intro u hu
    have hρ_sym : -(Matrix.isHermitian_symPart Q).minEigenvalue < ρ := by
      have heig : (Matrix.isHermitian_symPart Q).minEigenvalue = hQ.minEigenvalue :=
        Matrix.IsHermitian.minEigenvalue_congr (symPart_eq_self_of_isHermitian hQ)
          (Matrix.isHermitian_symPart Q) hQ
      linarith
    refine (eq_implicitDCAStep_of_isMinOn Q q hne hclosed hconv hρ_sym
      ((hmem_iff ((2 : ℝ) • u)).mpr (by simp [hu])) fun z _ ↦ ?_).symm
    have haux_eq : ∀ w : EuclideanSpace ℝ (Fin 1),
        auxQuadObj Q q ρ u w = (1 / 2 : ℝ) * (w 0 - 2 * u 0) ^ 2 - (u 0) ^ 2 := by
      intro w
      rw [auxQuadObj_apply, quadProgObjective_apply]
      have hq0 : ⟪q, w⟫_ℝ = 0 := by
        change ⟪(0 : EuclideanSpace ℝ (Fin 1)), w⟫_ℝ = 0
        exact inner_zero_left w
      have hquad : ⟪w, Matrix.toEuclideanLin Q w⟫_ℝ = -(w 0) ^ 2 := by
        rw [hQ_neg, inner_neg_right, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
        simp [pow_two]
      have hnorm : ‖w - u‖ ^ 2 = (w 0 - u 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hq0, add_zero, hquad, hnorm]
      dsimp [ρ]
      ring
    have haux_2u := haux_eq ((2 : ℝ) • u)
    have haux_z := haux_eq z
    simp only [PiLp.smul_apply, smul_eq_mul, sub_self] at haux_2u
    change auxQuadObj Q q ρ u ((2 : ℝ) • u) ≤ auxQuadObj Q q ρ u z
    rw [haux_2u, haux_z]
    nlinarith
  have hseq : ∀ k : ℕ, implicitDCASeq Q q C ρ x0 k = ((2 : ℝ) ^ k) • x0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0_nn : 0 ≤ (((2 : ℝ) ^ k) • x0) 0 := by simp [x0]
      rw [implicitDCASeq_succ, ih, hstep _ h0_nn, pow_succ, mul_smul, smul_comm]
  refine ⟨hne, hclosed, hconv, hpoly, by norm_num [ρ], hρ_eig, hx0_mem, hnot_bdd, hno_min,
    hseq, ?_⟩
  rintro ⟨xBar, hxBar⟩
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖implicitDCASeq Q q C ρ x0 k‖) atTop (𝓝 ‖xBar‖) :=
    continuous_norm.continuousAt.tendsto.comp hxBar
  have hnorm_seq : (fun k : ℕ ↦ ‖implicitDCASeq Q q C ρ x0 k‖) = fun k : ℕ ↦ (2 : ℝ) ^ k := by
    ext k
    rw [hseq, norm_smul, hnorm_x0, mul_one, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_seq] at hnorm_lim
  have hbdd : ∃ N, ∀ k ≥ N, |(2 : ℝ) ^ k - ‖xBar‖| < 1 :=
    Metric.tendsto_atTop.mp hnorm_lim 1 zero_lt_one
  obtain ⟨N, hN⟩ := hbdd
  obtain ⟨K, hK⟩ := exists_nat_gt (‖xBar‖ + 1)
  have hnat : max N K ≤ 2 ^ max N K := Nat.lt_two_pow_self.le
  have hcast : ((max N K : ℕ) : ℝ) ≤ (2 : ℝ) ^ max N K := by exact_mod_cast hnat
  have hk_lt : (‖xBar‖ + 1 : ℝ) < (2 : ℝ) ^ max N K :=
    lt_of_lt_of_le (lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_right N K))) hcast
  have hbad := hN (max N K) (le_max_left N K)
  rw [abs_lt] at hbad
  linarith

end BaseCaseAndSharpness

end PaperLib.Optimization
