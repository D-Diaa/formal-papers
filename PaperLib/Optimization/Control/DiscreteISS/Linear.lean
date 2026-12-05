module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Optimization.Control.DiscreteISS.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Linear Discrete-Time ISS, Stein Equilibrium Shifts, and Excitation Transfer

Discrete-time ISS and persistence-of-excitation (PE) transfer for Schur-stable linear systems
$x_{t+1} = A x_t + B u_t$, $y_t = C x_t + D u_t$ on `EuclideanSpace ℝ (Fin _)`, proved under
standard Lean axioms:

1. **Equilibrium & projector primitives**: `Matrix.IsUnitSteadyStateGain`, $\chi_A(1) \ne 0$ and
   $(I - A)^{-1}$ cancellation, `Matrix.linearEquilibrium`, `Matrix.normalizedOuter`, and
   `Matrix.stackedDiffVec`.
2. **Stein quadratic ISS-Lyapunov & equilibrium shifts**: `Dynamics.stein_quadratic_step_eq`,
   `Dynamics.isDiscreteISSLyapunov_steinSeries`, `Dynamics.hasDiscreteISS_linear_of_isSchurStable`,
   `Dynamics.stein_equilibriumShift_le`, and `Dynamics.sSup_stein_equilibriumShift_eq`.
3. **Cayley–Hamilton I/O difference relations**: `Matrix.cayleyHamiltonIOBlock`,
   `Matrix.cayleyHamiltonIOMatrix`, `Matrix.cayleyHamiltonDiffCoeff`, trajectory/difference
   identities, steady-state block sum, and `Matrix.cayleyHamiltonIOMatrix_mul_transpose_ge`.
4. **PE transfer**: `Dynamics.linear_trajectory_error_bound` and `Dynamics.linear_pe_transfer`.
5. **Witnesses**: 3-periodic PE (`Fin 1`), `Fin 2` Stein/unit-gain, `B = 0, D = 0` degeneracy,
   and burn-in necessity.

## Main declarations

- `Matrix.IsUnitSteadyStateGain`, `Matrix.IsSchurStable.charpoly_eval_one_ne_zero`,
  `Matrix.IsSchurStable.one_sub_mul_inv_one_sub`, `Matrix.IsSchurStable.inv_one_sub_mul_one_sub`,
  `Matrix.linearEquilibrium`, `Matrix.normalizedOuter`, `Matrix.stackedDiffVec`.
- `Dynamics.stein_quadratic_step_eq`, `Dynamics.isDiscreteISSLyapunov_steinSeries`,
  `Dynamics.hasDiscreteISS_linear_of_isSchurStable`, `Dynamics.stein_equilibriumShift_le`,
  `Dynamics.sSup_stein_equilibriumShift_eq`.
- `Matrix.cayleyHamiltonIOBlock`, `Matrix.cayleyHamiltonIOMatrix`,
  `Matrix.cayleyHamiltonDiffCoeff`, `Matrix.cayleyHamilton_io_sum_eq`,
  `Matrix.cayleyHamilton_io_consecutive_diff`, `Matrix.cayleyHamilton_io_anchored_diff`,
  `Matrix.sum_cayleyHamiltonIOBlock_of_isSchurStable`,
  `Matrix.cayleyHamiltonIOMatrix_mul_transpose_ge`.
- `Dynamics.linear_trajectory_error_bound`, `Dynamics.linear_pe_transfer`.
- `Dynamics.witness_linear_pe_transfer_fin_one`, `Dynamics.witness_stein_and_unitGain_fin_two`,
  `Dynamics.witness_degeneracy_zero_B_D_fin_two`, `Dynamics.witness_burn_in_essential_fin_two`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace
open PaperLib.Dynamics (stateRollout stateRollout_zero stateRollout_succ
  rolledOutOutput rolledOutOutput_apply)

/-! ### 1. Equilibrium Map, Unit Steady-State Gain, Normalized Outer Product, Stacked Differences -/

namespace Matrix
section LinearSystemDefs

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by simp [toEuclideanLin]

private lemma isHermitian_smul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]

private lemma isHermitian_smul_sum {ι α : Type*} (c : ℝ) (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hf : ∀ a ∈ s, (f a).IsSymm) : (c • ∑ a ∈ s, f a).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_sum]
  congr 1; exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).eq

private lemma inner_smul_one_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (hle : c • (1 : Matrix ι ι ℝ) ≤ M)
    (x : EuclideanSpace ℝ ι) : c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  have h := (le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_one c) hM).mp hle x
  rwa [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_one_apply,
    real_inner_self_eq_norm_sq] at h

private lemma inner_vecMulVec_self_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v z : EuclideanSpace ℝ ι) :
    ⟪z, (vecMulVec v.ofLp v.ofLp).toEuclideanLin z⟫_ℝ = ⟪z, v⟫_ℝ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin, ofLp_toLpLin,
    toLin'_apply, vecMulVec_mulVec, smul_dotProduct, op_smul_eq_mul, sq]

/-- Unit steady-state gain `C * (1 - A)⁻¹ * B + D = 1` for a square-output linear system. -/
def IsUnitSteadyStateGain {n_x n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_y) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_y) ℝ) : Prop := C * (1 - A)⁻¹ * B + D = 1

theorem isUnitSteadyStateGain_def {n_x n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_y) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_y) ℝ) :
    IsUnitSteadyStateGain A B C D = (C * (1 - A)⁻¹ * B + D = 1) := rfl

@[simp, grind =] theorem isUnitSteadyStateGain_iff {n_x n_y : ℕ} {A : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B : Matrix (Fin n_x) (Fin n_y) ℝ} {C : Matrix (Fin n_y) (Fin n_x) ℝ}
    {D : Matrix (Fin n_y) (Fin n_y) ℝ} :
    IsUnitSteadyStateGain A B C D ↔ C * (1 - A)⁻¹ * B + D = 1 := Iff.rfl

/-- For a Schur-stable matrix `A`, `1` is not a root of `A.charpoly`. -/
theorem IsSchurStable.charpoly_eval_one_ne_zero {n_x : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable) : A.charpoly.eval 1 ≠ 0 := by
  have h1not : (1 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom) := fun hm ↦ by
    have hlt := isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA 1 hm; norm_num at hlt
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_map,
    show (1 : ℂ) = Complex.ofRealHom 1 by simp, Polynomial.eval_map_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at h1not; exact h1not

/-- Right inverse identity `(1 - A) * (1 - A)⁻¹ = 1` for Schur-stable `A`. -/
theorem IsSchurStable.one_sub_mul_inv_one_sub {n_x : ℕ} {A : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) : (1 - A) * (1 - A)⁻¹ = 1 :=
  mul_nonsing_inv (1 - A) ((isUnit_iff_isUnit_det _).mp hA.isUnit_one_sub)

/-- Left inverse identity `(1 - A)⁻¹ * (1 - A) = 1` for Schur-stable `A`. -/
theorem IsSchurStable.inv_one_sub_mul_one_sub {n_x : ℕ} {A : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) : (1 - A)⁻¹ * (1 - A) = 1 :=
  nonsing_inv_mul (1 - A) ((isUnit_iff_isUnit_det _).mp hA.isUnit_one_sub)

/-- Geometric power-norm bound on `EuclideanSpace ℝ (Fin n_x)` for Schur-stable `A`. -/
theorem IsSchurStable.exists_toEuclideanLin_pow_bound {n_x : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable) :
    ∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x)),
      ‖(A ^ k).toEuclideanLin x‖ ≤ M * γ ^ k * ‖x‖ := by
  obtain ⟨M, hM, γ, hγ, hbd⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  exact ⟨M, hM, γ, hγ, fun k x ↦ by
    have hx : (WithLp.toLp 2 (x.ofLp) : EuclideanSpace ℝ (Fin n_x)) = x := rfl
    simpa only [toEuclideanLin, toLpLin_apply, hx] using hbd k x.ofLp⟩

/-- Equilibrium state map `π(r) = (1 - A)⁻¹ * B * r` for `x_{t+1} = A x_t + B r`. -/
noncomputable def linearEquilibrium {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (r : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) := ((1 - A)⁻¹ * B).toEuclideanLin r

theorem linearEquilibrium_def {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (r : EuclideanSpace ℝ (Fin n_u)) :
    linearEquilibrium A B r = ((1 - A)⁻¹ * B).toEuclideanLin r := rfl

@[simp, grind =] theorem linearEquilibrium_zero {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) : linearEquilibrium A B 0 = 0 := by
  simp [linearEquilibrium_def]

@[simp, grind =] theorem linearEquilibrium_sub {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin n_u)) :
    linearEquilibrium A B (r₁ - r₂) = linearEquilibrium A B r₁ - linearEquilibrium A B r₂ := by
  simp [linearEquilibrium_def, map_sub]

/-- Fixed-point equation `A * π(r) + B * r = π(r)` for Schur-stable `A`. -/
theorem IsSchurStable.linearEquilibrium_fixed {n_x n_u : ℕ} {A : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) (B : Matrix (Fin n_x) (Fin n_u) ℝ) (r : EuclideanSpace ℝ (Fin n_u)) :
    A.toEuclideanLin (linearEquilibrium A B r) + B.toEuclideanLin r = linearEquilibrium A B r := by
  have hsub : (1 - A).toEuclideanLin (linearEquilibrium A B r) = B.toEuclideanLin r := by
    rw [linearEquilibrium_def, ← mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      hA.one_sub_mul_inv_one_sub, Matrix.one_mul]
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply] at hsub; rw [← hsub]; abel

/-- Uniqueness of the equilibrium `xBar = π(r)` solving `A * xBar + B * r = xBar`. -/
theorem IsSchurStable.eq_linearEquilibrium_of_fixed {n_x n_u : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    {r : EuclideanSpace ℝ (Fin n_u)} {xBar : EuclideanSpace ℝ (Fin n_x)}
    (hfix : A.toEuclideanLin xBar + B.toEuclideanLin r = xBar) :
    xBar = linearEquilibrium A B r := by
  have hsub : (1 - A).toEuclideanLin xBar = B.toEuclideanLin r := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]; exact (eq_sub_of_add_eq' hfix).symm
  have hleft := congrArg (1 - A)⁻¹.toEuclideanLin hsub
  rwa [← mul_toEuclideanLin_apply, hA.inv_one_sub_mul_one_sub, toEuclideanLin_one_apply,
    ← mul_toEuclideanLin_apply] at hleft

/-- Steady-state output identity `C * π(r) + D * r = r` under unit steady-state gain. -/
theorem output_linearEquilibrium_of_isUnitSteadyStateGain {n_x n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_y) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hgain : IsUnitSteadyStateGain A B C D) (r : EuclideanSpace ℝ (Fin n_y)) :
    C.toEuclideanLin (linearEquilibrium A B r) + D.toEuclideanLin r = r := by
  rw [linearEquilibrium_def, ← mul_toEuclideanLin_apply, ← LinearMap.add_apply, ← map_add,
    ← Matrix.mul_assoc, isUnitSteadyStateGain_iff.mp hgain, toEuclideanLin_one_apply]

/-- Guarded normalized rank-one projector `‖v‖⁻² • (v vᵀ)` (`0` when `v = 0`). -/
noncomputable def normalizedOuter {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := if v = 0 then 0 else (‖v‖ ^ 2)⁻¹ • vecMulVec v.ofLp v.ofLp

theorem normalizedOuter_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normalizedOuter v = if v = 0 then 0 else (‖v‖ ^ 2)⁻¹ • vecMulVec v.ofLp v.ofLp := rfl

@[simp, grind =] theorem normalizedOuter_zero (n : ℕ) :
    normalizedOuter (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [normalizedOuter_def]

/-- Evaluation of `Matrix.normalizedOuter` at a nonzero vector. -/
theorem normalizedOuter_of_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    normalizedOuter v = (‖v‖ ^ 2)⁻¹ • vecMulVec v.ofLp v.ofLp := by simp [normalizedOuter_def, hv]

/-- Symmetry of `Matrix.normalizedOuter`. -/
theorem isSymm_normalizedOuter {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (normalizedOuter v).IsSymm := by
  by_cases hv : v = 0
  · simp [hv, isSymm_zero]
  · rw [normalizedOuter_of_ne_zero hv, IsSymm, transpose_smul, transpose_vecMulVec]

/-- Positive semidefiniteness of `Matrix.normalizedOuter`. -/
theorem posSemidef_normalizedOuter {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (normalizedOuter v).PosSemidef := by
  by_cases hv : v = 0
  · simp [hv, PosSemidef.zero]
  · rw [normalizedOuter_of_ne_zero hv]; simpa [star_trivial] using
      (posSemidef_vecMulVec_self_star v.ofLp).smul (inv_nonneg.mpr (sq_nonneg ‖v‖))

/-- Scaling identity `‖v‖ ^ 2 • normalizedOuter v = v vᵀ`. -/
theorem norm_sq_smul_normalizedOuter {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 • normalizedOuter v = vecMulVec v.ofLp v.ofLp := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [normalizedOuter_of_ne_zero hv, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), one_smul]

/-- Quadratic form of `Matrix.normalizedOuter`. -/
theorem inner_normalizedOuter_toEuclideanLin {n : ℕ} (v z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, (normalizedOuter v).toEuclideanLin z⟫_ℝ =
      if v = 0 then 0 else (‖v‖ ^ 2)⁻¹ * ⟪z, v⟫_ℝ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte, normalizedOuter_of_ne_zero hv, map_smul, LinearMap.smul_apply,
      inner_smul_right, inner_vecMulVec_self_toEuclideanLin]

/-- Directional bound `⟪z, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ⟪z, (normalizedOuter v) z⟫_ℝ`. -/
theorem sq_inner_le_norm_sq_mul_inner_normalizedOuter {n : ℕ} (v z : EuclideanSpace ℝ (Fin n)) :
    ⟪z, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ⟪z, (normalizedOuter v).toEuclideanLin z⟫_ℝ := by
  rw [← inner_vecMulVec_self_toEuclideanLin, ← norm_sq_smul_normalizedOuter v, map_smul,
    LinearMap.smul_apply, inner_smul_right]

/-- Loewner upper bound `normalizedOuter v ≤ 1`. -/
theorem normalizedOuter_le_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normalizedOuter v ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [le_iff_forall_inner_toEuclideanLin_le (posSemidef_normalizedOuter v).isHermitian
    isHermitian_one]
  intro z; rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
    inner_normalizedOuter_toEuclideanLin]
  split_ifs with hv
  · positivity
  · have hcs : ⟪z, v⟫_ℝ ^ 2 ≤ (‖z‖ * ‖v‖) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z v) 2
    rw [inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)]; nlinarith [hcs]

/-- Stacked order-`(n_x + 1)` difference vector `(s, l) ↦ u (k + s.1 + 1) l - u (k + s.1) l`. -/
noncomputable def stackedDiffVec {n_u : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (n_x k : ℕ) : EuclideanSpace ℝ (Fin (n_x + 1) × Fin n_u) :=
  WithLp.toLp 2 (fun p ↦ u (k + p.1.1 + 1) p.2 - u (k + p.1.1) p.2)

theorem stackedDiffVec_def {n_u : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (n_x k : ℕ) :
    stackedDiffVec u n_x k =
      WithLp.toLp 2 (fun p ↦ u (k + p.1.1 + 1) p.2 - u (k + p.1.1) p.2) := rfl

@[simp, grind =] theorem stackedDiffVec_apply {n_u : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin n_u))
    (n_x k : ℕ) (p : Fin (n_x + 1) × Fin n_u) :
    stackedDiffVec u n_x k p = u (k + p.1.1 + 1) p.2 - u (k + p.1.1) p.2 := rfl

/-- Shift invariance of `Matrix.stackedDiffVec` under constant reference offsets. -/
theorem stackedDiffVec_const_add {n_u : ℕ} (r : EuclideanSpace ℝ (Fin n_u))
    (d : ℕ → EuclideanSpace ℝ (Fin n_u)) (n_x k : ℕ) :
    stackedDiffVec (fun t ↦ r + d t) n_x k = stackedDiffVec d n_x k := by
  ext p; simp only [stackedDiffVec_apply, PiLp.add_apply]; ring

@[simp, grind =] theorem stackedDiffVec_zero {n_u : ℕ} (n_x k : ℕ) :
    stackedDiffVec (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n_u))) n_x k = 0 := by
  ext p; simp [stackedDiffVec_apply]

end LinearSystemDefs
end Matrix

/-! ### 2. Stein Quadratic ISS-Lyapunov Function and Equilibrium-Shift Bound -/

namespace Dynamics
section SteinQuadraticLyapunov

open Matrix
open scoped Matrix.Norms.L2Operator

private lemma inner_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simpa only [transpose_transpose] using (inner_toEuclideanLin_eq_inner_transpose Mᵀ x y).symm

private lemma isSymm_cfc_sqrt {n_x : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ) : (CFC.sqrt Q).IsSymm :=
  isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian

private lemma isUnit_cfc_sqrt {n_x : ℕ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ} (hQ : Q.PosDef) :
    IsUnit (CFC.sqrt Q) := by
  have hdet : (CFC.sqrt Q).det * (CFC.sqrt Q).det = Q.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h ↦
    hQ.det_pos.ne' (by rw [← hdet, h, zero_mul]))

private lemma cfc_sqrt_inv_mul_self {n_x : ℕ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.PosDef) : (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
  have hS := (isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hQ)
  have hprod : Q * ((CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹) = 1 := by
    nth_rw 1 [← CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q)⁻¹ _,
      mul_nonsing_inv _ hS, Matrix.one_mul, mul_nonsing_inv _ hS]
  have hleft := congrArg (Q⁻¹ * ·) hprod
  rwa [← Matrix.mul_assoc, nonsing_inv_mul Q ((isUnit_iff_isUnit_det _).mp hQ.isUnit),
    Matrix.one_mul, Matrix.mul_one] at hleft

/-- **Exact Stein quadratic completion-of-squares identity** for Schur-stable `A`, `Q.PosDef`,
`P = steinSeries A Q`, `V z = (1 / 2) * ⟪z, P z⟫_ℝ`, and `θ ∈ Set.Ioc 0 1`. -/
theorem stein_quadratic_step_eq {n_x : ℕ} {A Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) (hQ : Q.PosDef) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    (x w : EuclideanSpace ℝ (Fin n_x)) :
    let P := steinSeries A Q
    let V : EuclideanSpace ℝ (Fin n_x) → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ
    V (A.toEuclideanLin x + w) - V x = -((1 - θ) / 2) * ⟪x, Q.toEuclideanLin x⟫_ℝ -
      (θ / 2) * ‖(CFC.sqrt Q).toEuclideanLin x -
        θ⁻¹ • (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin w)‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪w, (P + θ⁻¹ • (P * A * Q⁻¹ * Aᵀ * P)).toEuclideanLin w⟫_ℝ := by
  intro P V
  have hPsym : P.IsSymm := hA.isSymm_steinSeries (isHermitian_iff_isSymm.mp hQ.isHermitian)
  have hStein : P - Aᵀ * P * A = Q := by
    simpa only [steinLinearMap_apply] using hA.steinLinearMap_steinSeries Q
  have hS := isSymm_cfc_sqrt Q; have hSunit := (isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hQ)
  have hS_sq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    rw [hS.eq]; exact CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hS_cancel : (CFC.sqrt Q)ᵀ * (CFC.sqrt Q)⁻¹ = 1 := by rw [hS.eq, mul_nonsing_inv _ hSunit]
  have hSinv_sq : (CFC.sqrt Q)⁻¹ᵀ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
    rw [transpose_nonsing_inv, hS.eq]; exact cfc_sqrt_inv_mul_self hQ
  have hnorm_exp : ‖(CFC.sqrt Q).toEuclideanLin x -
        θ⁻¹ • (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin w)‖ ^ 2 =
      ⟪x, Q.toEuclideanLin x⟫_ℝ - 2 * θ⁻¹ * ⟪x, (Aᵀ * P).toEuclideanLin w⟫_ℝ +
        θ⁻¹ ^ 2 * ⟪w, (P * A * Q⁻¹ * Aᵀ * P).toEuclideanLin w⟫_ℝ := by
    let u := (CFC.sqrt Q).toEuclideanLin x
    let v := (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin w)
    rw [norm_sub_sq_real u (θ⁻¹ • v)]
    have huu : ‖u‖ ^ 2 = ⟪x, Q.toEuclideanLin x⟫_ℝ := by
      dsimp only [u]; rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left,
        ← mul_toEuclideanLin_apply, hS_sq]
    have huv : ⟪u, θ⁻¹ • v⟫_ℝ = θ⁻¹ * ⟪x, (Aᵀ * P).toEuclideanLin w⟫_ℝ := by
      dsimp only [u, v]; rw [inner_smul_right, inner_toEuclideanLin_left,
        ← mul_toEuclideanLin_apply, hS_cancel, toEuclideanLin_one_apply]
    have hvv : ‖θ⁻¹ • v‖ ^ 2 = θ⁻¹ ^ 2 * ⟪w, (P * A * Q⁻¹ * Aᵀ * P).toEuclideanLin w⟫_ℝ := by
      dsimp only [v]; rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
        conj_trivial, ← mul_assoc, ← sq, inner_toEuclideanLin_left, ← mul_toEuclideanLin_apply,
        hSinv_sq, inner_toEuclideanLin_left, transpose_mul, transpose_transpose, hPsym.eq,
        ← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply]; simp only [Matrix.mul_assoc]
    rw [huu, huv, hvv]; ring
  have hV_exp : V (A.toEuclideanLin x + w) - V x = -(1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ +
      ⟪x, (Aᵀ * P).toEuclideanLin w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, P.toEuclideanLin w⟫_ℝ := by
    dsimp only [V]; rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    have hAxw : ⟪A.toEuclideanLin x, P.toEuclideanLin w⟫_ℝ = ⟪x, (Aᵀ * P).toEuclideanLin w⟫_ℝ := by
      rw [inner_toEuclideanLin_left, ← mul_toEuclideanLin_apply]
    have hwAx : ⟪w, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
        ⟪x, (Aᵀ * P).toEuclideanLin w⟫_ℝ := by rw [inner_toEuclideanLin_comm_of_isSymm hPsym, hAxw]
    have hAxAx : ⟪A.toEuclideanLin x, P.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ -
        ⟪x, P.toEuclideanLin x⟫_ℝ = -⟪x, Q.toEuclideanLin x⟫_ℝ := by
      rw [inner_toEuclideanLin_left, ← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply,
        ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub,
        show Aᵀ * P * A - P = -Q by rw [← hStein]; abel, map_neg, LinearMap.neg_apply,
        inner_neg_right]
    linarith
  have hW_exp : ⟪w, (P + θ⁻¹ • (P * A * Q⁻¹ * Aᵀ * P)).toEuclideanLin w⟫_ℝ =
      ⟪w, P.toEuclideanLin w⟫_ℝ + θ⁻¹ * ⟪w, (P * A * Q⁻¹ * Aᵀ * P).toEuclideanLin w⟫_ℝ := by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right]
  rw [hV_exp, hnorm_exp, hW_exp]; field_simp [hθ.1.ne']; ring

/-- For `1 ≤ n_x`, Schur-stable `A`, and `Q.PosDef`, `V z = (1 / 2) * ⟪z, P z⟫_ℝ` (with
`P = steinSeries A Q`) is a discrete-time ISS-Lyapunov function for `x_{t+1} = A x_t + B d_t`. -/
theorem isDiscreteISSLyapunov_steinSeries {n_x n_u : ℕ} (hnx : 1 ≤ n_x)
    {A Q : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable) (hQ : Q.PosDef)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) :
    let P := steinSeries A Q; let W := P + (2 : ℝ) • (P * A * Q⁻¹ * Aᵀ * P)
    IsDiscreteISSLyapunovAt (fun x d ↦ A.toEuclideanLin x + B.toEuclideanLin d) 0
      (fun z ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ) (fun s ↦ (1 / 2 : ℝ) * minEig P * s ^ 2)
      (fun s ↦ (1 / 2 : ℝ) * ‖P‖ * s ^ 2) (fun s ↦ (1 / 4 : ℝ) * minEig Q * s ^ 2)
      (fun s ↦ (1 + (1 / 2 : ℝ) * ‖Bᵀ * W * B‖) * s ^ 2) := by
  intro P W; let _ : Nonempty (Fin n_x) := ⟨⟨0, hnx⟩⟩; have hP := hA.posDef_steinSeries hQ
  have hminP : 0 < minEig P := minEig_pos hP; have hminQ : 0 < minEig Q := minEig_pos hQ
  have hPnorm : 0 < ‖P‖ := by
    let e : EuclideanSpace ℝ (Fin n_x) := EuclideanSpace.single ⟨0, hnx⟩ 1
    have hlo := minEig_mul_norm_sq_le_weightedNorm_sq hP.posSemidef e
    have hhi := weightedNorm_sq_le_l2_opNorm_mul_norm_sq hP.posSemidef e
    simp only [e, PiLp.norm_single, norm_one, one_pow, mul_one] at hlo hhi
    exact hminP.trans_le (hlo.trans hhi)
  have hsq : ODE.IsClassKInf (fun s : ℝ ↦ s ^ 2) := ODE.isClassKInf_pow (by norm_num)
  rw [isDiscreteISSLyapunovAt_iff]
  refine ⟨hsq.const_mul (by positivity), hsq.const_mul (by positivity),
    hsq.const_mul (by positivity), hsq.isClassK.const_mul (by positivity), fun z ↦ ?_,
    fun x d ↦ ?_⟩
  · have h1 := minEig_mul_norm_sq_le_inner hP.isHermitian z
    have h2 := weightedNorm_sq_le_l2_opNorm_mul_norm_sq hP.posSemidef z
    rw [weightedNorm_sq_of_posSemidef hP.posSemidef] at h2; exact ⟨by nlinarith, by nlinarith⟩
  · simp only [sub_zero]
    have hstep := stein_quadratic_step_eq hA hQ (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
      x (B.toEuclideanLin d)
    have hsq_nn : 0 ≤ (1 / 2 / 2 : ℝ) * ‖(CFC.sqrt Q).toEuclideanLin x - (1 / 2 : ℝ)⁻¹ •
        (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin (B.toEuclideanLin d))‖ ^ 2 := by
      positivity
    have hQ_lo := minEig_mul_norm_sq_le_inner hQ.isHermitian x
    have hB_hi : ⟪B.toEuclideanLin d, W.toEuclideanLin (B.toEuclideanLin d)⟫_ℝ ≤
        ‖Bᵀ * W * B‖ * ‖d‖ ^ 2 := by
      rw [inner_toEuclideanLin_left, ← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply]
      exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ d)
        (norm_nonneg d)).trans_eq (by ring))
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hstep
    have hd_sq : 0 ≤ ‖d‖ ^ 2 := sq_nonneg ‖d‖; dsimp only [P, W] at hstep hQ_lo hB_hi ⊢; linarith

/-- Every Schur-stable linear system `x_{t+1} = A x_t + B d_t` (including `n_x = 0`) is ISS. -/
theorem hasDiscreteISS_linear_of_isSchurStable {n_x n_u : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) :
    HasDiscreteISS (fun x d ↦ A.toEuclideanLin x + B.toEuclideanLin d) 0 := by
  rcases Nat.eq_zero_or_pos n_x with rfl | hnx
  · refine ⟨fun r t ↦ 1 * r * Real.exp (-1 * t), id,
      ODE.isClassKL_mul_exp zero_lt_one zero_lt_one, ODE.isClassK_id, fun x₀ d hbdd t ↦ ?_⟩
    rw [Subsingleton.elim (stateRollout _ x₀ d t - 0) 0, norm_zero]
    exact add_nonneg (by positivity) ((norm_nonneg (d 0)).trans (le_csSup hbdd ⟨0, rfl⟩))
  · exact isDiscreteISS_of_isDiscreteISSLyapunov
      (isDiscreteISSLyapunov_steinSeries hnx hA PosDef.one B)

/-- Equilibrium-shift upper bound for `V` along `A x + B d - ΔxBar` (`θ ∈ Set.Ioc 0 1`). -/
theorem stein_equilibriumShift_le {n_x n_u : ℕ} {A Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) (hQ : Q.PosDef) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (x ΔxBar : EuclideanSpace ℝ (Fin n_x))
    (d : EuclideanSpace ℝ (Fin n_u)) :
    let P := steinSeries A Q
    let V : EuclideanSpace ℝ (Fin n_x) → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ
    let w := B.toEuclideanLin d - ΔxBar
    V (A.toEuclideanLin x + B.toEuclideanLin d - ΔxBar) - V x ≤
      -((1 - θ) / 2) * ⟪x, Q.toEuclideanLin x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪w, (P + θ⁻¹ • (P * A * Q⁻¹ * Aᵀ * P)).toEuclideanLin w⟫_ℝ := by
  intro P V w; have heq := stein_quadratic_step_eq hA hQ hθ x w
  have hsq : 0 ≤ (θ / 2) * ‖(CFC.sqrt Q).toEuclideanLin x -
      θ⁻¹ • (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin w)‖ ^ 2 := by
    have hθ_nn := hθ.1.le; positivity
  rw [show A.toEuclideanLin x + B.toEuclideanLin d - ΔxBar = A.toEuclideanLin x + w by
    dsimp [w]; abel]; dsimp only [V, P] at heq ⊢; linarith

/-- Exact worst-case equilibrium-shift supremum and attainment at `x = -(Q⁻¹ * Aᵀ * P) ΔxBar`. -/
theorem sSup_stein_equilibriumShift_eq {n_x : ℕ} {A Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hA : A.IsSchurStable) (hQ : Q.PosDef) (ΔxBar : EuclideanSpace ℝ (Fin n_x)) :
    let P := steinSeries A Q
    let V : EuclideanSpace ℝ (Fin n_x) → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, P.toEuclideanLin z⟫_ℝ
    let xOpt : EuclideanSpace ℝ (Fin n_x) := -(Q⁻¹ * Aᵀ * P).toEuclideanLin ΔxBar
    let rhs := (1 / 2 : ℝ) * ⟪ΔxBar, (P + P * A * Q⁻¹ * Aᵀ * P).toEuclideanLin ΔxBar⟫_ℝ
    V (A.toEuclideanLin xOpt - ΔxBar) - V xOpt = rhs ∧
      sSup (Set.range fun x : EuclideanSpace ℝ (Fin n_x) ↦
        V (A.toEuclideanLin x - ΔxBar) - V x) = rhs := by
  intro P V xOpt rhs
  have hstep : ∀ x : EuclideanSpace ℝ (Fin n_x), V (A.toEuclideanLin x - ΔxBar) - V x =
      -(1 / 2 : ℝ) * ‖(CFC.sqrt Q).toEuclideanLin x +
        (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin ΔxBar)‖ ^ 2 + rhs := by
    intro x; have h1 := stein_quadratic_step_eq hA hQ (θ := 1) ⟨zero_lt_one, le_rfl⟩ x (-ΔxBar)
    simp only [sub_self, zero_div, zero_mul, neg_zero, zero_sub, inv_one, one_smul, map_neg,
      sub_neg_eq_add, inner_neg_left, inner_neg_right, neg_neg] at h1
    rw [show A.toEuclideanLin x - ΔxBar = A.toEuclideanLin x + -ΔxBar from sub_eq_add_neg _ _]
    dsimp only [V, P, rhs]; linarith [h1]
  have hcancel : CFC.sqrt Q * (Q⁻¹ * Aᵀ * P) = (CFC.sqrt Q)⁻¹ * (Aᵀ * P) := by
    rw [← cfc_sqrt_inv_mul_self hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q)⁻¹ _,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hQ)), Matrix.one_mul,
      Matrix.mul_assoc]
  have hatt : V (A.toEuclideanLin xOpt - ΔxBar) - V xOpt = rhs := by
    rw [hstep xOpt, show (CFC.sqrt Q).toEuclideanLin xOpt =
      -((CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin ΔxBar)) by
        dsimp only [xOpt]
        rw [map_neg, ← mul_toEuclideanLin_apply, hcancel, mul_toEuclideanLin_apply],
      neg_add_cancel, norm_zero, sq, mul_zero, mul_zero, zero_add]
  refine ⟨hatt, IsGreatest.csSup_eq ⟨⟨xOpt, hatt⟩, ?_⟩⟩
  rintro _ ⟨x, rfl⟩; dsimp only; rw [hstep x]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(CFC.sqrt Q).toEuclideanLin x +
      (CFC.sqrt Q)⁻¹.toEuclideanLin ((Aᵀ * P).toEuclideanLin ΔxBar)‖ ^ 2 := by positivity
  linarith

end SteinQuadraticLyapunov
end Dynamics

/-! ### 3. Cayley–Hamilton Input-Output Difference Relation -/

namespace Matrix
section CayleyHamiltonIODiff

/-- Coefficient block `M_s = a_s D + C (∑_{j=s+1}^{n_x} a_j A^{j-1-s}) B`. -/
noncomputable def cayleyHamiltonIOBlock {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_u) ℝ)
    (s : Fin (n_x + 1)) : Matrix (Fin n_y) (Fin n_u) ℝ :=
  A.charpoly.coeff s.1 • D +
    C * (∑ j ∈ Finset.Ico (s.1 + 1) (n_x + 1), A.charpoly.coeff j • A ^ (j - 1 - s.1)) * B

theorem cayleyHamiltonIOBlock_def {n_x n_u n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) (s : Fin (n_x + 1)) :
    cayleyHamiltonIOBlock A B C D s = A.charpoly.coeff s.1 • D +
      C * (∑ j ∈ Finset.Ico (s.1 + 1) (n_x + 1),
        A.charpoly.coeff j • A ^ (j - 1 - s.1)) * B := rfl

@[simp, grind =] theorem cayleyHamiltonIOBlock_last {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_u) ℝ) :
    cayleyHamiltonIOBlock A B C D (Fin.last n_x) = D := by
  have hlead : A.charpoly.coeff n_x = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  simp [cayleyHamiltonIOBlock_def, hlead]

@[simp, grind =] theorem cayleyHamiltonIOBlock_zero_input_zero_feedthrough {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ) (s : Fin (n_x + 1)) :
    cayleyHamiltonIOBlock A (0 : Matrix (Fin n_x) (Fin n_u) ℝ) C 0 s = 0 := by
  simp [cayleyHamiltonIOBlock_def]

/-- Stacked block matrix `ℳ = [M_0  M_1  ⋯  M_{n_x}]` on `Fin (n_x + 1) × Fin n_u`. -/
noncomputable def cayleyHamiltonIOMatrix {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_u) ℝ) :
    Matrix (Fin n_y) (Fin (n_x + 1) × Fin n_u) ℝ :=
  Matrix.of fun i p ↦ cayleyHamiltonIOBlock A B C D p.1 i p.2

theorem cayleyHamiltonIOMatrix_def {n_x n_u n_y : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) : cayleyHamiltonIOMatrix A B C D =
      Matrix.of fun i p ↦ cayleyHamiltonIOBlock A B C D p.1 i p.2 := rfl

@[simp, grind =] theorem cayleyHamiltonIOMatrix_apply {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_u) ℝ)
    (i : Fin n_y) (p : Fin (n_x + 1) × Fin n_u) :
    cayleyHamiltonIOMatrix A B C D i p = cayleyHamiltonIOBlock A B C D p.1 i p.2 := rfl

@[simp, grind =] theorem cayleyHamiltonIOMatrix_zero_input_zero_feedthrough {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ) :
    cayleyHamiltonIOMatrix A (0 : Matrix (Fin n_x) (Fin n_u) ℝ) C 0 = 0 := by ext i p; simp

/-- Action of `Matrix.cayleyHamiltonIOMatrix` on `Matrix.stackedDiffVec`. -/
theorem cayleyHamiltonIOMatrix_toEuclideanLin_stackedDiffVec {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_u) ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n_u)) (k : ℕ) :
    (cayleyHamiltonIOMatrix A B C D).toEuclideanLin (stackedDiffVec u n_x k) =
      ∑ s : Fin (n_x + 1),
        (cayleyHamiltonIOBlock A B C D s).toEuclideanLin (u (k + s.1 + 1) - u (k + s.1)) := by
  ext i
  change ((cayleyHamiltonIOMatrix A B C D).toEuclideanLin (stackedDiffVec u n_x k)).ofLp i =
    (∑ s : Fin (n_x + 1),
      (cayleyHamiltonIOBlock A B C D s).toEuclideanLin (u (k + s.1 + 1) - u (k + s.1))).ofLp i
  simp only [toEuclideanLin, ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    cayleyHamiltonIOMatrix_apply, stackedDiffVec_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Quadratic form of the Gram matrix `ℳ * ℳᵀ` as a sum of block transpose norms. -/
theorem inner_cayleyHamiltonIOMatrix_mul_transpose {n_x n_u n_y : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_u) ℝ)
    (z : EuclideanSpace ℝ (Fin n_y)) :
    ⟪z, (cayleyHamiltonIOMatrix A B C D * (cayleyHamiltonIOMatrix A B C D)ᵀ).toEuclideanLin z⟫_ℝ =
      ∑ s : Fin (n_x + 1), ‖(cayleyHamiltonIOBlock A B C D s)ᵀ.toEuclideanLin z‖ ^ 2 := by
  rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_eq_inner_transpose, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq]; simp_rw [EuclideanSpace.norm_sq_eq]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]

/-- Anchored-difference coefficients `b_0 = a_0`, `b_j = a_j - a_{j-1}`, `b_{n_x+1} = -1`. -/
noncomputable def cayleyHamiltonDiffCoeff {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (j : Fin (n_x + 2)) : ℝ :=
  A.charpoly.coeff j.1 - (if j.1 = 0 then 0 else A.charpoly.coeff (j.1 - 1))

theorem cayleyHamiltonDiffCoeff_def {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (j : Fin (n_x + 2)) : cayleyHamiltonDiffCoeff A j =
      A.charpoly.coeff j.1 - (if j.1 = 0 then 0 else A.charpoly.coeff (j.1 - 1)) := rfl

@[simp, grind =] theorem cayleyHamiltonDiffCoeff_zero {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ) :
    cayleyHamiltonDiffCoeff A 0 = A.charpoly.coeff 0 := by simp [cayleyHamiltonDiffCoeff_def]

@[simp, grind =] theorem cayleyHamiltonDiffCoeff_last {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ) :
    cayleyHamiltonDiffCoeff A (Fin.last (n_x + 1)) = -1 := by
  have hdeg : A.charpoly.natDegree < n_x + 1 := by
    rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact Nat.lt_succ_self n_x
  have hlead : A.charpoly.coeff n_x = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  simp [cayleyHamiltonDiffCoeff_def, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, hlead]

private lemma one_le_sum_sq_charpoly_coeff {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ) :
    1 ≤ ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 ^ 2 := by
  have hlead : A.charpoly.coeff (Fin.last n_x).1 = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have hsingle := Finset.single_le_sum (f := fun j : Fin (n_x + 1) ↦ A.charpoly.coeff j.1 ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last n_x))
  rwa [hlead, one_pow] at hsingle

/-- Lower bound `1 ≤ ∑ j, b_j ^ 2` for `Matrix.cayleyHamiltonDiffCoeff`. -/
theorem one_le_sum_sq_cayleyHamiltonDiffCoeff {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ) :
    1 ≤ ∑ j : Fin (n_x + 2), cayleyHamiltonDiffCoeff A j ^ 2 := by
  have hsingle := Finset.single_le_sum
    (f := fun j : Fin (n_x + 2) ↦ cayleyHamiltonDiffCoeff A j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last (n_x + 1)))
  rwa [cayleyHamiltonDiffCoeff_last, neg_one_sq] at hsingle

private lemma linear_trajectory_shift_eq {n_x n_u : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    (hx : ∀ m : ℕ, x (m + 1) = A.toEuclideanLin (x m) + B.toEuclideanLin (u m)) (k j : ℕ) :
    x (k + j) = (A ^ j).toEuclideanLin (x k) +
      ∑ s ∈ Finset.range j, (A ^ (j - 1 - s) * B).toEuclideanLin (u (k + s)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, hx (k + j), ih, map_add, ← mul_toEuclideanLin_apply, ← pow_succ',
      map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      add_assoc]
    congr 2; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsj : s < j := Finset.mem_range.mp hs
    rw [← mul_toEuclideanLin_apply, ← Matrix.mul_assoc, ← pow_succ',
      show j - s = j - 1 - s + 1 by omega]

private lemma aeval_charpoly_sum_eq_zero {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ) :
    ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • A ^ j.1 = 0 := by
  have hch := Matrix.aeval_self_charpoly A
  rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ A.charpoly.coeff j • A ^ j)] at hch

private lemma sum_swap_range_Ico {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → ℕ → α) :
    ∑ j ∈ Finset.range N, ∑ s ∈ Finset.range j, f j s =
      ∑ s ∈ Finset.range N, ∑ j ∈ Finset.Ico (s + 1) N, f j s := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  exact Finset.sum_nbij' (fun ⟨j, s⟩ ↦ ⟨s, j⟩) (fun ⟨s, j⟩ ↦ ⟨j, s⟩)
    (fun ⟨j, s⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (h.2.trans h.1), Finset.mem_Ico.mpr ⟨h.2, h.1⟩⟩)
    (fun ⟨s, j⟩ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h.2.2, Finset.mem_range.mpr h.2.1⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Cayley–Hamilton input–output identity**: `∑ j, a_j y_{k+j} = ∑ s, M_s u_{k+s}`. -/
theorem cayleyHamilton_io_sum_eq {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_u) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {y : ℕ → EuclideanSpace ℝ (Fin n_y)}
    (hx : ∀ m : ℕ, x (m + 1) = A.toEuclideanLin (x m) + B.toEuclideanLin (u m))
    (hy : ∀ m : ℕ, y m = C.toEuclideanLin (x m) + D.toEuclideanLin (u m)) (k : ℕ) :
    ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • y (k + j.1) =
      ∑ s : Fin (n_x + 1), (cayleyHamiltonIOBlock A B C D s).toEuclideanLin (u (k + s.1)) := by
  have hy_sub : ∀ j : Fin (n_x + 1), A.charpoly.coeff j.1 • y (k + j.1) =
      (A.charpoly.coeff j.1 • (C * A ^ j.1)).toEuclideanLin (x k) +
        (A.charpoly.coeff j.1 • D).toEuclideanLin (u (k + j.1)) +
        ∑ s ∈ Finset.range j.1,
          (A.charpoly.coeff j.1 • (C * A ^ (j.1 - 1 - s) * B)).toEuclideanLin (u (k + s)) := by
    intro j; rw [hy (k + j.1), linear_trajectory_shift_eq hx k j.1, map_add, map_sum, smul_add,
      smul_add, Finset.smul_sum]
    simp only [map_smul, LinearMap.smul_apply, mul_toEuclideanLin_apply, Matrix.mul_assoc]; abel
  simp_rw [hy_sub, Finset.sum_add_distrib]
  have hx_zero : ∑ j : Fin (n_x + 1),
      (A.charpoly.coeff j.1 • (C * A ^ j.1)).toEuclideanLin (x k) = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum,
      show ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • (C * A ^ j.1) = 0 by
        simp_rw [← Matrix.mul_smul, ← Matrix.mul_sum, aeval_charpoly_sum_eq_zero A,
          Matrix.mul_zero], map_zero, LinearMap.zero_apply]
  have hdouble : ∑ j : Fin (n_x + 1), ∑ s ∈ Finset.range j.1,
        (A.charpoly.coeff j.1 • (C * A ^ (j.1 - 1 - s) * B)).toEuclideanLin (u (k + s)) =
      ∑ s : Fin (n_x + 1), (C * (∑ j ∈ Finset.Ico (s.1 + 1) (n_x + 1),
          A.charpoly.coeff j • A ^ (j - 1 - s.1)) * B).toEuclideanLin (u (k + s.1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ s ∈ Finset.range j,
      (A.charpoly.coeff j • (C * A ^ (j - 1 - s) * B)).toEuclideanLin (u (k + s))),
      sum_swap_range_Ico, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [hx_zero, zero_add, hdouble, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [cayleyHamiltonIOBlock_def, map_add, LinearMap.add_apply]

/-- **Consecutive output-difference relation**: `∑ j, a_j (y_{k+j+1} - y_{k+j}) = ℳ U_k`. -/
theorem cayleyHamilton_io_consecutive_diff {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_u) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {y : ℕ → EuclideanSpace ℝ (Fin n_y)}
    (hx : ∀ m : ℕ, x (m + 1) = A.toEuclideanLin (x m) + B.toEuclideanLin (u m))
    (hy : ∀ m : ℕ, y m = C.toEuclideanLin (x m) + D.toEuclideanLin (u m)) (k : ℕ) :
    ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • (y (k + j.1 + 1) - y (k + j.1)) =
      (cayleyHamiltonIOMatrix A B C D).toEuclideanLin (stackedDiffVec u n_x k) := by
  have hk1 := cayleyHamilton_io_sum_eq hx hy (k + 1)
  have hk0 := cayleyHamilton_io_sum_eq hx hy k
  have hdiff : ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • (y (k + j.1 + 1) - y (k + j.1)) =
      (∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • y (k + 1 + j.1)) -
        (∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • y (k + j.1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub, Nat.add_right_comm k j.1 1]
  rw [hdiff, hk1, hk0, cayleyHamiltonIOMatrix_toEuclideanLin_stackedDiffVec,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [← map_sub, Nat.add_right_comm k s.1 1]

/-- **Anchored output-difference relation**: `∑ j, b_j (y_t - y_{k+j}) = ℳ U_k`. -/
theorem cayleyHamilton_io_anchored_diff {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_u) ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n_u)} {x : ℕ → EuclideanSpace ℝ (Fin n_x)}
    {y : ℕ → EuclideanSpace ℝ (Fin n_y)}
    (hx : ∀ m : ℕ, x (m + 1) = A.toEuclideanLin (x m) + B.toEuclideanLin (u m))
    (hy : ∀ m : ℕ, y m = C.toEuclideanLin (x m) + D.toEuclideanLin (u m)) (t k : ℕ) :
    ∑ j : Fin (n_x + 2), cayleyHamiltonDiffCoeff A j • (y t - y (k + j.1)) =
      (cayleyHamiltonIOMatrix A B C D).toEuclideanLin (stackedDiffVec u n_x k) := by
  let Δy : ℕ → EuclideanSpace ℝ (Fin n_y) := fun m ↦ y t - y m
  have hcon : ∀ j : Fin (n_x + 1), y (k + j.1 + 1) - y (k + j.1) =
      Δy (k + j.1) - Δy (k + j.1 + 1) := fun j ↦ by dsimp [Δy]; abel
  have hsum1 : ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • Δy (k + j.1) =
      ∑ j : Fin (n_x + 2), A.charpoly.coeff j.1 • Δy (k + j.1) := by
    have hdeg : A.charpoly.natDegree < n_x + 1 := by
      rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact Nat.lt_succ_self n_x
    symm; rw [Fin.sum_univ_castSucc]; simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
  have hsum2 : ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 • Δy (k + j.1 + 1) =
      ∑ j : Fin (n_x + 2),
        (if j.1 = 0 then 0 else A.charpoly.coeff (j.1 - 1)) • Δy (k + j.1) := by
    symm; rw [Fin.sum_univ_succ]; simp [add_assoc]
  symm; rw [← cayleyHamilton_io_consecutive_diff hx hy k]
  simp_rw [hcon, smul_sub, Finset.sum_sub_distrib, hsum1, hsum2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Δy]; rw [← sub_smul, ← cayleyHamiltonDiffCoeff_def, smul_sub]

/-- Steady-state block sum `∑ s, M_s = χ_A(1) • (C * (1 - A)⁻¹ * B + D)` for Schur-stable `A`. -/
theorem sum_cayleyHamiltonIOBlock_of_isSchurStable {n_x n_u n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (C : Matrix (Fin n_y) (Fin n_x) ℝ)
    (D : Matrix (Fin n_y) (Fin n_u) ℝ) :
    ∑ s : Fin (n_x + 1), cayleyHamiltonIOBlock A B C D s =
      (A.charpoly.eval 1) • (C * (1 - A)⁻¹ * B + D) := by
  have heval1 : ∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 = A.charpoly.eval 1 := by
    rw [Fin.sum_univ_eq_sum_range, Polynomial.eval_eq_sum_range' (by
      rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact Nat.lt_succ_self n_x)]; simp
  have hgeom : ∀ j : ℕ, (1 - A) * (∑ s ∈ Finset.range j, A ^ (j - 1 - s)) = 1 - A ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_add,
        Matrix.mul_one]
      have hshift : (1 - A) * ∑ s ∈ Finset.range j, A ^ (j - s) =
          A * ((1 - A) * ∑ s ∈ Finset.range j, A ^ (j - 1 - s)) := by
        rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; have hsj : s < j := Finset.mem_range.mp hs
        rw [show j - s = j - 1 - s + 1 by omega, pow_succ']
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
      rw [hshift, ih, Matrix.mul_sub, Matrix.mul_one, ← pow_succ']; abel
  have hmid : (1 - A) * ∑ s : Fin (n_x + 1), ∑ j ∈ Finset.Ico (s.1 + 1) (n_x + 1),
      A.charpoly.coeff j • A ^ (j - 1 - s.1) =
      (A.charpoly.eval 1) • (1 : Matrix (Fin n_x) (Fin n_x) ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ j ∈ Finset.Ico (s + 1) (n_x + 1),
      A.charpoly.coeff j • A ^ (j - 1 - s)), ← sum_swap_range_Ico, Matrix.mul_sum]
    have hinner : ∑ j ∈ Finset.range (n_x + 1),
        (1 - A) * ∑ s ∈ Finset.range j, A.charpoly.coeff j • A ^ (j - 1 - s) =
        ∑ j ∈ Finset.range (n_x + 1), A.charpoly.coeff j • (1 - A ^ j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.smul_sum, Matrix.mul_smul, hgeom j]
    rw [hinner]; simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Fin.sum_univ_eq_sum_range, aeval_charpoly_sum_eq_zero A, sub_zero, heval1]
  have hinv : ∑ s : Fin (n_x + 1), ∑ j ∈ Finset.Ico (s.1 + 1) (n_x + 1),
      A.charpoly.coeff j • A ^ (j - 1 - s.1) = (A.charpoly.eval 1) • (1 - A)⁻¹ := by
    have hleft := congrArg ((1 - A)⁻¹ * ·) hmid
    rwa [← Matrix.mul_assoc, hA.inv_one_sub_mul_one_sub, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at hleft
  simp_rw [cayleyHamiltonIOBlock_def]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, heval1, ← Matrix.sum_mul, ← Matrix.mul_sum,
    hinv, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, add_comm]

/-- **Gram matrix lower bound**: `ℳ * ℳᵀ ≥ (χ_A(1)^2 / (n_x + 1)) • 1`. -/
theorem cayleyHamiltonIOMatrix_mul_transpose_ge {n_x n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (hA : A.IsSchurStable)
    {B : Matrix (Fin n_x) (Fin n_y) ℝ} {C : Matrix (Fin n_y) (Fin n_x) ℝ}
    {D : Matrix (Fin n_y) (Fin n_y) ℝ} (hgain : IsUnitSteadyStateGain A B C D) :
    ((A.charpoly.eval 1) ^ 2 / (n_x + 1 : ℝ)) • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) ≤
      cayleyHamiltonIOMatrix A B C D * (cayleyHamiltonIOMatrix A B C D)ᵀ := by
  let ℳ := cayleyHamiltonIOMatrix A B C D
  have hherm : (ℳ * ℳᵀ).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact isHermitian_mul_conjTranspose_self ℳ
  rw [le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_one _) hherm]
  intro z; rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_one_apply,
    real_inner_self_eq_norm_sq, inner_cayleyHamiltonIOMatrix_mul_transpose]
  have hsum_blk : ∑ s : Fin (n_x + 1), (cayleyHamiltonIOBlock A B C D s)ᵀ =
      (A.charpoly.eval 1) • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) := by
    rw [← transpose_sum, sum_cayleyHamiltonIOBlock_of_isSchurStable hA B C D,
      isUnitSteadyStateGain_iff.mp hgain, transpose_smul, transpose_one]
  have hz_eq : (A.charpoly.eval 1) • z =
      ∑ s : Fin (n_x + 1), (cayleyHamiltonIOBlock A B C D s)ᵀ.toEuclideanLin z := by
    rw [← LinearMap.sum_apply, ← map_sum, hsum_blk, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply]
  have hnorm_sq : (A.charpoly.eval 1) ^ 2 * ‖z‖ ^ 2 ≤
      (∑ s : Fin (n_x + 1), ‖(cayleyHamiltonIOBlock A B C D s)ᵀ.toEuclideanLin z‖) ^ 2 := by
    calc (A.charpoly.eval 1) ^ 2 * ‖z‖ ^ 2 = ‖(A.charpoly.eval 1) • z‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = ‖∑ s : Fin (n_x + 1), (cayleyHamiltonIOBlock A B C D s)ᵀ.toEuclideanLin z‖ ^ 2 := by
          rw [hz_eq]
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n_x + 1)))
    (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖(cayleyHamiltonIOBlock A B C D s)ᵀ.toEuclideanLin z‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul, Nat.cast_add, Nat.cast_one] at hcs
  have hdiv : (0 : ℝ) < n_x + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hdiv, mul_comm _ ((n_x : ℝ) + 1)]
  exact hnorm_sq.trans hcs

end CayleyHamiltonIODiff
end Matrix

/-! ### 4. Persistence of Excitation Transfer with $\delta$-Independent Excitation Level -/

namespace Dynamics
section LinearPETransfer

open Matrix
open scoped Matrix.Norms.L2Operator

private lemma pos_l2_opNorm_C_add_D_of_unitGain {n_x n_y : ℕ} (hny : 1 ≤ n_y)
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_y) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hgain : IsUnitSteadyStateGain A B C D) : 0 < ‖C‖ ∨ 0 < ‖D‖ := by
  by_contra hnot; push Not at hnot
  have hC0 : C = 0 := norm_eq_zero.mp (le_antisymm hnot.1 (norm_nonneg C))
  have hD0 : D = 0 := norm_eq_zero.mp (le_antisymm hnot.2 (norm_nonneg D))
  have h1 := isUnitSteadyStateGain_iff.mp hgain
  rw [hC0, hD0, Matrix.zero_mul, Matrix.zero_mul, zero_add] at h1
  simpa using congrFun (congrFun h1 ⟨0, hny⟩) ⟨0, hny⟩

/-- **Trajectory state and output deviation bounds** past burn-in `T₀` for a Schur-stable system
`x_{t+1} = A x_t + B (r + d_t)`, `y_t = C x_t + D (r + d_t)` with `‖d_t‖ ≤ δ`. -/
theorem linear_trajectory_error_bound {n_x n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_y) ℝ}
    (C : Matrix (Fin n_y) (Fin n_x) ℝ) (D : Matrix (Fin n_y) (Fin n_y) ℝ)
    {M_A γ_A : ℝ} (hMA : 0 < M_A) (hγA : γ_A ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x)),
      ‖(A ^ k).toEuclideanLin x‖ ≤ M_A * γ_A ^ k * ‖x‖)
    (hA : A.IsSchurStable) (r : EuclideanSpace ℝ (Fin n_y))
    (d : ℕ → EuclideanSpace ℝ (Fin n_y)) {δ : ℝ} (hd : ∀ t : ℕ, ‖d t‖ ≤ δ)
    {x₀ : EuclideanSpace ℝ (Fin n_x)} {T₀ : ℕ}
    (hT₀ : M_A * γ_A ^ T₀ * ‖x₀ - linearEquilibrium A B r‖ ≤ δ) :
    let u := fun t ↦ r + d t
    let x := stateRollout (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) x₀ u
    let y := rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
      (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) x₀ u
    let C_x := 1 + M_A * ‖B‖ / (1 - γ_A); let L_y := 2 * (‖C‖ * C_x + ‖D‖)
    (∀ t : ℕ, T₀ ≤ t → ‖x t - linearEquilibrium A B r‖ ≤ C_x * δ) ∧
      (∀ t m : ℕ, T₀ ≤ t → T₀ ≤ m → ‖y t - y m‖ ≤ L_y * δ) := by
  intro u x y C_x L_y; let xBar := linearEquilibrium A B r
  let ex : ℕ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ x t - xBar
  have hex_step : ∀ m : ℕ, ex (m + 1) = A.toEuclideanLin (ex m) + B.toEuclideanLin (d m) := by
    intro m; dsimp only [ex, x]; rw [stateRollout_succ]
    have hfix := hA.linearEquilibrium_fixed B r; rw [show u m = r + d m from rfl, map_add, map_sub]
    rw [show A.toEuclideanLin (stateRollout _ x₀ u m) +
        (B.toEuclideanLin r + B.toEuclideanLin (d m)) - xBar =
      (A.toEuclideanLin (stateRollout _ x₀ u m) - A.toEuclideanLin xBar) +
        B.toEuclideanLin (d m) + (A.toEuclideanLin xBar + B.toEuclideanLin r - xBar) by abel,
      hfix, sub_self, add_zero]
  have hex_voc : ∀ t : ℕ, ex t = (A ^ t).toEuclideanLin (ex 0) +
      ∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B).toEuclideanLin (d s) := fun t ↦ by
    simpa using linear_trajectory_shift_eq hex_step 0 t
  have hx_bd : ∀ t : ℕ, T₀ ≤ t → ‖ex t‖ ≤ C_x * δ := by
    intro t ht
    have hpow_le : γ_A ^ t ≤ γ_A ^ T₀ := by
      rw [← Nat.add_sub_of_le ht, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hγA.1.le _) (pow_le_one₀ hγA.1.le hγA.2.le)
    have h1 : ‖(A ^ t).toEuclideanLin (ex 0)‖ ≤ δ := (hpow t (ex 0)).trans
      ((by gcongr : M_A * γ_A ^ t * ‖ex 0‖ ≤ M_A * γ_A ^ T₀ * ‖ex 0‖).trans hT₀)
    have hsum_geom : ∑ s ∈ Finset.range t, γ_A ^ (t - 1 - s) ≤ 1 / (1 - γ_A) := by
      rw [show ∑ s ∈ Finset.range t, γ_A ^ (t - 1 - s) = ∑ j ∈ Finset.range t, γ_A ^ j by
        simpa using Finset.sum_range_reflect (fun j ↦ γ_A ^ j) t]
      have hpos1 : 0 < 1 - γ_A := sub_pos.mpr hγA.2
      rw [← mul_le_mul_iff_left₀ hpos1, geom_sum_mul_neg γ_A t, one_div_mul_cancel hpos1.ne']
      linarith [pow_nonneg hγA.1.le t]
    have hδ0 : 0 ≤ δ := (norm_nonneg (d 0)).trans (hd 0)
    have h2 : ‖∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B).toEuclideanLin (d s)‖ ≤
        (M_A * ‖B‖ / (1 - γ_A)) * δ := by
      calc ‖∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B).toEuclideanLin (d s)‖
          ≤ ∑ s ∈ Finset.range t, ‖(A ^ (t - 1 - s) * B).toEuclideanLin (d s)‖ := norm_sum_le _ _
        _ ≤ ∑ s ∈ Finset.range t, M_A * γ_A ^ (t - 1 - s) * (‖B‖ * δ) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_; rw [mul_toEuclideanLin_apply]
            exact (hpow (t - 1 - s) (B.toEuclideanLin (d s))).trans (mul_le_mul_of_nonneg_left
              ((norm_toEuclideanLin_le B (d s)).trans (mul_le_mul_of_nonneg_left (hd s)
                (norm_nonneg B))) (mul_nonneg hMA.le (pow_nonneg hγA.1.le _)))
        _ = (M_A * ‖B‖ * δ) * ∑ s ∈ Finset.range t, γ_A ^ (t - 1 - s) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (M_A * ‖B‖ * δ) * (1 / (1 - γ_A)) :=
            mul_le_mul_of_nonneg_left hsum_geom (by positivity)
        _ = (M_A * ‖B‖ / (1 - γ_A)) * δ := by ring
    exact (norm_add_le _ _).trans_eq' (congrArg (‖·‖) (hex_voc t).symm) |>.trans
      ((add_le_add h1 h2).trans_eq (by dsimp [C_x]; ring))
  refine ⟨hx_bd, fun t m ht hm ↦ ?_⟩
  have hy_sub : y t - y m = C.toEuclideanLin (ex t - ex m) + D.toEuclideanLin (d t - d m) := by
    dsimp only [y, rolledOutOutput_apply, ex, u]; simp only [map_sub, map_add]; abel
  rw [hy_sub]
  calc ‖C.toEuclideanLin (ex t - ex m) + D.toEuclideanLin (d t - d m)‖
      ≤ ‖C‖ * ‖ex t - ex m‖ + ‖D‖ * ‖d t - d m‖ :=
        (norm_add_le _ _).trans
          (add_le_add (norm_toEuclideanLin_le C _) (norm_toEuclideanLin_le D _))
    _ ≤ ‖C‖ * (‖ex t‖ + ‖ex m‖) + ‖D‖ * (‖d t‖ + ‖d m‖) := by gcongr <;> exact norm_sub_le _ _
    _ ≤ ‖C‖ * (C_x * δ + C_x * δ) + ‖D‖ * (δ + δ) := by
        gcongr; exacts [hx_bd t ht, hx_bd m hm, hd t, hd m]
    _ = L_y * δ := by dsimp [L_y]; ring

private lemma pe_window_transfer {n_x n_y : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_y) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hA : A.IsSchurStable) (hgain : IsUnitSteadyStateGain A B C D)
    {d : ℕ → EuclideanSpace ℝ (Fin n_y)} {δ L_y ρ_u : ℝ}
    (hδ : 0 < δ) (hLy : 0 < L_y) (hρu : 0 < ρ_u) {t₀ K p : ℕ} (hK : 1 ≤ K)
    (hPE : (ρ_u * δ ^ 2) • (1 : Matrix (Fin (n_x + 1) × Fin n_y) (Fin (n_x + 1) × Fin n_y) ℝ) ≤
      (1 / (K : ℝ)) • ∑ k ∈ Finset.Ico t₀ (t₀ + K),
        vecMulVec (stackedDiffVec d n_x k).ofLp (stackedDiffVec d n_x k).ofLp)
    (v : ℕ → EuclideanSpace ℝ (Fin n_y)) (c : Fin (p + 1) → ℝ)
    (hc_pos : 0 < ∑ j : Fin (p + 1), c j ^ 2)
    (hrel : ∀ k ∈ Finset.Ico t₀ (t₀ + K), ∑ j : Fin (p + 1), c j • v (k + j.1) =
      (cayleyHamiltonIOMatrix A B C D).toEuclideanLin (stackedDiffVec d n_x k))
    (hvb : ∀ m ∈ Finset.Ico t₀ (t₀ + K + p), ‖v m‖ ≤ L_y * δ) :
    (((K : ℝ) / ((K + p : ℕ) : ℝ)) * (ρ_u * (A.charpoly.eval 1) ^ 2 / (((n_x + 1 : ℕ) : ℝ) *
      ((p + 1 : ℕ) : ℝ) * (∑ j : Fin (p + 1), c j ^ 2) * L_y ^ 2))) •
      (1 : Matrix (Fin n_y) (Fin n_y) ℝ) ≤
      (1 / ((K + p : ℕ) : ℝ)) • ∑ m ∈ Finset.Ico t₀ (t₀ + K + p), normalizedOuter (v m) := by
  let N := K + p; let ℳ := cayleyHamiltonIOMatrix A B C D
  let S : Matrix (Fin n_y) (Fin n_y) ℝ :=
    (1 / (N : ℝ)) • ∑ m ∈ Finset.Ico t₀ (t₀ + N), normalizedOuter (v m)
  have hS_herm : S.IsHermitian :=
    isHermitian_smul_sum _ _ _ fun m _ ↦ isSymm_normalizedOuter (v m)
  let ρ : ℝ := ((K : ℝ) / (N : ℝ)) * (ρ_u * (A.charpoly.eval 1) ^ 2 /
    (((n_x + 1 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) * (∑ j : Fin (p + 1), c j ^ 2) * L_y ^ 2))
  have hmain : ρ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) ≤ S := by
    rw [le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_one ρ) hS_herm]; intro z
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_one_apply,
      real_inner_self_eq_norm_sq]
    let w := ℳᵀ.toEuclideanLin z; have hKpos : (0 : ℝ) < K := by positivity
    have hPE_w := inner_smul_one_le_of_le
      (isHermitian_smul_sum _ _ _ fun k _ ↦ transpose_vecMulVec _ _) hPE w
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply,
      inner_sum] at hPE_w
    have hG_pe : (K : ℝ) * (ρ_u * δ ^ 2) * ‖w‖ ^ 2 ≤
        ∑ k ∈ Finset.Ico t₀ (t₀ + K), ⟪z, ℳ.toEuclideanLin (stackedDiffVec d n_x k)⟫_ℝ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hPE_w hKpos.le
      rw [← mul_assoc (K : ℝ) (1 / (K : ℝ)), mul_one_div_cancel hKpos.ne', one_mul] at hmul
      have hterm : ∀ k ∈ Finset.Ico t₀ (t₀ + K),
          ⟪w, (vecMulVec (stackedDiffVec d n_x k).ofLp
            (stackedDiffVec d n_x k).ofLp).toEuclideanLin w⟫_ℝ =
            ⟪z, ℳ.toEuclideanLin (stackedDiffVec d n_x k)⟫_ℝ ^ 2 := fun k _ ↦ by
        rw [inner_vecMulVec_self_toEuclideanLin]; dsimp only [w]
        rw [← inner_toEuclideanLin_eq_inner_transpose]
      rw [Finset.sum_congr rfl hterm] at hmul; simpa only [mul_assoc] using hmul
    have hgram := inner_smul_one_le_of_le
      (by rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_transpose])
      (cayleyHamiltonIOMatrix_mul_transpose_ge hA hgain) z
    rw [mul_toEuclideanLin_apply, inner_toEuclideanLin_eq_inner_transpose,
      real_inner_self_eq_norm_sq] at hgram
    have hlow : (K : ℝ) * ρ_u * δ ^ 2 * ((A.charpoly.eval 1) ^ 2 / (n_x + 1 : ℝ)) * ‖z‖ ^ 2 ≤
        ∑ k ∈ Finset.Ico t₀ (t₀ + K), ⟪z, ℳ.toEuclideanLin (stackedDiffVec d n_x k)⟫_ℝ ^ 2 :=
      ((by ring : _ = (K : ℝ) * (ρ_u * δ ^ 2) * _).trans_le
        (mul_le_mul_of_nonneg_left hgram (by positivity))).trans hG_pe
    have hcs_k : ∀ k ∈ Finset.Ico t₀ (t₀ + K),
        ⟪z, ℳ.toEuclideanLin (stackedDiffVec d n_x k)⟫_ℝ ^ 2 ≤
          (∑ j : Fin (p + 1), c j ^ 2) * ∑ j : Fin (p + 1), ⟪z, v (k + j.1)⟫_ℝ ^ 2 := fun k hk ↦ by
      rw [← hrel k hk, inner_sum]; simp_rw [inner_smul_right]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun j ↦ ⟪z, v (k + j.1)⟫_ℝ)
    have hswap : ∑ k ∈ Finset.Ico t₀ (t₀ + K), ∑ j : Fin (p + 1), ⟪z, v (k + j.1)⟫_ℝ ^ 2 ≤
        ((p + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, v m⟫_ℝ ^ 2 := by
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin (p + 1), ∑ k ∈ Finset.Ico t₀ (t₀ + K), ⟪z, v (k + j.1)⟫_ℝ ^ 2 ≤
          ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, v m⟫_ℝ ^ 2 := fun j ↦ by
        simp_rw [Nat.add_comm _ j.1]; rw [Finset.sum_Ico_add (fun m ↦ ⟪z, v m⟫_ℝ ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico
          (Nat.le_add_right t₀ j.1) (by dsimp [N]; have hj2 := j.2; omega))
          (fun _ _ _ ↦ sq_nonneg _)
      exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (by simp)
    have hvm_sq : ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, v m⟫_ℝ ^ 2 ≤ (L_y * δ) ^ 2 *
        ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, (normalizedOuter (v m)).toEuclideanLin z⟫_ℝ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hpos_outer : 0 ≤ ⟪z, (normalizedOuter (v m)).toEuclideanLin z⟫_ℝ := by
        rw [inner_normalizedOuter_toEuclideanLin]; split_ifs <;> positivity
      exact (sq_inner_le_norm_sq_mul_inner_normalizedOuter (v m) z).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (hvb m (by rwa [Nat.add_assoc])) 2) hpos_outer)
    have hup : ∑ k ∈ Finset.Ico t₀ (t₀ + K), ⟪z, ℳ.toEuclideanLin (stackedDiffVec d n_x k)⟫_ℝ ^ 2 ≤
        (∑ j : Fin (p + 1), c j ^ 2) * ((p + 1 : ℕ) : ℝ) * (L_y * δ) ^ 2 *
          ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, (normalizedOuter (v m)).toEuclideanLin z⟫_ℝ :=
      (((Finset.sum_le_sum hcs_k).trans_eq (Finset.mul_sum ..).symm).trans
        (mul_le_mul_of_nonneg_left hswap hc_pos.le)).trans_eq (mul_assoc _ _ _).symm |>.trans
        ((mul_le_mul_of_nonneg_left hvm_sq
          (by positivity : 0 ≤ (∑ j : Fin (p + 1), c j ^ 2) * ((p + 1 : ℕ) : ℝ))).trans_eq
          (by ring))
    have hNpos : (0 : ℝ) < N := by dsimp [N]; positivity
    have hden : (0 : ℝ) < (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (∑ j : Fin (p + 1), c j ^ 2) *
        L_y ^ 2 * δ ^ 2 := by positivity
    rw [show ⟪z, S.toEuclideanLin z⟫_ℝ = (1 / (N : ℝ)) *
        ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, (normalizedOuter (v m)).toEuclideanLin z⟫_ℝ by
      dsimp only [S]; rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum,
        LinearMap.sum_apply, inner_sum]]
    refine le_of_mul_le_mul_right ?_ hden
    have hLHS : ρ * ‖z‖ ^ 2 * ((N : ℝ) * ((p + 1 : ℕ) : ℝ) * (∑ j : Fin (p + 1), c j ^ 2) *
        L_y ^ 2 * δ ^ 2) =
        (K : ℝ) * ρ_u * δ ^ 2 * ((A.charpoly.eval 1) ^ 2 / (n_x + 1 : ℝ)) * ‖z‖ ^ 2 := by
      dsimp only [ρ]; have hnx1 : ((n_x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hnx1, hp1, hNpos.ne', hc_pos.ne', hLy.ne', hδ.ne']
    have hRHS : ((1 / (N : ℝ)) * ∑ m ∈ Finset.Ico t₀ (t₀ + N),
          ⟪z, (normalizedOuter (v m)).toEuclideanLin z⟫_ℝ) *
          ((N : ℝ) * ((p + 1 : ℕ) : ℝ) * (∑ j : Fin (p + 1), c j ^ 2) * L_y ^ 2 * δ ^ 2) =
        (∑ j : Fin (p + 1), c j ^ 2) * ((p + 1 : ℕ) : ℝ) * (L_y * δ) ^ 2 *
          ∑ m ∈ Finset.Ico t₀ (t₀ + N), ⟪z, (normalizedOuter (v m)).toEuclideanLin z⟫_ℝ := by
      field_simp [hNpos.ne']
    rw [hLHS, hRHS]; exact hlow.trans hup
  simpa only [S, ρ, N, Nat.add_assoc] using hmain

private lemma inv_le_div_add_of_one_le {K n_x : ℕ} (hK : 1 ≤ K) :
    ((n_x + 2 : ℕ) : ℝ)⁻¹ ≤ (K : ℝ) / ((K + n_x + 1 : ℕ) : ℝ) := by
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  push_cast; nlinarith

/-- **Linear Persistence-of-Excitation (PE) Transfer Theorem**: for Schur-stable `(A, B, C, D)`
with `1 ≤ n_y` and `IsUnitSteadyStateGain`, under `u_t = r + d_t` with `‖d_t‖ ≤ δ`, past burn-in
`T₀`, order-`(n_x + 1)` stacked input-difference PE transfers to trajectory error bounds and
consecutive/anchored normalized output PE with `δ`-, `r`-, `x₀`-, and `t`-independent constants. -/
theorem linear_pe_transfer {n_x n_y : ℕ} (hny : 1 ≤ n_y)
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_y) ℝ}
    {C : Matrix (Fin n_y) (Fin n_x) ℝ} {D : Matrix (Fin n_y) (Fin n_y) ℝ}
    (hA : A.IsSchurStable) (hgain : IsUnitSteadyStateGain A B C D)
    {M_A γ_A : ℝ} (hMA : 0 < M_A) (hγA : γ_A ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n_x)),
      ‖(A ^ k).toEuclideanLin x‖ ≤ M_A * γ_A ^ k * ‖x‖)
    (r : EuclideanSpace ℝ (Fin n_y)) (d : ℕ → EuclideanSpace ℝ (Fin n_y))
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ t : ℕ, ‖d t‖ ≤ δ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {T₀ : ℕ}
    (hT₀ : M_A * γ_A ^ T₀ * ‖x₀ - linearEquilibrium A B r‖ ≤ δ)
    {t₀ K : ℕ} (ht₀ : T₀ ≤ t₀) (hK : 1 ≤ K) {ρ_u : ℝ} (hρu : 0 < ρ_u)
    (hPE : (ρ_u * δ ^ 2) • (1 : Matrix (Fin (n_x + 1) × Fin n_y) (Fin (n_x + 1) × Fin n_y) ℝ) ≤
      (1 / (K : ℝ)) • ∑ k ∈ Finset.Ico t₀ (t₀ + K),
        vecMulVec (stackedDiffVec d n_x k).ofLp (stackedDiffVec d n_x k).ofLp) :
    let u := fun t ↦ r + d t
    let x := stateRollout (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) x₀ u
    let y := rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
      (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) x₀ u
    let C_x := 1 + M_A * ‖B‖ / (1 - γ_A); let L_y := 2 * (‖C‖ * C_x + ‖D‖)
    let ρ_con := ((K : ℝ) / ((K + n_x : ℕ) : ℝ)) * (ρ_u * (A.charpoly.eval 1) ^ 2 /
      (((n_x + 1 : ℕ) : ℝ) ^ 2 * (∑ j : Fin (n_x + 1), A.charpoly.coeff j.1 ^ 2) * L_y ^ 2))
    let ρ_anc := ((K : ℝ) / ((K + n_x + 1 : ℕ) : ℝ)) * (ρ_u * (A.charpoly.eval 1) ^ 2 /
      (((n_x + 1 : ℕ) : ℝ) * ((n_x + 2 : ℕ) : ℝ) *
        (∑ j : Fin (n_x + 2), cayleyHamiltonDiffCoeff A j ^ 2) * L_y ^ 2))
    0 < L_y ∧ 0 < ρ_con ∧ 0 < ρ_anc ∧
      (∀ t : ℕ, T₀ ≤ t → ‖x t - linearEquilibrium A B r‖ ≤ C_x * δ) ∧
      (∀ t m : ℕ, T₀ ≤ t → T₀ ≤ m → ‖y t - y m‖ ≤ L_y * δ) ∧
      (ρ_con • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) ≤
        (1 / ((K + n_x : ℕ) : ℝ)) •
          ∑ m ∈ Finset.Ico t₀ (t₀ + K + n_x), normalizedOuter (y (m + 1) - y m)) ∧
      (∀ t : ℕ, T₀ ≤ t →
        ρ_anc • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) ≤
          (1 / ((K + n_x + 1 : ℕ) : ℝ)) •
            ∑ m ∈ Finset.Ico t₀ (t₀ + K + n_x + 1), normalizedOuter (y t - y m)) := by
  intro u x y C_x L_y ρ_con ρ_anc
  have hCx : 1 ≤ C_x := by
    have h1 : 0 < 1 - γ_A := sub_pos.mpr hγA.2
    dsimp [C_x]; linarith [show 0 ≤ M_A * ‖B‖ / (1 - γ_A) by positivity]
  have hLy_pos : 0 < L_y := by
    dsimp [L_y]; rcases pos_l2_opNorm_C_add_D_of_unitGain hny hgain with hC | hD <;>
      nlinarith [norm_nonneg C, norm_nonneg D]
  have ha_sq := one_le_sum_sq_charpoly_coeff A
  have hb_sq := one_le_sum_sq_cayleyHamiltonDiffCoeff A
  have hchi : 0 < (A.charpoly.eval 1) ^ 2 := sq_pos_of_ne_zero hA.charpoly_eval_one_ne_zero
  have hρ_con_pos : 0 < ρ_con := by dsimp [ρ_con]; positivity
  have hρ_anc_pos : 0 < ρ_anc := by
    have _ := inv_le_div_add_of_one_le (n_x := n_x) hK
    dsimp [ρ_anc]; positivity
  obtain ⟨hx_bd, hy_bd⟩ := linear_trajectory_error_bound C D hMA hγA hpow hA r d hd hT₀
  have hcon_pe : ρ_con • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) ≤
      (1 / ((K + n_x : ℕ) : ℝ)) •
        ∑ m ∈ Finset.Ico t₀ (t₀ + K + n_x), normalizedOuter (y (m + 1) - y m) := by
    have htr := pe_window_transfer hA hgain hδ hLy_pos hρu hK hPE (fun m ↦ y (m + 1) - y m)
      (fun j : Fin (n_x + 1) ↦ A.charpoly.coeff j.1) (by linarith)
      (fun k _ ↦ by
        have hc := cayleyHamilton_io_consecutive_diff (A := A) (B := B) (C := C) (D := D)
          (u := u) (x := x) (y := y) (fun _ ↦ rfl) (fun _ ↦ rfl) k
        rwa [show u = fun t ↦ r + d t from rfl, stackedDiffVec_const_add] at hc)
      (fun m hm ↦ hy_bd (m + 1) m (ht₀.trans (Finset.mem_Ico.mp hm).1 |>.trans (Nat.le_succ m))
        (ht₀.trans (Finset.mem_Ico.mp hm).1))
    simpa only [ρ_con, Nat.add_assoc, sq] using htr
  refine ⟨hLy_pos, hρ_con_pos, hρ_anc_pos, hx_bd, hy_bd, hcon_pe, fun t ht ↦ ?_⟩
  have htr := pe_window_transfer hA hgain hδ hLy_pos hρu hK hPE (fun m ↦ y t - y m)
    (cayleyHamiltonDiffCoeff A) (by linarith)
    (fun k _ ↦ by
      have hc := cayleyHamilton_io_anchored_diff (A := A) (B := B) (C := C) (D := D)
        (u := u) (x := x) (y := y) (fun _ ↦ rfl) (fun _ ↦ rfl) t k
      rwa [show u = fun t ↦ r + d t from rfl, stackedDiffVec_const_add] at hc)
    (fun m hm ↦ hy_bd t m ht (ht₀.trans (Finset.mem_Ico.mp hm).1))
  simpa only [ρ_anc, Nat.add_assoc] using htr

end LinearPETransfer
end Dynamics

/-! ### 5. Concrete Witnesses and Degeneracy Examples -/

namespace Dynamics
section Witnesses

open Matrix
open scoped Matrix.Norms.L2Operator

private lemma isSchurStable_half_smul_one_pow_bound {n : ℕ} (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ k).toEuclideanLin x‖ ≤
      1 * (1 / 2 : ℝ) ^ k * ‖x‖ := by
  rw [smul_pow, one_pow, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (by norm_num) k), one_mul]

private lemma steinSeries_half_smul_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    steinSeries ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) Q = (4 / 3 : ℝ) • Q := by
  have hA : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSchurStable :=
    isSchurStable_smul_one (by norm_num)
  refine (hA.eq_steinSeries_of_steinLinearMap_eq ?_).symm
  rw [steinLinearMap_apply, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul, ← sub_smul]; norm_num

private lemma isUnitSteadyStateGain_half_smul_one (n : ℕ) :
    IsUnitSteadyStateGain ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 0 := by
  have h1A : 1 - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = (1 / 2 : ℝ) • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
  have h1Ainv : (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine inv_eq_left_inv ?_
    rw [h1A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  rw [isUnitSteadyStateGain_iff, h1Ainv, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, add_zero]; norm_num

/-- **Positive 3-periodic PE transfer witness** on `Fin 1`: `A = B = (1 / 2) • 1`, `C = 1`, `D = 0`
has unit steady-state gain, Stein solution `P = (4 / 3) • Q` (`PosDef`), `χ_A(X) = X - C (1 / 2)`,
`M_0 = 1 / 2, M_1 = 0`, and 3-periodic dither `d_t = δ • 1_{3 ∣ t}` transfers to `δ`-, `r`-,
and `t`-independent normalized anchored output PE. -/
theorem witness_linear_pe_transfer_fin_one (Q : Matrix (Fin 1) (Fin 1) ℝ) (hQ : Q.PosDef) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    A.IsSchurStable ∧ IsUnitSteadyStateGain A B C D ∧ steinSeries A Q = (4 / 3 : ℝ) • Q ∧
      (steinSeries A Q).PosDef ∧ A.charpoly = Polynomial.X - Polynomial.C (1 / 2 : ℝ) ∧
      cayleyHamiltonIOBlock A B C D 0 = (1 / 2 : ℝ) • 1 ∧
      cayleyHamiltonIOBlock A B C D 1 = 0 ∧
      (∀ δ : ℝ,
        let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (if t % 3 = 0 then δ else 0) • e₀
        ((1 / 3 : ℝ) * δ ^ 2) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) ≤
          (1 / 3 : ℝ) • ∑ k ∈ Finset.Ico 0 3,
            vecMulVec (stackedDiffVec d 1 k).ofLp (stackedDiffVec d 1 k).ofLp) ∧
      ∃ ρ_anc : ℝ, 0 < ρ_anc ∧ ∀ (δ : ℝ), 0 < δ → ∀ (r : EuclideanSpace ℝ (Fin 1)),
        let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (if t % 3 = 0 then δ else 0) • e₀
        let x₀ := linearEquilibrium A B r
        let y := rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
          (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) x₀ (fun t ↦ r + d t)
        ∀ t : ℕ, ρ_anc • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
          (1 / 5 : ℝ) • ∑ m ∈ Finset.Ico 0 5, normalizedOuter (y t - y m) := by
  intro A B C D e₀
  have hA : A.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hgain : IsUnitSteadyStateGain A B C D := isUnitSteadyStateGain_half_smul_one 1
  have hchar : A.charpoly = Polynomial.X - Polynomial.C (1 / 2 : ℝ) := by
    rw [show A = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) by
      ext i j; fin_cases i; fin_cases j; simp [A], charpoly_diagonal]; simp
  have hM0 : cayleyHamiltonIOBlock A B C D 0 = (1 / 2 : ℝ) • 1 := by
    rw [cayleyHamiltonIOBlock_def, Fin.val_zero, show Finset.Ico (0 + 1) (1 + 1) = {1} by decide,
      Finset.sum_singleton, hchar]
    ext i j; fin_cases i; fin_cases j; simp [B, C, D]
  have hM1 : cayleyHamiltonIOBlock A B C D 1 = 0 := by
    simpa using cayleyHamiltonIOBlock_last A B C D
  have hGram : ∀ {δ : ℝ},
      let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (if t % 3 = 0 then δ else 0) • e₀
      ((1 / 3 : ℝ) * δ ^ 2) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) ≤
        (1 / 3 : ℝ) • ∑ k ∈ Finset.Ico 0 3,
          vecMulVec (stackedDiffVec d 1 k).ofLp (stackedDiffVec d 1 k).ofLp := by
    intro δ d
    rw [le_iff_forall_inner_toEuclideanLin_le (isHermitian_smul_one _)
      (isHermitian_smul_sum _ _ _ fun _ _ ↦ transpose_vecMulVec _ _)]; intro v
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_one_apply,
      real_inner_self_eq_norm_sq, map_smul, LinearMap.smul_apply, inner_smul_right, map_sum,
      LinearMap.sum_apply, inner_sum]
    have hIco : Finset.Ico 0 3 = {0, 1, 2} := by decide
    simp_rw [inner_vecMulVec_self_toEuclideanLin, hIco,
      Finset.sum_insert (by decide : 0 ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    have hd0 : ⟪v, stackedDiffVec d 1 0⟫_ℝ = -δ * v (0, 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]; simp [d, e₀, stackedDiffVec_apply]
    have hd1 : ⟪v, stackedDiffVec d 1 1⟫_ℝ = δ * v (1, 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]; simp [d, e₀, stackedDiffVec_apply]
    have hd2 : ⟪v, stackedDiffVec d 1 2⟫_ℝ = δ * (v (0, 0) - v (1, 0)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]; simp [d, e₀, stackedDiffVec_apply]; ring
    have hvnorm : ‖v‖ ^ 2 = v (0, 0) ^ 2 + v (1, 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hd0, hd1, hd2, hvnorm]; linarith [show 0 ≤ δ ^ 2 * (v (0, 0) - v (1, 0)) ^ 2 by positivity]
  let L_y0 : ℝ := 2 * (‖C‖ * (1 + (1 : ℝ) * ‖B‖ / (1 - (1 / 2 : ℝ))) + ‖D‖)
  let ρ_anc0 : ℝ := ((3 : ℝ) / ((3 + 1 + 1 : ℕ) : ℝ)) * ((1 / 3 : ℝ) * (A.charpoly.eval 1) ^ 2 /
    (((1 + 1 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) *
      (∑ j : Fin (1 + 2), cayleyHamiltonDiffCoeff A j ^ 2) * L_y0 ^ 2))
  have hanc0 : ∀ {δ : ℝ} (hδ : 0 < δ) (r : EuclideanSpace ℝ (Fin 1)),
      0 < ρ_anc0 ∧
        ∀ t : ℕ, ρ_anc0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
          (1 / 5 : ℝ) • ∑ m ∈ Finset.Ico 0 5, normalizedOuter
            (rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
              (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc)
              (linearEquilibrium A B r)
              (fun s ↦ r + (fun k ↦ (if k % 3 = 0 then δ else 0) • e₀) s) t -
             rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
              (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc)
              (linearEquilibrium A B r)
              (fun s ↦ r + (fun k ↦ (if k % 3 = 0 then δ else 0) • e₀) s) m) := by
    intro δ hδ r
    let d : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (if t % 3 = 0 then δ else 0) • e₀
    let x₀ := linearEquilibrium A B r
    have hd_bd : ∀ t : ℕ, ‖d t‖ ≤ δ := fun t ↦ by
      dsimp only [d]; rw [norm_smul, Real.norm_eq_abs,
        show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one]
      split_ifs <;> simp [abs_of_pos hδ, hδ.le]
    obtain ⟨-, -, hanc_pos, -, -, -, hanc_pe⟩ :=
      linear_pe_transfer (n_x := 1) (n_y := 1) le_rfl hA hgain
        zero_lt_one ⟨by norm_num, by norm_num⟩ (isSchurStable_half_smul_one_pow_bound (n := 1))
        r d hδ hd_bd x₀ (T₀ := 0) (by simp [x₀, hδ.le]) le_rfl (K := 3) (by norm_num)
        (ρ_u := 1 / 3) (by norm_num) (by simpa only [Nat.cast_ofNat] using hGram)
    refine ⟨hanc_pos, fun t ↦ ?_⟩
    have ht := hanc_pe t (Nat.zero_le t)
    rwa [show ((3 + 1 + 1 : ℕ) : ℝ) = 5 by norm_num, show (0 + 3 + 1 + 1 : ℕ) = 5 by rfl] at ht
  refine ⟨hA, hgain, steinSeries_half_smul_one Q, hA.posDef_steinSeries hQ,
    hchar, hM0, hM1, fun _ ↦ hGram, ⟨ρ_anc0, (hanc0 zero_lt_one 0).1, fun _ hδ r t ↦
      (hanc0 hδ r).2 t⟩⟩

/-- **Two-dimensional Schur-stable Stein and unit-gain witness** on `Fin 2`. -/
theorem witness_stein_and_unitGain_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    Nontrivial (Fin 2) ∧ A.IsSchurStable ∧ Q.PosDef ∧ IsUnitSteadyStateGain A B C D ∧
      steinSeries A Q = (4 / 3 : ℝ) • Q ∧
      HasDiscreteISS (fun x d ↦ A.toEuclideanLin x + B.toEuclideanLin d) 0 ∧
      A.charpoly.eval 1 = 1 / 4 ∧
      ((1 / 4 : ℝ) ^ 2 / 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        cayleyHamiltonIOMatrix A B C D * (cayleyHamiltonIOMatrix A B C D)ᵀ := by
  intro A B C D Q
  have hA : A.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hQ : Q.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hgain : IsUnitSteadyStateGain A B C D := isUnitSteadyStateGain_half_smul_one 2
  have hchar : A.charpoly.eval 1 = 1 / 4 := by
    rw [eval_charpoly, show Matrix.scalar (Fin 2) (1 : ℝ) = 1 from map_one _, det_fin_two]
    simp [A]; norm_num
  have hgram := cayleyHamiltonIOMatrix_mul_transpose_ge hA hgain; rw [hchar] at hgram
  refine ⟨inferInstance, hA, hQ, hgain, steinSeries_half_smul_one Q,
    hasDiscreteISS_linear_of_isSchurStable hA B, hchar, by norm_num at hgram ⊢; exact hgram⟩

/-- **Degeneracy witness (`B = 0`, `D = 0`)**: on `Fin 2`, `A = (1 / 2) • 1`, `B = 0`, `C = 1`,
`D = 0` fails `IsUnitSteadyStateGain`, has `cayleyHamiltonIOMatrix = 0`, and at `x₀ = 0` yields
`y_t = 0` and `normalizedOuter (y_t - y_m) = 0` for every input sequence. -/
theorem witness_degeneracy_zero_B_D_fin_two (u : ℕ → EuclideanSpace ℝ (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := 0
    let y := rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
      (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) 0 u
    A.IsSchurStable ∧ ¬ IsUnitSteadyStateGain A B C D ∧ cayleyHamiltonIOMatrix A B C D = 0 ∧
      (∀ t : ℕ, y t = 0) ∧ (∀ t m : ℕ, normalizedOuter (y t - y m) = 0) := by
  intro A B C D y
  have hx0 : ∀ t : ℕ,
      stateRollout (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) 0 u t = 0 := by
    intro t; induction t with | zero => rfl | succ t ih => rw [stateRollout_succ, ih]; simp [B]
  have hy0 : ∀ t : ℕ, y t = 0 := fun t ↦ by
    dsimp only [y]; rw [rolledOutOutput_apply, hx0 t]; simp [D]
  refine ⟨isSchurStable_smul_one (by norm_num), fun hgain ↦ ?_,
    cayleyHamiltonIOMatrix_zero_input_zero_feedthrough A C, hy0, fun t m ↦ by simp [hy0 t, hy0 m]⟩
  rw [isUnitSteadyStateGain_iff, show B = 0 from rfl, show D = 0 from rfl,
    Matrix.mul_zero, zero_add] at hgain
  simpa using congrFun (congrFun hgain 0) 0

/-- **Burn-in necessity witness**: for `A = B = (1 / 2) • 1`, `C = 1`, `D = 0`, `u = 0`, and
`x₀ = EuclideanSpace.single 0 1` on `Fin 2`, `‖y 0 - y 1‖ = 1 / 2` regardless of `δ > 0`. -/
theorem witness_burn_in_essential_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1; let D : Matrix (Fin 2) (Fin 2) ℝ := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y := rolledOutOutput (fun _ xc uc ↦ C.toEuclideanLin xc + D.toEuclideanLin uc)
      (fun _ xc uc ↦ A.toEuclideanLin xc + B.toEuclideanLin uc) x₀ (fun _ ↦ 0)
    ‖y 0 - y 1‖ = 1 / 2 := by
  intro A B C D x₀ y
  have hy0 : y 0 = x₀ := by
    dsimp only [y]; rw [rolledOutOutput_apply, stateRollout_zero]; simp [C, D, toEuclideanLin]
  have hy1 : y 1 = (1 / 2 : ℝ) • x₀ := by
    dsimp only [y]; rw [rolledOutOutput_apply, stateRollout_succ, stateRollout_zero]
    simp [A, B, C, D, toEuclideanLin]
  rw [hy0, hy1, show x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ by module, norm_smul,
    Real.norm_of_nonneg (by norm_num), show ‖x₀‖ = 1 by simp [x₀, PiLp.norm_single], mul_one]

end Witnesses
end Dynamics
