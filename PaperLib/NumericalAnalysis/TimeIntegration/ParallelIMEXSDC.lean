module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Diagonal Implicit–Explicit Parallel Spectral Deferred Correction for Semi-Discrete DAEs

Collocation differential-algebraic equation (DAE) systems, diagonal implicit–explicit (IMEX)
spectral deferred correction (SDC) preconditioned sweeps in abstract operator and Kronecker-product
block-matrix forms, fixed-point consistency, node-local parallel decoupling, Banach contraction
convergence, MPI `Reduce`/`Bcast` collective semantics with exact serial–parallel algebraic
equivalence, and the Freese–Lunet–Ruprecht parallel-in-time (PinT) performance model.

## Main declarations

* `SpectralDeferredCorrection.IsCollocationDAESolution`,
  `SpectralDeferredCorrection.diagIMEXSDCRHS`, `SpectralDeferredCorrection.IsDiagIMEXSDCSweep`,
  `SpectralDeferredCorrection.isCollocationDAESolution_toLin'_iff_kronecker_mulVec`,
  `SpectralDeferredCorrection.isDiagIMEXSDCSweep_toLin'_iff_kronecker_mulVec`: real-module and
  Kronecker-product (`⊗ₖ`) formulations of collocation DAEs and diagonal IMEX SDC sweeps.
* `SpectralDeferredCorrection.isDiagIMEXSDCSweep_self_iff_isCollocationDAESolution`,
  `SpectralDeferredCorrection.diagIMEXSDCSweep`, `SpectralDeferredCorrection.diagIMEXSDCIterate`,
  `SpectralDeferredCorrection.diagIMEXSDCStep`,
  `SpectralDeferredCorrection.isDiagIMEXSDCSweep_iff_eq_diagIMEXSDCSweep`,
  `SpectralDeferredCorrection.existsUnique_isDiagIMEXSDCSweep`: fixed-point consistency, node-local
  decoupled sweep map, copy-initialized `K`-sweep iteration, and stiffly accurate step readout.
* `SpectralDeferredCorrection.diagIMEXSDCSweep_error_eq`,
  `SpectralDeferredCorrection.norm_diagIMEXSDCSweep_sub_le`,
  `SpectralDeferredCorrection.contractingWith_diagIMEXSDCSweep`,
  `SpectralDeferredCorrection.existsUnique_isCollocationDAESolution`,
  `SpectralDeferredCorrection.norm_diagIMEXSDCIterate_sub_le`,
  `SpectralDeferredCorrection.tendsto_diagIMEXSDCIterate`: sweep error identity, Lipschitz
  contraction bound, Banach fixed-point solvability, geometric error decay, `K → ∞` convergence,
  and zero-field examples.
* `SpectralDeferredCorrection.mpiReduceSum`, `SpectralDeferredCorrection.mpiBcast`,
  `SpectralDeferredCorrection.mpiQuadContrib`, `SpectralDeferredCorrection.mpiIMEXSDCRHS`,
  `SpectralDeferredCorrection.mpiIMEXSDCSweep`, `SpectralDeferredCorrection.mpiIMEXSDCIterate`,
  `SpectralDeferredCorrection.mpiIMEXSDCStep`,
  `SpectralDeferredCorrection.mpiIMEXSDCRHS_eq_diagIMEXSDCRHS`,
  `SpectralDeferredCorrection.mpiIMEXSDCSweep_eq_diagIMEXSDCSweep`,
  `SpectralDeferredCorrection.mpiIMEXSDCIterate_eq_diagIMEXSDCIterate`,
  `SpectralDeferredCorrection.mpiIMEXSDCStep_apply_eq_diagIMEXSDCStep`: MPI collective primitives
  and exact algebraic equivalence with serial diagonal IMEX SDC.
* `SpectralDeferredCorrection.sdcSeqEvalSolveCount`, `SpectralDeferredCorrection.sdcSeqCost`,
  `SpectralDeferredCorrection.sdcPinTCost`, `SpectralDeferredCorrection.rkStepCost`,
  `SpectralDeferredCorrection.sdcPinTSpeedup`, `SpectralDeferredCorrection.sdcPinTEfficiency`,
  `SpectralDeferredCorrection.sdcSeqEvalCount_eq`, `SpectralDeferredCorrection.sdcSeqSolveCount_eq`,
  `SpectralDeferredCorrection.sdcSeqCost_div_sdcPinTCost`,
  `SpectralDeferredCorrection.sdcPinTEfficiency_eq_one_sub`,
  `SpectralDeferredCorrection.sdcPinTSpeedup_pos`, `SpectralDeferredCorrection.sdcPinTSpeedup_lt`,
  `SpectralDeferredCorrection.sdcPinTEfficiency_pos`,
  `SpectralDeferredCorrection.sdcPinTEfficiency_lt_one`,
  `SpectralDeferredCorrection.sdcPinTSpeedup_strictMono`,
  `SpectralDeferredCorrection.sdcPinTEfficiency_strictMono`,
  `SpectralDeferredCorrection.tendsto_sdcPinTSpeedup`,
  `SpectralDeferredCorrection.tendsto_sdcPinTEfficiency`: Freese–Lunet–Ruprecht PinT cost, speedup,
  and efficiency model with loop-guard accounting, strict sub-unity bounds, monotonicity,
  asymptotic optimality, and concrete `SDC44` / `SDC23` witnesses.
-/

@[expose] public section

namespace SpectralDeferredCorrection

/-! ### Collocation DAE System and Diagonal IMEX SDC Preconditioned Sweep -/

section AlgebraicSweep
variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nodal stage tuple `X : Fin M → E` solves the semi-discrete collocation DAE system with
collocation matrix `Q`, mass operator `M_op`, linear operator `L_op`, nonlinear operator `N_op`,
step size `dt`, and initial state `u₀` if at every quadrature node `m : Fin M`,
`M_op (X m) - dt • ∑ j, Q m j • L_op (X j) - dt • ∑ j, Q m j • N_op (X j) = M_op u₀`. -/
def IsCollocationDAESolution (Q : Matrix (Fin M) (Fin M) ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) : Prop :=
  ∀ m : Fin M,
    M_op (X m) - dt • ∑ j : Fin M, Q m j • L_op (X j) - dt • ∑ j : Fin M, Q m j • N_op (X j) =
      M_op u₀

theorem isCollocationDAESolution_def (Q : Matrix (Fin M) (Fin M) ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) :
    IsCollocationDAESolution Q M_op L_op N_op dt u₀ X = ∀ m : Fin M,
      M_op (X m) - dt • ∑ j : Fin M, Q m j • L_op (X j) - dt • ∑ j : Fin M, Q m j • N_op (X j) =
        M_op u₀ := rfl

theorem isCollocationDAESolution_iff (Q : Matrix (Fin M) (Fin M) ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) :
    IsCollocationDAESolution Q M_op L_op N_op dt u₀ X ↔ ∀ m : Fin M,
      M_op (X m) - dt • ∑ j : Fin M, Q m j • L_op (X j) - dt • ∑ j : Fin M, Q m j • N_op (X j) =
        M_op u₀ := Iff.rfl

/-- Combined-sum characterization of `IsCollocationDAESolution`. -/
theorem isCollocationDAESolution_iff_sum_add (Q : Matrix (Fin M) (Fin M) ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) :
    IsCollocationDAESolution Q M_op L_op N_op dt u₀ X ↔ ∀ m : Fin M,
      M_op (X m) - dt • ∑ j : Fin M, Q m j • (L_op (X j) + N_op (X j)) = M_op u₀ := by
  simp_rw [isCollocationDAESolution_iff, smul_add, Finset.sum_add_distrib, smul_add,
    sub_add_eq_sub_sub]

/-- Right-hand side of the diagonal IMEX SDC preconditioned sweep at quadrature node `m : Fin M`:
`M_op u₀ + dt • ∑ j, Q m j • (L_op (X j) + N_op (X j)) - dt • qDiag m • L_op (X m)`. -/
def diagIMEXSDCRHS (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) (m : Fin M) : E :=
  M_op u₀ + dt • ∑ j : Fin M, Q m j • (L_op (X j) + N_op (X j)) - dt • qDiag m • L_op (X m)

theorem diagIMEXSDCRHS_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) :
    diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X = fun m ↦
      M_op u₀ + dt • ∑ j : Fin M, Q m j • (L_op (X j) + N_op (X j)) -
        dt • qDiag m • L_op (X m) := rfl

@[simp, grind =] theorem diagIMEXSDCRHS_apply (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) (m : Fin M) :
    diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m =
      M_op u₀ + dt • ∑ j : Fin M, Q m j • (L_op (X j) + N_op (X j)) -
        dt • qDiag m • L_op (X m) := rfl

/-- Relational specification of one diagonal IMEX SDC preconditioned sweep advancing `X` to
`X_next` via the node-local shifted pencil `M_op - (dt * qDiag m) • L_op`. -/
def IsDiagIMEXSDCSweep (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (u₀ : E) (X X_next : Fin M → E) : Prop :=
  ∀ m : Fin M, M_op (X_next m) - (dt * qDiag m) • L_op (X_next m) =
    diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m

theorem isDiagIMEXSDCSweep_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X X_next : Fin M → E) :
    IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X X_next = ∀ m : Fin M,
      M_op (X_next m) - (dt * qDiag m) • L_op (X_next m) =
        diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m := rfl

theorem isDiagIMEXSDCSweep_iff (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X X_next : Fin M → E) :
    IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X X_next ↔ ∀ m : Fin M,
      M_op (X_next m) - (dt * qDiag m) • L_op (X_next m) =
        diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m := Iff.rfl

/-- Difference of two diagonal IMEX SDC right-hand sides separates into `(Q - diag(qDiag))` applied
to `L_op (X - Y)` plus the nonlinear collocation difference. -/
theorem diagIMEXSDCRHS_sub (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X Y : Fin M → E) (m : Fin M) :
    diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m -
        diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ Y m =
      dt • ∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j) +
        dt • ∑ j : Fin M, Q m j • (N_op (X j) - N_op (Y j)) := by
  have hdiag :
      ∑ j : Fin M, Matrix.diagonal qDiag m j • L_op (X j - Y j) = qDiag m • L_op (X m - Y m) := by
    simp [Matrix.diagonal_apply]
  have hlin :
      ∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j) =
        (∑ j : Fin M, Q m j • L_op (X j - Y j)) - qDiag m • L_op (X m - Y m) := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hdiag]
  rw [hlin, smul_sub, diagIMEXSDCRHS_apply, diagIMEXSDCRHS_apply]
  simp_rw [map_sub, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_add, smul_sub]
  abel

/-- **Fixed-point consistency**: for any `qDiag`, `X` is a fixed point of the diagonal IMEX SDC
sweep if and only if `X` solves the collocation DAE system. -/
theorem isDiagIMEXSDCSweep_self_iff_isCollocationDAESolution (Q : Matrix (Fin M) (Fin M) ℝ)
    (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E)
    (X : Fin M → E) :
    IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X X ↔
      IsCollocationDAESolution Q M_op L_op N_op dt u₀ X := by
  rw [isDiagIMEXSDCSweep_iff, isCollocationDAESolution_iff_sum_add]
  refine forall_congr' fun m ↦ ?_
  rw [diagIMEXSDCRHS_apply, mul_smul]
  exact ⟨fun h ↦ by rw [sub_left_inj.mp h, add_sub_cancel_right], fun h ↦ by rw [← h]; abel⟩

/-- **Exact sweep error identity** relative to any collocation DAE solution `X_star`. -/
theorem diagIMEXSDCSweep_error_eq {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt : ℝ} {u₀ : E} {X X_next X_star : Fin M → E}
    (hX : IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X X_next)
    (hStar : IsCollocationDAESolution Q M_op L_op N_op dt u₀ X_star) (m : Fin M) :
    M_op (X_next m - X_star m) - (dt * qDiag m) • L_op (X_next m - X_star m) =
      dt • ∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - X_star j) +
        dt • ∑ j : Fin M, Q m j • (N_op (X j) - N_op (X_star j)) := by
  have hStarSweep : IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X_star X_star :=
    (isDiagIMEXSDCSweep_self_iff_isCollocationDAESolution Q qDiag M_op L_op N_op dt u₀ X_star).mpr
      hStar
  have hleft :
      M_op (X_next m - X_star m) - (dt * qDiag m) • L_op (X_next m - X_star m) =
        (M_op (X_next m) - (dt * qDiag m) • L_op (X_next m)) -
          (M_op (X_star m) - (dt * qDiag m) • L_op (X_star m)) := by
    rw [map_sub, map_sub, smul_sub]; abel
  rw [hleft, hX m, hStarSweep m, diagIMEXSDCRHS_sub]

end AlgebraicSweep

/-! ### Kronecker-Product Block-Matrix Equivalence -/

section KroneckerEquivalence
open scoped Matrix Kronecker

private lemma kronecker_mulVec_uncurry {M : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin M) (Fin M) ℝ) (B : Matrix n n ℝ) (X : Fin M → n → ℝ) (m : Fin M) (i : n) :
    ((A ⊗ₖ B) *ᵥ Function.uncurry X) (m, i) = (∑ j : Fin M, A m j • (B *ᵥ X j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Function.uncurry_apply_pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma one_kronecker_mulVec_uncurry {M : ℕ} {n : Type*} [Fintype n] (B : Matrix n n ℝ)
    (X : Fin M → n → ℝ) (m : Fin M) (i : n) :
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B) *ᵥ Function.uncurry X) (m, i) = (B *ᵥ X m) i := by
  rw [kronecker_mulVec_uncurry]
  have hsum : ∑ j : Fin M, (1 : Matrix (Fin M) (Fin M) ℝ) m j • (B *ᵥ X j) = B *ᵥ X m := by
    simp [Matrix.one_apply]
  rw [hsum]

private lemma diagonal_kronecker_mulVec_uncurry {M : ℕ} {n : Type*} [Fintype n] (d : Fin M → ℝ)
    (B : Matrix n n ℝ) (X : Fin M → n → ℝ) (m : Fin M) (i : n) :
    ((Matrix.diagonal d ⊗ₖ B) *ᵥ Function.uncurry X) (m, i) = (d m • (B *ᵥ X m)) i := by
  rw [kronecker_mulVec_uncurry]
  have hsum : ∑ j : Fin M, Matrix.diagonal d m j • (B *ᵥ X j) = d m • (B *ᵥ X m) := by
    simp [Matrix.diagonal_apply]
  rw [hsum]

private lemma kronecker_one_mulVec_uncurry {M : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin M) (Fin M) ℝ) (X : Fin M → n → ℝ) (m : Fin M) (i : n) :
    ((A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ Function.uncurry X) (m, i) = (∑ j : Fin M, A m j • X j) i := by
  rw [kronecker_mulVec_uncurry]; simp

/-- **Kronecker-product equivalence for the collocation DAE system** on `n → ℝ`. -/
theorem isCollocationDAESolution_toLin'_iff_kronecker_mulVec {M : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (Q : Matrix (Fin M) (Fin M) ℝ) (M_mat L_mat : Matrix n n ℝ)
    (N_vec : (n → ℝ) → (n → ℝ)) (dt : ℝ) (u₀ : n → ℝ) (X : Fin M → n → ℝ) :
    IsCollocationDAESolution Q M_mat.toLin' L_mat.toLin' N_vec dt u₀ X ↔
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ M_mat - dt • (Q ⊗ₖ L_mat)) *ᵥ Function.uncurry X) -
          dt • ((Q ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ Function.uncurry (fun j ↦ N_vec (X j))) =
        ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ M_mat) *ᵥ Function.uncurry (fun _ ↦ u₀) := by
  rw [isCollocationDAESolution_iff, funext_iff, Prod.forall]
  refine forall_congr' fun m ↦ ?_
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply]
  rw [one_kronecker_mulVec_uncurry, kronecker_mulVec_uncurry, kronecker_one_mulVec_uncurry,
    one_kronecker_mulVec_uncurry]

/-- **Kronecker-product equivalence for a diagonal IMEX SDC sweep** on `n → ℝ`. -/
theorem isDiagIMEXSDCSweep_toLin'_iff_kronecker_mulVec {M : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_mat L_mat : Matrix n n ℝ) (N_vec : (n → ℝ) → (n → ℝ)) (dt : ℝ) (u₀ : n → ℝ)
    (X X_next : Fin M → n → ℝ) :
    IsDiagIMEXSDCSweep Q qDiag M_mat.toLin' L_mat.toLin' N_vec dt u₀ X X_next ↔
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ M_mat - dt • (Matrix.diagonal qDiag ⊗ₖ L_mat)) *ᵥ
          Function.uncurry X_next) =
        ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ M_mat) *ᵥ Function.uncurry (fun _ ↦ u₀) +
          dt • ((Q ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
              Function.uncurry (fun j ↦ (L_mat *ᵥ X j) + N_vec (X j))) -
          dt • ((Matrix.diagonal qDiag ⊗ₖ L_mat) *ᵥ Function.uncurry X) := by
  rw [isDiagIMEXSDCSweep_iff, funext_iff, Prod.forall]
  refine forall_congr' fun m ↦ ?_
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [diagIMEXSDCRHS_apply, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, mul_smul]
  rw [one_kronecker_mulVec_uncurry, diagonal_kronecker_mulVec_uncurry,
    one_kronecker_mulVec_uncurry, kronecker_one_mulVec_uncurry, diagonal_kronecker_mulVec_uncurry]
  rfl

end KroneckerEquivalence

/-! ### Node-Local Decoupled Sweep Map, Iteration, and Readout -/

section NodeLocalDecoupling
variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Explicit node-local decoupled diagonal IMEX SDC sweep map applying `P_inv m` at each node. -/
def diagIMEXSDCSweep (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E) (X : Fin M → E)
    (m : Fin M) : E :=
  P_inv m (diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m)

theorem diagIMEXSDCSweep_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E)
    (X : Fin M → E) :
    diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X =
      fun m ↦ P_inv m (diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m) := rfl

@[simp, grind =] theorem diagIMEXSDCSweep_apply (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E)
    (X : Fin M → E) (m : Fin M) :
    diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X m =
      P_inv m (diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m) := rfl

/-- **Node-local parallel decoupling**: when each `P_inv m` inverts `M_op - (dt * qDiag m) • L_op`,
`IsDiagIMEXSDCSweep` holds iff `X_next = diagIMEXSDCSweep ... X`. -/
theorem isDiagIMEXSDCSweep_iff_eq_diagIMEXSDCSweep {Q : Matrix (Fin M) (Fin M) ℝ}
    {qDiag : Fin M → ℝ} {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (u₀ : E) (X X_next : Fin M → E) :
    IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X X_next ↔
      X_next = diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X := by
  rw [isDiagIMEXSDCSweep_iff, funext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [← hP m (X_next m), diagIMEXSDCSweep_apply, LinearEquiv.symm_apply_eq]

/-- `diagIMEXSDCSweep` satisfies `IsDiagIMEXSDCSweep` when `P_inv` inverts the shifted pencils. -/
theorem isDiagIMEXSDCSweep_diagIMEXSDCSweep {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt : ℝ} {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (u₀ : E) (X : Fin M → E) :
    IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X
      (diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X) :=
  (isDiagIMEXSDCSweep_iff_eq_diagIMEXSDCSweep hP u₀ X _).mpr rfl

/-- Existence and uniqueness (`∃!`) of the next iterate of a diagonal IMEX SDC sweep. -/
theorem existsUnique_isDiagIMEXSDCSweep {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt : ℝ} {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (u₀ : E) (X : Fin M → E) :
    ∃! X_next : Fin M → E, IsDiagIMEXSDCSweep Q qDiag M_op L_op N_op dt u₀ X X_next :=
  ⟨diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X,
    isDiagIMEXSDCSweep_diagIMEXSDCSweep hP u₀ X,
    fun _ h ↦ (isDiagIMEXSDCSweep_iff_eq_diagIMEXSDCSweep hP u₀ X _).mp h⟩

/-- Fixed points of `diagIMEXSDCSweep` coincide with solutions of the collocation DAE system. -/
theorem diagIMEXSDCSweep_eq_self_iff_isCollocationDAESolution {Q : Matrix (Fin M) (Fin M) ℝ}
    {qDiag : Fin M → ℝ} {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (u₀ : E) (X : Fin M → E) :
    diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X = X ↔
      IsCollocationDAESolution Q M_op L_op N_op dt u₀ X := by
  rw [eq_comm, ← isDiagIMEXSDCSweep_iff_eq_diagIMEXSDCSweep hP u₀ X X,
    isDiagIMEXSDCSweep_self_iff_isCollocationDAESolution]

/-- `K`-sweep copy-initialized diagonal IMEX SDC nodal approximation from `fun _ ↦ u₀`. -/
def diagIMEXSDCIterate (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ) (u₀ : E) : Fin M → E :=
  (diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀)^[K] (fun _ ↦ u₀)

theorem diagIMEXSDCIterate_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ)
    (u₀ : E) :
    diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ =
      (diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀)^[K] (fun _ ↦ u₀) := rfl

@[simp, grind =] theorem diagIMEXSDCIterate_zero (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E) :
    diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv 0 u₀ = fun _ ↦ u₀ := rfl

@[simp, grind =] theorem diagIMEXSDCIterate_succ (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ)
    (u₀ : E) :
    diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv (K + 1) u₀ =
      diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀
        (diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀) :=
  Function.iterate_succ_apply' _ K _

/-- Stiffly accurate one-step diagonal IMEX SDC readout on `M + 1` nodes (`Fin.last M`). -/
def diagIMEXSDCStep (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (qDiag : Fin (M + 1) → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E))
    (K : ℕ) (u₀ : E) : E :=
  diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ (Fin.last M)

theorem diagIMEXSDCStep_def (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (qDiag : Fin (M + 1) → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E)) (K : ℕ) :
    diagIMEXSDCStep Q qDiag M_op L_op N_op dt P_inv K =
      fun u₀ ↦ diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ (Fin.last M) := rfl

@[simp, grind =] theorem diagIMEXSDCStep_apply (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (qDiag : Fin (M + 1) → ℝ) (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ)
    (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E)) (K : ℕ) (u₀ : E) :
    diagIMEXSDCStep Q qDiag M_op L_op N_op dt P_inv K u₀ =
      diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ (Fin.last M) := rfl

end NodeLocalDecoupling

/-! ### Banach Contraction Convergence of Diagonal IMEX SDC -/

section ContractionConvergence
variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One-sweep Lipschitz contraction bound** for `diagIMEXSDCSweep` in the supremum norm. -/
theorem norm_diagIMEXSDCSweep_sub_le {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    (M_op : E →ₗ[ℝ] E) {L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt C_P C_L L_N θ : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)} (hCP : 0 ≤ C_P) (hCL : 0 ≤ C_L) (hLN : 0 ≤ L_N) (hθ0 : 0 ≤ θ)
    (hP_bound : ∀ (m : Fin M) (r : E), ‖P_inv m r‖ ≤ C_P * ‖r‖)
    (hL_bound : ∀ x : E, ‖L_op x‖ ≤ C_L * ‖x‖)
    (hN_lip : ∀ x y : E, ‖N_op x - N_op y‖ ≤ L_N * ‖x - y‖)
    (hθ : ∀ m : Fin M, C_P * |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
      (∑ j : Fin M, |Q m j|) * L_N) ≤ θ)
    (u₀ : E) (X Y : Fin M → E) :
    ‖diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X -
        diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ Y‖ ≤ θ * ‖X - Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ0 (norm_nonneg _))).mpr fun m ↦ ?_
  have hmap : diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X m -
      diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ Y m =
    P_inv m (diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m -
      diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ Y m) := by
    rw [diagIMEXSDCSweep_apply, diagIMEXSDCSweep_apply, ← map_sub]
  have hlin_sum : ‖∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j)‖ ≤
      (∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L * ‖X - Y‖ := by
    calc ‖∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j)‖
        ≤ ∑ j : Fin M, ‖(Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j| * ‖L_op (X j - Y j)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j| * (C_L * ‖X - Y‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hL_bound (X j - Y j)).trans
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm (X - Y) j) hCL)) (abs_nonneg _)
      _ = (∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L * ‖X - Y‖ := by
          rw [← Finset.sum_mul, mul_assoc]
  have hnonlin_sum : ‖∑ j : Fin M, Q m j • (N_op (X j) - N_op (Y j))‖ ≤
      (∑ j : Fin M, |Q m j|) * L_N * ‖X - Y‖ := by
    calc ‖∑ j : Fin M, Q m j • (N_op (X j) - N_op (Y j))‖
        ≤ ∑ j : Fin M, ‖Q m j • (N_op (X j) - N_op (Y j))‖ := norm_sum_le _ _
      _ = ∑ j : Fin M, |Q m j| * ‖N_op (X j) - N_op (Y j)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin M, |Q m j| * (L_N * ‖X - Y‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hN_lip (X j) (Y j)).trans
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm (X - Y) j) hLN)) (abs_nonneg _)
      _ = (∑ j : Fin M, |Q m j|) * L_N * ‖X - Y‖ := by rw [← Finset.sum_mul, mul_assoc]
  have hrhs : ‖diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m -
      diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ Y m‖ ≤
    |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
      (∑ j : Fin M, |Q m j|) * L_N) * ‖X - Y‖ := by
    rw [diagIMEXSDCRHS_sub]
    calc ‖dt • ∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j) +
          dt • ∑ j : Fin M, Q m j • (N_op (X j) - N_op (Y j))‖
        ≤ ‖dt • ∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j)‖ +
            ‖dt • ∑ j : Fin M, Q m j • (N_op (X j) - N_op (Y j))‖ := norm_add_le _ _
      _ = |dt| * ‖∑ j : Fin M, (Q m j - Matrix.diagonal qDiag m j) • L_op (X j - Y j)‖ +
            |dt| * ‖∑ j : Fin M, Q m j • (N_op (X j) - N_op (Y j))‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L * ‖X - Y‖) +
            |dt| * ((∑ j : Fin M, |Q m j|) * L_N * ‖X - Y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hlin_sum (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hnonlin_sum (abs_nonneg _))
      _ = |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
            (∑ j : Fin M, |Q m j|) * L_N) * ‖X - Y‖ := by ring
  calc ‖diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X m -
        diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ Y m‖
      = ‖P_inv m (diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m -
          diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ Y m)‖ := by rw [hmap]
    _ ≤ C_P * ‖diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m -
          diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ Y m‖ := hP_bound m _
    _ ≤ C_P * (|dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
          (∑ j : Fin M, |Q m j|) * L_N) * ‖X - Y‖) := mul_le_mul_of_nonneg_left hrhs hCP
    _ = (C_P * |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
          (∑ j : Fin M, |Q m j|) * L_N)) * ‖X - Y‖ := by ring
    _ ≤ θ * ‖X - Y‖ := mul_le_mul_of_nonneg_right (hθ m) (norm_nonneg _)

/-- When `θ ∈ [0, 1)`, `diagIMEXSDCSweep` is a `θ`-contraction on `Fin M → E`. -/
theorem contractingWith_diagIMEXSDCSweep {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    (M_op : E →ₗ[ℝ] E) {L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt C_P C_L L_N θ : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)} (hCP : 0 ≤ C_P) (hCL : 0 ≤ C_L) (hLN : 0 ≤ L_N)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hP_bound : ∀ (m : Fin M) (r : E), ‖P_inv m r‖ ≤ C_P * ‖r‖)
    (hL_bound : ∀ x : E, ‖L_op x‖ ≤ C_L * ‖x‖)
    (hN_lip : ∀ x y : E, ‖N_op x - N_op y‖ ≤ L_N * ‖x - y‖)
    (hθ : ∀ m : Fin M, C_P * |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
      (∑ j : Fin M, |Q m j|) * L_N) ≤ θ) (u₀ : E) :
    ContractingWith ⟨θ, hθ0⟩ (diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀) := by
  refine ⟨by exact_mod_cast hθ1, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
  change dist (diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X)
      (diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ Y) ≤ θ * dist X Y
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_diagIMEXSDCSweep_sub_le M_op hCP hCL hLN hθ0 hP_bound hL_bound hN_lip hθ u₀ X Y

/-- **Banach fixed-point existence and uniqueness** for the collocation DAE system on `E`. -/
theorem existsUnique_isCollocationDAESolution [CompleteSpace E] {Q : Matrix (Fin M) (Fin M) ℝ}
    {qDiag : Fin M → ℝ} {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt C_P C_L L_N θ : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (hCP : 0 ≤ C_P) (hCL : 0 ≤ C_L) (hLN : 0 ≤ L_N) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hP_bound : ∀ (m : Fin M) (r : E), ‖P_inv m r‖ ≤ C_P * ‖r‖)
    (hL_bound : ∀ x : E, ‖L_op x‖ ≤ C_L * ‖x‖)
    (hN_lip : ∀ x y : E, ‖N_op x - N_op y‖ ≤ L_N * ‖x - y‖)
    (hθ : ∀ m : Fin M, C_P * |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
      (∑ j : Fin M, |Q m j|) * L_N) ≤ θ) (u₀ : E) :
    ∃! X_star : Fin M → E, IsCollocationDAESolution Q M_op L_op N_op dt u₀ X_star := by
  have hc :=
    contractingWith_diagIMEXSDCSweep M_op hCP hCL hLN hθ0 hθ1 hP_bound hL_bound hN_lip hθ u₀
  refine ⟨hc.fixedPoint _, ?_, fun X hX ↦ ?_⟩
  · exact (diagIMEXSDCSweep_eq_self_iff_isCollocationDAESolution hP u₀ _).mp hc.fixedPoint_isFixedPt
  · exact hc.fixedPoint_unique
      ((diagIMEXSDCSweep_eq_self_iff_isCollocationDAESolution hP u₀ X).mpr hX)

/-- **Geometric error decay** of copy-initialized diagonal IMEX SDC iterates at rate `θ ^ K`. -/
theorem norm_diagIMEXSDCIterate_sub_le {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt C_P C_L L_N θ : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (hCP : 0 ≤ C_P) (hCL : 0 ≤ C_L) (hLN : 0 ≤ L_N) (hθ0 : 0 ≤ θ)
    (hP_bound : ∀ (m : Fin M) (r : E), ‖P_inv m r‖ ≤ C_P * ‖r‖)
    (hL_bound : ∀ x : E, ‖L_op x‖ ≤ C_L * ‖x‖)
    (hN_lip : ∀ x y : E, ‖N_op x - N_op y‖ ≤ L_N * ‖x - y‖)
    (hθ : ∀ m : Fin M, C_P * |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
      (∑ j : Fin M, |Q m j|) * L_N) ≤ θ) {u₀ : E} {X_star : Fin M → E}
    (hStar : IsCollocationDAESolution Q M_op L_op N_op dt u₀ X_star) (K : ℕ) :
    ‖diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ - X_star‖ ≤
      θ ^ K * ‖(fun _ ↦ u₀) - X_star‖ := by
  have hfix : diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X_star = X_star :=
    (diagIMEXSDCSweep_eq_self_iff_isCollocationDAESolution hP u₀ X_star).mpr hStar
  induction K with
  | zero => simp
  | succ K ih =>
    have hsub : diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv (K + 1) u₀ - X_star =
        diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀
          (diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀) -
        diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X_star := by
      rw [diagIMEXSDCIterate_succ, hfix]
    rw [hsub]
    calc ‖diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀
            (diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀) -
          diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X_star‖
        ≤ θ * ‖diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ - X_star‖ :=
          norm_diagIMEXSDCSweep_sub_le M_op hCP hCL hLN hθ0 hP_bound hL_bound hN_lip hθ u₀ _ _
      _ ≤ θ * (θ ^ K * ‖(fun _ ↦ u₀) - X_star‖) := mul_le_mul_of_nonneg_left ih hθ0
      _ = θ ^ (K + 1) * ‖(fun _ ↦ u₀) - X_star‖ := by rw [pow_succ', mul_assoc]

/-- **Convergence of diagonal IMEX SDC** to `X_star` as `K → ∞` whenever `0 ≤ θ < 1`. -/
theorem tendsto_diagIMEXSDCIterate {Q : Matrix (Fin M) (Fin M) ℝ} {qDiag : Fin M → ℝ}
    {M_op L_op : E →ₗ[ℝ] E} {N_op : E → E} {dt C_P C_L L_N θ : ℝ}
    {P_inv : Fin M → (E ≃ₗ[ℝ] E)}
    (hP : ∀ (m : Fin M) (x : E), (P_inv m).symm x = M_op x - (dt * qDiag m) • L_op x)
    (hCP : 0 ≤ C_P) (hCL : 0 ≤ C_L) (hLN : 0 ≤ L_N) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hP_bound : ∀ (m : Fin M) (r : E), ‖P_inv m r‖ ≤ C_P * ‖r‖)
    (hL_bound : ∀ x : E, ‖L_op x‖ ≤ C_L * ‖x‖)
    (hN_lip : ∀ x y : E, ‖N_op x - N_op y‖ ≤ L_N * ‖x - y‖)
    (hθ : ∀ m : Fin M, C_P * |dt| * ((∑ j : Fin M, |Q m j - Matrix.diagonal qDiag m j|) * C_L +
      (∑ j : Fin M, |Q m j|) * L_N) ≤ θ) {u₀ : E} {X_star : Fin M → E}
    (hStar : IsCollocationDAESolution Q M_op L_op N_op dt u₀ X_star) :
    Filter.Tendsto (fun K ↦ diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀)
      Filter.atTop (nhds X_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_diagIMEXSDCIterate_sub_le hP hCP hCL hLN hθ0 hP_bound hL_bound hN_lip hθ hStar) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const ‖(fun _ ↦ u₀) - X_star‖

end ContractionConvergence

/-! ### Zero-Field Examples for Collocation DAE and Diagonal SDC -/

section CollocationWitnesses
variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Constant stages solve the zero-field collocation DAE (`M_op = id`, `L_op = 0`, `N_op = 0`). -/
theorem isCollocationDAESolution_zero_field (Q : Matrix (Fin M) (Fin M) ℝ) (dt : ℝ) (u₀ : E) :
    IsCollocationDAESolution Q LinearMap.id 0 (fun _ ↦ (0 : E)) dt u₀ (fun _ ↦ u₀) :=
  fun _ ↦ by simp

/-- A nonzero constant stage tuple does not solve the zero-field collocation DAE with zero initial
data on `M + 1` nodes. -/
theorem not_isCollocationDAESolution_zero_field_of_ne_zero
    (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (dt : ℝ) {u : E} (hu : u ≠ 0) :
    ¬ IsCollocationDAESolution Q LinearMap.id 0 (fun _ ↦ (0 : E)) dt 0 (fun _ ↦ u) := fun h ↦ by
  have h0 := h 0
  simp only [LinearMap.id_coe, id_eq, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
    sub_zero, map_zero] at h0
  exact hu h0

/-- Constant stages at `u₀` satisfy one zero-field diagonal IMEX SDC sweep
(`M_op = id`, `L_op = 0`, `N_op = 0`). -/
theorem isDiagIMEXSDCSweep_zero_field (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (dt : ℝ)
    (u₀ : E) (X : Fin M → E) :
    IsDiagIMEXSDCSweep Q qDiag LinearMap.id 0 (fun _ ↦ (0 : E)) dt u₀ X (fun _ ↦ u₀) :=
  fun _ ↦ by simp

/-- A nonzero constant next-stage tuple does not satisfy a zero-field diagonal IMEX SDC sweep with
zero initial data on `M + 1` nodes. -/
theorem not_isDiagIMEXSDCSweep_zero_field_of_ne_zero (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (qDiag : Fin (M + 1) → ℝ) (dt : ℝ) (X : Fin (M + 1) → E) {u : E} (hu : u ≠ 0) :
    ¬ IsDiagIMEXSDCSweep Q qDiag LinearMap.id 0 (fun _ ↦ (0 : E)) dt 0 X (fun _ ↦ u) := fun h ↦ by
  have h0 := h 0
  simp only [LinearMap.id_coe, id_eq, LinearMap.zero_apply, smul_zero, sub_zero,
    diagIMEXSDCRHS_apply, map_zero, add_zero, Finset.sum_const_zero] at h0
  exact hu h0

/-- On any `[Nontrivial E]` with `M + 1` quadrature nodes, both `IsCollocationDAESolution` and
`IsDiagIMEXSDCSweep` admit satisfying and non-satisfying stage tuples for the zero field. -/
theorem exists_isCollocationDAESolution_and_not [Nontrivial E]
    (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (qDiag : Fin (M + 1) → ℝ) (dt : ℝ) :
    (∃ X : Fin (M + 1) → E,
        IsCollocationDAESolution Q LinearMap.id 0 (fun _ ↦ (0 : E)) dt 0 X) ∧
      (∃ X : Fin (M + 1) → E,
        ¬ IsCollocationDAESolution Q LinearMap.id 0 (fun _ ↦ (0 : E)) dt 0 X) ∧
      (∃ X X_next : Fin (M + 1) → E,
        IsDiagIMEXSDCSweep Q qDiag LinearMap.id 0 (fun _ ↦ (0 : E)) dt 0 X X_next) ∧
      (∃ X X_next : Fin (M + 1) → E,
        ¬ IsDiagIMEXSDCSweep Q qDiag LinearMap.id 0 (fun _ ↦ (0 : E)) dt 0 X X_next) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact ⟨⟨fun _ ↦ 0, isCollocationDAESolution_zero_field Q dt 0⟩,
    ⟨fun _ ↦ u, not_isCollocationDAESolution_zero_field_of_ne_zero Q dt hu⟩,
    ⟨fun _ ↦ 0, fun _ ↦ 0, isDiagIMEXSDCSweep_zero_field Q qDiag dt 0 (fun _ ↦ 0)⟩,
    ⟨fun _ ↦ 0, fun _ ↦ u, not_isDiagIMEXSDCSweep_zero_field_of_ne_zero Q qDiag dt (fun _ ↦ 0) hu⟩⟩

end CollocationWitnesses

/-! ### MPI Reduce / Broadcast Semantics and Serial–Parallel Equivalence -/

section MPIPrimitives

/-- Additive `MPI_Reduce(..., op = MPI_SUM)` collective across `M` ranks. -/
def mpiReduceSum {M : ℕ} {E : Type*} [AddCommMonoid E] (localVal : Fin M → E) : E :=
  ∑ m : Fin M, localVal m

theorem mpiReduceSum_def {M : ℕ} {E : Type*} [AddCommMonoid E] :
    (mpiReduceSum : (Fin M → E) → E) = fun localVal ↦ ∑ m : Fin M, localVal m := rfl

@[simp, grind =] theorem mpiReduceSum_apply {M : ℕ} {E : Type*} [AddCommMonoid E]
    (localVal : Fin M → E) : mpiReduceSum localVal = ∑ m : Fin M, localVal m := rfl

/-- `MPI_Bcast(nodeVal, root)` collective replicating rank `root`'s state across `M` ranks. -/
def mpiBcast {M : ℕ} {E : Type*} (nodeVal : Fin M → E) (root : Fin M) : Fin M → E :=
  fun _ ↦ nodeVal root

theorem mpiBcast_def {M : ℕ} {E : Type*} (nodeVal : Fin M → E) (root : Fin M) :
    mpiBcast nodeVal root = fun _ ↦ nodeVal root := rfl

@[simp, grind =] theorem mpiBcast_apply {M : ℕ} {E : Type*} (nodeVal : Fin M → E) (root m : Fin M) :
    mpiBcast nodeVal root m = nodeVal root := rfl

/-- Rank-local quadrature contribution `dt • Q i m • (L_op (X m) + N_op (X m))` of rank `m`
reduced toward root rank `i`. -/
def mpiQuadContrib {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Matrix (Fin M) (Fin M) ℝ) (L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ)
    (X : Fin M → E) (i m : Fin M) : E :=
  dt • Q i m • (L_op (X m) + N_op (X m))

theorem mpiQuadContrib_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Matrix (Fin M) (Fin M) ℝ) (L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (X : Fin M → E) :
    mpiQuadContrib Q L_op N_op dt X = fun i m ↦ dt • Q i m • (L_op (X m) + N_op (X m)) := rfl

@[simp, grind =] theorem mpiQuadContrib_apply {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : Matrix (Fin M) (Fin M) ℝ) (L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ)
    (X : Fin M → E) (i m : Fin M) :
    mpiQuadContrib Q L_op N_op dt X i m = dt • Q i m • (L_op (X m) + N_op (X m)) := rfl

end MPIPrimitives

section MPIEquivalence
variable {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Rank-`i` right-hand side assembled by MPI-parallel diagonal IMEX SDC via `mpiReduceSum`. -/
def mpiIMEXSDCRHS (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) (i : Fin M) : E :=
  M_op u₀ + mpiReduceSum (fun m ↦ mpiQuadContrib Q L_op N_op dt X i m) - dt • qDiag i • L_op (X i)

theorem mpiIMEXSDCRHS_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) :
    mpiIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X = fun i ↦
      M_op u₀ + mpiReduceSum (fun m ↦ mpiQuadContrib Q L_op N_op dt X i m) -
        dt • qDiag i • L_op (X i) := rfl

@[simp, grind =] theorem mpiIMEXSDCRHS_apply (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) (i : Fin M) :
    mpiIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X i =
      M_op u₀ + mpiReduceSum (fun m ↦ mpiQuadContrib Q L_op N_op dt X i m) -
        dt • qDiag i • L_op (X i) := rfl

/-- One MPI-parallel diagonal IMEX SDC sweep applying `P_inv m` locally at rank `m`. -/
def mpiIMEXSDCSweep (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E) (X : Fin M → E)
    (m : Fin M) : E :=
  P_inv m (mpiIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m)

theorem mpiIMEXSDCSweep_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E)
    (X : Fin M → E) :
    mpiIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X =
      fun m ↦ P_inv m (mpiIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m) := rfl

@[simp, grind =] theorem mpiIMEXSDCSweep_apply (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E)
    (X : Fin M → E) (m : Fin M) :
    mpiIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ X m =
      P_inv m (mpiIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X m) := rfl

/-- `K`-sweep copy-initialized MPI-parallel diagonal IMEX SDC nodal iterate across `M` ranks. -/
def mpiIMEXSDCIterate (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ) (M_op L_op : E →ₗ[ℝ] E)
    (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ) (u₀ : E) : Fin M → E :=
  (mpiIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀)^[K] (fun _ ↦ u₀)

theorem mpiIMEXSDCIterate_def (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ)
    (u₀ : E) :
    mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ =
      (mpiIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀)^[K] (fun _ ↦ u₀) := rfl

@[simp, grind =] theorem mpiIMEXSDCIterate_zero (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E) :
    mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv 0 u₀ = fun _ ↦ u₀ := rfl

@[simp, grind =] theorem mpiIMEXSDCIterate_succ (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ)
    (u₀ : E) :
    mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv (K + 1) u₀ =
      mpiIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀
        (mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀) :=
  Function.iterate_succ_apply' _ K _

/-- Complete MPI-parallel diagonal IMEX SDC step on `M + 1` ranks ending with `mpiBcast` from
`Fin.last M`. -/
def mpiIMEXSDCStep (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (qDiag : Fin (M + 1) → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E))
    (K : ℕ) (u₀ : E) : Fin (M + 1) → E :=
  mpiBcast (mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀) (Fin.last M)

theorem mpiIMEXSDCStep_def (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) (qDiag : Fin (M + 1) → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E))
    (K : ℕ) (u₀ : E) :
    mpiIMEXSDCStep Q qDiag M_op L_op N_op dt P_inv K u₀ =
      mpiBcast (mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀) (Fin.last M) := rfl

@[simp, grind =] theorem mpiIMEXSDCStep_apply (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (qDiag : Fin (M + 1) → ℝ) (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ)
    (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E)) (K : ℕ) (u₀ : E) (m : Fin (M + 1)) :
    mpiIMEXSDCStep Q qDiag M_op L_op N_op dt P_inv K u₀ m =
      mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ (Fin.last M) := rfl

/-- Exact algebraic equivalence between MPI-reduced and serial diagonal IMEX SDC RHSs. -/
theorem mpiIMEXSDCRHS_eq_diagIMEXSDCRHS (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (u₀ : E) (X : Fin M → E) :
    mpiIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X =
      diagIMEXSDCRHS Q qDiag M_op L_op N_op dt u₀ X := by
  funext i
  simp [mpiIMEXSDCRHS_apply, diagIMEXSDCRHS_apply, mpiReduceSum_apply, mpiQuadContrib_apply,
    Finset.smul_sum]

/-- Exact algebraic equivalence between MPI-parallel and serial diagonal IMEX SDC sweep maps. -/
theorem mpiIMEXSDCSweep_eq_diagIMEXSDCSweep (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (u₀ : E) :
    mpiIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ =
      diagIMEXSDCSweep Q qDiag M_op L_op N_op dt P_inv u₀ := by
  funext X m
  rw [mpiIMEXSDCSweep_apply, diagIMEXSDCSweep_apply, mpiIMEXSDCRHS_eq_diagIMEXSDCRHS]

/-- Exact algebraic equivalence between `K`-sweep MPI-parallel and serial diagonal IMEX SDC. -/
theorem mpiIMEXSDCIterate_eq_diagIMEXSDCIterate (Q : Matrix (Fin M) (Fin M) ℝ) (qDiag : Fin M → ℝ)
    (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ) (P_inv : Fin M → (E ≃ₗ[ℝ] E)) (K : ℕ)
    (u₀ : E) :
    mpiIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ =
      diagIMEXSDCIterate Q qDiag M_op L_op N_op dt P_inv K u₀ := by
  rw [mpiIMEXSDCIterate_def, diagIMEXSDCIterate_def, mpiIMEXSDCSweep_eq_diagIMEXSDCSweep]

/-- **Serial–parallel step equivalence**: after `K` MPI sweeps and `mpiBcast` from `Fin.last M`,
every rank holds the exact same next-step state as serial diagonal IMEX SDC. -/
theorem mpiIMEXSDCStep_apply_eq_diagIMEXSDCStep (Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (qDiag : Fin (M + 1) → ℝ) (M_op L_op : E →ₗ[ℝ] E) (N_op : E → E) (dt : ℝ)
    (P_inv : Fin (M + 1) → (E ≃ₗ[ℝ] E)) (K : ℕ) (u₀ : E) (m : Fin (M + 1)) :
    mpiIMEXSDCStep Q qDiag M_op L_op N_op dt P_inv K u₀ m =
      diagIMEXSDCStep Q qDiag M_op L_op N_op dt P_inv K u₀ := by
  rw [mpiIMEXSDCStep_apply, diagIMEXSDCStep_apply, mpiIMEXSDCIterate_eq_diagIMEXSDCIterate]

end MPIEquivalence

/-! ### Freese–Lunet–Ruprecht Parallel-in-Time (PinT) Performance Model -/

section PerformanceModel

/-- Sequential operator evaluation and linear-solve count for `M` nodes and `K` sweeps (`0` when
`K = 0`, and `1 + M * (K - 1)` when `0 < K`). -/
def sdcSeqEvalSolveCount (M K : ℕ) : ℕ := if K = 0 then 0 else 1 + M * (K - 1)

theorem sdcSeqEvalSolveCount_def (M K : ℕ) :
    sdcSeqEvalSolveCount M K = if K = 0 then 0 else 1 + M * (K - 1) := rfl

@[simp, grind =] theorem sdcSeqEvalSolveCount_zero (M : ℕ) : sdcSeqEvalSolveCount M 0 = 0 := rfl

@[simp, grind =] theorem sdcSeqEvalSolveCount_of_pos {M K : ℕ} (hK : 0 < K) :
    sdcSeqEvalSolveCount M K = 1 + M * (K - 1) := by simp [sdcSeqEvalSolveCount_def, hK.ne']

/-- **Loop-guard evaluation accounting**: `1` copy-initialization evaluation plus post-solve
evaluations guarded by `k + 1 < K` equals `sdcSeqEvalSolveCount M K` for `0 < K`. -/
theorem sdcSeqEvalCount_eq (M : ℕ) {K : ℕ} (hK : 0 < K) :
    1 + ∑ k ∈ Finset.range K, ∑ _m : Fin M, (if k + 1 < K then 1 else 0) =
      sdcSeqEvalSolveCount M K := by
  rw [sdcSeqEvalSolveCount_of_pos hK]
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Finset.sum_range_succ]
  have hlast : ∑ _m : Fin M, (if k₀ + 1 < k₀ + 1 then 1 else 0) = 0 := by simp
  have hinit :
      ∑ k ∈ Finset.range k₀, ∑ _m : Fin M, (if k + 1 < k₀ + 1 then 1 else 0) = M * k₀ := by
    calc ∑ k ∈ Finset.range k₀, ∑ _m : Fin M, (if k + 1 < k₀ + 1 then 1 else 0)
        = ∑ _k ∈ Finset.range k₀, ∑ _m : Fin M, 1 := Finset.sum_congr rfl fun k hk ↦
            Finset.sum_congr rfl fun _ _ ↦ by
              simp [Nat.succ_lt_succ (Finset.mem_range.mp hk)]
      _ = M * k₀ := by simp [mul_comm]
  rw [hlast, add_zero, hinit, Nat.succ_sub_one]

/-- **Loop-guard linear-solve accounting**: node solves guarded by `k + 1 < K ∨ m + 1 = M` sum to
`sdcSeqEvalSolveCount M K` for `0 < M` and `0 < K`. -/
theorem sdcSeqSolveCount_eq {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    ∑ k ∈ Finset.range K, ∑ m : Fin M, (if k + 1 < K ∨ (m : ℕ) + 1 = M then 1 else 0) =
      sdcSeqEvalSolveCount M K := by
  rw [sdcSeqEvalSolveCount_of_pos hK]
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Finset.sum_range_succ]
  have hinit :
      ∑ k ∈ Finset.range k₀, ∑ m : Fin M, (if k + 1 < k₀ + 1 ∨ (m : ℕ) + 1 = M then 1 else 0) =
        M * k₀ := by
    calc ∑ k ∈ Finset.range k₀, ∑ m : Fin M, (if k + 1 < k₀ + 1 ∨ (m : ℕ) + 1 = M then 1 else 0)
        = ∑ _k ∈ Finset.range k₀, ∑ _m : Fin M, 1 := Finset.sum_congr rfl fun k hk ↦
            Finset.sum_congr rfl fun _ _ ↦ by
              simp [Nat.succ_lt_succ (Finset.mem_range.mp hk)]
      _ = M * k₀ := by simp [mul_comm]
  have hlast : ∑ m : Fin M, (if k₀ + 1 < k₀ + 1 ∨ (m : ℕ) + 1 = M then 1 else 0) = 1 := by
    let lastM : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    have hcongr : ∑ m : Fin M, (if k₀ + 1 < k₀ + 1 ∨ (m : ℕ) + 1 = M then 1 else 0) =
        ∑ m : Fin M, (if m = lastM then 1 else 0) :=
      Finset.sum_congr rfl fun m _ ↦ if_ctx_congr
        (by simp only [lt_self_iff_false, false_or, Fin.ext_iff, lastM]; omega)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hcongr]; simp
  rw [hinit, hlast, Nat.succ_sub_one, add_comm]

/-- Serial diagonal IMEX SDC single-step cost `(sdcSeqEvalSolveCount M K) * (cE + cS)`. -/
def sdcSeqCost (M K : ℕ) (cE cS : ℝ) : ℝ := (sdcSeqEvalSolveCount M K : ℝ) * (cE + cS)

theorem sdcSeqCost_def (M K : ℕ) (cE cS : ℝ) :
    sdcSeqCost M K cE cS = (sdcSeqEvalSolveCount M K : ℝ) * (cE + cS) := rfl

@[simp, grind =] theorem sdcSeqCost_zero (M : ℕ) (cE cS : ℝ) : sdcSeqCost M 0 cE cS = 0 := by
  simp [sdcSeqCost_def]

@[simp, grind =] theorem sdcSeqCost_of_pos {M K : ℕ} (hK : 0 < K) (cE cS : ℝ) :
    sdcSeqCost M K cE cS = (1 + (M : ℝ) * ((K : ℝ) - 1)) * (cE + cS) := by
  rw [sdcSeqCost_def, sdcSeqEvalSolveCount_of_pos hK, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub hK, Nat.cast_one]

/-- Ideal communication-free PinT diagonal IMEX SDC single-step cost `K * (cE + cS)`. -/
def sdcPinTCost (K : ℕ) (cE cS : ℝ) : ℝ := (K : ℝ) * (cE + cS)

theorem sdcPinTCost_def (K : ℕ) (cE cS : ℝ) : sdcPinTCost K cE cS = (K : ℝ) * (cE + cS) := rfl

@[simp, grind =] theorem sdcPinTCost_apply (K : ℕ) (cE cS : ℝ) :
    sdcPinTCost K cE cS = (K : ℝ) * (cE + cS) := rfl

/-- Single-step computational cost `S * (cE + cS)` of an `S`-stage IMEX Runge–Kutta method. -/
def rkStepCost (S : ℕ) (cE cS : ℝ) : ℝ := (S : ℝ) * (cE + cS)

theorem rkStepCost_def (S : ℕ) (cE cS : ℝ) : rkStepCost S cE cS = (S : ℝ) * (cE + cS) := rfl

@[simp, grind =] theorem rkStepCost_apply (S : ℕ) (cE cS : ℝ) :
    rkStepCost S cE cS = (S : ℝ) * (cE + cS) := rfl

/-- Ideal PinT diagonal IMEX SDC with `K` sweeps matches the cost of a `K`-stage IMEX-RK step. -/
theorem sdcPinTCost_eq_rkStepCost (K : ℕ) (cE cS : ℝ) :
    sdcPinTCost K cE cS = rkStepCost K cE cS := rfl

/-- Serial diagonal IMEX SDC (`1 ≤ M`) costs at most an `M * K`-stage IMEX-RK step when
`0 ≤ cE + cS`. -/
theorem sdcSeqCost_le_rkStepCost_mul {M : ℕ} (hM : 1 ≤ M) (K : ℕ) {cE cS : ℝ}
    (hc : 0 ≤ cE + cS) : sdcSeqCost M K cE cS ≤ rkStepCost (M * K) cE cS := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [sdcSeqCost_of_pos hK, rkStepCost_apply, Nat.cast_mul]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith

/-- Ideal PinT speedup (`0` at `K = 0`, and `(1 + M * (K - 1)) / K` for `0 < K`). -/
noncomputable def sdcPinTSpeedup (M K : ℕ) : ℝ :=
  if K = 0 then 0 else (1 + (M : ℝ) * ((K : ℝ) - 1)) / (K : ℝ)

theorem sdcPinTSpeedup_def (M K : ℕ) :
    sdcPinTSpeedup M K = if K = 0 then 0 else (1 + (M : ℝ) * ((K : ℝ) - 1)) / (K : ℝ) := rfl

@[simp, grind =] theorem sdcPinTSpeedup_zero (M : ℕ) : sdcPinTSpeedup M 0 = 0 := by
  simp [sdcPinTSpeedup_def]

@[simp, grind =] theorem sdcPinTSpeedup_of_pos {M K : ℕ} (hK : 0 < K) :
    sdcPinTSpeedup M K = (1 + (M : ℝ) * ((K : ℝ) - 1)) / (K : ℝ) := by
  simp [sdcPinTSpeedup_def, hK.ne']

/-- Ideal PinT efficiency `sdcPinTSpeedup M K / M` across `M` ranks (`0` at `M = 0`). -/
noncomputable def sdcPinTEfficiency (M K : ℕ) : ℝ :=
  if M = 0 then 0 else sdcPinTSpeedup M K / (M : ℝ)

theorem sdcPinTEfficiency_def (M K : ℕ) :
    sdcPinTEfficiency M K = if M = 0 then 0 else sdcPinTSpeedup M K / (M : ℝ) := rfl

@[simp, grind =] theorem sdcPinTEfficiency_zero_left (K : ℕ) : sdcPinTEfficiency 0 K = 0 := by
  simp [sdcPinTEfficiency_def]

@[simp, grind =] theorem sdcPinTEfficiency_zero_right (M : ℕ) : sdcPinTEfficiency M 0 = 0 := by
  by_cases hM : M = 0 <;> simp [sdcPinTEfficiency_def, hM]

@[simp, grind =] theorem sdcPinTEfficiency_of_pos {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    sdcPinTEfficiency M K = (1 + (M : ℝ) * ((K : ℝ) - 1)) / ((M : ℝ) * (K : ℝ)) := by
  simp only [sdcPinTEfficiency_def, hM.ne', ↓reduceIte, sdcPinTSpeedup_of_pos hK, div_div,
    mul_comm (K : ℝ) (M : ℝ)]

/-- Ratio of serial to PinT cost equals `sdcPinTSpeedup M K` when `0 < K` and `cE + cS ≠ 0`. -/
theorem sdcSeqCost_div_sdcPinTCost (M : ℕ) {K : ℕ} (hK : 0 < K) {cE cS : ℝ} (hc : cE + cS ≠ 0) :
    sdcSeqCost M K cE cS / sdcPinTCost K cE cS = sdcPinTSpeedup M K := by
  rw [sdcSeqCost_of_pos hK, sdcPinTCost_apply, sdcPinTSpeedup_of_pos hK,
    mul_div_mul_right _ _ hc]

/-- Closed-form efficiency deficit identity: `sdcPinTEfficiency M K = 1 - (M - 1) / (M * K)`. -/
theorem sdcPinTEfficiency_eq_one_sub {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    sdcPinTEfficiency M K = 1 - ((M : ℝ) - 1) / ((M : ℝ) * (K : ℝ)) := by
  rw [sdcPinTEfficiency_of_pos hM hK]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp; ring

/-- For `M = 1` and `0 < K`, ideal PinT speedup equals `1`. -/
theorem sdcPinTSpeedup_one_node {K : ℕ} (hK : 0 < K) : sdcPinTSpeedup 1 K = 1 := by
  rw [sdcPinTSpeedup_of_pos hK]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp; ring

/-- For `M = 1` and `0 < K`, parallel efficiency equals `1` (sharpness of `2 ≤ M`). -/
theorem sdcPinTEfficiency_one_node {K : ℕ} (hK : 0 < K) : sdcPinTEfficiency 1 K = 1 := by
  rw [sdcPinTEfficiency_eq_one_sub zero_lt_one hK]; norm_num

/-- Positivity of ideal PinT speedup for every `M : ℕ` and `0 < K`. -/
theorem sdcPinTSpeedup_pos (M : ℕ) {K : ℕ} (hK : 0 < K) : 0 < sdcPinTSpeedup M K := by
  rw [sdcPinTSpeedup_of_pos hK]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact div_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) M]) (Nat.cast_pos.mpr hK)

/-- Strict sub-linear speedup bound: for `2 ≤ M` and `0 < K`, `sdcPinTSpeedup M K < M`. -/
theorem sdcPinTSpeedup_lt {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K) :
    sdcPinTSpeedup M K < (M : ℝ) := by
  rw [sdcPinTSpeedup_of_pos hK, div_lt_iff₀ (Nat.cast_pos.mpr hK)]
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith

/-- Positivity of ideal PinT efficiency for every `0 < M` and `0 < K`. -/
theorem sdcPinTEfficiency_pos {M K : ℕ} (hM : 0 < M) (hK : 0 < K) :
    0 < sdcPinTEfficiency M K := by
  have heq : sdcPinTEfficiency M K = sdcPinTSpeedup M K / (M : ℝ) := by
    simp [sdcPinTEfficiency_def, hM.ne']
  rw [heq]; exact div_pos (sdcPinTSpeedup_pos M hK) (Nat.cast_pos.mpr hM)

/-- **Strict sub-unity PinT efficiency bound**: for `2 ≤ M` and `0 < K`,
`sdcPinTEfficiency M K < 1`. -/
theorem sdcPinTEfficiency_lt_one {M K : ℕ} (hM : 2 ≤ M) (hK : 0 < K) :
    sdcPinTEfficiency M K < 1 := by
  rw [sdcPinTEfficiency_eq_one_sub (by omega) hK]
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdef : 0 < ((M : ℝ) - 1) / ((M : ℝ) * (K : ℝ)) :=
    div_pos (by linarith) (mul_pos (by linarith) (Nat.cast_pos.mpr hK))
  linarith

/-- **Strict monotonicity of speedup** in sweep count `0 < K₁ < K₂` when `2 ≤ M`. -/
theorem sdcPinTSpeedup_strictMono {M K₁ K₂ : ℕ} (hM : 2 ≤ M) (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    sdcPinTSpeedup M K₁ < sdcPinTSpeedup M K₂ := by
  have hK₂ : 0 < K₂ := hK₁.trans hK
  rw [sdcPinTSpeedup_of_pos hK₁, sdcPinTSpeedup_of_pos hK₂,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hK₁) (Nat.cast_pos.mpr hK₂)]
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hKr : (K₁ : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK
  nlinarith

/-- **Strict monotonicity of efficiency** in sweep count `0 < K₁ < K₂` when `2 ≤ M`. -/
theorem sdcPinTEfficiency_strictMono {M K₁ K₂ : ℕ} (hM : 2 ≤ M) (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    sdcPinTEfficiency M K₁ < sdcPinTEfficiency M K₂ := by
  have hMpos : 0 < M := by omega
  have heq₁ : sdcPinTEfficiency M K₁ = sdcPinTSpeedup M K₁ / (M : ℝ) := by
    simp [sdcPinTEfficiency_def, hMpos.ne']
  have heq₂ : sdcPinTEfficiency M K₂ = sdcPinTSpeedup M K₂ / (M : ℝ) := by
    simp [sdcPinTEfficiency_def, hMpos.ne']
  rw [heq₁, heq₂]
  exact div_lt_div_of_pos_right (sdcPinTSpeedup_strictMono hM hK₁ hK) (Nat.cast_pos.mpr hMpos)

/-- **Asymptotic speedup optimality**: for any `M : ℕ`, `sdcPinTSpeedup M K → M` as `K → ∞`. -/
theorem tendsto_sdcPinTSpeedup (M : ℕ) :
    Filter.Tendsto (fun K : ℕ ↦ sdcPinTSpeedup M K) Filter.atTop (nhds (M : ℝ)) := by
  have hlim : Filter.Tendsto (fun K : ℕ ↦ (M : ℝ) - ((M : ℝ) - 1) / (K : ℝ)) Filter.atTop
      (nhds (M : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ((M : ℝ) - 1))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hKpos : 0 < K := Nat.pos_of_ne_zero (by omega)
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  rw [sdcPinTSpeedup_of_pos hKpos]; field_simp; ring

/-- **Asymptotic efficiency optimality**: for `0 < M`, `sdcPinTEfficiency M K → 1` as `K → ∞`. -/
theorem tendsto_sdcPinTEfficiency {M : ℕ} (hM : 0 < M) :
    Filter.Tendsto (fun K : ℕ ↦ sdcPinTEfficiency M K) Filter.atTop (nhds (1 : ℝ)) := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hlim : Filter.Tendsto (fun K : ℕ ↦ sdcPinTSpeedup M K / (M : ℝ)) Filter.atTop
      (nhds ((M : ℝ) / (M : ℝ))) := (tendsto_sdcPinTSpeedup M).div_const (M : ℝ)
  rw [div_self hMr] at hlim
  exact hlim.congr fun K ↦ by simp [sdcPinTEfficiency_def, hM.ne']

/-- Concrete witness (`SDC44`): with `M = 4` and `K = 4`, ideal PinT speedup is `13 / 4 = 3.25`. -/
theorem sdcPinTSpeedup_four_four : sdcPinTSpeedup 4 4 = 13 / 4 := by
  rw [sdcPinTSpeedup_of_pos (by omega)]; norm_num

/-- Concrete witness (`SDC44`): with `M = 4` and `K = 4`, ideal PinT efficiency is `13 / 16`. -/
theorem sdcPinTEfficiency_four_four : sdcPinTEfficiency 4 4 = 13 / 16 := by
  rw [sdcPinTEfficiency_of_pos (by omega) (by omega)]; norm_num

/-- Concrete witness (`SDC23`): with `M = 2` and `K = 3`, ideal PinT speedup is `5 / 3`. -/
theorem sdcPinTSpeedup_two_three : sdcPinTSpeedup 2 3 = 5 / 3 := by
  rw [sdcPinTSpeedup_of_pos (by omega)]; norm_num

/-- Concrete witness (`SDC23`): with `M = 2` and `K = 3`, ideal PinT efficiency is `5 / 6`. -/
theorem sdcPinTEfficiency_two_three : sdcPinTEfficiency 2 3 = 5 / 6 := by
  rw [sdcPinTEfficiency_of_pos (by omega) (by omega)]; norm_num

end PerformanceModel

end SpectralDeferredCorrection
