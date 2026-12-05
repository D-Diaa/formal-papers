module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix Differential Riccati Equations and Coupled LQ Mean-Field ODE Systems

Finite-horizon terminal-value matrix differential Riccati equations, forward and backward affine
linear vector ODEs, and coupled forward-backward linear-quadratic (LQ) mean-field ODE systems on
canonical `Matrix n n ℝ` and `n → ℝ` carriers (`[Fintype n]`, with `Matrix n n ℝ` carrying
`Matrix.Norms.Frobenius`).

## Main declarations

* `PaperLib.ProbabilityTheory.IsTerminalMatrixRiccatiSolOn`,
  `PaperLib.ProbabilityTheory.isTerminalMatrixRiccatiSolOn_def`,
  `PaperLib.ProbabilityTheory.isTerminalMatrixRiccatiSolOn_iff`,
  `PaperLib.ProbabilityTheory.IsTerminalMatrixRiccatiSolOn.continuousOn`,
  `PaperLib.ProbabilityTheory.IsTerminalMatrixRiccatiSolOn.hasDerivWithinAt_apply`,
  `PaperLib.ProbabilityTheory.eqOn_Icc_of_isTerminalMatrixRiccatiSolOn`,
  `PaperLib.ProbabilityTheory.isSymm_of_isTerminalMatrixRiccatiSolOn`,
  `PaperLib.ProbabilityTheory.posSemidef_of_isTerminalMatrixRiccatiSolOn`,
  `PaperLib.ProbabilityTheory.exists_posSemidef_terminalMatrixRiccati_Icc`,
  `PaperLib.ProbabilityTheory.exists_uniform_bound_terminalMatrixRiccati`.
* `PaperLib.ProbabilityTheory.IsBackwardAffineODESolOn`,
  `PaperLib.ProbabilityTheory.isBackwardAffineODESolOn_def`,
  `PaperLib.ProbabilityTheory.isBackwardAffineODESolOn_iff`,
  `PaperLib.ProbabilityTheory.IsBackwardAffineODESolOn.continuousOn`,
  `PaperLib.ProbabilityTheory.exists_isBackwardAffineODESolOn`,
  `PaperLib.ProbabilityTheory.eqOn_Icc_of_isBackwardAffineODESolOn`.
* `PaperLib.ProbabilityTheory.IsForwardAffineODESolOn`,
  `PaperLib.ProbabilityTheory.isForwardAffineODESolOn_def`,
  `PaperLib.ProbabilityTheory.isForwardAffineODESolOn_iff`,
  `PaperLib.ProbabilityTheory.IsForwardAffineODESolOn.continuousOn`,
  `PaperLib.ProbabilityTheory.exists_isForwardAffineODESolOn`,
  `PaperLib.ProbabilityTheory.eqOn_Icc_of_isForwardAffineODESolOn`.
* `PaperLib.ProbabilityTheory.IsCoupledLQMeanFieldODESolOn`,
  `PaperLib.ProbabilityTheory.isCoupledLQMeanFieldODESolOn_def`,
  `PaperLib.ProbabilityTheory.isCoupledLQMeanFieldODESolOn_iff`,
  `PaperLib.ProbabilityTheory.exists_unique_coupledLQMeanFieldODE_short_horizon`,
  `PaperLib.ProbabilityTheory.exists_unique_coupledLQMeanFieldODE_global`.
* `PaperLib.ProbabilityTheory.exists_ne_coupledLQMeanFieldODE_fin2_pi_div_two`,
  `PaperLib.ProbabilityTheory.not_exists_terminalMatrixRiccatiSolOn_fin2_neg`.
-/

public section
noncomputable section

open Filter Set Topology WithLp
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Private analytic and algebraic bridges -/

private def clampIcc (a b s : ℝ) : ℝ := max a (min s b)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampIcc_eq {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private lemma monotoneOn_of_hasDerivWithinAt_nonneg {s : Set ℝ} (hs : Convex ℝ s)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t)
    (hg' : ∀ t ∈ interior s, 0 ≤ g' t) : MonotoneOn g s :=
  monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ ((hg t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht ↦ by
      rw [(((hg t (interior_subset ht)).mono interior_subset).hasDerivAt
        (isOpen_interior.mem_nhds ht)).deriv]
      exact hg' t ht

private lemma exp_neg_mul_le_of_hasDerivWithinAt_le {T : ℝ} (c B : ℝ) (hT : 0 ≤ T)
    (hc : 0 ≤ c) (hB : 0 ≤ B) {f f' : ℝ → ℝ}
    (hf : ∀ u ∈ Icc 0 T, HasDerivWithinAt f (f' u) (Icc 0 T) u)
    (hle : ∀ u ∈ Icc 0 T, f' u ≤ c * f u + B) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Real.exp (-c * u) * f u ≤ f 0 + B * u := by
  let g : ℝ → ℝ := fun s ↦ B * s - Real.exp (-c * s) * f s
  have hg_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt g
      (B - Real.exp (-c * s) * (f' s - c * f s)) (Icc 0 T) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-c * r))
        (Real.exp (-c * s) * (-c)) (Icc 0 T) s := by
      simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (-c)).exp).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun r ↦ B * r) B (Icc 0 T) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul B).hasDerivWithinAt
    exact (hlin.sub (hexp.mul (hf s hs))).congr_deriv (by ring)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hg_deriv fun s hs ↦ by
    have hs' : s ∈ Icc 0 T := interior_subset hs
    have hexp_le : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs'.1])
    have hdiff : f' s - c * f s ≤ B := by linarith [hle s hs']
    have hmul : Real.exp (-c * s) * (f' s - c * f s) ≤ B := by
      by_cases hpos : 0 ≤ f' s - c * f s
      · exact (mul_le_mul_of_nonneg_right hexp_le hpos).trans (by linarith)
      · push Not at hpos
        exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hpos.le).trans hB
    linarith
  have h0u := hmono ⟨le_rfl, hT⟩ hu hu.1
  dsimp only [g] at h0u; simp only [mul_zero, Real.exp_zero, one_mul, zero_sub] at h0u; linarith

private lemma sub_mem_Icc_zero {T u : ℝ} (hu : u ∈ Icc 0 T) : T - u ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩

private lemma mapsTo_sub_Icc_zero (T : ℝ) : MapsTo (fun u ↦ T - u) (Icc 0 T) (Icc 0 T) :=
  fun _ hu ↦ sub_mem_Icc_zero hu

private lemma hasDerivWithinAt_sub_const_left (T : ℝ) (s : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun r ↦ T - r) (-1) s u :=
  (((hasDerivAt_id' u).const_sub T).congr_deriv (by ring)).hasDerivWithinAt

private def matrixEvalCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j

private lemma hasDerivWithinAt_matrix_apply {m n : Type*} [Finite m] [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (i : m) (j : n) :
    HasDerivWithinAt (fun u ↦ M u i j) (M' i j) s t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  exact (matrixEvalCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hM

private lemma hasDerivWithinAt_vec_iff {n : Type*} [Finite n]
    {v : ℝ → n → ℝ} {v' : n → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔ ∀ i, HasDerivWithinAt (fun u ↦ v u i) (v' i) s t := by
  let _ := Fintype.ofFinite n
  refine ⟨fun h i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
        t h, fun h ↦ ?_⟩
  classical
  let e (i : n) : n → ℝ := Pi.single i (1 : ℝ)
  have hdecomp (w : n → ℝ) : w = ∑ i, w i • e i := by ext i₀; simp [e, Pi.single_apply]
  have hsum : HasDerivWithinAt (fun u ↦ ∑ i, v u i • e i) (∑ i, v' i • e i) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (h i).smul_const (e i)
  simpa only [← hdecomp] using hsum

private lemma hasDerivWithinAt_mulVec {m n : Type*} [Finite m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {v : ℝ → n → ℝ} {v' : n → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun u ↦ M u *ᵥ v u) (M' *ᵥ v t + M t *ᵥ v') s t := by
  rw [hasDerivWithinAt_vec_iff] at hv ⊢; intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_matrix_apply hM i j).mul (hv j)

private lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) : ‖toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hrow (i : m) : ‖(M *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ ^ 2) * ‖toLp 2 v‖ ^ 2 := by
    rw [show (M *ᵥ v) i = ⟪toLp 2 (M i), toLp 2 v⟫_ℝ by
      simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]]
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (toLp 2 (M i)) (toLp 2 v)) 2
  calc ∑ i : m, ‖(M *ᵥ v) i‖ ^ 2
      ≤ ∑ i : m, (∑ j : n, ‖M i j‖ ^ 2) * ‖toLp 2 v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ j : n, ‖M i j‖ ^ (2 : ℝ)) * ‖toLp 2 v‖ ^ 2 := by simp [← Finset.sum_mul]
    _ = (‖M‖ * ‖toLp 2 v‖) ^ 2 := by
        rw [mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]

private lemma pi_norm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) : ‖A *ᵥ v‖ ≤ Fintype.card n * ‖A‖ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (norm_sum_le_of_le _ fun _ _ ↦ norm_mul_le _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul (Matrix.norm_apply_le_frobenius_norm A i j)
        (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)).trans_eq (by simp [mul_assoc])

private def mulVecCLM {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (m → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ LinearMap.mkContinuous (Matrix.mulVecLin A)
        (Fintype.card n * ‖A‖) (pi_norm_mulVec_le A)
      map_add' := fun A B ↦ ContinuousLinearMap.ext fun v ↦ Matrix.add_mulVec A B v
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun v ↦ Matrix.smul_mulVec r A v }
    (Fintype.card n)
    fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) (pi_norm_mulVec_le A)

@[simp] private lemma mulVecCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) : mulVecCLM A v = A *ᵥ v := rfl

private lemma continuousOn_mulVec {m n : Type*} [Finite m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {v : ℝ → n → ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) : ContinuousOn (fun u ↦ M u *ᵥ v u) s := by
  let _ := Fintype.ofFinite m; exact (mulVecCLM.continuous.comp_continuousOn hM).clm_apply hv

private abbrev EucOp (n : Type*) := EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n

private def matToEucCLM {n : Type*} [Fintype n] : Matrix n n ℝ →L[ℝ] EucOp n := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
      map_add' := map_add (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ))
      map_smul' := map_smul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) }
    1 fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      have hx : Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x = toLp 2 (A *ᵥ x.ofLp) := by ext; rfl
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, hx, toLp_ofLp] using
        norm_toLp_mulVec_le A x.ofLp

private def eucToMatCLM {n : Type*} [Fintype n] : EucOp n →L[ℝ] Matrix n n ℝ := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun T ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm T
      map_add' := map_add (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm
      map_smul' := map_smul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm }
    (Fintype.card n) fun T ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      set B := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm T
      have hentry (i j : n) : ‖B i j‖ ≤ ‖T‖ := by
        let ej : EuclideanSpace ℝ n := toLp 2 (Pi.single j (1 : ℝ))
        have hBej : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) B ej).ofLp i = (T ej).ofLp i :=
          congr_fun (congrArg ofLp (congrArg (· ej)
            ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).apply_symm_apply T))) i
        rw [Matrix.ofLp_toEuclideanCLM] at hBej
        have hcoord : B i j = (T ej).ofLp i := by
          simpa only [ej, ofLp_toLp, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hBej
        have hej : ‖ej‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
          rw [EuclideanSpace.norm_sq_eq]; simp [ej, Pi.single_apply]
        rw [hcoord]
        exact (PiLp.norm_apply_le (T ej) i).trans <| (T.le_opNorm ej).trans <|
          (mul_le_mul_of_nonneg_left hej (norm_nonneg T)).trans_eq (mul_one _)
      have hsum : ∑ i : n, ∑ j : n, ‖B i j‖ ^ (2 : ℝ) ≤ (Fintype.card n * ‖T‖) ^ 2 := by
        calc ∑ i : n, ∑ j : n, ‖B i j‖ ^ (2 : ℝ)
            = ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2 := by simp
          _ ≤ ∑ _ : n, ∑ _ : n, ‖T‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
          _ = (↑(Fintype.card n) * ‖T‖) ^ 2 := by simp; ring
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

@[simp] private lemma eucToMatCLM_matToEucCLM {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    eucToMatCLM (matToEucCLM A) = A := by
  classical exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).symm_apply_apply A

@[simp] private lemma matToEucCLM_eucToMatCLM {n : Type*} [Fintype n] (T : EucOp n) :
    matToEucCLM (eucToMatCLM T) = T := by
  classical exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).apply_symm_apply T

private lemma matToEucCLM_injective {n : Type*} [Fintype n] :
    Function.Injective (matToEucCLM (n := n)) :=
  Function.LeftInverse.injective eucToMatCLM_matToEucCLM

private lemma matToEucCLM_add {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matToEucCLM (A + B) = matToEucCLM A + matToEucCLM B := by
  classical exact map_add (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A B

private lemma matToEucCLM_sub {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matToEucCLM (A - B) = matToEucCLM A - matToEucCLM B := by
  classical exact map_sub (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A B

private lemma matToEucCLM_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matToEucCLM (A * B) = matToEucCLM A ∘L matToEucCLM B := by
  classical exact map_mul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A B

private lemma matToEucCLM_transpose {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    matToEucCLM Aᵀ = (matToEucCLM A).adjoint := by
  classical exact map_star (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A

private lemma isSelfAdjoint_matToEucCLM_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsSelfAdjoint (matToEucCLM A) ↔ A.IsSymm := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← matToEucCLM_transpose, matToEucCLM_injective.eq_iff,
    Matrix.IsSymm]

private lemma nonneg_matToEucCLM_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    0 ≤ matToEucCLM A ↔ A.PosSemidef := by
  classical
  have hEq : matToEucCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by ext x; rfl
  rw [hEq, ContinuousLinearMap.nonneg_iff_isPositive,
    LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]

private lemma continuousOn_op_rev {n : Type*} [Fintype n] {A S : ℝ → Matrix n n ℝ} {T : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T)) :
    ContinuousOn (fun u ↦ matToEucCLM (A (T - u))ᵀ) (Icc 0 T) ∧
      ContinuousOn (fun u ↦ matToEucCLM (S (T - u))) (Icc 0 T) :=
  ⟨matToEucCLM.continuous.comp_continuousOn (continuous_id.matrix_transpose.comp_continuousOn
      (hA.comp (continuous_const.sub continuous_id).continuousOn (mapsTo_sub_Icc_zero T))),
    matToEucCLM.continuous.comp_continuousOn
      (hS.comp (continuous_const.sub continuous_id).continuousOn (mapsTo_sub_Icc_zero T))⟩

/-! ### 1. Terminal-value matrix differential Riccati equation -/

/-- `IsTerminalMatrixRiccatiSolOn A S G Sf T η` states that `η : ℝ → Matrix n n ℝ` solves the
terminal-value matrix differential Riccati equation
`η'(t) = η(t) S(t) η(t) - A(t)ᵀ η(t) - η(t) A(t) - 2 G(t)` on `[0, T]` with `η(T) = 2 Sf`. -/
def IsTerminalMatrixRiccatiSolOn {n : Type*} [Fintype n]
    (A S G : ℝ → Matrix n n ℝ) (Sf : Matrix n n ℝ) (T : ℝ) (η : ℝ → Matrix n n ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt η
    (η t * S t * η t - (A t)ᵀ * η t - η t * A t - (2 : ℝ) • G t) (Set.Icc 0 T) t) ∧
  η T = (2 : ℝ) • Sf

/-- Definitional equation for `PaperLib.ProbabilityTheory.IsTerminalMatrixRiccatiSolOn`. -/
theorem isTerminalMatrixRiccatiSolOn_def {n : Type*} [Fintype n]
    (A S G : ℝ → Matrix n n ℝ) (Sf : Matrix n n ℝ) (T : ℝ) (η : ℝ → Matrix n n ℝ) :
    IsTerminalMatrixRiccatiSolOn A S G Sf T η =
      ((∀ t ∈ Set.Icc 0 T, HasDerivWithinAt η
        (η t * S t * η t - (A t)ᵀ * η t - η t * A t - (2 : ℝ) • G t) (Set.Icc 0 T) t) ∧
      η T = (2 : ℝ) • Sf) := by rfl

@[grind =]
theorem isTerminalMatrixRiccatiSolOn_iff {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η : ℝ → Matrix n n ℝ} :
    IsTerminalMatrixRiccatiSolOn A S G Sf T η ↔
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt η
        (η t * S t * η t - (A t)ᵀ * η t - η t * A t - (2 : ℝ) • G t) (Set.Icc 0 T) t) ∧
      η T = (2 : ℝ) • Sf := Iff.rfl

/-- Every solution of `IsTerminalMatrixRiccatiSolOn` on `[0, T]` is continuous on `[0, T]`. -/
theorem IsTerminalMatrixRiccatiSolOn.continuousOn {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η : ℝ → Matrix n n ℝ}
    (hη : IsTerminalMatrixRiccatiSolOn A S G Sf T η) : ContinuousOn η (Set.Icc 0 T) :=
  fun t ht ↦ (hη.1 t ht).continuousWithinAt

/-- Entrywise `ℝ`-valued derivative of a terminal matrix Riccati solution on `[0, T]`. -/
theorem IsTerminalMatrixRiccatiSolOn.hasDerivWithinAt_apply {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η : ℝ → Matrix n n ℝ}
    (hη : IsTerminalMatrixRiccatiSolOn A S G Sf T η) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i j : n) :
    HasDerivWithinAt (fun s ↦ η s i j)
      ((η t * S t * η t - (A t)ᵀ * η t - η t * A t - (2 : ℝ) • G t) i j) (Set.Icc 0 T) t :=
  hasDerivWithinAt_matrix_apply (hη.1 t ht) i j

private lemma IsTerminalMatrixRiccatiSolOn.congr {n : Type*} [Fintype n]
    {A₁ S₁ G₁ A₂ S₂ G₂ : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    {η₁ η₂ : ℝ → Matrix n n ℝ} (hη : IsTerminalMatrixRiccatiSolOn A₁ S₁ G₁ Sf T η₁)
    (hA : EqOn A₁ A₂ (Icc 0 T)) (hS : EqOn S₁ S₂ (Icc 0 T))
    (hG : EqOn G₁ G₂ (Icc 0 T)) (hEq : EqOn η₁ η₂ (Icc 0 T)) :
    IsTerminalMatrixRiccatiSolOn A₂ S₂ G₂ Sf T η₂ :=
  ⟨fun t ht ↦ ((hη.1 t ht).congr hEq.symm (hEq ht).symm).congr_deriv <| by
      rw [hA ht, hS ht, hG ht, hEq ht], (hEq ⟨hT, le_rfl⟩).symm.trans hη.2⟩

private lemma isOperatorRiccatiSolOn_of_terminal {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η : ℝ → Matrix n n ℝ}
    (hη : IsTerminalMatrixRiccatiSolOn A S G Sf T η) :
    ODE.IsOperatorRiccatiSolOn
      (fun u ↦ matToEucCLM (A (T - u))ᵀ) (fun u ↦ matToEucCLM ((2 : ℝ) • G (T - u)))
      (fun u ↦ matToEucCLM (S (T - u))) (fun u ↦ matToEucCLM (η (T - u))) (Icc 0 T) ∧
    matToEucCLM (η (T - 0)) = matToEucCLM ((2 : ℝ) • Sf) := by
  refine ⟨fun u hu ↦ ?_, by simp [hη.2]⟩
  have hcomp := (hη.1 (T - u) (sub_mem_Icc_zero hu)).scomp u
    (hasDerivWithinAt_sub_const_left T (Icc 0 T) u) (mapsTo_sub_Icc_zero T)
  refine (matToEucCLM.hasFDerivAt.comp_hasDerivWithinAt u hcomp).congr_deriv ?_
  change matToEucCLM ((-1 : ℝ) • (η (T - u) * S (T - u) * η (T - u) -
    (A (T - u))ᵀ * η (T - u) - η (T - u) * A (T - u) - (2 : ℝ) • G (T - u))) = _
  have halg : (-1 : ℝ) • (η (T - u) * S (T - u) * η (T - u) -
        (A (T - u))ᵀ * η (T - u) - η (T - u) * A (T - u) - (2 : ℝ) • G (T - u)) =
      (2 : ℝ) • G (T - u) + (A (T - u))ᵀ * η (T - u) + η (T - u) * A (T - u) -
        η (T - u) * (S (T - u) * η (T - u)) := by ext i j; simp [Matrix.mul_assoc]; ring
  dsimp only
  rw [halg, matToEucCLM_sub, matToEucCLM_add, matToEucCLM_add, matToEucCLM_mul,
    matToEucCLM_mul, matToEucCLM_mul, matToEucCLM_mul, matToEucCLM_transpose (A (T - u)),
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc]

/-- Uniqueness on `[0, T]` for solutions of the terminal-value matrix differential Riccati
equation. -/
theorem eqOn_Icc_of_isTerminalMatrixRiccatiSolOn {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η₁ η₂ : ℝ → Matrix n n ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hη₁ : IsTerminalMatrixRiccatiSolOn A S G Sf T η₁)
    (hη₂ : IsTerminalMatrixRiccatiSolOn A S G Sf T η₂) : Set.EqOn η₁ η₂ (Set.Icc 0 T) := by
  intro t ht
  obtain ⟨hA_op, hS_op⟩ := continuousOn_op_rev hA hS
  obtain ⟨hY₁, h0₁⟩ := isOperatorRiccatiSolOn_of_terminal hη₁
  obtain ⟨hY₂, h0₂⟩ := isOperatorRiccatiSolOn_of_terminal hη₂
  have hEq : matToEucCLM (η₁ (T - (T - t))) = matToEucCLM (η₂ (T - (T - t))) :=
    ODE.eqOn_Icc_of_isOperatorRiccatiSolOn hA_op hS_op hY₁ hY₂ (h0₁.trans h0₂.symm)
      (sub_mem_Icc_zero ht)
  rw [sub_sub_cancel] at hEq; exact matToEucCLM_injective hEq

/-- If `S(t)`, `G(t)`, and `Sf` are symmetric, every solution of `IsTerminalMatrixRiccatiSolOn`
remains symmetric throughout `[0, T]`. -/
theorem isSymm_of_isTerminalMatrixRiccatiSolOn {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η : ℝ → Matrix n n ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hS_symm : ∀ t ∈ Set.Icc 0 T, (S t).IsSymm) (hG_symm : ∀ t ∈ Set.Icc 0 T, (G t).IsSymm)
    (hSf_symm : Sf.IsSymm) (hη : IsTerminalMatrixRiccatiSolOn A S G Sf T η) :
    ∀ t ∈ Set.Icc 0 T, (η t).IsSymm := by
  intro t ht
  obtain ⟨hA_op, hS_op⟩ := continuousOn_op_rev hA hS
  obtain ⟨hY, h0⟩ := isOperatorRiccatiSolOn_of_terminal hη
  have hsa : IsSelfAdjoint (matToEucCLM (η (T - (T - t)))) :=
    ODE.isSelfAdjoint_of_isOperatorRiccatiSolOn hA_op hS_op
      (fun u hu ↦ isSelfAdjoint_matToEucCLM_iff.mpr ((hG_symm _ (sub_mem_Icc_zero hu)).smul 2))
      (fun u hu ↦ isSelfAdjoint_matToEucCLM_iff.mpr (hS_symm _ (sub_mem_Icc_zero hu)))
      hY (h0 ▸ isSelfAdjoint_matToEucCLM_iff.mpr (hSf_symm.smul 2)) (T - t) (sub_mem_Icc_zero ht)
  rw [sub_sub_cancel] at hsa; exact isSelfAdjoint_matToEucCLM_iff.mp hsa

/-- If `S(t)`, `G(t)`, and `Sf` are positive semidefinite, every solution of
`IsTerminalMatrixRiccatiSolOn` remains positive semidefinite throughout `[0, T]`. -/
theorem posSemidef_of_isTerminalMatrixRiccatiSolOn {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} {η : ℝ → Matrix n n ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hS_psd : ∀ t ∈ Set.Icc 0 T, (S t).PosSemidef) (hG_psd : ∀ t ∈ Set.Icc 0 T, (G t).PosSemidef)
    (hSf_psd : Sf.PosSemidef) (hη : IsTerminalMatrixRiccatiSolOn A S G Sf T η) :
    ∀ t ∈ Set.Icc 0 T, (η t).PosSemidef := by
  intro t ht
  obtain ⟨hA_op, hS_op⟩ := continuousOn_op_rev hA hS
  obtain ⟨hY, h0⟩ := isOperatorRiccatiSolOn_of_terminal hη
  have hnn : 0 ≤ matToEucCLM (η (T - (T - t))) :=
    ODE.nonneg_of_isOperatorRiccatiSolOn hA_op hS_op
      (fun u hu ↦ nonneg_matToEucCLM_iff.mpr ((hG_psd _ (sub_mem_Icc_zero hu)).smul (by norm_num)))
      (fun u hu ↦ nonneg_matToEucCLM_iff.mpr (hS_psd _ (sub_mem_Icc_zero hu)))
      hY (h0 ▸ nonneg_matToEucCLM_iff.mpr (hSf_psd.smul (by norm_num : (0 : ℝ) ≤ 2)))
      (T - t) (sub_mem_Icc_zero ht)
  rw [sub_sub_cancel] at hnn; exact nonneg_matToEucCLM_iff.mp hnn

/-- Global finite-horizon existence of a positive semidefinite (hence symmetric) solution to the
terminal-value matrix differential Riccati equation on `[0, T]`. -/
theorem exists_posSemidef_terminalMatrixRiccati_Icc {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hG : ContinuousOn G (Set.Icc 0 T))
    (hS_psd : ∀ t ∈ Set.Icc 0 T, (S t).PosSemidef) (hG_psd : ∀ t ∈ Set.Icc 0 T, (G t).PosSemidef)
    (hSf_psd : Sf.PosSemidef) :
    ∃ η : ℝ → Matrix n n ℝ, IsTerminalMatrixRiccatiSolOn A S G Sf T η ∧
      (∀ t ∈ Set.Icc 0 T, (η t).PosSemidef) ∧ (∀ t ∈ Set.Icc 0 T, (η t).IsSymm) := by
  let φ : ℝ → ℝ := fun u ↦ T - clampIcc 0 T u
  have hφ_cont : Continuous φ := continuous_const.sub (continuous_clampIcc 0 T)
  have hφ_mem (u : ℝ) : φ u ∈ Icc 0 T := sub_mem_Icc_zero (clampIcc_mem hT u)
  let A_op : ℝ → EucOp n := fun u ↦ matToEucCLM (A (φ u))ᵀ
  let R_op : ℝ → EucOp n := fun u ↦ matToEucCLM ((2 : ℝ) • G (φ u))
  let S_op : ℝ → EucOp n := fun u ↦ matToEucCLM (S (φ u))
  obtain ⟨Y, hY0, hY_sol, hY_nn⟩ := ODE.exists_nonneg_operatorRiccati_Ici (t₀ := 0)
    (A := A_op) (R := R_op) (S := S_op) (K₀ := matToEucCLM ((2 : ℝ) • Sf))
    (matToEucCLM.continuous.comp
      (continuous_id.matrix_transpose.comp (hA.comp_continuous hφ_cont hφ_mem))).continuousOn
    (matToEucCLM.continuous.comp
      ((continuous_const (y := (2 : ℝ))).smul (hG.comp_continuous hφ_cont hφ_mem))).continuousOn
    (matToEucCLM.continuous.comp (hS.comp_continuous hφ_cont hφ_mem)).continuousOn
    (fun u _ ↦ nonneg_matToEucCLM_iff.mpr ((hG_psd _ (hφ_mem u)).smul (by norm_num)))
    (fun u _ ↦ nonneg_matToEucCLM_iff.mpr (hS_psd _ (hφ_mem u)))
    (nonneg_matToEucCLM_iff.mpr (hSf_psd.smul (by norm_num : (0 : ℝ) ≤ 2)))
  let η : ℝ → Matrix n n ℝ := fun t ↦ eucToMatCLM (Y (T - t))
  have hη_psd : ∀ t ∈ Icc 0 T, (η t).PosSemidef := fun t ht ↦ by
    rw [← nonneg_matToEucCLM_iff, matToEucCLM_eucToMatCLM]
    exact hY_nn (T - t) (sub_mem_Icc_zero ht).1
  refine ⟨η, ⟨fun t ht ↦ ?_, by simp [η, hY0]⟩, hη_psd,
    fun t ht ↦ (hη_psd t ht).isHermitian.isSymm⟩
  have hTu : T - t ∈ Icc 0 T := sub_mem_Icc_zero ht
  have hcomp := ((hY_sol (T - t) hTu.1).mono Icc_subset_Ici_self).scomp t
    (hasDerivWithinAt_sub_const_left T (Icc 0 T) t) (mapsTo_sub_Icc_zero T)
  refine (eucToMatCLM.hasFDerivAt.comp_hasDerivWithinAt t hcomp).congr_deriv ?_
  change eucToMatCLM ((-1 : ℝ) • (R_op (T - t) + A_op (T - t) ∘L Y (T - t) +
    Y (T - t) ∘L (A_op (T - t)).adjoint - Y (T - t) ∘L S_op (T - t) ∘L Y (T - t))) = _
  have hφt : φ (T - t) = t := by simp only [φ, clampIcc_eq hTu, sub_sub_cancel]
  apply matToEucCLM_injective
  rw [matToEucCLM_eucToMatCLM, matToEucCLM_sub, matToEucCLM_sub, matToEucCLM_sub,
    matToEucCLM_mul, matToEucCLM_mul, matToEucCLM_mul, matToEucCLM_mul]
  simp only [A_op, R_op, S_op, hφt, η, matToEucCLM_eucToMatCLM, matToEucCLM_transpose,
    ContinuousLinearMap.adjoint_adjoint]
  ext x; simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply, neg_one_smul]
  abel_nf

private lemma frobenius_norm_le_trace_of_posSemidef {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) : ‖P‖ ≤ P.trace := by
  classical
  have hsymm (i j : n) : P j i = P i j := by simpa using congr_fun (congr_fun hP.isHermitian i) j
  have hentry (i j : n) : (P i j) ^ 2 ≤ P i i * P j j := by
    have hquad (r : ℝ) : 0 ≤ r ^ 2 * P i i + 2 * r * P i j + P j j := by
      let x : n → ℝ := fun k ↦ (if k = i then r else 0) + (if k = j then 1 else 0)
      have hnn := hP.dotProduct_mulVec_nonneg x
      have hexp : star x ⬝ᵥ (P *ᵥ x) = r ^ 2 * P i i + 2 * r * P i j + P j j := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, x]
        have hinner (k : n) : ∑ l : n, P k l *
            ((if l = i then r else 0) + (if l = j then 1 else 0)) = P k i * r + P k j := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one]; simp
        simp_rw [hinner, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul]
        simp [hsymm i j]; ring
      linarith
    by_cases hPii : P i i = 0
    · by_cases hPij : P i j = 0
      · simp [hPij, hPii]
      · have hcontra := hquad (-(P j j + 1) / (2 * P i j))
        rw [hPii, mul_zero, zero_add] at hcontra
        have : 2 * (-(P j j + 1) / (2 * P i j)) * P i j = -(P j j + 1) := by field_simp
        linarith
    · have hpos : 0 < P i i := lt_of_le_of_ne hP.diag_nonneg (Ne.symm hPii)
      have hmul := mul_nonneg hpos.le (hquad (-P i j / P i i))
      have : P i i * ((-P i j / P i i) ^ 2 * P i i + 2 * (-P i j / P i i) * P i j + P j j) =
          P i i * P j j - (P i j) ^ 2 := by field_simp; ring
      linarith
  have hsum : ∑ i, ∑ j, ‖P i j‖ ^ (2 : ℝ) ≤ (P.trace) ^ 2 :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Real.norm_eq_abs, sq_abs]).trans_le <|
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq
        (by simp [Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum])
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hP.trace_nonneg)

/-- Uniform Frobenius and entrywise bound across all horizons `T ∈ [0, T_max]` for solutions of
`IsTerminalMatrixRiccatiSolOn`. -/
theorem exists_uniform_bound_terminalMatrixRiccati {n : Type*} [Fintype n]
    {A S G : ℝ → Matrix n n ℝ} {Sf : Matrix n n ℝ} {T_max : ℝ} (hT_max : 0 ≤ T_max)
    (hA : ContinuousOn A (Set.Icc 0 T_max)) (hS : ContinuousOn S (Set.Icc 0 T_max))
    (hG : ContinuousOn G (Set.Icc 0 T_max))
    (hS_psd : ∀ t ∈ Set.Icc 0 T_max, (S t).PosSemidef)
    (hG_psd : ∀ t ∈ Set.Icc 0 T_max, (G t).PosSemidef) (hSf_psd : Sf.PosSemidef) :
    ∃ M_η : ℝ, 0 ≤ M_η ∧ ∀ {T : ℝ}, T ∈ Set.Icc 0 T_max → ∀ {η : ℝ → Matrix n n ℝ},
      IsTerminalMatrixRiccatiSolOn A S G Sf T η →
      ∀ t ∈ Set.Icc 0 T, ‖η t‖ ≤ M_η ∧ ∀ i j, |η t i j| ≤ M_η := by
  obtain ⟨CA0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CG0, hCG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  set MA : ℝ := max CA0 0; set MG : ℝ := max CG0 0; set CG : ℝ := 2 * Fintype.card n * MG
  set M_η : ℝ := Real.exp (2 * MA * T_max) * (2 * Sf.trace + CG * T_max)
  have hSf_tr : 0 ≤ Sf.trace := hSf_psd.trace_nonneg
  refine ⟨M_η, by positivity, fun {T} hT {η} hη t ht ↦ ?_⟩
  have hsub : Icc 0 T ⊆ Icc 0 T_max := Icc_subset_Icc_right hT.2
  have hη_psd : ∀ s ∈ Icc 0 T, (η s).PosSemidef :=
    posSemidef_of_isTerminalMatrixRiccatiSolOn (hA.mono hsub) (hS.mono hsub)
      (fun s hs ↦ hS_psd s (hsub hs)) (fun s hs ↦ hG_psd s (hsub hs)) hSf_psd hη
  let f : ℝ → ℝ := fun u ↦ (η (T - u)).trace
  let D : ℝ → ℝ := fun u ↦ ((2 : ℝ) • G (T - u) + (A (T - u))ᵀ * η (T - u) +
    η (T - u) * A (T - u) - η (T - u) * S (T - u) * η (T - u)).trace
  have hf_deriv : ∀ u ∈ Icc 0 T, HasDerivWithinAt f (D u) (Icc 0 T) u := fun u hu ↦
    (HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_matrix_apply
      ((hη.1 (T - u) (sub_mem_Icc_zero hu)).scomp u
        (hasDerivWithinAt_sub_const_left T (Icc 0 T) u) (mapsTo_sub_Icc_zero T)) i i).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by simp; ring)
  have hD_le : ∀ u ∈ Icc 0 T, D u ≤ (2 * MA) * f u + CG := fun u hu ↦ by
    set s := T - u
    have hs_T : s ∈ Icc 0 T := sub_mem_Icc_zero hu
    have hs_max : s ∈ Icc 0 T_max := hsub hs_T
    have hP : (η s).PosSemidef := hη_psd s hs_T
    have hquad_nn : 0 ≤ (η s * S s * η s).trace := by
      rw [show η s * S s * η s = (η s)ᴴ * S s * η s by rw [hP.isHermitian.eq]]
      exact ((hS_psd s hs_max).conjTranspose_mul_mul_same (η s)).trace_nonneg
    have htr1 : ((A s)ᵀ * η s).trace ≤ MA * f u := by
      rw [show ((A s)ᵀ * η s).trace = ⟪A s, η s⟫_ℝ by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_eq_transpose_of_trivial]]
      exact (le_abs_self _).trans <| (abs_real_inner_le_norm (A s) (η s)).trans <|
        mul_le_mul ((hCA0 s hs_max).trans (le_max_left _ _))
          (frobenius_norm_le_trace_of_posSemidef hP) (norm_nonneg _) (le_max_right _ _)
    have htr2 : (η s * A s).trace ≤ MA * f u := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hP.isHermitian.isSymm.eq]; exact htr1
    have htrG : ((2 : ℝ) • G s).trace ≤ CG := by
      simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, CG]
      have hsumG : ∑ i : n, G s i i ≤ Fintype.card n * MG := by
        calc ∑ i : n, G s i i
            ≤ ∑ _ : n, MG := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans <|
                (Matrix.norm_apply_le_frobenius_norm (G s) i i).trans
                  ((hCG0 s hs_max).trans (le_max_left _ _))
          _ = Fintype.card n * MG := by simp
      linarith
    have : D u = ((2 : ℝ) • G s).trace + ((A s)ᵀ * η s).trace + (η s * A s).trace -
        (η s * S s * η s).trace := by simp [D, s, Matrix.trace_sub, Matrix.trace_add]
    linarith
  set u := T - t
  have hu : u ∈ Icc 0 T := sub_mem_Icc_zero ht
  have hf_exp := exp_neg_mul_le_of_hasDerivWithinAt_le (2 * MA) CG hT.1 (by positivity)
    (by positivity) hf_deriv hD_le hu
  have hf0 : f 0 = 2 * Sf.trace := by simp [f, hη.2, Matrix.trace_smul]
  have hf_bound : Real.exp (-(2 * MA) * u) * f u ≤ 2 * Sf.trace + CG * T_max :=
    hf_exp.trans <| by
      rw [hf0]; exact add_le_add_right (mul_le_mul_of_nonneg_left (hu.2.trans hT.2)
        (by positivity)) _
  have hfu_le : f u ≤ M_η := by
    rw [show f u = Real.exp (2 * MA * u) * (Real.exp (-(2 * MA) * u) * f u) by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu.2.trans hT.2)
        (by positivity))) hf_bound
      (mul_nonneg (Real.exp_pos _).le (hη_psd (T - u) (sub_mem_Icc_zero hu)).trace_nonneg)
      (Real.exp_pos _).le
  have hnorm_le : ‖η t‖ ≤ M_η :=
    (frobenius_norm_le_trace_of_posSemidef (hη_psd t ht)).trans (by simpa [f, u] using hfu_le)
  exact ⟨hnorm_le, fun i j ↦ (Matrix.norm_apply_le_frobenius_norm (η t) i j).trans hnorm_le⟩

/-! ### 2. Forward and backward affine linear ODEs on `[0, T]` -/

/-- `IsBackwardAffineODESolOn M g T r` states that `r : ℝ → n → ℝ` solves the backward affine
linear ODE `r'(t) = -(M(t) *ᵥ r(t) + g(t))` on `[0, T]` with terminal condition `r(T) = 0`. -/
def IsBackwardAffineODESolOn {n : Type*} [Fintype n]
    (M : ℝ → Matrix n n ℝ) (g : ℝ → n → ℝ) (T : ℝ) (r : ℝ → n → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (-(M t *ᵥ r t + g t)) (Set.Icc 0 T) t) ∧ r T = 0

/-- Definitional equation for `PaperLib.ProbabilityTheory.IsBackwardAffineODESolOn`. -/
theorem isBackwardAffineODESolOn_def {n : Type*} [Fintype n]
    (M : ℝ → Matrix n n ℝ) (g : ℝ → n → ℝ) (T : ℝ) (r : ℝ → n → ℝ) :
    IsBackwardAffineODESolOn M g T r =
      ((∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (-(M t *ᵥ r t + g t)) (Set.Icc 0 T) t) ∧
      r T = 0) := by rfl

@[grind =]
theorem isBackwardAffineODESolOn_iff {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {T : ℝ} {r : ℝ → n → ℝ} :
    IsBackwardAffineODESolOn M g T r ↔
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (-(M t *ᵥ r t + g t)) (Set.Icc 0 T) t) ∧
      r T = 0 := Iff.rfl

/-- Every solution of `IsBackwardAffineODESolOn` on `[0, T]` is continuous on `[0, T]`. -/
theorem IsBackwardAffineODESolOn.continuousOn {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {T : ℝ} {r : ℝ → n → ℝ}
    (hr : IsBackwardAffineODESolOn M g T r) : ContinuousOn r (Set.Icc 0 T) :=
  fun t ht ↦ (hr.1 t ht).continuousWithinAt

private lemma IsBackwardAffineODESolOn.congr {n : Type*} [Fintype n]
    {M₁ M₂ : ℝ → Matrix n n ℝ} {g₁ g₂ : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T) {r₁ r₂ : ℝ → n → ℝ}
    (hr : IsBackwardAffineODESolOn M₁ g₁ T r₁)
    (hM : EqOn M₁ M₂ (Icc 0 T)) (hg : EqOn g₁ g₂ (Icc 0 T)) (hEq : EqOn r₁ r₂ (Icc 0 T)) :
    IsBackwardAffineODESolOn M₂ g₂ T r₂ :=
  ⟨fun t ht ↦ ((hr.1 t ht).congr hEq.symm (hEq ht).symm).congr_deriv <| by
      rw [hM ht, hg ht, hEq ht], (hEq ⟨hT, le_rfl⟩).symm.trans hr.2⟩

/-- `IsForwardAffineODESolOn M g x₀ T x` states that `x : ℝ → n → ℝ` solves the forward affine
linear ODE `x'(t) = M(t) *ᵥ x(t) + g(t)` on `[0, T]` with initial condition `x(0) = x₀`. -/
def IsForwardAffineODESolOn {n : Type*} [Fintype n]
    (M : ℝ → Matrix n n ℝ) (g : ℝ → n → ℝ) (x₀ : n → ℝ) (T : ℝ) (x : ℝ → n → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (M t *ᵥ x t + g t) (Set.Icc 0 T) t) ∧ x 0 = x₀

/-- Definitional equation for `PaperLib.ProbabilityTheory.IsForwardAffineODESolOn`. -/
theorem isForwardAffineODESolOn_def {n : Type*} [Fintype n]
    (M : ℝ → Matrix n n ℝ) (g : ℝ → n → ℝ) (x₀ : n → ℝ) (T : ℝ) (x : ℝ → n → ℝ) :
    IsForwardAffineODESolOn M g x₀ T x =
      ((∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (M t *ᵥ x t + g t) (Set.Icc 0 T) t) ∧
      x 0 = x₀) := by rfl

@[grind =]
theorem isForwardAffineODESolOn_iff {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {x₀ : n → ℝ} {T : ℝ} {x : ℝ → n → ℝ} :
    IsForwardAffineODESolOn M g x₀ T x ↔
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (M t *ᵥ x t + g t) (Set.Icc 0 T) t) ∧
      x 0 = x₀ := Iff.rfl

/-- Every solution of `IsForwardAffineODESolOn` on `[0, T]` is continuous on `[0, T]`. -/
theorem IsForwardAffineODESolOn.continuousOn {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {x₀ : n → ℝ} {T : ℝ} {x : ℝ → n → ℝ}
    (hx : IsForwardAffineODESolOn M g x₀ T x) : ContinuousOn x (Set.Icc 0 T) :=
  fun t ht ↦ (hx.1 t ht).continuousWithinAt

private lemma IsForwardAffineODESolOn.congr {n : Type*} [Fintype n]
    {M₁ M₂ : ℝ → Matrix n n ℝ} {g₁ g₂ : ℝ → n → ℝ} {x₀ : n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ : ℝ → n → ℝ} (hx : IsForwardAffineODESolOn M₁ g₁ x₀ T x₁)
    (hM : EqOn M₁ M₂ (Icc 0 T)) (hg : EqOn g₁ g₂ (Icc 0 T)) (hEq : EqOn x₁ x₂ (Icc 0 T)) :
    IsForwardAffineODESolOn M₂ g₂ x₀ T x₂ :=
  ⟨fun t ht ↦ ((hx.1 t ht).congr hEq.symm (hEq ht).symm).congr_deriv <| by
      rw [hM ht, hg ht, hEq ht], (hEq ⟨le_rfl, hT⟩).symm.trans hx.2⟩

private lemma isBackwardAffineODESolOn_iff_forward {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {T : ℝ} {r : ℝ → n → ℝ} :
    IsBackwardAffineODESolOn M g T r ↔
      IsForwardAffineODESolOn (fun u ↦ M (T - u)) (fun u ↦ g (T - u)) 0 T (fun u ↦ r (T - u)) := by
  refine ⟨fun hr ↦ ⟨fun u hu ↦ ?_, by simp [hr.2]⟩, fun hw ↦ ⟨fun t ht ↦ ?_, by simpa using hw.2⟩⟩
  · exact ((hr.1 (T - u) (sub_mem_Icc_zero hu)).scomp u
      (hasDerivWithinAt_sub_const_left T (Icc 0 T) u)
      (mapsTo_sub_Icc_zero T)).congr_deriv (by ext i; simp)
  · exact (((hw.1 (T - t) (sub_mem_Icc_zero ht)).scomp t
      (hasDerivWithinAt_sub_const_left T (Icc 0 T) t)
      (mapsTo_sub_Icc_zero T)).congr (fun s _ ↦ by simp) (by simp)).congr_deriv (by ext i; simp)

/-- Existence of a solution to the forward affine linear ODE `x'(t) = M(t) *ᵥ x(t) + g(t)`,
`x(0) = x₀` on `[0, T]`. -/
theorem exists_isForwardAffineODESolOn {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} (x₀ : n → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hM : ContinuousOn M (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∃ x : ℝ → n → ℝ, IsForwardAffineODESolOn M g x₀ T x := by
  obtain ⟨x, hx0, hx_deriv, -⟩ := ODE.exists_hasDerivWithinAt_linear_Icc (𝕜 := ℝ) hT
    (mulVecCLM.continuous.comp_continuousOn hM) hg x₀
  exact ⟨x, hx_deriv, hx0⟩

/-- Uniqueness on `[0, T]` for solutions of `IsForwardAffineODESolOn`. -/
theorem eqOn_Icc_of_isForwardAffineODESolOn {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {x₀ : n → ℝ} {T : ℝ} {x₁ x₂ : ℝ → n → ℝ}
    (hM : ContinuousOn M (Set.Icc 0 T))
    (hx₁ : IsForwardAffineODESolOn M g x₀ T x₁) (hx₂ : IsForwardAffineODESolOn M g x₀ T x₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_linear (𝕜 := ℝ)
    (mulVecCLM.continuous.comp_continuousOn hM) hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)

/-- Existence of a solution to the backward affine linear ODE `r'(t) = -(M(t) *ᵥ r(t) + g(t))`,
`r(T) = 0` on `[0, T]`. -/
theorem exists_isBackwardAffineODESolOn {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hM : ContinuousOn M (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∃ r : ℝ → n → ℝ, IsBackwardAffineODESolOn M g T r := by
  have hrev : Continuous (fun u : ℝ ↦ T - u) := continuous_const.sub continuous_id
  obtain ⟨w, hw⟩ := exists_isForwardAffineODESolOn (M := fun u ↦ M (T - u))
    (g := fun u ↦ g (T - u)) 0 hT (hM.comp hrev.continuousOn (mapsTo_sub_Icc_zero T))
    (hg.comp hrev.continuousOn (mapsTo_sub_Icc_zero T))
  exact ⟨fun t ↦ w (T - t), isBackwardAffineODESolOn_iff_forward.mpr <|
    hw.congr hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)⟩

/-- Uniqueness on `[0, T]` for solutions of `IsBackwardAffineODESolOn`. -/
theorem eqOn_Icc_of_isBackwardAffineODESolOn {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g : ℝ → n → ℝ} {T : ℝ} {r₁ r₂ : ℝ → n → ℝ}
    (hM : ContinuousOn M (Set.Icc 0 T))
    (hr₁ : IsBackwardAffineODESolOn M g T r₁) (hr₂ : IsBackwardAffineODESolOn M g T r₂) :
    Set.EqOn r₁ r₂ (Set.Icc 0 T) := fun t ht ↦ by
  have hrev : Continuous (fun u : ℝ ↦ T - u) := continuous_const.sub continuous_id
  simpa only [sub_sub_cancel] using eqOn_Icc_of_isForwardAffineODESolOn
    (M := fun u ↦ M (T - u)) (hM.comp hrev.continuousOn (mapsTo_sub_Icc_zero T))
    (isBackwardAffineODESolOn_iff_forward.mp hr₁)
    (isBackwardAffineODESolOn_iff_forward.mp hr₂) (sub_mem_Icc_zero ht)

/-! ### 3. Coupled forward-backward LQ mean-field ODE system -/

/-- `IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η r xbar` states that `(η, r, xbar)` solves
the coupled finite-horizon LQ mean-field Riccati and forward-backward affine linear ODE system on
`[0, T]`. -/
def IsCoupledLQMeanFieldODESolOn {n : Type*} [Fintype n]
    (A S G Mmf : ℝ → Matrix n n ℝ) (C H : ℝ → n → ℝ) (Sf : Matrix n n ℝ) (x₀ : n → ℝ) (T : ℝ)
    (η : ℝ → Matrix n n ℝ) (r xbar : ℝ → n → ℝ) : Prop :=
  IsTerminalMatrixRiccatiSolOn A S G Sf T η ∧
  IsBackwardAffineODESolOn (fun t ↦ (A t)ᵀ - η t * S t)
    (fun t ↦ η t *ᵥ C t + H t + Mmf t *ᵥ xbar t) T r ∧
  IsForwardAffineODESolOn (fun t ↦ A t - S t * η t) (fun t ↦ -(S t *ᵥ r t) + C t) x₀ T xbar

/-- Definitional equation for `PaperLib.ProbabilityTheory.IsCoupledLQMeanFieldODESolOn`. -/
theorem isCoupledLQMeanFieldODESolOn_def {n : Type*} [Fintype n]
    (A S G Mmf : ℝ → Matrix n n ℝ) (C H : ℝ → n → ℝ) (Sf : Matrix n n ℝ) (x₀ : n → ℝ) (T : ℝ)
    (η : ℝ → Matrix n n ℝ) (r xbar : ℝ → n → ℝ) :
    IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η r xbar =
      (IsTerminalMatrixRiccatiSolOn A S G Sf T η ∧
      IsBackwardAffineODESolOn (fun t ↦ (A t)ᵀ - η t * S t)
        (fun t ↦ η t *ᵥ C t + H t + Mmf t *ᵥ xbar t) T r ∧
      IsForwardAffineODESolOn (fun t ↦ A t - S t * η t)
        (fun t ↦ -(S t *ᵥ r t) + C t) x₀ T xbar) := by rfl

@[grind =]
theorem isCoupledLQMeanFieldODESolOn_iff {n : Type*} [Fintype n]
    {A S G Mmf : ℝ → Matrix n n ℝ} {C H : ℝ → n → ℝ} {Sf : Matrix n n ℝ} {x₀ : n → ℝ} {T : ℝ}
    {η : ℝ → Matrix n n ℝ} {r xbar : ℝ → n → ℝ} :
    IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η r xbar ↔
      IsTerminalMatrixRiccatiSolOn A S G Sf T η ∧
      IsBackwardAffineODESolOn (fun t ↦ (A t)ᵀ - η t * S t)
        (fun t ↦ η t *ᵥ C t + H t + Mmf t *ᵥ xbar t) T r ∧
      IsForwardAffineODESolOn (fun t ↦ A t - S t * η t)
        (fun t ↦ -(S t *ᵥ r t) + C t) x₀ T xbar := Iff.rfl

private lemma IsCoupledLQMeanFieldODESolOn.congr {n : Type*} [Fintype n]
    {A S G Mmf : ℝ → Matrix n n ℝ} {C H : ℝ → n → ℝ} {Sf : Matrix n n ℝ} {x₀ : n → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {η₁ η₂ : ℝ → Matrix n n ℝ} {r₁ r₂ xbar₁ xbar₂ : ℝ → n → ℝ}
    (hsol : IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η₁ r₁ xbar₁)
    (hη : EqOn η₁ η₂ (Icc 0 T)) (hr : EqOn r₁ r₂ (Icc 0 T)) (hx : EqOn xbar₁ xbar₂ (Icc 0 T)) :
    IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η₂ r₂ xbar₂ :=
  ⟨hsol.1.congr hT (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hη,
    hsol.2.1.congr hT (fun _ ht ↦ by simp [hη ht]) (fun _ ht ↦ by simp [hη ht, hx ht]) hr,
    hsol.2.2.congr hT (fun _ ht ↦ by simp [hη ht]) (fun _ ht ↦ by simp [hr ht]) hx⟩

private lemma norm_toLp_le_of_isForwardAffineODESolOn_zero {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {g w : ℝ → n → ℝ} {T : ℝ} (KM Bg : ℝ)
    (hT : 0 ≤ T) (hKM0 : 0 ≤ KM) (hBg0 : 0 ≤ Bg)
    (hM_bound : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ KM) (hg_bound : ∀ t ∈ Icc 0 T, ‖toLp 2 (g t)‖ ≤ Bg)
    (hw : IsForwardAffineODESolOn M g 0 T w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖toLp 2 (w t)‖ ≤ Real.sqrt T * Real.exp ((KM + 1) * T) * Bg := by
  set c : ℝ := 2 * KM + 1
  let q : ℝ → ℝ := fun s ↦ ∑ i : n, (w s i) ^ 2
  let q' : ℝ → ℝ := fun s ↦ ∑ i : n, 2 * w s i * (M s *ᵥ w s + g s) i
  have hq_eq (s : ℝ) : q s = ‖toLp 2 (w s)‖ ^ 2 := by
    simp [q, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hq_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt q (q' s) (Icc 0 T) s := fun s hs ↦ by
    have hws := hasDerivWithinAt_vec_iff.mp (hw.1 s hs)
    refine (HasDerivWithinAt.fun_sum fun i _ ↦ (hws i).pow 2).congr_deriv ?_
    simp only [q', Nat.cast_ofNat]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq'_le : ∀ s ∈ Icc 0 T, q' s ≤ c * q s + Bg ^ 2 := fun s hs ↦ by
    have hsplit : q' s = 2 * ⟪toLp 2 (w s), toLp 2 (M s *ᵥ w s)⟫_ℝ +
        2 * ⟪toLp 2 (w s), toLp 2 (g s)⟫_ℝ := by
      simp only [q', PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcs1 : ⟪toLp 2 (w s), toLp 2 (M s *ᵥ w s)⟫_ℝ ≤
        ‖toLp 2 (w s)‖ * (‖M s‖ * ‖toLp 2 (w s)‖) :=
      (le_abs_self _).trans <| (abs_real_inner_le_norm (toLp 2 (w s))
        (toLp 2 (M s *ᵥ w s))).trans <|
        mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le (M s) (w s)) (norm_nonneg _)
    have hMs := mul_le_mul_of_nonneg_right (hM_bound s hs) (sq_nonneg ‖toLp 2 (w s)‖)
    have hcs2 := (le_abs_self _).trans (abs_real_inner_le_norm (toLp 2 (w s)) (toLp 2 (g s)))
    have hsq_gs := pow_le_pow_left₀ (norm_nonneg _) (hg_bound s hs) 2
    rw [hq_eq s]
    nlinarith [sq_nonneg (‖toLp 2 (w s)‖ - ‖toLp 2 (g s)‖)]
  have hq_exp := exp_neg_mul_le_of_hasDerivWithinAt_le c (Bg ^ 2) hT (by positivity)
    (sq_nonneg Bg) hq_deriv hq'_le ht
  have hqt_exp : Real.exp (-c * t) * q t ≤ T * Bg ^ 2 :=
    hq_exp.trans <| by simp [q, hw.2]; nlinarith [ht.2, sq_nonneg Bg]
  have hqt_le : q t ≤ (Real.sqrt T * Real.exp ((KM + 1) * T) * Bg) ^ 2 := by
    calc q t = Real.exp (c * t) * (Real.exp (-c * t) * q t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp ((2 * (KM + 1)) * T) * (T * Bg ^ 2) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])) hqt_exp
            (mul_nonneg (Real.exp_pos _).le (by rw [hq_eq]; positivity)) (Real.exp_pos _).le
      _ = (Real.sqrt T * Real.exp ((KM + 1) * T) * Bg) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hT, ← Real.exp_nat_mul]; ring_nf
  rw [hq_eq t] at hqt_le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hqt_le

private lemma coupled_fb_diff_bound {n : Type*} [Fintype n]
    {MB MF S Mmf : ℝ → Matrix n n ℝ} {v₁ v₂ r₁ r₂ x₁ x₂ : ℝ → n → ℝ}
    {T T_max KM MS MMmf D_u : ℝ} (hT0 : 0 ≤ T) (hT_le_max : T ≤ T_max)
    (hKM0 : 0 ≤ KM) (hMS0 : 0 ≤ MS) (hMMmf0 : 0 ≤ MMmf) (hDu0 : 0 ≤ D_u)
    (hT_half : T * (Real.exp (2 * (KM + 1) * T_max) * MS * MMmf) ≤ 1 / 2)
    (hMB_bound : ∀ t ∈ Icc 0 T, ‖MB t‖ ≤ KM) (hMF_bound : ∀ t ∈ Icc 0 T, ‖MF t‖ ≤ KM)
    (hS_bound : ∀ t ∈ Icc 0 T, ‖S t‖ ≤ MS) (hMmf_bound : ∀ t ∈ Icc 0 T, ‖Mmf t‖ ≤ MMmf)
    (hv_diff : ∀ t ∈ Icc 0 T, ‖toLp 2 (v₁ t - v₂ t)‖ ≤ D_u)
    (hΔr : IsBackwardAffineODESolOn MB (fun t ↦ Mmf t *ᵥ (v₁ t - v₂ t)) T (fun t ↦ r₁ t - r₂ t))
    (hΔx : IsForwardAffineODESolOn MF (fun t ↦ -(S t *ᵥ (r₁ t - r₂ t))) 0 T (fun t ↦ x₁ t - x₂ t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖toLp 2 (x₁ t - x₂ t)‖ ≤ 1 / 2 * D_u := by
  set B_r : ℝ := Real.sqrt T * Real.exp ((KM + 1) * T) * (MMmf * D_u)
  have hΔr_bound : ∀ s ∈ Icc 0 T, ‖toLp 2 (r₁ s - r₂ s)‖ ≤ B_r := fun s hs ↦ by
    have hw := norm_toLp_le_of_isForwardAffineODESolOn_zero KM (MMmf * D_u) hT0 hKM0
      (by positivity) (fun r hr ↦ hMB_bound (T - r) (sub_mem_Icc_zero hr))
      (fun r hr ↦ (norm_toLp_mulVec_le _ _).trans
        (mul_le_mul (hMmf_bound _ (sub_mem_Icc_zero hr)) (hv_diff _ (sub_mem_Icc_zero hr))
          (norm_nonneg _) hMMmf0))
      (isBackwardAffineODESolOn_iff_forward.mp hΔr) (sub_mem_Icc_zero hs)
    simpa only [sub_sub_cancel] using hw
  have hΔx_bound := norm_toLp_le_of_isForwardAffineODESolOn_zero KM (MS * B_r) hT0 hKM0
    (by positivity) hMF_bound
    (fun r hr ↦ by
      rw [show toLp 2 (-(S r *ᵥ (r₁ r - r₂ r))) = -toLp 2 (S r *ᵥ (r₁ r - r₂ r)) from rfl, norm_neg]
      exact (norm_toLp_mulVec_le _ _).trans
        (mul_le_mul (hS_bound r hr) (hΔr_bound r hr) (norm_nonneg _) hMS0))
    hΔx ht
  have hexp_le : Real.exp ((KM + 1) * T) * Real.exp ((KM + 1) * T) ≤
      Real.exp (2 * (KM + 1) * T_max) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc ‖toLp 2 (x₁ t - x₂ t)‖ ≤ Real.sqrt T * Real.exp ((KM + 1) * T) * (MS * B_r) := hΔx_bound
    _ = (Real.sqrt T * Real.sqrt T) *
          ((Real.exp ((KM + 1) * T) * Real.exp ((KM + 1) * T)) * MS * MMmf) * D_u := by
        simp only [B_r]; ring
    _ = T * ((Real.exp ((KM + 1) * T) * Real.exp ((KM + 1) * T)) * MS * MMmf) * D_u := by
        rw [Real.mul_self_sqrt hT0]
    _ ≤ T * (Real.exp (2 * (KM + 1) * T_max) * MS * MMmf) * D_u := by gcongr
    _ ≤ 1 / 2 * D_u := mul_le_mul_of_nonneg_right hT_half hDu0

/-- **Short-horizon Banach contraction well-posedness for coupled LQ mean-field ODE systems**:
on `[0, T_max]` (`0 < T_max`) with continuous coefficients and positive semidefinite `S`, `G`, `Sf`,
there exists a threshold `T₀ ∈ (0, T_max]` such that for every horizon `T ∈ [0, T₀)`, the coupled
Riccati and forward-backward affine linear ODE system admits a solution `(η, r, xbar)` that is
unique on `[0, T]`. -/
theorem exists_unique_coupledLQMeanFieldODE_short_horizon {n : Type*} [Fintype n]
    {A S G Mmf : ℝ → Matrix n n ℝ} {C H : ℝ → n → ℝ} {Sf : Matrix n n ℝ} (x₀ : n → ℝ)
    {T_max : ℝ} (hT_max : 0 < T_max)
    (hA : ContinuousOn A (Set.Icc 0 T_max)) (hS : ContinuousOn S (Set.Icc 0 T_max))
    (hG : ContinuousOn G (Set.Icc 0 T_max)) (hMmf : ContinuousOn Mmf (Set.Icc 0 T_max))
    (hC : ContinuousOn C (Set.Icc 0 T_max)) (hH : ContinuousOn H (Set.Icc 0 T_max))
    (hS_psd : ∀ t ∈ Set.Icc 0 T_max, (S t).PosSemidef)
    (hG_psd : ∀ t ∈ Set.Icc 0 T_max, (G t).PosSemidef) (hSf_psd : Sf.PosSemidef) :
    ∃ T₀ ∈ Set.Ioc 0 T_max, ∀ T ∈ Set.Ico 0 T₀,
      (∃ η r xbar, IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η r xbar) ∧
      (∀ η₁ r₁ xbar₁ η₂ r₂ xbar₂,
        IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η₁ r₁ xbar₁ →
        IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η₂ r₂ xbar₂ →
        Set.EqOn η₁ η₂ (Set.Icc 0 T) ∧
          Set.EqOn r₁ r₂ (Set.Icc 0 T) ∧ Set.EqOn xbar₁ xbar₂ (Set.Icc 0 T)) := by
  obtain ⟨M_η, hM_η0, hM_η⟩ := exists_uniform_bound_terminalMatrixRiccati hT_max.le
    hA hS hG hS_psd hG_psd hSf_psd
  obtain ⟨CA0, hCA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CS0, hCS0⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  obtain ⟨CMmf0, hCMmf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hMmf
  set MA : ℝ := max CA0 0; set MS : ℝ := max CS0 0; set MMmf : ℝ := max CMmf0 0
  set KM : ℝ := MA + M_η * MS; set L_tot : ℝ := Real.exp (2 * (KM + 1) * T_max) * MS * MMmf
  have hKM0 : 0 ≤ KM := by positivity
  have hL0 : 0 ≤ L_tot := by positivity
  set T₀ : ℝ := min T_max (1 / (2 * (L_tot + 1)))
  refine ⟨T₀, ⟨lt_min hT_max (by positivity), min_le_left _ _⟩, fun T hT_mem ↦ ?_⟩
  have hT0 : 0 ≤ T := hT_mem.1
  have hT_le_max : T ≤ T_max := hT_mem.2.le.trans (min_le_left _ _)
  have hsub : Icc 0 T ⊆ Icc 0 T_max := Icc_subset_Icc_right hT_le_max
  obtain ⟨η, hη_sol, -, -⟩ := exists_posSemidef_terminalMatrixRiccati_Icc hT0
    (hA.mono hsub) (hS.mono hsub) (hG.mono hsub)
    (fun t ht ↦ hS_psd t (hsub ht)) (fun t ht ↦ hG_psd t (hsub ht)) hSf_psd
  let MB : ℝ → Matrix n n ℝ := fun t ↦ (A t)ᵀ - η t * S t
  let MF : ℝ → Matrix n n ℝ := fun t ↦ A t - S t * η t
  have hMB_cont : ContinuousOn MB (Icc 0 T) :=
    (continuous_id.matrix_transpose.comp_continuousOn (hA.mono hsub)).sub
      (hη_sol.continuousOn.mul (hS.mono hsub))
  have hMF_cont : ContinuousOn MF (Icc 0 T) :=
    (hA.mono hsub).sub ((hS.mono hsub).mul hη_sol.continuousOn)
  have hMB_bound : ∀ t ∈ Icc 0 T, ‖MB t‖ ≤ KM := fun t ht ↦
    (norm_sub_le _ _).trans <| add_le_add
      ((Matrix.frobenius_norm_transpose _).trans_le ((hCA0 t (hsub ht)).trans (le_max_left _ _)))
      ((Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul (hM_η ⟨hT0, hT_le_max⟩ hη_sol t ht).1
        ((hCS0 t (hsub ht)).trans (le_max_left _ _)) (norm_nonneg _) hM_η0)
  have hMF_bound : ∀ t ∈ Icc 0 T, ‖MF t‖ ≤ KM := fun t ht ↦ (norm_sub_le _ _).trans <| by
    have hAt : ‖A t‖ ≤ MA := (hCA0 t (hsub ht)).trans (le_max_left _ _)
    have hmul : ‖S t * η t‖ ≤ MS * M_η := (Matrix.frobenius_norm_mul _ _).trans <|
      mul_le_mul ((hCS0 t (hsub ht)).trans (le_max_left _ _))
        (hM_η ⟨hT0, hT_le_max⟩ hη_sol t ht).1 (norm_nonneg _) (le_max_right _ _)
    linarith
  let extU (u : C(Icc 0 T, EuclideanSpace ℝ n)) (s : ℝ) : n → ℝ :=
    (u ⟨clampIcc 0 T s, clampIcc_mem hT0 s⟩).ofLp
  have hextU_cont (u : C(Icc 0 T, EuclideanSpace ℝ n)) : ContinuousOn (extU u) (Icc 0 T) :=
    ((PiLp.continuous_ofLp 2 _).comp (u.continuous.comp
      ((continuous_clampIcc 0 T).subtype_mk fun s ↦ clampIcc_mem hT0 s))).continuousOn
  have hsolR (u : C(Icc 0 T, EuclideanSpace ℝ n)) : ∃ r : ℝ → n → ℝ,
      IsBackwardAffineODESolOn MB (fun t ↦ η t *ᵥ C t + H t + Mmf t *ᵥ extU u t) T r :=
    exists_isBackwardAffineODESolOn hT0 hMB_cont
      (((continuousOn_mulVec hη_sol.continuousOn (hC.mono hsub)).add (hH.mono hsub)).add
        (continuousOn_mulVec (hMmf.mono hsub) (hextU_cont u)))
  let mapR (u : C(Icc 0 T, EuclideanSpace ℝ n)) : ℝ → n → ℝ := Classical.choose (hsolR u)
  have hmapR (u : C(Icc 0 T, EuclideanSpace ℝ n)) := Classical.choose_spec (hsolR u)
  have hsolX (u : C(Icc 0 T, EuclideanSpace ℝ n)) : ∃ xbar : ℝ → n → ℝ,
      IsForwardAffineODESolOn MF (fun t ↦ -(S t *ᵥ mapR u t) + C t) x₀ T xbar :=
    exists_isForwardAffineODESolOn x₀ hT0 hMF_cont
      ((continuousOn_mulVec (hS.mono hsub) (hmapR u).continuousOn).neg.add (hC.mono hsub))
  let mapX (u : C(Icc 0 T, EuclideanSpace ℝ n)) : ℝ → n → ℝ := Classical.choose (hsolX u)
  have hmapX (u : C(Icc 0 T, EuclideanSpace ℝ n)) := Classical.choose_spec (hsolX u)
  let Φ (u : C(Icc 0 T, EuclideanSpace ℝ n)) : C(Icc 0 T, EuclideanSpace ℝ n) :=
    ⟨fun s ↦ toLp 2 (mapX u s.1),
      (PiLp.continuous_toLp 2 _).comp (hmapX u).continuousOn.domRestrict⟩
  have hT_half : T * L_tot ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (hT_mem.2.le.trans (min_le_right _ _)) hL0).trans <|
      (one_div_mul_eq_div _ _).trans_le
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  have hΦ_lip : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    push_cast; refine (ContinuousMap.dist_le (by positivity)).mpr fun s ↦ ?_
    rw [show dist (Φ u₁ s) (Φ u₂ s) = ‖toLp 2 (mapX u₁ s.1 - mapX u₂ s.1)‖ by
      rw [dist_eq_norm]; rfl]
    exact coupled_fb_diff_bound (v₁ := extU u₁) (v₂ := extU u₂)
      (r₁ := mapR u₁) (r₂ := mapR u₂) (x₁ := mapX u₁) (x₂ := mapX u₂)
      hT0 hT_le_max hKM0 (le_max_right _ _) (le_max_right _ _)
      dist_nonneg hT_half hMB_bound hMF_bound
      (fun t ht ↦ (hCS0 t (hsub ht)).trans (le_max_left _ _))
      (fun t ht ↦ (hCMmf0 t (hsub ht)).trans (le_max_left _ _))
      (fun t ht ↦ by
        have hpt := ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₂) ⟨t, ht⟩
        rw [dist_eq_norm] at hpt
        simpa only [extU, clampIcc_eq ht, ← ofLp_sub, toLp_ofLp] using hpt)
      ⟨fun t ht ↦ (((hmapR u₁).1 t ht).sub ((hmapR u₂).1 t ht)).congr_deriv
        (by ext i; simp [Matrix.mulVec_sub]; ring),
        by dsimp only [mapR]; rw [(hmapR u₁).2, (hmapR u₂).2, sub_self]⟩
      ⟨fun t ht ↦ (((hmapX u₁).1 t ht).sub ((hmapX u₂).1 t ht)).congr_deriv
        (by ext i; simp [Matrix.mulVec_sub]; ring),
        by dsimp only [mapX]; rw [(hmapX u₁).2, (hmapX u₂).2, sub_self]⟩ s.2
  have : Nonempty C(Icc 0 T, EuclideanSpace ℝ n) := ⟨0⟩
  let u_star : C(Icc 0 T, EuclideanSpace ℝ n) := hΦ_lip.fixedPoint Φ
  have hu_fix : Φ u_star = u_star := hΦ_lip.fixedPoint_isFixedPt
  refine ⟨⟨η, mapR u_star, mapX u_star, hη_sol, ?_, hmapX u_star⟩, ?_⟩
  · refine (hmapR u_star).congr hT0 (fun _ _ ↦ rfl) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    have hpt := congrArg ofLp (congrArg (· ⟨t, ht⟩) hu_fix)
    have hclamp : extU u_star t = mapX u_star t := by
      simpa only [extU, clampIcc_eq ht, Φ, ContinuousMap.coe_mk, ofLp_toLp] using hpt.symm
    dsimp only; rw [hclamp]
  · intro η₁ r₁ xbar₁ η₂ r₂ xbar₂ hsol₁ hsol₂
    have hη₁_eq := eqOn_Icc_of_isTerminalMatrixRiccatiSolOn (hA.mono hsub) (hS.mono hsub)
      hsol₁.1 hη_sol
    have hη₂_eq := eqOn_Icc_of_isTerminalMatrixRiccatiSolOn (hA.mono hsub) (hS.mono hsub)
      hsol₂.1 hη_sol
    have hisFixed {η_i : ℝ → Matrix n n ℝ} {r_i xbar_i : ℝ → n → ℝ}
        (hsol : IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η_i r_i xbar_i)
        (hη_i : EqOn η_i η (Icc 0 T)) :
        ∃ u_i : C(Icc 0 T, EuclideanSpace ℝ n), Function.IsFixedPt Φ u_i ∧
          (∀ t (ht : t ∈ Icc 0 T), (u_i ⟨t, ht⟩).ofLp = xbar_i t) ∧
          EqOn r_i (mapR u_i) (Icc 0 T) := by
      let u_i : C(Icc 0 T, EuclideanSpace ℝ n) :=
        ⟨fun s ↦ toLp 2 (xbar_i s.1),
          (PiLp.continuous_toLp 2 _).comp hsol.2.2.continuousOn.domRestrict⟩
      have hr_eq : EqOn r_i (mapR u_i) (Icc 0 T) :=
        eqOn_Icc_of_isBackwardAffineODESolOn hMB_cont
          (hsol.2.1.congr hT0 (fun t ht ↦ by simp [MB, hη_i ht])
            (fun t ht ↦ by simp [hη_i ht, extU, clampIcc_eq ht, u_i]) (fun _ _ ↦ rfl)) (hmapR u_i)
      have hx_eq : EqOn xbar_i (mapX u_i) (Icc 0 T) :=
        eqOn_Icc_of_isForwardAffineODESolOn hMF_cont
          (hsol.2.2.congr hT0 (fun t ht ↦ by simp [MF, hη_i ht])
            (fun t ht ↦ by simp [hr_eq ht]) (fun _ _ ↦ rfl)) (hmapX u_i)
      exact ⟨u_i, by ext ⟨t, ht⟩; exact congr_fun (hx_eq ht).symm _, fun _ _ ↦ rfl, hr_eq⟩
    obtain ⟨u₁, hu₁_fix, hu₁_val, hr₁_eq⟩ := hisFixed hsol₁ hη₁_eq
    obtain ⟨u₂, hu₂_fix, hu₂_val, hr₂_eq⟩ := hisFixed hsol₂ hη₂_eq
    obtain rfl : u₁ = u₂ := hΦ_lip.fixedPoint_unique' hu₁_fix hu₂_fix
    exact ⟨hη₁_eq.trans hη₂_eq.symm, hr₁_eq.trans hr₂_eq.symm,
      fun t ht ↦ (hu₁_val t ht).symm.trans (hu₂_val t ht)⟩

/-- **Global Riccati-decoupled well-posedness for coupled LQ mean-field ODE systems**:
for any horizon `0 ≤ T`, if `S(t)`, `G(t)`, `G(t) + (1 / 2) • Mmf(t)`, and `Sf` are positive
semidefinite on `[0, T]`, then `IsCoupledLQMeanFieldODESolOn` admits a global solution on `[0, T]`
that is unique on `[0, T]`. -/
theorem exists_unique_coupledLQMeanFieldODE_global {n : Type*} [Fintype n]
    {A S G Mmf : ℝ → Matrix n n ℝ} {C H : ℝ → n → ℝ} {Sf : Matrix n n ℝ} (x₀ : n → ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Set.Icc 0 T)) (hS : ContinuousOn S (Set.Icc 0 T))
    (hG : ContinuousOn G (Set.Icc 0 T)) (hMmf : ContinuousOn Mmf (Set.Icc 0 T))
    (hC : ContinuousOn C (Set.Icc 0 T)) (hH : ContinuousOn H (Set.Icc 0 T))
    (hS_psd : ∀ t ∈ Set.Icc 0 T, (S t).PosSemidef)
    (hG_psd : ∀ t ∈ Set.Icc 0 T, (G t).PosSemidef)
    (hGM_psd : ∀ t ∈ Set.Icc 0 T, (G t + (1 / 2 : ℝ) • Mmf t).PosSemidef)
    (hSf_psd : Sf.PosSemidef) :
    (∃ η r xbar, IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η r xbar) ∧
    (∀ η₁ r₁ xbar₁ η₂ r₂ xbar₂,
      IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η₁ r₁ xbar₁ →
      IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η₂ r₂ xbar₂ →
      Set.EqOn η₁ η₂ (Set.Icc 0 T) ∧
        Set.EqOn r₁ r₂ (Set.Icc 0 T) ∧ Set.EqOn xbar₁ xbar₂ (Set.Icc 0 T)) := by
  obtain ⟨η, hη_sol, -, -⟩ := exists_posSemidef_terminalMatrixRiccati_Icc hT
    hA hS hG hS_psd hG_psd hSf_psd
  obtain ⟨P, hP_sol, -, -⟩ := exists_posSemidef_terminalMatrixRiccati_Icc hT
    hA hS (hG.add ((continuousOn_const (c := (1 / 2 : ℝ))).smul hMmf)) hS_psd hGM_psd hSf_psd
  let MB_P : ℝ → Matrix n n ℝ := fun t ↦ (A t)ᵀ - P t * S t
  let MF_P : ℝ → Matrix n n ℝ := fun t ↦ A t - S t * P t
  have hMB_P_cont : ContinuousOn MB_P (Icc 0 T) :=
    (continuous_id.matrix_transpose.comp_continuousOn hA).sub (hP_sol.continuousOn.mul hS)
  have hMF_P_cont : ContinuousOn MF_P (Icc 0 T) := hA.sub (hS.mul hP_sol.continuousOn)
  let Δ : ℝ → Matrix n n ℝ := fun t ↦ P t - η t
  have hΔ_T : Δ T = 0 := by simp [Δ, hP_sol.2, hη_sol.2]
  have hΔ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Δ
      (P t * S t * P t - η t * S t * η t - (A t)ᵀ * Δ t - Δ t * A t - Mmf t) (Icc 0 T) t :=
    fun t ht ↦ ((hP_sol.1 t ht).sub (hη_sol.1 t ht)).congr_deriv <| by
      ext i j; simp [Δ, Matrix.sub_mul, Matrix.mul_sub]; ring
  refine ⟨?_, ?_⟩
  · obtain ⟨r_tilde, hr_tilde⟩ := exists_isBackwardAffineODESolOn hT hMB_P_cont
      ((continuousOn_mulVec hP_sol.continuousOn hC).add hH)
    obtain ⟨xbar, hxbar⟩ := exists_isForwardAffineODESolOn x₀ hT hMF_P_cont
      ((continuousOn_mulVec hS hr_tilde.continuousOn).neg.add hC)
    let r : ℝ → n → ℝ := fun t ↦ Δ t *ᵥ xbar t + r_tilde t
    have hfwd_xbar : IsForwardAffineODESolOn (fun t ↦ A t - S t * η t)
        (fun t ↦ -(S t *ᵥ r t) + C t) x₀ T xbar :=
      ⟨fun t ht ↦ (hxbar.1 t ht).congr_deriv <| by
        simp only [MF_P, r, Δ, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_add, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Matrix.sub_mulVec]
        ext i; simp; ring, hxbar.2⟩
    have hback_r : IsBackwardAffineODESolOn (fun t ↦ (A t)ᵀ - η t * S t)
        (fun t ↦ η t *ᵥ C t + H t + Mmf t *ᵥ xbar t) T r :=
      ⟨fun t ht ↦ ((hasDerivWithinAt_mulVec (hΔ_deriv t ht) (hxbar.1 t ht)).add
          (hr_tilde.1 t ht)).congr_deriv <| by
        simp only [MB_P, MF_P, r, Δ, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_add,
          Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        ext i; simp; ring, by simp [r, hΔ_T, hr_tilde.2]⟩
    exact ⟨η, r, xbar, hη_sol, hback_r, hfwd_xbar⟩
  · intro η₁ r₁ xbar₁ η₂ r₂ xbar₂ hsol₁ hsol₂
    have hη₁_eq := eqOn_Icc_of_isTerminalMatrixRiccatiSolOn hA hS hsol₁.1 hη_sol
    have hη₂_eq := eqOn_Icc_of_isTerminalMatrixRiccatiSolOn hA hS hsol₂.1 hη_sol
    have hdecouple {η_i : ℝ → Matrix n n ℝ} {r_i xbar_i : ℝ → n → ℝ}
        (hsol : IsCoupledLQMeanFieldODESolOn A S G Mmf C H Sf x₀ T η_i r_i xbar_i)
        (hη_i : EqOn η_i η (Icc 0 T)) :
        let rt : ℝ → n → ℝ := fun t ↦ r_i t - Δ t *ᵥ xbar_i t
        IsBackwardAffineODESolOn MB_P (fun t ↦ P t *ᵥ C t + H t) T rt ∧
        IsForwardAffineODESolOn MF_P (fun t ↦ -(S t *ᵥ rt t) + C t) x₀ T xbar_i := by
      intro rt
      have hsol' := hsol.congr hT hη_i (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      refine ⟨⟨fun t ht ↦ ((hsol'.2.1.1 t ht).sub
          (hasDerivWithinAt_mulVec (hΔ_deriv t ht) (hsol'.2.2.1 t ht))).congr_deriv ?_,
          by simp [rt, hsol'.2.1.2, hΔ_T]⟩,
        ⟨fun t ht ↦ (hsol'.2.2.1 t ht).congr_deriv ?_, hsol'.2.2.2⟩⟩
      · simp only [MB_P, rt, Δ, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg,
          Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_assoc]
        ext i; simp; ring
      · simp only [MF_P, rt, Δ, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec]
        ext i; simp; ring
    obtain ⟨hrt₁, hxb₁⟩ := hdecouple hsol₁ hη₁_eq
    obtain ⟨hrt₂, hxb₂⟩ := hdecouple hsol₂ hη₂_eq
    have hrt_eq := eqOn_Icc_of_isBackwardAffineODESolOn hMB_P_cont hrt₁ hrt₂
    have hxb_eq := eqOn_Icc_of_isForwardAffineODESolOn hMF_P_cont
      (hxb₁.congr hT (fun _ _ ↦ rfl) (fun t ht ↦ by
        have h1 : r₁ t - Δ t *ᵥ xbar₁ t = r₂ t - Δ t *ᵥ xbar₂ t := hrt_eq ht
        dsimp only; rw [h1]) (fun _ _ ↦ rfl)) hxb₂
    have hr_eq : EqOn r₁ r₂ (Icc 0 T) := fun t ht ↦ by
      have h1 : r₁ t - Δ t *ᵥ xbar₁ t = r₂ t - Δ t *ᵥ xbar₂ t := hrt_eq ht
      rw [hxb_eq ht] at h1; exact sub_left_inj.mp h1
    exact ⟨hη₁_eq.trans hη₂_eq.symm, hr_eq, hxb_eq⟩

/-! ### 4. Domain-authentic 2D witnesses and sharpness counterexamples on `Fin 2` -/

/-- Explicit non-trivial 2D witness solving `IsCoupledLQMeanFieldODESolOn` on `Fin 2` over `[0, 1]`
with non-scalar time-varying Riccati solution `η(t) = diag((2 - t)⁻¹, 1)`, off-diagonal mean-field
coupling `Mmf`, and non-constant state mean `xbar` and adjoint drift `r`. -/
private theorem isCoupledLQMeanFieldODESolOn_fin2_witness :
    let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![0, (1 / 2 : ℝ)]
    let Mmf : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
    let Sf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
    let η : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ (2 - t)⁻¹ • Matrix.diagonal ![1, 0] + Matrix.diagonal ![0, 1]
    let r : ℝ → Fin 2 → ℝ := fun t ↦ ![1 - t, 2 * (1 - t)]
    let xbar : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t, 2 - t]
    let C : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + (2 - t)⁻¹ * (1 + t) + (1 - t), 3 - 3 * t]
    let H : ℝ → Fin 2 → ℝ := fun t ↦ ![1, 2] + η t *ᵥ (r t - C t) - Mmf t *ᵥ xbar t
    IsCoupledLQMeanFieldODESolOn 0 (fun _ ↦ 1) G Mmf C H Sf ![1, 2] 1 η r xbar ∧
    η 0 ≠ η 1 ∧ r 0 ≠ 0 ∧ xbar 1 ≠ xbar 0 := by
  intro G Mmf Sf η r xbar C H
  refine ⟨⟨⟨fun t ht ↦ ?_, ?_⟩, ?_⟩, fun hEq ↦ ?_, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have h2t : 2 - t ≠ 0 := by linarith [ht.2]
    refine ((((hasDerivWithinAt_sub_const_left 2 (Icc 0 1) t).inv h2t).smul_const
      (Matrix.diagonal ![(1 : ℝ), 0])).add
      (hasDerivWithinAt_const t (Icc 0 1) (Matrix.diagonal ![(0 : ℝ), 1]))).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [η, G, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp [h2t]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [η, Sf]; norm_num
  · refine ⟨⟨fun t _ ↦ hasDerivWithinAt_vec_iff.mpr fun i ↦ ?_,
        by ext i; fin_cases i <;> simp [r]⟩,
      ⟨fun t _ ↦ hasDerivWithinAt_vec_iff.mpr fun i ↦ ?_,
        by ext i; fin_cases i <;> simp [xbar]⟩⟩
    · have hRHS : -((0ᵀ - η t * 1) *ᵥ r t + (η t *ᵥ C t + H t + Mmf t *ᵥ xbar t)) =
          -(![1, 2] : Fin 2 → ℝ) := by
        simp only [H, Matrix.transpose_zero, zero_sub, Matrix.mul_one, Matrix.neg_mulVec,
          Matrix.mulVec_sub]
        abel
      simp only [Pi.zero_apply]; rw [hRHS]; fin_cases i
      · exact (hasDerivWithinAt_sub_const_left 1 (Icc 0 1) t).congr_deriv (by simp)
      · exact ((hasDerivWithinAt_sub_const_left 1 (Icc 0 1) t).const_mul 2).congr_deriv (by simp)
    · fin_cases i
      · refine (((hasDerivAt_id' t).const_add (1 : ℝ)).hasDerivWithinAt).congr_deriv ?_
        simp [xbar, r, η, C, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]; ring
      · refine (hasDerivWithinAt_sub_const_left 2 (Icc 0 1) t).congr_deriv ?_
        simp [xbar, r, η, C, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]; ring
  · have := congr_fun (congr_fun hEq 0) 0; simp [η] at this; norm_num at this
  · have := congr_fun hEq 0; simp [r] at this
  · have := congr_fun hEq 0; simp [xbar] at this

/-- **Sharpness of the global PSD coupling condition and of the short-horizon bound on `Fin 2`**:
when `S = 1`, `G = 0`, `Sf = 0` are all positive semidefinite on `Fin 2`, but `Mmf = -1` violates
`(G + (1 / 2) • Mmf).PosSemidef`, the coupled LQ mean-field ODE system on `[0, π / 2]` admits
distinct solutions `(0, 0, 0)` and `(0, ![cos t, 2 cos t], ![-sin t, -2 sin t])`. -/
theorem exists_ne_coupledLQMeanFieldODE_fin2_pi_div_two :
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Mmf : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
    (∀ t ∈ Set.Icc 0 (Real.pi / 2), (S t).PosSemidef) ∧
    (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    ¬ ((0 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • Mmf 0).PosSemidef ∧
    ∃ η r₁ xbar₁ r₂ xbar₂,
      IsCoupledLQMeanFieldODESolOn 0 S 0 Mmf 0 0 0 0 (Real.pi / 2) η r₁ xbar₁ ∧
      IsCoupledLQMeanFieldODESolOn 0 S 0 Mmf 0 0 0 0 (Real.pi / 2) η r₂ xbar₂ ∧
      ¬ Set.EqOn r₁ r₂ (Set.Icc 0 (Real.pi / 2)) ∧
      ¬ Set.EqOn xbar₁ xbar₂ (Set.Icc 0 (Real.pi / 2)) := by
  intro S Mmf
  refine ⟨fun _ _ ↦ Matrix.PosSemidef.one, Matrix.PosSemidef.zero, fun hpsd ↦ ?_, ?_⟩
  · have hdiag := hpsd.diag_nonneg (i := 0); simp [Mmf] at hdiag; linarith
  · let r₂ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, 2 * Real.cos t]
    let xbar₂ : ℝ → Fin 2 → ℝ := fun t ↦ ![-Real.sin t, -2 * Real.sin t]
    have hric : IsTerminalMatrixRiccatiSolOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) S 0 0
        (Real.pi / 2) 0 :=
      ⟨fun t _ ↦ (hasDerivWithinAt_const t _ (0 : Matrix (Fin 2) (Fin 2) ℝ)).congr_deriv (by simp),
        by simp⟩
    have hsol₁ : IsCoupledLQMeanFieldODESolOn 0 S 0 Mmf 0 0 0 0 (Real.pi / 2) 0 0 0 :=
      ⟨hric,
        ⟨fun t _ ↦ (hasDerivWithinAt_const t _ (0 : Fin 2 → ℝ)).congr_deriv (by simp), rfl⟩,
        ⟨fun t _ ↦ (hasDerivWithinAt_const t _ (0 : Fin 2 → ℝ)).congr_deriv (by simp), rfl⟩⟩
    have hsol₂ : IsCoupledLQMeanFieldODESolOn 0 S 0 Mmf 0 0 0 0 (Real.pi / 2) 0 r₂ xbar₂ := by
      refine ⟨hric, ⟨fun t _ ↦ hasDerivWithinAt_vec_iff.mpr fun i ↦ ?_,
          by ext i; fin_cases i <;> simp [r₂, Real.cos_pi_div_two]⟩,
        ⟨fun t _ ↦ hasDerivWithinAt_vec_iff.mpr fun i ↦ ?_,
          by ext i; fin_cases i <;> simp [xbar₂]⟩⟩
      · fin_cases i
        · exact (Real.hasDerivAt_cos t).hasDerivWithinAt.congr_deriv
            (by simp [r₂, xbar₂, Mmf, Matrix.mulVec, dotProduct, Matrix.one_apply])
        · exact ((Real.hasDerivAt_cos t).const_mul 2).hasDerivWithinAt.congr_deriv
            (by simp [r₂, xbar₂, Mmf, Matrix.mulVec, dotProduct, Matrix.one_apply])
      · fin_cases i
        · exact (Real.hasDerivAt_sin t).neg.hasDerivWithinAt.congr_deriv (by simp [r₂, xbar₂, S])
        · exact (((Real.hasDerivAt_sin t).const_mul (-2)).hasDerivWithinAt).congr_deriv
            (by simp [r₂, xbar₂, S])
    refine ⟨0, 0, 0, r₂, xbar₂, hsol₁, hsol₂, fun hr ↦ ?_, fun hx ↦ ?_⟩
    · have := congr_fun (hr ⟨le_rfl, by positivity⟩) 0; simp [r₂] at this
    · have := congr_fun (hx ⟨by positivity, le_rfl⟩) 0; simp [xbar₂, Real.sin_pi_div_two] at this

/-- **Sharpness of positive semidefiniteness for terminal matrix Riccati existence on `Fin 2`**:
when `Sf = (-1 / 2) • 1` is negative definite (violating `Sf.PosSemidef` while `S = 1` and `G = 0`
are positive semidefinite), the terminal-value Riccati equation `η'(t) = η(t)²`, `η(1) = -1` blows
up at `t = 0` and admits no solution on `[0, 1]`. -/
theorem not_exists_terminalMatrixRiccatiSolOn_fin2_neg :
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Sf : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • 1
    (∀ t ∈ Set.Icc 0 1, (S t).PosSemidef) ∧ ¬ Sf.PosSemidef ∧
    ¬ ∃ η : ℝ → Matrix (Fin 2) (Fin 2) ℝ, IsTerminalMatrixRiccatiSolOn 0 S 0 Sf 1 η := by
  intro S Sf
  refine ⟨fun _ _ ↦ Matrix.PosSemidef.one, fun hpsd ↦ ?_, ?_⟩
  · have hdiag := hpsd.diag_nonneg (i := 0); simp [Sf] at hdiag; linarith
  · rintro ⟨η, hη⟩
    have hsymm : ∀ t ∈ Icc (0 : ℝ) 1, (η t).IsSymm :=
      isSymm_of_isTerminalMatrixRiccatiSolOn continuousOn_const continuousOn_const
        (fun _ _ ↦ Matrix.isSymm_one) (fun _ _ ↦ Matrix.isSymm_zero)
        (Matrix.isSymm_one.smul (-1 / 2 : ℝ)) hη
    let y : ℝ → ℝ := fun t ↦ η t 0 0
    let y' : ℝ → ℝ := fun t ↦ (η t 0 0) ^ 2 + (η t 0 1) ^ 2
    have hy1 : y 1 = -1 := by
      have := congr_fun (congr_fun hη.2 0) 0; simp [Sf] at this; dsimp [y]; linarith
    have hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t := fun t ht ↦ by
      refine (hη.hasDerivWithinAt_apply ht 0 0).congr_deriv ?_
      have h10 : η t 1 0 = η t 0 1 := congr_fun (congr_fun (hsymm t ht) 0) 1
      simp [y', S, Matrix.mul_apply, Fin.sum_univ_two, h10, sq]
    have hy_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hy_deriv
      fun t _ ↦ by dsimp only [y']; positivity
    have hy_neg : ∀ t ∈ Icc (0 : ℝ) 1, y t ≤ -1 := fun t ht ↦
      (hy_mono ht ⟨zero_le_one, le_rfl⟩ ht.2).trans_eq hy1
    let w : ℝ → ℝ := fun t ↦ -(t + (y t)⁻¹)
    have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt w (y' t / (y t) ^ 2 - 1) (Icc 0 1) t := fun t ht ↦ by
      have hyt_ne : y t ≠ 0 := by linarith [hy_neg t ht]
      exact (((hasDerivAt_id' t).hasDerivWithinAt.add
        ((hy_deriv t ht).inv hyt_ne)).neg).congr_deriv (by ring)
    have hw_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hw_deriv fun t ht ↦ by
      have ht' := interior_subset ht
      have hyt_pos : 0 < (y t) ^ 2 := by have := hy_neg t ht'; nlinarith
      have hdiv : 1 ≤ y' t / (y t) ^ 2 := (le_div_iff₀ hyt_pos).mpr <| by
        dsimp only [y', y]; linarith [sq_nonneg (η t 0 1)]
      linarith
    have h01 := hw_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hw1 : w 1 = 0 := by simp [w, hy1]
    have hy0_inv_neg : (y 0)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hy_neg 0 ⟨le_rfl, zero_le_one⟩])
    dsimp only [w] at h01 hw1; linarith

end PaperLib.ProbabilityTheory
