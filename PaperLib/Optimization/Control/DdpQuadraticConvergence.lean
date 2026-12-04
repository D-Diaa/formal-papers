module

public import PaperLib.Optimization.Control.DdpQuadraticCalculus
public import PaperLib.Optimization.Control.DdpRiccatiOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local Quadratic Convergence of Multi-Stage Nonlinear DDP

Local quadratic fixed-point convergence of the unregularized Differential Dynamic Programming (DDP)
operator `Optimization.ddpStep` around an unconstrained stationary control sequence `uStar`
satisfying stagewise control-Hessian positive definiteness `Q_{uu,k}^* ≻ 0` on $C^3$ discrete-time
nonlinear optimal control problems (`Optimization.ddp_local_quadratic_convergence`).

## Main declarations

- **Main convergence theorem**: `Optimization.ddp_local_quadratic_convergence`.
- **Non-degenerate two-stage nonlinear witness**: `Optimization.ddp_nonlinear_two_stage_witness`.
-/

public section

namespace Optimization

open Filter Asymptotics
open scoped Topology Matrix

attribute [scoped instance]
  Matrix.seminormedAddCommGroup Matrix.normedAddCommGroup
  Matrix.normedSpace Matrix.isBoundedSMul Matrix.normSMulClass

/-! ### Private rollout linearization and symmetry helpers -/

section PrivateHelpers

private lemma eucHess_eucGrad_fderiv {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (x : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (eucGrad φ) x = euclideanMatrixMulVecRightCLM (eucHess φ x) := by
  have hcomp : ∀ i : Fin p, HasFDerivAt (fun z ↦ (eucGrad φ z).ofLp i)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ φ) x)) x := by
    intro i
    have hcoord : (fun z ↦ (eucGrad φ z).ofLp i) =
        fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) :=
      funext fun z ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin p) ↦ w.ofLp i)
        (eucGrad_eq_clm_fderiv z)
    have hd_φ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.fderiv_right (m := 2) (by norm_num)).differentiable (by decide)).differentiableAt
    rw [hcoord]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x hd_φ.hasFDerivAt
  let e_inv : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap
  have htot := e_inv.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcomp)
  have hpi : ⇑e_inv ∘ (fun z i ↦ (eucGrad φ z).ofLp i) = eucGrad φ := by
    ext z i; rfl
  rw [hpi] at htot
  rw [htot.fderiv]
  ext dx i
  simp only [e_inv, ContinuousLinearMap.comp_apply, euclideanMatrixMulVecRightCLM_apply]
  change (fderiv ℝ (fderiv ℝ φ) x dx) (EuclideanSpace.single i (1 : ℝ)) =
    ∑ j : Fin p, eucHess φ x i j * dx j
  have hφ2 : ContDiffAt ℝ 2 φ x := (hφ.of_le (by norm_num)).contDiffAt
  have hsymm := ContDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) (n := 2) hφ2 (by simp) dx
    (EuclideanSpace.single i (1 : ℝ))
  have hdx : dx = ∑ j : Fin p, dx j • EuclideanSpace.single j (1 : ℝ) := by
    refine PiLp.ext fun a ↦ ?_
    simp [Pi.single_apply]
  rw [hsymm]
  conv_lhs => rw [hdx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, eucHess_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma isSymm_eucHess {p : ℕ} {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin p)) :
    (eucHess φ x).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, eucHess_apply]
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (x := x)
  exact ContDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) (n := 2) hφ2 (by simp)
    (EuclideanSpace.single b (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))

private lemma isSymm_hessXX {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    (hessXX g x u).IsSymm := by
  rw [hessXX_def]
  exact isSymm_eucHess ((hg.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)) x

private lemma isSymm_hessUU {n s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiff ℝ 3 (Function.uncurry g))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) :
    (hessUU g x u).IsSymm := by
  rw [hessUU_def]
  exact isSymm_eucHess ((hg.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) u

private lemma isSymm_hessXXCoord {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    (hessXXCoord F x u r).IsSymm := by
  rw [hessXXCoord_def]
  exact isSymm_hessXX (contDiff_euc_coord hF r) x u

private lemma isSymm_hessUUCoord {m n s : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 3 (Function.uncurry F))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin s)) (r : Fin m) :
    (hessUUCoord F x u r).IsSymm := by
  rw [hessUUCoord_def]
  exact isSymm_hessUU (contDiff_euc_coord hF r) x u

private lemma isSymm_quad_conj {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (Aᵀ * S * A).IsSymm := by
  calc (Aᵀ * S * A)ᵀ
      = Aᵀ * (Sᵀ * Aᵀᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_mul]
    _ = Aᵀ * S * A := by rw [hS.eq, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma isSymm_sum_smul {m n : ℕ} (c : Fin n → ℝ)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ) (hH : ∀ r : Fin n, (H r).IsSymm) :
    (∑ r : Fin n, c r • H r).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show H r b a = (H r)ᵀ a b from rfl, (hH r).eq]

private lemma rollout_adjoint_eq_backwardModels_v {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (uStar : Fin N → EuclideanSpace ℝ (Fin s))
    (hstat : ddpStageStationary f ℓ ℓT x₀ uStar) (j : Fin (N + 1)) :
    (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar j).2.1 =
      -ddpAdjoint f ℓ ℓT (ddpRollout f x₀ uStar) uStar j := by
  let xStar := ddpRollout f x₀ uStar
  let VStar := ddpBackwardModels f ℓ ℓT xStar uStar
  have hstat' := (ddpStageStationary_def f ℓ ℓT x₀ uStar).mp hstat
  have hall : ∀ k : Fin (N + 1), (VStar k).2.1 = -ddpAdjoint f ℓ ℓT xStar uStar k := by
    refine Fin.reverseInduction (motive := fun k ↦
      (VStar k).2.1 = -ddpAdjoint f ℓ ℓT xStar uStar k) ?_ ?_
    · dsimp only [VStar]; rw [ddpBackwardModels_last, ddpAdjoint_last]
    · intro k ihk
      have hpj : -(VStar k.succ).2.1 +
          WithLp.toLp 2 ((VStar k.succ).2.2 *ᵥ
            (f k (xStar k.castSucc) (uStar k) - xStar k.succ).ofLp) =
          ddpAdjoint f ℓ ℓT xStar uStar k.succ := by
        have hxk : f k (xStar k.castSucc) (uStar k) = xStar k.succ :=
          (ddpRollout_succ f x₀ uStar k).symm
        simp [hxk, ihk]
      have hQuj : (ddpSecondOrderExpand (f k) (ℓ k) (VStar k.succ)
          (xStar k.castSucc) (uStar k) (xStar k.succ)).2.2.1 = 0 := by
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        rw [hpj]
        exact hstat' k
      have hQxj : (ddpSecondOrderExpand (f k) (ℓ k) (VStar k.succ)
          (xStar k.castSucc) (uStar k) (xStar k.succ)).2.1 =
          ddpAdjoint f ℓ ℓT xStar uStar k.castSucc := by
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        rw [hpj, ddpAdjoint_castSucc]
      dsimp only [VStar] at hQuj hQxj ⊢
      by_cases hQuu : IsUnit (ddpSecondOrderExpand (f k) (ℓ k)
          (ddpBackwardModels f ℓ ℓT xStar uStar k.succ)
          (xStar k.castSucc) (uStar k) (xStar k.succ)).2.2.2.2.2.det
      · rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hQuu]
        dsimp only
        rw [ddpRiccatiStep_def]
        dsimp only
        rw [hQuj, hQxj]
        simp
      · rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_not_isUnit _ _ _ _ _ _ hQuu]
        dsimp only
        rw [hQxj]
  exact hall j

private noncomputable def rolloutLinCLM {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (xStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin s)) :
    (m : ℕ) → m ≤ N → (Fin N → EuclideanSpace ℝ (Fin s)) →L[ℝ] EuclideanSpace ℝ (Fin n)
  | 0, _ => 0
  | m + 1, hm =>
      let k : Fin N := ⟨m, hm⟩
      let Fx := jacX (f k) (xStar k.castSucc) (uStar k)
      let Fu := jacU (f k) (xStar k.castSucc) (uStar k)
      (euclideanMatrixMulVecRightCLM Fx).comp
          (rolloutLinCLM f xStar uStar m (Nat.le_of_succ_le hm)) +
        (euclideanMatrixMulVecRightCLM Fu).comp (ContinuousLinearMap.proj k)

private lemma rolloutLinCLM_succ {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (xStar : Fin (N + 1) → EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin s)) (k : Fin N) :
    rolloutLinCLM f xStar uStar k.succ.1 (by omega) =
      (euclideanMatrixMulVecRightCLM (jacX (f k) (xStar k.castSucc) (uStar k))).comp
          (rolloutLinCLM f xStar uStar k.castSucc.1 (by omega)) +
        (euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))).comp
          (ContinuousLinearMap.proj k) := by
  rcases k with ⟨m, hm⟩
  rfl

private lemma comp_lin_congr {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : F → W} {h : E → F} {Lg : F →L[ℝ] W} {Lh : E →L[ℝ] F} {uStar : E} {yStar : F}
    (hy : h uStar = yStar)
    (hg : HasSecondOrderLinearization g Lg yStar)
    (hh : HasSecondOrderLinearization h Lh uStar) :
    HasSecondOrderLinearization (fun u ↦ g (h u)) (Lg.comp Lh) uStar :=
  (hy ▸ hg).comp hh

private lemma comp_lip_congr {E F W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup W] {g : F → W} {h : E → F} {uStar : E} {yStar : F}
    (hy : h uStar = yStar) (hg : LocallyLipschitzAtPt g yStar) (hh : LocallyLipschitzAtPt h uStar) :
    LocallyLipschitzAtPt (fun u ↦ g (h u)) uStar :=
  (hy ▸ hg).comp hh

end PrivateHelpers

/-! ### Local quadratic convergence of multi-stage DDP -/

section MainTheorem

/-- **Local quadratic convergence of multi-stage DDP**: let `(f, ℓ, ℓT)` have $C^3$ dynamics and
stage/terminal costs, let `uStar` be a stagewise stationary control sequence from initial state `x₀`
along nominal trajectory `xStar = ddpRollout f x₀ uStar` such that at every stage `k : Fin N`, the
action-value control Hessian `Q_{uu,k}^*` is positive definite, and let `D ∈ 𝓝 uStar`. Then there
exist `δ > 0` with `Metric.ball uStar δ ⊆ D` and `c > 0` such that for every initial control
sequence `u₀` with `‖u₀ - uStar‖ < δ`, the unregularized DDP iterates
`u^{(i)} = (ddpStep f ℓ ℓT x₀)^[i] u₀` remain in `Metric.ball uStar δ`, satisfy
`‖u^{(i+1)} - uStar‖ ≤ c ‖u^{(i)} - uStar‖^2`, and converge quadratically to `uStar`. -/
theorem ddp_local_quadratic_convergence {N n s : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n))
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) → ℝ)
    (ℓT : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (uStar : Fin N → EuclideanSpace ℝ (Fin s))
    (D : Set (Fin N → EuclideanSpace ℝ (Fin s)))
    (hf : ∀ k : Fin N, ContDiff ℝ 3 (Function.uncurry (f k)))
    (hℓ : ∀ k : Fin N, ContDiff ℝ 3 (Function.uncurry (ℓ k)))
    (hℓT : ContDiff ℝ 3 ℓT)
    (hstat : ddpStageStationary f ℓ ℓT x₀ uStar)
    (hQuu_pd : ∀ k : Fin N,
      (ddpSecondOrderExpand (f k) (ℓ k)
        (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar k.succ)
        (ddpRollout f x₀ uStar k.castSucc) (uStar k)
        (ddpRollout f x₀ uStar k.succ)).2.2.2.2.2.PosDef)
    (hD : D ∈ 𝓝 uStar) :
    ∃ δ > 0, Metric.ball uStar δ ⊆ D ∧ ∃ c > 0,
      ∀ u₀ : Fin N → EuclideanSpace ℝ (Fin s), ‖u₀ - uStar‖ < δ →
        (∀ i : ℕ, ‖(ddpStep f ℓ ℓT x₀)^[i] u₀ - uStar‖ < δ) ∧
        (∀ i : ℕ, ‖(ddpStep f ℓ ℓT x₀)^[i + 1] u₀ - uStar‖ ≤
          c * ‖(ddpStep f ℓ ℓT x₀)^[i] u₀ - uStar‖ ^ 2) ∧
        (∀ i : ℕ, ‖(ddpStep f ℓ ℓT x₀)^[i] u₀ - uStar‖ ≤ (2 : ℝ)⁻¹ ^ i * ‖u₀ - uStar‖) ∧
        (∀ i : ℕ, c * ‖(ddpStep f ℓ ℓT x₀)^[i] u₀ - uStar‖ ≤ (c * ‖u₀ - uStar‖) ^ (2 ^ i)) ∧
        Tendsto (fun i ↦ (ddpStep f ℓ ℓT x₀)^[i] u₀) atTop (𝓝 uStar) := by
  let U := Fin N → EuclideanSpace ℝ (Fin s)
  let xStar := ddpRollout f x₀ uStar
  let VStar := ddpBackwardModels f ℓ ℓT xStar uStar
  let QStar : Fin N → QuadraticActionValueModel n s := fun k ↦
    ddpSecondOrderExpand (f k) (ℓ k) (VStar k.succ) (xStar k.castSucc) (uStar k) (xStar k.succ)
  have hdet_star : ∀ k : Fin N, IsUnit (QStar k).2.2.2.2.2.det := fun k ↦
    isUnit_iff_ne_zero.mpr (hQuu_pd k).det_pos.ne'
  have hVStar_symm : ∀ m : Fin (N + 1), (VStar m).2.2.IsSymm := by
    refine Fin.reverseInduction (motive := fun m ↦ (VStar m).2.2.IsSymm) ?_ ?_
    · dsimp only [VStar]; rw [ddpBackwardModels_last]
      exact isSymm_eucHess (hℓT.of_le (by norm_num)) (xStar (Fin.last N))
    · intro m ihm
      dsimp only [VStar]
      rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_isUnit _ _ _ _ _ _ (hdet_star m)]
      dsimp only
      refine isSymm_ddpRiccatiStep_S (hdet_star m) ?_ ?_
      · dsimp only [QStar]
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        exact ((isSymm_hessXX (hℓ m) (xStar m.castSucc) (uStar m)).add
          (isSymm_quad_conj (jacX (f m) (xStar m.castSucc) (uStar m)) ihm)).add
          (isSymm_sum_smul _ _ fun r ↦
            isSymm_hessXXCoord (hf m) (xStar m.castSucc) (uStar m) r)
      · dsimp only [QStar]
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        exact ((isSymm_hessUU (hℓ m) (xStar m.castSucc) (uStar m)).add
          (isSymm_quad_conj (jacU (f m) (xStar m.castSucc) (uStar m)) ihm)).add
          (isSymm_sum_smul _ _ fun r ↦
            isSymm_hessUUCoord (hf m) (xStar m.castSucc) (uStar m) r)
  have hstat' := (ddpStageStationary_def f ℓ ℓT x₀ uStar).mp hstat
  -- Step 1: Linearization `Lx k` of rollout `u ↦ ddpRollout f x₀ u k` at `uStar`.
  let Lx : Fin (N + 1) → U →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun k ↦ rolloutLinCLM f xStar uStar k.1 (by omega)
  have hLx_succ : ∀ k : Fin N,
      Lx k.succ =
        (euclideanMatrixMulVecRightCLM (jacX (f k) (xStar k.castSucc) (uStar k))).comp
            (Lx k.castSucc) +
          (euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))).comp
            (ContinuousLinearMap.proj k) :=
    fun k ↦ rolloutLinCLM_succ f xStar uStar k
  have hroll_lin : ∀ k : Fin (N + 1),
      HasSecondOrderLinearization (fun u : U ↦ ddpRollout f x₀ u k) (Lx k) uStar := by
    intro k
    rcases k with ⟨m, hm⟩
    induction m with
    | zero =>
      have h0 : (⟨0, hm⟩ : Fin (N + 1)) = 0 := rfl
      have hLx0 : Lx 0 = 0 := rfl
      rw [h0, hLx0]
      exact (hasSecondOrderLinearization_const x₀ uStar).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ ddpRollout_zero f x₀ u)
    | succ m ih =>
      let k : Fin N := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hcast : (⟨m + 1, hm⟩ : Fin (N + 1)) = k.succ := rfl
      rw [hcast, hLx_succ k]
      have hprev := ih (Nat.le_of_succ_le hm)
      have hzu : HasSecondOrderLinearization
          (fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          ((Lx k.castSucc).prod (ContinuousLinearMap.proj k)) uStar :=
        hprev.prodMk (ContinuousLinearMap.hasSecondOrderLinearization
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
            (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) k) uStar)
      have hf_comp := comp_lin_congr
          (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (hasSecondOrderLinearization_f_apply (hf k) (xStar k.castSucc) (uStar k)) hzu
      refine hf_comp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      simp [ddpRollout_succ]
  -- Step 2: Reverse induction for backward value models `(V_k.v, V_k.S)`.
  have hback : ∀ k : Fin (N + 1),
      HasSecondOrderLinearization
        (fun u : U ↦ (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k).2.1)
        (-(euclideanMatrixMulVecRightCLM (VStar k).2.2).comp (Lx k)) uStar ∧
      LocallyLipschitzAtPt
        (fun u : U ↦ (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k).2.2) uStar := by
    refine Fin.reverseInduction (motive := fun k ↦
      HasSecondOrderLinearization
        (fun u : U ↦ (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k).2.1)
        (-(euclideanMatrixMulVecRightCLM (VStar k).2.2).comp (Lx k)) uStar ∧
      LocallyLipschitzAtPt
        (fun u : U ↦ (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k).2.2) uStar) ?_ ?_
    · -- Terminal stage `k = Fin.last N`
      have hgrad_lin : HasSecondOrderLinearization
          (fun u : U ↦ -eucGrad ℓT (ddpRollout f x₀ u (Fin.last N)))
          (-(euclideanMatrixMulVecRightCLM (eucHess ℓT (xStar (Fin.last N)))).comp
            (Lx (Fin.last N))) uStar := by
        have hcd2 : ContDiffAt ℝ 2 (eucGrad ℓT) (xStar (Fin.last N)) :=
          (contDiff_eucGrad hℓT).contDiffAt (x := xStar (Fin.last N))
        have hg := ContDiffAt.hasSecondOrderLinearization_of_hasFDerivAt hcd2
          (eucHess_eucGrad_fderiv hℓT (xStar (Fin.last N)) ▸
            (((contDiff_eucGrad hℓT).differentiable (by decide)).differentiableAt
              (x := xStar (Fin.last N))).hasFDerivAt)
        exact (comp_lin_congr (h := fun u : U ↦ ddpRollout f x₀ u (Fin.last N))
          (yStar := xStar (Fin.last N)) rfl hg (hroll_lin (Fin.last N))).neg
      have hhess_lip : LocallyLipschitzAtPt
          (fun u : U ↦ eucHess ℓT (ddpRollout f x₀ u (Fin.last N))) uStar :=
        comp_lip_congr (h := fun u : U ↦ ddpRollout f x₀ u (Fin.last N))
          (yStar := xStar (Fin.last N)) rfl
          (ContDiffAt.locallyLipschitzAtPt
            ((contDiff_eucHess hℓT).contDiffAt (x := xStar (Fin.last N))))
          (hroll_lin (Fin.last N)).locallyLipschitzAtPt
      refine ⟨?_, ?_⟩
      · have hV_last : (VStar (Fin.last N)).2.2 = eucHess ℓT (xStar (Fin.last N)) := by
          dsimp only [VStar]; rw [ddpBackwardModels_last]
        rw [hV_last]
        exact hgrad_lin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp [ddpBackwardModels_last])
      · exact hhess_lip.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp [ddpBackwardModels_last])
    · -- Inductive backward step `k.succ → k.castSucc`
      intro k ⟨hv_succ, hS_succ⟩
      have hx_cast := hroll_lin k.castSucc
      have hu_k := ContinuousLinearMap.hasSecondOrderLinearization
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
          (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) k) uStar
      have hzu := hx_cast.prodMk hu_k
      have hzu_lip := hzu.locallyLipschitzAtPt
      let pFun : U → EuclideanSpace ℝ (Fin n) := fun u ↦
        let x := ddpRollout f x₀ u
        let VNext : QuadraticValueModel n := ddpBackwardModels f ℓ ℓT x u k.succ
        (-VNext.2.1) + WithLp.toLp 2 (VNext.2.2 *ᵥ (f k (x k.castSucc) (u k) - x k.succ).ofLp)
      have hp_eq : pFun = fun u ↦
          -(ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k.succ).2.1 := by
        ext u
        simp [pFun]
      have hp_lin : HasSecondOrderLinearization pFun
          ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) uStar := by
        rw [hp_eq]
        simpa using hv_succ.neg
      have hp_lip := hp_lin.locallyLipschitzAtPt
      let QFun : U → QuadraticActionValueModel n s := fun u ↦
        let x := ddpRollout f x₀ u
        ddpSecondOrderExpand (f k) (ℓ k) (ddpBackwardModels f ℓ ℓT x u k.succ)
          (x k.castSucc) (u k) (x k.succ)
      have hQx_lin : HasSecondOrderLinearization (fun u ↦ (QFun u).2.1)
          (((euclideanMatrixMulVecRightCLM (hessXX (ℓ k) (xStar k.castSucc) (uStar k))).comp
              (ContinuousLinearMap.fst ℝ _ _) +
            (euclideanMatrixMulVecRightCLM (hessXU (ℓ k) (xStar k.castSucc) (uStar k))).comp
              (ContinuousLinearMap.snd ℝ _ _)).comp
              (Lx k.castSucc |>.prod (ContinuousLinearMap.proj k)) +
            ((euclideanMatrixMulVecRightCLM (jacX (f k) (xStar k.castSucc) (uStar k))ᵀ).comp
              ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) +
            ∑ r : Fin n, (pFun uStar r) •
              ((euclideanMatrixMulVecRightCLM
                  (hessXXCoord (f k) (xStar k.castSucc) (uStar k) r)).comp (Lx k.castSucc) +
                (euclideanMatrixMulVecRightCLM
                  (hessXUCoord (f k) (xStar k.castSucc) (uStar k) r)).comp
                  (ContinuousLinearMap.proj k))))
          uStar := by
        have h1 := comp_lin_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (hasSecondOrderLinearization_gradX (hℓ k) (xStar k.castSucc) (uStar k)) hzu
        have h2 := hasSecondOrderLinearization_jacX_transpose_mulVec (hf k) hx_cast hu_k hp_lin
        have h2' : HasSecondOrderLinearization
            (fun w ↦ WithLp.toLp 2 ((jacX (f k) (ddpRollout f x₀ w k.castSucc) (w k))ᵀ *ᵥ
              (pFun w).ofLp))
            ((euclideanMatrixMulVecRightCLM (jacX (f k) (xStar k.castSucc) (uStar k))ᵀ).comp
              ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) +
            ∑ r : Fin n, (pFun uStar r) •
              ((euclideanMatrixMulVecRightCLM
                  (hessXXCoord (f k) (xStar k.castSucc) (uStar k) r)).comp (Lx k.castSucc) +
                (euclideanMatrixMulVecRightCLM
                  (hessXUCoord (f k) (xStar k.castSucc) (uStar k) r)).comp
                  (ContinuousLinearMap.proj k))) uStar := h2
        convert h1.add h2' using 1
        ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
      have hQu_lin_raw : HasSecondOrderLinearization (fun u ↦ (QFun u).2.2.1)
          (((euclideanMatrixMulVecRightCLM (hessUX (ℓ k) (xStar k.castSucc) (uStar k))).comp
              (ContinuousLinearMap.fst ℝ _ _) +
            (euclideanMatrixMulVecRightCLM (hessUU (ℓ k) (xStar k.castSucc) (uStar k))).comp
              (ContinuousLinearMap.snd ℝ _ _)).comp
              (Lx k.castSucc |>.prod (ContinuousLinearMap.proj k)) +
            ((euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))ᵀ).comp
              ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) +
            ∑ r : Fin n, (pFun uStar r) •
              ((euclideanMatrixMulVecRightCLM
                  (hessXUCoord (f k) (xStar k.castSucc) (uStar k) r)ᵀ).comp (Lx k.castSucc) +
                (euclideanMatrixMulVecRightCLM
                  (hessUUCoord (f k) (xStar k.castSucc) (uStar k) r)).comp
                  (ContinuousLinearMap.proj k))))
          uStar := by
        have h1 := comp_lin_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (hasSecondOrderLinearization_gradU (hℓ k) (xStar k.castSucc) (uStar k)) hzu
        have h2 := hasSecondOrderLinearization_jacU_transpose_mulVec (hf k) hx_cast hu_k hp_lin
        have h2' : HasSecondOrderLinearization
            (fun w ↦ WithLp.toLp 2 ((jacU (f k) (ddpRollout f x₀ w k.castSucc) (w k))ᵀ *ᵥ
              (pFun w).ofLp))
            ((euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))ᵀ).comp
              ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) +
            ∑ r : Fin n, (pFun uStar r) •
              ((euclideanMatrixMulVecRightCLM
                  (hessXUCoord (f k) (xStar k.castSucc) (uStar k) r)ᵀ).comp (Lx k.castSucc) +
                (euclideanMatrixMulVecRightCLM
                  (hessUUCoord (f k) (xStar k.castSucc) (uStar k) r)).comp
                  (ContinuousLinearMap.proj k))) uStar := h2
        convert h1.add h2' using 1
        ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
      have hQu_lin : HasSecondOrderLinearization (fun u ↦ (QFun u).2.2.1)
          ((euclideanMatrixMulVecRightCLM (QStar k).2.2.2.2.1ᵀ).comp (Lx k.castSucc) +
            (euclideanMatrixMulVecRightCLM (QStar k).2.2.2.2.2).comp (ContinuousLinearMap.proj k))
          uStar := by
        convert hQu_lin_raw using 1
        ext dw j
        have htr_ℓ : (hessXU (ℓ k) (xStar k.castSucc) (uStar k))ᵀ =
            hessUX (ℓ k) (xStar k.castSucc) (uStar k) :=
          transpose_hessXU_eq_hessUX (hℓ k) (xStar k.castSucc) (uStar k)
        have hS_symm_k : (VStar k.succ).2.2.IsSymm := hVStar_symm k.succ
        rw [hLx_succ k]
        simp only [QStar, VStar, xStar, pFun, ddpSecondOrderExpand_def,
          QuadraticValueModel.v_def, QuadraticValueModel.S_def, Matrix.transpose_add,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
          Matrix.transpose_smul, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mul_assoc,
          Matrix.mulVec_mulVec, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', FunLike.coe_sum, Finset.sum_apply, smul_apply,
          euclideanMatrixMulVecRightCLM_apply, WithLp.ofLp_add, WithLp.ofLp_sum,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, htr_ℓ, hS_symm_k.eq]
        simp only [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec_mulVec]
        simp only [Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec,
          Pi.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      have hQxu_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.2.1) uStar := by
        have hℓxu : LocallyLipschitzAtPt
            (fun u : U ↦ hessXU (ℓ k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              ((contDiff_hessXU (hℓ k)).contDiffAt (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hFx_lip : LocallyLipschitzAtPt
            (fun u : U ↦ jacX (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              (((contDiff_jacX (hf k)).of_le one_le_two).contDiffAt
                (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hFu_lip : LocallyLipschitzAtPt
            (fun u : U ↦ jacU (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              (((contDiff_jacU (hf k)).of_le one_le_two).contDiffAt
                (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hquad_lip := ((hFx_lip.matrix_transpose.matrix_mul hS_succ).matrix_mul hFu_lip)
        have hsum_lip := LocallyLipschitzAtPt.sum (s := Finset.univ) fun r _ ↦ by
          let proj_r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) r
          have hpr_lip : LocallyLipschitzAtPt (fun u ↦ pFun u r) uStar :=
            (ContinuousLinearMap.locallyLipschitzAtPt proj_r (pFun uStar)).comp hp_lip
          have hhr_lip : LocallyLipschitzAtPt
              (fun u : U ↦ hessXUCoord (f k) (ddpRollout f x₀ u k.castSucc) (u k) r) uStar :=
            comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
              (yStar := (xStar k.castSucc, uStar k)) rfl
              (ContDiffAt.locallyLipschitzAtPt
                ((contDiff_hessXUCoord (hf k) r).contDiffAt
                  (x := (xStar k.castSucc, uStar k))))
              hzu_lip
          exact hpr_lip.smul_fun hhr_lip
        convert (hℓxu.add hquad_lip).add hsum_lip using 1
        ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
      have hQuu_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.2.2) uStar := by
        have hℓuu : LocallyLipschitzAtPt
            (fun u : U ↦ hessUU (ℓ k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              ((contDiff_hessUU (hℓ k)).contDiffAt (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hFu_lip : LocallyLipschitzAtPt
            (fun u : U ↦ jacU (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              (((contDiff_jacU (hf k)).of_le one_le_two).contDiffAt
                (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hquad_lip := ((hFu_lip.matrix_transpose.matrix_mul hS_succ).matrix_mul hFu_lip)
        have hsum_lip := LocallyLipschitzAtPt.sum (s := Finset.univ) fun r _ ↦ by
          let proj_r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) r
          have hpr_lip : LocallyLipschitzAtPt (fun u ↦ pFun u r) uStar :=
            (ContinuousLinearMap.locallyLipschitzAtPt proj_r (pFun uStar)).comp hp_lip
          have hhr_lip : LocallyLipschitzAtPt
              (fun u : U ↦ hessUUCoord (f k) (ddpRollout f x₀ u k.castSucc) (u k) r) uStar :=
            comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
              (yStar := (xStar k.castSucc, uStar k)) rfl
              (ContDiffAt.locallyLipschitzAtPt
                ((contDiff_hessUUCoord (hf k) r).contDiffAt
                  (x := (xStar k.castSucc, uStar k))))
              hzu_lip
          exact hpr_lip.smul_fun hhr_lip
        convert (hℓuu.add hquad_lip).add hsum_lip using 1
        ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
      have hinv_res := hQuu_lip.matrix_inv (hdet_star k)
      have hdet_ev : ∀ᶠ u in 𝓝 uStar, IsUnit (QFun u).2.2.2.2.2.det := by
        rcases hinv_res.1 with ⟨r_det, hr_det, hunit_ball⟩
        exact Metric.eventually_nhds_iff_ball.mpr
          ⟨r_det, hr_det, fun u hu ↦ hunit_ball u (mem_ball_iff_norm.mp hu)⟩
      have hQuu_inv_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.2.2⁻¹) uStar := hinv_res.2
      let KFun : U → Matrix (Fin s) (Fin n) ℝ := fun u ↦
        -(QFun u).2.2.2.2.2⁻¹ * (QFun u).2.2.2.2.1ᵀ
      have hK_lip : LocallyLipschitzAtPt KFun uStar :=
        (hQuu_inv_lip.neg).matrix_mul hQxu_lip.matrix_transpose
      have hQu_star : (QFun uStar).2.2.1 = 0 := by
        have hv_lam := rollout_adjoint_eq_backwardModels_v f ℓ ℓT x₀ uStar hstat k.succ
        have hp_star_lam : pFun uStar = ddpAdjoint f ℓ ℓT xStar uStar k.succ := by
          simp [pFun, hv_lam, xStar]
        have hQ_eq : (QFun uStar).2.2.1 = gradU (ℓ k) (xStar k.castSucc) (uStar k) +
            WithLp.toLp 2 ((jacU (f k) (xStar k.castSucc) (uStar k))ᵀ *ᵥ (pFun uStar).ofLp) := by
          dsimp only [QFun]
          rw [ddpSecondOrderExpand_def]
          simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
          dsimp only [pFun, xStar]
        rw [hQ_eq, hp_star_lam]
        exact hstat' k
      have hK_Qu_lin : HasSecondOrderLinearization
          (fun u ↦ WithLp.toLp 2 ((KFun u)ᵀ *ᵥ (QFun u).2.2.1.ofLp))
          ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar k) (hdet_star k))ᵀ).comp
            ((euclideanMatrixMulVecRightCLM (QStar k).2.2.2.2.1ᵀ).comp (Lx k.castSucc) +
              (euclideanMatrixMulVecRightCLM (QStar k).2.2.2.2.2).comp
                (ContinuousLinearMap.proj k)))
          uStar := by
        have hK_star_eq : KFun uStar = ddpGainK (QStar k) (hdet_star k) := by
          simp [KFun, ddpGainK_def, QFun, QStar, VStar, xStar]
        simpa only [hK_star_eq] using
          HasSecondOrderLinearization.euclidean_matrix_mulVec_of_zero_right
            hK_lip.matrix_transpose hQu_lin hQu_star
      refine ⟨?_, ?_⟩
      · have hv_cast_ev : (fun u : U ↦
            (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k.castSucc).2.1) =ᶠ[𝓝 uStar]
            fun u ↦ -(QFun u).2.1 - WithLp.toLp 2 ((KFun u)ᵀ *ᵥ (QFun u).2.2.1.ofLp) := by
          filter_upwards [hdet_ev] with u hu
          rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hu]
          dsimp only
          rw [ddpRiccatiStep_def, ddpGainK_def]
        have hv_lin : HasSecondOrderLinearization
            (fun u ↦ -(QFun u).2.1 - WithLp.toLp 2 ((KFun u)ᵀ *ᵥ (QFun u).2.2.1.ofLp))
            (-(euclideanMatrixMulVecRightCLM (VStar k.castSucc).2.2).comp (Lx k.castSucc))
            uStar := by
          convert (hQx_lin.neg).sub hK_Qu_lin using 1
          ext dw i
          have htr_ℓ : (hessXU (ℓ k) (xStar k.castSucc) (uStar k))ᵀ =
              hessUX (ℓ k) (xStar k.castSucc) (uStar k) :=
            transpose_hessXU_eq_hessUX (hℓ k) (xStar k.castSucc) (uStar k)
          have hVStar_cast : (VStar k.castSucc).2.2 =
              (QStar k).2.2.2.1 + (QStar k).2.2.2.2.1 * ddpGainK (QStar k) (hdet_star k) := by
            dsimp only [VStar]
            rw [ddpBackwardModels_castSucc,
              ddpBackwardStep_of_isUnit _ _ _ _ _ _ (hdet_star k)]
            dsimp only
            rw [ddpRiccatiStep_def]
          have hQuu_K : (QStar k).2.2.2.2.2 * ddpGainK (QStar k) (hdet_star k) =
              -(QStar k).2.2.2.2.1ᵀ := by
            calc (QStar k).2.2.2.2.2 * ddpGainK (QStar k) (hdet_star k)
                = -((QStar k).2.2.2.2.2 * (QStar k).2.2.2.2.2⁻¹ * (QStar k).2.2.2.2.1ᵀ) := by
                  simp [ddpGainK_def, Matrix.mul_assoc]
              _ = -(QStar k).2.2.2.2.1ᵀ := by
                  rw [Matrix.mul_nonsing_inv (QStar k).2.2.2.2.2 (hdet_star k), Matrix.one_mul]
          have hKT_Quu : (ddpGainK (QStar k) (hdet_star k))ᵀ * (QStar k).2.2.2.2.2 =
              -(QStar k).2.2.2.2.1 := by
            have hQuu_symm : (QStar k).2.2.2.2.2.IsSymm :=
              Matrix.isHermitian_iff_isSymm.mp (hQuu_pd k).isHermitian
            calc (ddpGainK (QStar k) (hdet_star k))ᵀ * (QStar k).2.2.2.2.2
                = ((QStar k).2.2.2.2.2 * ddpGainK (QStar k) (hdet_star k))ᵀ := by
                  rw [Matrix.transpose_mul, hQuu_symm]
              _ = (-(QStar k).2.2.2.2.1ᵀ)ᵀ := by rw [hQuu_K]
              _ = -(QStar k).2.2.2.2.1 := by rw [Matrix.transpose_neg, Matrix.transpose_transpose]
          have hKT_QxuT : (ddpGainK (QStar k) (hdet_star k))ᵀ * (QStar k).2.2.2.2.1ᵀ =
              (QStar k).2.2.2.2.1 * ddpGainK (QStar k) (hdet_star k) := by
            have hinv_symm : (QStar k).2.2.2.2.2⁻¹.IsSymm := by
              rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]
              exact congrArg (·⁻¹) (Matrix.isHermitian_iff_isSymm.mp (hQuu_pd k).isHermitian)
            calc (ddpGainK (QStar k) (hdet_star k))ᵀ * (QStar k).2.2.2.2.1ᵀ
                = (-((QStar k).2.2.2.2.2⁻¹ * (QStar k).2.2.2.2.1ᵀ))ᵀ *
                    (QStar k).2.2.2.2.1ᵀ := by
                  simp [ddpGainK_def]
              _ = (QStar k).2.2.2.2.1 * (-((QStar k).2.2.2.2.2⁻¹ * (QStar k).2.2.2.2.1ᵀ)) := by
                  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
                    hinv_symm, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
              _ = (QStar k).2.2.2.2.1 * ddpGainK (QStar k) (hdet_star k) := by simp [ddpGainK_def]
          have hKT_Quu_vec : ∀ v : EuclideanSpace ℝ (Fin s),
              ((ddpGainK (QStar k) (hdet_star k))ᵀ *ᵥ ((QStar k).2.2.2.2.2 *ᵥ v.ofLp)) i =
                (-(QStar k).2.2.2.2.1 *ᵥ v.ofLp) i := by
            intro v; rw [Matrix.mulVec_mulVec, hKT_Quu]
          have hKT_QxuT_vec : ∀ w : EuclideanSpace ℝ (Fin n),
              ((ddpGainK (QStar k) (hdet_star k))ᵀ *ᵥ ((QStar k).2.2.2.2.1ᵀ *ᵥ w.ofLp)) i =
                (((QStar k).2.2.2.2.1 * ddpGainK (QStar k) (hdet_star k)) *ᵥ w.ofLp) i := by
            intro w; rw [Matrix.mulVec_mulVec, hKT_QxuT]
          rw [hVStar_cast, hLx_succ k]
          simp only [neg_apply, sub_apply, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            euclideanMatrixMulVecRightCLM_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
            WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
          rw [hKT_Quu_vec, hKT_QxuT_vec]
          simp only [QStar, VStar, xStar, pFun, ddpSecondOrderExpand_def,
            QuadraticValueModel.v_def, QuadraticValueModel.S_def, Matrix.add_mulVec,
            Matrix.mulVec_add, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.sum_mulVec,
            Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul,
            PiLp.add_apply, FunLike.coe_sum, smul_apply]
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            euclideanMatrixMulVecRightCLM_apply, PiLp.add_apply, mul_add, add_mul,
            Finset.sum_add_distrib]
          ring
        exact hv_lin.congr_of_eventuallyEq hv_cast_ev
      · have hℓxx : LocallyLipschitzAtPt
            (fun u : U ↦ hessXX (ℓ k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              ((contDiff_hessXX (hℓ k)).contDiffAt (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hFx_lip : LocallyLipschitzAtPt
            (fun u : U ↦ jacX (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              (((contDiff_jacX (hf k)).of_le one_le_two).contDiffAt
                (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        have hquad_lip := ((hFx_lip.matrix_transpose.matrix_mul hS_succ).matrix_mul hFx_lip)
        have hsum_lip := LocallyLipschitzAtPt.sum (s := Finset.univ) fun r _ ↦ by
          let proj_r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) r
          have hpr_lip : LocallyLipschitzAtPt (fun u ↦ pFun u r) uStar :=
            (ContinuousLinearMap.locallyLipschitzAtPt proj_r (pFun uStar)).comp hp_lip
          have hhr_lip : LocallyLipschitzAtPt
              (fun u : U ↦ hessXXCoord (f k) (ddpRollout f x₀ u k.castSucc) (u k) r) uStar :=
            comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
              (yStar := (xStar k.castSucc, uStar k)) rfl
              (ContDiffAt.locallyLipschitzAtPt
                ((contDiff_hessXXCoord (hf k) r).contDiffAt
                  (x := (xStar k.castSucc, uStar k))))
              hzu_lip
          exact hpr_lip.smul_fun hhr_lip
        have hQxx_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.1) uStar := by
          convert (hℓxx.add hquad_lip).add hsum_lip using 1
          ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
        have hS_cast_ev : (fun u : U ↦
            (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k.castSucc).2.2) =ᶠ[𝓝 uStar]
            fun u ↦ (QFun u).2.2.2.1 + (QFun u).2.2.2.2.1 * KFun u := by
          filter_upwards [hdet_ev] with u hu
          rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hu]
          dsimp only
          rw [ddpRiccatiStep_def, ddpGainK_def]
        exact (hQxx_lip.add (hQxu_lip.matrix_mul hK_lip)).congr_of_eventuallyEq hS_cast_ev
  -- Step 3: Gain linearizations `Ld k` and local Lipschitzness of `K_k(u)` for every `k : Fin N`.
  have hgains_lin : ∀ k : Fin N,
      HasSecondOrderLinearization
        (fun u : U ↦ (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).1)
        ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar k) (hdet_star k))).comp
          (Lx k.castSucc) - ContinuousLinearMap.proj k) uStar ∧
      LocallyLipschitzAtPt
        (fun u : U ↦ (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).2) uStar := by
    intro k
    obtain ⟨hv_succ, hS_succ⟩ := hback k.succ
    have hx_cast := hroll_lin k.castSucc
    have hu_k := ContinuousLinearMap.hasSecondOrderLinearization
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) k) uStar
    have hzu := hx_cast.prodMk hu_k
    have hzu_lip := hzu.locallyLipschitzAtPt
    let pFun : U → EuclideanSpace ℝ (Fin n) := fun u ↦
      let x := ddpRollout f x₀ u
      let VNext : QuadraticValueModel n := ddpBackwardModels f ℓ ℓT x u k.succ
      (-VNext.2.1) + WithLp.toLp 2 (VNext.2.2 *ᵥ (f k (x k.castSucc) (u k) - x k.succ).ofLp)
    have hp_eq : pFun = fun u ↦
        -(ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ u) u k.succ).2.1 := by
      ext u; simp [pFun]
    have hp_lin : HasSecondOrderLinearization pFun
        ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) uStar := by
      rw [hp_eq]; simpa using hv_succ.neg
    have hp_lip := hp_lin.locallyLipschitzAtPt
    let QFun : U → QuadraticActionValueModel n s := fun u ↦
      let x := ddpRollout f x₀ u
      ddpSecondOrderExpand (f k) (ℓ k) (ddpBackwardModels f ℓ ℓT x u k.succ)
        (x k.castSucc) (u k) (x k.succ)
    have hQu_lin_raw : HasSecondOrderLinearization (fun u ↦ (QFun u).2.2.1)
        (((euclideanMatrixMulVecRightCLM (hessUX (ℓ k) (xStar k.castSucc) (uStar k))).comp
            (ContinuousLinearMap.fst ℝ _ _) +
          (euclideanMatrixMulVecRightCLM (hessUU (ℓ k) (xStar k.castSucc) (uStar k))).comp
            (ContinuousLinearMap.snd ℝ _ _)).comp
            (Lx k.castSucc |>.prod (ContinuousLinearMap.proj k)) +
          ((euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))ᵀ).comp
            ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) +
          ∑ r : Fin n, (pFun uStar r) •
            ((euclideanMatrixMulVecRightCLM
                (hessXUCoord (f k) (xStar k.castSucc) (uStar k) r)ᵀ).comp (Lx k.castSucc) +
              (euclideanMatrixMulVecRightCLM
                (hessUUCoord (f k) (xStar k.castSucc) (uStar k) r)).comp
                (ContinuousLinearMap.proj k))))
        uStar := by
      have h1 := comp_lin_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
        (yStar := (xStar k.castSucc, uStar k)) rfl
        (hasSecondOrderLinearization_gradU (hℓ k) (xStar k.castSucc) (uStar k)) hzu
      have h2 := hasSecondOrderLinearization_jacU_transpose_mulVec (hf k) hx_cast hu_k hp_lin
      have h2' : HasSecondOrderLinearization
          (fun w ↦ WithLp.toLp 2 ((jacU (f k) (ddpRollout f x₀ w k.castSucc) (w k))ᵀ *ᵥ
            (pFun w).ofLp))
          ((euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))ᵀ).comp
            ((euclideanMatrixMulVecRightCLM (VStar k.succ).2.2).comp (Lx k.succ)) +
          ∑ r : Fin n, (pFun uStar r) •
            ((euclideanMatrixMulVecRightCLM
                (hessXUCoord (f k) (xStar k.castSucc) (uStar k) r)ᵀ).comp (Lx k.castSucc) +
              (euclideanMatrixMulVecRightCLM
                (hessUUCoord (f k) (xStar k.castSucc) (uStar k) r)).comp
                (ContinuousLinearMap.proj k))) uStar := h2
      convert h1.add h2' using 1
      ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
    have hQu_lin : HasSecondOrderLinearization (fun u ↦ (QFun u).2.2.1)
        ((euclideanMatrixMulVecRightCLM (QStar k).2.2.2.2.1ᵀ).comp (Lx k.castSucc) +
          (euclideanMatrixMulVecRightCLM (QStar k).2.2.2.2.2).comp (ContinuousLinearMap.proj k))
        uStar := by
      convert hQu_lin_raw using 1
      ext dw j
      have htr_ℓ : (hessXU (ℓ k) (xStar k.castSucc) (uStar k))ᵀ =
          hessUX (ℓ k) (xStar k.castSucc) (uStar k) :=
        transpose_hessXU_eq_hessUX (hℓ k) (xStar k.castSucc) (uStar k)
      have hS_symm_k : (VStar k.succ).2.2.IsSymm := hVStar_symm k.succ
      rw [hLx_succ k]
      simp only [QStar, VStar, xStar, pFun, ddpSecondOrderExpand_def,
        QuadraticValueModel.v_def, QuadraticValueModel.S_def, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
        Matrix.transpose_smul, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mul_assoc,
        Matrix.mulVec_mulVec, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', FunLike.coe_sum, Finset.sum_apply, smul_apply,
        euclideanMatrixMulVecRightCLM_apply, WithLp.ofLp_add, WithLp.ofLp_sum,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, htr_ℓ, hS_symm_k.eq]
      simp only [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
      ring
    have hQxu_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.2.1) uStar := by
      have hℓxu : LocallyLipschitzAtPt
          (fun u : U ↦ hessXU (ℓ k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
        comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (ContDiffAt.locallyLipschitzAtPt
            ((contDiff_hessXU (hℓ k)).contDiffAt (x := (xStar k.castSucc, uStar k))))
          hzu_lip
      have hFx_lip : LocallyLipschitzAtPt
          (fun u : U ↦ jacX (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
        comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (ContDiffAt.locallyLipschitzAtPt
            (((contDiff_jacX (hf k)).of_le one_le_two).contDiffAt
              (x := (xStar k.castSucc, uStar k))))
          hzu_lip
      have hFu_lip : LocallyLipschitzAtPt
          (fun u : U ↦ jacU (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
        comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (ContDiffAt.locallyLipschitzAtPt
            (((contDiff_jacU (hf k)).of_le one_le_two).contDiffAt
              (x := (xStar k.castSucc, uStar k))))
          hzu_lip
      have hquad_lip := ((hFx_lip.matrix_transpose.matrix_mul hS_succ).matrix_mul hFu_lip)
      have hsum_lip := LocallyLipschitzAtPt.sum (s := Finset.univ) fun r _ ↦ by
        let proj_r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) r
        have hpr_lip : LocallyLipschitzAtPt (fun u ↦ pFun u r) uStar :=
          (ContinuousLinearMap.locallyLipschitzAtPt proj_r (pFun uStar)).comp hp_lip
        have hhr_lip : LocallyLipschitzAtPt
            (fun u : U ↦ hessXUCoord (f k) (ddpRollout f x₀ u k.castSucc) (u k) r) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              ((contDiff_hessXUCoord (hf k) r).contDiffAt
                (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        exact hpr_lip.smul_fun hhr_lip
      convert (hℓxu.add hquad_lip).add hsum_lip using 1
      ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
    have hQuu_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.2.2) uStar := by
      have hℓuu : LocallyLipschitzAtPt
          (fun u : U ↦ hessUU (ℓ k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
        comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (ContDiffAt.locallyLipschitzAtPt
            ((contDiff_hessUU (hℓ k)).contDiffAt (x := (xStar k.castSucc, uStar k))))
          hzu_lip
      have hFu_lip : LocallyLipschitzAtPt
          (fun u : U ↦ jacU (f k) (ddpRollout f x₀ u k.castSucc) (u k)) uStar :=
        comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
          (yStar := (xStar k.castSucc, uStar k)) rfl
          (ContDiffAt.locallyLipschitzAtPt
            (((contDiff_jacU (hf k)).of_le one_le_two).contDiffAt
              (x := (xStar k.castSucc, uStar k))))
          hzu_lip
      have hquad_lip := ((hFu_lip.matrix_transpose.matrix_mul hS_succ).matrix_mul hFu_lip)
      have hsum_lip := LocallyLipschitzAtPt.sum (s := Finset.univ) fun r _ ↦ by
        let proj_r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) r
        have hpr_lip : LocallyLipschitzAtPt (fun u ↦ pFun u r) uStar :=
          (ContinuousLinearMap.locallyLipschitzAtPt proj_r (pFun uStar)).comp hp_lip
        have hhr_lip : LocallyLipschitzAtPt
            (fun u : U ↦ hessUUCoord (f k) (ddpRollout f x₀ u k.castSucc) (u k) r) uStar :=
          comp_lip_congr (h := fun u : U ↦ (ddpRollout f x₀ u k.castSucc, u k))
            (yStar := (xStar k.castSucc, uStar k)) rfl
            (ContDiffAt.locallyLipschitzAtPt
              ((contDiff_hessUUCoord (hf k) r).contDiffAt
                (x := (xStar k.castSucc, uStar k))))
            hzu_lip
        exact hpr_lip.smul_fun hhr_lip
      convert (hℓuu.add hquad_lip).add hsum_lip using 1
      ext u; simp [QFun, ddpSecondOrderExpand_def, pFun]
    have hinv_res := hQuu_lip.matrix_inv (hdet_star k)
    have hdet_ev : ∀ᶠ u in 𝓝 uStar, IsUnit (QFun u).2.2.2.2.2.det := by
      rcases hinv_res.1 with ⟨r_det, hr_det, hunit_ball⟩
      exact Metric.eventually_nhds_iff_ball.mpr
        ⟨r_det, hr_det, fun u hu ↦ hunit_ball u (mem_ball_iff_norm.mp hu)⟩
    have hQuu_inv_lip : LocallyLipschitzAtPt (fun u ↦ (QFun u).2.2.2.2.2⁻¹) uStar := hinv_res.2
    let KFun : U → Matrix (Fin s) (Fin n) ℝ := fun u ↦
      -(QFun u).2.2.2.2.2⁻¹ * (QFun u).2.2.2.2.1ᵀ
    have hK_lip : LocallyLipschitzAtPt KFun uStar :=
      (hQuu_inv_lip.neg).matrix_mul hQxu_lip.matrix_transpose
    have hQu_star : (QFun uStar).2.2.1 = 0 := by
      have hv_lam := rollout_adjoint_eq_backwardModels_v f ℓ ℓT x₀ uStar hstat k.succ
      have hp_star_lam : pFun uStar = ddpAdjoint f ℓ ℓT xStar uStar k.succ := by
        simp [pFun, hv_lam, xStar]
      have hQ_eq : (QFun uStar).2.2.1 = gradU (ℓ k) (xStar k.castSucc) (uStar k) +
          WithLp.toLp 2 ((jacU (f k) (xStar k.castSucc) (uStar k))ᵀ *ᵥ (pFun uStar).ofLp) := by
        dsimp only [QFun]
        rw [ddpSecondOrderExpand_def]
        simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
        dsimp only [pFun, xStar]
      rw [hQ_eq, hp_star_lam]
      exact hstat' k
    have hd_lin := HasSecondOrderLinearization.euclidean_matrix_mulVec_of_zero_right
      hQuu_inv_lip.neg hQu_lin hQu_star
    refine ⟨?_, ?_⟩
    · have hd_ev : (fun u : U ↦ (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).1) =ᶠ[𝓝 uStar]
          fun u ↦ WithLp.toLp 2 ((-(QFun u).2.2.2.2.2⁻¹) *ᵥ (QFun u).2.2.1.ofLp) := by
        filter_upwards [hdet_ev] with u hu
        rw [ddpBackwardGains_def, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hu]
        dsimp only
        rw [ddpGainD_def]
        ext i; simp [QFun, Matrix.neg_mulVec]
      have hd_lin' : HasSecondOrderLinearization
          (fun u ↦ WithLp.toLp 2 ((-(QFun u).2.2.2.2.2⁻¹) *ᵥ (QFun u).2.2.1.ofLp))
          ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar k) (hdet_star k))).comp
            (Lx k.castSucc) - ContinuousLinearMap.proj k) uStar := by
        convert hd_lin using 1
        ext dw j
        have hinv_cancel : (QStar k).2.2.2.2.2⁻¹ * (QStar k).2.2.2.2.2 = 1 :=
          Matrix.nonsing_inv_mul (QStar k).2.2.2.2.2 (hdet_star k)
        have hQFun_star : (QFun uStar).2.2.2.2.2 = (QStar k).2.2.2.2.2 := by
          dsimp only [QFun, QStar, VStar, xStar]
        simp only [hQFun_star, ddpGainK_def, sub_apply, ContinuousLinearMap.comp_apply, add_apply,
          euclideanMatrixMulVecRightCLM_apply, WithLp.ofLp_add, WithLp.ofLp_toLp, PiLp.sub_apply,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply,
          Matrix.neg_mul, hinv_cancel, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
        ring
      exact hd_lin'.congr_of_eventuallyEq hd_ev
    · have hK_ev :
          (fun u : U ↦ (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).2) =ᶠ[𝓝 uStar]
            KFun := by
        filter_upwards [hdet_ev] with u hu
        rw [ddpBackwardGains_def, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hu]
        dsimp only
        rw [ddpGainK_def]
      exact hK_lip.congr_of_eventuallyEq hK_ev
  -- Step 4: Forward induction showing `xNew_m` and `uNew_k` have linearization `0` at `uStar`.
  have hfix : ddpStep f ℓ ℓT x₀ uStar = uStar :=
    ddpStep_eq_self_of_stationary f ℓ ℓT x₀ uStar hstat
  have hfwd : ∀ m : ℕ, ∀ hm : m ≤ N,
      HasSecondOrderLinearization
        (fun u : U ↦ ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) ⟨m, Nat.lt_succ_of_le hm⟩)
        0 uStar := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0]
      exact (hasSecondOrderLinearization_const x₀ uStar).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ ddpRollout_zero f x₀ (ddpStep f ℓ ℓT x₀ u))
    | succ m ih =>
      intro hm
      let k : Fin N := ⟨m, hm⟩
      have hcast : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) = k.succ := rfl
      rw [hcast]
      have hxNew_prev : HasSecondOrderLinearization
          (fun u : U ↦ ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) k.castSucc) 0 uStar :=
        ih (Nat.le_of_succ_le hm)
      obtain ⟨hd_lin, hK_lip⟩ := hgains_lin k
      have hdiff_lin : HasSecondOrderLinearization
          (fun u : U ↦ ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) k.castSucc -
            ddpRollout f x₀ u k.castSucc)
          (0 - Lx k.castSucc) uStar :=
        hxNew_prev.sub (hroll_lin k.castSucc)
      have hdiff_star : ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ uStar) k.castSucc -
          ddpRollout f x₀ uStar k.castSucc = 0 := by
        rw [hfix, sub_self]
      have hfb_lin : HasSecondOrderLinearization
          (fun u : U ↦
            WithLp.toLp 2 ((ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).2 *ᵥ
              (ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) k.castSucc -
                ddpRollout f x₀ u k.castSucc).ofLp))
          ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar k) (hdet_star k))).comp
            (0 - Lx k.castSucc))
          uStar := by
        have h := HasSecondOrderLinearization.euclidean_matrix_mulVec_of_zero_right
          hK_lip hdiff_lin hdiff_star
        have hK_star : (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ uStar) uStar k).2 =
            ddpGainK (QStar k) (hdet_star k) := by
          rw [ddpBackwardGains_def, ddpBackwardStep_of_isUnit _ _ _ _ _ _ (hdet_star k)]
        exact hK_star ▸ h
      have huNew_k_lin : HasSecondOrderLinearization
          (fun u : U ↦ ddpStep f ℓ ℓT x₀ u k) 0 uStar := by
        have huNew_eq : (fun u : U ↦ ddpStep f ℓ ℓT x₀ u k) =
            fun u : U ↦
              u k + (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).1 +
                WithLp.toLp 2 ((ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u k).2 *ᵥ
                  (ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) k.castSucc -
                    ddpRollout f x₀ u k.castSucc).ofLp) := by
          ext u
          rw [ddpStep_def]
          exact congr_arg (fun w : EuclideanSpace ℝ (Fin s) ↦ w.ofLp _)
            (ddpForwardControls_apply f x₀ (ddpRollout f x₀ u) u
              (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u) k)
        have hu_k := ContinuousLinearMap.hasSecondOrderLinearization
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
            (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) k) uStar
        have hzero :
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
              (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) k +
              ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar k) (hdet_star k))).comp
                (Lx k.castSucc) - ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
                  (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) k) +
              (euclideanMatrixMulVecRightCLM (ddpGainK (QStar k) (hdet_star k))).comp
                (0 - Lx k.castSucc) = 0 := by
          ext dw j
          simp only [zero_apply, add_apply, sub_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            neg_apply, euclideanMatrixMulVecRightCLM_apply, PiLp.zero_apply,
            PiLp.add_apply, PiLp.sub_apply, zero_sub, WithLp.ofLp_neg,
            Matrix.mulVec_neg, Pi.neg_apply]
          ring
        rw [huNew_eq, ← hzero]
        exact (hu_k.add hd_lin).add hfb_lin
      have hf_comp := comp_lin_congr
        (h := fun u : U ↦ (ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) k.castSucc,
          ddpStep f ℓ ℓT x₀ u k))
        (yStar := (xStar k.castSucc, uStar k))
        (by simp [hfix, xStar])
        (hasSecondOrderLinearization_f_apply (hf k) (xStar k.castSucc) (uStar k))
        (hxNew_prev.prodMk huNew_k_lin)
      have hlin_zero :
          ((euclideanMatrixMulVecRightCLM (jacX (f k) (xStar k.castSucc) (uStar k))).comp
              (ContinuousLinearMap.fst ℝ _ _) +
            (euclideanMatrixMulVecRightCLM (jacU (f k) (xStar k.castSucc) (uStar k))).comp
              (ContinuousLinearMap.snd ℝ _ _)).comp
              ((0 : U →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
                (0 : U →L[ℝ] EuclideanSpace ℝ (Fin s))) = 0 := by
        ext dw i; simp
      rw [hlin_zero] at hf_comp
      exact hf_comp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        simp [ddpRollout_succ])
  -- Step 5: Assemble `HasSecondOrderLinearization (ddpStep f ℓ ℓT x₀) 0 uStar` across `k : Fin N`.
  have hstep_lin : HasSecondOrderLinearization (ddpStep f ℓ ℓT x₀) 0 uStar := by
    rw [hasSecondOrderLinearization_pi_iff]
    intro k
    rcases k with ⟨m, hm⟩
    let kf : Fin N := ⟨m, hm⟩
    have hxNew_prev := hfwd m (Nat.le_of_lt hm)
    obtain ⟨hd_lin, hK_lip⟩ := hgains_lin kf
    have hdiff_lin : HasSecondOrderLinearization
        (fun u : U ↦ ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) kf.castSucc -
          ddpRollout f x₀ u kf.castSucc)
        (0 - Lx kf.castSucc) uStar :=
      hxNew_prev.sub (hroll_lin kf.castSucc)
    have hdiff_star : ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ uStar) kf.castSucc -
        ddpRollout f x₀ uStar kf.castSucc = 0 := by
      rw [hfix, sub_self]
    have hfb_lin : HasSecondOrderLinearization
        (fun u : U ↦
          WithLp.toLp 2 ((ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u kf).2 *ᵥ
            (ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) kf.castSucc -
              ddpRollout f x₀ u kf.castSucc).ofLp))
        ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar kf) (hdet_star kf))).comp
          (0 - Lx kf.castSucc))
        uStar := by
      have h := HasSecondOrderLinearization.euclidean_matrix_mulVec_of_zero_right
        hK_lip hdiff_lin hdiff_star
      have hK_star : (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ uStar) uStar kf).2 =
          ddpGainK (QStar kf) (hdet_star kf) := by
        rw [ddpBackwardGains_def, ddpBackwardStep_of_isUnit _ _ _ _ _ _ (hdet_star kf)]
      exact hK_star ▸ h
    have huNew_eq : (fun u : U ↦ ddpStep f ℓ ℓT x₀ u kf) =
        fun u : U ↦
          u kf + (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u kf).1 +
            WithLp.toLp 2 ((ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u kf).2 *ᵥ
              (ddpRollout f x₀ (ddpStep f ℓ ℓT x₀ u) kf.castSucc -
                ddpRollout f x₀ u kf.castSucc).ofLp) := by
      ext u
      rw [ddpStep_def]
      exact congr_arg (fun w : EuclideanSpace ℝ (Fin s) ↦ w.ofLp _)
        (ddpForwardControls_apply f x₀ (ddpRollout f x₀ u) u
          (ddpBackwardGains f ℓ ℓT (ddpRollout f x₀ u) u) kf)
    have hu_k := ContinuousLinearMap.hasSecondOrderLinearization
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) kf) uStar
    have hzero :
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
          (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) kf +
          ((euclideanMatrixMulVecRightCLM (ddpGainK (QStar kf) (hdet_star kf))).comp
            (Lx kf.castSucc) - ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
              (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) kf) +
          (euclideanMatrixMulVecRightCLM (ddpGainK (QStar kf) (hdet_star kf))).comp
            (0 - Lx kf.castSucc) =
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
          (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin s)) kf).comp (0 : U →L[ℝ] U) := by
      ext dw j
      simp only [ContinuousLinearMap.comp_zero, zero_apply, add_apply,
        sub_apply, ContinuousLinearMap.comp_apply,
        neg_apply, euclideanMatrixMulVecRightCLM_apply, PiLp.zero_apply,
        PiLp.add_apply, PiLp.sub_apply, zero_sub, WithLp.ofLp_neg,
        Matrix.mulVec_neg, Pi.neg_apply]
      ring
    rw [huNew_eq, ← hzero]
    exact (hu_k.add hd_lin).add hfb_lin
  exact hstep_lin.exists_quadratic_convergence_of_mem_nhds hfix hD

end MainTheorem

/-! ### Non-degenerate two-stage nonlinear DDP witness -/

section Witness

/-- Non-degenerate two-stage (`N = 2, n = 1, s = 1`) nonlinear DDP witness with
`f_k(x, u) = x + u + (1/4) sin(u)`, `ℓ_k(x, u) = (1/2) x² + (1/2) u² + (1/12) u⁴`,
`ℓ_2(x) = (1/2) x²`, `x₀ = 0`, `u^* = 0`, and `D = Set.univ`, demonstrating that every hypothesis
of `Optimization.ddp_local_quadratic_convergence` holds jointly on a nonlinear multi-stage
problem. -/
theorem ddp_nonlinear_two_stage_witness :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ x u ↦ WithLp.toLp 2 fun _ ↦ x 0 + u 0 + (1 / 4 : ℝ) * Real.sin (u 0)
    let ℓ : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x u ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (u 0) ^ 2 + (1 / 12 : ℝ) * (u 0) ^ 4
    let ℓT : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let uStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∀ k : Fin 2, ContDiff ℝ 3 (Function.uncurry (f k))) ∧
    (∀ k : Fin 2, ContDiff ℝ 3 (Function.uncurry (ℓ k))) ∧
    ContDiff ℝ 3 ℓT ∧
    ddpStageStationary f ℓ ℓT x₀ uStar ∧
    (∀ k : Fin 2,
      (ddpSecondOrderExpand (f k) (ℓ k)
        (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar k.succ)
        (ddpRollout f x₀ uStar k.castSucc) (uStar k)
        (ddpRollout f x₀ uStar k.succ)).2.2.2.2.2.PosDef) ∧
    (∃ δ > 0, ∃ c > 0, ∀ u₀ : Fin 2 → EuclideanSpace ℝ (Fin 1), ‖u₀ - uStar‖ < δ →
      (∀ i : ℕ, ‖(ddpStep f ℓ ℓT x₀)^[i + 1] u₀ - uStar‖ ≤
        c * ‖(ddpStep f ℓ ℓT x₀)^[i] u₀ - uStar‖ ^ 2) ∧
      Tendsto (fun i ↦ (ddpStep f ℓ ℓT x₀)^[i] u₀) atTop (𝓝 uStar)) := by
  intro f ℓ ℓT x₀ uStar
  let px : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hf : ∀ k : Fin 2, ContDiff ℝ 3 (Function.uncurry (f k)) := by
    intro _
    let e_inv : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
    refine e_inv.contDiff.comp (contDiff_pi.mpr fun _ ↦ ?_)
    have h1 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        px z.1 + px z.2) :=
      (px.contDiff.comp contDiff_fst).add (px.contDiff.comp contDiff_snd)
    have h2 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 4 : ℝ) * Real.sin (px z.2)) :=
      contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp (px.contDiff.comp contDiff_snd))
    exact h1.add h2
  have hℓ : ∀ k : Fin 2, ContDiff ℝ 3 (Function.uncurry (ℓ k)) := by
    intro _
    have hx2 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (px z.1) ^ 2) :=
      contDiff_const.mul ((px.contDiff.comp contDiff_fst).pow 2)
    have hu2 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (px z.2) ^ 2) :=
      contDiff_const.mul ((px.contDiff.comp contDiff_snd).pow 2)
    have hu4 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 12 : ℝ) * (px z.2) ^ 4) :=
      contDiff_const.mul ((px.contDiff.comp contDiff_snd).pow 4)
    exact (hx2.add hu2).add hu4
  have hℓT : ContDiff ℝ 3 ℓT := contDiff_const.mul (px.contDiff.pow 2)
  have hxStar : ∀ m : Fin 3, ddpRollout f x₀ uStar m = 0 := by
    intro m; rcases m with ⟨m, hm⟩
    induction m with
    | zero =>
      rw [show (⟨0, hm⟩ : Fin 3) = 0 from rfl, ddpRollout_zero]
    | succ m ih =>
      let k : Fin 2 := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hcast : (⟨m + 1, hm⟩ : Fin 3) = k.succ := rfl
      rw [hcast, ddpRollout_succ]
      have hprev : ddpRollout f x₀ uStar k.castSucc = 0 := ih (Nat.lt_of_succ_lt hm)
      rw [hprev]
      ext i; fin_cases i; simp [f, uStar]
  have hgrad_ℓT_zero : eucGrad ℓT 0 = 0 := by
    rw [eucGrad_eq_clm_fderiv]
    ext i; fin_cases i
    have hd : HasFDerivAt ℓT (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      have hpx := px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
      simpa [ℓT, px] using (hpx.pow 2).const_mul (1 / 2 : ℝ)
    simp [hd.fderiv]
  have hgradX_ℓ_zero : ∀ k : Fin 2, gradX (ℓ k) 0 0 = 0 := by
    intro k
    rw [gradX_def, eucGrad_eq_clm_fderiv]
    ext i; fin_cases i
    have hd : HasFDerivAt (fun y ↦ ℓ k y 0) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      have hpx := px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
      simpa [ℓ, px] using (hpx.pow 2).const_mul (1 / 2 : ℝ)
    simp [hd.fderiv]
  have hgradU_ℓ_zero : ∀ k : Fin 2, gradU (ℓ k) 0 0 = 0 := by
    intro k
    rw [gradU_def, eucGrad_eq_clm_fderiv]
    ext i; fin_cases i
    have hd : HasFDerivAt (fun v ↦ ℓ k 0 v) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      have hpx := px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
      have hsq := (hpx.pow 2).const_mul (1 / 2 : ℝ)
      have hqd := (hpx.pow 4).const_mul (1 / 12 : ℝ)
      have hadd := hsq.add hqd
      refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_) |>.congr_fderiv ?_
      · simp [ℓ, px]
      · ext dw; simp [px]
    simp [hd.fderiv]
  have hlam_zero : ∀ m : Fin 3, ddpAdjoint f ℓ ℓT (ddpRollout f x₀ uStar) uStar m = 0 := by
    refine Fin.reverseInduction (motive := fun m ↦
      ddpAdjoint f ℓ ℓT (ddpRollout f x₀ uStar) uStar m = 0) ?_ ?_
    · rw [ddpAdjoint_last, hxStar (Fin.last 2), hgrad_ℓT_zero]
    · intro k ih
      rw [ddpAdjoint_castSucc, hxStar k.castSucc, ih]
      simp [uStar, hgradX_ℓ_zero k]
  have hstat : ddpStageStationary f ℓ ℓT x₀ uStar := by
    rw [ddpStageStationary_def]
    dsimp only
    intro k
    rw [hxStar k.castSucc, hlam_zero k.succ]
    simp [uStar, hgradU_ℓ_zero k]
  have hhess_ℓT : eucHess ℓT 0 = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [eucHess_apply]
    have hfderiv : fderiv ℝ ℓT = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) • px := by
      funext x
      have hd : HasFDerivAt ℓT ((x 0) • px) x := by
        have hpx := px.hasFDerivAt (x := x)
        refine ((hpx.pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp [ℓT, px]) |>.congr_fderiv ?_
        ext dw
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, px, PiLp.proj_apply]
        norm_num
        ring
      exact hd.fderiv
    rw [hfderiv]
    have hd2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) • px)
        (px.smulRight px) (0 : EuclideanSpace ℝ (Fin 1)) :=
      (px.hasFDerivAt).smul_const px
    rw [hd2.fderiv]; simp [px]
  have hhessUU_ℓ : ∀ k : Fin 2, hessUU (ℓ k) 0 0 = 1 := by
    intro k; ext i j; fin_cases i; fin_cases j
    rw [hessUU_def, eucHess_apply]
    let gU : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun v ↦ (1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 12 : ℝ) * (v 0) ^ 4
    have hgU_eq : (fun v ↦ ℓ k 0 v) = gU := by ext v; simp [ℓ, gU]
    rw [hgU_eq]
    have hfderiv : fderiv ℝ gU = fun v : EuclideanSpace ℝ (Fin 1) ↦
        (v 0 + (1 / 3 : ℝ) * (v 0) ^ 3) • px := by
      funext v
      have hd : HasFDerivAt gU ((v 0 + (1 / 3 : ℝ) * (v 0) ^ 3) • px) v := by
        have hpx := px.hasFDerivAt (x := v)
        refine (((hpx.pow 2).const_mul (1 / 2 : ℝ)).add
          ((hpx.pow 4).const_mul (1 / 12 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp [gU, px]) |>.congr_fderiv ?_
        ext dw
        simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, px,
          PiLp.proj_apply]
        norm_num
        ring
      exact hd.fderiv
    rw [hfderiv]
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 + (1 / 3 : ℝ) * (v 0) ^ 3)
        px (0 : EuclideanSpace ℝ (Fin 1)) := by
      have hpx := px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
      have hpow := (hpx.pow 3).const_mul (1 / 3 : ℝ)
      refine (hpx.add hpow).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [px]) |>.congr_fderiv ?_
      ext dw; simp [px]
    have hd2 := h1.smul_const px
    rw [hd2.fderiv]; simp [px]
  have hhessXX_ℓ : ∀ k : Fin 2, hessXX (ℓ k) 0 0 = 1 := by
    intro k; ext i j; fin_cases i; fin_cases j
    rw [hessXX_def, eucHess_apply]
    have hgX_eq : (fun y ↦ ℓ k y 0) = ℓT := by ext y; simp [ℓ, ℓT]
    rw [hgX_eq]
    have h0 := congr_fun₂ hhess_ℓT 0 0
    simpa [eucHess_apply] using h0
  have hhessXU_ℓ : ∀ k : Fin 2, hessXU (ℓ k) 0 0 = 0 := by
    intro k; ext i j; fin_cases i; fin_cases j
    rw [hessXU_def, Matrix.of_apply]
    have h0 : (fun v ↦ (gradX (ℓ k) 0 v).ofLp 0) = 0 := by
      ext v
      rw [gradX_def, eucGrad_eq_clm_fderiv]
      simp only [Pi.zero_apply]
      have hd : HasFDerivAt (fun y ↦ ℓ k y v) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          (0 : EuclideanSpace ℝ (Fin 1)) := by
        have hpx := px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
        have hsq := ((hpx.pow 2).const_mul (1 / 2 : ℝ)).add_const
          ((1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 12 : ℝ) * (v 0) ^ 4)
        refine hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
        · simp [ℓ, px, add_assoc]
        · ext dw; simp [px]
      simp [hd.fderiv]
    dsimp only
    change (fderiv ℝ (fun v ↦ (gradX (ℓ k) 0 v).ofLp 0) 0) (EuclideanSpace.single 0 1) = 0
    rw [h0]; simp
  have hjacX_f : ∀ k : Fin 2, jacX (f k) 0 0 = 1 := by
    intro k; ext r i; fin_cases r; fin_cases i
    rw [jacX_def, Matrix.of_apply, gradX_def, eucGrad_eq_clm_fderiv]
    simp only [Matrix.one_apply_eq]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (f k y 0).ofLp 0) px
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      simpa [f, px] using px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
    rw [hd.fderiv]; simp [px]
  have hjacU_f : ∀ k : Fin 2, jacU (f k) 0 0 = (5 / 4 : ℝ) • 1 := by
    intro k; ext r j; fin_cases r; fin_cases j
    rw [jacU_def, Matrix.of_apply, gradU_def, eucGrad_eq_clm_fderiv]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ (f k 0 v).ofLp 0)
        ((5 / 4 : ℝ) • px) (0 : EuclideanSpace ℝ (Fin 1)) := by
      have hp := px.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 1)))
      have hsin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (px v))
          (Real.cos (px (0 : EuclideanSpace ℝ (Fin 1))) • px) (0 : EuclideanSpace ℝ (Fin 1)) :=
        (Real.hasDerivAt_sin _).comp_hasFDerivAt _ hp
      have hf0 : (fun v : EuclideanSpace ℝ (Fin 1) ↦ (f k 0 v).ofLp 0) =
          fun v ↦ (0 : ℝ) + px v + (1 / 4 : ℝ) * Real.sin (px v) := by
        ext v; simp [f, px]
      rw [hf0]
      convert (hp.const_add _).add (hsin.const_mul (1 / 4 : ℝ)) using 1
      ext dw; simp only [add_apply, smul_apply, smul_eq_mul, px, map_zero, Real.cos_zero]
      ring
    rw [hd.fderiv]; simp [px]
  have hp_zero : ∀ k : Fin 2,
      let x := ddpRollout f x₀ uStar
      let V := ddpBackwardModels f ℓ ℓT x uStar
      (-(V k.succ).2.1) + WithLp.toLp 2
        ((V k.succ).2.2 *ᵥ (f k (x k.castSucc) (uStar k) - x k.succ).ofLp) = 0 := by
    intro k
    dsimp only
    have hv_lam := rollout_adjoint_eq_backwardModels_v f ℓ ℓT x₀ uStar hstat k.succ
    have hxk : f k (ddpRollout f x₀ uStar k.castSucc) (uStar k) =
        ddpRollout f x₀ uStar k.succ := (ddpRollout_succ f x₀ uStar k).symm
    rw [hv_lam, hlam_zero k.succ, hxk]
    simp
  have hS2 : (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (Fin.last 2)).2.2 = 1 := by
    rw [ddpBackwardModels_last, hxStar (Fin.last 2), hhess_ℓT]
  have hQuu_1 :
      (ddpSecondOrderExpand (f 1) (ℓ 1)
        (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (1 : Fin 2).succ)
        (ddpRollout f x₀ uStar (1 : Fin 2).castSucc) (uStar 1)
        (ddpRollout f x₀ uStar (1 : Fin 2).succ)).2.2.2.2.2 =
      (41 / 16 : ℝ) • 1 := by
    have hp1 := hp_zero 1
    dsimp only at hp1
    have hsucc1 : (1 : Fin 2).succ = Fin.last 2 := rfl
    rw [ddpSecondOrderExpand_def]
    simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
    rw [hp1, hxStar (1 : Fin 2).castSucc, hsucc1, hS2, hhessUU_ℓ 1, hjacU_f 1]
    simp only [uStar]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hS1 :
      (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (1 : Fin 2).castSucc).2.2 =
      (57 / 41 : ℝ) • 1 := by
    have hp1 := hp_zero 1
    dsimp only at hp1
    have hsucc1 : (1 : Fin 2).succ = Fin.last 2 := rfl
    have hinv41 : ((41 / 16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (16 / 41 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp
    have hQuu1_unit : IsUnit (ddpSecondOrderExpand (f 1) (ℓ 1)
        (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (1 : Fin 2).succ)
        (ddpRollout f x₀ uStar (1 : Fin 2).castSucc) (uStar 1)
        (ddpRollout f x₀ uStar (1 : Fin 2).succ)).2.2.2.2.2.det := by
      rw [hQuu_1]
      simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, pow_one]
      norm_num
    rw [ddpBackwardModels_castSucc, ddpBackwardStep_of_isUnit _ _ _ _ _ _ hQuu1_unit]
    dsimp only
    rw [ddpRiccatiStep_def, ddpGainK_def]
    dsimp only
    rw [ddpSecondOrderExpand_def]
    simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
    rw [hp1, hxStar (1 : Fin 2).castSucc, hsucc1, hS2, hhessXX_ℓ 1, hhessXU_ℓ 1, hhessUU_ℓ 1,
      hjacX_f 1, hjacU_f 1]
    simp only [uStar]
    have hQuu1_val :
        (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          ((5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * 1 *
            ((5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
          ∑ x : Fin 1, (0 : EuclideanSpace ℝ (Fin 1)).ofLp x •
            hessUUCoord (f 1) 0 0 x = (41 / 16 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [hQuu1_val, hinv41]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hQuu_0 :
      (ddpSecondOrderExpand (f 0) (ℓ 0)
        (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (0 : Fin 2).succ)
        (ddpRollout f x₀ uStar (0 : Fin 2).castSucc) (uStar 0)
        (ddpRollout f x₀ uStar (0 : Fin 2).succ)).2.2.2.2.2 =
      (2081 / 656 : ℝ) • 1 := by
    have hp0 := hp_zero 0
    dsimp only at hp0
    have hsucc0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
    rw [ddpSecondOrderExpand_def]
    simp only [QuadraticValueModel.v_def, QuadraticValueModel.S_def]
    rw [hp0, hxStar (0 : Fin 2).castSucc, hsucc0, hS1, hhessUU_ℓ 0, hjacU_f 0]
    simp only [uStar]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hsmul_one_posDef : ∀ {a : ℝ}, 0 < a → (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    intro a ha
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i; fin_cases j; simp
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      simpa [dotProduct, Matrix.mulVec] using
        (mul_pos (mul_self_pos.mpr hx0) ha).trans_eq (by ring)
  have hQuu_pd : ∀ k : Fin 2,
      (ddpSecondOrderExpand (f k) (ℓ k)
        (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar k.succ)
        (ddpRollout f x₀ uStar k.castSucc) (uStar k)
        (ddpRollout f x₀ uStar k.succ)).2.2.2.2.2.PosDef := by
    intro k; fin_cases k
    · change (ddpSecondOrderExpand (f 0) (ℓ 0)
          (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (0 : Fin 2).succ)
          (ddpRollout f x₀ uStar (0 : Fin 2).castSucc) (uStar 0)
          (ddpRollout f x₀ uStar (0 : Fin 2).succ)).2.2.2.2.2.PosDef
      rw [hQuu_0]
      exact hsmul_one_posDef (by norm_num)
    · change (ddpSecondOrderExpand (f 1) (ℓ 1)
          (ddpBackwardModels f ℓ ℓT (ddpRollout f x₀ uStar) uStar (1 : Fin 2).succ)
          (ddpRollout f x₀ uStar (1 : Fin 2).castSucc) (uStar 1)
          (ddpRollout f x₀ uStar (1 : Fin 2).succ)).2.2.2.2.2.PosDef
      rw [hQuu_1]
      exact hsmul_one_posDef (by norm_num)
  obtain ⟨δ, hδ, -, c, hc, hconv⟩ :=
    ddp_local_quadratic_convergence f ℓ ℓT x₀ uStar Set.univ hf hℓ hℓT hstat hQuu_pd Filter.univ_mem
  exact ⟨hf, hℓ, hℓT, hstat, hQuu_pd, δ, hδ, c, hc, fun u₀ hu₀ ↦
    ⟨(hconv u₀ hu₀).2.1, (hconv u₀ hu₀).2.2.2.2⟩⟩

end Witness

end Optimization
