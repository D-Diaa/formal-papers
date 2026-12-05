module

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.CoxeterPathAlgebra
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Algebra.TemperleyLieb.SpinPositivity

/-!
# Path-Model States, Jones Index Rigidity, and the Jones–Wenzl Dichotomy

This module constructs the faithful weighted state and Markov trace on the Coxeter–Dynkin $A_{m-1}$
path Hilbert spaces, proves V. F. R. Jones's complete index rigidity and realization theorem
characterizing $\mathcal{J} = \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$ via positive
unnormalized Markov traces and tracial $C^*$-algebraic Temperley–Lieb–Jones projection towers, and
establishes the discrete-series Jones–Wenzl non-vanishing ($1 \le k \le m - 2$) and
negligible-ideal vanishing ($\pi_{m-1}(f_{m-1}) = 0$) dichotomy.

## Main declarations

* `TauCeti.TemperleyLieb.pathState`, `TauCeti.TemperleyLieb.pathState_one`,
  `TauCeti.TemperleyLieb.isFaithful_pathState`, `TauCeti.TemperleyLieb.pathState_pathRep_mul_comm`,
  `TauCeti.TemperleyLieb.pathState_pathRep_strandIncl`,
  `TauCeti.TemperleyLieb.pathState_pathRep_strandIncl_mul_pathProj`,
  `TauCeti.TemperleyLieb.pathMarkovTrace`, `TauCeti.TemperleyLieb.isMarkovTrace_pathMarkovTrace`:
  faithful weighted state on $\mathcal{B}(\mathcal{H}_n)$, traciality, and Markov trace identity.
* `TauCeti.TemperleyLieb.jonesIndexRigidity_tfae`,
  `TauCeti.TemperleyLieb.mem_jonesIndexValues_iff_exists_positive_markovTrace`,
  `TauCeti.TemperleyLieb.mem_jonesIndexValues_iff_forall_exists_cstar_tlj`,
  `TauCeti.TemperleyLieb.exists_positive_markovTrace_iff_forall_exists_cstar_tlj`: `List.TFAE` and
  pairwise `↔` formulations of Jones's index rigidity and realization theorem.
* `TauCeti.TemperleyLieb.isStarProjection_and_ne_zero_pathRep_jonesWenzl`,
  `TauCeti.TemperleyLieb.pathRep_jonesWenzl_pred_eq_zero`: discrete-series Jones–Wenzl non-vanishing
  ($k \le m - 2$) and exact vanishing $\pi_{m-1}(f_{m-1}) = 0$ ($m \ge 4$).
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix TauCeti

namespace TauCeti.TemperleyLieb

/-! ### Faithful weighted path state and Markov trace on $A_{m-1}$ -/

/-- Path configuration weight $w_\gamma = \delta_m^{-n} \mu_{\gamma_n} / \mu_1$ on $\Omega_n$. -/
noncomputable def pathConfigWeight (m n : ℕ) (γ : CoxeterPath m n) : ℝ :=
  (pathLoopParam m)⁻¹ ^ n * (pathVertexWeight m (γ.1 (Fin.last n)) /
    pathVertexWeight m ⟨0, by have := (γ.1 0).isLt; omega⟩)

/-- Definitional unfolding of `pathConfigWeight`. -/
lemma pathConfigWeight_def (m n : ℕ) (γ : CoxeterPath m n) :
    pathConfigWeight m n γ = (pathLoopParam m)⁻¹ ^ n * (pathVertexWeight m (γ.1 (Fin.last n)) /
      pathVertexWeight m ⟨0, by have := (γ.1 0).isLt; omega⟩) := (rfl)

/-- Every path configuration weight `pathConfigWeight m n γ` is strictly positive for $m \ge 3$. -/
lemma pathConfigWeight_pos {m n : ℕ} (hm : 3 ≤ m) (γ : CoxeterPath m n) :
    0 < pathConfigWeight m n γ :=
  mul_pos (pow_pos (inv_pos.mpr (pathLoopParam_pos hm)) _)
    (div_pos (pathVertexWeight_pos _) (pathVertexWeight_pos _))

private def coxeterPathInit {m n : ℕ} (γ : CoxeterPath m (n + 1)) : CoxeterPath m n :=
  ⟨Fin.init γ.1, γ.2.1, fun k ↦ γ.2.2 k.castSucc⟩

private def coxeterPathSnoc {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) : CoxeterPath m (n + 1) :=
  ⟨Fin.snoc ξ.1 v, by
    refine ⟨by rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
        Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1))]; exact ξ.2.1, fun k ↦ ?_⟩
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1)),
        show (Fin.last n).succ = Fin.last (n + 1) from rfl,
        Fin.snoc_last (α := fun _ ↦ Fin (m - 1))]; exact hv
    | cast j =>
      rw [Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1)),
        show j.castSucc.succ = j.succ.castSucc from rfl,
        Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1))]; exact ξ.2.2 j⟩

private lemma coxeterPathSnoc_last {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) : (coxeterPathSnoc ξ v hv).1 (Fin.last (n + 1)) = v :=
  Fin.snoc_last (α := fun _ ↦ Fin (m - 1)) v ξ.1

private lemma coxeterPathSnoc_castSucc {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) (k : Fin (n + 1)) :
    (coxeterPathSnoc ξ v hv).1 k.castSucc = ξ.1 k :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin (m - 1)) v ξ.1 k

private lemma coxeterPathInit_snoc {m n : ℕ} (ξ : CoxeterPath m n) (v : Fin (m - 1))
    (hv : IsPathAdj (ξ.1 (Fin.last n)) v) : coxeterPathInit (coxeterPathSnoc ξ v hv) = ξ :=
  Subtype.ext (Fin.init_snoc (α := fun _ ↦ Fin (m - 1)) v ξ.1)

private lemma sum_coxeterPath_succ {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (F : CoxeterPath m (n + 1) → α) :
    ∑ γ : CoxeterPath m (n + 1), F γ =
      ∑ ξ : CoxeterPath m n,
        ∑ v : Fin (m - 1),
          if hv : IsPathAdj (ξ.1 (Fin.last n)) v then F (coxeterPathSnoc ξ v hv) else 0 := by
  have hrhs : (∑ ξ : CoxeterPath m n,
        ∑ v : Fin (m - 1),
          if hv : IsPathAdj (ξ.1 (Fin.last n)) v then F (coxeterPathSnoc ξ v hv) else 0) =
      ∑ p : CoxeterPath m n × Fin (m - 1),
        if hv : IsPathAdj (p.1.1 (Fin.last n)) p.2 then F (coxeterPathSnoc p.1 p.2 hv) else 0 :=
    (Fintype.sum_prod_type fun p : CoxeterPath m n × Fin (m - 1) ↦
      if hv : IsPathAdj (p.1.1 (Fin.last n)) p.2 then F (coxeterPathSnoc p.1 p.2 hv) else 0).symm
  rw [hrhs, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij'
    (fun γ _ ↦ ⟨(coxeterPathInit γ, γ.1 (Fin.last (n + 1))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.2.2 (Fin.last n)⟩⟩)
    (fun p _ ↦ coxeterPathSnoc p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun γ _ ↦ Subtype.ext (Fin.snoc_init_self γ.1))
    (fun p _ ↦ Subtype.ext <| Prod.ext (coxeterPathInit_snoc _ _ (Finset.mem_filter.mp p.2).2)
      (coxeterPathSnoc_last _ _ (Finset.mem_filter.mp p.2).2))
    (fun γ _ ↦ congrArg F (Subtype.ext (Fin.snoc_init_self γ.1).symm))

private lemma sum_pathConfigWeight_snoc {m n : ℕ} (hm : 3 ≤ m) (ξ : CoxeterPath m n) :
    (∑ v : Fin (m - 1),
      if hv : IsPathAdj (ξ.1 (Fin.last n)) v then
        pathConfigWeight m (n + 1) (coxeterPathSnoc ξ v hv)
      else 0) = pathConfigWeight m n ξ := by
  have hδ0 : pathLoopParam m ≠ 0 := (pathLoopParam_pos hm).ne'
  have hexp (v : Fin (m - 1)) :
      (if hv : IsPathAdj (ξ.1 (Fin.last n)) v then
        pathConfigWeight m (n + 1) (coxeterPathSnoc ξ v hv)
      else 0) =
      if IsPathAdj (ξ.1 (Fin.last n)) v then
        ((pathLoopParam m)⁻¹ ^ (n + 1) / pathVertexWeight m ⟨0, by omega⟩) * pathVertexWeight m v
      else 0 := by
    split_ifs with hv
    · simp only [pathConfigWeight_def, coxeterPathSnoc_last]; ring
    · rfl
  simp_rw [hexp, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_pathVertexWeight_adj hm (ξ.1 (Fin.last n)), pathConfigWeight_def, pow_succ]
  field_simp [hδ0]

private lemma sum_pathConfigWeight {m : ℕ} (hm : 3 ≤ m) :
    ∀ n : ℕ, ∑ γ : CoxeterPath m n, pathConfigWeight m n γ = 1
  | 0 => by
    let γ₀ : CoxeterPath m 0 := ⟨fun _ ↦ ⟨0, by omega⟩, rfl, fun k ↦ k.elim0⟩
    have huniv : (Finset.univ : Finset (CoxeterPath m 0)) = {γ₀} := by
      ext γ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext <| funext fun k ↦ (Fin.ext (by omega) : k = 0) ▸ Fin.ext γ.2.1
    rw [huniv, Finset.sum_singleton]
    simp [pathConfigWeight_def, γ₀, div_self (pathVertexWeight_pos (m := m) ⟨0, by omega⟩).ne']
  | n + 1 => by
    rw [sum_coxeterPath_succ]; simp_rw [sum_pathConfigWeight_snoc hm]
    exact sum_pathConfigWeight hm n

/-- Linear map underlying `pathState`. -/
noncomputable def pathStateLinearMap (m n : ℕ) : PathHilbertOp m n →ₗ[ℂ] ℂ where
  toFun X := ∑ γ : CoxeterPath m n, (pathConfigWeight m n γ : ℂ) *
    @inner ℂ _ _ (EuclideanSpace.single γ (1 : ℂ)) (X (EuclideanSpace.single γ (1 : ℂ)))
  map_add' X Y := by simp_rw [add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp_rw [smul_apply, inner_smul_right, mul_left_comm (pathConfigWeight m n _ : ℂ) c,
      ← Finset.mul_sum, smul_eq_mul, RingHom.id_apply]

/-- Weighted positive functional $\tau_n(X) = \sum_{\gamma \in \Omega_n} \delta_m^{-n}
(\mu_{\gamma_n}/\mu_1) \langle \delta_\gamma, X \delta_\gamma \rangle$ on
$\mathcal{B}(\mathcal{H}_n)$. -/
noncomputable def pathState {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : PathHilbertOp m n →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (pathStateLinearMap m n) fun X hX ↦ by
    obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
    refine Finset.sum_nonneg fun γ _ ↦ ?_
    have hw : (0 : ℂ) ≤ (pathConfigWeight m n γ : ℂ) := by
      exact_mod_cast (pathConfigWeight_pos hm γ).le
    have hin : @inner ℂ _ _ (EuclideanSpace.single γ (1 : ℂ))
        ((star Y * Y) (EuclideanSpace.single γ (1 : ℂ))) =
        ((‖Y (EuclideanSpace.single γ (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      change @inner ℂ _ _ _ (ContinuousLinearMap.adjoint Y (Y _)) = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hin]
    exact mul_nonneg hw (by exact_mod_cast sq_nonneg ‖Y (EuclideanSpace.single γ (1 : ℂ))‖)

/-- Evaluation of the weighted path state `pathState` on an operator `X`. -/
lemma pathState_apply {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (X : PathHilbertOp m n) :
    pathState hm n X = ∑ γ : CoxeterPath m n, (pathConfigWeight m n γ : ℂ) *
      @inner ℂ _ _ (EuclideanSpace.single γ (1 : ℂ)) (X (EuclideanSpace.single γ (1 : ℂ))) := (rfl)

private lemma pathState_toEuclideanCLM {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (M : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ) :
    pathState hm n (Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ) M) =
      Matrix.trace (Matrix.diagonal (fun γ ↦ (pathConfigWeight m n γ : ℂ)) * M) := by
  rw [pathState_apply, Matrix.trace]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, EuclideanSpace.inner_single_left, map_one, one_mul]
  congr 1
  change (WithLp.ofLp (Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ) M
    (EuclideanSpace.single γ 1))) γ = M γ γ
  simp

/-- Unitality $\tau_n(1) = 1$ of `pathState`. -/
@[simp] theorem pathState_one {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : pathState hm n 1 = 1 := by
  rw [show (1 : PathHilbertOp m n) =
      Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ) 1 from
    (map_one (Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ))).symm,
    pathState_toEuclideanCLM hm n 1, mul_one, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    sum_pathConfigWeight hm n, Complex.ofReal_one]

/-- Strict faithfulness of `pathState`: $\tau_n(X^* X) = 0 \implies X = 0$ on
$\mathcal{B}(\mathcal{H}_n)$. -/
theorem isFaithful_pathState {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : (pathState hm n).IsFaithful := by
  intro X hX0
  have hsum : ∑ γ : CoxeterPath m n,
      pathConfigWeight m n γ * ‖X (EuclideanSpace.single γ (1 : ℂ))‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hX0
    rw [pathState_apply, Complex.zero_re, Complex.re_sum] at hre; rw [← hre]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hin : @inner ℂ _ _ (EuclideanSpace.single γ (1 : ℂ))
        ((star X * X) (EuclideanSpace.single γ (1 : ℂ))) =
        ((‖X (EuclideanSpace.single γ (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      change @inner ℂ _ _ _ (ContinuousLinearMap.adjoint X (X _)) = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hin, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hall : ∀ γ : CoxeterPath m n, X (EuclideanSpace.single γ (1 : ℂ)) = 0 := fun γ ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ ↦
      mul_nonneg (pathConfigWeight_pos hm ξ).le (sq_nonneg _)).mp hsum γ (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hterm).resolve_left (pathConfigWeight_pos hm γ).ne'))
  ext v
  have hv : v = ∑ γ : CoxeterPath m n, v γ • EuclideanSpace.single γ (1 : ℂ) := by
    ext ξ; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]; simp [hall]

private lemma isEndpointPreserving_pathMatrixRep {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) n) :
    ∀ γ' γ : CoxeterPath m n,
      γ'.1 (Fin.last n) ≠ γ.1 (Fin.last n) → pathMatrixRep hm n x γ' γ = 0 := by
  induction x using TemperleyLieb.induction with
  | e i =>
    intro γ' γ hne; rw [pathMatrixRep_e, Matrix.smul_apply, pathProjMatrix_apply]
    split_ifs with hc
    · exact absurd (hc.2 (Fin.last n) (by simp; omega)) hne
    · simp
  | algebraMap r =>
    intro γ' γ hne
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.smul_apply,
      Matrix.one_apply_ne (fun h ↦ hne (congrArg (fun ξ : CoxeterPath m n ↦ ξ.1 (Fin.last n)) h)),
      smul_zero]
  | add x y hx hy =>
    intro γ' γ hne; rw [map_add, Matrix.add_apply, hx γ' γ hne, hy γ' γ hne, add_zero]
  | mul x y hx hy =>
    intro γ' γ hne; rw [map_mul, Matrix.mul_apply]; refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    by_cases hξ : γ'.1 (Fin.last n) = ξ.1 (Fin.last n)
    · rw [hy ξ γ (hξ ▸ hne), mul_zero]
    · rw [hx γ' ξ hξ, zero_mul]

/-- Traciality $\tau_n(\pi_n(x y)) = \tau_n(\pi_n(y x))$ of `pathState` on
`pathRepCoxeterPathAlgebra`. -/
theorem pathState_pathRep_mul_comm {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x y : TemperleyLieb ℂ (pathLoopParam m : ℂ) n) :
    pathState hm n (pathRepCoxeterPathAlgebra hm n (x * y)) =
      pathState hm n (pathRepCoxeterPathAlgebra hm n (y * x)) := by
  rw [pathRep_eq_toEuclideanCLM, pathRep_eq_toEuclideanCLM, pathState_toEuclideanCLM,
    pathState_toEuclideanCLM, map_mul, map_mul]
  have hcomm : Matrix.diagonal (fun γ : CoxeterPath m n ↦ (pathConfigWeight m n γ : ℂ)) *
      pathMatrixRep hm n x =
      pathMatrixRep hm n x *
        Matrix.diagonal (fun γ : CoxeterPath m n ↦ (pathConfigWeight m n γ : ℂ)) := by
    ext γ' γ; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : γ'.1 (Fin.last n) = γ.1 (Fin.last n)
    · rw [show pathConfigWeight m n γ' = pathConfigWeight m n γ by
        rw [pathConfigWeight_def, pathConfigWeight_def, h], mul_comm]
    · rw [isEndpointPreserving_pathMatrixRep hm n x γ' γ h, mul_zero, zero_mul]
  rw [← mul_assoc, hcomm, mul_assoc, Matrix.trace_mul_comm, mul_assoc]

private def pathExtendMatrix {m n : ℕ} (M : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ) :
    Matrix (CoxeterPath m (n + 1)) (CoxeterPath m (n + 1)) ℂ :=
  Matrix.of fun γ' γ ↦ if γ'.1 (Fin.last (n + 1)) = γ.1 (Fin.last (n + 1)) then
    M (coxeterPathInit γ') (coxeterPathInit γ) else 0

private lemma pathExtendMatrix_apply {m n : ℕ} (M : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ)
    (γ' γ : CoxeterPath m (n + 1)) : pathExtendMatrix M γ' γ =
      if γ'.1 (Fin.last (n + 1)) = γ.1 (Fin.last (n + 1)) then
        M (coxeterPathInit γ') (coxeterPathInit γ) else 0 := (rfl)

private lemma pathMatrixRep_strandIncl {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) (n + 1)) :
    pathMatrixRep hm (n + 2) (strandIncl x) = pathExtendMatrix (pathMatrixRep hm (n + 1) x) := by
  induction x using TemperleyLieb.induction with
  | e i =>
    rw [strandIncl_e, pathMatrixRep_e, pathMatrixRep_e]
    ext γ' γ; simp only [Matrix.smul_apply, pathExtendMatrix_apply, pathProjMatrix_apply, smul_ite,
      smul_zero]
    have hiff : (γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 3), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k) ↔
        (γ'.1 (Fin.last (n + 2)) = γ.1 (Fin.last (n + 2)) ∧
          ((coxeterPathInit γ).1 ⟨(i : ℕ), by omega⟩ =
            (coxeterPathInit γ).1 ⟨(i : ℕ) + 2, by omega⟩ ∧
            ∀ k : Fin (n + 2), (k : ℕ) ≠ (i : ℕ) + 1 →
              (coxeterPathInit γ').1 k = (coxeterPathInit γ).1 k)) :=
      ⟨fun ⟨hl, hc⟩ ↦ ⟨hc (Fin.last (n + 2)) (by simp; omega), hl, fun k hk ↦ hc k.castSucc hk⟩,
        fun ⟨hlast, hl, hc⟩ ↦ ⟨hl, fun k hk ↦ by
          induction k using Fin.lastCases with
          | last => exact hlast
          | cast j => exact hc j hk⟩⟩
    by_cases hc : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
        ∀ k : Fin (n + 3), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k
    · obtain ⟨hlast, hc'⟩ := hiff.mp hc
      rw [ite_eq_left (by simpa using hc), ite_eq_left hlast, ite_eq_left hc']; rfl
    · rw [ite_eq_right (by simpa using hc)]; split_ifs with hlast hc'
      · exact absurd (hiff.mpr ⟨hlast, hc'⟩) hc
      all_goals rfl
  | algebraMap r =>
    ext γ' γ; simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.smul_apply,
      pathExtendMatrix_apply]
    by_cases hlast : γ'.1 (Fin.last (n + 2)) = γ.1 (Fin.last (n + 2))
    · rw [ite_eq_left hlast]
      have heq_iff : γ' = γ ↔ coxeterPathInit γ' = coxeterPathInit γ :=
        ⟨congrArg coxeterPathInit, fun hinit ↦ Subtype.ext <| funext fun k ↦
          Fin.lastCases hlast (fun j ↦ congrFun (congrArg Subtype.val hinit) j) k⟩
      if hγ : γ' = γ then subst hγ; simp
      else rw [Matrix.one_apply_ne hγ, Matrix.one_apply_ne (mt heq_iff.mpr hγ)]
    · rw [ite_eq_right hlast,
        Matrix.one_apply_ne (fun h ↦ hlast (congrArg (fun ξ : CoxeterPath m (n + 2) ↦ ξ.1 _) h)),
        smul_zero]
  | add x y hx hy =>
    ext γ' γ; simp only [map_add, Matrix.add_apply, hx, hy, pathExtendMatrix_apply]
    split_ifs <;> simp
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, map_mul]; ext γ' γ
    rw [Matrix.mul_apply, sum_coxeterPath_succ, pathExtendMatrix_apply]
    have hprod (ξ : CoxeterPath m (n + 1)) (v : Fin (m - 1)) :
        (if hv : IsPathAdj (ξ.1 (Fin.last (n + 1))) v then
          pathExtendMatrix (pathMatrixRep hm (n + 1) x) γ' (coxeterPathSnoc ξ v hv) *
            pathExtendMatrix (pathMatrixRep hm (n + 1) y) (coxeterPathSnoc ξ v hv) γ
        else 0) =
        if IsPathAdj (ξ.1 (Fin.last (n + 1))) v ∧
            γ'.1 (Fin.last (n + 2)) = v ∧ v = γ.1 (Fin.last (n + 2)) then
          pathMatrixRep hm (n + 1) x (coxeterPathInit γ') ξ *
            pathMatrixRep hm (n + 1) y ξ (coxeterPathInit γ)
        else 0 := by
      split_ifs with hv hc hc
      · rw [pathExtendMatrix_apply, pathExtendMatrix_apply, coxeterPathSnoc_last,
          coxeterPathInit_snoc, ite_eq_left hc.2.1, ite_eq_left hc.2.2]
      · rw [pathExtendMatrix_apply, pathExtendMatrix_apply, coxeterPathSnoc_last]
        split_ifs with h1 h2
        · exact absurd ⟨hv, h1, h2⟩ hc
        · exact mul_zero _
        all_goals exact zero_mul _
      · exact absurd hc.1 hv
      · rfl
    simp_rw [hprod]
    by_cases hlast : γ'.1 (Fin.last (n + 2)) = γ.1 (Fin.last (n + 2))
    · rw [ite_eq_left hlast, Matrix.mul_apply]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      by_cases hadj : IsPathAdj (ξ.1 (Fin.last (n + 1))) (γ.1 (Fin.last (n + 2)))
      · rw [Finset.sum_eq_single (γ.1 (Fin.last (n + 2)))]
        · rw [ite_eq_left ⟨hadj, hlast, rfl⟩]
        · intro v _ hvne; exact ite_eq_right (fun hc ↦ hvne hc.2.2)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hne_end : ξ.1 (Fin.last (n + 1)) ≠ (coxeterPathInit γ).1 (Fin.last (n + 1)) :=
          fun heq ↦ hadj (heq ▸ γ.2.2 (Fin.last (n + 1)))
        rw [isEndpointPreserving_pathMatrixRep hm (n + 1) y ξ (coxeterPathInit γ) hne_end,
          mul_zero]
        refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right ?_
        rintro ⟨h1, -, rfl⟩; exact hadj h1
    · rw [ite_eq_right hlast]
      refine Finset.sum_eq_zero fun ξ _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨-, h1, h2⟩; exact hlast (h1.trans h2)

/-- Strand-inclusion compatibility $\tau_{n+2}(\pi_{n+2}(\iota(x))) = \tau_{n+1}(\pi_{n+1}(x))$
of `pathState` along `pathRepCoxeterPathAlgebra`. -/
theorem pathState_pathRep_strandIncl {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) (n + 1)) :
    pathState hm (n + 2) (pathRepCoxeterPathAlgebra hm (n + 2) (strandIncl x)) =
      pathState hm (n + 1) (pathRepCoxeterPathAlgebra hm (n + 1) x) := by
  rw [pathRep_eq_toEuclideanCLM, pathRep_eq_toEuclideanCLM, pathState_toEuclideanCLM,
    pathState_toEuclideanCLM, pathMatrixRep_strandIncl, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, pathExtendMatrix_apply, ite_true]
  rw [sum_coxeterPath_succ]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hterm (v : Fin (m - 1)) :
      (if hv : IsPathAdj (ξ.1 (Fin.last (n + 1))) v then
        (pathConfigWeight m (n + 2) (coxeterPathSnoc ξ v hv) : ℂ) *
          pathMatrixRep hm (n + 1) x (coxeterPathInit (coxeterPathSnoc ξ v hv))
            (coxeterPathInit (coxeterPathSnoc ξ v hv))
      else 0) =
      ((if hv : IsPathAdj (ξ.1 (Fin.last (n + 1))) v then
        pathConfigWeight m (n + 2) (coxeterPathSnoc ξ v hv)
      else 0 : ℝ) : ℂ) * pathMatrixRep hm (n + 1) x ξ ξ := by
    split_ifs with hv
    · rw [coxeterPathInit_snoc]
    · simp
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_pathConfigWeight_snoc hm]

/-- Markov property $\tau_{n+2}(\pi_{n+2}(\iota(x)) E_n) = \beta_m^{-1} \tau_{n+1}(\pi_{n+1}(x))$
in the $A_{m-1}$ path model. -/
theorem pathState_pathRep_strandIncl_mul_pathProj {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) (n + 1)) :
    pathState hm (n + 2)
        (pathRepCoxeterPathAlgebra hm (n + 2) (strandIncl x) * pathProj m (n + 2) (Fin.last n)) =
      (pathIndexParam m : ℂ)⁻¹ * pathState hm (n + 1) (pathRepCoxeterPathAlgebra hm (n + 1) x) := by
  rw [pathRep_eq_toEuclideanCLM, pathRep_eq_toEuclideanCLM, pathProj_def, ← map_mul,
    pathState_toEuclideanCLM, pathState_toEuclideanCLM, pathMatrixRep_strandIncl, Matrix.trace,
    Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]; rw [sum_coxeterPath_succ]
  have houter (ξ : CoxeterPath m (n + 1)) :
      (∑ v : Fin (m - 1),
        if hv : IsPathAdj (ξ.1 (Fin.last (n + 1))) v then
          (pathConfigWeight m (n + 2) (coxeterPathSnoc ξ v hv) : ℂ) *
            (pathExtendMatrix (pathMatrixRep hm (n + 1) x) *
              pathProjMatrix m (n + 2) (Fin.last n))
              (coxeterPathSnoc ξ v hv) (coxeterPathSnoc ξ v hv)
        else 0) =
      (pathIndexParam m : ℂ)⁻¹ *
        ((pathConfigWeight m (n + 1) ξ : ℂ) * pathMatrixRep hm (n + 1) x ξ ξ) := by
    set v₀ := ξ.1 ⟨n, by omega⟩
    have hv₀_adj : IsPathAdj (ξ.1 (Fin.last (n + 1))) v₀ := (ξ.2.2 ⟨n, by omega⟩).symm
    rw [Finset.sum_eq_single v₀]
    · rw [dite_eq_left_of_eq_true (eq_true hv₀_adj), Matrix.mul_apply, sum_coxeterPath_succ]
      have hinner : (∑ η : CoxeterPath m (n + 1),
            ∑ w : Fin (m - 1),
              if hw : IsPathAdj (η.1 (Fin.last (n + 1))) w then
                pathExtendMatrix (pathMatrixRep hm (n + 1) x)
                  (coxeterPathSnoc ξ v₀ hv₀_adj) (coxeterPathSnoc η w hw) *
                  pathProjMatrix m (n + 2) (Fin.last n)
                    (coxeterPathSnoc η w hw) (coxeterPathSnoc ξ v₀ hv₀_adj)
              else 0) =
          pathMatrixRep hm (n + 1) x ξ ξ *
            ((pathVertexWeight m (ξ.1 (Fin.last (n + 1))) /
              (pathLoopParam m * pathVertexWeight m v₀) : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single ξ]
        · rw [Finset.sum_eq_single v₀]
          · rw [dite_eq_left_of_eq_true (eq_true hv₀_adj)]
            have hext : pathExtendMatrix (pathMatrixRep hm (n + 1) x)
                (coxeterPathSnoc ξ v₀ hv₀_adj) (coxeterPathSnoc ξ v₀ hv₀_adj) =
                pathMatrixRep hm (n + 1) x ξ ξ := by
              rw [pathExtendMatrix_apply, ite_eq_left rfl, coxeterPathInit_snoc]
            have hsnoc_n : (coxeterPathSnoc ξ v₀ hv₀_adj).1 ⟨(Fin.last n : ℕ), by omega⟩ = v₀ :=
              coxeterPathSnoc_castSucc ξ v₀ hv₀_adj ⟨n, by omega⟩
            have hsnoc_n2 :
                (coxeterPathSnoc ξ v₀ hv₀_adj).1 ⟨(Fin.last n : ℕ) + 2, by omega⟩ = v₀ :=
              coxeterPathSnoc_last ξ v₀ hv₀_adj
            have hsnoc_n1 : (coxeterPathSnoc ξ v₀ hv₀_adj).1 ⟨(Fin.last n : ℕ) + 1, by omega⟩ =
                ξ.1 (Fin.last (n + 1)) :=
              coxeterPathSnoc_castSucc ξ v₀ hv₀_adj (Fin.last (n + 1))
            rw [hext, pathProjMatrix_apply,
              ite_eq_left ⟨hsnoc_n.trans hsnoc_n2.symm, fun _ _ ↦ rfl⟩, hsnoc_n, hsnoc_n1,
              ← sq, Real.sqrt_sq (pathVertexWeight_pos _).le]
          · intro w _ hwne; split_ifs with hw
            · rw [pathExtendMatrix_apply, coxeterPathSnoc_last, coxeterPathSnoc_last,
                ite_eq_right (Ne.symm hwne), zero_mul]
            · rfl
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro η _ hηne; refine Finset.sum_eq_zero fun w _ ↦ ?_; split_ifs with hw
          · by_cases hwv : v₀ = w
            · subst hwv
              by_cases hend : ξ.1 (Fin.last (n + 1)) = η.1 (Fin.last (n + 1))
              · rw [pathProjMatrix_apply]; split_ifs with hc
                · exfalso; apply hηne; apply Subtype.ext; funext k
                  refine Fin.lastCases hend.symm (fun j ↦ ?_) k
                  have h1 := hc.2 j.castSucc.castSucc (by simp; omega)
                  rwa [coxeterPathSnoc_castSucc, coxeterPathSnoc_castSucc] at h1
                · simp
              · rw [pathExtendMatrix_apply, coxeterPathSnoc_last, coxeterPathSnoc_last,
                  ite_eq_left rfl, coxeterPathInit_snoc, coxeterPathInit_snoc,
                  isEndpointPreserving_pathMatrixRep hm (n + 1) x ξ η hend, zero_mul]
            · rw [pathExtendMatrix_apply, coxeterPathSnoc_last, coxeterPathSnoc_last,
                ite_eq_right hwv, zero_mul]
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hinner]
      have hδ := pathLoopParam_pos hm; have hv₀_pos := pathVertexWeight_pos v₀
      have h0_pos := pathVertexWeight_pos (m := m) ⟨0, by omega⟩
      have hwt : pathConfigWeight m (n + 2) (coxeterPathSnoc ξ v₀ hv₀_adj) =
          (pathLoopParam m)⁻¹ ^ (n + 2) *
            (pathVertexWeight m v₀ / pathVertexWeight m ⟨0, by omega⟩) := by
        rw [pathConfigWeight_def, coxeterPathSnoc_last]
      rw [hwt, pathConfigWeight_def,
        show ∀ a b c : ℂ, a * (b * c) = (a * c) * b from fun _ _ _ ↦ by ring, ← mul_assoc]
      congr 1; norm_cast; rw [← pathLoopParam_sq]
      have hδ0 := hδ.ne'; have := hv₀_pos.ne'; have := h0_pos.ne'
      rw [pow_succ, pow_succ]; field_simp
    · intro v _ hvne; split_ifs with hv
      · refine mul_eq_zero_of_right _ ?_; rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun _ _ ↦ ?_; rw [pathProjMatrix_apply]; split_ifs with hc
        · exact absurd (((coxeterPathSnoc_last ξ v hv).symm.trans hc.1.symm).trans
            (coxeterPathSnoc_castSucc ξ v hv ⟨n, by omega⟩)) hvne
        · simp
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [houter, ← Finset.mul_sum]

/-- Unnormalized Markov trace $\mathrm{tr}_n(x) = \delta_m^n \tau_n(\pi_n(x))$ induced by the
$A_{m-1}$ path model ($m \ge 3$). -/
noncomputable def pathMarkovTrace {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    TemperleyLieb ℂ (pathLoopParam m : ℂ) n →ₗ[ℂ] ℂ :=
  (pathLoopParam m : ℂ) ^ n •
    ((pathState hm n).toLinearMap.comp (pathRepCoxeterPathAlgebra hm n).toAlgHom.toLinearMap)

/-- Definitional unfolding of `pathMarkovTrace`. -/
lemma pathMarkovTrace_def {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    pathMarkovTrace hm n = (pathLoopParam m : ℂ) ^ n •
      ((pathState hm n).toLinearMap.comp
        (pathRepCoxeterPathAlgebra hm n).toAlgHom.toLinearMap) := (rfl)

/-- Evaluation of `pathMarkovTrace` on a Temperley–Lieb element `x`. -/
@[simp] lemma pathMarkovTrace_apply {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) n) :
    pathMarkovTrace hm n x =
      (pathLoopParam m : ℂ) ^ n * pathState hm n (pathRepCoxeterPathAlgebra hm n x) := (rfl)

/-- `pathMarkovTrace` is a positive unnormalized Markov trace on
$(\mathrm{TL}_n(\delta_m))_{n \ge 0}$. -/
theorem isMarkovTrace_pathMarkovTrace {m : ℕ} (hm : 3 ≤ m) :
    IsMarkovTrace ℂ (pathLoopParam m : ℂ) (pathMarkovTrace hm) ∧
      ∀ (n : ℕ) (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) n),
        0 ≤ pathMarkovTrace hm n (star x * x) := by
  have hβ0 : (pathIndexParam m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pathIndexParam_pos hm).ne'
  have hδsq : (pathLoopParam m : ℂ) * (pathLoopParam m : ℂ) = (pathIndexParam m : ℂ) := by
    norm_cast; rw [← sq, pathLoopParam_sq]
  refine ⟨⟨fun n ↦ by rw [pathMarkovTrace_apply, map_one, pathState_one hm n, mul_one],
    fun n x y ↦ by rw [pathMarkovTrace_apply, pathMarkovTrace_apply, pathState_pathRep_mul_comm],
    fun n x ↦ ?_, fun n x ↦ ?_⟩, fun n x ↦ ?_⟩
  · rw [pathMarkovTrace_apply, pathMarkovTrace_apply, pathState_pathRep_strandIncl, pow_succ']; ring
  · rw [pathMarkovTrace_apply, pathMarkovTrace_apply, map_mul, pathRep_e_coxeter_path_algebra,
      mul_smul_comm, map_smul, pathState_pathRep_strandIncl_mul_pathProj, smul_eq_mul, pow_succ]
    calc (pathLoopParam m : ℂ) ^ (n + 1) * (pathLoopParam m : ℂ) *
          ((pathLoopParam m : ℂ) *
            ((pathIndexParam m : ℂ)⁻¹ *
              pathState hm (n + 1) (pathRepCoxeterPathAlgebra hm (n + 1) x)))
        = (pathLoopParam m : ℂ) ^ (n + 1) *
            (((pathLoopParam m : ℂ) * (pathLoopParam m : ℂ)) * (pathIndexParam m : ℂ)⁻¹) *
            pathState hm (n + 1) (pathRepCoxeterPathAlgebra hm (n + 1) x) := by ring
      _ = _ := by rw [hδsq, mul_inv_cancel₀ hβ0, mul_one]
  · rw [pathMarkovTrace_apply, map_mul, map_star]
    have hpow : (0 : ℂ) ≤ (pathLoopParam m : ℂ) ^ n := by
      exact_mod_cast pow_nonneg (pathLoopParam_pos hm).le n
    exact mul_nonneg hpow ((pathState hm n).map_nonneg (star_mul_self_nonneg _))

/-! ### Iterated strand inclusions and finite-dimensional $C^*$-realization packaging -/

private def iterStrandIncl {δ : ℂ} : ∀ {k M : ℕ}, 1 ≤ k → k ≤ M →
    TemperleyLieb ℂ δ k →ₐ[ℂ] TemperleyLieb ℂ δ M
  | _, 0, hk1, hkM => absurd (hk1.trans hkM) (by omega)
  | _, 1, hk1, hkM => (le_antisymm hkM hk1 : _ = 1) ▸ AlgHom.id ℂ _
  | k, M + 2, hk1, hkM =>
    if h : k ≤ M + 1 then strandIncl.comp (iterStrandIncl hk1 h)
    else (by omega : k = M + 2) ▸ AlgHom.id ℂ _

private lemma iterStrandIncl_self {δ : ℂ} {n : ℕ} (hn : 1 ≤ n) (y : TemperleyLieb ℂ δ n) :
    iterStrandIncl hn le_rfl y = y := by
  obtain _ | _ | m := n; · omega
  · rfl
  · dsimp [iterStrandIncl]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]; rfl

private lemma iterStrandIncl_step {δ : ℂ} {m M : ℕ} (hmM : m + 2 ≤ M)
    (x : TemperleyLieb ℂ δ (m + 1)) :
    iterStrandIncl (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ M) x =
      iterStrandIncl (by omega : 1 ≤ m + 2) hmM (strandIncl x) := by
  induction M, hmM using Nat.le_induction with
  | base =>
    dsimp [iterStrandIncl]
    rw [dite_eq_left_of_eq_true (eq_true le_rfl), dite_eq_right_of_eq_false (eq_false (by omega))]
    exact congrArg strandIncl (iterStrandIncl_self (by omega) x)
  | succ M hmM ih =>
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    dsimp [iterStrandIncl]
    rw [dite_eq_left_of_eq_true (eq_true (by omega : m + 1 ≤ M' + 1)),
      dite_eq_left_of_eq_true (eq_true hmM), AlgHom.comp_apply, AlgHom.comp_apply, ih]

private lemma isMarkovTrace_iterStrandIncl {δ : ℂ}
    {tr : ∀ n : ℕ, TemperleyLieb ℂ δ n →ₗ[ℂ] ℂ} (htr : IsMarkovTrace ℂ δ tr)
    {k M : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) (x : TemperleyLieb ℂ δ k) :
    tr M (iterStrandIncl hk1 hkM x) = δ ^ (M - k) * tr k x := by
  induction M, hkM using Nat.le_induction with
  | base => simp [iterStrandIncl_self hk1]
  | succ M hkM ih =>
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    dsimp [iterStrandIncl]
    rw [dite_eq_left_of_eq_true (eq_true hkM), AlgHom.comp_apply, htr.map_strandIncl, ih,
      show M' + 2 - k = M' + 1 - k + 1 by omega, pow_succ]; ring

private lemma lift_comp_iterStrandIncl {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {β : ℝ} :
    ∀ {M : ℕ} {E : Fin (M - 1) → A} (hE : IsTLJProjectionFamily β E)
      {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M),
      hE.liftStarAlgHom.toAlgHom.comp (iterStrandIncl hk1 hkM) =
        (hE.prefix_le hkM).liftStarAlgHom.toAlgHom
  | 0, _, _, _, hk1, hkM => absurd (hk1.trans hkM) (by omega)
  | 1, _, _, k, hk1, hkM => by
    have hk : k = 1 := le_antisymm hkM hk1; subst hk; ext i; exact i.elim0
  | M + 2, E, hE, k, hk1, hkM => by
    dsimp [iterStrandIncl]; split_ifs with h
    · have hM : M + 1 ≤ M + 2 := by omega
      have hstep : hE.liftStarAlgHom.toAlgHom.comp strandIncl =
          (hE.prefix_le hM).liftStarAlgHom.toAlgHom := by
        ext i
        change hE.liftStarAlgHom (strandIncl (e _ i)) = (hE.prefix_le hM).liftStarAlgHom (e _ i)
        rw [strandIncl_e, hE.liftStarAlgHom_e, (hE.prefix_le hM).liftStarAlgHom_e]; rfl
      rw [← AlgHom.comp_assoc, hstep, lift_comp_iterStrandIncl (hE.prefix_le hM) hk1 h]
    · obtain rfl : k = M + 2 := by omega
      exact TemperleyLieb.hom_ext fun i ↦ by
        change hE.liftStarAlgHom (e _ i) = (hE.prefix_le le_rfl).liftStarAlgHom (e _ i)
        rw [hE.liftStarAlgHom_e]

/-- Predicate that $A$ carries a tracial state $\tau$ and an $N$-projection Temperley–Lieb–Jones
family $E$ of parameter $\beta$ satisfying the Markov identity at every intermediate level. -/
private abbrev HasCStarTLJRealization (β : ℝ) (N : ℕ) : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
    (τ : A →ₚ[ℂ] ℂ) (E : Fin N → A),
    τ.IsTracialState ∧ IsTLJProjectionFamily β (n := N + 1) E ∧
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N),
        ∀ w ∈ StarAlgebra.adjoin ℂ (Set.range fun j : Fin (k - 1) ↦ E ⟨j, by omega⟩),
          τ (w * E ⟨k - 1, by omega⟩) = (β : ℂ)⁻¹ * τ w

private lemma cstar_tlj_of_markovTrace_rep {β : ℝ} {N : ℕ}
    {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [FiniteDimensional ℂ B]
    {E₀ : Fin ((N + 1) - 1) → B} (hE₀ : IsTLJProjectionFamily β E₀) (τ₀ : B →ₚ[ℂ] ℂ)
    {tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) n →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr)
    (hτ_eq : ∀ x : TemperleyLieb ℂ (Real.sqrt β : ℂ) (N + 1),
      τ₀ (hE₀.liftStarAlgHom x) = (Real.sqrt β : ℂ)⁻¹ ^ (N + 1) * tr (N + 1) x) :
    HasCStarTLJRealization β N := by
  have hδ0 : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hE₀.pos).ne'
  have hδsq : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    norm_cast; rw [← sq, Real.sq_sqrt hE₀.pos.le]
  let S : StarSubalgebra ℂ B := hE₀.liftStarAlgHom.range
  have hS_closed : IsClosed (S : Set B) := S.toSubmodule.isClosed_of_finiteDimensional
  let instCS : CStarAlgebra S := @StarSubalgebra.cstarAlgebra _ _ _ _ _ _ _ S hS_closed
  let instSO : StarOrderedRing S := by have := hS_closed; exact Subtype.starOrderedRing S
  let τ : S →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    (τ₀.toLinearMap.comp S.subtype.toLinearMap) fun _ ha ↦ τ₀.map_nonneg ha
  have hE_mem (i : Fin N) : E₀ i ∈ S := by
    have : E₀ i ∈ StarAlgebra.adjoin ℂ (Set.range E₀) := StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩
    rwa [← hE₀.range_liftStarAlgHom] at this
  let E : Fin N → S := fun i ↦ ⟨E₀ i, hE_mem i⟩
  have hE_sub : IsTLJProjectionFamily β (n := N + 1) E := isTLJProjectionFamily_iff.mpr
    ⟨hE₀.pos, fun i ↦ ⟨Subtype.ext (hE₀.mul_self i), Subtype.ext (hE₀.star_eq i)⟩,
      fun _ _ hij ↦ Subtype.ext (hE₀.commute_of_distant hij),
      fun _ _ hij ↦ Subtype.ext (hE₀.mul_adjacent hij)⟩
  refine ⟨S, instCS, inferInstance, instSO, τ, E, ⟨?_, ?_⟩, hE_sub, ?_⟩
  · change τ₀ 1 = 1
    rw [← map_one hE₀.liftStarAlgHom, hτ_eq, htr.map_one, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hδ0)]
  · intro a b; obtain ⟨x, hx⟩ : ∃ x, hE₀.liftStarAlgHom x = a.1 := a.2
    obtain ⟨y, hy⟩ : ∃ y, hE₀.liftStarAlgHom y = b.1 := b.2
    change τ₀ (a.1 * b.1) = τ₀ (b.1 * a.1)
    rw [← hx, ← hy, ← map_mul, ← map_mul, hτ_eq, hτ_eq, htr.map_mul_comm]
  · intro k hk1 hkN w hw
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hmN : m + 1 ≤ N + 1 := by omega
    have hmN2 : m + 2 ≤ N + 1 := by omega
    have hE_pref := hE_sub.prefix_le hmN
    rw [← hE_pref.range_liftStarAlgHom] at hw; obtain ⟨x, hx⟩ := hw
    have hcomp : (S.subtype.comp hE_pref.liftStarAlgHom).toAlgHom =
        (hE₀.prefix_le hmN).liftStarAlgHom.toAlgHom := by
      ext j
      change (hE_pref.liftStarAlgHom (e _ j) : B) = (hE₀.prefix_le hmN).liftStarAlgHom (e _ j)
      rw [hE_pref.liftStarAlgHom_e, (hE₀.prefix_le hmN).liftStarAlgHom_e]; rfl
    have hwx : (w : B) = hE₀.liftStarAlgHom (iterStrandIncl (by omega : 1 ≤ m + 1) hmN x) :=
      (congrArg Subtype.val hx.symm).trans <|
        (DFunLike.congr_fun hcomp x).trans
          (DFunLike.congr_fun (lift_comp_iterStrandIncl hE₀ (by omega) hmN) x).symm
    have he_eq : E₀ ⟨m, by omega⟩ =
        (Real.sqrt β : ℂ)⁻¹ • hE₀.liftStarAlgHom
          (iterStrandIncl (by omega : 1 ≤ m + 2) hmN2 (e (Real.sqrt β : ℂ) (Fin.last m))) := by
      have := DFunLike.congr_fun
        (lift_comp_iterStrandIncl hE₀ (by omega : 1 ≤ m + 2) hmN2)
        (e (Real.sqrt β : ℂ) (Fin.last m))
      change hE₀.liftStarAlgHom (iterStrandIncl _ _ _) =
        (hE₀.prefix_le hmN2).liftStarAlgHom (e (Real.sqrt β : ℂ) (Fin.last m)) at this
      rw [this, (hE₀.prefix_le hmN2).liftStarAlgHom_e, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
      rfl
    change τ₀ ((w : B) * E₀ ⟨m, by omega⟩) = (β : ℂ)⁻¹ * τ₀ (w : B)
    rw [hwx, he_eq, mul_smul_comm, map_smul, hτ_eq, iterStrandIncl_step hmN2, ← map_mul,
      ← map_mul, hτ_eq, isMarkovTrace_iterStrandIncl htr (by omega) hmN2,
      isMarkovTrace_iterStrandIncl htr (by omega) hmN2, htr.map_strandIncl_mul_e_last,
      htr.map_strandIncl, smul_eq_mul]
    calc (Real.sqrt β : ℂ)⁻¹ * ((Real.sqrt β : ℂ)⁻¹ ^ (N + 1) *
          ((Real.sqrt β : ℂ) ^ (N + 1 - (m + 2)) * tr (m + 1) x))
        = ((Real.sqrt β : ℂ) * (Real.sqrt β : ℂ))⁻¹ * ((Real.sqrt β : ℂ)⁻¹ ^ (N + 1) *
          ((Real.sqrt β : ℂ) ^ (N + 1 - (m + 2)) * ((Real.sqrt β : ℂ) * tr (m + 1) x))) := by
          field_simp [hδ0]
      _ = _ := by rw [hδsq]

/-! ### Complete index rigidity and realization equivalences -/

private lemma spinModelUnit_of_four_le {β : ℝ} (h4 : 4 ≤ β) :
    ∃ q : ℂˣ, 0 ≤ -(q : ℂ) ∧ (Real.sqrt β : ℂ) = -((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) := by
  have hδ2 : 2 ≤ Real.sqrt β := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  set r : ℝ := (Real.sqrt β + Real.sqrt (Real.sqrt β ^ 2 - 4)) / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrinv : r⁻¹ = Real.sqrt β - r := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hsq := Real.sq_sqrt (show 0 ≤ Real.sqrt β ^ 2 - 4 by nlinarith)
    rw [hr_def]; linear_combination -hsq / 4
  let q : ℂˣ := Units.mk0 (-(r : ℂ)) (by simpa using hr.ne')
  refine ⟨q, by simpa [q] using hr.le, ?_⟩
  simp only [q, Units.val_inv_eq_inv_val, Units.val_mk0, inv_neg, neg_add, neg_neg,
    ← Complex.ofReal_inv, hrinv, Complex.ofReal_sub]; ring

private lemma exists_positive_markovTrace_of_mem_jonesIndexValues {β : ℝ}
    (hβ : β ∈ jonesIndexValues) :
    ∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) n →ₗ[ℂ] ℂ,
      IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr ∧
        ∀ (n : ℕ) (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) n), 0 ≤ tr n (star x * x) := by
  rw [mem_jonesIndexValues_iff] at hβ
  rcases hβ with ⟨m, hm, rfl⟩ | h4
  · rw [← pathIndexParam_def, sqrt_pathIndexParam hm]; exact ⟨_, isMarkovTrace_pathMarkovTrace hm⟩
  · obtain ⟨q, hq_nn, hδq⟩ := spinModelUnit_of_four_le h4
    exact ⟨_, isMarkovTrace_markovTrace q hδq,
      fun _ x ↦ markovTrace_star_mul_self_nonneg hq_nn hδq x⟩

private lemma forall_exists_cstar_tlj_of_mem_jonesIndexValues {β : ℝ}
    (hβ : β ∈ jonesIndexValues) (N : ℕ) : HasCStarTLJRealization β N := by
  rw [mem_jonesIndexValues_iff] at hβ
  rcases hβ with ⟨m, hm, rfl⟩ | h4
  · rw [← pathIndexParam_def]
    have hE₀ := isTLJProjectionFamily_pathProj hm (N + 1)
    have hδ0 : (pathLoopParam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm).ne'
    have hgen : ∀ (δ : ℝ) (_ : δ = pathLoopParam m),
        ∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ,
          IsMarkovTrace ℂ (δ : ℂ) tr ∧
            ∀ (hsq : δ ^ 2 = pathIndexParam m) (x : TemperleyLieb ℂ (δ : ℂ) (N + 1)),
              pathState hm (N + 1) (hE₀.liftStarAlgHomOfSq hsq x) =
                (δ : ℂ)⁻¹ ^ (N + 1) * tr (N + 1) x := by
      rintro _ rfl; refine ⟨_, (isMarkovTrace_pathMarkovTrace hm).1, fun hsq x ↦ ?_⟩
      have heq_hom : hE₀.liftStarAlgHomOfSq hsq = pathRepCoxeterPathAlgebra hm (N + 1) :=
        starAlgHom_ext fun i ↦ by rw [hE₀.liftStarAlgHomOfSq_e, pathRep_e_coxeter_path_algebra]
      rw [heq_hom, pathMarkovTrace_apply, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ0, one_pow,
        one_mul]
    obtain ⟨tr, htr, hτ_eq⟩ := hgen _ (sqrt_pathIndexParam hm)
    exact cstar_tlj_of_markovTrace_rep hE₀ (pathState hm (N + 1)) htr
      (hτ_eq (Real.sq_sqrt (pathIndexParam_pos hm).le))
  · have hβ_pos : 0 < β := by linarith
    have hδ0 : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨q, hq_nn, hδq⟩ := spinModelUnit_of_four_le h4
    have hsa : IsSelfAdjoint (q : ℂ) := by simpa using hq_nn.isSelfAdjoint.neg
    let πs : TemperleyLieb ℂ (Real.sqrt β : ℂ) (N + 1) →⋆ₐ[ℂ]
        Matrix (Fin (N + 1) → Bool) (Fin (N + 1) → Bool) ℂ :=
      { spinRep (n := N + 1) q hδq with
        map_star' := fun x ↦ by
          change spinRep q hδq (star x) = star (spinRep q hδq x)
          rw [star_eq_conjTranspose, spinRep_star hsa hδq] }
    let E₀ : Fin ((N + 1) - 1) → Matrix (Fin (N + 1) → Bool) (Fin (N + 1) → Bool) ℂ :=
      fun i ↦ (Real.sqrt β : ℂ)⁻¹ • πs (e (Real.sqrt β : ℂ) i)
    have hπE (i : Fin ((N + 1) - 1)) : πs (e (Real.sqrt β : ℂ) i) = (Real.sqrt β : ℂ) • E₀ i := by
      dsimp only [E₀]; rw [smul_smul, mul_inv_cancel₀ hδ0, one_smul]
    have hE₀ : IsTLJProjectionFamily β E₀ :=
      (existsUnique_starAlgHom_iff_isTLJProjectionFamily hβ_pos E₀).mp
        ⟨πs, hπE, fun φ hφ ↦ starAlgHom_ext fun i ↦ (hφ i).trans (hπE i).symm⟩
    have hlift : hE₀.liftStarAlgHom.toAlgHom = spinRep (n := N + 1) q hδq :=
      TemperleyLieb.hom_ext fun i ↦ by
        change hE₀.liftStarAlgHom (e _ i) = πs (e _ i)
        rw [hE₀.liftStarAlgHom_e, hπE]
    let τ₀ : Matrix (Fin (N + 1) → Bool) (Fin (N + 1) → Bool) ℂ →ₚ[ℂ] ℂ :=
      PositiveLinearMap.mk₀
        (((Real.sqrt β : ℂ)⁻¹ ^ (N + 1)) •
          (Matrix.traceLinearMap (Fin (N + 1) → Bool) ℂ ℂ ∘ₗ
            LinearMap.mulLeft ℂ (Matrix.diagonal (spinWeight q))))
        fun X hX ↦ by
          obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
          change 0 ≤ (Real.sqrt β : ℂ)⁻¹ ^ (N + 1) *
            Matrix.trace (Matrix.diagonal (spinWeight q) * (star Y * Y))
          rw [star_eq_conjTranspose, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
          have hpow : (0 : ℂ) ≤ (Real.sqrt β : ℂ)⁻¹ ^ (N + 1) := by
            exact_mod_cast (by positivity : (0 : ℝ) ≤ (Real.sqrt β)⁻¹ ^ (N + 1))
          have hpsd := (Matrix.posSemidef_diagonal_iff.2
            (spinWeight_nonneg (n := N + 1) hq_nn)).mul_mul_conjTranspose_same Y
          exact mul_nonneg hpow hpsd.trace_nonneg
    refine cstar_tlj_of_markovTrace_rep hE₀ τ₀ (isMarkovTrace_markovTrace q hδq) fun x ↦ ?_
    have hx : hE₀.liftStarAlgHom x = spinRep q hδq x := DFunLike.congr_fun hlift x
    change (Real.sqrt β : ℂ)⁻¹ ^ (N + 1) *
      Matrix.trace (Matrix.diagonal (spinWeight q) * hE₀.liftStarAlgHom x) = _
    rw [hx, ← markovTrace_apply]

private structure IsPartialMarkov {δ : ℂ} (M : ℕ)
    (f : ∀ k, k ≤ M → TemperleyLieb ℂ δ k →ₗ[ℂ] ℂ) : Prop where
  map_one : ∀ (k : ℕ) (hk : k ≤ M), f k hk 1 = δ ^ k
  map_mul_comm : ∀ (k : ℕ) (hk : k ≤ M) (x y : TemperleyLieb ℂ δ k),
    f k hk (x * y) = f k hk (y * x)
  map_strandIncl : ∀ (m : ℕ) (hm : m + 2 ≤ M) (x : TemperleyLieb ℂ δ (m + 1)),
    f (m + 2) hm (strandIncl x) = δ * f (m + 1) (by omega) x
  map_strandIncl_mul_e_last : ∀ (m : ℕ) (hm : m + 2 ≤ M) (x : TemperleyLieb ℂ δ (m + 1)),
    f (m + 2) hm (strandIncl x * e δ (Fin.last m)) = f (m + 1) (by omega) x

private lemma isPartialMarkov_eq {δ : ℂ} {M₁ M₂ : ℕ}
    {f : ∀ k, k ≤ M₁ → TemperleyLieb ℂ δ k →ₗ[ℂ] ℂ}
    {g : ∀ k, k ≤ M₂ → TemperleyLieb ℂ δ k →ₗ[ℂ] ℂ}
    (hf : IsPartialMarkov M₁ f) (hg : IsPartialMarkov M₂ g) :
    ∀ (k : ℕ) (hk₁ : k ≤ M₁) (hk₂ : k ≤ M₂), f k hk₁ = g k hk₂
  | 0, _, _ => by
    ext x; rw [← (algEquivOfLeOne δ (by omega : 0 ≤ 1)).symm_apply_apply x,
      algEquivOfLeOne_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      hf.map_one, hg.map_one]
  | 1, _, _ => by
    ext x; rw [← (algEquivOfLeOne δ le_rfl).symm_apply_apply x, algEquivOfLeOne_symm_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hf.map_one, hg.map_one]
  | m + 2, _, _ => by
    have ih := isPartialMarkov_eq hf hg (m + 1) (by omega) (by omega)
    refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top m) ?_
    rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · rw [hf.map_strandIncl, hg.map_strandIncl, ih]
    · rw [hf.map_mul_comm, hg.map_mul_comm, ← mul_assoc, ← map_mul,
        hf.map_strandIncl_mul_e_last, hg.map_strandIncl_mul_e_last, ih]

private lemma exists_positive_markovTrace_of_cstar_tlj {β : ℝ} (hβ : 0 < β)
    (h : ∀ N : ℕ, 1 ≤ N → HasCStarTLJRealization β N) :
    ∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) n →ₗ[ℂ] ℂ,
      IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr ∧
        ∀ (n : ℕ) (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) n), 0 ≤ tr n (star x * x) := by
  classical
  set δc : ℂ := (Real.sqrt β : ℂ)
  have hδsq : δc * δc = (β : ℂ) := by dsimp [δc]; norm_cast; rw [← sq, Real.sq_sqrt hβ.le]
  have hex : ∀ N : ℕ, 1 ≤ N →
      ∃ f : ∀ k, k ≤ N + 1 → TemperleyLieb ℂ δc k →ₗ[ℂ] ℂ,
        IsPartialMarkov (N + 1) f ∧
          ∀ (k : ℕ) (hk : k ≤ N + 1) (x : TemperleyLieb ℂ δc k), 0 ≤ f k hk (star x * x) := by
    intro N hN
    obtain ⟨A, instCS, instPO, instSO, τ, E, hτ, hE, hmark⟩ := h N hN
    have hcomp_step {m : ℕ} (hm : m + 2 ≤ N + 1) :
        (hE.prefix_le hm).liftStarAlgHom.toAlgHom.comp strandIncl =
          (hE.prefix_le (by omega : m + 1 ≤ N + 1)).liftStarAlgHom.toAlgHom := by
      have hm1 : m + 1 ≤ N + 1 := by omega
      ext i; change (hE.prefix_le hm).liftStarAlgHom (strandIncl (e δc i)) =
        (hE.prefix_le hm1).liftStarAlgHom (e δc i)
      rw [strandIncl_e, (hE.prefix_le hm).liftStarAlgHom_e,
        (hE.prefix_le hm1).liftStarAlgHom_e]; rfl
    let f : ∀ k, k ≤ N + 1 → TemperleyLieb ℂ δc k →ₗ[ℂ] ℂ := fun k hk ↦
      δc ^ k • (τ.toLinearMap.comp (hE.prefix_le hk).liftStarAlgHom.toAlgHom.toLinearMap)
    refine ⟨f, ⟨fun k hk ↦ by simp [f, hτ.map_one], fun k hk x y ↦ ?_, fun m hm x ↦ ?_,
      fun m hm x ↦ ?_⟩, fun k hk x ↦ ?_⟩
    · change δc ^ k * τ ((hE.prefix_le hk).liftStarAlgHom (x * y)) =
        δc ^ k * τ ((hE.prefix_le hk).liftStarAlgHom (y * x))
      rw [map_mul (hE.prefix_le hk).liftStarAlgHom, map_mul (hE.prefix_le hk).liftStarAlgHom,
        hτ.map_mul_comm]
    · change δc ^ (m + 2) * τ ((hE.prefix_le hm).liftStarAlgHom (strandIncl x)) =
        δc * (δc ^ (m + 1) * τ ((hE.prefix_le (by omega)).liftStarAlgHom x))
      rw [show (hE.prefix_le hm).liftStarAlgHom (strandIncl x) =
          (hE.prefix_le (by omega)).liftStarAlgHom x from DFunLike.congr_fun (hcomp_step hm) x,
        pow_succ']; ring
    · change δc ^ (m + 2) *
          τ ((hE.prefix_le hm).liftStarAlgHom (strandIncl x * e δc (Fin.last m))) =
        δc ^ (m + 1) * τ ((hE.prefix_le (by omega)).liftStarAlgHom x)
      have hm1 : m + 1 ≤ N + 1 := by omega
      have hx_eq : (hE.prefix_le hm).liftStarAlgHom (strandIncl x) =
          (hE.prefix_le hm1).liftStarAlgHom x := DFunLike.congr_fun (hcomp_step hm) x
      have hw_mem : (hE.prefix_le hm1).liftStarAlgHom x ∈
          StarAlgebra.adjoin ℂ (Set.range fun j : Fin ((m + 1) - 1) ↦ E ⟨j, by omega⟩) := by
        rw [← (hE.prefix_le hm1).range_liftStarAlgHom]; exact ⟨x, rfl⟩
      rw [map_mul (hE.prefix_le hm).liftStarAlgHom, hx_eq, (hE.prefix_le hm).liftStarAlgHom_e,
        mul_smul_comm, map_smul, smul_eq_mul,
        show (⟨(Fin.last m : ℕ), by omega⟩ : Fin N) = ⟨m + 1 - 1, by omega⟩ by ext; simp,
        hmark (m + 1) (by omega) (by omega) _ hw_mem]
      have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      calc δc ^ (m + 2) * (δc * ((β : ℂ)⁻¹ * τ ((hE.prefix_le hm1).liftStarAlgHom x)))
          = δc ^ (m + 1) * ((δc * δc) * (β : ℂ)⁻¹) *
              τ ((hE.prefix_le hm1).liftStarAlgHom x) := by rw [pow_succ]; ring
        _ = _ := by rw [hδsq, mul_inv_cancel₀ hβ0, mul_one]
    · change 0 ≤ δc ^ k * τ ((hE.prefix_le hk).liftStarAlgHom (star x * x))
      rw [map_mul, map_star]
      have hpow : (0 : ℂ) ≤ δc ^ k := by
        dsimp [δc]; exact_mod_cast (by positivity : (0 : ℝ) ≤ Real.sqrt β ^ k)
      exact mul_nonneg hpow (τ.map_nonneg (star_mul_self_nonneg _))
  let F : ∀ N : ℕ, ∀ k, k ≤ N + 2 → TemperleyLieb ℂ δc k →ₗ[ℂ] ℂ :=
    fun N ↦ (hex (N + 1) (by omega)).choose
  have hF (N : ℕ) := (hex (N + 1) (by omega)).choose_spec
  let tr : ∀ n : ℕ, TemperleyLieb ℂ δc n →ₗ[ℂ] ℂ := fun n ↦ F n n (by omega)
  refine ⟨tr, ⟨fun n ↦ (hF n).1.map_one n (by omega),
    fun n x y ↦ (hF n).1.map_mul_comm n (by omega) x y, fun n x ↦ ?_, fun n x ↦ ?_⟩,
    fun n x ↦ (hF n).2 n (by omega) x⟩ <;>
  · dsimp [tr, F]
    rw [isPartialMarkov_eq (hF (n + 2)).1 (hF n).1 (n + 2) (by omega) (by omega),
      isPartialMarkov_eq (hF (n + 1)).1 (hF n).1 (n + 1) (by omega) (by omega)]
    first | exact (hF n).1.map_strandIncl n (by omega) x
          | exact (hF n).1.map_strandIncl_mul_e_last n (by omega) x

/-- **Jones's Index Rigidity and Realization Theorem** (`List.TFAE`): for $\beta > 0$ and
$\delta = \sqrt{\beta}$, admissibility $\beta \in \mathcal{J}$, positive Markov trace existence,
and tracial $C^*$-algebra Temperley–Lieb–Jones realization for every $N \ge 1$ are equivalent. -/
theorem jonesIndexRigidity_tfae {β : ℝ} (hβ : 0 < β) :
    List.TFAE
      [β ∈ jonesIndexValues,
        ∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) n →ₗ[ℂ] ℂ,
          IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr ∧
            ∀ (n : ℕ) (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) n), 0 ≤ tr n (star x * x),
        ∀ N : ℕ, 1 ≤ N →
          ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
            (τ : A →ₚ[ℂ] ℂ) (E : Fin N → A),
            τ.IsTracialState ∧ IsTLJProjectionFamily β (n := N + 1) E ∧
              ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N),
                ∀ w ∈ StarAlgebra.adjoin ℂ (Set.range fun j : Fin (k - 1) ↦ E ⟨j, by omega⟩),
                  τ (w * E ⟨k - 1, by omega⟩) = (β : ℂ)⁻¹ * τ w] := by
  tfae_have 1 → 3 := fun h1 N _ ↦ forall_exists_cstar_tlj_of_mem_jonesIndexValues h1 N
  tfae_have 3 → 2 := exists_positive_markovTrace_of_cstar_tlj hβ
  tfae_have 2 → 1 := fun ⟨_, htr, hnn⟩ ↦
    (sqrt_mem_jonesLoopParameters_iff hβ).mp
      (htr.mem_jonesLoopParameters_of_forall_nonneg (Real.sqrt_pos.mpr hβ) hnn)
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of Jones's index rigidity theorem. -/
theorem mem_jonesIndexValues_iff_exists_positive_markovTrace {β : ℝ} (hβ : 0 < β) :
    β ∈ jonesIndexValues ↔
      ∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) n →ₗ[ℂ] ℂ,
        IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr ∧
          ∀ (n : ℕ) (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) n), 0 ≤ tr n (star x * x) :=
  ⟨exists_positive_markovTrace_of_mem_jonesIndexValues, fun ⟨_, htr, hnn⟩ ↦
    (sqrt_mem_jonesLoopParameters_iff hβ).mp
      (htr.mem_jonesLoopParameters_of_forall_nonneg (Real.sqrt_pos.mpr hβ) hnn)⟩

/-- Equivalence `(i) ↔ (iii)` of Jones's index rigidity theorem. -/
theorem mem_jonesIndexValues_iff_forall_exists_cstar_tlj {β : ℝ} (hβ : 0 < β) :
    β ∈ jonesIndexValues ↔
      ∀ N : ℕ, 1 ≤ N →
        ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
          (τ : A →ₚ[ℂ] ℂ) (E : Fin N → A),
          τ.IsTracialState ∧ IsTLJProjectionFamily β (n := N + 1) E ∧
            ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N),
              ∀ w ∈ StarAlgebra.adjoin ℂ (Set.range fun j : Fin (k - 1) ↦ E ⟨j, by omega⟩),
                τ (w * E ⟨k - 1, by omega⟩) = (β : ℂ)⁻¹ * τ w :=
  ⟨fun h N _ ↦ forall_exists_cstar_tlj_of_mem_jonesIndexValues h N, fun h ↦
    (mem_jonesIndexValues_iff_exists_positive_markovTrace hβ).mpr
      (exists_positive_markovTrace_of_cstar_tlj hβ h)⟩

/-- Equivalence `(ii) ↔ (iii)` of Jones's index rigidity theorem. -/
theorem exists_positive_markovTrace_iff_forall_exists_cstar_tlj {β : ℝ} (hβ : 0 < β) :
    (∃ tr : ∀ n : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) n →ₗ[ℂ] ℂ,
      IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr ∧
        ∀ (n : ℕ) (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) n), 0 ≤ tr n (star x * x)) ↔
      ∀ N : ℕ, 1 ≤ N →
        ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
          (τ : A →ₚ[ℂ] ℂ) (E : Fin N → A),
          τ.IsTracialState ∧ IsTLJProjectionFamily β (n := N + 1) E ∧
            ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N),
              ∀ w ∈ StarAlgebra.adjoin ℂ (Set.range fun j : Fin (k - 1) ↦ E ⟨j, by omega⟩),
                τ (w * E ⟨k - 1, by omega⟩) = (β : ℂ)⁻¹ * τ w :=
  (mem_jonesIndexValues_iff_exists_positive_markovTrace hβ).symm.trans
    (mem_jonesIndexValues_iff_forall_exists_cstar_tlj hβ)

/-! ### Discrete-series Jones–Wenzl projection dichotomy -/

private lemma isUnit_qInt_pathLoopParam {m k : ℕ} (hk : k ≤ m - 1) :
    ∀ j ∈ Finset.Icc 1 k, IsUnit (qInt ℂ (pathLoopParam m : ℂ) j) := fun j hj ↦ by
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hqc : qInt ℂ (pathLoopParam m : ℂ) j = (qInt ℝ (pathLoopParam m) j : ℂ) :=
    (Complex.ofRealHom.map_qInt (pathLoopParam m) j).symm
  rw [hqc, pathLoopParam_def]
  exact (Complex.ofReal_ne_zero.mpr
    (qInt_two_mul_cos_pi_div_pos (show 0 < j by omega) (show j < m by omega)).ne').isUnit

/-- Discrete-series Jones–Wenzl non-vanishing ($m \ge 4$, $k \le m - 2$): $\pi_k(f_k)$ is a nonzero
star projection in $\mathcal{B}(\mathcal{H}_k)$ annihilated by $E_0, \dots, E_{k-2}$. -/
theorem isStarProjection_and_ne_zero_pathRep_jonesWenzl {m k : ℕ} (hm : 4 ≤ m)
    (hkm : k ≤ m - 2) :
    let hm3 : 3 ≤ m := by omega
    let fk := pathRepCoxeterPathAlgebra hm3 k (jonesWenzl (pathLoopParam m : ℂ) k)
    IsStarProjection fk ∧ fk ≠ 0 ∧
      ∀ i : Fin (k - 1), pathProj m k i * fk = 0 ∧ fk * pathProj m k i = 0 := by
  intro hm3 fk
  have hunit := isUnit_qInt_pathLoopParam (m := m) (k := k) (by omega)
  have hδ0 : (pathLoopParam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm3).ne'
  have he (i : Fin (k - 1)) : pathProj m k i =
      (pathLoopParam m : ℂ)⁻¹ • pathRepCoxeterPathAlgebra hm3 k (e (pathLoopParam m : ℂ) i) := by
    rw [pathRep_e_coxeter_path_algebra, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  refine ⟨⟨?_, by simp [fk, IsSelfAdjoint, ← map_star]⟩, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · simpa [fk, IsIdempotentElem, ← map_mul] using
      congrArg (pathRepCoxeterPathAlgebra hm3 k) (isIdempotentElem_jonesWenzl hunit).eq
  · intro h0
    have htr := (isMarkovTrace_pathMarkovTrace hm3).1.map_jonesWenzl k hunit
    rw [pathMarkovTrace_apply] at htr
    change (pathLoopParam m : ℂ) ^ k * pathState hm3 k fk = _ at htr
    have hqc : qInt ℂ (pathLoopParam m : ℂ) (k + 1) = (qInt ℝ (pathLoopParam m) (k + 1) : ℂ) :=
      (Complex.ofRealHom.map_qInt (pathLoopParam m) (k + 1)).symm
    rw [h0, map_zero, mul_zero, hqc, pathLoopParam_def] at htr
    exact (qInt_two_mul_cos_pi_div_pos (m := m) (n := k + 1) (by omega) (by omega)).ne'
      (Complex.ofReal_eq_zero.mp htr.symm)
  · change pathProj m k i * pathRepCoxeterPathAlgebra hm3 k (jonesWenzl _ k) = 0
    rw [he i, smul_mul_assoc, ← map_mul (pathRepCoxeterPathAlgebra hm3 k), e_mul_jonesWenzl hunit i,
      map_zero (pathRepCoxeterPathAlgebra hm3 k), smul_zero]
  · change pathRepCoxeterPathAlgebra hm3 k (jonesWenzl _ k) * pathProj m k i = 0
    rw [he i, mul_smul_comm, ← map_mul (pathRepCoxeterPathAlgebra hm3 k), jonesWenzl_mul_e hunit i,
      map_zero (pathRepCoxeterPathAlgebra hm3 k), smul_zero]

/-- Discrete-series Jones–Wenzl vanishing ($m \ge 4$): $\pi_{m-1}(f_{m-1}) = 0$ in the $A_{m-1}$
path model. -/
theorem pathRep_jonesWenzl_pred_eq_zero {m : ℕ} (hm : 4 ≤ m) :
    pathRepCoxeterPathAlgebra (by omega : 3 ≤ m) (m - 1)
      (jonesWenzl (pathLoopParam m : ℂ) (m - 1)) = 0 := by
  have hm3 : 3 ≤ m := by omega
  have hunit := isUnit_qInt_pathLoopParam (m := m) (k := m - 1) le_rfl
  have hδ0 : (pathLoopParam m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pathLoopParam_pos hm3).ne'
  set fk := pathRepCoxeterPathAlgebra hm3 (m - 1) (jonesWenzl (pathLoopParam m : ℂ) (m - 1))
  refine isFaithful_pathState hm3 (m - 1) fk ?_
  have hsf : star fk * fk = fk := by
    dsimp [fk]; rw [← map_star, ← map_mul, star_jonesWenzl, (isIdempotentElem_jonesWenzl hunit).eq]
  rw [hsf]
  have htr := (isMarkovTrace_pathMarkovTrace hm3).1.map_jonesWenzl (m - 1) hunit
  rw [pathMarkovTrace_apply] at htr
  change (pathLoopParam m : ℂ) ^ (m - 1) * pathState hm3 (m - 1) fk = _ at htr
  have hqc : qInt ℂ (pathLoopParam m : ℂ) (m - 1 + 1) = (0 : ℂ) := by
    rw [show m - 1 + 1 = m by omega]
    refine (Complex.ofRealHom.map_qInt (pathLoopParam m) m).symm.trans ?_
    rw [pathLoopParam_def, qInt_two_mul_cos_pi_div_eq_zero (by omega), map_zero]
  rw [hqc] at htr
  exact (mul_eq_zero.mp htr).resolve_left (pow_ne_zero _ hδ0)

end TauCeti.TemperleyLieb
