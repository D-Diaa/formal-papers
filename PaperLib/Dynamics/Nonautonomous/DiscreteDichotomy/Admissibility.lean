module

public import PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.Basic

import PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.GreenOperator
import Mathlib.LinearAlgebra.Projection

/-!
# Admissibility Characterization of Discrete Exponential Dichotomies

Characterization of uniform exponential dichotomies for discrete-time linear difference equations
`x (n + 1) = A n (x n)` on Banach spaces via bounded-sequence admissibility on `ℤ` and
`Set.Ici 0`, together with automatic closedness of the forward bounded-orbit subspace under closed
complementation. Backward half-line admissibility on `Set.Iic 0` lives in
`PaperLib.Dynamics.Nonautonomous.DiscreteDichotomy.BackwardAdmissibility`.

## Main declarations

- `PaperLib.Dynamics.hasIntExpDichotomy_univ_iff_admissible`: whole-line admissibility
  characterization on `Set.univ`.
- `PaperLib.Dynamics.isClosed_intStableSubspace_zero_of_admissible`: automatic closedness of
  `intStableSubspace A (Set.Ici 0) 0` under admissibility on `Set.Ici 0` and closed
  complementation.
- `PaperLib.Dynamics.hasIntExpDichotomy_Ici_zero_iff_admissible_closed`,
  `PaperLib.Dynamics.hasIntExpDichotomy_Ici_zero_iff_admissible`: forward half-line admissibility
  characterizations on `Set.Ici 0`.
-/

public section

open BoundedContinuousFunction Filter Topology

namespace PaperLib.Dynamics

section PrivateBcfHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private noncomputable def bddSeqOfBdd {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {f : α → X} (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖)) : α →ᵇ X := by
  classical
  exact ofNormedAddCommGroupDiscrete f (max 0 (Classical.choose hbdd)) fun n ↦
    le_max_of_le_right (Classical.choose_spec hbdd ⟨n, rfl⟩)

private lemma bddSeqOfBdd_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {f : α → X} (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖)) (a : α) :
    bddSeqOfBdd hbdd a = f a := rfl

private lemma bddAbove_range_norm_of_bcf {α : Type*} [TopologicalSpace α] (f : α →ᵇ X) :
    BddAbove (Set.range fun n ↦ ‖f n‖) :=
  ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact f.norm_coe_le_norm n⟩

private lemma bddAbove_const_zero {α : Type*} :
    BddAbove (Set.range fun _ : α ↦ ‖(0 : X)‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩

private lemma bddAbove_range_if {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → X) {M : ℝ}
    (hf : ∀ a, p a → ‖f a‖ ≤ M) : BddAbove (Set.range fun a ↦ ‖if p a then f a else 0‖) :=
  ⟨max 0 M, by rintro _ ⟨a, rfl⟩; dsimp only; split_ifs with h <;>
    [exact le_max_of_le_right (hf a h); simp]⟩

private lemma bddAbove_of_eq_zero_gt (f : ℕ → X) (N : ℕ) (hf : ∀ k, N < k → f k = 0) :
    BddAbove (Set.range fun k ↦ ‖f k‖) :=
  ⟨∑ k ∈ Finset.range (N + 1), ‖f k‖, by
    rintro _ ⟨k, rfl⟩; by_cases hk : k ≤ N
    · exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i)) (Finset.mem_range.mpr (by omega))
    · dsimp only; rw [hf k (not_le.mp hk), norm_zero]
      exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (f i)⟩

private lemma bddAbove_image_sub {α : Type*} {S : Set α} {f g : α → X}
    (hf : BddAbove ((fun a ↦ ‖f a‖) '' S)) (hg : BddAbove ((fun a ↦ ‖g a‖) '' S)) :
    BddAbove ((fun a ↦ ‖f a - g a‖) '' S) := by
  rcases hf with ⟨M₁, hM₁⟩; rcases hg with ⟨M₂, hM₂⟩; refine ⟨M₁ + M₂, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨a, ha, rfl⟩) (hM₂ ⟨a, ha, rfl⟩))

private noncomputable def evalBcfCLM {α : Type*} [TopologicalSpace α] (n : α) :
    (α →ᵇ X) →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by simpa using f.norm_coe_le_norm n

private lemma evalBcfCLM_apply {α : Type*} [TopologicalSpace α] (n : α) (f : α →ᵇ X) :
    evalBcfCLM (𝕜 := 𝕜) n f = f n := rfl

private noncomputable def singleBcfCLM {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [DecidableEq α] (m : α) : X →L[𝕜] (α →ᵇ X) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ofNormedAddCommGroupDiscrete (fun a ↦ if a = m then v else 0) ‖v‖
        fun a ↦ by split_ifs <;> simp
      map_add' := fun _ _ ↦ by
        ext a; simp only [FunLike.coe_add, Pi.add_apply, coe_ofNormedAddCommGroupDiscrete]
        split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext a; simp only [FunLike.coe_smul, Pi.smul_apply, coe_ofNormedAddCommGroupDiscrete,
          RingHom.id_apply]; split_ifs <;> simp }
    1 fun v ↦ by
      rw [one_mul]; exact norm_ofNormedAddCommGroup_le continuous_of_discreteTopology
        (norm_nonneg v) fun a ↦ by split_ifs <;> simp

private lemma singleBcfCLM_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [DecidableEq α] (m : α) (v : X) (a : α) :
    singleBcfCLM (𝕜 := 𝕜) m v a = if a = m then v else 0 := rfl

private lemma clm_id_sub_mem_ker {P : X →L[𝕜] X} (hP : IsIdempotentElem P) (v : X) :
    (ContinuousLinearMap.id 𝕜 X - P) v ∈ LinearMap.ker (P : X →ₗ[𝕜] X) := by
  rw [LinearMap.mem_ker]; change P (v - P v) = 0
  rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP.eq, sub_self]

private lemma isClosed_range_of_isIdempotentElem {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range (P : X →ₗ[𝕜] X) : Set X) := by
  have h : LinearMap.range (P : X →ₗ[𝕜] X) =
      LinearMap.ker ((ContinuousLinearMap.id 𝕜 X - P : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
    ext v; refine ⟨?_, fun hv ↦ ⟨v, (sub_eq_zero.mp (LinearMap.mem_ker.mp hv)).symm⟩⟩
    rintro ⟨u, rfl⟩; rw [LinearMap.mem_ker]; change P u - P (P u) = 0
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hP.eq, sub_self]
  exact h ▸ ContinuousLinearMap.isClosed_ker _

private lemma isCompl_range_ker_of_isIdempotentElem {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range (P : X →ₗ[𝕜] X)) (LinearMap.ker (P : X →ₗ[𝕜] X)) :=
  LinearMap.IsIdempotentElem.isCompl <| by
    rw [IsIdempotentElem]; ext v; exact DFunLike.congr_fun hP.eq v

private lemma comm_step_of_range_ker {T P₁ P₂ : X →L[𝕜] X}
    (hP₁ : IsIdempotentElem P₁) (hP₂ : IsIdempotentElem P₂)
    (hmap_r : ∀ v ∈ LinearMap.range (P₁ : X →ₗ[𝕜] X), T v ∈ LinearMap.range (P₂ : X →ₗ[𝕜] X))
    (hmap_k : ∀ v ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X), T v ∈ LinearMap.ker (P₂ : X →ₗ[𝕜] X)) :
    T.comp P₁ = P₂.comp T := by
  ext v; obtain ⟨w, hw⟩ := hmap_r (P₁ v) ⟨v, rfl⟩
  have hr : P₂ (T (P₁ v)) = T (P₁ v) := by
    change P₂ w = T (P₁ v) at hw; rw [← hw]; exact DFunLike.congr_fun hP₂.eq w
  have hk : P₂ (T (v - P₁ v)) = 0 :=
    LinearMap.mem_ker.mp <| hmap_k (v - P₁ v) (clm_id_sub_mem_ker hP₁ v)
  change T (P₁ v) = P₂ (T v); rw [map_sub, map_sub, sub_eq_zero] at hk
  exact hr.symm.trans hk.symm

private lemma norm_eval_comp_single_le {α β : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [DecidableEq α] [TopologicalSpace β]
    (Γ : (α →ᵇ X) →L[𝕜] (β →ᵇ X)) (b : β) (a : α) :
    ‖(evalBcfCLM (𝕜 := 𝕜) b).comp (Γ.comp (singleBcfCLM (𝕜 := 𝕜) a))‖ ≤ ‖Γ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    ((Γ (singleBcfCLM (𝕜 := 𝕜) a v)).norm_coe_le_norm b).trans <| (Γ.le_opNorm _).trans <|
      mul_le_mul_of_nonneg_left ((BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun x ↦ by
        simp only [singleBcfCLM_apply]; split_ifs <;> simp) (norm_nonneg _)

private lemma norm_id_sub_apply_le {P : X →L[𝕜] X} {D : ℝ} (hP : ‖P‖ ≤ D) (v : X) :
    ‖(ContinuousLinearMap.id 𝕜 X - P) v‖ ≤ (1 + D) * ‖v‖ :=
  (norm_sub_le v (P v)).trans ((add_le_add_right ((P.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg v))) _).trans_eq (by ring))

end PrivateBcfHelpers

/-! ### 1. Whole-line admissibility characterization -/

section UnivAdmissibility

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private abbrev UnivAdm (A : ℤ → X →L[𝕜] X) : Prop :=
  ∀ y : ℤ → X, BddAbove (Set.range fun n ↦ ‖y n‖) →
    ∃! x : ℤ → X, BddAbove (Set.range fun n ↦ ‖x n‖) ∧ ∀ n : ℤ, x (n + 1) = A n (x n) + y n

omit [CompleteSpace X] in
private lemma eq_univSol {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) {y : ℤ → X}
    {x₁ x₂ : ℤ → X} (hb₁ : BddAbove (Set.range fun n ↦ ‖x₁ n‖))
    (hb₂ : BddAbove (Set.range fun n ↦ ‖x₂ n‖))
    (hx₁ : ∀ n : ℤ, x₁ (n + 1) = A n (x₁ n) + y n)
    (hx₂ : ∀ n : ℤ, x₂ (n + 1) = A n (x₂ n) + y n) (n : ℤ) : x₁ n = x₂ n := by
  have hbd : BddAbove (Set.range fun k ↦ ‖x₁ k - x₂ k‖) := by
    rw [← Set.image_univ]; exact bddAbove_image_sub (by simpa [Set.image_univ] using hb₁)
      (by simpa [Set.image_univ] using hb₂)
  exact sub_eq_zero.mp (congrArg (fun f : ℤ → X ↦ f n)
    ((hadm 0 bddAbove_const_zero).unique ⟨hbd, fun k ↦ by rw [hx₁ k, hx₂ k, map_sub]; simp⟩
      ⟨bddAbove_const_zero, fun _ ↦ by simp⟩))

private noncomputable def univSolCLM {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) :
    (ℤ →ᵇ X) →L[𝕜] (ℤ →ᵇ X) :=
  intStepSolCLM A (⊤ : Submodule 𝕜 X) isClosed_univ 0 id (· + 1) id
    (fun y ↦ bddSeqOfBdd (Classical.choose_spec (hadm y (bddAbove_range_norm_of_bcf y))).1.1)
    (fun y ↦ ⟨trivial, (Classical.choose_spec (hadm y (bddAbove_range_norm_of_bcf y))).1.2⟩)
    fun y x _ hx ↦ by
      ext n; exact eq_univSol hadm (bddAbove_range_norm_of_bcf x) (bddAbove_range_norm_of_bcf _)
        hx (Classical.choose_spec (hadm y (bddAbove_range_norm_of_bcf y))).1.2 n

private lemma univSolCLM_spec {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (y : ℤ →ᵇ X) (n : ℤ) :
    univSolCLM hadm y (n + 1) = A n (univSolCLM hadm y n) + y n := by
  rw [univSolCLM, intStepSolCLM_apply]
  exact (Classical.choose_spec (hadm y (bddAbove_range_norm_of_bcf y))).1.2 n

private lemma eq_univSolCLM {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) {y : ℤ →ᵇ X} {x : ℤ → X}
    (hbdd : BddAbove (Set.range fun n ↦ ‖x n‖))
    (hx : ∀ n : ℤ, x (n + 1) = A n (x n) + y n) (n : ℤ) : x n = univSolCLM hadm y n :=
  eq_univSol hadm hbdd (bddAbove_range_norm_of_bcf _) hx (univSolCLM_spec hadm y) n

private noncomputable def univProj {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ) : X →L[𝕜] X :=
  (evalBcfCLM (𝕜 := 𝕜) n).comp ((univSolCLM hadm).comp (singleBcfCLM (𝕜 := 𝕜) (n - 1)))

private lemma univProj_mem_stable {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ) (v : X) :
    univProj hadm n v ∈ intStableSubspace A Set.univ n := by
  let x := univSolCLM hadm (singleBcfCLM (𝕜 := 𝕜) (n - 1) v)
  refine ⟨‖x‖, ?_⟩; rintro _ ⟨m, ⟨_, hnm⟩, rfl⟩; dsimp only
  have hm_eq := eq_intEvol_apply_of_ordConnected Set.ordConnected_Ici (fun k hk ↦ by
    have hkn : n ≤ k := Set.mem_Ici.mp (stepDomain_subset _ hk)
    simpa [singleBcfCLM_apply, show k ≠ n - 1 by omega] using
      univSolCLM_spec hadm (singleBcfCLM (𝕜 := 𝕜) (n - 1) v) k)
    (Set.mem_Ici.mpr hnm) (Set.mem_Ici.mpr le_rfl) hnm
  change ‖intEvol A m n (x n)‖ ≤ ‖x‖; rw [← hm_eq]; exact x.norm_coe_le_norm m

private lemma univProj_eq_self_of_stable {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) {n : ℤ} {v : X}
    (hv : v ∈ intStableSubspace A Set.univ n) : univProj hadm n v = v := by
  rcases hv with ⟨M, hM⟩
  let x : ℤ → X := fun k ↦ if n ≤ k then intEvol A k n v else 0
  have hbdd := bddAbove_range_if (n ≤ ·) (fun k ↦ intEvol A k n v) fun k hnk ↦
    hM ⟨k, ⟨Set.mem_univ k, hnk⟩, rfl⟩
  have hstep : ∀ k : ℤ, x (k + 1) = A k (x k) + singleBcfCLM (𝕜 := 𝕜) (n - 1) v k := fun k ↦ by
    rcases lt_trichotomy (k + 1) n with hk1 | hk1 | hk1
    · simp [x, show ¬ (n ≤ k + 1) by omega, show ¬ (n ≤ k) by omega, singleBcfCLM_apply,
        show k ≠ n - 1 by omega]
    · simp [x, show k = n - 1 by omega, singleBcfCLM_apply]
    · have hk : n ≤ k := by omega
      simp [x, show n ≤ k + 1 by omega, hk, singleBcfCLM_apply, show k ≠ n - 1 by omega,
        DFunLike.congr_fun (intEvol_add_one_left A hk) v]
  simpa [x, univProj, evalBcfCLM_apply] using (eq_univSolCLM hadm hbdd hstep n).symm

private lemma isIdempotentElem_univProj {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ) :
    IsIdempotentElem (univProj hadm n) := by
  rw [IsIdempotentElem]; ext v
  exact univProj_eq_self_of_stable hadm (univProj_mem_stable hadm n v)

private lemma id_sub_univProj_mem_unstable {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ)
    (v : X) :
    (ContinuousLinearMap.id 𝕜 X - univProj hadm n) v ∈ intUnstableSubspace A Set.univ n := by
  let x := univSolCLM hadm (singleBcfCLM (𝕜 := 𝕜) (n - 1) v)
  let z : ℤ → X := fun k ↦ if k < n then -(x k) else v - x n
  refine ⟨z, ⟨max ‖x‖ ‖v - x n‖, ?_⟩, by simp [z]; rfl, fun k _ hkn ↦ ?_⟩
  · rintro _ ⟨k, _, rfl⟩; dsimp only [z]
    split_ifs <;> [exact le_max_of_le_left (by simpa using x.norm_coe_le_norm k);
      exact le_max_of_le_right le_rfl]
  · by_cases hkn1 : k + 1 < n
    · have hstep := univSolCLM_spec hadm (singleBcfCLM (𝕜 := 𝕜) (n - 1) v) k
      simp only [singleBcfCLM_apply, show k ≠ n - 1 by omega, ↓reduceIte, add_zero] at hstep
      simp [z, hkn1, show k < n by omega, show x (k + 1) = A k (x k) from hstep, map_neg]
    · have hstep := univSolCLM_spec hadm (singleBcfCLM (𝕜 := 𝕜) (n - 1) v) (n - 1)
      simp only [sub_add_cancel, singleBcfCLM_apply, ↓reduceIte] at hstep
      simp only [z, show k = n - 1 by omega, sub_add_cancel, lt_irrefl, ↓reduceIte,
        show n - 1 < n by omega, map_neg]; rw [hstep]; abel

private lemma univProj_eq_zero_of_unstable {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) {n : ℤ} {v : X}
    (hv : v ∈ intUnstableSubspace A Set.univ n) : univProj hadm n v = 0 := by
  rw [mem_intUnstableSubspace_univ_iff] at hv; rcases hv with ⟨z, ⟨M, hM⟩, hzn, hzstep⟩
  let x : ℤ → X := fun k ↦ if k < n then -(z k) else 0
  have hbdd := bddAbove_range_if (· < n) (fun k ↦ -(z k)) fun k hkn ↦ by
    rw [norm_neg]; exact hM ⟨k, hkn.le, rfl⟩
  have hstep : ∀ k : ℤ, x (k + 1) = A k (x k) + singleBcfCLM (𝕜 := 𝕜) (n - 1) v k := fun k ↦ by
    rcases lt_trichotomy (k + 1) n with hk1 | hk1 | hk1
    · have hz := hzstep (k + 1) hk1.le; simp only [add_sub_cancel_right] at hz
      simp [x, hk1, show k < n by omega, singleBcfCLM_apply, show k ≠ n - 1 by omega, hz, map_neg]
    · have hz := hzstep n le_rfl; rw [hzn] at hz
      simp [x, show k = n - 1 by omega, singleBcfCLM_apply, hz, map_neg]
    · simp [x, show ¬ (k + 1 < n) by omega, show ¬ (k < n) by omega, singleBcfCLM_apply,
        show k ≠ n - 1 by omega]
  simpa [x, univProj, evalBcfCLM_apply] using (eq_univSolCLM hadm hbdd hstep n).symm

private lemma ker_univProj_eq {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ) :
    LinearMap.ker (univProj hadm n : X →ₗ[𝕜] X) = intUnstableSubspace A Set.univ n := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ LinearMap.mem_ker.mpr (univProj_eq_zero_of_unstable hadm hv)⟩
  have hv0 : univProj hadm n v = 0 := LinearMap.mem_ker.mp hv
  simpa [hv0] using id_sub_univProj_mem_unstable hadm n v

private lemma univProj_comm_step {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ) :
    (A n).comp (univProj hadm n) = (univProj hadm (n + 1)).comp (A n) :=
  comm_step_of_range_ker (isIdempotentElem_univProj hadm n)
    (isIdempotentElem_univProj hadm (n + 1))
    (by rintro _ ⟨v, rfl⟩; exact ⟨A n (univProj hadm n v),
        univProj_eq_self_of_stable hadm
          (step_mem_intStableSubspace n (univProj_mem_stable hadm n v))⟩)
    fun v hv ↦ by rw [ker_univProj_eq hadm] at hv ⊢; exact step_mem_intUnstableSubspace hv

private lemma univProj_isIntKerIso_step {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A) (n : ℤ) :
    IsIntKerIso (A n) (univProj hadm n) (univProj hadm (n + 1)) := by
  rw [isIntKerIso_iff_bijOn, ker_univProj_eq hadm, ker_univProj_eq hadm]
  refine ⟨fun v hv ↦ step_mem_intUnstableSubspace hv, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_,
    fun w hw ↦ exists_preimage_intUnstableSubspace (fun _ _ ↦ Set.mem_univ _) hw⟩
  obtain ⟨z', ⟨M, hM⟩, hzn, hz0, hzstep⟩ := exists_zero_tail_intUnstableSubspace
    (fun _ _ ↦ Set.mem_univ _) (Submodule.sub_mem _ hv₁ hv₂) (by rw [map_sub, heq, sub_self])
  have hbdd : BddAbove (Set.range fun k ↦ ‖z' k‖) := ⟨max 0 M, by
    rintro _ ⟨k, rfl⟩; by_cases hk : k ≤ n
    · exact le_max_of_le_right (hM ⟨k, hk, rfl⟩)
    · simp [hz0 k (not_le.mp hk)]⟩
  have hz_zero : z' n = 0 :=
    eq_univSol hadm hbdd bddAbove_const_zero (y := 0) (fun k ↦ by simp [hzstep k])
      (fun _ ↦ by simp) n
  exact sub_eq_zero.mp (hzn ▸ hz_zero)

private lemma univ_forward_decay {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A)
    {M : ℝ} (hM : 1 < M) (hΓ : ‖univSolCLM hadm‖ ≤ M) {m n : ℤ} (hnm : n ≤ m) (v : X) :
    ‖((intEvol A m n).comp (univProj hadm n)) v‖ ≤
      M ^ 2 * Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (n : ℝ))) * ‖v‖ := by
  let w₀ := univProj hadm n v
  have hw₀_le : ‖w₀‖ ≤ M * ‖v‖ := ((univProj hadm n).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((norm_eval_comp_single_le (univSolCLM hadm) n (n - 1)).trans hΓ)
      (norm_nonneg v))
  rcases univProj_mem_stable hadm n v with ⟨B, hB⟩
  simpa [ContinuousLinearMap.comp_apply, sq] using
    intEvol_norm_le_of_perronTest (univSolCLM hadm) id A w₀ v hnm hM (by linarith) hΓ hw₀_le
      fun m' _ C₀ y yB x _ hyB hx_lt hx_step hx_ge ↦ ⟨n + (m' : ℤ), by
        have hxbdd : BddAbove (Set.range fun j : ℤ ↦ ‖x j‖) :=
          ⟨max 0 C₀ * max 0 B, by
            rintro _ ⟨j, rfl⟩; dsimp only
            by_cases hj : j < n
            · rw [hx_lt j hj, norm_zero]; positivity
            · rcases hx_ge j (not_lt.mp hj) with ⟨c, hc0, hcC, hxj⟩
              rw [hxj, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc0]
              exact mul_le_mul (hcC.trans (le_max_right 0 C₀))
                (le_trans (hB ⟨j, ⟨Set.mem_univ _, not_lt.mp hj⟩, rfl⟩) (le_max_right 0 B))
                (norm_nonneg _) (le_max_of_le_left le_rfl)⟩
        exact eq_univSolCLM hadm hxbdd
          (fun j ↦ by rw [hx_step j, hyB j]; rfl) _⟩

private lemma univ_backward_decay {A : ℤ → X →L[𝕜] X} (hadm : UnivAdm A)
    {M : ℝ} (hM : 1 < M) (hΓ : ‖univSolCLM hadm‖ ≤ M) {m n : ℤ} (hmn : m ≤ n) (v : X) :
    ‖intEvolBack A (univProj hadm) m n v‖ ≤
      M * (1 + 1 / M) * (1 + M) *
        Real.exp (-Real.log (1 + 1 / M) * ((n : ℝ) - (m : ℝ))) * ‖v‖ := by
  let P := univProj hadm
  have hPidem : ∀ k ∈ (Set.univ : Set ℤ), IsIdempotentElem (P k) :=
    fun k _ ↦ isIdempotentElem_univProj hadm k
  have hker_v : (ContinuousLinearMap.id 𝕜 X - P n) v ∈ intUnstableSubspace A Set.univ n := by
    rw [← ker_univProj_eq hadm n]; exact clm_id_sub_mem_ker (hPidem n (Set.mem_univ n)) v
  rw [mem_intUnstableSubspace_univ_iff] at hker_v; rcases hker_v with ⟨z, ⟨B, hB⟩, hzn, hzstep⟩
  have hzm_unst : z m ∈ intUnstableSubspace A Set.univ m := by
    rw [mem_intUnstableSubspace_univ_iff]
    exact ⟨z, ⟨B, fun _ ⟨k, (hk : k ≤ m), h⟩ ↦ hB ⟨k, hk.trans hmn, h⟩⟩, rfl,
      fun k (hk : k ≤ m) ↦ hzstep k (hk.trans hmn)⟩
  rw [← ker_univProj_eq hadm m] at hzm_unst
  have hPn_le : ‖P n‖ ≤ M := (norm_eval_comp_single_le (univSolCLM hadm) n (n - 1)).trans hΓ
  exact intEvolBack_norm_le_of_perronTest Set.ordConnected_univ (univSolCLM hadm) Set.univ id
    hPidem (fun k _ ↦ univProj_isIntKerIso_step hadm k) (Set.mem_univ m) (Set.mem_univ n) hmn hM
    (by linarith) hΓ v (LinearMap.mem_ker.mp hzm_unst) hzn
    (hzn ▸ norm_id_sub_apply_le hPn_le v) (fun _ _ _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    (fun k _ hkn ↦ by simpa [add_sub_cancel_right] using hzstep (k + 1) hkn)
    fun m' _ c₀ hc₀ y yB x _ _ hx_ge hx_le hx_step ↦ ⟨m + (m' : ℤ), by
      let F := ∑ k ∈ Finset.Icc m n, ‖x k‖
      have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hxbdd : BddAbove (Set.range fun j : ℤ ↦ ‖x j‖) := ⟨max 0 (c₀ * max 0 B) + F, by
        rintro _ ⟨j, rfl⟩; dsimp only
        by_cases hj1 : n ≤ j
        · rw [hx_ge j hj1, norm_zero]; exact add_nonneg (le_max_left _ _) hF0
        · by_cases hj2 : j ≤ m
          · rw [hx_le j hj2, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc₀]
            exact (mul_le_mul_of_nonneg_left
              (le_trans (hB ⟨j, hj2.trans hmn, rfl⟩) (le_max_right 0 B)) hc₀).trans
              ((le_max_right 0 _).trans (le_add_of_nonneg_right hF0))
          · exact (Finset.single_le_sum (s := Finset.Icc m n) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_Icc.mpr ⟨(not_le.mp hj2).le, (not_le.mp hj1).le⟩)).trans
              (le_add_of_nonneg_left (le_max_left _ _))⟩
      exact eq_univSolCLM hadm hxbdd (fun j ↦ by simpa [id] using hx_step j) _⟩

/-- Henry's whole-line admissibility theorem (Henry 1982, Theorem 7.6.5): over a Banach space `X`,
`x (n + 1) = A n (x n)` admits a uniform exponential dichotomy on `ℤ` if and only if for every
bounded sequence `y : ℤ → X`, the inhomogeneous equation `x (n + 1) = A n (x n) + y n` admits a
unique bounded solution `x : ℤ → X`. -/
theorem hasIntExpDichotomy_univ_iff_admissible {A : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomy Set.univ A ↔
      ∀ y : ℤ → X, BddAbove (Set.range fun n ↦ ‖y n‖) →
        ∃! x : ℤ → X, BddAbove (Set.range fun n ↦ ‖x n‖) ∧
          ∀ n : ℤ, x (n + 1) = A n (x n) + y n := by
  constructor
  · rintro ⟨P, K, α, hd⟩ y hbdd; rcases hbdd with ⟨M₀, hM₀⟩
    let M := max 0 M₀
    have hMy : ∀ j ∈ stepDomain (Set.univ : Set ℤ), ‖y j‖ ≤ M :=
      fun j _ ↦ le_max_of_le_right (hM₀ ⟨j, rfl⟩)
    have hsol := bddAbove_intGreenSol hd (le_max_left 0 M₀) hMy
    have hstep : ∀ n : ℤ, intGreenSol Set.univ A P y (n + 1) =
        A n (intGreenSol Set.univ A P y n) + y n :=
      fun n ↦ intGreenSol_step Set.ordConnected_univ hd (le_max_left 0 M₀) hMy
        (by simp [stepDomain_univ])
    refine ⟨intGreenSol Set.univ A P y, ⟨by simpa using hsol, hstep⟩, ?_⟩
    rintro x ⟨hxbdd, hxstep⟩; funext n
    have hdiff_bdd : BddAbove (Set.range fun k ↦ ‖x k - intGreenSol Set.univ A P y k‖) := by
      rw [← Set.image_univ]; exact bddAbove_image_sub (by simpa using hxbdd) hsol
    exact sub_eq_zero.mp (eq_zero_of_bdd_homog_univ ⟨P, K, α, hd⟩ hdiff_bdd (fun k ↦ by
      rw [hxstep k, hstep k, map_sub]; abel) n)
  · intro hadm
    let M : ℝ := max 2 ‖univSolCLM hadm‖
    have hM : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact hasIntExpDichotomy_of_decay (by positivity)
      (Real.log_pos (lt_add_of_pos_right 1 (by positivity)))
      (fun n _ ↦ isIdempotentElem_univProj hadm n)
      (fun n _ ↦ ⟨univProj_comm_step hadm n, univProj_isIntKerIso_step hadm n⟩)
      (fun m _ n _ hnm v ↦ univ_forward_decay hadm hM (le_max_right _ _) hnm v)
      (fun m _ n _ hmn v ↦ univ_backward_decay hadm hM (le_max_right _ _) hmn v)

end UnivAdmissibility

/-! ### 2. Forward half-line admissibility and automatic closedness on `Set.Ici 0` -/

section IciAdmissibility

private abbrev IciAdm {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : ℤ → X →L[𝕜] X) : Prop :=
  ∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Ici 0) →
    ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Ici 0) ∧
      ∀ n ∈ Set.Ici (0 : ℤ), x (n + 1) = A n (x n) + y n

private abbrev IciComp {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (A : ℤ → X →L[𝕜] X) : Prop :=
  PaperLib.Submodule.HasClosedComplement (intStableSubspace A (Set.Ici 0) 0)

section IciClosed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

private noncomputable abbrev iciCompl {A : ℤ → X →L[𝕜] X} (hcomp : IciComp A) : Submodule 𝕜 X :=
  Classical.choose hcomp

omit [CompleteSpace X] in
private lemma eq_iciSol {A : ℤ → X →L[𝕜] X} (hcomp : IciComp A) {y : ℕ → X} {x₁ x₂ : ℕ → X}
    (hb₁ : BddAbove (Set.range fun n ↦ ‖x₁ n‖)) (hb₂ : BddAbove (Set.range fun n ↦ ‖x₂ n‖))
    (hx₁0 : x₁ 0 ∈ iciCompl hcomp) (hx₂0 : x₂ 0 ∈ iciCompl hcomp)
    (hx₁ : ∀ k : ℕ, x₁ (k + 1) = A k (x₁ k) + y k)
    (hx₂ : ∀ k : ℕ, x₂ (k + 1) = A k (x₂ k) + y k) (n : ℕ) : x₁ n = x₂ n := by
  let d : ℕ → X := fun k ↦ x₁ k - x₂ k
  have hev : ∀ k : ℕ, intEvol A (k : ℤ) 0 (d 0) = d k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, intEvol_add_one_left A (by omega),
        ContinuousLinearMap.comp_apply, ih]; simp [d, hx₁ k, hx₂ k, map_sub]
  rcases hb₁ with ⟨M₁, hM₁⟩; rcases hb₂ with ⟨M₂, hM₂⟩
  have hd_st : d 0 ∈ intStableSubspace A (Set.Ici 0) 0 := ⟨M₁ + M₂, by
    rintro _ ⟨m, ⟨hm0, _⟩, rfl⟩; dsimp only; have _ : 0 ≤ m := Set.mem_Ici.mp hm0
    rw [show m = ((m.toNat : ℕ) : ℤ) by omega, hev m.toNat]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨m.toNat, rfl⟩) (hM₂ ⟨m.toNat, rfl⟩))⟩
  have hd0 : d 0 = 0 := Submodule.disjoint_def.mp (Classical.choose_spec hcomp).2.disjoint
    (d 0) hd_st ((iciCompl hcomp).sub_mem hx₁0 hx₂0)
  exact sub_eq_zero.mp (by change d n = 0; rw [← hev n, hd0, map_zero])

omit [CompleteSpace X] in
private lemma exists_iciSol {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    (y : ℕ →ᵇ X) :
    ∃ x : ℕ →ᵇ X, x 0 ∈ iciCompl hcomp ∧ ∀ k : ℕ, x (k + 1) = A k (x k) + y k := by
  let yZ : ℤ → X := fun n ↦ if 0 ≤ n then y n.toNat else 0
  rcases hadm yZ ⟨‖y‖, by rintro _ ⟨n, hn, rfl⟩; simp [yZ, Set.mem_Ici.mp hn,
    y.norm_coe_le_norm]⟩ with ⟨x₀, ⟨M₀, hM₀⟩, hx₀⟩
  obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp
    ((Classical.choose_spec hcomp).2.codisjoint.eq_top ▸ Submodule.mem_top :
      x₀ 0 ∈ intStableSubspace A (Set.Ici 0) 0 ⊔ iciCompl hcomp)
  rcases hs with ⟨Ms, hMs⟩
  let xf : ℕ → X := fun n ↦ x₀ n - intEvol A n 0 s
  have hxb : BddAbove (Set.range fun n ↦ ‖xf n‖) := ⟨M₀ + Ms, by
    rintro _ ⟨n, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add
      (hM₀ ⟨n, Int.natCast_nonneg n, rfl⟩)
      (hMs ⟨n, ⟨Int.natCast_nonneg n, Int.natCast_nonneg n⟩, rfl⟩))⟩
  refine ⟨bddSeqOfBdd hxb, by simpa [bddSeqOfBdd_apply, xf, ← hsz] using hz, fun k ↦ ?_⟩
  simp only [bddSeqOfBdd_apply, xf, Nat.cast_add, Nat.cast_one]
  rw [hx₀ (k : ℤ) (Int.natCast_nonneg k), intEvol_add_one_left A (Int.natCast_nonneg k),
    ContinuousLinearMap.comp_apply, map_sub]; simp [yZ, Int.natCast_nonneg k]; abel

private noncomputable def iciSolCLM {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A) :
    (ℕ →ᵇ X) →L[𝕜] (ℕ →ᵇ X) :=
  intStepSolCLM A (iciCompl hcomp) (Classical.choose_spec hcomp).1 0 id (· + 1) Nat.cast
    (fun y ↦ Classical.choose (exists_iciSol hadm hcomp y))
    (fun y ↦ Classical.choose_spec (exists_iciSol hadm hcomp y))
    fun y x hx0 hx ↦ by
      ext n; exact eq_iciSol hcomp (bddAbove_range_norm_of_bcf x) (bddAbove_range_norm_of_bcf _)
        hx0 (Classical.choose_spec (exists_iciSol hadm hcomp y)).1 hx
        (Classical.choose_spec (exists_iciSol hadm hcomp y)).2 n

private lemma iciSolCLM_spec {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    (y : ℕ →ᵇ X) :
    iciSolCLM hadm hcomp y 0 ∈ iciCompl hcomp ∧
      ∀ k : ℕ, iciSolCLM hadm hcomp y (k + 1) = A k (iciSolCLM hadm hcomp y k) + y k := by
  rw [iciSolCLM, intStepSolCLM_apply]; exact Classical.choose_spec (exists_iciSol hadm hcomp y)

private lemma eq_iciSolCLM {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    (y : ℕ →ᵇ X) {x : ℕ → X} (hb : BddAbove (Set.range fun n ↦ ‖x n‖))
    (hx0 : x 0 ∈ iciCompl hcomp) (hx : ∀ k : ℕ, x (k + 1) = A k (x k) + y k) (n : ℕ) :
    x n = iciSolCLM hadm hcomp y n :=
  eq_iciSol hcomp hb (bddAbove_range_norm_of_bcf _) hx0 (iciSolCLM_spec hadm hcomp y).1 hx
    (iciSolCLM_spec hadm hcomp y).2 n

private noncomputable def iciProj {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    (n : ℤ) : X →L[𝕜] X :=
  if n ≤ 0 then
    ContinuousLinearMap.id 𝕜 X - (evalBcfCLM (𝕜 := 𝕜) 0).comp
      ((iciSolCLM hadm hcomp).comp ((singleBcfCLM (𝕜 := 𝕜) 0).comp (-A 0)))
  else
    (evalBcfCLM (𝕜 := 𝕜) n.toNat).comp
      ((iciSolCLM hadm hcomp).comp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1)))

private lemma iciProj_pos {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 < n) (v : X) :
    iciProj hadm hcomp n v =
      iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v) n.toNat := by
  simp [iciProj, not_le.mpr hn, evalBcfCLM_apply]

private lemma iciProj_mem_stable {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) (v : X) : iciProj hadm hcomp n v ∈ intStableSubspace A (Set.Ici 0) n := by
  rcases eq_or_lt_of_le hn with rfl | hn_pos
  · let x := iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 v))
    have hev : ∀ k : ℕ, 1 ≤ k → intEvol A k 0 (v - x 0) = -(x k) := fun k hk ↦ by
      induction k with | zero => omega | succ k ih =>
        have hsk := (iciSolCLM_spec hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 v))).2 k
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk1
        · simp only [Nat.cast_zero, zero_add, singleBcfCLM_apply, ↓reduceIte] at hsk
          rw [Nat.cast_one, show (1 : ℤ) = 0 + 1 by rfl, intEvol_add_one_self, map_sub, hsk]; abel
        · simp only [singleBcfCLM_apply, show k ≠ 0 by omega, ↓reduceIte, add_zero] at hsk
          rw [Nat.cast_add, Nat.cast_one, intEvol_add_one_left A (Int.natCast_nonneg k),
            ContinuousLinearMap.comp_apply, ih hk1, hsk, map_neg]
    refine ⟨max ‖v - x 0‖ ‖x‖, ?_⟩; rintro _ ⟨m, ⟨hm0, _⟩, rfl⟩
    change ‖intEvol A m 0 (v - x 0)‖ ≤ max ‖v - x 0‖ ‖x‖
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hm0) with rfl | hm_pos
    · simp
    · rw [show m = (m.toNat : ℤ) by omega, hev m.toNat (by omega), norm_neg]
      exact le_max_of_le_right (x.norm_coe_le_norm m.toNat)
  · let x := iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v)
    have hev : ∀ d : ℕ, intEvol A (n + (d : ℤ)) n (x n.toNat) = x (n.toNat + d) := fun d ↦ by
      induction d with | zero => simp | succ d ih =>
        have hsk := (iciSolCLM_spec hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v)).2
          (n.toNat + d)
        simp only [singleBcfCLM_apply, show n.toNat + d ≠ n.toNat - 1 by omega, ↓reduceIte,
          add_zero, show ((n.toNat + d : ℕ) : ℤ) = n + (d : ℤ) by omega] at hsk
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, intEvol_add_one_left A (by omega),
          ContinuousLinearMap.comp_apply, ih, ← hsk, add_assoc]
    refine ⟨‖x‖, ?_⟩; rintro _ ⟨m, ⟨_, hnm⟩, rfl⟩; dsimp only
    rw [iciProj_pos hadm hcomp hn_pos, show m = n + ((m - n).toNat : ℤ) by omega, hev]
    exact x.norm_coe_le_norm _

private lemma iciProj_eq_self_of_stable {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) {v : X} (hv : v ∈ intStableSubspace A (Set.Ici 0) n) :
    iciProj hadm hcomp n v = v := by
  rcases hv with ⟨M, hM⟩
  rcases eq_or_lt_of_le hn with rfl | hn_pos
  · let x : ℕ → X := fun k ↦ if k ≠ 0 then -(intEvol A k 0 v) else 0
    have hbdd := bddAbove_range_if (· ≠ 0) (fun k : ℕ ↦ -(intEvol A k 0 v)) fun k _ ↦ by
      rw [norm_neg]; exact hM ⟨k, ⟨Int.natCast_nonneg k, Int.natCast_nonneg k⟩, rfl⟩
    have hx := eq_iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 v)) (x := x) hbdd
      (by simp [x]) (fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk
        · simp only [x, zero_add, Nat.cast_one, one_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte,
            singleBcfCLM_apply, not_true_eq_false, map_zero, zero_add]
          rw [show (1 : ℤ) = 0 + 1 by rfl, intEvol_add_one_self]
        · simp [x, hk, singleBcfCLM_apply, Nat.cast_add, Nat.cast_one,
            intEvol_add_one_left A (Int.natCast_nonneg k)]) 0
    change v - iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 v)) 0 = v
    rw [← hx]; simp [x]
  · let x : ℕ → X := fun k ↦ if n ≤ (k : ℤ) then intEvol A k n v else 0
    have hbdd := bddAbove_range_if (fun k : ℕ ↦ n ≤ (k : ℤ)) (fun k : ℕ ↦ intEvol A k n v)
      fun k hnk ↦ hM ⟨k, ⟨Int.natCast_nonneg k, hnk⟩, rfl⟩
    have hx := eq_iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v) (x := x) hbdd
      (by dsimp [x]; simp [not_le.mpr hn_pos, (iciCompl hcomp).zero_mem]) (fun k ↦ by
        dsimp only [x]; rw [singleBcfCLM_apply]
        by_cases hk1 : n ≤ (k : ℤ) + 1 <;> by_cases hk : n ≤ (k : ℤ)
        · simp [hk1, hk, show k ≠ n.toNat - 1 by omega, Nat.cast_add, Nat.cast_one,
            intEvol_add_one_left A hk]
        · simp only [Nat.cast_add, Nat.cast_one, hk1, hk, ↓reduceIte, map_zero, zero_add]
          rw [show (k : ℤ) + 1 = n by omega, intEvol_self, ContinuousLinearMap.id_apply]
          simp [show k = n.toNat - 1 by omega]
        · omega
        · simp [hk1, hk, show k ≠ n.toNat - 1 by omega]) n.toNat
    rw [iciProj_pos hadm hcomp hn_pos, ← hx]; dsimp only [x]; simp [hn]

private lemma isIdempotentElem_iciProj {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) : IsIdempotentElem (iciProj hadm hcomp n) := by
  rw [IsIdempotentElem]; ext v
  exact iciProj_eq_self_of_stable hadm hcomp hn (iciProj_mem_stable hadm hcomp hn v)

private lemma range_iciProj_eq {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) :
    LinearMap.range (iciProj hadm hcomp n : X →ₗ[𝕜] X) = intStableSubspace A (Set.Ici 0) n := by
  ext v; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ iciProj_mem_stable hadm hcomp hn u,
    fun hv ↦ ⟨v, iciProj_eq_self_of_stable hadm hcomp hn hv⟩⟩

/-- Automatic closedness of the stable subspace on `Set.Ici 0` under forward admissibility and
closed complementation (Henry 1994, Remark). -/
theorem isClosed_intStableSubspace_zero_of_admissible {A : ℤ → X →L[𝕜] X}
    (hadm : ∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Ici 0) →
      ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Ici 0) ∧
        ∀ n ∈ Set.Ici (0 : ℤ), x (n + 1) = A n (x n) + y n)
    (hcomp : PaperLib.Submodule.HasClosedComplement (intStableSubspace A (Set.Ici 0) 0)) :
    IsClosed (intStableSubspace A (Set.Ici 0) 0 : Set X) :=
  range_iciProj_eq hadm hcomp le_rfl ▸
    isClosed_range_of_isIdempotentElem (isIdempotentElem_iciProj hadm hcomp le_rfl)

private lemma ker_iciProj_eq {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) :
    LinearMap.ker (iciProj hadm hcomp n : X →ₗ[𝕜] X) =
      (iciCompl hcomp).map ((intEvol A n 0 : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
  ext v; constructor
  · intro hv; have hv0 : iciProj hadm hcomp n v = 0 := LinearMap.mem_ker.mp hv
    rcases eq_or_lt_of_le hn with rfl | hn_pos
    · change v - iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 v)) 0 = 0 at hv0
      rw [sub_eq_zero] at hv0; exact ⟨v, hv0 ▸ (iciSolCLM_spec hadm hcomp _).1, by simp⟩
    · let x := iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v)
      have hx_eq : ∀ k ≤ n.toNat - 1, x k = intEvol A k 0 (x 0) := fun k hk ↦ by
        induction k with | zero => simp | succ k ih =>
          have hsk := (iciSolCLM_spec hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v)).2 k
          simp only [singleBcfCLM_apply, show k ≠ n.toNat - 1 by omega, ↓reduceIte,
            add_zero] at hsk
          rw [hsk, ih (by omega), Nat.cast_add, Nat.cast_one,
            intEvol_add_one_left A (Int.natCast_nonneg k), ContinuousLinearMap.comp_apply]
      have hsn := (iciSolCLM_spec hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) v)).2
        (n.toNat - 1)
      simp only [singleBcfCLM_apply, ↓reduceIte, show n.toNat - 1 + 1 = n.toNat by omega] at hsn
      rw [iciProj_pos hadm hcomp hn_pos] at hv0; change x n.toNat = 0 at hv0
      rw [hx_eq (n.toNat - 1) le_rfl, show ((n.toNat - 1 : ℕ) : ℤ) = n - 1 by omega] at hsn
      conv_rhs at hsn => rw [← ContinuousLinearMap.comp_apply,
        ← intEvol_add_one_left A (by omega : 0 ≤ n - 1), sub_add_cancel]
      refine ⟨-(x 0), (iciCompl hcomp).neg_mem (iciSolCLM_spec hadm hcomp _).1, ?_⟩
      change intEvol A n 0 (-(x 0)) = v; rw [map_neg]
      exact (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, ← hsn, hv0])).symm
  · rintro ⟨z, hz, rfl⟩; rw [LinearMap.mem_ker]
    rcases eq_or_lt_of_le hn with rfl | hn_pos
    · let x : ℕ → X := fun k ↦ if k = 0 then z else 0
      have hx := eq_iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 z))
        (bddAbove_of_eq_zero_gt x 0 fun k hk ↦ by simp [x, hk.ne']) (by simpa [x] using hz)
        (fun k ↦ by rcases eq_or_ne k 0 with rfl | hk <;>
          [simp [x, singleBcfCLM_apply]; simp [x, hk, singleBcfCLM_apply]]) 0
      change iciProj hadm hcomp 0 (intEvol A 0 0 z) = 0
      rw [intEvol_self, ContinuousLinearMap.id_apply]
      change z - iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) 0 (-A 0 z)) 0 = 0
      rw [← hx]; simp [x]
    · let x : ℕ → X := fun k ↦ if (k : ℤ) < n then -(intEvol A k 0 z) else 0
      have hx := eq_iciSolCLM hadm hcomp (singleBcfCLM (𝕜 := 𝕜) (n.toNat - 1) (intEvol A n 0 z))
        (x := x) (bddAbove_of_eq_zero_gt x n.toNat fun k hk ↦ by
          simp [x, show ¬ (k : ℤ) < n by omega])
        (by dsimp [x]; simp [hn_pos, (iciCompl hcomp).neg_mem hz]) (fun k ↦ by
          dsimp only [x]; rw [singleBcfCLM_apply]
          by_cases hk1 : (k : ℤ) + 1 < n <;> by_cases hk : (k : ℤ) < n
          · simp [hk1, hk, show k ≠ n.toNat - 1 by omega, Nat.cast_add, Nat.cast_one,
              intEvol_add_one_left A (Int.natCast_nonneg k)]
          · omega
          · simp only [Nat.cast_add, Nat.cast_one, hk1, hk, ↓reduceIte]
            have hite : (if k = n.toNat - 1 then intEvol A n 0 z else 0) = intEvol A n 0 z := by
              simp [show k = n.toNat - 1 by omega]
            rw [hite, show n = (k : ℤ) + 1 by omega,
              intEvol_add_one_left A (Int.natCast_nonneg k),
              ContinuousLinearMap.comp_apply, map_neg, neg_add_cancel]
          · simp [hk1, hk, show k ≠ n.toNat - 1 by omega]) n.toNat
      change iciProj hadm hcomp n (intEvol A n 0 z) = 0
      rw [iciProj_pos hadm hcomp hn_pos, ← hx]; simp [x]

private lemma iciProj_comm_step {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) :
    (A n).comp (iciProj hadm hcomp n) = (iciProj hadm hcomp (n + 1)).comp (A n) :=
  comm_step_of_range_ker (isIdempotentElem_iciProj hadm hcomp hn)
    (isIdempotentElem_iciProj hadm hcomp (by omega))
    (by rw [range_iciProj_eq hadm hcomp hn, range_iciProj_eq hadm hcomp (by omega)]
        exact fun v hv ↦ step_mem_intStableSubspace n hv)
    (by rw [ker_iciProj_eq hadm hcomp hn, ker_iciProj_eq hadm hcomp (by omega)]
        rintro _ ⟨z, hz, rfl⟩; refine ⟨z, hz, ?_⟩
        change intEvol A (n + 1) 0 z = A n (intEvol A n 0 z)
        rw [intEvol_add_one_left A hn, ContinuousLinearMap.comp_apply])

private lemma iciProj_isIntKerIso_step {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {n : ℤ} (hn : 0 ≤ n) :
    IsIntKerIso (A n) (iciProj hadm hcomp n) (iciProj hadm hcomp (n + 1)) := by
  rw [isIntKerIso_iff_bijOn, ker_iciProj_eq hadm hcomp hn, ker_iciProj_eq hadm hcomp (by omega)]
  refine ⟨?_, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; refine ⟨z, hz, ?_⟩
    change intEvol A (n + 1) 0 z = A n (intEvol A n 0 z)
    rw [intEvol_add_one_left A hn, ContinuousLinearMap.comp_apply]
  · obtain ⟨z₁, hz₁, rfl⟩ := hv₁; obtain ⟨z₂, hz₂, rfl⟩ := hv₂
    let z := z₁ - z₂; have hz : z ∈ iciCompl hcomp := (iciCompl hcomp).sub_mem hz₁ hz₂
    have hAz : A n (intEvol A n 0 z) = 0 := by
      dsimp only [z]; rw [map_sub, map_sub]; exact sub_eq_zero.mpr heq
    let x : ℕ → X := fun k ↦ if k ≤ n.toNat then intEvol A k 0 z else 0
    have hbdd := bddAbove_of_eq_zero_gt x n.toNat fun k hk ↦ by simp [x, not_le.mpr hk]
    have hxstep : ∀ k : ℕ, x (k + 1) = A k (x k) + 0 := fun k ↦ by
      rcases lt_trichotomy k n.toNat with hk | rfl | hk
      · simp [x, show k + 1 ≤ n.toNat by omega, hk.le, Nat.cast_add, Nat.cast_one,
          intEvol_add_one_left A (Int.natCast_nonneg k)]
      · simp [x, show ¬ (n.toNat + 1 ≤ n.toNat) by omega,
          show ((n.toNat : ℕ) : ℤ) = n by omega, hAz]
      · simp [x, show ¬ (k + 1 ≤ n.toNat) by omega, show ¬ (k ≤ n.toNat) by omega]
    have hx0 := eq_iciSol hcomp hbdd bddAbove_const_zero (by simp [x, hz])
      (iciCompl hcomp).zero_mem hxstep (fun _ ↦ by simp) n.toNat
    simp only [x, le_rfl, ↓reduceIte, show ((n.toNat : ℕ) : ℤ) = n by omega] at hx0
    exact sub_eq_zero.mp (by
      change intEvol A n 0 z₁ - intEvol A n 0 z₂ = 0; rw [← map_sub]; exact hx0)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨intEvol A n 0 z, ⟨z, hz, rfl⟩, by
      change A n (intEvol A n 0 z) = intEvol A (n + 1) 0 z
      rw [← ContinuousLinearMap.comp_apply, intEvol_add_one_left A hn]⟩

end IciClosed

section IciDichotomy

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private lemma norm_iciProj_pos_le {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {M : ℝ} (hΓ : ‖iciSolCLM hadm hcomp‖ ≤ M) {n : ℤ} (hn : 0 < n) :
    ‖iciProj hadm hcomp n‖ ≤ M := by
  rw [iciProj, ite_eq_right_iff.mpr fun h ↦ absurd hn (not_lt.mpr h)]
  exact (norm_eval_comp_single_le (iciSolCLM hadm hcomp) n.toNat (n.toNat - 1)).trans hΓ

private lemma norm_iciProj_zero_le {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {M : ℝ} (hΓ : ‖iciSolCLM hadm hcomp‖ ≤ M) : ‖iciProj hadm hcomp 0‖ ≤ 1 + M * ‖A 0‖ := by
  rw [iciProj, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
  rw [show (evalBcfCLM (𝕜 := 𝕜) 0).comp
      ((iciSolCLM hadm hcomp).comp ((singleBcfCLM (𝕜 := 𝕜) 0).comp (-A 0))) =
      ((evalBcfCLM (𝕜 := 𝕜) 0).comp ((iciSolCLM hadm hcomp).comp (singleBcfCLM (𝕜 := 𝕜) 0))).comp
        (-A 0) by simp only [ContinuousLinearMap.comp_assoc]]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    rw [norm_neg]; exact mul_le_mul_of_nonneg_right
      ((norm_eval_comp_single_le (iciSolCLM hadm hcomp) 0 0).trans hΓ) (norm_nonneg _)

private lemma ici_forward_decay_pos {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {M : ℝ} (hM : 1 < M) (hΓ : ‖iciSolCLM hadm hcomp‖ ≤ M) {m n : ℤ} (hn : 0 < n) (hnm : n ≤ m)
    (v : X) :
    ‖((intEvol A m n).comp (iciProj hadm hcomp n)) v‖ ≤
      M ^ 2 * Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (n : ℝ))) * ‖v‖ := by
  let w₀ := iciProj hadm hcomp n v
  have hw₀_le : ‖w₀‖ ≤ M * ‖v‖ := ((iciProj hadm hcomp n).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_iciProj_pos_le hadm hcomp hΓ hn) (norm_nonneg v))
  rcases iciProj_mem_stable hadm hcomp hn.le v with ⟨B, hB⟩
  simpa [ContinuousLinearMap.comp_apply, sq] using
    intEvol_norm_le_of_perronTest (iciSolCLM hadm hcomp) Nat.cast A w₀ v hnm hM (by linarith) hΓ
      hw₀_le fun m' _ C₀ y yB x _ hyB hx_lt hx_step hx_ge ↦ ⟨(n + (m' : ℤ)).toNat, by
        have hxbdd : BddAbove (Set.range fun j : ℕ ↦ ‖x j‖) :=
          ⟨max 0 C₀ * max 0 B, by
            rintro _ ⟨j, rfl⟩; dsimp only
            by_cases hj : (j : ℤ) < n
            · rw [hx_lt j hj, norm_zero]; positivity
            · rcases hx_ge j (not_lt.mp hj) with ⟨c, hc0, hcC, hxj⟩
              rw [hxj, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc0]
              exact mul_le_mul (hcC.trans (le_max_right 0 C₀))
                (le_trans (hB ⟨j, ⟨Int.natCast_nonneg j, not_lt.mp hj⟩, rfl⟩) (le_max_right 0 B))
                (norm_nonneg _) (le_max_of_le_left le_rfl)⟩
        have hx0 : x 0 ∈ iciCompl hcomp := by
          rw [hx_lt 0 (by omega)]; exact (iciCompl hcomp).zero_mem
        have hx := eq_iciSolCLM hadm hcomp yB hxbdd hx0
          (fun j ↦ by rw [Nat.cast_add, Nat.cast_one, hx_step j, hyB j])
          (n + (m' : ℤ)).toNat
        simpa [show (((n + (m' : ℤ)).toNat : ℕ) : ℤ) = n + (m' : ℤ) by omega] using hx⟩

private lemma ici_forward_decay {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {M : ℝ} (hM : 1 < M) (hΓ : ‖iciSolCLM hadm hcomp‖ ≤ M) {m n : ℤ} (hn : 0 ≤ n) (hnm : n ≤ m)
    (v : X) :
    ‖((intEvol A m n).comp (iciProj hadm hcomp n)) v‖ ≤
      M ^ 2 * (1 + 1 / M) * max 1 ‖A 0‖ * (1 + M * max 1 ‖A 0‖) *
        Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (n : ℝ))) * ‖v‖ := by
  have hM0 : 0 < M := by linarith
  have hq : 1 ≤ (1 + 1 / M) := by linarith [show (0 : ℝ) < 1 / M by positivity]
  have hP0v : ‖iciProj hadm hcomp 0 v‖ ≤ (1 + M * max 1 ‖A 0‖) * ‖v‖ :=
    ((iciProj hadm hcomp 0).le_opNorm v).trans <| mul_le_mul_of_nonneg_right
      ((norm_iciProj_zero_le hadm hcomp hΓ).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hM0.le) 1))
      (norm_nonneg v)
  rcases eq_or_lt_of_le hn with rfl | hn_pos
  · rcases eq_or_lt_of_le hnm with rfl | hm_pos
    · have hK : 1 + M * max 1 ‖A 0‖ ≤
          M ^ 2 * (1 + 1 / M) * max 1 ‖A 0‖ * (1 + M * max 1 ‖A 0‖) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by nlinarith [hM]) hq) (le_max_left _ _))
      simpa using hP0v.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))
    · have hcomm : A 0 (iciProj hadm hcomp 0 v) =
          iciProj hadm hcomp 1 (A 0 (iciProj hadm hcomp 0 v)) := by
        have hc :=
          DFunLike.congr_fun (iciProj_comm_step hadm hcomp le_rfl) (iciProj hadm hcomp 0 v)
        have hid : iciProj hadm hcomp 0 (iciProj hadm hcomp 0 v) = iciProj hadm hcomp 0 v :=
          DFunLike.congr_fun (isIdempotentElem_iciProj hadm hcomp le_rfl).eq v
        change A 0 (iciProj hadm hcomp 0 (iciProj hadm hcomp 0 v)) = _ at hc; rwa [hid] at hc
      have hev : ((intEvol A m 0).comp (iciProj hadm hcomp 0)) v =
          ((intEvol A m 1).comp (iciProj hadm hcomp 1)) (A 0 (iciProj hadm hcomp 0 v)) := by
        rw [ContinuousLinearMap.comp_apply, ← intEvol_add_one_right A (n := 0) hm_pos,
          ContinuousLinearMap.comp_apply, show (0 : ℤ) + 1 = 1 by rfl,
          ContinuousLinearMap.comp_apply, ← hcomm]
      have hAv : ‖A 0 (iciProj hadm hcomp 0 v)‖ ≤ max 1 ‖A 0‖ * (1 + M * max 1 ‖A 0‖) * ‖v‖ :=
        ((A 0).le_opNorm _).trans <| (mul_le_mul (le_max_right (1 : ℝ) ‖A 0‖) hP0v
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hexp : Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (1 : ℤ))) =
          (1 + 1 / M) * Real.exp (-Real.log (1 + 1 / M) * ((m : ℝ) - (0 : ℤ))) := by
        rw [show -Real.log (1 + 1 / M) * ((m : ℝ) - ((1 : ℤ) : ℝ)) =
          Real.log (1 + 1 / M) + -Real.log (1 + 1 / M) * ((m : ℝ) - ((0 : ℤ) : ℝ)) by
          push_cast; ring, Real.exp_add, Real.exp_log (by positivity)]
      rw [hev]; refine (ici_forward_decay_pos hadm hcomp hM hΓ one_pos hm_pos _).trans ?_
      rw [hexp]; exact (mul_le_mul_of_nonneg_left hAv (by positivity)).trans_eq (by ring)
  · refine (ici_forward_decay_pos hadm hcomp hM hΓ hn_pos hnm v).trans ?_
    have hK : M ^ 2 ≤ M ^ 2 * (1 + 1 / M) * max 1 ‖A 0‖ * (1 + M * max 1 ‖A 0‖) := by
      simpa only [mul_assoc] using le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (le_add_of_nonneg_right (by positivity))))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
      (norm_nonneg v)

private lemma ici_backward_decay {A : ℤ → X →L[𝕜] X} (hadm : IciAdm A) (hcomp : IciComp A)
    {M : ℝ} (hM : 1 < M) (hΓ : ‖iciSolCLM hadm hcomp‖ ≤ M) {m n : ℤ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (v : X) :
    ‖intEvolBack A (iciProj hadm hcomp) m n v‖ ≤
      M * (1 + 1 / M) * (1 + (1 + M * max 1 ‖A 0‖)) *
        Real.exp (-Real.log (1 + 1 / M) * ((n : ℝ) - (m : ℝ))) * ‖v‖ := by
  let P := iciProj hadm hcomp
  have hPidem : ∀ k ∈ Set.Ici (0 : ℤ), IsIdempotentElem (P k) :=
    fun k hk ↦ isIdempotentElem_iciProj hadm hcomp hk
  have hn : 0 ≤ n := hm.trans hmn
  have hker_v := clm_id_sub_mem_ker (hPidem n hn) v
  rw [ker_iciProj_eq hadm hcomp hn] at hker_v; rcases hker_v with ⟨z₀, hz₀, hz₀_eq⟩
  change intEvol A n 0 z₀ = (ContinuousLinearMap.id 𝕜 X - P n) v at hz₀_eq
  let z : ℤ → X := fun k ↦ intEvol A k 0 z₀
  have hzm_ker : P m (z m) = 0 := LinearMap.mem_ker.mp <| by
    dsimp only [P]; rw [ker_iciProj_eq hadm hcomp hm]; exact ⟨z₀, hz₀, rfl⟩
  have hPn_le : ‖P n‖ ≤ 1 + M * max 1 ‖A 0‖ := by
    rcases eq_or_lt_of_le hn with rfl | hn_pos
    · exact (norm_iciProj_zero_le hadm hcomp hΓ).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) 1)
    · exact (norm_iciProj_pos_le hadm hcomp hΓ hn_pos).trans
        (by nlinarith [le_max_left (1 : ℝ) ‖A 0‖, hM])
  have hzstep0 : ∀ k : ℤ, 0 ≤ k → z (k + 1) = A k (z k) := fun k hk ↦
    DFunLike.congr_fun (intEvol_add_one_left A hk) z₀
  exact intEvolBack_norm_le_of_perronTest Set.ordConnected_Ici (iciSolCLM hadm hcomp) (Set.Ici 0)
    Nat.cast hPidem (fun k hk ↦ iciProj_isIntKerIso_step hadm hcomp (by simpa using hk)) hm hn
    hmn hM (by positivity) hΓ v hzm_ker hz₀_eq
    (by dsimp only [z]; rw [hz₀_eq]; exact norm_id_sub_apply_le hPn_le v)
    (fun k hmk _ ↦ Set.mem_Ici.mpr (hm.trans hmk)) (fun k ↦ Set.mem_Ici.mpr (Int.natCast_nonneg k))
    (fun k hk _ ↦ hzstep0 k (Set.mem_Ici.mp hk))
    fun m' _ c₀ _ y yB x _ _ hx_ge hx_le hx_step ↦ ⟨(m + (m' : ℤ)).toNat, by
      have hxbdd := bddAbove_of_eq_zero_gt (fun j : ℕ ↦ x j) n.toNat fun j hj ↦
        hx_ge j (by omega)
      have hx0 : x 0 ∈ iciCompl hcomp := by
        rw [hx_le 0 hm]; simp only [z, intEvol_self, ContinuousLinearMap.id_apply]
        exact (iciCompl hcomp).smul_mem _ hz₀
      have hx := eq_iciSolCLM hadm hcomp yB hxbdd hx0
        (fun j ↦ by rw [Nat.cast_add, Nat.cast_one, hx_step j]) (m + (m' : ℤ)).toNat
      simpa [show (((m + (m' : ℤ)).toNat : ℕ) : ℤ) = m + (m' : ℤ) by omega] using hx⟩

/-- Half-line forward admissibility characterization (Henry 1994, Corollary 1.10): `A` admits a
uniform exponential dichotomy on `Set.Ici 0` if and only if `A` is bounded-sequence admissible on
`Set.Ici 0`, `intStableSubspace A (Set.Ici 0) 0` is closed, and
`intStableSubspace A (Set.Ici 0) 0` admits a closed complement. -/
theorem hasIntExpDichotomy_Ici_zero_iff_admissible_closed {A : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomy (Set.Ici 0) A ↔
      (∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Ici 0) →
        ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Ici 0) ∧
          ∀ n ∈ Set.Ici (0 : ℤ), x (n + 1) = A n (x n) + y n) ∧
      IsClosed (intStableSubspace A (Set.Ici 0) 0 : Set X) ∧
      PaperLib.Submodule.HasClosedComplement (intStableSubspace A (Set.Ici 0) 0) := by
  constructor
  · rintro ⟨P, K, α, hd⟩
    refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
    · rcases hy with ⟨M₀, hM₀⟩; let M := max 0 M₀
      have hMy : ∀ j ∈ stepDomain (Set.Ici (0 : ℤ)), ‖y j‖ ≤ M := fun j hj ↦
        le_max_of_le_right (hM₀ ⟨j, by simpa [stepDomain_Ici] using hj, rfl⟩)
      exact ⟨intGreenSol (Set.Ici 0) A P y, bddAbove_intGreenSol hd (le_max_left 0 M₀) hMy,
        fun n hn ↦ intGreenSol_step Set.ordConnected_Ici hd (le_max_left 0 M₀) hMy
          (by simpa [stepDomain_Ici] using hn)⟩
    · rw [← range_proj_zero_eq_intStableSubspace_Ici hd]
      exact isClosed_range_of_isIdempotentElem (hd.idempotent (Set.mem_Ici.mpr le_rfl))
    · rw [← range_proj_zero_eq_intStableSubspace_Ici hd]
      exact ⟨LinearMap.ker (P 0 : X →ₗ[𝕜] X), (P 0).isClosed_ker,
        isCompl_range_ker_of_isIdempotentElem (hd.idempotent (Set.mem_Ici.mpr le_rfl))⟩
  · rintro ⟨hadm, _, hcomp⟩
    let M : ℝ := max 2 ‖iciSolCLM hadm hcomp‖
    have hM : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact hasIntExpDichotomy_of_decay (by positivity)
      (Real.log_pos (lt_add_of_pos_right 1 (by positivity)))
      (fun n hn ↦ isIdempotentElem_iciProj hadm hcomp hn)
      (fun n hn ↦ ⟨iciProj_comm_step hadm hcomp (by simpa using hn),
        iciProj_isIntKerIso_step hadm hcomp (by simpa using hn)⟩)
      (fun m _ n hn hnm v ↦ ici_forward_decay hadm hcomp hM (le_max_right _ _) hn hnm v)
      (fun m hm n _ hmn v ↦ ici_backward_decay hadm hcomp hM (le_max_right _ _) hm hmn v)

/-- Half-line forward admissibility characterization on `Set.Ici 0`, dropping the redundant
closedness hypothesis via `isClosed_intStableSubspace_zero_of_admissible`. -/
theorem hasIntExpDichotomy_Ici_zero_iff_admissible {A : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomy (Set.Ici 0) A ↔
      (∀ y : ℤ → X, BddAbove ((fun n ↦ ‖y n‖) '' Set.Ici 0) →
        ∃ x : ℤ → X, BddAbove ((fun n ↦ ‖x n‖) '' Set.Ici 0) ∧
          ∀ n ∈ Set.Ici (0 : ℤ), x (n + 1) = A n (x n) + y n) ∧
      PaperLib.Submodule.HasClosedComplement (intStableSubspace A (Set.Ici 0) 0) :=
  hasIntExpDichotomy_Ici_zero_iff_admissible_closed.trans
    ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
     fun ⟨h1, h3⟩ ↦ ⟨h1, isClosed_intStableSubspace_zero_of_admissible h1 h3, h3⟩⟩

end IciDichotomy

end IciAdmissibility

end PaperLib.Dynamics
