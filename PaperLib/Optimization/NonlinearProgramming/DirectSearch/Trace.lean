module

public import PaperLib.Optimization.NonlinearProgramming.DirectSearch.Trajectory

/-!
# Dynamic Surrogate Divergence and `EuclideanSpace ℝ (Fin 2)` MADS Trace Witnesses

Concrete non-vacuity, sharpness, and multi-step execution witnesses complementing
`PaperLib.Optimization.NonlinearProgramming.DirectSearch.Trajectory`:

1. **Dynamic surrogate divergence problem and scheme**
   (`PaperLib.DirectSearch.surrogateExampleProblem`,
   `PaperLib.DirectSearch.surrogateExampleDynamicScheme`): one-dimensional two-constraint problem
   and dynamic history-dependent scheme separating full Extreme Barrier (`EB`) and Interruptible
   Extreme Barrier (`Int`), verified by internal divergence witness checks.
2. **Concrete Euclidean MADS scheme and admissibility** (`PaperLib.DirectSearch.fin2MadsProblem`,
   `PaperLib.DirectSearch.fin2MadsScheme`,
   `PaperLib.DirectSearch.fin2MadsScheme_isAdmissible_and_isEuclidean`): two-dimensional test
   problem and admissible `IsEuclideanMads 1` scheme switching between `signedBasisList 2` and
   `minimalPositiveBasisList 2`, verified by internal 7-state trace checks.

## Main declarations

- `PaperLib.DirectSearch.surrogateExampleProblem`,
  `PaperLib.DirectSearch.surrogateExampleDynamicScheme`.
- `PaperLib.DirectSearch.fin2MadsProblem`, `PaperLib.DirectSearch.fin2MadsScheme`,
  `PaperLib.DirectSearch.fin2MadsScheme_isAdmissible_and_isEuclidean`.
-/

public section

namespace PaperLib.DirectSearch

/-! ### 1. Dynamic Surrogate Divergence Witness -/

section SurrogateWitness

/-- Concrete two-constraint problem on `ℝ` separating history-dependent dynamic MADS schemes
under full and interruptible extreme barriers: `c₁(x) = x + 1/2`, `c₂(x) = -x - 7/2`,
`f(x) = -(x + 2)^2 - (x + 2)/4`. -/
noncomputable def surrogateExampleProblem : ConstrainedProblem ℝ 2 where
  domain := Set.univ
  obj x := (((-((x + 2) ^ 2) - (x + 2) / 4 : ℝ) : EReal))
  con := ![fun x ↦ ((x + 1 / 2 : ℝ) : EReal), fun x ↦ ((-x - 7 / 2 : ℝ) : EReal)]

@[simp]
theorem mem_surrogateExampleProblem_domain (x : ℝ) :
    x ∈ surrogateExampleProblem.domain := Set.mem_univ x

@[simp]
theorem surrogateExampleProblem_obj_apply (x : ℝ) :
    surrogateExampleProblem.obj x = (((-((x + 2) ^ 2) - (x + 2) / 4 : ℝ) : EReal)) := by rfl

@[simp]
theorem surrogateExampleProblem_con_zero (x : ℝ) :
    surrogateExampleProblem.con 0 x = ((x + 1 / 2 : ℝ) : EReal) := by rfl

@[simp]
theorem surrogateExampleProblem_con_one (x : ℝ) :
    surrogateExampleProblem.con 1 x = ((-x - 7 / 2 : ℝ) : EReal) := by rfl

/-- Dynamic MADS scheme on `ℝ` with evaluated-point history `List ℝ`: at `k = 1`, Search queries
`[-3]` if `0` is recorded in history and `[]` otherwise. -/
noncomputable def surrogateExampleDynamicScheme : DynamicMadsScheme ℝ (List ℝ) where
  searchDyn _ _ k H := by classical exact if k = 1 ∧ (0 : ℝ) ∈ H then [-3] else []
  pollDyn x Δ k _ := if k = 0 then [x + Δ, x - Δ] else [-1, -3]
  rExp := 2
  rShr := 2
  epsStop := 1 / 2

private lemma surrogateExample_feas_iff (x : ℝ) :
    surrogateExampleProblem.IsFeasible x ↔ -7 / 2 ≤ x ∧ x ≤ -1 / 2 := by
  rw [surrogateExampleProblem.isFeasible_iff, Fin.forall_fin_two]
  simp only [mem_surrogateExampleProblem_domain, surrogateExampleProblem_con_zero,
    surrogateExampleProblem_con_one, EReal.coe_nonpos, true_and]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

private lemma surr_eb_step_not_acc (x : ℝ) (best : Option ℝ) {t : ℝ}
    (ht : ¬ surrogateExampleProblem.extremeBarrier t < surrogateExampleProblem.extremeBarrier x) :
    evalBatchStep (fun x t ↦ surrogateExampleProblem.extremeBarrier t <
      surrogateExampleProblem.extremeBarrier x) surrogateExampleProblem.extremeBarrier x best t =
      best :=
  evalBatchStep_of_not_acc _ _ x best ht

private lemma surr_eb_step_none (x : ℝ) {t : ℝ}
    (ht : surrogateExampleProblem.extremeBarrier t < surrogateExampleProblem.extremeBarrier x) :
    evalBatchStep (fun x t ↦ surrogateExampleProblem.extremeBarrier t <
      surrogateExampleProblem.extremeBarrier x) surrogateExampleProblem.extremeBarrier x none t =
      some t :=
  evalBatchStep_none_of_acc _ _ x ht

private lemma surr_int_step_not_acc (x : ℝ) (best : Option ℝ) {t : ℝ}
    (ht : ¬ (t ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
      surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)) :
    evalBatchStep (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
      surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
      surrogateExampleProblem.obj x best t = best :=
  evalBatchStep_of_not_acc _ _ x best ht

private lemma surr_int_step_none (x : ℝ) {t : ℝ}
    (ht : t ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
      surrogateExampleProblem.obj t < surrogateExampleProblem.obj x) :
    evalBatchStep (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
      surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
      surrogateExampleProblem.obj x none t = some t :=
  evalBatchStep_none_of_acc _ _ x ht

private lemma surr_int_step_some_not_lt (x b t : ℝ)
    (ht : t ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
      surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
    (hnlt : ¬ surrogateExampleProblem.obj t < surrogateExampleProblem.obj b) :
    evalBatchStep (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
      surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
      surrogateExampleProblem.obj x (some b) t = some b :=
  evalBatchStep_some_of_acc_not_lt _ _ x b t ht hnlt

private lemma surr_step0_evals :
    let σ₀ : MadsState ℝ := ⟨-2, 2, 0⟩
    let updEB : MadsState ℝ → List ℝ → List ℝ → List ℝ → List ℝ := fun _ S P H ↦ S ++ P ++ H
    let updInt : MadsState ℝ → List ℝ → List ℝ → List ℝ → List ℝ :=
      fun _ S P H ↦ ((S ++ P).filter (fun t ↦ decide (t ≤ -1 / 2))) ++ H
    surrogateExampleProblem.IsFeasible (-2) ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalOpp (fun x t ↦
            surrogateExampleProblem.extremeBarrier t < surrogateExampleProblem.extremeBarrier x))
          updEB σ₀ [] 1 = (⟨-2, 1, 1⟩, [0, -4])) ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalOpp (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
            (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
            surrogateExampleProblem.obj t < surrogateExampleProblem.obj x))
          updInt σ₀ [] 1 = (⟨-2, 1, 1⟩, [-4])) ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalBatch (fun x t ↦
            surrogateExampleProblem.extremeBarrier t < surrogateExampleProblem.extremeBarrier x)
            surrogateExampleProblem.extremeBarrier)
          updEB σ₀ [] 1 = (⟨-2, 1, 1⟩, [0, -4])) ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalBatch (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
            (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
            surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
            surrogateExampleProblem.obj)
          updInt σ₀ [] 1 = (⟨-2, 1, 1⟩, [-4])) := by
  intro σ₀ updEB updInt
  have hneg2 : surrogateExampleProblem.IsFeasible (-2) :=
    (surrogateExample_feas_iff (-2)).mpr (by norm_num)
  have hn0 : ¬ surrogateExampleProblem.IsFeasible (0 : ℝ) := fun h ↦ by
    have := (surrogateExample_feas_iff 0).mp h; norm_num at this
  have hn4 : ¬ surrogateExampleProblem.IsFeasible (-4 : ℝ) := fun h ↦ by
    have := (surrogateExample_feas_iff (-4)).mp h; norm_num at this
  have heb_n0 : ¬ surrogateExampleProblem.extremeBarrier 0 <
      surrogateExampleProblem.extremeBarrier (-2) := by
    rw [surrogateExampleProblem.extremeBarrier_of_not_isFeasible hn0]; exact not_top_lt
  have heb_n4 : ¬ surrogateExampleProblem.extremeBarrier (-4) <
      surrogateExampleProblem.extremeBarrier (-2) := by
    rw [surrogateExampleProblem.extremeBarrier_of_not_isFeasible hn4]; exact not_top_lt
  have hint_n0 : ¬ (0 ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ 0 ≤ 0) ∧
      surrogateExampleProblem.obj 0 < surrogateExampleProblem.obj (-2)) :=
    fun h ↦ hn0 ((surrogateExampleProblem.isFeasible_iff 0).mpr ⟨h.1, h.2.1⟩)
  have hint_n4 : ¬ (-4 ∈ surrogateExampleProblem.domain ∧
      (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ (-4) ≤ 0) ∧
      surrogateExampleProblem.obj (-4) < surrogateExampleProblem.obj (-2)) :=
    fun h ↦ hn4 ((surrogateExampleProblem.isFeasible_iff (-4)).mpr ⟨h.1, h.2.1⟩)
  have heb_step0_opp :
      evalOpp (fun x t ↦ surrogateExampleProblem.extremeBarrier t <
        surrogateExampleProblem.extremeBarrier x) (-2) [0, -4] = (-2, false) := by
    rw [evalOpp_cons, ite_eq_right heb_n0, evalOpp_cons, ite_eq_right heb_n4, evalOpp_nil]
  have hint_step0_opp :
      evalOpp (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
        (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
        surrogateExampleProblem.obj t < surrogateExampleProblem.obj x) (-2) [0, -4] =
        (-2, false) := by
    rw [evalOpp_cons, ite_eq_right hint_n0, evalOpp_cons, ite_eq_right hint_n4, evalOpp_nil]
  have heb_step0_batch :
      evalBatch (fun x t ↦ surrogateExampleProblem.extremeBarrier t <
        surrogateExampleProblem.extremeBarrier x) surrogateExampleProblem.extremeBarrier
        (-2) [0, -4] = (-2, false) := by
    rw [evalBatch_def, evalBatchAux_cons, surr_eb_step_not_acc (-2) none heb_n0,
      evalBatchAux_cons, surr_eb_step_not_acc (-2) none heb_n4, evalBatchAux_nil]
  have hint_step0_batch :
      evalBatch (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
        (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
        surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
        surrogateExampleProblem.obj (-2) [0, -4] = (-2, false) := by
    rw [evalBatch_def, evalBatchAux_cons, surr_int_step_not_acc (-2) none hint_n0,
      evalBatchAux_cons, surr_int_step_not_acc (-2) none hint_n4, evalBatchAux_nil]
  have hS0 : surrogateExampleDynamicScheme.searchDyn (-2) 2 0 [] = [] := by
    dsimp only [surrogateExampleDynamicScheme]
    classical exact ite_eq_right (by rintro ⟨h, _⟩; exact Nat.zero_ne_one h)
  have hP0 : surrogateExampleDynamicScheme.pollDyn (-2) 2 0 [] = [0, -4] := by
    dsimp only [surrogateExampleDynamicScheme]; rw [ite_eq_left rfl]; norm_num
  have hfilt : (([0, -4] : List ℝ).filter (fun t ↦ decide (t ≤ -1 / 2))) = [-4] := by
    rw [List.filter_cons, decide_eq_false (by norm_num : ¬ ((0 : ℝ) ≤ -1 / 2)),
      List.filter_cons, decide_eq_true (by norm_num : (-4 : ℝ) ≤ -1 / 2), List.filter_nil]
    rfl
  refine ⟨hneg2, ?_, ?_, ?_, ?_⟩
  · rw [dynamicMadsTrajectory_succ, dynamicMadsTrajectory_zero, dynamicMadsStep_def]
    dsimp only [σ₀, updEB]; rw [hS0, hP0, evalOpp_nil, heb_step0_opp]
    dsimp only [surrogateExampleDynamicScheme]; norm_num
  · rw [dynamicMadsTrajectory_succ, dynamicMadsTrajectory_zero, dynamicMadsStep_def]
    dsimp only [σ₀, updInt]
    rw [hS0, hP0, evalOpp_nil, hint_step0_opp, List.nil_append, hfilt, List.append_nil]
    dsimp only [surrogateExampleDynamicScheme]; norm_num
  · rw [dynamicMadsTrajectory_succ, dynamicMadsTrajectory_zero, dynamicMadsStep_def]
    dsimp only [σ₀, updEB]; rw [hS0, hP0, evalBatch_nil, heb_step0_batch]
    dsimp only [surrogateExampleDynamicScheme]; norm_num
  · rw [dynamicMadsTrajectory_succ, dynamicMadsTrajectory_zero, dynamicMadsStep_def]
    dsimp only [σ₀, updInt]
    rw [hS0, hP0, evalBatch_nil, hint_step0_batch, List.nil_append, hfilt, List.append_nil]
    dsimp only [surrogateExampleDynamicScheme]; norm_num

/-- Sharpness counterexample for trajectory equivalence without dynamic models: under full EB
evaluation (recording all trial points in `P.domain`), `f(0)` is evaluated at `k = 0` so Search
proposes `-3` at `k = 1` and yields `x²_EB = -3`, whereas under Int evaluation (aborting `0` when
`c₁(0) > 0` before evaluating `f`), `0` is omitted and Poll selects `x²_Int = -1` under both
opportunistic and batch modes. -/
private theorem dynamic_surrogate_divergence_witness :
    let σ₀ : MadsState ℝ := ⟨-2, 2, 0⟩
    let updEB : MadsState ℝ → List ℝ → List ℝ → List ℝ → List ℝ :=
      fun _ S P H ↦ S ++ P ++ H
    let updInt : MadsState ℝ → List ℝ → List ℝ → List ℝ → List ℝ :=
      fun _ S P H ↦ ((S ++ P).filter (fun t ↦ decide (t ≤ -1 / 2))) ++ H
    surrogateExampleProblem.IsFeasible (-2) ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalOpp (fun x t ↦
            surrogateExampleProblem.extremeBarrier t < surrogateExampleProblem.extremeBarrier x))
          updEB σ₀ [] 2).1.x = -3 ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalOpp (fun x t ↦
            t ∈ surrogateExampleProblem.domain ∧
              (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
              surrogateExampleProblem.obj t < surrogateExampleProblem.obj x))
          updInt σ₀ [] 2).1.x = -1 ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalBatch (fun x t ↦
            surrogateExampleProblem.extremeBarrier t < surrogateExampleProblem.extremeBarrier x)
            surrogateExampleProblem.extremeBarrier)
          updEB σ₀ [] 2).1.x = -3 ∧
      (dynamicMadsTrajectory surrogateExampleDynamicScheme
          (evalBatch (fun x t ↦
            t ∈ surrogateExampleProblem.domain ∧
              (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
              surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
            surrogateExampleProblem.obj)
          updInt σ₀ [] 2).1.x = -1 := by
  intro σ₀ updEB updInt
  obtain ⟨hneg2, heb1_opp, hint1_opp, heb1_batch, hint1_batch⟩ := surr_step0_evals
  have hneg3 : surrogateExampleProblem.IsFeasible (-3) :=
    (surrogateExample_feas_iff (-3)).mpr (by norm_num)
  have hneg1 : surrogateExampleProblem.IsFeasible (-1) :=
    (surrogateExample_feas_iff (-1)).mpr (by norm_num)
  have hobj_m2 : surrogateExampleProblem.obj (-2) = ((0 : ℝ) : EReal) := by
    simp only [surrogateExampleProblem_obj_apply]; norm_num
  have hobj_m3 : surrogateExampleProblem.obj (-3) = ((-3 / 4 : ℝ) : EReal) := by
    simp only [surrogateExampleProblem_obj_apply]; norm_num
  have hobj_m1 : surrogateExampleProblem.obj (-1) = ((-5 / 4 : ℝ) : EReal) := by
    simp only [surrogateExampleProblem_obj_apply]; norm_num
  have hlt_m3_m2 : surrogateExampleProblem.extremeBarrier (-3) <
      surrogateExampleProblem.extremeBarrier (-2) := by
    rw [surrogateExampleProblem.extremeBarrier_of_isFeasible hneg3,
      surrogateExampleProblem.extremeBarrier_of_isFeasible hneg2, hobj_m3, hobj_m2,
      EReal.coe_lt_coe_iff]
    norm_num
  have hlt_m1_m2 : surrogateExampleProblem.obj (-1) < surrogateExampleProblem.obj (-2) := by
    rw [hobj_m1, hobj_m2, EReal.coe_lt_coe_iff]; norm_num
  have hlt_m3_m2_obj : surrogateExampleProblem.obj (-3) < surrogateExampleProblem.obj (-2) := by
    rw [hobj_m3, hobj_m2, EReal.coe_lt_coe_iff]; norm_num
  have hnlt_m3_m1 : ¬ surrogateExampleProblem.obj (-3) < surrogateExampleProblem.obj (-1) := by
    rw [hobj_m3, hobj_m1, EReal.coe_lt_coe_iff]; norm_num
  have hmem_m1 : (-1 : ℝ) ∈ surrogateExampleProblem.domain ∧
      ∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ (-1) ≤ 0 :=
    (surrogateExampleProblem.isFeasible_iff (-1)).mp hneg1
  have hmem_m3 : (-3 : ℝ) ∈ surrogateExampleProblem.domain ∧
      ∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ (-3) ≤ 0 :=
    (surrogateExampleProblem.isFeasible_iff (-3)).mp hneg3
  have hS1_mem : surrogateExampleDynamicScheme.searchDyn (-2) 1 1 [0, -4] = [-3] := by
    dsimp only [surrogateExampleDynamicScheme]; classical exact ite_eq_left ⟨rfl, by simp⟩
  have hS1_nmem : surrogateExampleDynamicScheme.searchDyn (-2) 1 1 [-4] = [] := by
    dsimp only [surrogateExampleDynamicScheme]
    classical exact ite_eq_right (by rintro ⟨_, h⟩; simp at h)
  have hP1 : surrogateExampleDynamicScheme.pollDyn (-2) 1 1 [-4] = [-1, -3] := by
    dsimp only [surrogateExampleDynamicScheme]; exact ite_eq_right Nat.one_ne_zero
  refine ⟨hneg2, ?_, ?_, ?_, ?_⟩
  · rw [dynamicMadsTrajectory_succ, heb1_opp, dynamicMadsStep_def]
    dsimp only
    have hOppS1 :
        evalOpp (fun x t ↦ surrogateExampleProblem.extremeBarrier t <
          surrogateExampleProblem.extremeBarrier x) (-2) [-3] = (-3, true) := by
      rw [evalOpp_cons, ite_eq_left hlt_m3_m2]
    rw [hS1_mem, hOppS1]; rfl
  · rw [dynamicMadsTrajectory_succ, hint1_opp, dynamicMadsStep_def]
    dsimp only
    have hOppP1 :
        evalOpp (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
          (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
          surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
          (-2) [-1, -3] = (-1, true) := by
      rw [evalOpp_cons, ite_eq_left ⟨hmem_m1.1, hmem_m1.2, hlt_m1_m2⟩]
    rw [hS1_nmem, hP1, evalOpp_nil, hOppP1]; rfl
  · rw [dynamicMadsTrajectory_succ, heb1_batch, dynamicMadsStep_def]
    dsimp only
    have heb_s :
        evalBatch (fun x t ↦ surrogateExampleProblem.extremeBarrier t <
          surrogateExampleProblem.extremeBarrier x) surrogateExampleProblem.extremeBarrier
          (-2) [-3] = (-3, true) := by
      rw [evalBatch_def, evalBatchAux_cons, surr_eb_step_none (-2) hlt_m3_m2, evalBatchAux_nil]
    rw [hS1_mem, heb_s]; rfl
  · rw [dynamicMadsTrajectory_succ, hint1_batch, dynamicMadsStep_def]
    dsimp only
    have hint_p :
        evalBatch (fun x t ↦ t ∈ surrogateExampleProblem.domain ∧
          (∀ ℓ : Fin 2, surrogateExampleProblem.con ℓ t ≤ 0) ∧
          surrogateExampleProblem.obj t < surrogateExampleProblem.obj x)
          surrogateExampleProblem.obj (-2) [-1, -3] = (-1, true) := by
      rw [evalBatch_def, evalBatchAux_cons,
        surr_int_step_none (-2) ⟨hmem_m1.1, hmem_m1.2, hlt_m1_m2⟩,
        evalBatchAux_cons,
        surr_int_step_some_not_lt (-2) (-1) (-3) ⟨hmem_m3.1, hmem_m3.2, hlt_m3_m2_obj⟩ hnlt_m3_m1,
        evalBatchAux_nil]
    rw [hS1_nmem, hP1, evalBatch_nil, hint_p]; rfl

end SurrogateWitness

/-! ### 2. Concrete `EuclideanSpace ℝ (Fin 2)` Trace Witness -/

section Fin2Witness

/-- Concrete `EuclideanSpace ℝ (Fin 2)` test problem with `domain = [-4, 4]^2`,
`f(x) = (x₀ - 1/4)^2 + (x₁ - 1)^2`, `c₁(x) = -x₀`, and `c₂(x) = x₀ + x₁ - 2`. -/
noncomputable def fin2MadsProblem : ConstrainedProblem (EuclideanSpace ℝ (Fin 2)) 2 where
  domain := {x | -4 ≤ x 0 ∧ x 0 ≤ 4 ∧ -4 ≤ x 1 ∧ x 1 ≤ 4}
  obj x := (((x 0 - 1 / 4) ^ 2 + (x 1 - 1) ^ 2 : ℝ) : EReal)
  con := ![fun x ↦ ((-x 0 : ℝ) : EReal), fun x ↦ ((x 0 + x 1 - 2 : ℝ) : EReal)]

theorem mem_fin2MadsProblem_domain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fin2MadsProblem.domain ↔ -4 ≤ x 0 ∧ x 0 ≤ 4 ∧ -4 ≤ x 1 ∧ x 1 ≤ 4 := Iff.rfl

@[simp]
theorem fin2MadsProblem_obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    fin2MadsProblem.obj x = (((x 0 - 1 / 4) ^ 2 + (x 1 - 1) ^ 2 : ℝ) : EReal) := by rfl

@[simp]
theorem fin2MadsProblem_con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fin2MadsProblem.con 0 x = ((-x 0 : ℝ) : EReal) := by rfl

@[simp]
theorem fin2MadsProblem_con_one (x : EuclideanSpace ℝ (Fin 2)) :
    fin2MadsProblem.con 1 x = ((x 0 + x 1 - 2 : ℝ) : EReal) := by rfl

/-- Concrete admissible Euclidean MADS scheme on `EuclideanSpace ℝ (Fin 2)` with `rExp = 2`,
`rShr = 2`, and `epsStop = 3/8`, switching from `signedBasisList 2` (`1 ≤ Δ`) to
`minimalPositiveBasisList 2` (`Δ < 1`). -/
noncomputable def fin2MadsScheme : MadsScheme (EuclideanSpace ℝ (Fin 2)) where
  search x Δ k := if k = 0 then [x + madsMeshSize Δ • EuclideanSpace.single 0 (1 : ℝ)] else []
  poll x Δ _ :=
    (if 1 ≤ Δ then signedBasisList 2 else minimalPositiveBasisList 2).map
      (fun d ↦ x + madsMeshSize Δ • d)
  rExp := 2
  rShr := 2
  epsStop := 3 / 8

/-- Definitional unfolding of `fin2MadsScheme.search`. -/
theorem fin2MadsScheme_search (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (k : ℕ) :
    fin2MadsScheme.search x Δ k =
      if k = 0 then [x + madsMeshSize Δ • EuclideanSpace.single 0 (1 : ℝ)] else [] := by rfl

/-- Definitional unfolding of `fin2MadsScheme.poll`. -/
theorem fin2MadsScheme_poll (x : EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (k : ℕ) :
    fin2MadsScheme.poll x Δ k =
      (if 1 ≤ Δ then signedBasisList 2 else minimalPositiveBasisList 2).map
        (fun d ↦ x + madsMeshSize Δ • d) := by rfl

@[simp]
theorem fin2MadsScheme_rExp : fin2MadsScheme.rExp = 2 := by rfl

@[simp]
theorem fin2MadsScheme_rShr : fin2MadsScheme.rShr = 2 := by rfl

@[simp]
theorem fin2MadsScheme_epsStop : fin2MadsScheme.epsStop = 3 / 8 := by rfl

/-- `fin2MadsScheme` is admissible and is a Euclidean MADS realization with `G = 1`. -/
theorem fin2MadsScheme_isAdmissible_and_isEuclidean :
    fin2MadsScheme.IsAdmissible ∧ fin2MadsScheme.IsEuclideanMads 1 := by
  refine ⟨⟨by norm_num [fin2MadsScheme], by norm_num [fin2MadsScheme],
    by norm_num [fin2MadsScheme]⟩, ⟨by simp, fun x Δ k hΔ ↦ ⟨?_, ?_⟩⟩⟩
  · intro t ht
    dsimp only [fin2MadsScheme] at ht
    split_ifs at ht with hk
    · simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨![1, 0], ?_⟩
      ext i
      fin_cases i <;> simp
    · cases ht
  · refine ⟨if 1 ≤ Δ then signedBasisList 2 else minimalPositiveBasisList 2, ?_, ?_, ?_, rfl⟩
    · split_ifs
      · exact isPositiveSpanningList_signedBasisList 2
      · exact isPositiveSpanningList_minimalPositiveBasisList 2
    · intro d hd
      have hsub : ∃ z : Fin 2 → ℤ, d = intVecCast 2 z := by
        split_ifs at hd
        · exact mem_intVecCast_of_mem_signedBasisSet ((mem_signedBasisList_iff d).mp hd)
        · exact mem_intVecCast_of_mem_minimalPositiveBasisSet
            ((mem_minimalPositiveBasisList_iff d).mp hd)
      obtain ⟨z, rfl⟩ := hsub
      exact ⟨z, by simp⟩
    · intro d hd
      have hsup : supNorm d ≤ 1 := by
        split_ifs at hd
        · exact supNorm_le_one_of_mem_signedBasisSet ((mem_signedBasisList_iff d).mp hd)
        · exact supNorm_le_one_of_mem_minimalPositiveBasisSet
            ((mem_minimalPositiveBasisList_iff d).mp hd)
      have h1 : matrixLinftyNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        refine le_antisymm (matrixLinftyNorm_one_le 2) ?_
        rw [matrixLinftyNorm_def]
        have hle := Finset.le_sup (f := fun r : Fin 2 ↦ ∑ j : Fin 2,
          ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) r j‖₊) (Finset.mem_univ (0 : Fin 2))
        have hsum : (∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j‖₊) = 1 := by
          simp [Fin.sum_univ_two]
        rw [hsum] at hle
        exact_mod_cast hle
      rw [h1, mul_one]
      have hδnonneg : 0 ≤ madsMeshSize Δ := ((madsMeshSize_pos_iff Δ).mpr hΔ).le
      calc
        madsMeshSize Δ * supNorm d ≤ madsMeshSize Δ * 1 := mul_le_mul_of_nonneg_left hsup hδnonneg
        _ = madsMeshSize Δ := mul_one _
        _ ≤ Δ := madsMeshSize_le Δ

private lemma fin2_feas_iff (x : EuclideanSpace ℝ (Fin 2)) :
    fin2MadsProblem.IsFeasible x ↔
      (-4 ≤ x 0 ∧ x 0 ≤ 4 ∧ -4 ≤ x 1 ∧ x 1 ≤ 4) ∧ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 2 := by
  rw [fin2MadsProblem.isFeasible_iff, Fin.forall_fin_two]
  simp only [mem_fin2MadsProblem_domain_iff, fin2MadsProblem_con_zero,
    fin2MadsProblem_con_one, EReal.coe_nonpos]
  constructor
  · rintro ⟨hd, h1, h2⟩; exact ⟨hd, by linarith, by linarith⟩
  · rintro ⟨hd, h1, h2⟩; exact ⟨hd, by linarith, by linarith⟩

private lemma fin2_single0 :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
  ext i; fin_cases i <;> simp

private lemma fin2_single1 :
    (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
  ext i; fin_cases i <;> simp

private lemma fin2_signedBasisList :
    signedBasisList 2 = [!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]] := by
  rw [signedBasisList_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, Fin.succ_zero_eq_one, fin2_single0, fin2_single1,
    List.cons.injEq, true_and, and_true]
  constructor <;> (ext i; fin_cases i <;> simp)

private lemma fin2_minimalPositiveBasisList :
    minimalPositiveBasisList 2 = [!₂[1, 0], !₂[0, 1], !₂[-1, -1]] := by
  rw [minimalPositiveBasisList_def]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, Fin.succ_zero_eq_one, Fin.sum_univ_two,
    fin2_single0, fin2_single1, List.cons.injEq, true_and, and_true]
  ext i; fin_cases i <;> simp

private lemma fin2_eb_eq {a b : ℝ} (hab : fin2MadsProblem.IsFeasible !₂[a, b]) :
    fin2MadsProblem.extremeBarrier !₂[a, b] =
      (((a - 1 / 4) ^ 2 + (b - 1) ^ 2 : ℝ) : EReal) := by
  rw [fin2MadsProblem.extremeBarrier_of_isFeasible hab, fin2MadsProblem_obj_apply]
  simp

private lemma fin2_eb_nonneg (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fin2MadsProblem.extremeBarrier y := by
  by_cases hy : fin2MadsProblem.IsFeasible y
  · rw [fin2MadsProblem.extremeBarrier_of_isFeasible hy, fin2MadsProblem_obj_apply,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  · rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hy]; exact le_top

private lemma fin2_eb_q1 : fin2MadsProblem.extremeBarrier !₂[1 / 4, 1] = 0 := by
  have hFq1 : fin2MadsProblem.IsFeasible !₂[1 / 4, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  rw [fin2_eb_eq hFq1]; norm_num

private noncomputable abbrev fin2Opp :=
  evalOpp (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x)

private noncomputable abbrev fin2Bat :=
  evalBatch (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x)
    fin2MadsProblem.extremeBarrier

private lemma fin2_eb_step_not_acc (x : EuclideanSpace ℝ (Fin 2))
    (best : Option (EuclideanSpace ℝ (Fin 2))) {t : EuclideanSpace ℝ (Fin 2)}
    (ht : ¬ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x) :
    evalBatchStep (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x)
      fin2MadsProblem.extremeBarrier x best t = best :=
  evalBatchStep_of_not_acc _ _ x best ht

private lemma fin2_eb_step_none (x : EuclideanSpace ℝ (Fin 2)) {t : EuclideanSpace ℝ (Fin 2)}
    (ht : fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x) :
    evalBatchStep (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x)
      fin2MadsProblem.extremeBarrier x none t = some t :=
  evalBatchStep_none_of_acc _ _ x ht

private lemma fin2_eval4_eq (x t₁ t₂ t₃ t₄ : EuclideanSpace ℝ (Fin 2))
    (eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) × Bool)
    (hev : eval = fin2Opp ∨ eval = fin2Bat)
    (h1 : ¬ fin2MadsProblem.extremeBarrier t₁ < fin2MadsProblem.extremeBarrier x)
    (h2 : ¬ fin2MadsProblem.extremeBarrier t₂ < fin2MadsProblem.extremeBarrier x)
    (h3 : ¬ fin2MadsProblem.extremeBarrier t₃ < fin2MadsProblem.extremeBarrier x)
    (h4 : ¬ fin2MadsProblem.extremeBarrier t₄ < fin2MadsProblem.extremeBarrier x) :
    eval x [t₁, t₂, t₃, t₄] = (x, false) := by
  rcases hev with rfl | rfl
  · dsimp only [fin2Opp]
    rw [evalOpp_cons, ite_eq_right h1, evalOpp_cons, ite_eq_right h2, evalOpp_cons,
      ite_eq_right h3, evalOpp_cons, ite_eq_right h4, evalOpp_nil]
  · dsimp only [fin2Bat]
    rw [evalBatch_def, evalBatchAux_cons, fin2_eb_step_not_acc x none h1,
      evalBatchAux_cons, fin2_eb_step_not_acc x none h2,
      evalBatchAux_cons, fin2_eb_step_not_acc x none h3,
      evalBatchAux_cons, fin2_eb_step_not_acc x none h4, evalBatchAux_nil]

private lemma fin2_step0 {eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
    EuclideanSpace ℝ (Fin 2) × Bool} (hev : eval = fin2Opp ∨ eval = fin2Bat) :
    madsStep fin2MadsScheme eval ⟨!₂[0, 0], 1, 0⟩ = ⟨!₂[0, 1], 2, 1⟩ ∧
      madsStepSucceeded fin2MadsScheme eval ⟨!₂[0, 0], 1, 0⟩ = true := by
  have hS : fin2MadsScheme.search !₂[0, 0] 1 0 = [!₂[1, 0]] := by
    simp only [fin2MadsScheme, ↓reduceIte, madsMeshSize_one, one_smul, fin2_single0,
      List.cons.injEq, and_true]
    ext i; fin_cases i <;> simp
  have hP : fin2MadsScheme.poll !₂[0, 0] 1 0 = [!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]] := by
    simp only [fin2MadsScheme, le_refl, ↓reduceIte, fin2_signedBasisList, List.map_cons,
      List.map_nil, madsMeshSize_one, one_smul, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
  have hF00 : fin2MadsProblem.IsFeasible !₂[0, 0] := (fin2_feas_iff _).mpr (by simp)
  have hF10 : fin2MadsProblem.IsFeasible !₂[1, 0] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hF01 : fin2MadsProblem.IsFeasible !₂[0, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hFm10 : ¬ fin2MadsProblem.IsFeasible !₂[-1, 0] := fun h ↦ by
    have := (fin2_feas_iff _).mp h; simp at this; linarith
  have hF0m1 : fin2MadsProblem.IsFeasible !₂[0, -1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hn10 : ¬ fin2MadsProblem.extremeBarrier !₂[1, 0] <
      fin2MadsProblem.extremeBarrier !₂[0, 0] := by
    rw [fin2_eb_eq hF10, fin2_eb_eq hF00, EReal.coe_lt_coe_iff]; norm_num
  have hy01 : fin2MadsProblem.extremeBarrier !₂[0, 1] <
      fin2MadsProblem.extremeBarrier !₂[0, 0] := by
    rw [fin2_eb_eq hF01, fin2_eb_eq hF00, EReal.coe_lt_coe_iff]; norm_num
  have hnm10 : ¬ fin2MadsProblem.extremeBarrier !₂[-1, 0] <
      fin2MadsProblem.extremeBarrier !₂[0, 0] := by
    rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hFm10]; exact not_top_lt
  have hn0m1 : ¬ fin2MadsProblem.extremeBarrier !₂[0, -1] <
      fin2MadsProblem.extremeBarrier !₂[0, 0] := by
    rw [fin2_eb_eq hF0m1, fin2_eb_eq hF00, EReal.coe_lt_coe_iff]; norm_num
  have hSval : eval !₂[0, 0] [!₂[1, 0]] = (!₂[0, 0], false) := by
    rcases hev with rfl | rfl
    · dsimp only [fin2Opp]
      rw [evalOpp_cons, ite_eq_right hn10, evalOpp_nil]
    · dsimp only [fin2Bat]
      rw [evalBatch_def, evalBatchAux_cons, fin2_eb_step_not_acc !₂[0, 0] none hn10,
        evalBatchAux_nil]
  have hPval : eval !₂[0, 0] [!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]] = (!₂[0, 1], true) := by
    rcases hev with rfl | rfl
    · dsimp only [fin2Opp]
      rw [evalOpp_cons, ite_eq_right hn10, evalOpp_cons, ite_eq_left hy01]
    · dsimp only [fin2Bat]
      rw [evalBatch_def, evalBatchAux_cons, fin2_eb_step_not_acc !₂[0, 0] none hn10,
        evalBatchAux_cons, fin2_eb_step_none !₂[0, 0] hy01,
        evalBatchAux_cons, fin2_eb_step_not_acc !₂[0, 0] (some !₂[0, 1]) hnm10,
        evalBatchAux_cons, fin2_eb_step_not_acc !₂[0, 0] (some !₂[0, 1]) hn0m1,
        evalBatchAux_nil]
  rw [madsStep_def, madsStepSucceeded_def, hS, hP, hSval, hPval]
  dsimp only [fin2MadsScheme]
  norm_num

private lemma fin2_step1 {eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
    EuclideanSpace ℝ (Fin 2) × Bool} (hev : eval = fin2Opp ∨ eval = fin2Bat) :
    madsStep fin2MadsScheme eval ⟨!₂[0, 1], 2, 1⟩ = ⟨!₂[0, 1], 1, 2⟩ ∧
      madsStepSucceeded fin2MadsScheme eval ⟨!₂[0, 1], 2, 1⟩ = false := by
  have hS : fin2MadsScheme.search !₂[0, 1] 2 1 = [] := by simp [fin2MadsScheme]
  have hδ2 : madsMeshSize (2 : ℝ) = 2 := madsMeshSize_eq_self_of_one_le (by norm_num)
  have hP : fin2MadsScheme.poll !₂[0, 1] 2 1 = [!₂[2, 1], !₂[0, 3], !₂[-2, 1], !₂[0, -1]] := by
    simp only [fin2MadsScheme, (by norm_num : (1 : ℝ) ≤ 2), ↓reduceIte, fin2_signedBasisList,
      List.map_cons, List.map_nil, hδ2, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp) <;> norm_num
  have hF01 : fin2MadsProblem.IsFeasible !₂[0, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hF0m1 : fin2MadsProblem.IsFeasible !₂[0, -1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hF21 : ¬ fin2MadsProblem.IsFeasible !₂[2, 1] := fun h ↦ by
    have := (fin2_feas_iff _).mp h; simp at this; linarith
  have hF03 : ¬ fin2MadsProblem.IsFeasible !₂[0, 3] := fun h ↦ by
    have := (fin2_feas_iff _).mp h; simp at this; linarith
  have hFm21 : ¬ fin2MadsProblem.IsFeasible !₂[-2, 1] := fun h ↦ by
    have := (fin2_feas_iff _).mp h; simp at this; linarith
  have hSval : eval !₂[0, 1] [] = (!₂[0, 1], false) := by rcases hev with rfl | rfl <;> simp
  have hPval : eval !₂[0, 1] [!₂[2, 1], !₂[0, 3], !₂[-2, 1], !₂[0, -1]] = (!₂[0, 1], false) :=
    fin2_eval4_eq !₂[0, 1] _ _ _ _ eval hev
      (by rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hF21]; exact not_top_lt)
      (by rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hF03]; exact not_top_lt)
      (by rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hFm21]; exact not_top_lt)
      (by rw [fin2_eb_eq hF0m1, fin2_eb_eq hF01, EReal.coe_lt_coe_iff]; norm_num)
  rw [madsStep_def, madsStepSucceeded_def, hS, hP, hSval, hPval]
  dsimp only [fin2MadsScheme]
  norm_num

private lemma fin2_step2 {eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
    EuclideanSpace ℝ (Fin 2) × Bool} (hev : eval = fin2Opp ∨ eval = fin2Bat) :
    madsStep fin2MadsScheme eval ⟨!₂[0, 1], 1, 2⟩ = ⟨!₂[0, 1], 1 / 2, 3⟩ ∧
      madsStepSucceeded fin2MadsScheme eval ⟨!₂[0, 1], 1, 2⟩ = false := by
  have hS : fin2MadsScheme.search !₂[0, 1] 1 2 = [] := by simp [fin2MadsScheme]
  have hP : fin2MadsScheme.poll !₂[0, 1] 1 2 = [!₂[1, 1], !₂[0, 2], !₂[-1, 1], !₂[0, 0]] := by
    simp only [fin2MadsScheme, le_refl, ↓reduceIte, fin2_signedBasisList, List.map_cons,
      List.map_nil, madsMeshSize_one, one_smul, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp); norm_num
  have hF00 : fin2MadsProblem.IsFeasible !₂[0, 0] := (fin2_feas_iff _).mpr (by simp)
  have hF01 : fin2MadsProblem.IsFeasible !₂[0, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hF11 : fin2MadsProblem.IsFeasible !₂[1, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hF02 : fin2MadsProblem.IsFeasible !₂[0, 2] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hFm11 : ¬ fin2MadsProblem.IsFeasible !₂[-1, 1] := fun h ↦ by
    have := (fin2_feas_iff _).mp h; simp at this; linarith
  have hSval : eval !₂[0, 1] [] = (!₂[0, 1], false) := by rcases hev with rfl | rfl <;> simp
  have hPval : eval !₂[0, 1] [!₂[1, 1], !₂[0, 2], !₂[-1, 1], !₂[0, 0]] = (!₂[0, 1], false) :=
    fin2_eval4_eq !₂[0, 1] _ _ _ _ eval hev
      (by rw [fin2_eb_eq hF11, fin2_eb_eq hF01, EReal.coe_lt_coe_iff]; norm_num)
      (by rw [fin2_eb_eq hF02, fin2_eb_eq hF01, EReal.coe_lt_coe_iff]; norm_num)
      (by rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hFm11]; exact not_top_lt)
      (by rw [fin2_eb_eq hF00, fin2_eb_eq hF01, EReal.coe_lt_coe_iff]; norm_num)
  rw [madsStep_def, madsStepSucceeded_def, hS, hP, hSval, hPval]
  dsimp only [fin2MadsScheme]
  norm_num

private lemma fin2_step3 {eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
    EuclideanSpace ℝ (Fin 2) × Bool} (hev : eval = fin2Opp ∨ eval = fin2Bat) :
    madsStep fin2MadsScheme eval ⟨!₂[0, 1], 1 / 2, 3⟩ = ⟨!₂[1 / 4, 1], 1, 4⟩ ∧
      madsStepSucceeded fin2MadsScheme eval ⟨!₂[0, 1], 1 / 2, 3⟩ = true := by
  have hS : fin2MadsScheme.search !₂[0, 1] (1 / 2) 3 = [] := by simp [fin2MadsScheme]
  have hδhalf : madsMeshSize (1 / 2 : ℝ) = 1 / 4 := by
    rw [madsMeshSize_eq_sq_of_mem_Ioo (by norm_num)]; norm_num
  have hP : fin2MadsScheme.poll !₂[0, 1] (1 / 2) 3 =
      [!₂[1 / 4, 1], !₂[0, 5 / 4], !₂[-1 / 4, 3 / 4]] := by
    simp only [fin2MadsScheme, (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2), ↓reduceIte,
      fin2_minimalPositiveBasisList, List.map_cons, List.map_nil, hδhalf, List.cons.injEq,
      and_true]
    refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp <;> norm_num)
  have hF01 : fin2MadsProblem.IsFeasible !₂[0, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hFq1 : fin2MadsProblem.IsFeasible !₂[1 / 4, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hF054 : fin2MadsProblem.IsFeasible !₂[0, 5 / 4] :=
    (fin2_feas_iff _).mpr (by simp; norm_num)
  have hFmq34 : ¬ fin2MadsProblem.IsFeasible !₂[-1 / 4, 3 / 4] := fun h ↦ by
    have := (fin2_feas_iff _).mp h; simp at this; linarith
  have hyq1 : fin2MadsProblem.extremeBarrier !₂[1 / 4, 1] <
      fin2MadsProblem.extremeBarrier !₂[0, 1] := by
    rw [fin2_eb_eq hFq1, fin2_eb_eq hF01, EReal.coe_lt_coe_iff]; norm_num
  have hn054 : ¬ fin2MadsProblem.extremeBarrier !₂[0, 5 / 4] <
      fin2MadsProblem.extremeBarrier !₂[0, 1] := by
    rw [fin2_eb_eq hF054, fin2_eb_eq hF01, EReal.coe_lt_coe_iff]; norm_num
  have hnmq34 : ¬ fin2MadsProblem.extremeBarrier !₂[-1 / 4, 3 / 4] <
      fin2MadsProblem.extremeBarrier !₂[0, 1] := by
    rw [fin2MadsProblem.extremeBarrier_of_not_isFeasible hFmq34]; exact not_top_lt
  have hSval : eval !₂[0, 1] [] = (!₂[0, 1], false) := by rcases hev with rfl | rfl <;> simp
  have hPval : eval !₂[0, 1] [!₂[1 / 4, 1], !₂[0, 5 / 4], !₂[-1 / 4, 3 / 4]] =
      (!₂[1 / 4, 1], true) := by
    rcases hev with rfl | rfl
    · dsimp only [fin2Opp]
      rw [evalOpp_cons, ite_eq_left hyq1]
    · dsimp only [fin2Bat]
      rw [evalBatch_def, evalBatchAux_cons, fin2_eb_step_none !₂[0, 1] hyq1,
        evalBatchAux_cons, fin2_eb_step_not_acc !₂[0, 1] (some !₂[1 / 4, 1]) hn054,
        evalBatchAux_cons, fin2_eb_step_not_acc !₂[0, 1] (some !₂[1 / 4, 1]) hnmq34,
        evalBatchAux_nil]
  rw [madsStep_def, madsStepSucceeded_def, hS, hP, hSval, hPval]
  dsimp only [fin2MadsScheme]
  norm_num

private lemma fin2_step_zero_min
    {eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) × Bool}
    (heval : IsListSelectionEval (fun x t ↦
      fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x) eval)
    (Δ : ℝ) (k : ℕ) :
    madsStep fin2MadsScheme eval ⟨!₂[1 / 4, 1], Δ, k⟩ = ⟨!₂[1 / 4, 1], Δ / 2, k + 1⟩ ∧
      madsStepSucceeded fin2MadsScheme eval ⟨!₂[1 / 4, 1], Δ, k⟩ = false := by
  have hS : (eval !₂[1 / 4, 1] (fin2MadsScheme.search !₂[1 / 4, 1] Δ k)).2 = false := by
    by_contra h
    have htrue : (eval !₂[1 / 4, 1] (fin2MadsScheme.search !₂[1 / 4, 1] Δ k)).2 = true := by
      cases hval : (eval !₂[1 / 4, 1] (fin2MadsScheme.search !₂[1 / 4, 1] Δ k)).2 <;> simp_all
    have hlt := ((heval _ _).1 htrue).2
    dsimp only at hlt
    rw [fin2_eb_q1] at hlt
    exact ((fin2_eb_nonneg _).trans_lt hlt).false
  have hP : (eval !₂[1 / 4, 1] (fin2MadsScheme.poll !₂[1 / 4, 1] Δ k)).2 = false := by
    by_contra h
    have htrue : (eval !₂[1 / 4, 1] (fin2MadsScheme.poll !₂[1 / 4, 1] Δ k)).2 = true := by
      cases hval : (eval !₂[1 / 4, 1] (fin2MadsScheme.poll !₂[1 / 4, 1] Δ k)).2 <;> simp_all
    have hlt := ((heval _ _).1 htrue).2
    dsimp only at hlt
    rw [fin2_eb_q1] at hlt
    exact ((fin2_eb_nonneg _).trans_lt hlt).false
  rw [madsStep_def, madsStepSucceeded_def]
  dsimp only
  rw [hS, hP]
  simp [fin2MadsScheme]

private lemma fin2_traj_eq {eval : EuclideanSpace ℝ (Fin 2) → List (EuclideanSpace ℝ (Fin 2)) →
    EuclideanSpace ℝ (Fin 2) × Bool} (hev : eval = fin2Opp ∨ eval = fin2Bat) :
    let traj := madsTrajectory fin2MadsScheme eval ⟨!₂[0, 0], 1, 0⟩
    traj 0 = ⟨!₂[0, 0], 1, 0⟩ ∧
      traj 1 = ⟨!₂[0, 1], 2, 1⟩ ∧
      traj 2 = ⟨!₂[0, 1], 1, 2⟩ ∧
      traj 3 = ⟨!₂[0, 1], 1 / 2, 3⟩ ∧
      traj 4 = ⟨!₂[1 / 4, 1], 1, 4⟩ ∧
      traj 5 = ⟨!₂[1 / 4, 1], 1 / 2, 5⟩ ∧
      traj 6 = ⟨!₂[1 / 4, 1], 1 / 4, 6⟩ := by
  intro traj
  have heval : IsListSelectionEval (fun x t ↦
      fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x) eval := by
    rcases hev with rfl | rfl
    · exact isListSelectionEval_evalOpp _
    · exact isListSelectionEval_evalBatch _ _
  have hq : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have h0 : traj 0 = ⟨!₂[0, 0], 1, 0⟩ := rfl
  have h1 : traj 1 = ⟨!₂[0, 1], 2, 1⟩ := by
    dsimp only [traj]; rw [madsTrajectory_succ, show madsTrajectory fin2MadsScheme eval
      ⟨!₂[0, 0], 1, 0⟩ 0 = _ from h0]
    exact (fin2_step0 hev).1
  have h2 : traj 2 = ⟨!₂[0, 1], 1, 2⟩ := by
    dsimp only [traj]; rw [madsTrajectory_succ, show madsTrajectory fin2MadsScheme eval
      ⟨!₂[0, 0], 1, 0⟩ 1 = _ from h1]
    exact (fin2_step1 hev).1
  have h3 : traj 3 = ⟨!₂[0, 1], 1 / 2, 3⟩ := by
    dsimp only [traj]; rw [madsTrajectory_succ, show madsTrajectory fin2MadsScheme eval
      ⟨!₂[0, 0], 1, 0⟩ 2 = _ from h2]
    exact (fin2_step2 hev).1
  have h4 : traj 4 = ⟨!₂[1 / 4, 1], 1, 4⟩ := by
    dsimp only [traj]; rw [madsTrajectory_succ, show madsTrajectory fin2MadsScheme eval
      ⟨!₂[0, 0], 1, 0⟩ 3 = _ from h3]
    exact (fin2_step3 hev).1
  have h5 : traj 5 = ⟨!₂[1 / 4, 1], 1 / 2, 5⟩ := by
    dsimp only [traj]; rw [madsTrajectory_succ, show madsTrajectory fin2MadsScheme eval
      ⟨!₂[0, 0], 1, 0⟩ 4 = _ from h4]
    exact (fin2_step_zero_min heval 1 4).1
  have h6 : traj 6 = ⟨!₂[1 / 4, 1], 1 / 4, 6⟩ := by
    dsimp only [traj]; rw [madsTrajectory_succ, show madsTrajectory fin2MadsScheme eval
      ⟨!₂[0, 0], 1, 0⟩ 5 = _ from h5]
    have hs := (fin2_step_zero_min heval (1 / 2) 5).1
    rwa [hq] at hs
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Exact 7-state trace witness for `fin2MadsProblem` and `fin2MadsScheme` under both
opportunistic and batch extreme-barrier evaluation: exhibits two successful steps, four failed
steps, quadratic mesh refinement at `Δ = 1 / 2`, strict descent to `0`, and termination below
`epsStop = 3 / 8` at `k = 6`. -/
private theorem fin2MadsTrace_witness :
    let σ₀ : MadsState (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[0, 0], 1, 0⟩
    let trajOpp := madsTrajectory fin2MadsScheme
      (evalOpp (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x)) σ₀
    let trajBatch := madsTrajectory fin2MadsScheme
      (evalBatch (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x)
        fin2MadsProblem.extremeBarrier) σ₀
    trajOpp 0 = ⟨!₂[0, 0], 1, 0⟩ ∧
      trajOpp 1 = ⟨!₂[0, 1], 2, 1⟩ ∧
      trajOpp 2 = ⟨!₂[0, 1], 1, 2⟩ ∧
      trajOpp 3 = ⟨!₂[0, 1], 1 / 2, 3⟩ ∧
      trajOpp 4 = ⟨!₂[1 / 4, 1], 1, 4⟩ ∧
      trajOpp 5 = ⟨!₂[1 / 4, 1], 1 / 2, 5⟩ ∧
      trajOpp 6 = ⟨!₂[1 / 4, 1], 1 / 4, 6⟩ ∧
      (∀ k ≤ 6, trajBatch k = trajOpp k) ∧
      (∀ k : ℕ, fin2MadsProblem.IsFeasible (trajOpp k).x) ∧
      fin2MadsProblem.extremeBarrier (trajOpp 4).x <
        fin2MadsProblem.extremeBarrier (trajOpp 1).x ∧
      fin2MadsProblem.extremeBarrier (trajOpp 1).x <
        fin2MadsProblem.extremeBarrier (trajOpp 0).x ∧
      latticeMesh (trajOpp 3).x 1 1 ⊂
        latticeMesh (trajOpp 3).x (madsMeshSize (trajOpp 3).delta) 1 ∧
      (trajOpp 4).x ∈ latticeMesh (trajOpp 3).x (madsMeshSize (trajOpp 3).delta) 1 ∧
      (trajOpp 4).x ∉ latticeMesh (trajOpp 3).x 1 1 ∧
      (trajOpp 6).delta < fin2MadsScheme.epsStop ∧
      madsSuccessCount fin2MadsScheme
        (evalOpp (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x))
        σ₀ 6 = 2 ∧
      madsFailCount fin2MadsScheme
        (evalOpp (fun x t ↦ fin2MadsProblem.extremeBarrier t < fin2MadsProblem.extremeBarrier x))
        σ₀ 6 = 4 := by
  intro σ₀ trajOpp trajBatch
  have hF00 : fin2MadsProblem.IsFeasible !₂[0, 0] := (fin2_feas_iff _).mpr (by simp)
  have hF01 : fin2MadsProblem.IsFeasible !₂[0, 1] := (fin2_feas_iff _).mpr (by simp; norm_num)
  have hopp_is : IsListSelectionEval (fun x t ↦ fin2MadsProblem.extremeBarrier t <
      fin2MadsProblem.extremeBarrier x) fin2Opp := isListSelectionEval_evalOpp _
  obtain ⟨ho0, ho1, ho2, ho3, ho4, ho5, ho6⟩ := fin2_traj_eq (.inl rfl)
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := fin2_traj_eq (.inr rfl)
  have hbatch_eq : ∀ k ≤ 6, trajBatch k = trajOpp k := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb0.trans ho0.symm
    · exact hb1.trans ho1.symm
    · exact hb2.trans ho2.symm
    · exact hb3.trans ho3.symm
    · exact hb4.trans ho4.symm
    · exact hb5.trans ho5.symm
    · exact hb6.trans ho6.symm
  have hfeas_all : ∀ k : ℕ, fin2MadsProblem.IsFeasible (trajOpp k).x := fun k ↦
    fin2MadsProblem.mem_feasibleSet_iff.mp
      (madsTrajectory_mem_of_init fin2MadsScheme fin2MadsProblem.extremeBarrier
        (B := fin2MadsProblem.feasibleSet)
        (fun _ hy ↦ fin2MadsProblem.extremeBarrier_of_not_isFeasible
          (by simpa [fin2MadsProblem.mem_feasibleSet_iff] using hy))
        hopp_is (fin2MadsProblem.mem_feasibleSet_iff.mpr hF00) k)
  have hdesc41 : fin2MadsProblem.extremeBarrier (trajOpp 4).x <
      fin2MadsProblem.extremeBarrier (trajOpp 1).x := by
    dsimp only [trajOpp]; rw [ho4, ho1, fin2_eb_q1, fin2_eb_eq hF01]
    exact EReal.coe_pos.mpr (by norm_num)
  have hdesc10 : fin2MadsProblem.extremeBarrier (trajOpp 1).x <
      fin2MadsProblem.extremeBarrier (trajOpp 0).x := by
    dsimp only [trajOpp]; rw [ho1, ho0, fin2_eb_eq hF01, fin2_eb_eq hF00, EReal.coe_lt_coe_iff]
    norm_num
  have hmads_half : madsMeshSize (1 / 2 : ℝ) = (1 : ℝ) / ((4 : ℤ) : ℝ) := by
    rw [madsMeshSize_eq_sq_of_mem_Ioo (by norm_num)]; norm_num
  have hssub3 : latticeMesh (trajOpp 3).x 1 1 ⊂
      latticeMesh (trajOpp 3).x (madsMeshSize (trajOpp 3).delta) 1 := by
    dsimp only [trajOpp]; rw [ho3]; dsimp only; rw [hmads_half]
    exact latticeMesh_ssubset_div_int (by norm_num) !₂[0, 1] one_ne_zero (by simp) (k := 4)
      (by norm_num)
  have hmem4 : (trajOpp 4).x ∈ latticeMesh (trajOpp 3).x (madsMeshSize (trajOpp 3).delta) 1 := by
    dsimp only [trajOpp]; rw [ho4, ho3]; dsimp only
    have hmads_eq : madsMeshSize (1 / 2 : ℝ) = 1 / 4 := by
      rw [madsMeshSize_eq_sq_of_mem_Ioo (by norm_num)]; norm_num
    rw [hmads_eq]
    refine ⟨![1, 0], ?_⟩
    ext i; fin_cases i <;> simp
  have hnmem4 : (trajOpp 4).x ∉ latticeMesh (trajOpp 3).x 1 1 := by
    dsimp only [trajOpp]; rw [ho4, ho3]; dsimp only
    rintro ⟨z, hz⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
    simp only [Matrix.cons_val_zero, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, intVecCast_apply, one_mul, zero_add] at h0
    have hz4 : ((z 0 * 4 : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h4 : z 0 * 4 = 1 := Int.cast_injective hz4
    omega
  have hstop6 : (trajOpp 6).delta < fin2MadsScheme.epsStop := by
    dsimp only [trajOpp]; rw [ho6]; dsimp only [fin2MadsScheme]; norm_num
  have hsc : madsSuccessCount fin2MadsScheme fin2Opp σ₀ 6 = 2 := by
    have hs0 : madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp 0) = true := by
      dsimp only [trajOpp]; rw [ho0]; exact (fin2_step0 (.inl rfl)).2
    have hs1 : madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp 1) = false := by
      dsimp only [trajOpp]; rw [ho1]; exact (fin2_step1 (.inl rfl)).2
    have hs2 : madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp 2) = false := by
      dsimp only [trajOpp]; rw [ho2]; exact (fin2_step2 (.inl rfl)).2
    have hs3 : madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp 3) = true := by
      dsimp only [trajOpp]; rw [ho3]; exact (fin2_step3 (.inl rfl)).2
    have hs4 : madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp 4) = false := by
      dsimp only [trajOpp]; rw [ho4]; exact (fin2_step_zero_min hopp_is 1 4).2
    have hs5 : madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp 5) = false := by
      dsimp only [trajOpp]; rw [ho5]; exact (fin2_step_zero_min hopp_is (1 / 2) 5).2
    have hstep_cnt : ∀ k : ℕ, madsSuccessCount fin2MadsScheme fin2Opp σ₀ (k + 1) =
        madsSuccessCount fin2MadsScheme fin2Opp σ₀ k +
          if madsStepSucceeded fin2MadsScheme fin2Opp (trajOpp k) then 1 else 0 :=
      fun k ↦ madsSuccessCount_succ _ _ _ k
    rw [hstep_cnt 5, hstep_cnt 4, hstep_cnt 3, hstep_cnt 2, hstep_cnt 1, hstep_cnt 0,
      madsSuccessCount_zero, hs0, hs1, hs2, hs3, hs4, hs5]
    decide
  have hfc : madsFailCount fin2MadsScheme fin2Opp σ₀ 6 = 4 := by
    have hsum := madsSuccessCount_add_madsFailCount fin2MadsScheme fin2Opp σ₀ 6
    omega
  exact ⟨ho0, ho1, ho2, ho3, ho4, ho5, ho6, hbatch_eq, hfeas_all, hdesc41, hdesc10,
    hssub3, hmem4, hnmem4, hstop6, hsc, hfc⟩

end Fin2Witness

end PaperLib.DirectSearch
