module

public import PaperLib.Optimization.NonlinearProgramming.DirectSearch.Basic
public import PaperLib.Optimization.NonlinearProgramming.DirectSearch.Mesh
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MADS Schemes, Evaluators, Trajectory Congruence, and Termination Bounds

Theory of Mesh Adaptive Direct Search (MADS) trajectories, opportunistic and batch trial-list
evaluators, antitone descent, barrier invariance, Phase 1 / Phase 2 trajectory equivalence between
full and interruptible Extreme Barrier, and step-size termination bounds:

1. **MADS states, schemes, and Euclidean realizations**: `PaperLib.DirectSearch.MadsState`,
   `PaperLib.DirectSearch.MadsScheme`, `PaperLib.DirectSearch.MadsScheme.IsAdmissible`,
   `PaperLib.DirectSearch.MadsScheme.IsEuclideanMads` (with lattice-mesh containment and step-size
   norm bound
   `PaperLib.DirectSearch.MadsScheme.IsEuclideanMads.poll_mem_latticeMesh_and_supNorm_le`),
   `PaperLib.DirectSearch.DynamicMadsScheme`, and
   `PaperLib.DirectSearch.DynamicMadsScheme.IsHistoryIndependent`.
2. **Trial-list evaluators**: opportunistic `PaperLib.DirectSearch.evalOpp`, merit-minimizing
   batch `PaperLib.DirectSearch.evalBatch`, specification predicate
   `PaperLib.DirectSearch.IsListSelectionEval`, and predicate/preorder congruence laws.
3. **Trajectory invariants and congruence**: single-step transition
   `PaperLib.DirectSearch.madsStep` (with specification `PaperLib.DirectSearch.madsStep_spec`),
   trajectory `PaperLib.DirectSearch.madsTrajectory`, dynamic reduction
   `PaperLib.DirectSearch.dynamicMadsTrajectory_fst_eq_of_isHistoryIndependent`, step counters
   `PaperLib.DirectSearch.madsSuccessCount` and `PaperLib.DirectSearch.madsFailCount`, antitone
   descent, domain/barrier invariance, and Phase 1 / Phase 2 trajectory equivalence between full and
   interruptible Extreme Barrier (`EB = Int`), including identical first-feasible stopping steps
   (`PaperLib.DirectSearch.firstFeasibleIndex`).
4. **Frame-size evolution and termination bounds**: exact exponential formula
   $\Delta^k = \Delta^0 r_{\mathrm{exp}}^{s_k} r_{\mathrm{shr}}^{-u_k}$, tail-failure termination,
   bounded-success termination, and logarithmic lower step bounds.

## Main declarations

- `PaperLib.DirectSearch.MadsState`, `PaperLib.DirectSearch.MadsScheme`,
  `PaperLib.DirectSearch.MadsScheme.IsAdmissible`,
  `PaperLib.DirectSearch.MadsScheme.IsEuclideanMads`,
  `PaperLib.DirectSearch.MadsScheme.IsEuclideanMads.poll_mem_latticeMesh_and_supNorm_le`,
  `PaperLib.DirectSearch.DynamicMadsScheme`,
  `PaperLib.DirectSearch.DynamicMadsScheme.IsHistoryIndependent`,
  `PaperLib.DirectSearch.DynamicMadsScheme.toMadsScheme`.
- `PaperLib.DirectSearch.evalOpp`, `PaperLib.DirectSearch.evalBatch`,
  `PaperLib.DirectSearch.IsListSelectionEval`, `PaperLib.DirectSearch.evalOpp_spec`,
  `PaperLib.DirectSearch.evalBatch_spec`, `PaperLib.DirectSearch.evalOpp_congr`,
  `PaperLib.DirectSearch.evalBatch_congr`.
- `PaperLib.DirectSearch.madsStep`, `PaperLib.DirectSearch.madsStep_spec`,
  `PaperLib.DirectSearch.madsTrajectory`, `PaperLib.DirectSearch.dynamicMadsStep`,
  `PaperLib.DirectSearch.dynamicMadsTrajectory`,
  `PaperLib.DirectSearch.dynamicMadsTrajectory_fst_eq_of_isHistoryIndependent`,
  `PaperLib.DirectSearch.firstFeasibleIndex`.
- `PaperLib.DirectSearch.madsTrajectory_merit_antitone`,
  `PaperLib.DirectSearch.madsTrajectory_mem_of_init`,
  `PaperLib.DirectSearch.madsTrajectory_phaseOne_eb_eq_int_opp`,
  `PaperLib.DirectSearch.madsTrajectory_phaseOne_eb_eq_int_batch`,
  `PaperLib.DirectSearch.firstFeasibleIndex_phaseOne_eb_eq_int_opp`,
  `PaperLib.DirectSearch.firstFeasibleIndex_phaseOne_eb_eq_int_batch`,
  `PaperLib.DirectSearch.madsTrajectory_phaseTwo_eb_eq_int_opp`,
  `PaperLib.DirectSearch.madsTrajectory_phaseTwo_eb_eq_int_batch`,
  `PaperLib.DirectSearch.madsTrajectory_delta_eq`,
  `PaperLib.DirectSearch.madsTrajectory_delta_lt_epsStop_of_tail_fail`,
  `PaperLib.DirectSearch.madsTrajectory_delta_lt_epsStop_of_bounded_success`,
  `PaperLib.DirectSearch.madsTrajectory_lt_epsStop_imp_step_gt`.
-/

public section

namespace PaperLib.DirectSearch

/-! ### 1. MADS States, Schemes, Euclidean Realizations, and Dynamic Schemes -/

section Schemes

/-- State `(x, delta, iter)` of a MADS iteration on ambient space `X`. -/
@[ext]
structure MadsState (X : Type*) where
  /-- Current incumbent point. -/
  x : X
  /-- Current frame-size parameter `Δ`. -/
  delta : ℝ
  /-- Current iteration index `k`. -/
  iter : ℕ

/-- A model-free (history-independent) MADS scheme on `X`. -/
@[ext]
structure MadsScheme (X : Type*) where
  /-- Search trial-list generator `(x, Δ, k) ↦ S(x, Δ, k)`. -/
  search : X → ℝ → ℕ → List X
  /-- Poll trial-list generator `(x, Δ, k) ↦ P(x, Δ, k)`. -/
  poll : X → ℝ → ℕ → List X
  /-- Frame-size expansion factor `r_exp ≥ 1`. -/
  rExp : ℝ
  /-- Frame-size shrink divider `r_shr > 1`. -/
  rShr : ℝ
  /-- Stopping tolerance `ε_stop > 0`. -/
  epsStop : ℝ

namespace MadsScheme

/-- Admissibility predicate for a `MadsScheme`: `1 ≤ rExp`, `1 < rShr`, and `0 < epsStop`. -/
@[expose]
def IsAdmissible {X : Type*} (A : MadsScheme X) : Prop :=
  1 ≤ A.rExp ∧ 1 < A.rShr ∧ 0 < A.epsStop

/-- Definitional unfolding of `MadsScheme.IsAdmissible`. -/
theorem isAdmissible_def {X : Type*} (A : MadsScheme X) :
    A.IsAdmissible = (1 ≤ A.rExp ∧ 1 < A.rShr ∧ 0 < A.epsStop) := by rfl

/-- Equational characterization of `MadsScheme.IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff {X : Type*} (A : MadsScheme X) :
    A.IsAdmissible ↔ 1 ≤ A.rExp ∧ 1 < A.rShr ∧ 0 < A.epsStop := Iff.rfl

/-- Under `A.IsAdmissible`, `1 ≤ A.rExp`. -/
theorem IsAdmissible.one_le_rExp {X : Type*} {A : MadsScheme X} (hA : A.IsAdmissible) :
    1 ≤ A.rExp := hA.1

/-- Under `A.IsAdmissible`, `1 < A.rShr`. -/
theorem IsAdmissible.one_lt_rShr {X : Type*} {A : MadsScheme X} (hA : A.IsAdmissible) :
    1 < A.rShr := hA.2.1

/-- Under `A.IsAdmissible`, `0 < A.epsStop`. -/
theorem IsAdmissible.epsStop_pos {X : Type*} {A : MadsScheme X} (hA : A.IsAdmissible) :
    0 < A.epsStop := hA.2.2

/-- Euclidean MADS realization with generator matrix `G : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose]
def IsEuclideanMads {n : ℕ} (A : MadsScheme (EuclideanSpace ℝ (Fin n)))
    (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit G.det ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) (k : ℕ), 0 < Δ →
      (∀ t ∈ A.search x Δ k, t ∈ latticeMesh x (madsMeshSize Δ) G) ∧
      ∃ D : List (EuclideanSpace ℝ (Fin n)),
        IsPositiveSpanningList D ∧
          (∀ d ∈ D, ∃ z : Fin n → ℤ, d = G.toEuclideanLin (intVecCast n z)) ∧
          (∀ d ∈ D, madsMeshSize Δ * supNorm d ≤ Δ * matrixLinftyNorm G) ∧
          A.poll x Δ k = D.map (fun d ↦ x + madsMeshSize Δ • d)

/-- Definitional unfolding of `MadsScheme.IsEuclideanMads`. -/
theorem isEuclideanMads_def {n : ℕ} (A : MadsScheme (EuclideanSpace ℝ (Fin n)))
    (G : Matrix (Fin n) (Fin n) ℝ) :
    A.IsEuclideanMads G =
      (IsUnit G.det ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) (k : ℕ), 0 < Δ →
          (∀ t ∈ A.search x Δ k, t ∈ latticeMesh x (madsMeshSize Δ) G) ∧
          ∃ D : List (EuclideanSpace ℝ (Fin n)),
            IsPositiveSpanningList D ∧
              (∀ d ∈ D, ∃ z : Fin n → ℤ, d = G.toEuclideanLin (intVecCast n z)) ∧
              (∀ d ∈ D, madsMeshSize Δ * supNorm d ≤ Δ * matrixLinftyNorm G) ∧
              A.poll x Δ k = D.map (fun d ↦ x + madsMeshSize Δ • d)) := by rfl

/-- Under `A.IsEuclideanMads G` and `0 < Δ`, every poll point lies on
`latticeMesh x (madsMeshSize Δ) G` and within `supNorm (t - x) ≤ Δ * matrixLinftyNorm G`. -/
theorem IsEuclideanMads.poll_mem_latticeMesh_and_supNorm_le {n : ℕ}
    {A : MadsScheme (EuclideanSpace ℝ (Fin n))} {G : Matrix (Fin n) (Fin n) ℝ}
    (hE : A.IsEuclideanMads G) {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) (k : ℕ)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ A.poll x Δ k) :
    t ∈ latticeMesh x (madsMeshSize Δ) G ∧ supNorm (t - x) ≤ Δ * matrixLinftyNorm G := by
  obtain ⟨_, D, _, hDz, hDnorm, hP⟩ := hE.2 x Δ k hΔ
  rw [hP, List.mem_map] at ht
  rcases ht with ⟨d, hd, rfl⟩
  have hdn := hDnorm d hd
  obtain ⟨z, rfl⟩ := hDz d hd
  refine ⟨⟨z, rfl⟩, ?_⟩
  have hδpos : 0 < madsMeshSize Δ := (madsMeshSize_pos_iff Δ).mpr hΔ
  rw [add_sub_cancel_left, supNorm_smul, abs_of_pos hδpos]
  exact hdn

end MadsScheme

/-- A history-dependent MADS scheme with history state space `H`. -/
@[ext]
structure DynamicMadsScheme (X H : Type*) where
  /-- History-dependent search generator `(x, Δ, k, H) ↦ S_dyn(x, Δ, k, H)`. -/
  searchDyn : X → ℝ → ℕ → H → List X
  /-- History-dependent poll generator `(x, Δ, k, H) ↦ P_dyn(x, Δ, k, H)`. -/
  pollDyn : X → ℝ → ℕ → H → List X
  /-- Frame-size expansion factor `r_exp ≥ 1`. -/
  rExp : ℝ
  /-- Frame-size shrink divider `r_shr > 1`. -/
  rShr : ℝ
  /-- Stopping tolerance `ε_stop > 0`. -/
  epsStop : ℝ

namespace DynamicMadsScheme

/-- History independence (model-free condition) for a `DynamicMadsScheme`: search and poll lists
do not depend on the accumulated evaluation history. -/
def IsHistoryIndependent {X H : Type*} (D : DynamicMadsScheme X H) : Prop :=
  ∀ x Δ k h₁ h₂, D.searchDyn x Δ k h₁ = D.searchDyn x Δ k h₂ ∧
    D.pollDyn x Δ k h₁ = D.pollDyn x Δ k h₂

/-- Definitional unfolding of `DynamicMadsScheme.IsHistoryIndependent`. -/
theorem isHistoryIndependent_def {X H : Type*} (D : DynamicMadsScheme X H) :
    D.IsHistoryIndependent = (∀ x Δ k h₁ h₂, D.searchDyn x Δ k h₁ = D.searchDyn x Δ k h₂ ∧
      D.pollDyn x Δ k h₁ = D.pollDyn x Δ k h₂) := by rfl

/-- Induces a static `MadsScheme` from a `DynamicMadsScheme` anchored at reference history `h₀`.
-/
def toMadsScheme {X H : Type*} (D : DynamicMadsScheme X H) (h₀ : H) : MadsScheme X where
  search x Δ k := D.searchDyn x Δ k h₀
  poll x Δ k := D.pollDyn x Δ k h₀
  rExp := D.rExp
  rShr := D.rShr
  epsStop := D.epsStop

@[simp]
theorem toMadsScheme_search {X H : Type*} (D : DynamicMadsScheme X H) (h₀ : H)
    (x : X) (Δ : ℝ) (k : ℕ) : (D.toMadsScheme h₀).search x Δ k = D.searchDyn x Δ k h₀ := by rfl

@[simp]
theorem toMadsScheme_poll {X H : Type*} (D : DynamicMadsScheme X H) (h₀ : H)
    (x : X) (Δ : ℝ) (k : ℕ) : (D.toMadsScheme h₀).poll x Δ k = D.pollDyn x Δ k h₀ := by rfl

@[simp]
theorem toMadsScheme_rExp {X H : Type*} (D : DynamicMadsScheme X H) (h₀ : H) :
    (D.toMadsScheme h₀).rExp = D.rExp := by rfl

@[simp]
theorem toMadsScheme_rShr {X H : Type*} (D : DynamicMadsScheme X H) (h₀ : H) :
    (D.toMadsScheme h₀).rShr = D.rShr := by rfl

@[simp]
theorem toMadsScheme_epsStop {X H : Type*} (D : DynamicMadsScheme X H) (h₀ : H) :
    (D.toMadsScheme h₀).epsStop = D.epsStop := by rfl

end DynamicMadsScheme

end Schemes

/-! ### 2. Opportunistic and Batch Evaluators -/

section Evaluators

/-- Opportunistic list evaluator: returns `(t, true)` for the earliest `t ∈ L` satisfying
`acc x t`, or `(x, false)` if no element of `L` is accepted. -/
noncomputable def evalOpp {X : Type*} (acc : X → X → Prop) (x : X) : List X → X × Bool
  | [] => (x, false)
  | t :: ts => by classical exact if acc x t then (t, true) else evalOpp acc x ts

/-- Definitional unfolding of `PaperLib.DirectSearch.evalOpp` on `[]`. -/
@[simp]
theorem evalOpp_nil {X : Type*} (acc : X → X → Prop) (x : X) :
    evalOpp acc x [] = (x, false) := by rfl

/-- Definitional unfolding of `PaperLib.DirectSearch.evalOpp` on `t :: ts`. -/
theorem evalOpp_cons {X : Type*} (acc : X → X → Prop) (x t : X) (ts : List X) :
    evalOpp acc x (t :: ts) =
      (by classical exact if acc x t then (t, true) else evalOpp acc x ts) := by rfl

/-- Specification of `PaperLib.DirectSearch.evalOpp`. -/
theorem evalOpp_spec {X : Type*} (acc : X → X → Prop) (x : X) (L : List X) :
    ((evalOpp acc x L).2 = true → (evalOpp acc x L).1 ∈ L ∧ acc x (evalOpp acc x L).1) ∧
      ((evalOpp acc x L).2 = false → (evalOpp acc x L).1 = x ∧ ∀ t ∈ L, ¬ acc x t) := by
  classical
  induction L with
  | nil => simp
  | cons t ts ih =>
    rw [evalOpp_cons]
    split_ifs with hacc
    · exact ⟨fun _ ↦ ⟨List.mem_cons_self, hacc⟩, fun h ↦ absurd h (by decide)⟩
    · refine ⟨fun ht ↦ ⟨List.mem_cons_of_mem t (ih.1 ht).1, (ih.1 ht).2⟩, fun hf ↦ ?_⟩
      refine ⟨(ih.2 hf).1, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hus
      · exact hacc
      · exact (ih.2 hf).2 u hus

/-- Congruence of `PaperLib.DirectSearch.evalOpp` when `acc₁` and `acc₂` agree on `{x} × L`. -/
theorem evalOpp_congr {X : Type*} {acc₁ acc₂ : X → X → Prop} {x : X} {L : List X}
    (h : ∀ t ∈ L, acc₁ x t ↔ acc₂ x t) :
    evalOpp acc₁ x L = evalOpp acc₂ x L := by
  classical
  induction L with
  | nil => rfl
  | cons t ts ih =>
    rw [evalOpp_cons, evalOpp_cons]
    have ht : acc₁ x t ↔ acc₂ x t := h t List.mem_cons_self
    have hts : evalOpp acc₁ x ts = evalOpp acc₂ x ts :=
      ih fun u hu ↦ h u (List.mem_cons_of_mem t hu)
    by_cases h1 : acc₁ x t
    · have h2 : acc₂ x t := ht.mp h1
      simp [h1, h2]
    · have h2 : ¬ acc₂ x t := fun h' ↦ h1 (ht.mpr h')
      simp [h1, h2, hts]

/-- Single update step of the merit-minimizing batch accumulator. -/
noncomputable def evalBatchStep {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (best : Option X) (t : X) : Option X := by
  classical
  exact if acc x t then
    match best with
    | none => some t
    | some b => if merit t < merit b then some t else some b
  else best

/-- When `¬ acc x t`, `evalBatchStep` leaves `best` unchanged. -/
theorem evalBatchStep_of_not_acc {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (best : Option X) {t : X} (ht : ¬ acc x t) :
    evalBatchStep acc merit x best t = best := by
  classical
  dsimp only [evalBatchStep]
  exact ite_eq_right ht

/-- When `acc x t` and `best = none`, `evalBatchStep` selects `some t`. -/
theorem evalBatchStep_none_of_acc {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) {t : X} (ht : acc x t) :
    evalBatchStep acc merit x none t = some t := by
  classical
  dsimp only [evalBatchStep]
  exact ite_eq_left ht

/-- When `acc x t` and `merit t < merit b`, `evalBatchStep` replaces `some b` with `some t`. -/
theorem evalBatchStep_some_of_acc_lt {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x b t : X) (ht : acc x t) (hlt : merit t < merit b) :
    evalBatchStep acc merit x (some b) t = some t := by
  classical
  dsimp only [evalBatchStep]
  rw [ite_eq_left ht, ite_eq_left hlt]

/-- When `acc x t` and `¬ merit t < merit b`, `evalBatchStep` retains `some b`. -/
theorem evalBatchStep_some_of_acc_not_lt {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x b t : X) (ht : acc x t) (hnlt : ¬ merit t < merit b) :
    evalBatchStep acc merit x (some b) t = some b := by
  classical
  dsimp only [evalBatchStep]
  rw [ite_eq_left ht, ite_eq_right hnlt]

/-- Auxiliary accumulator for `PaperLib.DirectSearch.evalBatch` scanning a list left-to-right from
`best`. -/
noncomputable def evalBatchAux {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (best : Option X) : List X → Option X
  | [] => best
  | t :: ts => evalBatchAux acc merit x (evalBatchStep acc merit x best t) ts

@[simp]
theorem evalBatchAux_nil {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (best : Option X) :
    evalBatchAux acc merit x best [] = best := by rfl

@[simp]
theorem evalBatchAux_cons {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (best : Option X) (t : X) (ts : List X) :
    evalBatchAux acc merit x best (t :: ts) =
      evalBatchAux acc merit x (evalBatchStep acc merit x best t) ts := by rfl

/-- Merit-minimizing batch evaluator: returns `(b, true)` where `b` is the earliest accepted element
`t ∈ L` (`acc x t`) achieving minimal `merit t`, or `(x, false)` if none is accepted. -/
noncomputable def evalBatch {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (L : List X) : X × Bool :=
  match evalBatchAux acc merit x none L with
  | some b => (b, true)
  | none => (x, false)

/-- Definitional unfolding of `PaperLib.DirectSearch.evalBatch`. -/
theorem evalBatch_def {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (L : List X) :
    evalBatch acc merit x L =
      match evalBatchAux acc merit x none L with
      | some b => (b, true)
      | none => (x, false) := by rfl

/-- On an empty list, `PaperLib.DirectSearch.evalBatch` rejects and returns `(x, false)`. -/
@[simp]
theorem evalBatch_nil {X : Type*} (acc : X → X → Prop) (merit : X → EReal) (x : X) :
    evalBatch acc merit x [] = (x, false) := by rfl

/-- Single-step unfolding of `PaperLib.DirectSearch.evalBatch` on `t :: ts` (expanding
`evalBatchAux`). -/
theorem evalBatch_cons_eq_aux {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x t : X) (ts : List X) :
    evalBatch acc merit x (t :: ts) =
      match evalBatchAux acc merit x (evalBatchStep acc merit x none t) ts with
      | some b => (b, true)
      | none => (x, false) := by rfl

private lemma evalBatchStep_spec {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (init : Option X) (t : X) (hinit : ∀ b, init = some b → acc x b) :
    (evalBatchStep acc merit x init t = none → init = none ∧ ¬ acc x t) ∧
      (∀ b, evalBatchStep acc merit x init t = some b →
        (b = t ∨ init = some b) ∧ acc x b ∧ (acc x t → merit b ≤ merit t) ∧
          (∀ b₀, init = some b₀ → merit b ≤ merit b₀)) := by
  by_cases hacc : acc x t
  · cases init with
    | none =>
      rw [evalBatchStep_none_of_acc acc merit x hacc]
      refine ⟨fun h ↦ (by cases h), fun b hb ↦ ?_⟩
      cases hb
      exact ⟨.inl rfl, hacc, fun _ ↦ le_rfl, fun _ h ↦ by cases h⟩
    | some b₀ =>
      by_cases hlt : merit t < merit b₀
      · rw [evalBatchStep_some_of_acc_lt acc merit x b₀ t hacc hlt]
        refine ⟨fun h ↦ (by cases h), fun b hb ↦ ?_⟩
        cases hb
        refine ⟨.inl rfl, hacc, fun _ ↦ le_rfl, fun c hc ↦ ?_⟩
        cases hc; exact hlt.le
      · rw [evalBatchStep_some_of_acc_not_lt acc merit x b₀ t hacc hlt]
        refine ⟨fun h ↦ (by cases h), fun b hb ↦ ?_⟩
        cases hb
        refine ⟨.inr rfl, hinit _ rfl, fun _ ↦ not_lt.mp hlt, fun c hc ↦ ?_⟩
        cases hc; exact le_rfl
  · rw [evalBatchStep_of_not_acc acc merit x init hacc]
    refine ⟨fun h ↦ ⟨h, hacc⟩, fun b hb ↦ ?_⟩
    exact ⟨.inr hb, hinit b hb, fun h ↦ absurd h hacc,
      fun b₀ hb₀ ↦ by rw [hb] at hb₀; cases hb₀; exact le_rfl⟩

private lemma evalBatchAux_spec {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (L : List X) (init : Option X) (hinit : ∀ b, init = some b → acc x b) :
    (evalBatchAux acc merit x init L = none → init = none ∧ ∀ t ∈ L, ¬ acc x t) ∧
      (∀ b, evalBatchAux acc merit x init L = some b →
        (b ∈ L ∨ init = some b) ∧ acc x b ∧
          (∀ t ∈ L, acc x t → merit b ≤ merit t) ∧
          (∀ b₀, init = some b₀ → merit b ≤ merit b₀)) := by
  induction L generalizing init with
  | nil =>
    rw [evalBatchAux_nil]
    refine ⟨fun hr ↦ ⟨hr, fun _ ht ↦ absurd ht List.not_mem_nil⟩, fun b hr ↦ ?_⟩
    exact ⟨.inr hr, hinit b hr, fun _ ht ↦ absurd ht List.not_mem_nil,
      fun b₀ hb₀ ↦ by rw [hr] at hb₀; cases hb₀; exact le_rfl⟩
  | cons t ts ih =>
    rw [evalBatchAux_cons]
    obtain ⟨hs_none, hs_some⟩ := evalBatchStep_spec acc merit x init t hinit
    obtain ⟨ih_none, ih_some⟩ :=
      ih (evalBatchStep acc merit x init t) (fun b hb ↦ (hs_some b hb).2.1)
    refine ⟨fun hr ↦ ?_, fun b hr ↦ ?_⟩
    · obtain ⟨hstep_none, hts⟩ := ih_none hr
      obtain ⟨hinit_none, hnot_t⟩ := hs_none hstep_none
      refine ⟨hinit_none, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hut
      · exact hnot_t
      · exact hts u hut
    · obtain ⟨hb_ts, hacc_b, hb_le_ts, hb_le_step⟩ := ih_some b hr
      have hb_mem : b ∈ t :: ts ∨ init = some b := by
        rcases hb_ts with hts | hstep
        · exact .inl (List.mem_cons_of_mem t hts)
        · rcases (hs_some b hstep).1 with rfl | hinit_b
          · exact .inl List.mem_cons_self
          · exact .inr hinit_b
      have hb_le_t : acc x t → merit b ≤ merit t := fun hau ↦ by
        rcases Option.eq_none_or_eq_some (evalBatchStep acc merit x init t) with hnone | ⟨s, hs⟩
        · exact absurd hau (hs_none hnone).2
        · exact (hb_le_step s hs).trans ((hs_some s hs).2.2.1 hau)
      have hb_le_init : ∀ b₀, init = some b₀ → merit b ≤ merit b₀ := fun b₀ hb₀ ↦ by
        rcases Option.eq_none_or_eq_some (evalBatchStep acc merit x init t) with hnone | ⟨s, hs⟩
        · exact absurd (hs_none hnone).1 (by rw [hb₀]; simp)
        · exact (hb_le_step s hs).trans ((hs_some s hs).2.2.2 b₀ hb₀)
      refine ⟨hb_mem, hacc_b, fun u hu hau ↦ ?_, hb_le_init⟩
      rcases List.mem_cons.mp hu with rfl | hut
      · exact hb_le_t hau
      · exact hb_le_ts u hut hau

/-- Specification of `PaperLib.DirectSearch.evalBatch`. -/
theorem evalBatch_spec {X : Type*} (acc : X → X → Prop) (merit : X → EReal)
    (x : X) (L : List X) :
    ((evalBatch acc merit x L).2 = true →
      (evalBatch acc merit x L).1 ∈ L ∧ acc x (evalBatch acc merit x L).1 ∧
        ∀ t ∈ L, acc x t → merit (evalBatch acc merit x L).1 ≤ merit t) ∧
      ((evalBatch acc merit x L).2 = false →
        (evalBatch acc merit x L).1 = x ∧ ∀ t ∈ L, ¬ acc x t) := by
  have hspec := evalBatchAux_spec acc merit x L none (fun _ h ↦ by cases h)
  rw [evalBatch_def]
  cases hres : evalBatchAux acc merit x none L with
  | none =>
    simp only [Bool.false_eq_true, false_implies, true_and, true_implies]
    exact (hspec.1 hres).2
  | some b =>
    obtain ⟨hb_mem, hacc_b, hb_le, _⟩ := hspec.2 b hres
    rcases hb_mem with hb | hb
    · exact ⟨fun _ ↦ ⟨hb, hacc_b, hb_le⟩, fun h ↦ by simp at h⟩
    · cases hb

private lemma evalBatchStep_congr {X : Type*} {acc₁ acc₂ : X → X → Prop}
    {merit₁ merit₂ : X → EReal} {x : X} {init : Option X} {t : X}
    (hacc : acc₁ x t ↔ acc₂ x t)
    (hpre : ∀ u, init = some u → acc₁ x t → (merit₁ t < merit₁ u ↔ merit₂ t < merit₂ u)) :
    evalBatchStep acc₁ merit₁ x init t = evalBatchStep acc₂ merit₂ x init t := by
  by_cases h1 : acc₁ x t
  · have h2 : acc₂ x t := hacc.mp h1
    cases init with
    | none =>
      rw [evalBatchStep_none_of_acc acc₁ merit₁ x h1, evalBatchStep_none_of_acc acc₂ merit₂ x h2]
    | some u =>
      have hlt := hpre u rfl h1
      by_cases hm1 : merit₁ t < merit₁ u
      · rw [evalBatchStep_some_of_acc_lt acc₁ merit₁ x u t h1 hm1,
          evalBatchStep_some_of_acc_lt acc₂ merit₂ x u t h2 (hlt.mp hm1)]
      · have hm2 : ¬ merit₂ t < merit₂ u := fun h ↦ hm1 (hlt.mpr h)
        rw [evalBatchStep_some_of_acc_not_lt acc₁ merit₁ x u t h1 hm1,
          evalBatchStep_some_of_acc_not_lt acc₂ merit₂ x u t h2 hm2]
  · have h2 : ¬ acc₂ x t := fun h ↦ h1 (hacc.mpr h)
    rw [evalBatchStep_of_not_acc acc₁ merit₁ x init h1,
      evalBatchStep_of_not_acc acc₂ merit₂ x init h2]

private lemma evalBatchAux_congr {X : Type*} {acc₁ acc₂ : X → X → Prop}
    {merit₁ merit₂ : X → EReal} {x : X} {L : List X} (init : Option X)
    (hacc : ∀ t ∈ L, acc₁ x t ↔ acc₂ x t)
    (hpre : ∀ u v, ((u ∈ L ∧ acc₁ x u) ∨ init = some u) →
      v ∈ L → acc₁ x v → (merit₁ v < merit₁ u ↔ merit₂ v < merit₂ u)) :
    evalBatchAux acc₁ merit₁ x init L = evalBatchAux acc₂ merit₂ x init L := by
  induction L generalizing init with
  | nil => rfl
  | cons t ts ih =>
    rw [evalBatchAux_cons, evalBatchAux_cons]
    have hstep := evalBatchStep_congr (init := init) (merit₁ := merit₁) (merit₂ := merit₂)
      (hacc t List.mem_cons_self)
      (fun u hu ht ↦ hpre u t (.inr hu) List.mem_cons_self ht)
    rw [hstep]
    refine ih _ (fun u hu ↦ hacc u (List.mem_cons_of_mem t hu)) fun u v hu hv hav ↦ ?_
    refine hpre u v ?_ (List.mem_cons_of_mem t hv) hav
    rcases hu with ⟨hu_ts, hau⟩ | hstep_eq
    · exact .inl ⟨List.mem_cons_of_mem t hu_ts, hau⟩
    · by_cases ht2 : acc₂ x t
      · have ht1 : acc₁ x t := (hacc t List.mem_cons_self).mpr ht2
        cases init with
        | none =>
          rw [evalBatchStep_none_of_acc acc₂ merit₂ x ht2] at hstep_eq
          cases hstep_eq
          exact .inl ⟨List.mem_cons_self, ht1⟩
        | some b =>
          by_cases hm2 : merit₂ t < merit₂ b
          · rw [evalBatchStep_some_of_acc_lt acc₂ merit₂ x b t ht2 hm2] at hstep_eq
            cases hstep_eq
            exact .inl ⟨List.mem_cons_self, ht1⟩
          · rw [evalBatchStep_some_of_acc_not_lt acc₂ merit₂ x b t ht2 hm2] at hstep_eq
            cases hstep_eq
            exact .inr rfl
      · rw [evalBatchStep_of_not_acc acc₂ merit₂ x init ht2] at hstep_eq
        exact .inr hstep_eq

/-- Congruence of `PaperLib.DirectSearch.evalBatch` when acceptance predicates agree on
`{x} × L` and merit preorders agree on accepted elements of `L`. -/
theorem evalBatch_congr {X : Type*} {acc₁ acc₂ : X → X → Prop}
    {merit₁ merit₂ : X → EReal} {x : X} {L : List X}
    (hacc : ∀ t ∈ L, acc₁ x t ↔ acc₂ x t)
    (hpre : ∀ u ∈ L, ∀ v ∈ L, acc₁ x u → acc₁ x v →
      (merit₁ v < merit₁ u ↔ merit₂ v < merit₂ u)) :
    evalBatch acc₁ merit₁ x L = evalBatch acc₂ merit₂ x L := by
  rw [evalBatch_def, evalBatch_def]
  have haux := evalBatchAux_congr (acc₁ := acc₁) (acc₂ := acc₂)
    (merit₁ := merit₁) (merit₂ := merit₂) (x := x) (L := L) none hacc
    fun u v hu hv hav ↦ by
      rcases hu with ⟨huL, hau⟩ | hnone
      · exact hpre u huL v hv hau hav
      · cases hnone
  rw [haux]

/-- Abstract specification satisfied by any valid trial-list evaluator (including both `evalOpp`
and `evalBatch`). -/
@[expose]
def IsListSelectionEval {X : Type*} (acc : X → X → Prop)
    (eval : X → List X → X × Bool) : Prop :=
  ∀ x L, ((eval x L).2 = true → (eval x L).1 ∈ L ∧ acc x (eval x L).1) ∧
    ((eval x L).2 = false → (eval x L).1 = x ∧ ∀ t ∈ L, ¬ acc x t)

/-- `PaperLib.DirectSearch.evalOpp acc` satisfies `PaperLib.DirectSearch.IsListSelectionEval acc`.
-/
theorem isListSelectionEval_evalOpp {X : Type*} (acc : X → X → Prop) :
    IsListSelectionEval acc (evalOpp acc) :=
  fun x L ↦ evalOpp_spec acc x L

/-- `PaperLib.DirectSearch.evalBatch acc merit` satisfies
`PaperLib.DirectSearch.IsListSelectionEval acc`. -/
theorem isListSelectionEval_evalBatch {X : Type*} (acc : X → X → Prop) (merit : X → EReal) :
    IsListSelectionEval acc (evalBatch acc merit) := fun x L ↦
  ⟨fun h ↦ ⟨((evalBatch_spec acc merit x L).1 h).1, ((evalBatch_spec acc merit x L).1 h).2.1⟩,
    (evalBatch_spec acc merit x L).2⟩

end Evaluators

/-! ### 3. MADS Step, Trajectories, Descent, Invariance, and Congruence -/

section Trajectories

/-- Single MADS iteration step `Ψ_{A, eval}(x, Δ, k)`. -/
noncomputable def madsStep {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ : MadsState X) : MadsState X :=
  let rS := eval σ.x (A.search σ.x σ.delta σ.iter)
  if rS.2 then ⟨rS.1, A.rExp * σ.delta, σ.iter + 1⟩
  else
    let rP := eval σ.x (A.poll σ.x σ.delta σ.iter)
    if rP.2 then ⟨rP.1, A.rExp * σ.delta, σ.iter + 1⟩
    else ⟨σ.x, σ.delta / A.rShr, σ.iter + 1⟩

/-- Definitional unfolding of `PaperLib.DirectSearch.madsStep`. -/
theorem madsStep_def {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ : MadsState X) :
    madsStep A eval σ =
      let rS := eval σ.x (A.search σ.x σ.delta σ.iter)
      if rS.2 then ⟨rS.1, A.rExp * σ.delta, σ.iter + 1⟩
      else
        let rP := eval σ.x (A.poll σ.x σ.delta σ.iter)
        if rP.2 then ⟨rP.1, A.rExp * σ.delta, σ.iter + 1⟩
        else ⟨σ.x, σ.delta / A.rShr, σ.iter + 1⟩ := by rfl

/-- Boolean indicator of whether `madsStep A eval σ` succeeds (in Search or Poll). -/
def madsStepSucceeded {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ : MadsState X) : Bool :=
  (eval σ.x (A.search σ.x σ.delta σ.iter)).2 || (eval σ.x (A.poll σ.x σ.delta σ.iter)).2

/-- Definitional unfolding of `PaperLib.DirectSearch.madsStepSucceeded`. -/
theorem madsStepSucceeded_def {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ : MadsState X) :
    madsStepSucceeded A eval σ =
      ((eval σ.x (A.search σ.x σ.delta σ.iter)).2 ||
        (eval σ.x (A.poll σ.x σ.delta σ.iter)).2) := by rfl

@[simp]
theorem madsStep_iter {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ : MadsState X) : (madsStep A eval σ).iter = σ.iter + 1 := by
  rw [madsStep_def]
  dsimp only
  split_ifs <;> rfl

/-- MADS trajectory `(x^k, Δ^k, k)` generated from initial state `σ₀` by iterating `madsStep`. -/
@[expose]
noncomputable def madsTrajectory {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) : ℕ → MadsState X
  | 0 => σ₀
  | k + 1 => madsStep A eval (madsTrajectory A eval σ₀ k)

@[simp]
theorem madsTrajectory_zero {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) : madsTrajectory A eval σ₀ 0 = σ₀ := by rfl

@[simp]
theorem madsTrajectory_succ {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) (k : ℕ) :
    madsTrajectory A eval σ₀ (k + 1) = madsStep A eval (madsTrajectory A eval σ₀ k) := by rfl

@[simp]
theorem madsTrajectory_iter {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) (k : ℕ) :
    (madsTrajectory A eval σ₀ k).iter = σ₀.iter + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [madsTrajectory_succ, madsStep_iter, ih, Nat.add_assoc]

/-- Number of successful steps among `{0, ..., k - 1}` along `madsTrajectory A eval σ₀`. -/
noncomputable def madsSuccessCount {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) : ℕ → ℕ
  | 0 => 0
  | k + 1 => madsSuccessCount A eval σ₀ k +
      if madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) then 1 else 0

@[simp]
theorem madsSuccessCount_zero {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) : madsSuccessCount A eval σ₀ 0 = 0 := by rfl

@[simp]
theorem madsSuccessCount_succ {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) (k : ℕ) :
    madsSuccessCount A eval σ₀ (k + 1) = madsSuccessCount A eval σ₀ k +
      if madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) then 1 else 0 := by rfl

/-- Number of unsuccessful steps among `{0, ..., k - 1}` along `madsTrajectory A eval σ₀`. -/
noncomputable def madsFailCount {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) : ℕ → ℕ
  | 0 => 0
  | k + 1 => madsFailCount A eval σ₀ k +
      if madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) then 0 else 1

@[simp]
theorem madsFailCount_zero {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) : madsFailCount A eval σ₀ 0 = 0 := by rfl

@[simp]
theorem madsFailCount_succ {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) (k : ℕ) :
    madsFailCount A eval σ₀ (k + 1) = madsFailCount A eval σ₀ k +
      if madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) then 0 else 1 := by rfl

/-- `madsSuccessCount` and `madsFailCount` partition the `k` steps `{0, ..., k - 1}`. -/
theorem madsSuccessCount_add_madsFailCount {X : Type*} (A : MadsScheme X)
    (eval : X → List X → X × Bool) (σ₀ : MadsState X) (k : ℕ) :
    madsSuccessCount A eval σ₀ k + madsFailCount A eval σ₀ k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [madsSuccessCount_succ, madsFailCount_succ]
    cases madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) <;> simp <;> omega

/-- Dynamic-history MADS step updating both `MadsState X` and history `H`. -/
noncomputable def dynamicMadsStep {X H : Type*} (D : DynamicMadsScheme X H)
    (eval : X → List X → X × Bool)
    (histUpdate : MadsState X → List X → List X → H → H)
    (st : MadsState X × H) : MadsState X × H :=
  let σ := st.1
  let h := st.2
  let S := D.searchDyn σ.x σ.delta σ.iter h
  let P := D.pollDyn σ.x σ.delta σ.iter h
  let rS := eval σ.x S
  let σ' :=
    if rS.2 then ⟨rS.1, D.rExp * σ.delta, σ.iter + 1⟩
    else
      let rP := eval σ.x P
      if rP.2 then ⟨rP.1, D.rExp * σ.delta, σ.iter + 1⟩
      else ⟨σ.x, σ.delta / D.rShr, σ.iter + 1⟩
  (σ', histUpdate σ S P h)

/-- Definitional unfolding of `PaperLib.DirectSearch.dynamicMadsStep`. -/
theorem dynamicMadsStep_def {X H : Type*} (D : DynamicMadsScheme X H)
    (eval : X → List X → X × Bool)
    (histUpdate : MadsState X → List X → List X → H → H)
    (st : MadsState X × H) :
    dynamicMadsStep D eval histUpdate st =
      let σ := st.1
      let h := st.2
      let S := D.searchDyn σ.x σ.delta σ.iter h
      let P := D.pollDyn σ.x σ.delta σ.iter h
      let rS := eval σ.x S
      let σ' :=
        if rS.2 then ⟨rS.1, D.rExp * σ.delta, σ.iter + 1⟩
        else
          let rP := eval σ.x P
          if rP.2 then ⟨rP.1, D.rExp * σ.delta, σ.iter + 1⟩
          else ⟨σ.x, σ.delta / D.rShr, σ.iter + 1⟩
      (σ', histUpdate σ S P h) := by rfl

/-- Dynamic-history MADS trajectory starting from `(σ₀, h₀)`. -/
noncomputable def dynamicMadsTrajectory {X H : Type*} (D : DynamicMadsScheme X H)
    (eval : X → List X → X × Bool)
    (histUpdate : MadsState X → List X → List X → H → H)
    (σ₀ : MadsState X) (h₀ : H) : ℕ → MadsState X × H
  | 0 => (σ₀, h₀)
  | k + 1 => dynamicMadsStep D eval histUpdate (dynamicMadsTrajectory D eval histUpdate σ₀ h₀ k)

@[simp]
theorem dynamicMadsTrajectory_zero {X H : Type*} (D : DynamicMadsScheme X H)
    (eval : X → List X → X × Bool)
    (histUpdate : MadsState X → List X → List X → H → H)
    (σ₀ : MadsState X) (h₀ : H) :
    dynamicMadsTrajectory D eval histUpdate σ₀ h₀ 0 = (σ₀, h₀) := by rfl

@[simp]
theorem dynamicMadsTrajectory_succ {X H : Type*} (D : DynamicMadsScheme X H)
    (eval : X → List X → X × Bool)
    (histUpdate : MadsState X → List X → List X → H → H)
    (σ₀ : MadsState X) (h₀ : H) (k : ℕ) :
    dynamicMadsTrajectory D eval histUpdate σ₀ h₀ (k + 1) =
      dynamicMadsStep D eval histUpdate (dynamicMadsTrajectory D eval histUpdate σ₀ h₀ k) := by rfl

/-- Under history independence `D.IsHistoryIndependent`, the state component of any
`dynamicMadsTrajectory` coincides with the static trajectory of `D.toMadsScheme h₀`. -/
theorem dynamicMadsTrajectory_fst_eq_of_isHistoryIndependent {X H : Type*}
    {D : DynamicMadsScheme X H} (hInd : D.IsHistoryIndependent)
    (eval : X → List X → X × Bool)
    (histUpdate : MadsState X → List X → List X → H → H)
    (σ₀ : MadsState X) (h₀ : H) (k : ℕ) :
    (dynamicMadsTrajectory D eval histUpdate σ₀ h₀ k).1 =
      madsTrajectory (D.toMadsScheme h₀) eval σ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dynamicMadsTrajectory_succ, madsTrajectory_succ, dynamicMadsStep_def, madsStep_def]
    dsimp only
    rw [ih]
    have hS := (hInd (madsTrajectory (D.toMadsScheme h₀) eval σ₀ k).x
      (madsTrajectory (D.toMadsScheme h₀) eval σ₀ k).delta
      (madsTrajectory (D.toMadsScheme h₀) eval σ₀ k).iter
      (dynamicMadsTrajectory D eval histUpdate σ₀ h₀ k).2 h₀).1
    have hP := (hInd (madsTrajectory (D.toMadsScheme h₀) eval σ₀ k).x
      (madsTrajectory (D.toMadsScheme h₀) eval σ₀ k).delta
      (madsTrajectory (D.toMadsScheme h₀) eval σ₀ k).iter
      (dynamicMadsTrajectory D eval histUpdate σ₀ h₀ k).2 h₀).2
    simp only [DynamicMadsScheme.toMadsScheme_search, DynamicMadsScheme.toMadsScheme_poll,
      DynamicMadsScheme.toMadsScheme_rExp, DynamicMadsScheme.toMadsScheme_rShr, hS, hP]

/-- First iteration index `k` at which a MADS trajectory produces a feasible point of `P`, or
`none` if the trajectory never visits `P.feasibleSet`. -/
noncomputable def firstFeasibleIndex {X : Type*} {m : ℕ} (P : ConstrainedProblem X m)
    (traj : ℕ → MadsState X) : Option ℕ := by
  classical exact if h : ∃ k : ℕ, P.IsFeasible (traj k).x then some (Nat.find h) else none

/-- Definitional unfolding of `PaperLib.DirectSearch.firstFeasibleIndex`. -/
theorem firstFeasibleIndex_def {X : Type*} {m : ℕ} (P : ConstrainedProblem X m)
    (traj : ℕ → MadsState X) :
    firstFeasibleIndex P traj = (by classical
      exact if h : ∃ k : ℕ, P.IsFeasible (traj k).x then some (Nat.find h) else none) := by rfl

/-- `firstFeasibleIndex P traj = none` iff no iterate of `traj` is feasible for `P`. -/
theorem firstFeasibleIndex_eq_none_iff {X : Type*} {m : ℕ} (P : ConstrainedProblem X m)
    (traj : ℕ → MadsState X) :
    firstFeasibleIndex P traj = none ↔ ∀ k : ℕ, ¬ P.IsFeasible (traj k).x := by
  classical
  rw [firstFeasibleIndex_def]
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]; exact h
  · simp only [true_iff]; exact fun k hk ↦ h ⟨k, hk⟩

/-- `firstFeasibleIndex P traj = some k` iff `k` is the smallest index with
`P.IsFeasible (traj k).x`. -/
theorem firstFeasibleIndex_eq_some_iff {X : Type*} {m : ℕ} (P : ConstrainedProblem X m)
    (traj : ℕ → MadsState X) (k : ℕ) :
    firstFeasibleIndex P traj = some k ↔
      P.IsFeasible (traj k).x ∧ ∀ j : ℕ, j < k → ¬ P.IsFeasible (traj j).x := by
  classical
  rw [firstFeasibleIndex_def]
  split_ifs with h
  · simp only [Option.some.injEq, Nat.find_eq_iff]
  · simp only [false_iff, not_and]; exact fun hk ↦ absurd ⟨k, hk⟩ h

/-- One-step characterization of `madsStep`: either step succeeds with strict acceptance
`acc σ.x (madsStep A eval σ).x` and `delta = A.rExp * σ.delta`, or step fails with
`(madsStep A eval σ).x = σ.x`, `delta = σ.delta / A.rShr`, and no trial point accepted. -/
theorem madsStep_spec {X : Type*} {acc : X → X → Prop} {eval : X → List X → X × Bool}
    (heval : IsListSelectionEval acc eval) (A : MadsScheme X) (σ : MadsState X) :
    (madsStepSucceeded A eval σ = true ∧
        ((madsStep A eval σ).x ∈ A.search σ.x σ.delta σ.iter ∨
          (madsStep A eval σ).x ∈ A.poll σ.x σ.delta σ.iter) ∧
        acc σ.x (madsStep A eval σ).x ∧
        (madsStep A eval σ).delta = A.rExp * σ.delta) ∨
      (madsStepSucceeded A eval σ = false ∧
        (madsStep A eval σ).x = σ.x ∧
        (madsStep A eval σ).delta = σ.delta / A.rShr ∧
        (∀ t ∈ A.search σ.x σ.delta σ.iter, ¬ acc σ.x t) ∧
        ∀ t ∈ A.poll σ.x σ.delta σ.iter, ¬ acc σ.x t) := by
  rw [madsStep_def, madsStepSucceeded_def]
  dsimp only
  cases hs : (eval σ.x (A.search σ.x σ.delta σ.iter)).2 with
  | true =>
    left
    have hs1 := (heval σ.x (A.search σ.x σ.delta σ.iter)).1 hs
    simp only [Bool.true_or, ↓reduceIte, true_and, and_true]
    exact ⟨.inl hs1.1, hs1.2⟩
  | false =>
    have hs2 := (heval σ.x (A.search σ.x σ.delta σ.iter)).2 hs
    cases hp : (eval σ.x (A.poll σ.x σ.delta σ.iter)).2 with
    | true =>
      left
      have hp1 := (heval σ.x (A.poll σ.x σ.delta σ.iter)).1 hp
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
      exact ⟨.inr hp1.1, hp1.2⟩
    | false =>
      right
      have hp2 := (heval σ.x (A.poll σ.x σ.delta σ.iter)).2 hp
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
      exact ⟨hs2.2, hp2.2⟩

/-- One-step antitone descent for any merit function `merit : X → EReal` with strict improvement
acceptance `fun x t ↦ merit t < merit x`. -/
theorem madsTrajectory_merit_step_le {X : Type*} (A : MadsScheme X) (merit : X → EReal)
    {eval : X → List X → X × Bool} (heval : IsListSelectionEval (fun x t ↦ merit t < merit x) eval)
    (σ₀ : MadsState X) (k : ℕ) :
    merit (madsTrajectory A eval σ₀ (k + 1)).x ≤ merit (madsTrajectory A eval σ₀ k).x := by
  rw [madsTrajectory_succ]
  rcases madsStep_spec heval A (madsTrajectory A eval σ₀ k) with
    ⟨_, _, hlt, _⟩ | ⟨_, hxeq, _, _⟩
  · exact hlt.le
  · rw [hxeq]

/-- Antitone descent along the whole trajectory for `fun x t ↦ merit t < merit x`. -/
theorem madsTrajectory_merit_antitone {X : Type*} (A : MadsScheme X) (merit : X → EReal)
    {eval : X → List X → X × Bool} (heval : IsListSelectionEval (fun x t ↦ merit t < merit x) eval)
    (σ₀ : MadsState X) :
    Antitone (fun k ↦ merit (madsTrajectory A eval σ₀ k).x) :=
  antitone_nat_of_succ_le (madsTrajectory_merit_step_le A merit heval σ₀)

/-- On any successful step under `merit t < merit x`, merit decreases strictly. -/
theorem madsTrajectory_merit_lt_of_succeeded {X : Type*} (A : MadsScheme X) (merit : X → EReal)
    {eval : X → List X → X × Bool} (heval : IsListSelectionEval (fun x t ↦ merit t < merit x) eval)
    (σ₀ : MadsState X) {k : ℕ}
    (hs : madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) = true) :
    merit (madsTrajectory A eval σ₀ (k + 1)).x < merit (madsTrajectory A eval σ₀ k).x := by
  rw [madsTrajectory_succ]
  rcases madsStep_spec heval A (madsTrajectory A eval σ₀ k) with
    ⟨_, _, hlt, _⟩ | ⟨hf, _⟩
  · exact hlt
  · rw [hs] at hf; cases hf

/-- Barrier invariance at successful steps: if `merit y = ⊤` outside `B`, every successful step
produces an iterate inside `B` with finite merit `< ⊤`. -/
theorem madsTrajectory_mem_of_succ {X : Type*} (A : MadsScheme X) (merit : X → EReal)
    {B : Set X} (hB : ∀ y ∉ B, merit y = ⊤) {eval : X → List X → X × Bool}
    (heval : IsListSelectionEval (fun x t ↦ merit t < merit x) eval) (σ₀ : MadsState X) {k : ℕ}
    (hs : madsStepSucceeded A eval (madsTrajectory A eval σ₀ k) = true) :
    (madsTrajectory A eval σ₀ (k + 1)).x ∈ B ∧
      merit (madsTrajectory A eval σ₀ (k + 1)).x < ⊤ := by
  have hlt := (madsTrajectory_merit_lt_of_succeeded A merit heval σ₀ hs).trans_le le_top
  refine ⟨?_, hlt⟩
  by_contra hnot
  rw [hB _ hnot] at hlt
  exact hlt.false

/-- Finite-merit persistence and `B`-invariance: if `merit (x^k) < ⊤`, then `x^n ∈ B` and
`merit (x^n) < ⊤` for all `n ≥ k`. -/
theorem madsTrajectory_mem_of_merit_lt_top {X : Type*} (A : MadsScheme X) (merit : X → EReal)
    {B : Set X} (hB : ∀ y ∉ B, merit y = ⊤) {eval : X → List X → X × Bool}
    (heval : IsListSelectionEval (fun x t ↦ merit t < merit x) eval) (σ₀ : MadsState X)
    {k n : ℕ} (hkn : k ≤ n) (hk : merit (madsTrajectory A eval σ₀ k).x < ⊤) :
    (madsTrajectory A eval σ₀ n).x ∈ B ∧ merit (madsTrajectory A eval σ₀ n).x < ⊤ := by
  have hn : merit (madsTrajectory A eval σ₀ n).x < ⊤ :=
    (madsTrajectory_merit_antitone A merit heval σ₀ hkn).trans_lt hk
  refine ⟨?_, hn⟩
  by_contra hnot
  rw [hB _ hnot] at hn
  exact hn.false

/-- Barrier invariance from initialization: if `σ₀.x ∈ B` and `merit = ⊤` off `B`, then every
iterate remains in `B` (even if `merit σ₀.x = ⊤`). -/
theorem madsTrajectory_mem_of_init {X : Type*} (A : MadsScheme X) (merit : X → EReal)
    {B : Set X} (hB : ∀ y ∉ B, merit y = ⊤) {eval : X → List X → X × Bool}
    (heval : IsListSelectionEval (fun x t ↦ merit t < merit x) eval) {σ₀ : MadsState X}
    (hx₀ : σ₀.x ∈ B) (k : ℕ) :
    (madsTrajectory A eval σ₀ k).x ∈ B := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    cases hs : madsStepSucceeded A eval (madsTrajectory A eval σ₀ k)
    · rw [madsTrajectory_succ]
      rcases madsStep_spec heval A (madsTrajectory A eval σ₀ k) with
        ⟨ht, _⟩ | ⟨_, hxeq, _⟩
      · rw [hs] at ht; cases ht
      · rwa [hxeq]
    · exact (madsTrajectory_mem_of_succ A merit hB heval σ₀ hs).1

/-- General trajectory congruence for opportunistic evaluation when `acc₁` and `acc₂` agree on
all trial points visited along the trajectory. -/
theorem madsTrajectory_congr_opp {X : Type*} (A : MadsScheme X) (acc₁ acc₂ : X → X → Prop)
    (σ₀ : MadsState X)
    (hagree : ∀ k : ℕ, let σ := madsTrajectory A (evalOpp acc₁) σ₀ k
      (∀ t ∈ A.search σ.x σ.delta σ.iter, acc₁ σ.x t ↔ acc₂ σ.x t) ∧
      (∀ t ∈ A.poll σ.x σ.delta σ.iter, acc₁ σ.x t ↔ acc₂ σ.x t))
    (k : ℕ) :
    madsTrajectory A (evalOpp acc₁) σ₀ k = madsTrajectory A (evalOpp acc₂) σ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [madsTrajectory_succ, madsTrajectory_succ, ← ih, madsStep_def, madsStep_def]
    obtain ⟨hS, hP⟩ := hagree k
    rw [evalOpp_congr hS, evalOpp_congr hP]

/-- General trajectory congruence for batch evaluation when acceptance predicates and merit
preorders agree on all trial points visited along the trajectory. -/
theorem madsTrajectory_congr_batch {X : Type*} (A : MadsScheme X)
    (acc₁ acc₂ : X → X → Prop) (merit₁ merit₂ : X → EReal) (σ₀ : MadsState X)
    (hagree : ∀ k : ℕ, let σ := madsTrajectory A (evalBatch acc₁ merit₁) σ₀ k
      ((∀ t ∈ A.search σ.x σ.delta σ.iter, acc₁ σ.x t ↔ acc₂ σ.x t) ∧
        (∀ u ∈ A.search σ.x σ.delta σ.iter, ∀ v ∈ A.search σ.x σ.delta σ.iter,
          acc₁ σ.x u → acc₁ σ.x v → (merit₁ v < merit₁ u ↔ merit₂ v < merit₂ u))) ∧
      ((∀ t ∈ A.poll σ.x σ.delta σ.iter, acc₁ σ.x t ↔ acc₂ σ.x t) ∧
        (∀ u ∈ A.poll σ.x σ.delta σ.iter, ∀ v ∈ A.poll σ.x σ.delta σ.iter,
          acc₁ σ.x u → acc₁ σ.x v → (merit₁ v < merit₁ u ↔ merit₂ v < merit₂ u))))
    (k : ℕ) :
    madsTrajectory A (evalBatch acc₁ merit₁) σ₀ k =
      madsTrajectory A (evalBatch acc₂ merit₂) σ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [madsTrajectory_succ, madsTrajectory_succ, ← ih, madsStep_def, madsStep_def]
    obtain ⟨⟨hSa, hSp⟩, ⟨hPa, hPp⟩⟩ := hagree k
    rw [evalBatch_congr hSa hSp, evalBatch_congr hPa hPp]

/-- Phase 1 acceptance equivalence: for `m ≥ 1`, EB acceptance `P.violation t < P.violation x`
matches Int partial-violation acceptance `t ∈ P.domain ∧ ∀ ℓ, s_{ℓ+1}(t) < P.violation x`. -/
theorem phaseOne_eb_acc_iff_int {X : Type*} {m : ℕ} (P : ConstrainedProblem X m)
    (hm : 0 < m) (x t : X) :
    P.violation t < P.violation x ↔
      t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x := by
  by_cases ht : t ∈ P.domain
  · simp only [ht, true_and]
    exact (P.forall_partialViolation_lt_iff hm ht (P.violation x)).symm
  · rw [P.violation_of_not_mem_domain ht]
    exact iff_of_false not_top_lt fun h ↦ ht h.1

/-- Phase 2 acceptance equivalence: whenever `P.IsFeasible x`, EB acceptance
`P.extremeBarrier t < P.extremeBarrier x` matches Int early-rejection acceptance
`t ∈ P.domain ∧ (∀ ℓ, P.con ℓ t ≤ 0) ∧ P.obj t < P.obj x`. -/
theorem phaseTwo_eb_acc_iff_int {X : Type*} {m : ℕ} (P : ConstrainedProblem X m)
    {x : X} (hx : P.IsFeasible x) (t : X) :
    P.extremeBarrier t < P.extremeBarrier x ↔
      t ∈ P.domain ∧ (∀ ℓ : Fin m, P.con ℓ t ≤ 0) ∧ P.obj t < P.obj x := by
  rw [P.extremeBarrier_lt_iff hx, P.isFeasible_iff, and_assoc]

/-- Phase 1 opportunistic EB = Int trajectory equivalence for `m ≥ 1`. -/
theorem madsTrajectory_phaseOne_eb_eq_int_opp {X : Type*} {m : ℕ}
    (P : ConstrainedProblem X m) (hm : 0 < m) (A : MadsScheme X) (σ₀ : MadsState X)
    (k : ℕ) :
    madsTrajectory A (evalOpp (fun x t ↦ P.violation t < P.violation x)) σ₀ k =
      madsTrajectory A (evalOpp (fun x t ↦
        t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x)) σ₀ k :=
  madsTrajectory_congr_opp A _ _ σ₀
    (fun _ ↦ ⟨fun t _ ↦ phaseOne_eb_acc_iff_int P hm _ t,
      fun t _ ↦ phaseOne_eb_acc_iff_int P hm _ t⟩) k

/-- Phase 1 batch EB = Int trajectory equivalence for `m ≥ 1`. -/
theorem madsTrajectory_phaseOne_eb_eq_int_batch {X : Type*} {m : ℕ}
    (P : ConstrainedProblem X m) (hm : 0 < m) (A : MadsScheme X) (σ₀ : MadsState X)
    (k : ℕ) :
    madsTrajectory A (evalBatch (fun x t ↦ P.violation t < P.violation x) P.violation) σ₀ k =
      madsTrajectory A (evalBatch (fun x t ↦
        t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x)
        P.violation) σ₀ k :=
  madsTrajectory_congr_batch A _ _ P.violation P.violation σ₀
    (fun _ ↦ ⟨⟨fun t _ ↦ phaseOne_eb_acc_iff_int P hm _ t, fun _ _ _ _ _ _ ↦ Iff.rfl⟩,
      ⟨fun t _ ↦ phaseOne_eb_acc_iff_int P hm _ t, fun _ _ _ _ _ _ ↦ Iff.rfl⟩⟩) k

/-- First-feasible stopping step coincides for opportunistic Phase 1 EB and Int (`m ≥ 1`). -/
theorem firstFeasibleIndex_phaseOne_eb_eq_int_opp {X : Type*} {m : ℕ}
    (P : ConstrainedProblem X m) (hm : 0 < m) (A : MadsScheme X) (σ₀ : MadsState X) :
    firstFeasibleIndex P
        (madsTrajectory A (evalOpp (fun x t ↦ P.violation t < P.violation x)) σ₀) =
      firstFeasibleIndex P
        (madsTrajectory A (evalOpp (fun x t ↦
          t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x)) σ₀) := by
  have heq :
      madsTrajectory A (evalOpp (fun x t ↦ P.violation t < P.violation x)) σ₀ =
        madsTrajectory A (evalOpp (fun x t ↦
          t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x)) σ₀ :=
    funext (madsTrajectory_phaseOne_eb_eq_int_opp P hm A σ₀)
  rw [heq]

/-- First-feasible stopping step coincides for batch Phase 1 EB and Int (`m ≥ 1`). -/
theorem firstFeasibleIndex_phaseOne_eb_eq_int_batch {X : Type*} {m : ℕ}
    (P : ConstrainedProblem X m) (hm : 0 < m) (A : MadsScheme X) (σ₀ : MadsState X) :
    firstFeasibleIndex P
        (madsTrajectory A (evalBatch (fun x t ↦ P.violation t < P.violation x) P.violation) σ₀) =
      firstFeasibleIndex P
        (madsTrajectory A (evalBatch (fun x t ↦
          t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x)
          P.violation) σ₀) := by
  have heq :
      madsTrajectory A (evalBatch (fun x t ↦ P.violation t < P.violation x) P.violation) σ₀ =
        madsTrajectory A (evalBatch (fun x t ↦
          t ∈ P.domain ∧ ∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) t < P.violation x)
          P.violation) σ₀ :=
    funext (madsTrajectory_phaseOne_eb_eq_int_batch P hm A σ₀)
  rw [heq]

/-- Phase 2 opportunistic EB = Int trajectory equivalence from any feasible
`σ₀.x ∈ P.feasibleSet`. -/
theorem madsTrajectory_phaseTwo_eb_eq_int_opp {X : Type*} {m : ℕ}
    (P : ConstrainedProblem X m) (A : MadsScheme X) {σ₀ : MadsState X}
    (hx₀ : P.IsFeasible σ₀.x) (k : ℕ) :
    madsTrajectory A
        (evalOpp (fun x t ↦ P.extremeBarrier t < P.extremeBarrier x)) σ₀ k =
      madsTrajectory A (evalOpp (fun x t ↦
        t ∈ P.domain ∧ (∀ ℓ : Fin m, P.con ℓ t ≤ 0) ∧ P.obj t < P.obj x)) σ₀ k := by
  refine madsTrajectory_congr_opp A _ _ σ₀ (fun j ↦ ?_) k
  have hxj : P.IsFeasible (madsTrajectory A
      (evalOpp (fun x t ↦ P.extremeBarrier t < P.extremeBarrier x)) σ₀ j).x :=
    (P.mem_feasibleSet_iff).mp <| madsTrajectory_mem_of_init A P.extremeBarrier
      (B := P.feasibleSet) (fun _ hy ↦ P.extremeBarrier_of_not_isFeasible (by simpa using hy))
      (isListSelectionEval_evalOpp _) ((P.mem_feasibleSet_iff).mpr hx₀) j
  exact ⟨fun t _ ↦ phaseTwo_eb_acc_iff_int P hxj t,
    fun t _ ↦ phaseTwo_eb_acc_iff_int P hxj t⟩

/-- Phase 2 batch EB = Int trajectory equivalence from any feasible `σ₀.x ∈ P.feasibleSet`. -/
theorem madsTrajectory_phaseTwo_eb_eq_int_batch {X : Type*} {m : ℕ}
    (P : ConstrainedProblem X m) (A : MadsScheme X) {σ₀ : MadsState X}
    (hx₀ : P.IsFeasible σ₀.x) (k : ℕ) :
    madsTrajectory A
        (evalBatch (fun x t ↦ P.extremeBarrier t < P.extremeBarrier x) P.extremeBarrier) σ₀ k =
      madsTrajectory A (evalBatch (fun x t ↦
        t ∈ P.domain ∧ (∀ ℓ : Fin m, P.con ℓ t ≤ 0) ∧ P.obj t < P.obj x) P.obj) σ₀ k := by
  refine madsTrajectory_congr_batch A _ _ P.extremeBarrier P.obj σ₀ (fun j ↦ ?_) k
  have hxj : P.IsFeasible (madsTrajectory A
      (evalBatch (fun x t ↦ P.extremeBarrier t < P.extremeBarrier x) P.extremeBarrier)
      σ₀ j).x :=
    (P.mem_feasibleSet_iff).mp <| madsTrajectory_mem_of_init A P.extremeBarrier
      (B := P.feasibleSet) (fun _ hy ↦ P.extremeBarrier_of_not_isFeasible (by simpa using hy))
      (isListSelectionEval_evalBatch _ _) ((P.mem_feasibleSet_iff).mpr hx₀) j
  have hpre : ∀ u v, P.extremeBarrier u < P.extremeBarrier
      (madsTrajectory A
        (evalBatch (fun x t ↦ P.extremeBarrier t < P.extremeBarrier x) P.extremeBarrier)
        σ₀ j).x →
      P.extremeBarrier v < P.extremeBarrier
      (madsTrajectory A
        (evalBatch (fun x t ↦ P.extremeBarrier t < P.extremeBarrier x) P.extremeBarrier)
        σ₀ j).x →
      (P.extremeBarrier v < P.extremeBarrier u ↔ P.obj v < P.obj u) := by
    intro u v hu hv
    have huF : P.IsFeasible u := ((P.extremeBarrier_lt_iff hxj).mp hu).1
    have hvF : P.IsFeasible v := ((P.extremeBarrier_lt_iff hxj).mp hv).1
    rw [P.extremeBarrier_of_isFeasible huF, P.extremeBarrier_of_isFeasible hvF]
  exact ⟨⟨fun t _ ↦ phaseTwo_eb_acc_iff_int P hxj t,
      fun u _ v _ hu hv ↦ hpre u v hu hv⟩,
    ⟨fun t _ ↦ phaseTwo_eb_acc_iff_int P hxj t,
      fun u _ v _ hu hv ↦ hpre u v hu hv⟩⟩

end Trajectories

/-! ### 4. Frame-Size Evolution and Termination Bounds -/

section FrameSizeBounds

private lemma madsStep_delta_of_succeeded {X : Type*} (A : MadsScheme X)
    (eval : X → List X → X × Bool) (σ : MadsState X) :
    (madsStepSucceeded A eval σ = true → (madsStep A eval σ).delta = A.rExp * σ.delta) ∧
      (madsStepSucceeded A eval σ = false → (madsStep A eval σ).delta = σ.delta / A.rShr) := by
  rw [madsStep_def, madsStepSucceeded_def]
  dsimp only
  cases hs : (eval σ.x (A.search σ.x σ.delta σ.iter)).2 <;>
    cases hp : (eval σ.x (A.poll σ.x σ.delta σ.iter)).2 <;> simp

/-- Exact frame-size formula `Δ^k = Δ^0 * rExp^(s_k) * (rShr⁻¹)^(u_k)`. -/
theorem madsTrajectory_delta_eq {X : Type*} (A : MadsScheme X) (eval : X → List X → X × Bool)
    (σ₀ : MadsState X) (k : ℕ) :
    (madsTrajectory A eval σ₀ k).delta =
      σ₀.delta * A.rExp ^ madsSuccessCount A eval σ₀ k *
        A.rShr⁻¹ ^ madsFailCount A eval σ₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [madsTrajectory_succ, madsSuccessCount_succ, madsFailCount_succ]
    have hstep := madsStep_delta_of_succeeded A eval (madsTrajectory A eval σ₀ k)
    cases hflag : madsStepSucceeded A eval (madsTrajectory A eval σ₀ k)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hstep.2 hflag, ih, pow_succ, div_eq_mul_inv]
      ring
    · simp only [↓reduceIte, add_zero]
      rw [hstep.1 hflag, ih, pow_succ]
      ring

/-- Positivity of `Δ^k` along any trajectory of an admissible scheme with `0 < σ₀.delta`. -/
theorem madsTrajectory_delta_pos {X : Type*} {A : MadsScheme X} (hA : A.IsAdmissible)
    (eval : X → List X → X × Bool) {σ₀ : MadsState X} (hΔ : 0 < σ₀.delta) (k : ℕ) :
    0 < (madsTrajectory A eval σ₀ k).delta := by
  rw [madsTrajectory_delta_eq]
  have h1 : 0 < A.rExp := lt_of_lt_of_le zero_lt_one hA.one_le_rExp
  have h2 : 0 < A.rShr⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hA.one_lt_rShr)
  positivity

/-- Two-sided bounds `Δ^0 * (rShr⁻¹)^k ≤ Δ^k ≤ Δ^0 * rExp^k` along an admissible scheme. -/
theorem madsTrajectory_delta_bounds {X : Type*} {A : MadsScheme X} (hA : A.IsAdmissible)
    (eval : X → List X → X × Bool) {σ₀ : MadsState X} (hΔ : 0 < σ₀.delta) (k : ℕ) :
    σ₀.delta * A.rShr⁻¹ ^ k ≤ (madsTrajectory A eval σ₀ k).delta ∧
      (madsTrajectory A eval σ₀ k).delta ≤ σ₀.delta * A.rExp ^ k := by
  rw [madsTrajectory_delta_eq]
  set s := madsSuccessCount A eval σ₀ k
  set u := madsFailCount A eval σ₀ k
  have hsum : s + u = k := madsSuccessCount_add_madsFailCount A eval σ₀ k
  have hrexp : 1 ≤ A.rExp ^ s := one_le_pow₀ hA.one_le_rExp
  have hrshr_pos : 0 < A.rShr⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hA.one_lt_rShr)
  have hrshr_le : A.rShr⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA.one_lt_rShr.le
  have hrshr_pow_le : A.rShr⁻¹ ^ u ≤ 1 := pow_le_one₀ hrshr_pos.le hrshr_le
  have hrshr_anti : A.rShr⁻¹ ^ k ≤ A.rShr⁻¹ ^ u :=
    pow_le_pow_of_le_one hrshr_pos.le hrshr_le (by omega)
  have hrexp_mono : A.rExp ^ s ≤ A.rExp ^ k := pow_le_pow_right₀ hA.one_le_rExp (by omega)
  refine ⟨?_, ?_⟩
  · calc
      σ₀.delta * A.rShr⁻¹ ^ k ≤ σ₀.delta * A.rShr⁻¹ ^ u :=
        mul_le_mul_of_nonneg_left hrshr_anti hΔ.le
      _ = σ₀.delta * 1 * A.rShr⁻¹ ^ u := by ring
      _ ≤ σ₀.delta * A.rExp ^ s * A.rShr⁻¹ ^ u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrexp hΔ.le) (pow_nonneg hrshr_pos.le u)
  · calc
      σ₀.delta * A.rExp ^ s * A.rShr⁻¹ ^ u ≤ σ₀.delta * A.rExp ^ s * 1 :=
        mul_le_mul_of_nonneg_left hrshr_pow_le
          (mul_nonneg hΔ.le (pow_nonneg (by linarith [hA.one_le_rExp]) s))
      _ = σ₀.delta * A.rExp ^ s := by ring
      _ ≤ σ₀.delta * A.rExp ^ k := mul_le_mul_of_nonneg_left hrexp_mono hΔ.le

/-- If every step from `K₀` onward fails, then `Δ^{K₀ + m} = Δ^{K₀} * (rShr⁻¹)^m` and
`Δ^{K₀ + m} < epsStop` once `m > Real.log (Δ^{K₀} / epsStop) / Real.log rShr`. -/
theorem madsTrajectory_delta_lt_epsStop_of_tail_fail {X : Type*} {A : MadsScheme X}
    (hA : A.IsAdmissible) (eval : X → List X → X × Bool) {σ₀ : MadsState X} (hΔ : 0 < σ₀.delta)
    {K₀ : ℕ}
    (hfail : ∀ j : ℕ, K₀ ≤ j → madsStepSucceeded A eval (madsTrajectory A eval σ₀ j) = false)
    (m : ℕ) :
    (madsTrajectory A eval σ₀ (K₀ + m)).delta =
        (madsTrajectory A eval σ₀ K₀).delta * A.rShr⁻¹ ^ m ∧
      (Real.log ((madsTrajectory A eval σ₀ K₀).delta / A.epsStop) / Real.log A.rShr < (m : ℝ) →
        (madsTrajectory A eval σ₀ (K₀ + m)).delta < A.epsStop) := by
  have hrec : ∀ n : ℕ, (madsTrajectory A eval σ₀ (K₀ + n)).delta =
      (madsTrajectory A eval σ₀ K₀).delta * A.rShr⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, madsTrajectory_succ]
      have hf := hfail (K₀ + n) (Nat.le_add_right K₀ n)
      rw [(madsStep_delta_of_succeeded A eval (madsTrajectory A eval σ₀ (K₀ + n))).2 hf, ih,
        pow_succ, div_eq_mul_inv, mul_assoc]
  refine ⟨hrec m, fun hm ↦ ?_⟩
  rw [hrec m]
  have hδK : 0 < (madsTrajectory A eval σ₀ K₀).delta := madsTrajectory_delta_pos hA eval hΔ K₀
  have hlog_pos : 0 < Real.log A.rShr := Real.log_pos hA.one_lt_rShr
  have hm' :
      Real.log ((madsTrajectory A eval σ₀ K₀).delta / A.epsStop) < (m : ℝ) * Real.log A.rShr :=
    (div_lt_iff₀ hlog_pos).mp hm
  rw [← Real.log_pow] at hm'
  have hrpow : 0 < A.rShr ^ m := pow_pos (lt_trans zero_lt_one hA.one_lt_rShr) m
  have hdiv : (madsTrajectory A eval σ₀ K₀).delta / A.epsStop < A.rShr ^ m :=
    (Real.log_lt_log_iff (div_pos hδK hA.epsStop_pos) hrpow).mp hm'
  have hmul : (madsTrajectory A eval σ₀ K₀).delta < A.rShr ^ m * A.epsStop :=
    (div_lt_iff₀ hA.epsStop_pos).mp hdiv
  calc
    (madsTrajectory A eval σ₀ K₀).delta * A.rShr⁻¹ ^ m
        = (madsTrajectory A eval σ₀ K₀).delta / A.rShr ^ m := by rw [inv_pow, div_eq_mul_inv]
    _ < A.epsStop := (div_lt_iff₀ hrpow).mpr (by linarith)

/-- If the trajectory has at most `S_max` successful steps up to step `k`, then `Δ^k < epsStop`
for every `k ≥ S_max` with `k > S_max + Real.log (Δ^0 * rExp^S_max / epsStop) / Real.log rShr`.
-/
theorem madsTrajectory_delta_lt_epsStop_of_bounded_success {X : Type*} {A : MadsScheme X}
    (hA : A.IsAdmissible) (eval : X → List X → X × Bool) {σ₀ : MadsState X} (hΔ : 0 < σ₀.delta)
    {S_max k : ℕ} (hS : madsSuccessCount A eval σ₀ k ≤ S_max) (hkS : S_max ≤ k)
    (hk : (S_max : ℝ) + Real.log (σ₀.delta * A.rExp ^ S_max / A.epsStop) / Real.log A.rShr <
      (k : ℝ)) :
    (madsTrajectory A eval σ₀ k).delta < A.epsStop := by
  rw [madsTrajectory_delta_eq]
  set s := madsSuccessCount A eval σ₀ k
  set u := madsFailCount A eval σ₀ k
  have hsum : s + u = k := madsSuccessCount_add_madsFailCount A eval σ₀ k
  have hu : k - S_max ≤ u := by omega
  have hrshr_pos : 0 < A.rShr⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hA.one_lt_rShr)
  have hrshr_le : A.rShr⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA.one_lt_rShr.le
  have hrexp_le : A.rExp ^ s ≤ A.rExp ^ S_max := pow_le_pow_right₀ hA.one_le_rExp hS
  have hrshr_le' : A.rShr⁻¹ ^ u ≤ A.rShr⁻¹ ^ (k - S_max) :=
    pow_le_pow_of_le_one hrshr_pos.le hrshr_le hu
  have hbound : σ₀.delta * A.rExp ^ s * A.rShr⁻¹ ^ u ≤
      σ₀.delta * A.rExp ^ S_max * A.rShr⁻¹ ^ (k - S_max) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hrexp_le hΔ.le) hrshr_le'
      (pow_nonneg hrshr_pos.le u)
      (mul_nonneg hΔ.le (pow_nonneg (by linarith [hA.one_le_rExp]) S_max))
  have hlog_pos : 0 < Real.log A.rShr := Real.log_pos hA.one_lt_rShr
  have hdiff_lt : Real.log (σ₀.delta * A.rExp ^ S_max / A.epsStop) / Real.log A.rShr <
      ((k - S_max : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkS]
    linarith
  have hm' : Real.log (σ₀.delta * A.rExp ^ S_max / A.epsStop) <
      ((k - S_max : ℕ) : ℝ) * Real.log A.rShr := (div_lt_iff₀ hlog_pos).mp hdiff_lt
  rw [← Real.log_pow] at hm'
  have hrpow : 0 < A.rShr ^ (k - S_max) := pow_pos (lt_trans zero_lt_one hA.one_lt_rShr) _
  have hnum_pos : 0 < σ₀.delta * A.rExp ^ S_max :=
    mul_pos hΔ (pow_pos (lt_of_lt_of_le zero_lt_one hA.one_le_rExp) _)
  have hdiv : σ₀.delta * A.rExp ^ S_max / A.epsStop < A.rShr ^ (k - S_max) :=
    (Real.log_lt_log_iff (div_pos hnum_pos hA.epsStop_pos) hrpow).mp hm'
  have hmul : σ₀.delta * A.rExp ^ S_max < A.rShr ^ (k - S_max) * A.epsStop :=
    (div_lt_iff₀ hA.epsStop_pos).mp hdiv
  have hlt : σ₀.delta * A.rExp ^ S_max * A.rShr⁻¹ ^ (k - S_max) < A.epsStop := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hrpow).mpr (by linarith)
  exact hbound.trans_lt hlt

/-- Lower bound on steps to stopping: if `0 < σ₀.delta` and
`(madsTrajectory A eval σ₀ k).delta < A.epsStop`, then
`Real.log (σ₀.delta / A.epsStop) / Real.log A.rShr < k`. -/
theorem madsTrajectory_lt_epsStop_imp_step_gt {X : Type*} {A : MadsScheme X}
    (hA : A.IsAdmissible) (eval : X → List X → X × Bool) {σ₀ : MadsState X}
    (hΔ : 0 < σ₀.delta) {k : ℕ} (hk : (madsTrajectory A eval σ₀ k).delta < A.epsStop) :
    Real.log (σ₀.delta / A.epsStop) / Real.log A.rShr < (k : ℝ) := by
  have hlow := (madsTrajectory_delta_bounds hA eval hΔ k).1.trans_lt hk
  have hrpow : 0 < A.rShr ^ k := pow_pos (lt_trans zero_lt_one hA.one_lt_rShr) k
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hrpow] at hlow
  have hdiv : σ₀.delta / A.epsStop < A.rShr ^ k := (div_lt_iff₀ hA.epsStop_pos).mpr (by linarith)
  have hlog : Real.log (σ₀.delta / A.epsStop) < Real.log (A.rShr ^ k) :=
    Real.log_lt_log (div_pos hΔ hA.epsStop_pos) hdiv
  rw [Real.log_pow] at hlog
  exact (div_lt_iff₀ (Real.log_pos hA.one_lt_rShr)).mpr hlog

end FrameSizeBounds

end PaperLib.DirectSearch
