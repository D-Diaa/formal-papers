module

public import PaperLib.Combinatorics.Optimization.BipartiteAssignment

import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive $O(K^3)$ Hungarian Algorithm for Integral Linear Assignment

This module implements and formally verifies the constructive $O(K^3)$ Hungarian (Kuhn–Munkres)
algorithm for both minimum-weight and maximum-weight $K \times K$ linear sum assignment over
$\mathbb{Z}$ (`Fin K → Fin K → ℤ`), with explicit elementary operation-count tracking and
polynomial magnitude bounds on the dual node potentials:

1. **Computable $O(K^3)$ Hungarian engine**:
   `BipartiteAssignment.HungarianResult`, `BipartiteAssignment.hungarianMinResult`,
   `BipartiteAssignment.hungarianMinPerm`, `BipartiteAssignment.hungarianMinSteps`, together with
   maximum-weight counterparts `BipartiteAssignment.hungarianMaxResult`,
   `BipartiteAssignment.hungarianMaxPerm`, and `BipartiteAssignment.hungarianMaxSteps` obtained via
   weight negation. The algorithm maintains a partial matching, dual node potentials `(u, v)`, and
   minimum slack arrays across $K$ augmenting-tree phases, incrementing `steps` at every elementary
   array scan, minimum search, potential update, slack relaxation, and path augmentation step.
2. **Exact optimality and dual certificates**:
   `BipartiteAssignment.hungarianMinResult_dual_le`,
   `BipartiteAssignment.hungarianMinResult_isDualPotentials`,
   `BipartiteAssignment.hungarianMinResult_tight`,
   `BipartiteAssignment.hungarianMinResult_duality_eq`,
   `BipartiteAssignment.hungarianMinPerm_isMinWeightMatching`,
   `BipartiteAssignment.hungarianMinPerm_optimal`, and their maximum-weight counterparts
   `BipartiteAssignment.hungarianMaxResult_dual_ge`,
   `BipartiteAssignment.hungarianMaxResult_tight`,
   `BipartiteAssignment.hungarianMaxResult_duality_eq`, and
   `BipartiteAssignment.hungarianMaxPerm_optimal`.
3. **Explicit $O(K^3)$ operation-count bounds**:
   `BipartiteAssignment.hungarianMinSteps_le` and `BipartiteAssignment.hungarianMaxSteps_le` prove
   that the exact operation count is bounded by `7 * K ^ 3` for every `K : ℕ` and weight matrix `W`
   (and is at least `K * K` via `BipartiteAssignment.sq_le_hungarianMinSteps`).
4. **Dual potential magnitude bounds**:
   When `∀ i j, |W i j| ≤ M`, every row potential satisfies `|u i| ≤ (2 * K + 1) * M` and every
   column potential satisfies `|v j| ≤ 2 * K * M` for both minimum-weight and maximum-weight runs
   (`BipartiteAssignment.hungarianMinResult_rowPot_abs_le`,
   `BipartiteAssignment.hungarianMinResult_colPot_abs_le`,
   `BipartiteAssignment.hungarianMaxResult_rowPot_abs_le`,
   `BipartiteAssignment.hungarianMaxResult_colPot_abs_le`).
5. **Concrete `Fin 3` witnesses**:
   `BipartiteAssignment.hungarianFin3Cost` provides a `3 × 3` integral matrix with negative entries
   and ties, certifying exact minimum weight `-6`, exact maximum weight `11`, and strict
   improvement over suboptimal permutations.

## Main declarations

- `BipartiteAssignment.HungarianResult`, `hungarianMinResult`, `hungarianMinPerm`,
  `hungarianMinSteps`, `hungarianMaxResult`, `hungarianMaxPerm`, `hungarianMaxSteps`
- `BipartiteAssignment.hungarianMinResult_dual_le`, `hungarianMinResult_isDualPotentials`,
  `hungarianMinResult_tight`, `hungarianMinResult_duality_eq`,
  `hungarianMinPerm_isMinWeightMatching`, `hungarianMinPerm_optimal`
- `BipartiteAssignment.hungarianMaxResult_dual_ge`, `hungarianMaxResult_tight`,
  `hungarianMaxResult_duality_eq`, `hungarianMaxPerm_optimal`
- `BipartiteAssignment.hungarianMinSteps_le`, `hungarianMaxSteps_le`, `sq_le_hungarianMinSteps`
- `BipartiteAssignment.hungarianMinResult_rowPot_abs_le`, `hungarianMinResult_colPot_abs_le`,
  `hungarianMaxResult_rowPot_abs_le`, `hungarianMaxResult_colPot_abs_le`
- `BipartiteAssignment.hungarianFin3Cost`, `hungarianMinPerm_fin3Cost_weight`,
  `hungarianMaxPerm_fin3Cost_weight`, `hungarianMinPerm_fin3Cost_strict_beats_swap`,
  `hungarianMaxPerm_fin3Cost_strict_beats_refl`
-/

public section

namespace BipartiteAssignment

/-! ### Output structure -/

/-- Output of the constructive Hungarian algorithm on a `K × K` integer weight matrix:
an optimal assignment permutation, certifying dual row and column potentials, and the exact
count of elementary arithmetic, comparison, and update operations executed. -/
structure HungarianResult (K : ℕ) where
  /-- Optimal assignment permutation on `Fin K`. -/
  perm : Equiv.Perm (Fin K)
  /-- Dual row potentials certifying optimality. -/
  rowPot : Fin K → ℤ
  /-- Dual column potentials certifying optimality. -/
  colPot : Fin K → ℤ
  /-- Count of elementary operations executed by the algorithm. -/
  steps : ℕ

/-! ### Internal state representations and array primitives -/

private structure OuterState (K : ℕ) where
  rowPot : Fin K → ℤ
  colPot : Fin K → ℤ
  rowMatch : Fin K → Option (Fin K)
  colMatch : Fin K → Option (Fin K)
  steps : ℕ

private structure PhaseState (K : ℕ) where
  u : Fin K → ℤ
  v : Fin K → ℤ
  inS : Fin K → Bool
  inT : Fin K → Bool
  slack : Fin K → ℤ × Fin K
  rank : Fin K → ℕ
  steps : ℕ

private def mapFinAux {K : ℕ} {α : Type*} (f : Fin K → α → α) :
    (m : ℕ) → m ≤ K → (Fin K → α) → ℕ → (Fin K → α) × ℕ
  | 0, _, a, steps => (a, steps)
  | m + 1, hm, a, steps =>
      let idx : Fin K := ⟨m, hm⟩
      mapFinAux f m (Nat.le_of_succ_le hm) (Function.update a idx (f idx (a idx))) (steps + 1)

private lemma mapFinAux_fst {K : ℕ} {α : Type*} (f : Fin K → α → α) :
    ∀ (m : ℕ) (hm : m ≤ K) (a : Fin K → α) (steps : ℕ) (i : Fin K),
      (mapFinAux f m hm a steps).fst i = if i.val < m then f i (a i) else a i
  | 0, _, _, _, _ => by simp [mapFinAux]
  | m + 1, hm, a, steps, i => by
      simp only [mapFinAux, mapFinAux_fst f m (Nat.le_of_succ_le hm)]
      by_cases hi : i = ⟨m, hm⟩
      · subst hi; simp
      · update_simp
        have : i.val ≠ m := by fin_index
        simp [show i.val < m + 1 ↔ i.val < m by omega]

private lemma mapFinAux_snd {K : ℕ} {α : Type*} (f : Fin K → α → α) :
    ∀ (m : ℕ) (hm : m ≤ K) (a : Fin K → α) (steps : ℕ),
      (mapFinAux f m hm a steps).2 = steps + m
  | 0, _, _, steps => by simp [mapFinAux]
  | m + 1, hm, a, steps => by
      simp only [mapFinAux]; rw [mapFinAux_snd f m (Nat.le_of_succ_le hm)]; omega

private lemma mapFinAux_full_fst {K : ℕ} {α : Type*} (f : Fin K → α → α)
    (a : Fin K → α) (steps : ℕ) (i : Fin K) :
    (mapFinAux f K le_rfl a steps).1 i = f i (a i) := by
  rw [mapFinAux_fst]; simp [i.2]

private def finMinStep {K : ℕ} (f : Fin K → ℤ) :
    (m : ℕ) → m ≤ K → ℤ → ℕ → ℤ × ℕ
  | 0, _, acc, steps => (acc, steps)
  | m + 1, hm, acc, steps =>
      finMinStep f m (Nat.le_of_succ_le hm) (min acc (f ⟨m, hm⟩)) (steps + 1)

private lemma finMinStep_spec {K : ℕ} (f : Fin K → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ K) (acc : ℤ) (steps : ℕ),
      let r := finMinStep f m hm acc steps
      r.2 = steps + m ∧ r.1 ≤ acc ∧ (∀ j : Fin K, j.1 < m → r.1 ≤ f j) ∧
      (r.1 = acc ∨ ∃ j : Fin K, j.1 < m ∧ r.1 = f j) ∧
      (∀ s', r.1 = (finMinStep f m hm acc s').1)
  | 0, _, _, _ => ⟨by simp [finMinStep], le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      Or.inl rfl, fun _ ↦ rfl⟩
  | m + 1, hm, acc, steps => by
      obtain ⟨hsnd, hle_acc, hle_lt, hmem, hindep⟩ :=
        finMinStep_spec f m (Nat.le_of_succ_le hm) (min acc (f ⟨m, hm⟩)) (steps + 1)
      refine ⟨by simp only [finMinStep]; omega, le_trans hle_acc (min_le_left _ _),
        fun j hj ↦ ?_, ?_, fun s' ↦ hindep (s' + 1)⟩
      · by_cases hlt : j.val < m
        · exact hle_lt j hlt
        · rw [show j = ⟨m, hm⟩ by fin_index]; exact le_trans hle_acc (min_le_right _ _)
      · rcases hmem with h | ⟨j, hj, heq⟩
        · rcases min_choice acc (f ⟨m, hm⟩) with hmin | hmin
          · exact Or.inl (h.trans hmin)
          · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, h.trans hmin⟩
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, heq⟩

private def rowMin {K : ℕ} (W : Fin K → Fin K → ℤ) (i : Fin K) : ℤ :=
  (finMinStep (W i) K le_rfl (W i ⟨0, Nat.zero_lt_of_lt i.2⟩) 0).1

private lemma rowMin_le {K : ℕ} (W : Fin K → Fin K → ℤ) (i j : Fin K) : rowMin W i ≤ W i j :=
  (finMinStep_spec (W i) K le_rfl _ 0).2.2.1 j j.2

private lemma exists_rowMin_eq {K : ℕ} (W : Fin K → Fin K → ℤ) (i : Fin K) :
    ∃ j : Fin K, rowMin W i = W i j := by
  rcases (finMinStep_spec (W i) K le_rfl (W i ⟨0, Nat.zero_lt_of_lt i.2⟩) 0).2.2.2.1 with
    h | ⟨j, _, hj⟩
  · exact ⟨⟨0, Nat.zero_lt_of_lt i.2⟩, h⟩
  · exact ⟨j, hj⟩

private def initRowPotAux {K : ℕ} (W : Fin K → Fin K → ℤ) :
    (m : ℕ) → m ≤ K → (Fin K → ℤ) → ℕ → (Fin K → ℤ) × ℕ
  | 0, _, u, steps => (u, steps)
  | m + 1, hm, u, steps =>
      let i : Fin K := ⟨m, hm⟩
      let j0 : Fin K := ⟨0, Nat.zero_lt_of_lt i.2⟩
      let (val, steps') := finMinStep (W i) K le_rfl (W i j0) steps
      initRowPotAux W m (Nat.le_of_succ_le hm) (Function.update u i val) steps'

private lemma initRowPotAux_fst {K : ℕ} (W : Fin K → Fin K → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ K) (u : Fin K → ℤ) (steps : ℕ) (i : Fin K),
      (initRowPotAux W m hm u steps).fst i = if i.val < m then rowMin W i else u i
  | 0, _, _, _, _ => by simp [initRowPotAux]
  | m + 1, hm, u, steps, i => by
      simp only [initRowPotAux, initRowPotAux_fst W m (Nat.le_of_succ_le hm)]
      by_cases hi : i = ⟨m, hm⟩
      · subst hi
        simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, rowMin]
        update_simp
        exact (finMinStep_spec (W ⟨m, hm⟩) K le_rfl _ steps).right.right.right.right 0
      · update_simp
        have : i.val ≠ m := by fin_index
        simp [show i.val < m + 1 ↔ i.val < m by omega]

private lemma initRowPotAux_snd {K : ℕ} (W : Fin K → Fin K → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ K) (u : Fin K → ℤ) (steps : ℕ),
      (initRowPotAux W m hm u steps).2 = steps + m * K
  | 0, _, _, steps => by simp [initRowPotAux]
  | m + 1, hm, u, steps => by
      simp only [initRowPotAux]
      rw [initRowPotAux_snd W m (Nat.le_of_succ_le hm),
        (finMinStep_spec (W ⟨m, hm⟩) K le_rfl _ steps).1]; ring

private def initOuter (K : ℕ) (W : Fin K → Fin K → ℤ) : OuterState K :=
  let (u, steps) := initRowPotAux W K le_rfl (fun _ ↦ 0) 0
  ⟨u, fun _ ↦ 0, fun _ ↦ none, fun _ ↦ none, steps⟩

private def findMinSlackStep {K : ℕ} (inT : Fin K → Bool) (slack : Fin K → ℤ × Fin K)
    (j : Fin K) (best : Option (Fin K × ℤ)) : Option (Fin K × ℤ) :=
  if inT j then best
  else match best with
    | none => some (j, (slack j).1)
    | some (jb, db) => if (slack j).1 < db then some (j, (slack j).1) else some (jb, db)

private def findMinSlackAux {K : ℕ} (inT : Fin K → Bool) (slack : Fin K → ℤ × Fin K) :
    (m : ℕ) → m ≤ K → Option (Fin K × ℤ) → ℕ → Option (Fin K × ℤ) × ℕ
  | 0, _, best, steps => (best, steps)
  | m + 1, hm, best, steps =>
      findMinSlackAux inT slack m (Nat.le_of_succ_le hm)
        (findMinSlackStep inT slack ⟨m, hm⟩ best) (steps + 1)

private lemma findMinSlackAux_spec {K : ℕ} (inT : Fin K → Bool) (slack : Fin K → ℤ × Fin K) :
    ∀ (m : ℕ) (hm : m ≤ K) (best : Option (Fin K × ℤ)) (steps : ℕ),
      (∀ jb db, best = some (jb, db) → inT jb = false ∧ db = (slack jb).1) →
      let r := findMinSlackAux inT slack m hm best steps
      r.2 = steps + m ∧
      (∀ jb db, r.1 = some (jb, db) → inT jb = false ∧ db = (slack jb).1) ∧
      (∀ jb db, best = some (jb, db) → ∃ jb' db', r.1 = some (jb', db') ∧ db' ≤ db) ∧
      (∀ j : Fin K, j.1 < m → inT j = false →
        ∃ jb' db', r.1 = some (jb', db') ∧ db' ≤ (slack j).1)
  | 0, _, _, _, hbest =>
      ⟨by simp [findMinSlackAux], hbest, fun jb db h ↦ ⟨jb, db, h, le_rfl⟩,
        fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, hm, best, steps, hbest => by
      let j : Fin K := ⟨m, hm⟩
      let best' := findMinSlackStep inT slack j best
      have hbest' : ∀ jb db, best' = some (jb, db) → inT jb = false ∧ db = (slack jb).fst := by
        intro jb db h; dsimp only [best', findMinSlackStep] at h
        split_ifs at h with hT
        · exact hbest jb db h
        · cases hbest0 : best with
          | none =>
              rw [hbest0] at h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              exact ⟨Bool.eq_false_iff.mpr hT, rfl⟩
          | some p =>
              rcases p with ⟨j0, d0⟩
              rw [hbest0] at h; dsimp only at h
              split_ifs at h <;> rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              · exact ⟨Bool.eq_false_iff.mpr hT, rfl⟩
              · exact hbest j0 d0 hbest0
      obtain ⟨hsnd, hvalid, hle_best, hle_lt⟩ :=
        findMinSlackAux_spec inT slack m (Nat.le_of_succ_le hm) best' (steps + 1) hbest'
      dsimp only [findMinSlackAux]
      refine ⟨by dsimp only [best', j] at hsnd; omega, hvalid, fun jb db hb ↦ ?_, fun k hk hTk ↦ ?_⟩
      · cases hT : inT j
        · have hb' : ∃ j1 d1, best' = some (j1, d1) ∧ d1 ≤ db := by
            dsimp only [best', findMinSlackStep]
            rw [hT, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs with hlt
            · exact ⟨j, (slack j).fst, rfl, le_of_lt hlt⟩
            · exact ⟨jb, db, rfl, le_rfl⟩
          obtain ⟨j1, d1, h1, hle1⟩ := hb'
          obtain ⟨jb', db', hres, hle2⟩ := hle_best j1 d1 h1
          exact ⟨jb', db', hres, le_trans hle2 hle1⟩
        · exact hle_best jb db (by dsimp only [best', findMinSlackStep]; rw [hT, hb]; rfl)
      · by_cases hlt : k.val < m
        · exact hle_lt k hlt hTk
        · have hkj : k = j := by fin_index [j]
          have hb' : ∃ j1 d1, best' = some (j1, d1) ∧ d1 ≤ (slack k).fst := by
            rw [hkj] at hTk ⊢
            dsimp only [best', findMinSlackStep]
            rw [hTk]; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases best with _ | ⟨j0, d0⟩
            · exact ⟨j, (slack j).fst, rfl, le_rfl⟩
            · dsimp only; split_ifs with hcmp
              · exact ⟨j, (slack j).fst, rfl, le_rfl⟩
              · exact ⟨j0, d0, rfl, le_of_not_gt hcmp⟩
          obtain ⟨j1, d1, h1, hle1⟩ := hb'
          obtain ⟨jb', db', hres, hle2⟩ := hle_best j1 d1 h1
          exact ⟨jb', db', hres, le_trans hle2 hle1⟩

/-! ### Path augmentation and phase execution -/

private def augment {K : ℕ} (parent : Fin K → Fin K)
    (rowMatch colMatch : Fin K → Option (Fin K)) :
    (fuel : ℕ) → Fin K → ℕ → (Fin K → Option (Fin K)) × (Fin K → Option (Fin K)) × ℕ
  | 0, _, steps => (rowMatch, colMatch, steps)
  | fuel + 1, j, steps =>
      let i := parent j
      let prevCol := rowMatch i
      let rowMatch' := Function.update rowMatch i (some j)
      let colMatch' := Function.update colMatch j (some i)
      match prevCol with
      | none => (rowMatch', colMatch', steps + 1)
      | some jPrev =>
          let colMatch'' := Function.update colMatch' jPrev none
          augment parent rowMatch' colMatch'' fuel jPrev (steps + 1)

private lemma augment_steps_bounds {K : ℕ} (parent : Fin K → Fin K) :
    ∀ (fuel : ℕ) (rm cm : Fin K → Option (Fin K)) (j : Fin K) (steps : ℕ),
      steps ≤ (augment parent rm cm fuel j steps).2.2 ∧
      (augment parent rm cm fuel j steps).2.2 ≤ steps + fuel
  | 0, _, _, _, _ => ⟨le_rfl, le_rfl⟩
  | fuel + 1, rm, cm, j, steps => by
      simp only [augment]
      cases h : rm (parent j) with
      | none => simp only; omega
      | some jPrev =>
          simp only
          have ih := augment_steps_bounds parent fuel (Function.update rm (parent j) (some j))
            (Function.update (Function.update cm j (some (parent j))) jPrev none) jPrev (steps + 1)
          omega

private def phaseLoop {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K)
    (rowMatch colMatch : Fin K → Option (Fin K)) :
    (fuel : ℕ) → PhaseState K → OuterState K
  | 0, ps => ⟨ps.u, ps.v, rowMatch, colMatch, ps.steps⟩
  | fuel + 1, ps =>
      let (found, steps1) := findMinSlackAux ps.inT ps.slack K le_rfl none ps.steps
      match found with
      | none => ⟨ps.u, ps.v, rowMatch, colMatch, steps1⟩
      | some (jStar, δ) =>
          let (u', steps2) := mapFinAux (fun i val ↦ if ps.inS i then val + δ else val)
            K le_rfl ps.u steps1
          let (v', steps3) := mapFinAux (fun j val ↦ if ps.inT j then val - δ else val)
            K le_rfl ps.v steps2
          let (sl', steps4) := mapFinAux (fun j p ↦ if ps.inT j then p else (p.1 - δ, p.2))
            K le_rfl ps.slack steps3
          match colMatch jStar with
          | none =>
              let (rm', cm', steps5) :=
                augment (fun j ↦ (ps.slack j).2) rowMatch colMatch K jStar steps4
              ⟨u', v', rm', cm', steps5⟩
          | some iStar =>
              let inT' := Function.update ps.inT jStar true
              let inS' := Function.update ps.inS iStar true
              let rank' := Function.update ps.rank iStar (ps.rank (ps.slack jStar).2 + 1)
              let (sl'', steps5) := mapFinAux
                (fun j p ↦
                  if inT' j then p
                  else
                    let s := W iStar j - u' iStar - v' j
                    if s < p.1 then (s, iStar) else p)
                K le_rfl sl' steps4
              phaseLoop W r rowMatch colMatch fuel
                ⟨u', v', inS', inT', sl'', rank', steps5⟩

private def runPhase {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K) (st : OuterState K) :
    OuterState K :=
  let (sl0, steps0) :=
    mapFinAux (fun j _ ↦ (W r j - st.rowPot r - st.colPot j, r)) K le_rfl (fun _ ↦ (0, r)) st.steps
  phaseLoop W r st.rowMatch st.colMatch K
    ⟨st.rowPot, st.colPot, fun i ↦ decide (i = r), fun _ ↦ false, sl0, fun _ ↦ 0, steps0⟩

private def runPhasesAux {K : ℕ} (W : Fin K → Fin K → ℤ) :
    (m : ℕ) → m ≤ K → OuterState K → OuterState K
  | 0, _, st => st
  | m + 1, hm, st =>
      let st' := runPhasesAux W m (Nat.le_of_succ_le hm) st
      runPhase W ⟨m, hm⟩ st'

private def hungarianRun (K : ℕ) (W : Fin K → Fin K → ℤ) : OuterState K :=
  runPhasesAux W K le_rfl (initOuter K W)

/-! ### Step-count bounds -/

private lemma phaseLoop_steps_bounds {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K)
    (rm cm : Fin K → Option (Fin K)) :
    ∀ (fuel : ℕ) (ps : PhaseState K),
      ps.steps ≤ (phaseLoop W r rm cm fuel ps).steps ∧
      (phaseLoop W r rm cm fuel ps).steps ≤ ps.steps + 5 * K * fuel
  | 0, _ => by simp [phaseLoop]
  | fuel + 1, ps => by
      simp only [phaseLoop]
      have h1 : (findMinSlackAux ps.inT ps.slack K le_rfl none ps.steps).2 = ps.steps + K :=
        (findMinSlackAux_spec _ _ K le_rfl _ _ (fun _ _ h ↦ by simp at h)).1
      cases (findMinSlackAux ps.inT ps.slack K le_rfl none ps.steps).1 with
      | none => simp only; constructor <;> nlinarith
      | some p =>
          rcases p with ⟨jStar, δ⟩
          simp only
          let s1 := (findMinSlackAux ps.inT ps.slack K le_rfl none ps.steps).2
          let uRes := mapFinAux (fun i v ↦ if ps.inS i = true then v + δ else v) K le_rfl ps.u s1
          let vRes := mapFinAux (fun j v ↦ if ps.inT j = true then v - δ else v)
            K le_rfl ps.v uRes.2
          let slRes := mapFinAux (fun j p ↦ if ps.inT j = true then p else (p.1 - δ, p.2))
            K le_rfl ps.slack vRes.2
          have h4 : slRes.2 = ps.steps + 4 * K := by
            dsimp only [slRes, vRes, uRes, s1]
            rw [mapFinAux_snd, mapFinAux_snd, mapFinAux_snd, h1]; omega
          cases cm jStar with
          | none =>
              simp only
              have h5 := augment_steps_bounds (fun j ↦ (ps.slack j).2) K rm cm jStar slRes.2
              constructor <;> nlinarith
          | some iStar =>
              simp only
              let sl2Res := mapFinAux (fun j p ↦ if Function.update ps.inT jStar true j = true
                then p else let s := W iStar j - uRes.1 iStar - vRes.1 j
                  if s < p.1 then (s, iStar) else p) K le_rfl slRes.1 slRes.2
              have h5 : sl2Res.2 = ps.steps + 5 * K := by
                dsimp only [sl2Res]; rw [mapFinAux_snd, h4]; omega
              have ih := phaseLoop_steps_bounds W r rm cm fuel
                ⟨uRes.1, vRes.1, Function.update ps.inS iStar true,
                  Function.update ps.inT jStar true, sl2Res.1,
                  Function.update ps.rank iStar (ps.rank (ps.slack jStar).2 + 1), sl2Res.2⟩
              constructor <;> nlinarith

private lemma runPhase_steps_bounds {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K)
    (st : OuterState K) :
    st.steps ≤ (runPhase W r st).steps ∧
    (runPhase W r st).steps ≤ st.steps + (K + 5 * K * K) := by
  dsimp only [runPhase]
  set p := mapFinAux (fun j _ ↦ (W r j - st.rowPot r - st.colPot j, r))
    K le_rfl (fun _ ↦ (0, r)) st.steps
  have hp : p.2 = st.steps + K := mapFinAux_snd _ K le_rfl _ st.steps
  have h := phaseLoop_steps_bounds W r st.rowMatch st.colMatch K
    ⟨st.rowPot, st.colPot, fun i ↦ decide (i = r), fun _ ↦ false, p.1, fun _ ↦ 0, p.2⟩
  dsimp only at h; omega

private lemma runPhasesAux_steps_bounds {K : ℕ} (W : Fin K → Fin K → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ K) (st : OuterState K),
      st.steps ≤ (runPhasesAux W m hm st).steps ∧
      (runPhasesAux W m hm st).steps ≤ st.steps + m * (K + 5 * K * K)
  | 0, _, _ => by simp [runPhasesAux]
  | m + 1, hm, st => by
      simp only [runPhasesAux]
      have h1 := runPhase_steps_bounds W ⟨m, hm⟩ (runPhasesAux W m (Nat.le_of_succ_le hm) st)
      have h2 := runPhasesAux_steps_bounds W m (Nat.le_of_succ_le hm) st
      constructor <;> nlinarith

/-! ### Partial-matching cardinality lemmas -/

private lemma card_filter_lt_eq {K m : ℕ} (hm : m ≤ K) :
    (Finset.univ.filter (fun i : Fin K ↦ i.1 < m)).card = m := by
  have h : (Finset.univ.filter (fun i : Fin K ↦ i.1 < m)).card = Fintype.card (Fin m) := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun x _ ↦ ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
  simpa using h

private lemma card_matchedCols_eq {K m : ℕ} (hm : m ≤ K)
    {rm cm : Fin K → Option (Fin K)}
    (hbij : ∀ i j, rm i = some j ↔ cm j = some i)
    (hrows : ∀ i : Fin K, (rm i).isSome ↔ i.1 < m) :
    (Finset.univ.filter (fun j : Fin K ↦ (cm j).isSome)).card = m := by
  rw [← card_filter_lt_eq hm]
  symm
  refine Finset.card_bij
    (fun i hi ↦ (rm i).get ((hrows i).mpr (Finset.mem_filter.mp hi).2))
    (fun i hi ↦ ?_) (fun a ha b hb h ↦ ?_) (fun j hj ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hrm : rm i = some ((rm i).get ((hrows i).mpr (Finset.mem_filter.mp hi).2)) :=
      (Option.some_get _).symm
    rw [(hbij i _).mp hrm]
    rfl
  · have hca := (hbij a _).mp (Option.some_get ((hrows a).mpr (Finset.mem_filter.mp ha).2)).symm
    have hcb := (hbij b _).mp (Option.some_get ((hrows b).mpr (Finset.mem_filter.mp hb).2)).symm
    rw [h] at hca
    exact Option.some.inj (hca.symm.trans hcb)
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
    have hrmi : rm i = some j := (hbij i j).mpr hi
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrows i).mp (by simp [hrmi])⟩, ?_⟩
    simp [hrmi]

private lemma exists_colMatch_none_of_lt {K m : ℕ} (hm : m < K)
    {rm cm : Fin K → Option (Fin K)}
    (hbij : ∀ i j, rm i = some j ↔ cm j = some i)
    (hrows : ∀ i : Fin K, (rm i).isSome ↔ i.val < m) :
    ∃ j : Fin K, cm j = none := by
  have hcard := card_matchedCols_eq (Nat.le_of_lt hm) hbij hrows
  have ⟨j, hj⟩ : ∃ j : Fin K, j ∉ Finset.univ.filter (fun j : Fin K ↦ (cm j).isSome) := by
    finset_card
  exact ⟨j, by simpa [Option.isSome_iff_ne_none] using hj⟩

private lemma colMatch_isSome_of_eq {K : ℕ}
    {rm cm : Fin K → Option (Fin K)}
    (hbij : ∀ i j, rm i = some j ↔ cm j = some i)
    (hrows : ∀ i : Fin K, (rm i).isSome ↔ i.val < K) (j : Fin K) :
    (cm j).isSome := by
  have hcard := card_matchedCols_eq le_rfl hbij hrows
  have hj : j ∈ Finset.univ.filter (fun j : Fin K ↦ (cm j).isSome = true) := by finset_card
  exact (Finset.mem_filter.mp hj).right

private lemma card_filter_update_true {K : ℕ} {f : Fin K → Bool} {jStar : Fin K}
    (hf : f jStar = false) :
    (Finset.univ.filter (fun j : Fin K ↦ Function.update f jStar true j = true)).card =
      (Finset.univ.filter (fun j : Fin K ↦ f j = true)).card + 1 := by
  have heq : Finset.univ.filter (fun j : Fin K ↦ Function.update f jStar true j = true) =
      insert jStar (Finset.univ.filter (fun j : Fin K ↦ f j = true)) := by
    ext j; by_cases hj : j = jStar <;> simp [hj]
  have hnot : jStar ∉ Finset.univ.filter (fun j : Fin K ↦ f j = true) := by simp [hf]
  finset_card [heq]

private lemma card_filter_inT_le {K m : ℕ} (hm : m ≤ K) {rm cm : Fin K → Option (Fin K)}
    {inT : Fin K → Bool} (hbij : ∀ i j, rm i = some j ↔ cm j = some i)
    (hrows : ∀ i : Fin K, (rm i).isSome ↔ i.val < m)
    (hinT : ∀ j, inT j = true → (cm j).isSome) :
    (Finset.univ.filter (fun j : Fin K ↦ inT j = true)).card ≤ m := by
  have hsub : Finset.univ.filter (fun j : Fin K ↦ inT j = true) ⊆
      Finset.univ.filter (fun j : Fin K ↦ (cm j).isSome) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinT j (Finset.mem_filter.mp hj).right⟩
  have hcard := card_matchedCols_eq hm hbij hrows
  finset_card

/-! ### Invariants and correctness proofs -/

private structure OuterInv {K : ℕ} (W : Fin K → Fin K → ℤ) (m : ℕ) (st : OuterState K) : Prop where
  dual : ∀ i j, st.rowPot i + st.colPot j ≤ W i j
  tight : ∀ i j, st.rowMatch i = some j → st.rowPot i + st.colPot j = W i j
  bij : ∀ i j, st.rowMatch i = some j ↔ st.colMatch j = some i
  rowsMatched : ∀ i : Fin K, (st.rowMatch i).isSome ↔ i.1 < m
  unmatchedColZero : ∀ j : Fin K, st.colMatch j = none → st.colPot j = 0
  unmatchedRowMin : ∀ i : Fin K, st.rowMatch i = none → st.rowPot i = rowMin W i

private lemma outerInv_initOuter (K : ℕ) (W : Fin K → Fin K → ℤ) :
    OuterInv W 0 (initOuter K W) where
  dual i j := by
    simp only [initOuter, initRowPotAux_fst, i.2, ↓reduceIte, add_zero]
    exact rowMin_le W i j
  tight _ _ h := by simp [initOuter] at h
  bij _ _ := by simp [initOuter]
  rowsMatched _ := by simp [initOuter]
  unmatchedColZero _ _ := rfl
  unmatchedRowMin i _ := by simp [initOuter, initRowPotAux_fst, i.2]

private structure PhaseInv {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K)
    (u₀ v₀ : Fin K → ℤ) (rm cm : Fin K → Option (Fin K)) (j₀ : Fin K)
    (ps : PhaseState K) : Prop where
  dual : ∀ i j, ps.u i + ps.v j ≤ W i j
  tight : ∀ i j, rm i = some j → ps.u i + ps.v j = W i j
  inS_r : ps.inS r = true
  inS_sub : ∀ i, ps.inS i = true → i = r ∨ (rm i).isSome
  inT_sub : ∀ j, ps.inT j = true → (cm j).isSome
  inS_iff_inT : ∀ i j, rm i = some j → (ps.inS i = true ↔ ps.inT j = true)
  parent_inS_notT : ∀ j, ps.inT j = false → ps.inS (ps.slack j).2 = true
  minSlack_eq : ∀ j, ps.inT j = false →
    (ps.slack j).1 = W (ps.slack j).2 j - ps.u (ps.slack j).2 - ps.v j
  minSlack_le : ∀ i j, ps.inS i = true → ps.inT j = false →
    (ps.slack j).1 ≤ W i j - ps.u i - ps.v j
  rank_r : ps.rank r = 0
  parent_inS_T : ∀ j, ps.inT j = true → ps.inS (ps.slack j).2 = true
  tight_T : ∀ j, ps.inT j = true → ps.u (ps.slack j).2 + ps.v j = W (ps.slack j).2 j
  rank_lt : ∀ j i, ps.inT j = true → cm j = some i → ps.rank (ps.slack j).2 < ps.rank i
  rank_le_card : ∀ i, ps.inS i = true →
    ps.rank i ≤ (Finset.univ.filter (fun j : Fin K ↦ ps.inT j = true)).card
  unmatchedColZero : ∀ j, cm j = none → ps.v j = 0
  unmatchedRowUnchanged : ∀ i : Fin K, r.1 < i.1 → ps.u i = u₀ i
  rowPotGrowth : ∀ i, u₀ i ≤ ps.u i ∧ (ps.u i - u₀ i) + (ps.slack j₀).1 ≤ W r j₀ - u₀ r
  colPotGrowth : ∀ j, ps.v j ≤ v₀ j ∧ (v₀ j - ps.v j) + (ps.slack j₀).1 ≤ W r j₀ - u₀ r

private lemma matching_bij_insert {K : ℕ} {rm cm : Fin K → Option (Fin K)} {i j : Fin K}
    (hbij : ∀ a b, rm a = some b ↔ cm b = some a) (hrmi : rm i = none) (hcmj : cm j = none) :
    ∀ a b, Function.update rm i (some j) a = some b ↔
      Function.update cm j (some i) b = some a := by
  intro a b
  rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb <;> update_simp
  · simp
  · simp [Ne.symm hb, show cm b ≠ some a from fun h ↦ by
      have := (hbij a b).mpr h; rw [hrmi] at this; simp at this]
  · simp [Ne.symm ha, show rm a ≠ some b from fun h ↦ by
      have := (hbij a b).mp h; rw [hcmj] at this; simp at this]
  · exact hbij a b

private lemma matching_bij_swap {K : ℕ} {rm cm : Fin K → Option (Fin K)} {i j jPrev : Fin K}
    (hbij : ∀ a b, rm a = some b ↔ cm b = some a)
    (hrmi : rm i = some jPrev) (hcmj : cm j = none) :
    ∀ a b, Function.update rm i (some j) a = some b ↔
      Function.update (Function.update cm j (some i)) jPrev none b = some a := by
  have hcmPrev : cm jPrev = some i := (hbij i jPrev).mp hrmi
  have hjne : jPrev ≠ j := fun h ↦ by rw [h, hcmj] at hcmPrev; simp at hcmPrev
  intro a b
  rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb
  · update_simp [hjne.symm]; simp
  · rcases eq_or_ne b jPrev with rfl | hbp <;> update_simp
    · simp [Ne.symm hb]
    · simp [Ne.symm hb, show cm b ≠ some a from fun h ↦
        hbp (Option.some.inj (hrmi.symm.trans ((hbij a b).mpr h))).symm]
  · update_simp [hjne.symm]
    simp [Ne.symm ha, show rm a ≠ some b from fun h ↦ by
      have := (hbij a b).mp h; rw [hcmj] at this; simp at this]
  · rcases eq_or_ne b jPrev with rfl | hbp <;> update_simp
    · simp [show rm a ≠ some b from fun h ↦
        ha (Option.some.inj (hcmPrev.symm.trans ((hbij a b).mp h))).symm]
    · exact hbij a b

private lemma augment_correct {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K)
    (u v : Fin K → ℤ) (inS inT : Fin K → Bool) (parent : Fin K → Fin K) (rank : Fin K → ℕ)
    (rm₀ cm₀ : Fin K → Option (Fin K))
    (hbij₀ : ∀ i j, rm₀ i = some j ↔ cm₀ j = some i)
    (hrows₀ : ∀ i : Fin K, (rm₀ i).isSome ↔ i.1 < r.1)
    (hinS_sub : ∀ i, inS i = true → i = r ∨ (rm₀ i).isSome)
    (hinS_iff_inT : ∀ i j, rm₀ i = some j → (inS i = true ↔ inT j = true))
    (hparT : ∀ j, inT j = true → inS (parent j) = true)
    (htightT : ∀ j, inT j = true → u (parent j) + v j = W (parent j) j)
    (hrank_lt : ∀ j i, inT j = true → cm₀ j = some i → rank (parent j) < rank i) :
    ∀ (fuel : ℕ) (rm cm : Fin K → Option (Fin K)) (j : Fin K) (steps : ℕ),
      (∀ i' j', rm i' = some j' → u i' + v j' = W i' j') →
      (∀ i' j', rm i' = some j' ↔ cm j' = some i') →
      (∀ i' : Fin K, (rm i').isSome ↔ i'.1 < r.1) →
      cm j = none →
      inS (parent j) = true →
      u (parent j) + v j = W (parent j) j →
      (∀ i', rank i' ≤ rank (parent j) → rm i' = rm₀ i') →
      (∀ j', j' ≠ j → (cm₀ j').isSome → (cm j').isSome) →
      rank (parent j) < fuel →
      let res := augment parent rm cm fuel j steps
      (∀ i' j', res.1 i' = some j' → u i' + v j' = W i' j') ∧
      (∀ i' j', res.1 i' = some j' ↔ res.2.1 j' = some i') ∧
      (∀ i' : Fin K, (res.1 i').isSome ↔ i'.1 < r.1 + 1) ∧
      (∀ j', (cm₀ j').isSome → (res.2.1 j').isSome)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, rm, cm, j, steps, htight, hbij, hrows, hcmj, hparS, htightj, hagree, hcolkeep,
      hfuel => by
      have hrm_eq : rm (parent j) = rm₀ (parent j) := hagree (parent j) le_rfl
      have htight_upd : ∀ i' j', Function.update rm (parent j) (some j) i' = some j' →
          u i' + v j' = W i' j' := fun i' j' h ↦ by
        by_cases hi' : i' = parent j
        · subst hi'; update_simp at h; cases Option.some.inj h; exact htightj
        · update_simp at h; exact htight i' j' h
      cases hprev : rm (parent j) with
      | none =>
          simp only [augment, hprev]
          have hi_eq_r : parent j = r := by
            rcases hinS_sub (parent j) hparS with h | hsome
            · exact h
            · rw [← hrm_eq, hprev] at hsome; simp at hsome
          refine ⟨htight_upd, matching_bij_insert hbij hprev hcmj, fun i' ↦ ?_, fun j' hj' ↦ ?_⟩
          · by_cases hi' : i' = parent j
            · subst hi'; simp [hi_eq_r]
            · update_simp; rw [hrows i']
              have : i'.val ≠ r.val := by fin_index
              omega
          · by_cases hj'eq : j' = j
            · subst hj'eq; simp
            · update_simp; exact hcolkeep j' hj'eq hj'
      | some jPrev =>
          simp only [augment, hprev]
          have hrm₀_i : rm₀ (parent j) = some jPrev := hrm_eq.symm.trans hprev
          have hcm₀_Prev : cm₀ jPrev = some (parent j) := (hbij₀ (parent j) jPrev).mp hrm₀_i
          have hinT_Prev : inT jPrev = true := (hinS_iff_inT (parent j) jPrev hrm₀_i).mp hparS
          have hrank_Prev : rank (parent jPrev) < rank (parent j) :=
            hrank_lt jPrev (parent j) hinT_Prev hcm₀_Prev
          refine augment_correct W r u v inS inT parent rank rm₀ cm₀ hbij₀ hrows₀ hinS_sub
            hinS_iff_inT hparT htightT hrank_lt fuel
            (Function.update rm (parent j) (some j))
            (Function.update (Function.update cm j (some (parent j))) jPrev none) jPrev (steps + 1)
            htight_upd (matching_bij_swap hbij hprev hcmj) (fun i' ↦ ?_) (by simp)
            (hparT jPrev hinT_Prev) (htightT jPrev hinT_Prev) (fun i' hr' ↦ ?_)
            (fun j' hj'p hj'0 ↦ ?_) (by omega)
          · by_cases hi' : i' = parent j
            · subst hi'; update_simp
              have hlt : (parent j).val < r.val := (hrows (parent j)).mp (by simp [hprev])
              simp [hlt]
            · update_simp; exact hrows i'
          · have hi'ne : i' ≠ parent j := fun h ↦ by subst h; omega
            update_simp
            exact hagree i' (le_of_lt (lt_of_le_of_lt hr' hrank_Prev))
          · by_cases hj' : j' = j
            · subst hj'; update_simp
            · update_simp; exact hcolkeep j' hj' hj'0

private lemma phaseInv_extend {K : ℕ} {W : Fin K → Fin K → ℤ} {r j₀ jStar iStar : Fin K}
    {u₀ v₀ u' v' : Fin K → ℤ} {rm cm : Fin K → Option (Fin K)}
    {ps : PhaseState K} {sl' sl'' : Fin K → ℤ × Fin K} {steps5 : ℕ}
    (hbij : ∀ i j, rm i = some j ↔ cm j = some i)
    (hrows : ∀ i : Fin K, (rm i).isSome ↔ i.1 < r.1)
    (hinv : PhaseInv W r u₀ v₀ rm cm j₀ ps)
    (hTstar : ps.inT jStar = false)
    (hcmStar : cm jStar = some iStar)
    (hdual' : ∀ i j, u' i + v' j ≤ W i j)
    (htight' : ∀ i j, rm i = some j → u' i + v' j = W i j)
    (hsl'_formula : ∀ j, ps.inT j = false →
      (sl' j).1 = W (ps.slack j).2 j - u' (ps.slack j).2 - v' j ∧ (sl' j).2 = (ps.slack j).2)
    (hsl'_le : ∀ i j, ps.inS i = true → ps.inT j = false → (sl' j).1 ≤ W i j - u' i - v' j)
    (htight'_star : u' (ps.slack jStar).2 + v' jStar = W (ps.slack jStar).2 jStar)
    (htight'_T : ∀ j, ps.inT j = true → u' (ps.slack j).2 + v' j = W (ps.slack j).2 j)
    (hunmCol' : ∀ j, cm j = none → v' j = 0)
    (hunmRow' : ∀ i : Fin K, r.1 < i.1 → u' i = u₀ i)
    (hrowGrow' : ∀ i, u₀ i ≤ u' i ∧ (u' i - u₀ i) + (sl' j₀).1 ≤ W r j₀ - u₀ r)
    (hcolGrow' : ∀ j, v' j ≤ v₀ j ∧ (v₀ j - v' j) + (sl' j₀).1 ≤ W r j₀ - u₀ r)
    (hsl'_T : ∀ j, ps.inT j = true → (sl' j).2 = (ps.slack j).2)
    (hsl''_eq : ∀ j, sl'' j =
      if Function.update ps.inT jStar true j = true then sl' j
      else if W iStar j - u' iStar - v' j < (sl' j).1 then
        (W iStar j - u' iStar - v' j, iStar)
      else sl' j) :
    PhaseInv W r u₀ v₀ rm cm j₀
      ⟨u', v', Function.update ps.inS iStar true, Function.update ps.inT jStar true, sl'',
        Function.update ps.rank iStar (ps.rank (ps.slack jStar).2 + 1), steps5⟩ := by
  have hrmStar : rm iStar = some jStar := (hbij iStar jStar).mpr hcmStar
  have hiStar_ne_r : iStar ≠ r := fun h ↦ by
    have hlt := (hrows iStar).mp (by simp [hrmStar]); rw [h] at hlt; omega
  have hinS_iStar : ps.inS iStar = false := by
    cases h : ps.inS iStar
    · rfl
    · have hT := (hinv.inS_iff_inT iStar jStar hrmStar).mp h; rw [hTstar] at hT; simp at hT
  have hcard_inc := card_filter_update_true hTstar
  have hS_mono : ∀ i, ps.inS i = true → Function.update ps.inS iStar true i = true := fun i hi ↦ by
    by_cases h : i = iStar <;> (try subst h) <;> update_simp; exact hi
  have hT_false : ∀ {j}, Function.update ps.inT jStar true j = false → ps.inT j = false :=
    fun {j} hTj ↦ by
      have hjne : j ≠ jStar := fun h ↦ by subst h; simp at hTj
      update_simp at hTj; exact hTj
  have hsl''_j₀_le : (sl'' j₀).fst ≤ (sl' j₀).fst := by
    rw [hsl''_eq j₀]; split_ifs with _ hlt <;> [exact le_rfl; exact le_of_lt hlt; exact le_rfl]
  refine
    { dual := hdual'
      tight := htight'
      inS_r := by dsimp only; update_simp [hiStar_ne_r.symm]; exact hinv.inS_r
      inS_sub := fun i hi ↦ by
        dsimp only at hi
        by_cases h : i = iStar
        · subst h; exact Or.inr (by simp [hrmStar])
        · update_simp at hi; exact hinv.inS_sub i hi
      inT_sub := fun j hj ↦ by
        dsimp only at hj
        by_cases h : j = jStar
        · subst h; simp [hcmStar]
        · update_simp at hj; exact hinv.inT_sub j hj
      inS_iff_inT := fun i j hrm ↦ by
        dsimp only
        by_cases hi : i = iStar
        · subst hi; cases Option.some.inj (hrm.symm.trans hrmStar); simp
        · have hj : j ≠ jStar := fun h ↦ by
            rw [h] at hrm; have := (hbij i jStar).mp hrm; rw [hcmStar] at this
            exact hi (Option.some.inj this).symm
          update_simp; exact hinv.inS_iff_inT i j hrm
      parent_inS_notT := fun j hTj ↦ by
        dsimp only at hTj ⊢
        have hTold := hT_false hTj
        rw [hsl''_eq j, hTj]; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simp
        · rw [(hsl'_formula j hTold).right]; exact hS_mono _ (hinv.parent_inS_notT j hTold)
      minSlack_eq := fun j hTj ↦ by
        dsimp only at hTj ⊢
        have hTold := hT_false hTj
        rw [hsl''_eq j, hTj]; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · rfl
        · rw [(hsl'_formula j hTold).right]; exact (hsl'_formula j hTold).left
      minSlack_le := fun i j hSi hTj ↦ by
        dsimp only at hSi hTj ⊢
        have hTold := hT_false hTj
        rw [hsl''_eq j, hTj]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hi : i = iStar
        · subst hi; split_ifs with hlt <;> [exact le_rfl; exact le_of_not_gt hlt]
        · update_simp at hSi
          have hle := hsl'_le i j hSi hTold
          split_ifs with hlt <;> [exact le_trans (le_of_lt hlt) hle; exact hle]
      rank_r := by dsimp only; update_simp [hiStar_ne_r.symm]; exact hinv.rank_r
      parent_inS_T := fun j hTj ↦ by
        dsimp only at hTj ⊢
        rw [hsl''_eq j, hTj]; simp only [↓reduceIte]
        by_cases hj : j = jStar
        · subst j; rw [(hsl'_formula jStar hTstar).right]
          exact hS_mono _ (hinv.parent_inS_notT jStar hTstar)
        · update_simp at hTj; rw [hsl'_T j hTj]; exact hS_mono _ (hinv.parent_inS_T j hTj)
      tight_T := fun j hTj ↦ by
        dsimp only at hTj ⊢
        rw [hsl''_eq j, hTj]; simp only [↓reduceIte]
        by_cases hj : j = jStar
        · subst j; rw [(hsl'_formula jStar hTstar).right]; exact htight'_star
        · update_simp at hTj; rw [hsl'_T j hTj]; exact htight'_T j hTj
      rank_lt := fun j i hTj hcmj ↦ by
        dsimp only at hTj ⊢
        rw [hsl''_eq j, hTj]; simp only [↓reduceIte]
        by_cases hj : j = jStar
        · subst j; cases Option.some.inj (hcmj.symm.trans hcmStar)
          rw [(hsl'_formula jStar hTstar).right]
          have hpar_ne : (ps.slack jStar).snd ≠ iStar := fun h ↦ by
            have hS := hinv.parent_inS_notT jStar hTstar; rw [h, hinS_iStar] at hS; simp at hS
          update_simp; omega
        · update_simp at hTj; rw [hsl'_T j hTj]
          have hi_ne : i ≠ iStar := fun h ↦ by
            subst i; have hrm := (hbij iStar j).mpr hcmj; rw [hrmStar] at hrm
            exact hj (Option.some.inj hrm).symm
          have hpar_ne : (ps.slack j).snd ≠ iStar := fun h ↦ by
            have hS := hinv.parent_inS_T j hTj; rw [h, hinS_iStar] at hS; simp at hS
          update_simp; exact hinv.rank_lt j i hTj hcmj
      rank_le_card := fun i hSi ↦ by
        dsimp only at hSi ⊢; rw [hcard_inc]
        by_cases hi : i = iStar
        · subst hi; update_simp
          have hle := hinv.rank_le_card (ps.slack jStar).snd (hinv.parent_inS_notT jStar hTstar)
          omega
        · update_simp at hSi ⊢; exact le_trans (hinv.rank_le_card i hSi) (Nat.le_succ _)
      unmatchedColZero := hunmCol'
      unmatchedRowUnchanged := hunmRow'
      rowPotGrowth := fun i ↦ by
        dsimp only; obtain ⟨h1, h2⟩ := hrowGrow' i; exact ⟨h1, by omega⟩
      colPotGrowth := fun j ↦ by
        dsimp only; obtain ⟨h1, h2⟩ := hcolGrow' j; exact ⟨h1, by omega⟩ }

private lemma phaseLoop_correct {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K)
    (u₀ v₀ : Fin K → ℤ) (rm cm : Fin K → Option (Fin K)) (j₀ : Fin K)
    (hbij : ∀ i j, rm i = some j ↔ cm j = some i)
    (hrows : ∀ i : Fin K, (rm i).isSome ↔ i.1 < r.1)
    (hcmj₀ : cm j₀ = none)
    (hu₀_min : ∀ i : Fin K, rm i = none → u₀ i = rowMin W i) :
    ∀ (fuel : ℕ) (ps : PhaseState K),
      PhaseInv W r u₀ v₀ rm cm j₀ ps →
      K ≤ (Finset.univ.filter (fun j : Fin K ↦ ps.inT j = true)).card + fuel →
      let st := phaseLoop W r rm cm fuel ps
      OuterInv W (r.1 + 1) st ∧
      (∀ i, u₀ i ≤ st.rowPot i ∧ st.rowPot i - u₀ i ≤ W r j₀ - u₀ r) ∧
      (∀ j, st.colPot j ≤ v₀ j ∧ v₀ j - st.colPot j ≤ W r j₀ - u₀ r)
  | 0, ps, hinv, hfuel => by
      have hcard := card_filter_inT_le (Nat.le_of_lt r.isLt) hbij hrows hinv.inT_sub
      have hr : r.val < K := r.isLt
      omega
  | fuel + 1, ps, hinv, hfuel => by
      simp only [phaseLoop]
      have hinT_j₀ : ps.inT j₀ = false := by
        cases h : ps.inT j₀
        · rfl
        · have hsome := hinv.inT_sub j₀ h; rw [hcmj₀] at hsome; simp at hsome
      have hspec := findMinSlackAux_spec ps.inT ps.slack K le_rfl none ps.steps
        (fun _ _ h ↦ by simp at h)
      obtain ⟨jStar, δ, hfound, _⟩ := hspec.2.2.2 j₀ j₀.2 hinT_j₀
      rw [hfound]
      simp only
      have ⟨hTstar, hδ_eq⟩ := hspec.2.1 jStar δ hfound
      have hδ_le : ∀ j, ps.inT j = false → δ ≤ (ps.slack j).1 := fun j hTj ↦ by
        obtain ⟨_, _, hres, hle⟩ := hspec.2.2.2 j j.2 hTj
        rw [hfound] at hres
        rcases Prod.mk.inj (Option.some.inj hres) with ⟨_, rfl⟩
        exact hle
      have hδ_nonneg : 0 ≤ δ := by
        rw [hδ_eq, hinv.minSlack_eq jStar hTstar]
        have := hinv.dual (ps.slack jStar).2 jStar; omega
      let s1 := (findMinSlackAux ps.inT ps.slack K le_rfl none ps.steps).2
      let uRes := mapFinAux (fun i val ↦ if ps.inS i = true then val + δ else val) K le_rfl ps.u s1
      let vRes := mapFinAux (fun j val ↦ if ps.inT j = true then val - δ else val)
        K le_rfl ps.v uRes.2
      let slRes := mapFinAux (fun j p ↦ if ps.inT j = true then p else (p.1 - δ, p.2))
        K le_rfl ps.slack vRes.2
      have hu'_eq : ∀ i, uRes.1 i = if ps.inS i = true then ps.u i + δ else ps.u i :=
        fun i ↦ mapFinAux_full_fst _ _ _ i
      have hv'_eq : ∀ j, vRes.1 j = if ps.inT j = true then ps.v j - δ else ps.v j :=
        fun j ↦ mapFinAux_full_fst _ _ _ j
      have hsl'_eq : ∀ j, slRes.1 j =
          if ps.inT j = true then ps.slack j else ((ps.slack j).1 - δ, (ps.slack j).2) :=
        fun j ↦ mapFinAux_full_fst _ _ _ j
      have hdual' : ∀ i j, uRes.1 i + vRes.1 j ≤ W i j := fun i j ↦ by
        rw [hu'_eq i, hv'_eq j]
        cases hS : ps.inS i <;> cases hT : ps.inT j
        · simp [hinv.dual i j]
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hinv.dual i j; omega
        · simp only [↓reduceIte, Bool.false_eq_true]
          have := hδ_le j hT; have := hinv.minSlack_le i j hS hT; omega
        · simp only [↓reduceIte]; have := hinv.dual i j; omega
      have htight' : ∀ i j, rm i = some j → uRes.1 i + vRes.1 j = W i j := fun i j hrm ↦ by
        rw [hu'_eq i, hv'_eq j]
        have hiff := hinv.inS_iff_inT i j hrm; have h := hinv.tight i j hrm
        by_cases hS : ps.inS i = true
        · simp only [hS, hiff.mp hS, ↓reduceIte]; omega
        · have hT : ¬ ps.inT j = true := fun ht ↦ hS (hiff.mpr ht)
          simp only [hS, hT]; exact h
      have hsl'_formula : ∀ j, ps.inT j = false →
          (slRes.1 j).1 = W (ps.slack j).2 j - uRes.1 (ps.slack j).2 - vRes.1 j ∧
          (slRes.1 j).2 = (ps.slack j).2 := fun j hTj ↦ by
        have hparS := hinv.parent_inS_notT j hTj
        rw [hsl'_eq j, hu'_eq (ps.slack j).2, hv'_eq j, hinv.minSlack_eq j hTj]
        simp only [hTj, hparS, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, trivial⟩
      have hsl'_le : ∀ i j, ps.inS i = true → ps.inT j = false →
          (slRes.1 j).1 ≤ W i j - uRes.1 i - vRes.1 j := fun i j hSi hTj ↦ by
        rw [hsl'_eq j, hu'_eq i, hv'_eq j]
        have := hinv.minSlack_le i j hSi hTj
        simp only [hSi, hTj, Bool.false_eq_true, ↓reduceIte]; omega
      have htight'_star : uRes.1 (ps.slack jStar).2 + vRes.1 jStar =
          W (ps.slack jStar).2 jStar := by
        have h1 := (hsl'_formula jStar hTstar).1
        have h2 : (slRes.1 jStar).1 = 0 := by rw [hsl'_eq jStar, hTstar, hδ_eq]; simp
        omega
      have htight'_T : ∀ j, ps.inT j = true →
          uRes.1 (ps.slack j).2 + vRes.1 j = W (ps.slack j).2 j := fun j hTj ↦ by
        rw [hu'_eq (ps.slack j).2, hv'_eq j]
        simp only [hinv.parent_inS_T j hTj, hTj, ↓reduceIte]
        have := hinv.tight_T j hTj; omega
      have hunmCol' : ∀ j, cm j = none → vRes.1 j = 0 := fun j hcmj ↦ by
        rw [hv'_eq j]
        have hTj : ps.inT j = false := by
          cases h : ps.inT j
          · rfl
          · have hsome := hinv.inT_sub j h; rw [hcmj] at hsome; simp at hsome
        simp [hTj, hinv.unmatchedColZero j hcmj]
      have hunmRow' : ∀ i : Fin K, r.1 < i.1 → uRes.1 i = u₀ i := fun i hri ↦ by
        rw [hu'_eq i]
        have hSi : ps.inS i = false := by
          cases h : ps.inS i
          · rfl
          · rcases hinv.inS_sub i h with rfl | hsome
            · omega
            · have := (hrows i).mp hsome; omega
        simp [hSi, hinv.unmatchedRowUnchanged i hri]
      have hrowGrow' : ∀ i, u₀ i ≤ uRes.1 i ∧ (uRes.1 i - u₀ i) + (slRes.1 j₀).1 ≤
          W r j₀ - u₀ r := fun i ↦ by
        obtain ⟨h1, h2⟩ := hinv.rowPotGrowth i
        rw [hu'_eq i, hsl'_eq j₀]; simp only [hinT_j₀, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      have hcolGrow' : ∀ j, vRes.1 j ≤ v₀ j ∧ (v₀ j - vRes.1 j) + (slRes.1 j₀).1 ≤
          W r j₀ - u₀ r := fun j ↦ by
        obtain ⟨h1, h2⟩ := hinv.colPotGrowth j
        rw [hv'_eq j, hsl'_eq j₀]; simp only [hinT_j₀, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      cases hcmStar : cm jStar with
      | none =>
          simp only
          have hcardT := card_filter_inT_le (Nat.le_of_lt r.isLt) hbij hrows hinv.inT_sub
          have hrank_lt_K : ps.rank (ps.slack jStar).snd < K :=
            lt_of_le_of_lt
              (hinv.rank_le_card (ps.slack jStar).snd (hinv.parent_inS_notT jStar hTstar))
              (lt_of_le_of_lt hcardT r.isLt)
          obtain ⟨haug_tight, haug_bij, haug_rows, haug_cols⟩ :=
            augment_correct W r uRes.1 vRes.1 ps.inS ps.inT (fun j ↦ (ps.slack j).2) ps.rank rm cm
              hbij hrows hinv.inS_sub hinv.inS_iff_inT hinv.parent_inS_T htight'_T hinv.rank_lt
              K rm cm jStar slRes.2 htight' hbij hrows hcmStar
              (hinv.parent_inS_notT jStar hTstar) htight'_star
              (fun _ _ ↦ rfl) (fun _ _ h ↦ h) hrank_lt_K
          have hsl'_j₀_nn : 0 ≤ (slRes.1 j₀).1 := by
            rw [(hsl'_formula j₀ hinT_j₀).1]; have := hdual' (ps.slack j₀).2 j₀; omega
          refine ⟨⟨hdual', haug_tight, haug_bij, haug_rows, fun j hcmj ↦ ?_, fun i hrmi ↦ ?_⟩,
            fun i ↦ ?_, fun j ↦ ?_⟩
          · refine hunmCol' j ?_
            cases h : cm j with
            | none => rfl
            | some _ =>
                have hsome := haug_cols j (by simp [h])
                dsimp only at hcmj; rw [hcmj] at hsome; simp at hsome
          · have hnotlt : ¬ i.1 < r.1 + 1 := fun hlt ↦ by
              have hsome := (haug_rows i).mpr hlt
              dsimp only at hrmi; rw [hrmi] at hsome; simp at hsome
            dsimp only
            rw [hunmRow' i (by omega)]
            refine hu₀_min i ?_
            cases h : rm i with
            | none => rfl
            | some _ => have := (hrows i).mp (by simp [h]); omega
          · obtain ⟨h1, h2⟩ := hrowGrow' i
            change u₀ i ≤ uRes.1 i ∧ uRes.1 i - u₀ i ≤ W r j₀ - u₀ r; exact ⟨h1, by omega⟩
          · obtain ⟨h1, h2⟩ := hcolGrow' j
            change vRes.1 j ≤ v₀ j ∧ v₀ j - vRes.1 j ≤ W r j₀ - u₀ r; exact ⟨h1, by omega⟩
      | some iStar =>
          simp only
          let sl2Res := mapFinAux
            (fun j p ↦
              if Function.update ps.inT jStar true j = true then p
              else
                let s := W iStar j - uRes.1 iStar - vRes.1 j
                if s < p.1 then (s, iStar) else p)
            K le_rfl slRes.1 slRes.2
          have hinv' := phaseInv_extend (W := W) (u' := uRes.1) (v' := vRes.1)
            (sl' := slRes.1) (sl'' := sl2Res.1) (steps5 := sl2Res.2)
            hbij hrows hinv hTstar hcmStar hdual' htight' hsl'_formula hsl'_le
            htight'_star htight'_T hunmCol' hunmRow' hrowGrow' hcolGrow'
            (fun j hTj ↦ by rw [hsl'_eq j, hTj]; rfl)
            (fun j ↦ mapFinAux_full_fst _ _ _ j)
          exact phaseLoop_correct W r u₀ v₀ rm cm j₀ hbij hrows hcmj₀ hu₀_min fuel _ hinv'
            (by dsimp only; rw [card_filter_update_true hTstar]; omega)

private lemma runPhase_correct {K : ℕ} (W : Fin K → Fin K → ℤ) (r : Fin K) (st : OuterState K)
    (hinv : OuterInv W r.1 st) :
    OuterInv W (r.1 + 1) (runPhase W r st) ∧
    ∃ j₀ : Fin K, st.colMatch j₀ = none ∧
      (∀ i, st.rowPot i ≤ (runPhase W r st).rowPot i ∧
        (runPhase W r st).rowPot i - st.rowPot i ≤ W r j₀ - st.rowPot r) ∧
      (∀ j, (runPhase W r st).colPot j ≤ st.colPot j ∧
        st.colPot j - (runPhase W r st).colPot j ≤ W r j₀ - st.rowPot r) := by
  obtain ⟨j₀, hj₀⟩ := exists_colMatch_none_of_lt r.2 hinv.bij hinv.rowsMatched
  simp only [runPhase]
  let p := mapFinAux (fun j _ ↦ (W r j - st.rowPot r - st.colPot j, r))
    K le_rfl (fun _ ↦ (0, r)) st.steps
  have hp1 : ∀ j, p.1 j = (W r j - st.rowPot r - st.colPot j, r) :=
    fun j ↦ mapFinAux_full_fst _ _ _ j
  have hv0 : st.colPot j₀ = 0 := hinv.unmatchedColZero j₀ hj₀
  have hps0 : PhaseInv W r st.rowPot st.colPot st.rowMatch st.colMatch j₀
      ⟨st.rowPot, st.colPot, fun i ↦ decide (i = r), fun _ ↦ false, p.1, fun _ ↦ 0, p.2⟩ :=
    { dual := hinv.dual
      tight := hinv.tight
      inS_r := by simp
      inS_sub := fun i hi ↦ Or.inl (of_decide_eq_true hi)
      inT_sub := fun _ h ↦ by simp at h
      inS_iff_inT := fun i j hrm ↦ by
        have hlt : i.1 < r.1 := (hinv.rowsMatched i).mp (by simp [hrm])
        have hne : i ≠ r := fun h ↦ by subst h; omega
        simp [hne]
      parent_inS_notT := fun j _ ↦ by dsimp only; rw [hp1 j]; simp
      minSlack_eq := fun j _ ↦ by dsimp only; rw [hp1 j]
      minSlack_le := fun i j hi _ ↦ by
        dsimp only at hi ⊢
        have hir : i = r := of_decide_eq_true hi
        subst hir
        rw [hp1 j]
      rank_r := rfl
      parent_inS_T := fun _ h ↦ by simp at h
      tight_T := fun _ h ↦ by simp at h
      rank_lt := fun _ _ h _ ↦ by simp at h
      rank_le_card := fun _ _ ↦ Nat.zero_le _
      unmatchedColZero := hinv.unmatchedColZero
      unmatchedRowUnchanged := fun _ _ ↦ rfl
      rowPotGrowth := fun i ↦ ⟨le_rfl, by dsimp only; rw [hp1 j₀, hv0]; omega⟩
      colPotGrowth := fun j ↦ ⟨le_rfl, by dsimp only; rw [hp1 j₀, hv0]; omega⟩ }
  obtain ⟨houter, hrow, hcol⟩ :=
    phaseLoop_correct W r st.rowPot st.colPot st.rowMatch st.colMatch j₀
      hinv.bij hinv.rowsMatched hj₀ hinv.unmatchedRowMin K _ hps0 (by simp)
  exact ⟨houter, j₀, hj₀, hrow, hcol⟩

private lemma runPhasesAux_correct {K : ℕ} (W : Fin K → Fin K → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ K),
      OuterInv W m (runPhasesAux W m hm (initOuter K W))
  | 0, _ => outerInv_initOuter K W
  | m + 1, hm => by
      simp only [runPhasesAux]
      exact (runPhase_correct W ⟨m, hm⟩ _ (runPhasesAux_correct W m (Nat.le_of_succ_le hm))).1

private lemma runPhasesAux_pot_bounds {K : ℕ} {W : Fin K → Fin K → ℤ} {M : ℤ}
    (hW : ∀ i j, |W i j| ≤ M) :
    ∀ (m : ℕ) (hm : m ≤ K),
      (∀ i, -M ≤ (runPhasesAux W m hm (initOuter K W)).rowPot i ∧
        (runPhasesAux W m hm (initOuter K W)).rowPot i ≤ (2 * (m : ℤ) + 1) * M) ∧
      (∀ j, -(2 * (m : ℤ) * M) ≤ (runPhasesAux W m hm (initOuter K W)).colPot j ∧
        (runPhasesAux W m hm (initOuter K W)).colPot j ≤ 0)
  | 0, _ => by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hpot : (runPhasesAux W 0 (Nat.zero_le K) (initOuter K W)).rowPot i = rowMin W i := by
          simp [runPhasesAux, initOuter, initRowPotAux_fst, i.2]
        obtain ⟨j, hj⟩ := exists_rowMin_eq W i
        have habs := abs_le.mp (hW i j)
        rw [hpot, hj]
        omega
      · simp [runPhasesAux, initOuter]
  | m + 1, hm => by
      simp only [runPhasesAux]
      have hm' : m ≤ K := Nat.le_of_succ_le hm
      have hinv := runPhasesAux_correct W m hm'
      obtain ⟨hrow_prev, hcol_prev⟩ := runPhasesAux_pot_bounds hW m hm'
      obtain ⟨_, j₀, _, hrow_step, hcol_step⟩ := runPhase_correct W ⟨m, hm⟩ _ hinv
      have hrm_none : (runPhasesAux W m hm' (initOuter K W)).rowMatch ⟨m, hm⟩ = none := by
        cases h : (runPhasesAux W m hm' (initOuter K W)).rowMatch ⟨m, hm⟩ with
        | none => rfl
        | some _ => have := (hinv.rowsMatched ⟨m, hm⟩).mp (by simp [h]); dsimp only at this; omega
      have hu_r : (runPhasesAux W m hm' (initOuter K W)).rowPot ⟨m, hm⟩ = rowMin W ⟨m, hm⟩ :=
        hinv.unmatchedRowMin ⟨m, hm⟩ hrm_none
      obtain ⟨j₁, hj₁⟩ := exists_rowMin_eq W ⟨m, hm⟩
      have hbound_r : W ⟨m, hm⟩ j₀ - (runPhasesAux W m hm' (initOuter K W)).rowPot ⟨m, hm⟩ ≤
          2 * M := by
        have h1 := abs_le.mp (hW ⟨m, hm⟩ j₀)
        have h2 := abs_le.mp (hW ⟨m, hm⟩ j₁)
        rw [hu_r, hj₁]; omega
      have hcast1 : (2 * ((m + 1 : ℕ) : ℤ) + 1) * M = (2 * (m : ℤ) + 1) * M + 2 * M := by
        push_cast; ring
      have hcast2 : -(2 * ((m + 1 : ℕ) : ℤ) * M) = -(2 * (m : ℤ) * M) - 2 * M := by
        push_cast; ring
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := hrow_prev i
        obtain ⟨h3, h4⟩ := hrow_step i
        rw [hcast1]; constructor <;> linarith
      · obtain ⟨h1, h2⟩ := hcol_prev j
        obtain ⟨h3, h4⟩ := hcol_step j
        rw [hcast2]; constructor <;> linarith

/-! ### Public Hungarian algorithm entry points -/

/-- Run the constructive $O(K^3)$ Hungarian (Kuhn–Munkres) algorithm to compute a minimum-weight
assignment on a `K × K` integer weight matrix `W`, together with certifying dual node potentials
and the exact count of elementary operations executed. -/
def hungarianMinResult (K : ℕ) (W : Fin K → Fin K → ℤ) : HungarianResult K :=
  let st := hungarianRun K W
  have hinv : OuterInv W K st := runPhasesAux_correct W K le_rfl
  let perm : Equiv.Perm (Fin K) :=
    { toFun := fun i ↦ (st.rowMatch i).get ((hinv.rowsMatched i).mpr i.2)
      invFun := fun j ↦ (st.colMatch j).get (colMatch_isSome_of_eq hinv.bij hinv.rowsMatched j)
      left_inv := fun i ↦ by
        have hrm : st.rowMatch i = some ((st.rowMatch i).get ((hinv.rowsMatched i).mpr i.2)) :=
          (Option.some_get _).symm
        have hcm := (hinv.bij i _).mp hrm
        simp [hcm]
      right_inv := fun j ↦ by
        have hcm : st.colMatch j =
            some ((st.colMatch j).get (colMatch_isSome_of_eq hinv.bij hinv.rowsMatched j)) :=
          (Option.some_get _).symm
        have hrm := (hinv.bij _ j).mpr hcm
        simp [hrm] }
  ⟨perm, st.rowPot, st.colPot, st.steps⟩

/-- Minimum-weight assignment permutation produced by the constructive Hungarian algorithm. -/
@[expose] def hungarianMinPerm (K : ℕ) (W : Fin K → Fin K → ℤ) : Equiv.Perm (Fin K) :=
  (hungarianMinResult K W).perm

/-- Definitional unfolding of `BipartiteAssignment.hungarianMinPerm`. -/
lemma hungarianMinPerm_def (K : ℕ) (W : Fin K → Fin K → ℤ) :
    hungarianMinPerm K W = (hungarianMinResult K W).perm := rfl

/-- Count of elementary operations executed by `BipartiteAssignment.hungarianMinResult`. -/
@[expose] def hungarianMinSteps (K : ℕ) (W : Fin K → Fin K → ℤ) : ℕ :=
  (hungarianMinResult K W).steps

/-- Definitional unfolding of `BipartiteAssignment.hungarianMinSteps`. -/
lemma hungarianMinSteps_def (K : ℕ) (W : Fin K → Fin K → ℤ) :
    hungarianMinSteps K W = (hungarianMinResult K W).steps := rfl

/-- Run the constructive $O(K^3)$ Hungarian algorithm to compute a maximum-weight assignment on a
`K × K` integer weight matrix `W` via weight negation, returning the optimal permutation,
certifying upper dual potentials (`rowPot i + colPot j ≥ W i j`), and the elementary operation
count. -/
@[expose] def hungarianMaxResult (K : ℕ) (W : Fin K → Fin K → ℤ) : HungarianResult K :=
  let r := hungarianMinResult K (fun i j ↦ -W i j)
  ⟨r.perm, fun i ↦ -r.rowPot i, fun j ↦ -r.colPot j, r.steps⟩

@[simp, grind =] lemma hungarianMaxResult_perm (K : ℕ) (W : Fin K → Fin K → ℤ) :
    (hungarianMaxResult K W).perm = hungarianMinPerm K (fun i j ↦ -W i j) := rfl

@[simp, grind =] lemma hungarianMaxResult_rowPot (K : ℕ) (W : Fin K → Fin K → ℤ) (i : Fin K) :
    (hungarianMaxResult K W).rowPot i = -(hungarianMinResult K (fun i j ↦ -W i j)).rowPot i := rfl

@[simp, grind =] lemma hungarianMaxResult_colPot (K : ℕ) (W : Fin K → Fin K → ℤ) (j : Fin K) :
    (hungarianMaxResult K W).colPot j = -(hungarianMinResult K (fun i j ↦ -W i j)).colPot j := rfl

@[simp, grind =] lemma hungarianMaxResult_steps (K : ℕ) (W : Fin K → Fin K → ℤ) :
    (hungarianMaxResult K W).steps = hungarianMinSteps K (fun i j ↦ -W i j) := rfl

/-- Maximum-weight assignment permutation produced by the constructive Hungarian algorithm. -/
@[expose] def hungarianMaxPerm (K : ℕ) (W : Fin K → Fin K → ℤ) : Equiv.Perm (Fin K) :=
  (hungarianMaxResult K W).perm

/-- Definitional unfolding of `BipartiteAssignment.hungarianMaxPerm`. -/
lemma hungarianMaxPerm_def (K : ℕ) (W : Fin K → Fin K → ℤ) :
    hungarianMaxPerm K W = (hungarianMaxResult K W).perm := rfl

/-- Count of elementary operations executed by `BipartiteAssignment.hungarianMaxResult`. -/
@[expose] def hungarianMaxSteps (K : ℕ) (W : Fin K → Fin K → ℤ) : ℕ :=
  (hungarianMaxResult K W).steps

/-- Definitional unfolding of `BipartiteAssignment.hungarianMaxSteps`. -/
lemma hungarianMaxSteps_def (K : ℕ) (W : Fin K → Fin K → ℤ) :
    hungarianMaxSteps K W = (hungarianMaxResult K W).steps := rfl

/-! ### Optimality and dual certificate theorems -/

/-- The dual potentials returned by `hungarianMinResult` are dual-feasible for `W`. -/
theorem hungarianMinResult_dual_le (K : ℕ) (W : Fin K → Fin K → ℤ) (i j : Fin K) :
    (hungarianMinResult K W).rowPot i + (hungarianMinResult K W).colPot j ≤ W i j :=
  (runPhasesAux_correct W K le_rfl).dual i j

/-- The dual potentials returned by `hungarianMinResult` satisfy `IsDualPotentials` on the
complete bipartite relation `fun _ _ ↦ True`. -/
theorem hungarianMinResult_isDualPotentials (K : ℕ) (W : Fin K → Fin K → ℤ) :
    IsDualPotentials (fun _ _ ↦ True) W
      (hungarianMinResult K W).rowPot (hungarianMinResult K W).colPot :=
  fun i j _ ↦ hungarianMinResult_dual_le K W i j

/-- Complementary slackness: the dual potentials returned by `hungarianMinResult` are tight on
every edge selected by the returned permutation. -/
theorem hungarianMinResult_tight (K : ℕ) (W : Fin K → Fin K → ℤ) (i : Fin K) :
    (hungarianMinResult K W).rowPot i +
      (hungarianMinResult K W).colPot ((hungarianMinResult K W).perm i) =
    W i ((hungarianMinResult K W).perm i) :=
  (runPhasesAux_correct W K le_rfl).tight i _ (Option.some_get _).symm

/-- Zero duality gap: the sum of the returned dual potentials equals the matching weight of
`hungarianMinPerm K W`. -/
theorem hungarianMinResult_duality_eq (K : ℕ) (W : Fin K → Fin K → ℤ) :
    ∑ i : Fin K, (hungarianMinResult K W).rowPot i +
      ∑ j : Fin K, (hungarianMinResult K W).colPot j =
    matchingWeight W (hungarianMinPerm K W) :=
  (isMinWeightMatching_of_dualPotentials_eq (hungarianMinResult_isDualPotentials K W)
    (fun _ ↦ trivial) (hungarianMinResult_tight K W)).2

/-- `hungarianMinPerm K W` is a minimum-weight perfect matching for the complete bipartite relation
and cost matrix `W`. -/
theorem hungarianMinPerm_isMinWeightMatching (K : ℕ) (W : Fin K → Fin K → ℤ) :
    IsMinWeightMatching (fun _ _ ↦ True) W (hungarianMinPerm K W) :=
  (isMinWeightMatching_of_dualPotentials_eq (hungarianMinResult_isDualPotentials K W)
    (fun _ ↦ trivial) (hungarianMinResult_tight K W)).1

/-- Exact optimality of `hungarianMinPerm`: its total assignment weight is at most that of every
permutation `σ : Equiv.Perm (Fin K)`. -/
theorem hungarianMinPerm_optimal (K : ℕ) (W : Fin K → Fin K → ℤ) (σ : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, W i (hungarianMinPerm K W i) ≤ ∑ i : Fin K, W i (σ i) :=
  (hungarianMinPerm_isMinWeightMatching K W).2 σ (fun _ ↦ trivial)

/-- The upper dual potentials returned by `hungarianMaxResult` dominate every matrix entry. -/
theorem hungarianMaxResult_dual_ge (K : ℕ) (W : Fin K → Fin K → ℤ) (i j : Fin K) :
    W i j ≤ (hungarianMaxResult K W).rowPot i + (hungarianMaxResult K W).colPot j := by
  have h := hungarianMinResult_dual_le K (fun i j ↦ -W i j) i j
  simp only [hungarianMaxResult_rowPot, hungarianMaxResult_colPot]; omega

/-- Complementary slackness for `hungarianMaxResult`: the upper dual potentials are tight on every
edge selected by the returned maximum-weight permutation. -/
theorem hungarianMaxResult_tight (K : ℕ) (W : Fin K → Fin K → ℤ) (i : Fin K) :
    (hungarianMaxResult K W).rowPot i +
      (hungarianMaxResult K W).colPot ((hungarianMaxResult K W).perm i) =
    W i ((hungarianMaxResult K W).perm i) := by
  have h := hungarianMinResult_tight K (fun i j ↦ -W i j) i
  simp only [hungarianMaxResult_perm, hungarianMaxResult_rowPot, hungarianMaxResult_colPot,
    hungarianMinPerm_def]; omega

/-- Zero duality gap for `hungarianMaxResult`: the sum of the upper dual potentials equals the
matching weight of `hungarianMaxPerm K W`. -/
theorem hungarianMaxResult_duality_eq (K : ℕ) (W : Fin K → Fin K → ℤ) :
    ∑ i : Fin K, (hungarianMaxResult K W).rowPot i +
      ∑ j : Fin K, (hungarianMaxResult K W).colPot j =
    matchingWeight W (hungarianMaxPerm K W) := by
  have h := hungarianMinResult_duality_eq K (fun i j ↦ -W i j)
  rw [matchingWeight_def] at h ⊢
  simp only [hungarianMaxResult_rowPot, hungarianMaxResult_colPot, hungarianMaxPerm_def,
    hungarianMaxResult_perm, Finset.sum_neg_distrib] at h ⊢; omega

/-- Exact optimality of `hungarianMaxPerm`: every permutation `σ : Equiv.Perm (Fin K)` has total
weight at most that of `hungarianMaxPerm K W`. -/
theorem hungarianMaxPerm_optimal (K : ℕ) (W : Fin K → Fin K → ℤ) (σ : Equiv.Perm (Fin K)) :
    ∑ i : Fin K, W i (σ i) ≤ ∑ i : Fin K, W i (hungarianMaxPerm K W i) := by
  have h := hungarianMinPerm_optimal K (fun i j ↦ -W i j) σ
  simp only [Finset.sum_neg_distrib] at h
  rw [hungarianMaxPerm_def, hungarianMaxResult_perm]; omega

/-! ### Explicit $O(K^3)$ operation-count bounds -/

/-- Explicit cubic bound on the elementary operation count of `hungarianMinResult`:
for every `K : ℕ` and `W : Fin K → Fin K → ℤ`, at most `7 * K ^ 3` elementary operations are
executed. -/
theorem hungarianMinSteps_le (K : ℕ) (W : Fin K → Fin K → ℤ) :
    hungarianMinSteps K W ≤ 7 * K ^ 3 := by
  have hrun := (runPhasesAux_steps_bounds W K le_rfl (initOuter K W)).2
  have hinit : (initOuter K W).steps = K * K := by simp [initOuter, initRowPotAux_snd]
  have hsteps : hungarianMinSteps K W ≤ K * K + K * (K + 5 * K * K) := by
    simpa [hungarianMinSteps, hungarianMinResult, hungarianRun, hinit] using hrun
  cases K with
  | zero => simpa using hsteps
  | succ n =>
      have hle : (n + 1) * (n + 1) ≤ (n + 1) ^ 3 := by nlinarith
      nlinarith

/-- Explicit cubic bound on the elementary operation count of `hungarianMaxResult`. -/
theorem hungarianMaxSteps_le (K : ℕ) (W : Fin K → Fin K → ℤ) :
    hungarianMaxSteps K W ≤ 7 * K ^ 3 :=
  hungarianMinSteps_le K (fun i j ↦ -W i j)

/-- Lower bound certifying that `hungarianMinSteps` performs at least the `K * K` initialization
comparisons. -/
theorem sq_le_hungarianMinSteps (K : ℕ) (W : Fin K → Fin K → ℤ) :
    K * K ≤ hungarianMinSteps K W := by
  have hrun := (runPhasesAux_steps_bounds W K le_rfl (initOuter K W)).1
  have hinit : (initOuter K W).steps = K * K := by simp [initOuter, initRowPotAux_snd]
  simpa [hungarianMinSteps, hungarianMinResult, hungarianRun, hinit] using hrun

/-! ### Dual potential magnitude bounds -/

/-- Row potential magnitude bound for `hungarianMinResult`: if every entry of `W` satisfies
`|W i j| ≤ M`, then every returned row potential satisfies `|rowPot i| ≤ (2 * K + 1) * M`. -/
theorem hungarianMinResult_rowPot_abs_le {K : ℕ} {W : Fin K → Fin K → ℤ} {M : ℤ}
    (hW : ∀ i j, |W i j| ≤ M) (i : Fin K) :
    |(hungarianMinResult K W).rowPot i| ≤ (2 * (K : ℤ) + 1) * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (W i i)) (hW i i)
  obtain ⟨hlo, hhi⟩ := (runPhasesAux_pot_bounds hW K le_rfl).1 i
  dsimp only [hungarianMinResult, hungarianRun]
  refine abs_le.mpr ⟨?_, hhi⟩
  nlinarith

/-- Column potential magnitude bound for `hungarianMinResult`: if every entry of `W` satisfies
`|W i j| ≤ M`, then every returned column potential satisfies `|colPot j| ≤ 2 * K * M`. -/
theorem hungarianMinResult_colPot_abs_le {K : ℕ} {W : Fin K → Fin K → ℤ} {M : ℤ}
    (hW : ∀ i j, |W i j| ≤ M) (j : Fin K) :
    |(hungarianMinResult K W).colPot j| ≤ 2 * (K : ℤ) * M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (W j j)) (hW j j)
  obtain ⟨hlo, hhi⟩ := (runPhasesAux_pot_bounds hW K le_rfl).2 j
  dsimp only [hungarianMinResult, hungarianRun]
  refine abs_le.mpr ⟨hlo, ?_⟩
  nlinarith

/-- Row potential magnitude bound for `hungarianMaxResult`: if every entry of `W` satisfies
`|W i j| ≤ M`, then every returned row potential satisfies `|rowPot i| ≤ (2 * K + 1) * M`. -/
theorem hungarianMaxResult_rowPot_abs_le {K : ℕ} {W : Fin K → Fin K → ℤ} {M : ℤ}
    (hW : ∀ i j, |W i j| ≤ M) (i : Fin K) :
    |(hungarianMaxResult K W).rowPot i| ≤ (2 * (K : ℤ) + 1) * M := by
  rw [hungarianMaxResult_rowPot, abs_neg]
  exact hungarianMinResult_rowPot_abs_le (fun a b ↦ by simpa only [abs_neg] using hW a b) i

/-- Column potential magnitude bound for `hungarianMaxResult`: if every entry of `W` satisfies
`|W i j| ≤ M`, then every returned column potential satisfies `|colPot j| ≤ 2 * K * M`. -/
theorem hungarianMaxResult_colPot_abs_le {K : ℕ} {W : Fin K → Fin K → ℤ} {M : ℤ}
    (hW : ∀ i j, |W i j| ≤ M) (j : Fin K) :
    |(hungarianMaxResult K W).colPot j| ≤ 2 * (K : ℤ) * M := by
  rw [hungarianMaxResult_colPot, abs_neg]
  exact hungarianMinResult_colPot_abs_le (fun a b ↦ by simpa only [abs_neg] using hW a b) j

/-! ### Concrete `Fin 3` non-vacuity witnesses -/

/-- Concrete `3 × 3` integer cost matrix with negative entries (`-3`, `-1`, `-2`) and repeated
entries (`2` and `4`), whose minimum assignment weight is `-6` and maximum assignment weight
is `11`. -/
@[expose] def hungarianFin3Cost : Fin 3 → Fin 3 → ℤ
  | 0, 0 => -3
  | 0, 1 => 2
  | 0, 2 => 2
  | 1, 0 => 2
  | 1, 1 => -1
  | 1, 2 => 4
  | 2, 0 => 5
  | 2, 1 => 4
  | 2, 2 => -2

private lemma fin3Cost_sum_bounds (σ : Equiv.Perm (Fin 3)) :
    -6 ≤ ∑ i : Fin 3, hungarianFin3Cost i (σ i) ∧
      ∑ i : Fin 3, hungarianFin3Cost i (σ i) ≤ 11 := by
  rw [Fin.sum_univ_three]
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
  generalize σ 0 = a, σ 1 = b, σ 2 = c at h01 h02 h12 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [hungarianFin3Cost]

/-- Non-vacuity witness: `hungarianMinPerm` achieves the exact minimum assignment weight `-6` on
`hungarianFin3Cost`. -/
theorem hungarianMinPerm_fin3Cost_weight :
    ∑ i : Fin 3, hungarianFin3Cost i (hungarianMinPerm 3 hungarianFin3Cost i) = -6 := by
  have hle := hungarianMinPerm_optimal 3 hungarianFin3Cost (Equiv.refl (Fin 3))
  have hge := (fin3Cost_sum_bounds (hungarianMinPerm 3 hungarianFin3Cost)).1
  have hval : ∑ i : Fin 3, hungarianFin3Cost i (Equiv.refl (Fin 3) i) = -6 := by decide
  omega

/-- Non-vacuity witness: `hungarianMaxPerm` achieves the exact maximum assignment weight `11` on
`hungarianFin3Cost`. -/
theorem hungarianMaxPerm_fin3Cost_weight :
    ∑ i : Fin 3, hungarianFin3Cost i (hungarianMaxPerm 3 hungarianFin3Cost i) = 11 := by
  let cyc : Equiv.Perm (Fin 3) := ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)).symm
  have hge := hungarianMaxPerm_optimal 3 hungarianFin3Cost cyc
  have hle := (fin3Cost_sum_bounds (hungarianMaxPerm 3 hungarianFin3Cost)).2
  have hval : ∑ i : Fin 3, hungarianFin3Cost i (cyc i) = 11 := by decide
  omega

/-- Non-vacuity witness: `hungarianMinPerm` strictly beats the suboptimal transposition
`Equiv.swap 0 1` on `hungarianFin3Cost`. -/
theorem hungarianMinPerm_fin3Cost_strict_beats_swap :
    ∑ i : Fin 3, hungarianFin3Cost i (hungarianMinPerm 3 hungarianFin3Cost i) <
      ∑ i : Fin 3, hungarianFin3Cost i (Equiv.swap (0 : Fin 3) 1 i) := by
  rw [hungarianMinPerm_fin3Cost_weight, Fin.sum_univ_three]
  decide

/-- Non-vacuity witness: `hungarianMaxPerm` strictly beats the suboptimal identity permutation
`Equiv.refl (Fin 3)` on `hungarianFin3Cost`. -/
theorem hungarianMaxPerm_fin3Cost_strict_beats_refl :
    ∑ i : Fin 3, hungarianFin3Cost i (Equiv.refl (Fin 3) i) <
      ∑ i : Fin 3, hungarianFin3Cost i (hungarianMaxPerm 3 hungarianFin3Cost i) := by
  rw [hungarianMaxPerm_fin3Cost_weight, Fin.sum_univ_three]
  decide

end BipartiteAssignment
