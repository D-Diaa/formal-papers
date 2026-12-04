module

public import PaperLib.Analysis.LocallyConvex.KyFanInequality
public import PaperLib.Combinatorics.Digraph.WeightedPathDecomposition
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Difference-Inequality Systems: Countable Feasibility, Path-Boundedness, and Zorn Obstructions

This module develops the general theory of difference-inequality systems
\[
  \alpha_{i,j} \le x_i - x_j \qquad (i, j \in I)
\]
for an arbitrary index type `I` and extended lower-bound matrix `α : I → I → WithBot ℝ` (taking
values in `[-\infty, \infty)`), together with:

1. **Path-sum characterization and transitive closure**:
   - `DifferenceSystem.HasSolution α`: existence of a real vector `x : I → ℝ` satisfying
     `α i j ≤ ((x i - x j : ℝ) : WithBot ℝ)` for all `i, j`.
   - `DifferenceSystem.IsPathBounded α`: every pair `(i, j)` admits a real upper bound `M` on
     the finite path sums `∑ k : Fin m, α (p k.castSucc) (p k.succ)` over all paths
     `p : Fin (m + 1) → I` from `i` to `j` (`m ≥ 1`).
   - `DifferenceSystem.IsTriangleClosed α`: `(∀ i, α i i ≤ 0) ∧ ∀ i k j, α i k + α k j ≤ α i j`.
   - `DifferenceSystem.pathClosure α`: the transitive path-supremum matrix
     `sSup {pathSum α p | m ≥ 1, p : Fin (m + 1) → I, p 0 = i, p (Fin.last m) = j}` whenever `α` is
     path-bounded, proving `IsTriangleClosed (pathClosure α)` and
     `HasSolution (pathClosure α) ↔ HasSolution α`.

2. **Countable feasibility theorems (via box topology + Ky Fan + DAG path decomposition)**:
   For any `[Countable I]`:
   - `DifferenceSystem.hasSolution_of_isTriangleClosed_of_countable`: every triangle-closed
     system on a countable index type has a real solution `x : I → ℝ`.
   - `DifferenceSystem.hasSolution_iff_isPathBounded_of_countable`: any system `α` on a countable
     index type has a real solution if and only if it is path-bounded.
   The proof works by equipping the finitely supported subspace `I →₀ ℝ` with the box topology
   (`BoxSpace I`), proving it is a locally convex real topological vector space
   (`LocallyConvexSpace ℝ (BoxSpace I)`), and applying Ky Fan's theorem
   `LocallyConvex.exists_strongDual_le_iff_exists_nhds_disjoint` together with
   `Digraph.exists_acyclic_cycle_peeling` and
   `Digraph.exists_weightedPath_decomposition_of_nearlyBalanced`.

3. **Exact uncountable counterexample (disproving the unrestricted Zorn claim)**:
   On the uncountable index type `I := (ℕ → ℝ) ⊕ ℕ`, there exists an explicit triangle-closed
   matrix `α` with `α i i = 0` for all `i` (hence path-bounded) that admits **no** real solution
   (`DifferenceSystem.exists_uncountable_isTriangleClosed_not_hasSolution`).

4. **Bounded-degree / finite-step / single-class criteria & concrete witnesses**:
   Domain-agnostic sufficient conditions under which `HasSolution` holds for arbitrary, possibly
   uncountable `I` (basepoints and finite-path connectivity), plus concrete `[Nontrivial]`
   positive and negative witnesses on `Fin 2`
   (`DifferenceSystem.exists_nontrivial_differenceSystem_witnesses`).

## Main declarations

- `DifferenceSystem.HasSolution`, `DifferenceSystem.IsPathBounded`,
  `DifferenceSystem.IsTriangleClosed`, `DifferenceSystem.pathSum`,
  `DifferenceSystem.pathClosure`.
- `DifferenceSystem.BoxSpace`: `I →₀ ℝ` endowed with the box topology (`IsTopologicalAddGroup`,
  `ContinuousSMul ℝ`, `LocallyConvexSpace ℝ`, `T2Space`, and explicit basis of box
  neighborhoods `∏ i, (-ε i, ε i)` on finitely supported vectors).
- `DifferenceSystem.hasSolution_of_isTriangleClosed_of_countable`,
  `DifferenceSystem.hasSolution_iff_isPathBounded_of_countable`.
- `DifferenceSystem.exists_uncountable_isTriangleClosed_not_hasSolution`: explicit counterexample
  on `(ℕ → ℝ) ⊕ ℕ` showing countability cannot be dropped.
- `DifferenceSystem.exists_nontrivial_differenceSystem_witnesses`: `[Nontrivial]` `Fin 2`
  positive and negative separation witnesses.
-/

@[expose] public section

open Finset Set Topology Filter

namespace DifferenceSystem

section Definitions

variable {I : Type*}

/-- Sum of `α` along a finite sequence of vertices `p : Fin (m + 1) → I` of `m` directed steps. -/
noncomputable def pathSum (α : I → I → WithBot ℝ) {m : ℕ} (p : Fin (m + 1) → I) : WithBot ℝ :=
  ∑ k : Fin m, α (p k.castSucc) (p k.succ)

theorem pathSum_def (α : I → I → WithBot ℝ) {m : ℕ} (p : Fin (m + 1) → I) :
    pathSum α p = ∑ k : Fin m, α (p k.castSucc) (p k.succ) := rfl

@[simp]
theorem pathSum_zero (α : I → I → WithBot ℝ) (p : Fin 1 → I) :
    pathSum α p = 0 := by
  simp [pathSum]

@[simp]
theorem pathSum_one (α : I → I → WithBot ℝ) (p : Fin 2 → I) :
    pathSum α p = α (p 0) (p 1) := by
  simp [pathSum]

/-- Splitting identity for `pathSum` at the initial vertex of a path of length `m + 1`. -/
theorem pathSum_succ (α : I → I → WithBot ℝ) {m : ℕ} (p : Fin (m + 2) → I) :
    pathSum α p = α (p 0) (p 1) + pathSum α (fun k : Fin (m + 1) ↦ p k.succ) := by
  simp only [pathSum, Fin.sum_univ_succ]
  rfl

/-- Existence of a real solution `x : I → ℝ` to the difference-inequality system
`α i j ≤ x i - x j`. -/
def HasSolution (α : I → I → WithBot ℝ) : Prop :=
  ∃ x : I → ℝ, ∀ i j : I, α i j ≤ ((x i - x j : ℝ) : WithBot ℝ)

theorem hasSolution_def (α : I → I → WithBot ℝ) :
    HasSolution α = ∃ x : I → ℝ, ∀ i j : I, α i j ≤ ((x i - x j : ℝ) : WithBot ℝ) :=
  rfl

/-- Path-boundedness of `α`: for every `(i, j)` there exists a real constant `M` bounding all
nonempty finite path sums from `i` to `j`. -/
def IsPathBounded (α : I → I → WithBot ℝ) : Prop :=
  ∀ i j : I, ∃ M : ℝ, ∀ (m : ℕ) (p : Fin (m + 1) → I),
    1 ≤ m → p 0 = i → p (Fin.last m) = j → pathSum α p ≤ (M : WithBot ℝ)

theorem isPathBounded_def (α : I → I → WithBot ℝ) :
    IsPathBounded α =
      ∀ i j : I, ∃ M : ℝ, ∀ (m : ℕ) (p : Fin (m + 1) → I),
        1 ≤ m → p 0 = i → p (Fin.last m) = j → pathSum α p ≤ (M : WithBot ℝ) :=
  rfl

/-- Triangle-closedness (subadditivity with nonpositive diagonal) of `α : I → I → WithBot ℝ`. -/
def IsTriangleClosed (α : I → I → WithBot ℝ) : Prop :=
  (∀ i : I, α i i ≤ 0) ∧ ∀ i k j : I, α i k + α k j ≤ α i j

theorem isTriangleClosed_def (α : I → I → WithBot ℝ) :
    IsTriangleClosed α =
      ((∀ i : I, α i i ≤ 0) ∧ ∀ i k j : I, α i k + α k j ≤ α i j) :=
  rfl

private theorem sum_coe_sub_telesc {I : Type*} (x : I → ℝ) :
    ∀ (m : ℕ) (p : Fin (m + 1) → I),
      (∑ k : Fin m, ((x (p k.castSucc) - x (p k.succ) : ℝ) : WithBot ℝ)) =
        ((x (p 0) - x (p (Fin.last m)) : ℝ) : WithBot ℝ)
  | 0, p => by simp
  | m + 1, p => by
    rw [Fin.sum_univ_castSucc]
    have hprev := sum_coe_sub_telesc x m (fun k ↦ p k.castSucc)
    change (∑ k : Fin m, ((x (p k.castSucc.castSucc) - x (p k.succ.castSucc) : ℝ) : WithBot ℝ)) =
        ((x (p (Fin.castSucc 0)) - x (p (Fin.last m).castSucc) : ℝ) : WithBot ℝ) at hprev
    have hsucc : ∀ k : Fin m, k.castSucc.succ = k.succ.castSucc := fun k ↦ rfl
    simp_rw [hsucc]
    rw [hprev, ← WithBot.coe_add, WithBot.coe_eq_coe]
    have h0 : p (Fin.castSucc 0) = p 0 := rfl
    have hlast_cast : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
    rw [h0, hlast_cast]
    ring

/-- A solution telescopes along every nonempty path, giving path-boundedness. -/
theorem HasSolution.isPathBounded {α : I → I → WithBot ℝ} (h : HasSolution α) :
    IsPathBounded α := by
  obtain ⟨x, hx⟩ := h
  intro i j
  refine ⟨x i - x j, fun m p _ hp0 hpm ↦ ?_⟩
  have hle : pathSum α p ≤
      ∑ k : Fin m, ((x (p k.castSucc) - x (p k.succ) : ℝ) : WithBot ℝ) :=
    Finset.sum_le_sum fun k _ ↦ hx _ _
  rw [sum_coe_sub_telesc x m p] at hle
  rwa [hp0, hpm] at hle

/-- Every solvable difference system has nonpositive diagonal entries `α i i ≤ 0`. -/
theorem HasSolution.diag_nonpos {α : I → I → WithBot ℝ} (h : HasSolution α) (i : I) :
    α i i ≤ 0 := by
  obtain ⟨x, hx⟩ := h
  simpa using hx i i

/-- Path sums in a triangle-closed matrix are bounded by `α (p 0) (p (Fin.last m))`. -/
theorem IsTriangleClosed.pathSum_le {α : I → I → WithBot ℝ} (h : IsTriangleClosed α)
    {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → I) :
    pathSum α p ≤ α (p 0) (p (Fin.last m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < m + 1)) with rfl | hm'
    · simp [pathSum]
    · have hp_step : pathSum α p =
          pathSum α (fun k : Fin (m + 1) ↦ p k.castSucc) +
            α (p (Fin.last m).castSucc) (p (Fin.last (m + 1))) := by
        simp only [pathSum, Fin.sum_univ_castSucc]
        rfl
      have hih := ih hm' (fun k : Fin (m + 1) ↦ p k.castSucc)
      have h0 : p (Fin.castSucc 0) = p 0 := rfl
      change pathSum α (fun k : Fin (m + 1) ↦ p k.castSucc) ≤
        α (p (Fin.castSucc 0)) (p (Fin.last m).castSucc) at hih
      rw [h0] at hih
      rw [hp_step]
      have htri := h.2 (p 0) (p (Fin.last m).castSucc) (p (Fin.last (m + 1)))
      exact (add_le_add_left hih (α (p (Fin.last m).castSucc) (p (Fin.last (m + 1))))).trans htri

/-- Any triangle-closed matrix `α` is automatically path-bounded. -/
theorem IsTriangleClosed.isPathBounded {α : I → I → WithBot ℝ} (h : IsTriangleClosed α) :
    IsPathBounded α := by
  intro i j
  cases hij : α i j with
  | bot =>
    refine ⟨0, fun m p hm hp0 hpm ↦ ?_⟩
    have hle := h.pathSum_le hm p
    rw [hp0, hpm, hij] at hle
    exact hle.trans bot_le
  | coe r =>
    refine ⟨r, fun m p hm hp0 hpm ↦ ?_⟩
    have hle := h.pathSum_le hm p
    rwa [hp0, hpm, hij] at hle

/-- The path closure `pathClosure α i j` is `⊥` if every finite nonempty path from `i` to `j`
has `pathSum` equal to `⊥`, and otherwise the supremum in `ℝ` of all finite path sums from `i` to
`j`. -/
noncomputable def pathClosure (α : I → I → WithBot ℝ) (i j : I) : WithBot ℝ := by
  classical
  exact if _ : ∃ (m : ℕ) (p : Fin (m + 1) → I) (_ : 1 ≤ m) (_ : p 0 = i)
      (_ : p (Fin.last m) = j) (r : ℝ), pathSum α p = (r : WithBot ℝ) then
    ((sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
      1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} : ℝ) : WithBot ℝ)
  else ⊥

theorem pathClosure_def (α : I → I → WithBot ℝ) (i j : I) :
    pathClosure α i j =
      let _ := Classical.propDecidable
      if _ : ∃ (m : ℕ) (p : Fin (m + 1) → I) (_ : 1 ≤ m) (_ : p 0 = i)
          (_ : p (Fin.last m) = j) (r : ℝ), pathSum α p = (r : WithBot ℝ) then
        ((sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
          1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} : ℝ) : WithBot ℝ)
      else ⊥ := rfl

private theorem bddAbove_pathSums {α : I → I → WithBot ℝ} (h : IsPathBounded α) (i j : I) :
    BddAbove {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
      1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} := by
  obtain ⟨M, hM⟩ := h i j
  refine ⟨M, ?_⟩
  rintro r ⟨m, p, hm, hp0, hpm, hsum⟩
  have hle := hM m p hm hp0 hpm
  rw [hsum, WithBot.coe_le_coe] at hle
  exact hle

/-- Every original entry `α i j` is bounded above by `pathClosure α i j` whenever `α` is
path-bounded. -/
theorem le_pathClosure {α : I → I → WithBot ℝ} (h : IsPathBounded α) (i j : I) :
    α i j ≤ pathClosure α i j := by
  classical
  cases hij : α i j with
  | bot => exact bot_le
  | coe r =>
    let p : Fin 2 → I := ![i, j]
    have hsum : pathSum α p = (r : WithBot ℝ) := by simp [pathSum, p, hij]
    have hne : ∃ (m : ℕ) (p : Fin (m + 1) → I) (_ : 1 ≤ m) (_ : p 0 = i)
        (_ : p (Fin.last m) = j) (r : ℝ), pathSum α p = (r : WithBot ℝ) :=
      ⟨1, p, le_rfl, rfl, rfl, r, hsum⟩
    rw [pathClosure, dite_eq_left hne, WithBot.coe_le_coe]
    exact le_csSup (bddAbove_pathSums h i j) ⟨1, p, le_rfl, rfl, rfl, hsum⟩

/-- Every nonempty finite path sum from `i` to `j` is bounded above by `pathClosure α i j`
whenever `α` is path-bounded. -/
theorem pathSum_le_pathClosure {α : I → I → WithBot ℝ} (h : IsPathBounded α) {m : ℕ}
    (hm : 1 ≤ m) (p : Fin (m + 1) → I) :
    pathSum α p ≤ pathClosure α (p 0) (p (Fin.last m)) := by
  classical
  cases hval : pathSum α p with
  | bot => exact bot_le
  | coe r =>
    have hne : ∃ (m' : ℕ) (p' : Fin (m' + 1) → I) (_ : 1 ≤ m') (_ : p' 0 = p 0)
        (_ : p' (Fin.last m') = p (Fin.last m)) (r : ℝ), pathSum α p' = (r : WithBot ℝ) :=
      ⟨m, p, hm, rfl, rfl, r, hval⟩
    rw [pathClosure, dite_eq_left hne, WithBot.coe_le_coe]
    exact le_csSup (bddAbove_pathSums h _ _) ⟨m, p, hm, rfl, rfl, hval⟩

/-- Concatenation of two finite paths `p` (length `m₁`) and `q` (length `m₂`) meeting at
`p (Fin.last m₁) = q 0`. -/
private def concatPath {m₁ m₂ : ℕ} (p : Fin (m₁ + 1) → I) (q : Fin (m₂ + 1) → I) :
    Fin (m₁ + m₂ + 1) → I :=
  fun k ↦ if hk : (k : ℕ) ≤ m₁ then p ⟨k, Nat.lt_succ_of_le hk⟩
    else q ⟨(k : ℕ) - m₁, by omega⟩

private theorem concatPath_zero {m₁ m₂ : ℕ} (p : Fin (m₁ + 1) → I) (q : Fin (m₂ + 1) → I) :
    concatPath p q 0 = p 0 := by
  simp [concatPath]

private theorem concatPath_last {m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂) (p : Fin (m₁ + 1) → I)
    (q : Fin (m₂ + 1) → I) :
    concatPath p q (Fin.last (m₁ + m₂)) = q (Fin.last m₂) := by
  have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
  simp [concatPath, Fin.last, hnot]

private theorem pathSum_concatPath (α : I → I → WithBot ℝ) {m₁ m₂ : ℕ}
    (p : Fin (m₁ + 1) → I) (q : Fin (m₂ + 1) → I) (hjoin : p (Fin.last m₁) = q 0) :
    pathSum α (concatPath p q) = pathSum α p + pathSum α q := by
  unfold pathSum
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : ((Fin.castAdd m₂ k).castSucc : ℕ) ≤ m₁ := by simp
    have hk2 : ((Fin.castAdd m₂ k).succ : ℕ) ≤ m₁ := by simp
    have hfst : concatPath p q (Fin.castAdd m₂ k).castSucc = p k.castSucc :=
      dite_eq_left hk1
    have hsnd : concatPath p q (Fin.castAdd m₂ k).succ = p k.succ :=
      dite_eq_left hk2
    rw [hfst, hsnd]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk2 : ¬ (((Fin.natAdd m₁ k).succ : ℕ) ≤ m₁) := by simp
    have hsnd : concatPath p q (Fin.natAdd m₁ k).succ = q k.succ := by
      simp only [concatPath, hk2, ↓reduceDIte]
      congr 1
      ext
      simp [Fin.natAdd]
      omega
    by_cases hk0 : (k : ℕ) = 0
    · have hk1 : ((Fin.natAdd m₁ k).castSucc : ℕ) ≤ m₁ := by simp [hk0]
      have hfst : concatPath p q (Fin.natAdd m₁ k).castSucc = q 0 := by
        simp only [concatPath, hk1, ↓reduceDIte]
        have heq : (⟨↑(Fin.natAdd m₁ k).castSucc, Nat.lt_succ_of_le hk1⟩ : Fin (m₁ + 1)) =
            Fin.last m₁ := by
          ext; simp [Fin.natAdd, hk0]
        rw [heq, hjoin]
      have hq0 : q k.castSucc = q 0 := congrArg q (Fin.ext (by simp [hk0]))
      rw [hfst, hsnd, hq0]
    · have hk1 : ¬ (((Fin.natAdd m₁ k).castSucc : ℕ) ≤ m₁) := by simp; omega
      have hfst : concatPath p q (Fin.natAdd m₁ k).castSucc = q k.castSucc := by
        simp only [concatPath, hk1, ↓reduceDIte]
        congr 1
        ext
        simp [Fin.natAdd]
      rw [hfst, hsnd]

/-- If `α` is path-bounded, then its `pathClosure` is triangle-closed
(`IsTriangleClosed (pathClosure α)`). -/
theorem isTriangleClosed_pathClosure {α : I → I → WithBot ℝ} (h : IsPathBounded α) :
    IsTriangleClosed (pathClosure α) := by
  classical
  constructor
  · intro i
    obtain ⟨M, hM⟩ := h i i
    by_cases hne : ∃ (m : ℕ) (p : Fin (m + 1) → I) (_ : 1 ≤ m) (_ : p 0 = i)
        (_ : p (Fin.last m) = i) (r : ℝ), pathSum α p = (r : WithBot ℝ)
    · rw [pathClosure, dite_eq_left hne, ← WithBot.coe_zero, WithBot.coe_le_coe]
      refine csSup_le ?_ ?_
      · obtain ⟨m, p, hm, hp0, hpm, r, hsum⟩ := hne
        exact ⟨r, m, p, hm, hp0, hpm, hsum⟩
      · rintro r ⟨m, p, hm, hp0, hpm, hsum⟩
        by_contra hr_pos
        push Not at hr_pos
        -- Duplicating the loop `p` gives unbounded path sums from `i` to `i`.
        have hloop : ∀ k : ℕ, 1 ≤ k → ∃ (n : ℕ) (q : Fin (n + 1) → I),
            1 ≤ n ∧ q 0 = i ∧ q (Fin.last n) = i ∧
              pathSum α q = (((k : ℝ) * r : ℝ) : WithBot ℝ) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk'
            · exact ⟨m, p, hm, hp0, hpm, by simpa using hsum⟩
            · obtain ⟨n, q, hn, hq0, hqn, hqsum⟩ := ih hk'
              refine ⟨n + m, concatPath q p, by omega, ?_, ?_, ?_⟩
              · rw [concatPath_zero, hq0]
              · rw [concatPath_last hm, hpm]
              · rw [pathSum_concatPath α q p (hqn.trans hp0.symm), hqsum, hsum, ← WithBot.coe_add,
                  WithBot.coe_eq_coe]
                push_cast; ring
        obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / r)
        have hN_ge : 1 ≤ max N 1 := le_max_right N 1
        obtain ⟨n, q, hn, hq0, hqn, hqsum⟩ := hloop (max N 1) hN_ge
        have hle := hM n q hn hq0 hqn
        rw [hqsum, WithBot.coe_le_coe] at hle
        have hN' : (max M 0 / r) < (max N 1 : ℕ) :=
          lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
        have hmul : max M 0 < ((max N 1 : ℕ) : ℝ) * r := (div_lt_iff₀ hr_pos).1 hN'
        linarith [le_max_left M 0]
    · rw [pathClosure, dite_eq_right hne]
      exact bot_le
  · intro i k j
    cases hik : pathClosure α i k with
    | bot => simp
    | coe r₁ =>
      cases hkj : pathClosure α k j with
      | bot => simp
      | coe r₂ =>
        rw [← WithBot.coe_add]
        have hne1 : ∃ (m₁ : ℕ) (p₁ : Fin (m₁ + 1) → I) (_ : 1 ≤ m₁) (_ : p₁ 0 = i)
            (_ : p₁ (Fin.last m₁) = k) (s₁ : ℝ), pathSum α p₁ = (s₁ : WithBot ℝ) := by
          by_contra hnone
          rw [pathClosure, dite_eq_right hnone] at hik
          exact WithBot.bot_ne_coe hik
        have hne2 : ∃ (m₂ : ℕ) (p₂ : Fin (m₂ + 1) → I) (_ : 1 ≤ m₂) (_ : p₂ 0 = k)
            (_ : p₂ (Fin.last m₂) = j) (s₂ : ℝ), pathSum α p₂ = (s₂ : WithBot ℝ) := by
          by_contra hnone
          rw [pathClosure, dite_eq_right hnone] at hkj
          exact WithBot.bot_ne_coe hkj
        obtain ⟨m₁₀, p₁₀, hm₁₀, hp₁₀0, hp₁₀m, s₁₀, hsum₁₀⟩ := hne1
        obtain ⟨m₂₀, p₂₀, hm₂₀, hp₂₀0, hp₂₀m, s₂₀, hsum₂₀⟩ := hne2
        have hne_ij : ∃ (m : ℕ) (p : Fin (m + 1) → I) (_ : 1 ≤ m) (_ : p 0 = i)
            (_ : p (Fin.last m) = j) (s : ℝ), pathSum α p = (s : WithBot ℝ) := by
          refine ⟨m₁₀ + m₂₀, concatPath p₁₀ p₂₀, by omega, ?_, ?_, s₁₀ + s₂₀, ?_⟩
          · rw [concatPath_zero, hp₁₀0]
          · rw [concatPath_last hm₂₀, hp₂₀m]
          · rw [pathSum_concatPath α p₁₀ p₂₀ (hp₁₀m.trans hp₂₀0.symm), hsum₁₀, hsum₂₀,
              ← WithBot.coe_add]
        have hsup_eq1 : r₁ = sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
            1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = k ∧ pathSum α p = (r : WithBot ℝ)} := by
          have h1 := hik
          rw [pathClosure, dite_eq_left ⟨m₁₀, p₁₀, hm₁₀, hp₁₀0, hp₁₀m, s₁₀, hsum₁₀⟩,
            WithBot.coe_eq_coe] at h1
          exact h1.symm
        have hsup_eq2 : r₂ = sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
            1 ≤ m ∧ p 0 = k ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} := by
          have h2 := hkj
          rw [pathClosure, dite_eq_left ⟨m₂₀, p₂₀, hm₂₀, hp₂₀0, hp₂₀m, s₂₀, hsum₂₀⟩,
            WithBot.coe_eq_coe] at h2
          exact h2.symm
        have hle_sum : ∀ ε > 0, r₁ + r₂ - ε ≤ (sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
            1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)}) := by
          intro ε hε
          have hS1 : {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
              1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = k ∧ pathSum α p = (r : WithBot ℝ)}.Nonempty :=
            ⟨s₁₀, m₁₀, p₁₀, hm₁₀, hp₁₀0, hp₁₀m, hsum₁₀⟩
          have hS2 : {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
              1 ≤ m ∧ p 0 = k ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)}.Nonempty :=
            ⟨s₂₀, m₂₀, p₂₀, hm₂₀, hp₂₀0, hp₂₀m, hsum₂₀⟩
          have hr₁_lt : r₁ - ε / 2 < sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
              1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = k ∧ pathSum α p = (r : WithBot ℝ)} := by
            rw [← hsup_eq1]; linarith
          obtain ⟨s₁, ⟨m₁, p₁, hm₁, hp₁0, hp₁m, hsum₁⟩, hs₁⟩ :=
            (lt_csSup_iff (bddAbove_pathSums h i k) hS1).1 hr₁_lt
          have hr₂_lt : r₂ - ε / 2 < sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
              1 ≤ m ∧ p 0 = k ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} := by
            rw [← hsup_eq2]; linarith
          obtain ⟨s₂, ⟨m₂, p₂, hm₂, hp₂0, hp₂m, hsum₂⟩, hs₂⟩ :=
            (lt_csSup_iff (bddAbove_pathSums h k j) hS2).1 hr₂_lt
          have hmem : s₁ + s₂ ∈ {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
              1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} := by
            refine ⟨m₁ + m₂, concatPath p₁ p₂, by omega, ?_, ?_, ?_⟩
            · rw [concatPath_zero, hp₁0]
            · rw [concatPath_last hm₂, hp₂m]
            · rw [pathSum_concatPath α p₁ p₂ (hp₁m.trans hp₂0.symm), hsum₁, hsum₂,
                ← WithBot.coe_add]
          have hsup := le_csSup (bddAbove_pathSums h i j) hmem
          linarith
        have hr_le : r₁ + r₂ ≤ sSup {r : ℝ | ∃ (m : ℕ) (p : Fin (m + 1) → I),
            1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p = (r : WithBot ℝ)} :=
          le_of_forall_pos_le_add fun ε hε ↦ by linarith [hle_sum ε hε]
        rw [pathClosure, dite_eq_left hne_ij, WithBot.coe_le_coe]
        exact hr_le

/-- Solvability of `pathClosure α` is equivalent to solvability of `α` whenever `α` is
path-bounded. -/
theorem hasSolution_pathClosure_iff {α : I → I → WithBot ℝ} (h : IsPathBounded α) :
    HasSolution (pathClosure α) ↔ HasSolution α := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i j ↦ (le_pathClosure h i j).trans (hx i j)⟩
  · intro hsol
    obtain ⟨x, hx⟩ := hsol
    refine ⟨x, fun i j ↦ ?_⟩
    classical
    by_cases hne : ∃ (m : ℕ) (p : Fin (m + 1) → I) (_ : 1 ≤ m) (_ : p 0 = i)
        (_ : p (Fin.last m) = j) (r : ℝ), pathSum α p = (r : WithBot ℝ)
    · rw [pathClosure, dite_eq_left hne, WithBot.coe_le_coe]
      refine csSup_le ?_ ?_
      · obtain ⟨m, p, hm, hp0, hpm, r, hsum⟩ := hne
        exact ⟨r, m, p, hm, hp0, hpm, hsum⟩
      · rintro r ⟨m, p, hm, hp0, hpm, hsum⟩
        have hle : pathSum α p ≤
            ∑ k : Fin m, ((x (p k.castSucc) - x (p k.succ) : ℝ) : WithBot ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hx _ _
        rw [sum_coe_sub_telesc x m p, hp0, hpm, hsum, WithBot.coe_le_coe] at hle
        exact hle
    · rw [pathClosure, dite_eq_right hne]
      exact bot_le

end Definitions

section BoxTopology

/-- Type synonym for the finitely supported real vector space `I →₀ ℝ` endowed with the box
topology (neighborhoods of `0` given by `{x | ∀ i, |x i| < ε i}` for `ε : I → ℝ` strictly
positive). Unlike the full product `I → ℝ`, on `I →₀ ℝ` scalar multiplication is continuous for
every `I`, making `BoxSpace I` a genuine Hausdorff locally convex real topological vector space. -/
def BoxSpace (I : Type*) : Type _ := I →₀ ℝ

namespace BoxSpace

variable {I : Type*}

/-- Additive commutative group structure on `BoxSpace I` inherited from `I →₀ ℝ`. -/
noncomputable instance : AddCommGroup (BoxSpace I) := inferInstanceAs (AddCommGroup (I →₀ ℝ))

/-- Real scalar module structure on `BoxSpace I` inherited from `I →₀ ℝ`. -/
noncomputable instance : Module ℝ (BoxSpace I) := inferInstanceAs (Module ℝ (I →₀ ℝ))

/-- View a point of `BoxSpace I` as a finitely supported function `I →₀ ℝ`. -/
def toFinsupp (x : BoxSpace I) : I →₀ ℝ := x

theorem toFinsupp_def (x : BoxSpace I) : toFinsupp x = x := rfl

/-- Basis vector `e_i` scaled by `r` in `BoxSpace I`. -/
noncomputable def single (i : I) (r : ℝ) : BoxSpace I :=
  Finsupp.single i r

theorem single_def (i : I) (r : ℝ) : single i r = Finsupp.single i r := rfl

@[simp]
theorem toFinsupp_single (i : I) (r : ℝ) : toFinsupp (single i r) = Finsupp.single i r := rfl

@[simp]
theorem toFinsupp_zero : toFinsupp (0 : BoxSpace I) = 0 := rfl

@[simp]
theorem toFinsupp_add (x y : BoxSpace I) :
    toFinsupp (x + y) = toFinsupp x + toFinsupp y := rfl

@[simp]
theorem toFinsupp_neg (x : BoxSpace I) :
    toFinsupp (-x) = -toFinsupp x := rfl

@[simp]
theorem toFinsupp_sub (x y : BoxSpace I) :
    toFinsupp (x - y) = toFinsupp x - toFinsupp y := rfl

@[simp]
theorem toFinsupp_smul (r : ℝ) (x : BoxSpace I) :
    toFinsupp (r • x) = r • toFinsupp x := rfl

/-- Evaluation of `toFinsupp` commutes with finite sums. -/
theorem toFinsupp_sum {α : Type*} (s : Finset α) (f : α → BoxSpace I) :
    toFinsupp (∑ a ∈ s, f a) = ∑ a ∈ s, toFinsupp (f a) := rfl

/-- Coordinatewise evaluation of the basis vector `single i r`. -/
theorem single_apply [DecidableEq I] (i j : I) (r : ℝ) :
    (toFinsupp (single i r)) j = if i = j then r else 0 :=
  Finsupp.single_apply

/-- Open coordinate box around `0` in `BoxSpace I` with positive radii `ε : I → ℝ`. -/
def boxSet (ε : I → ℝ) : Set (BoxSpace I) :=
  {x : BoxSpace I | ∀ i : I, |(toFinsupp x) i| < ε i}

theorem boxSet_def (ε : I → ℝ) :
    boxSet ε = {x : BoxSpace I | ∀ i : I, |(toFinsupp x) i| < ε i} := rfl

theorem mem_boxSet_iff (ε : I → ℝ) (x : BoxSpace I) :
    x ∈ boxSet ε ↔ ∀ i : I, |(toFinsupp x) i| < ε i :=
  Iff.rfl

/-- Zero belongs to every open coordinate box with strictly positive radii. -/
theorem zero_mem_boxSet {ε : I → ℝ} (hε : ∀ i, 0 < ε i) : (0 : BoxSpace I) ∈ boxSet ε := by
  intro i
  simpa using hε i

/-- Every coordinate box `boxSet ε` is convex. -/
theorem convex_boxSet (ε : I → ℝ) : Convex ℝ (boxSet ε) := by
  intro x hx y hy a b ha hb hab i
  change |a * (toFinsupp x) i + b * (toFinsupp y) i| < ε i
  calc |a * (toFinsupp x) i + b * (toFinsupp y) i|
      ≤ |a * (toFinsupp x) i| + |b * (toFinsupp y) i| := abs_add_le _ _
    _ = a * |(toFinsupp x) i| + b * |(toFinsupp y) i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * ε i + b * ε i := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy i
        · have h1 : a * |(toFinsupp x) i| < a * ε i := mul_lt_mul_of_pos_left (hx i) ha'
          have h2 : b * |(toFinsupp y) i| ≤ b * ε i := mul_le_mul_of_nonneg_left (hy i).le hb
          linarith
    _ = ε i := by rw [← add_mul, hab, one_mul]

/-- The additive group filter basis of open coordinate boxes around `0` in `BoxSpace I`. -/
@[instance_reducible]
noncomputable def filterBasis (I : Type*) : AddGroupFilterBasis (BoxSpace I) :=
  addGroupFilterBasisOfComm
    {S : Set (BoxSpace I) | ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ S = boxSet ε}
    ⟨boxSet (fun _ ↦ 1), ⟨fun _ ↦ 1, fun _ ↦ one_pos, rfl⟩⟩
    (by
      rintro _ _ ⟨ε₁, hε₁, rfl⟩ ⟨ε₂, hε₂, rfl⟩
      refine ⟨boxSet (fun i ↦ min (ε₁ i) (ε₂ i)),
        ⟨fun i ↦ min (ε₁ i) (ε₂ i), fun i ↦ lt_min (hε₁ i) (hε₂ i), rfl⟩, ?_⟩
      intro x hx
      exact ⟨fun i ↦ (hx i).trans_le (min_le_left _ _), fun i ↦ (hx i).trans_le (min_le_right _ _)⟩)
    (by
      rintro _ ⟨ε, hε, rfl⟩
      exact zero_mem_boxSet hε)
    (by
      rintro _ ⟨ε, hε, rfl⟩
      refine ⟨boxSet (fun i ↦ ε i / 2), ⟨fun i ↦ ε i / 2, fun i ↦ half_pos (hε i), rfl⟩, ?_⟩
      rintro z ⟨x, hx, y, hy, rfl⟩ i
      calc |(toFinsupp (x + y)) i| = |(toFinsupp x) i + (toFinsupp y) i| := rfl
        _ ≤ |(toFinsupp x) i| + |(toFinsupp y) i| := abs_add_le _ _
        _ < ε i / 2 + ε i / 2 := add_lt_add (hx i) (hy i)
        _ = ε i := add_halves (ε i))
    (by
      rintro _ ⟨ε, hε, rfl⟩
      refine ⟨boxSet ε, ⟨ε, hε, rfl⟩, ?_⟩
      intro x hx i
      simpa [abs_neg] using hx i)

theorem filterBasis_def (I : Type*) :
    (filterBasis I).sets = {S : Set (BoxSpace I) | ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ S = boxSet ε} :=
  rfl

/-- Box topology on `BoxSpace I` generated by open coordinate boxes `boxSet ε`. -/
noncomputable instance : TopologicalSpace (BoxSpace I) := (filterBasis I).topology

/-- Addition is continuous in the box topology on `BoxSpace I`. -/
instance : IsTopologicalAddGroup (BoxSpace I) := (filterBasis I).isTopologicalAddGroup

/-- Real scalar multiplication is continuous on finitely supported vectors in the box topology. -/
instance : ContinuousSMul ℝ (BoxSpace I) := by
  classical
  refine ContinuousSMul.of_basis_zero (filterBasis I).nhds_zero_hasBasis ?_ ?_ ?_
  · rintro _ ⟨ε, hε, rfl⟩
    refine ⟨Set.Ioo (-1 : ℝ) 1, Ioo_mem_nhds (by norm_num) (by norm_num),
      boxSet ε, ⟨ε, hε, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, x, hx, rfl⟩ i
    have hr' : |r| < 1 := abs_lt.2 hr
    calc |(toFinsupp (r • x)) i| = |r| * |(toFinsupp x) i| := by
          simp [Finsupp.smul_apply, abs_mul]
      _ ≤ 1 * |(toFinsupp x) i| := mul_le_mul_of_nonneg_right hr'.le (abs_nonneg _)
      _ < ε i := by simpa using hx i
  · rintro c _ ⟨ε, hε, rfl⟩
    let δ : ℝ := max |c| 1
    have hδ : 0 < δ := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨boxSet (fun i ↦ ε i / δ), ⟨fun i ↦ ε i / δ, fun i ↦ div_pos (hε i) hδ, rfl⟩,
      fun x hx i ↦ ?_⟩
    have hc : |c| ≤ δ := le_max_left _ _
    calc |(toFinsupp (c • x)) i| = |c| * |(toFinsupp x) i| := by
          simp [Finsupp.smul_apply, abs_mul]
      _ ≤ δ * |(toFinsupp x) i| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ < δ * (ε i / δ) := mul_lt_mul_of_pos_left (hx i) hδ
      _ = ε i := mul_div_cancel₀ _ hδ.ne'
  · rintro m₀ _ ⟨ε, hε, rfl⟩
    rw [Metric.eventually_nhds_iff]
    let m : I →₀ ℝ := toFinsupp m₀
    by_cases hne : m.support.Nonempty
    · let δ : ℝ := Finset.min' (m.support.image fun i ↦ ε i / (2 * |m i|))
        (Finset.image_nonempty.2 hne)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
        have hm_pos : 0 < |m i| := abs_pos.2 (Finsupp.mem_support_iff.1 hi)
        positivity [hε i]
      refine ⟨δ, hδ_pos, fun {r} hr i ↦ ?_⟩
      change |r * m i| < ε i
      by_cases hi : i ∈ m.support
      · have hle : δ ≤ ε i / (2 * |m i|) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
        have hr' : |r| < ε i / (2 * |m i|) := lt_of_lt_of_le (by simpa [Real.dist_eq] using hr) hle
        have hm_pos : 0 < |m i| := abs_pos.2 (Finsupp.mem_support_iff.1 hi)
        rw [abs_mul]
        calc |r| * |m i| < (ε i / (2 * |m i|)) * |m i| := mul_lt_mul_of_pos_right hr' hm_pos
          _ = ε i / 2 := by field_simp
          _ < ε i := half_lt_self (hε i)
      · have hmi : m i = 0 := Finsupp.notMem_support_iff.1 hi
        simpa [hmi] using hε i
    · refine ⟨1, one_pos, fun {r} _ i ↦ ?_⟩
      have hmi : m i = 0 := by
        by_contra hne0
        exact hne ⟨i, Finsupp.mem_support_iff.2 hne0⟩
      change |r * m i| < ε i
      simpa [hmi] using hε i

/-- `BoxSpace I` is a locally convex real topological vector space. -/
instance : LocallyConvexSpace ℝ (BoxSpace I) :=
  LocallyConvexSpace.ofBasisZero ℝ (BoxSpace I) _ _ (filterBasis I).nhds_zero_hasBasis
    (by
      rintro S hS
      rcases hS with ⟨ε, _, rfl⟩
      exact convex_boxSet ε)

/-- `BoxSpace I` is Hausdorff. -/
instance : T2Space (BoxSpace I) := by
  rw [(filterBasis I).t2Space_iff_sInter_subset rfl]
  intro x hx
  simp only [Set.mem_sInter] at hx
  change x = 0
  have hx_f : toFinsupp x = 0 := by
    ext i
    by_contra hne
    have hpos : 0 < |(toFinsupp x) i| := abs_pos.2 hne
    have hmem : boxSet (fun _ ↦ |(toFinsupp x) i| / 2) ∈ (filterBasis I).sets :=
      ⟨fun _ ↦ |(toFinsupp x) i| / 2, fun _ ↦ half_pos hpos, rfl⟩
    have hlt := hx (boxSet (fun _ ↦ |(toFinsupp x) i| / 2)) hmem i
    linarith
  exact hx_f

/-- Every open coordinate box `boxSet ε` with strictly positive radii is a neighborhood of `0`. -/
theorem boxSet_mem_nhds_zero {ε : I → ℝ} (hε : ∀ i, 0 < ε i) :
    boxSet ε ∈ (𝓝 (0 : BoxSpace I)) :=
  (filterBasis I).mem_nhds_zero (by exact ⟨ε, hε, rfl⟩)

end BoxSpace

end BoxTopology

section CountableFeasibility

private theorem listArcs_aMat_le {I : Type*} {α : I → I → WithBot ℝ}
    (h : IsTriangleClosed α) {V : Type*} (w : V → V → ℝ) (aMat : V → V → ℝ)
    (hV : V → I) (haMat : ∀ u v : V, 0 < w u v → ((aMat u v : ℝ) : WithBot ℝ) = α (hV u) (hV v)) :
    ∀ (l : List V) (hne : l ≠ []), 2 ≤ l.length →
      (∀ e ∈ Digraph.listArcs l, 0 < w e.1 e.2) →
      (((Digraph.listArcs l).map fun e ↦ aMat e.1 e.2).sum : WithBot ℝ) ≤
        α (hV (l.head hne)) (hV (l.getLast hne)) := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons u tl ih =>
    intro hne hlen harcs
    cases tl with
    | nil => simp at hlen
    | cons v rest =>
      cases rest with
      | nil =>
        have huw : 0 < w u v := harcs (u, v) (by simp)
        simp [haMat u v huw]
      | cons z tail =>
        have hsub : ∀ e ∈ Digraph.listArcs (v :: z :: tail), 0 < w e.1 e.2 :=
          fun e he ↦ harcs e (by rw [Digraph.listArcs_cons_cons]; exact List.mem_cons_of_mem _ he)
        have hih := ih (by simp) (by simp) hsub
        have huv : 0 < w u v := harcs (u, v) (by simp)
        rw [Digraph.listArcs_cons_cons, List.map_cons, List.sum_cons, WithBot.coe_add,
          haMat u v huv]
        have hhead_eq : (v :: z :: tail).head (by simp) = v := rfl
        have hlast_eq : (u :: v :: z :: tail).getLast hne =
            (v :: z :: tail).getLast (by simp) := rfl
        rw [hhead_eq] at hih
        rw [List.head_cons, hlast_eq]
        exact (add_le_add_right hih _).trans
          (h.2 (hV u) (hV v) (hV ((v :: z :: tail).getLast (by simp))))

private theorem sum_cycle_arcWeight_mul {V : Type*} [Fintype V] [DecidableEq V]
    (C : Digraph.WeightedCycle V) (aMat : V → V → ℝ) :
    (∑ u : V, ∑ v : V, C.arcWeight u v * aMat u v) =
      C.weight * (C.arcs.map fun e ↦ aMat e.1 e.2).sum := by
  rw [← Fintype.sum_prod_type (f := fun e : V × V ↦ C.arcWeight e.1 e.2 * aMat e.1 e.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun e : V × V ↦ e ∈ C.arcs)]
  have hzero : ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e ↦ ¬ (e ∈ C.arcs)),
      C.arcWeight e.1 e.2 * aMat e.1 e.2 = 0 := Finset.sum_eq_zero fun e he ↦ by
    rw [Digraph.WeightedCycle.arcWeight_of_not_mem C (Finset.mem_filter.1 he).2, zero_mul]
  rw [hzero, add_zero]
  have hfilt : (Finset.univ : Finset (V × V)).filter (fun e ↦ e ∈ C.arcs) = C.arcs.toFinset := by
    ext e; simp
  rw [hfilt, Finset.sum_congr rfl (fun e he ↦ by
    rw [Digraph.WeightedCycle.arcWeight_of_mem C (List.mem_toFinset.1 he)]),
    ← Finset.mul_sum, List.sum_toFinset _ C.arcs_nodup]

private theorem sum_path_arcWeight_mul {V : Type*} [Fintype V] [DecidableEq V]
    (P : Digraph.WeightedPath V) (aMat : V → V → ℝ) :
    (∑ u : V, ∑ v : V, P.arcWeight u v * aMat u v) =
      P.weight * (P.arcs.map fun e ↦ aMat e.1 e.2).sum := by
  rw [← Fintype.sum_prod_type (f := fun e : V × V ↦ P.arcWeight e.1 e.2 * aMat e.1 e.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun e : V × V ↦ e ∈ P.arcs)]
  have hzero : ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e ↦ ¬ (e ∈ P.arcs)),
      P.arcWeight e.1 e.2 * aMat e.1 e.2 = 0 := Finset.sum_eq_zero fun e he ↦ by
    rw [Digraph.WeightedPath.arcWeight_of_not_mem P (Finset.mem_filter.1 he).2, zero_mul]
  rw [hzero, add_zero]
  have hfilt : (Finset.univ : Finset (V × V)).filter (fun e ↦ e ∈ P.arcs) = P.arcs.toFinset := by
    ext e; simp
  rw [hfilt, Finset.sum_congr rfl (fun e he ↦ by
    rw [Digraph.WeightedPath.arcWeight_of_mem P (List.mem_toFinset.1 he)]),
    ← Finset.mul_sum, List.sum_toFinset _ P.arcs_nodup]

private theorem cycle_arc_sum_nonpos {I : Type*} {α : I → I → WithBot ℝ}
    (h : IsTriangleClosed α) {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (aMat : V → V → ℝ) (hV : V → I)
    (haMat : ∀ u v : V, 0 < w u v → ((aMat u v : ℝ) : WithBot ℝ) = α (hV u) (hV v))
    (C : Digraph.WeightedCycle V) (hC_pos : ∀ e ∈ C.arcs, 0 < w e.1 e.2) :
    (∑ u : V, ∑ v : V, C.arcWeight u v * aMat u v) ≤ 0 := by
  have harcs_le : ((C.arcs.map fun e ↦ aMat e.1 e.2).sum : WithBot ℝ) ≤ 0 := by
    rcases hl : C.vertices with _ | ⟨v₀, rest⟩
    · exact absurd hl C.nonempty
    · cases rest with
      | nil =>
        have harcs_eq : C.arcs = [(v₀, v₀)] := by
          rw [Digraph.WeightedCycle.arcs_def]; simp [hl]
        have hv0 : 0 < w v₀ v₀ := hC_pos _ (harcs_eq ▸ List.mem_singleton_self _)
        rw [harcs_eq]
        simpa [haMat v₀ v₀ hv0] using h.1 (hV v₀)
      | cons v₁ tl =>
        have harcs_eq : C.arcs = Digraph.listArcs (v₀ :: v₁ :: tl) ++
            [((v₀ :: v₁ :: tl).getLast (by simp), v₀)] := by
          rw [Digraph.WeightedCycle.arcs_def]; simp [hl]
        have hclose_pos : 0 < w ((v₀ :: v₁ :: tl).getLast (by simp)) v₀ :=
          hC_pos _ (harcs_eq ▸ List.mem_append_right _ (List.mem_singleton_self _))
        have htri := listArcs_aMat_le h w aMat hV haMat (v₀ :: v₁ :: tl) (by simp) (by simp)
          (fun e he ↦ hC_pos e (harcs_eq ▸ List.mem_append_left _ he))
        rw [harcs_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          WithBot.coe_add, haMat _ _ hclose_pos]
        exact ((add_le_add_left htri _).trans
          (h.2 (hV v₀) (hV ((v₀ :: v₁ :: tl).getLast (by simp))) (hV v₀))).trans (h.1 (hV v₀))
  rw [sum_cycle_arcWeight_mul]
  exact mul_nonpos_of_nonneg_of_nonpos C.weight_pos.le (WithBot.coe_le_coe.1 harcs_le)

private theorem box_combination_balance {I : Type*} [DecidableEq I] {α : I → I → WithBot ℝ}
    (s : Finset {e : I × I // α e.1 e.2 ≠ ⊥}) (c : {e : I × I // α e.1 e.2 ≠ ⊥} → ℝ)
    {ε : I → ℝ} (hbox : (∑ e ∈ s, c e • (BoxSpace.single e.1.1 1 - BoxSpace.single e.1.2 1)) ∈
      BoxSpace.boxSet ε)
    (Vfin : Finset I) (hV1 : ∀ e ∈ s, e.1.1 ∈ Vfin) (hV2 : ∀ e ∈ s, e.1.2 ∈ Vfin)
    (v : ↥Vfin) :
    |∑ u : ↥Vfin, (∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e) -
      ∑ u : ↥Vfin, (∑ e ∈ s with e.1.1 = v.1 ∧ e.1.2 = u.1, c e)| ≤ ε v.1 := by
  have hbox_v := hbox v.1
  rw [abs_lt] at hbox_v
  have hout_eq : (∑ u : ↥Vfin, ∑ e ∈ s with e.1.1 = v.1 ∧ e.1.2 = u.1, c e) =
      ∑ e ∈ s with e.1.1 = v.1, c e := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨u, he, hu1, _⟩ ↦ ⟨he, hu1⟩, fun ⟨he, hv1⟩ ↦
        ⟨⟨e.1.2, hV2 e he⟩, he, hv1, rfl⟩⟩
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro e _ h1 h2
      exact hne (Subtype.ext (h1.2.symm.trans h2.2))
  have hin_eq : (∑ u : ↥Vfin, ∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e) =
      ∑ e ∈ s with e.1.2 = v.1, c e := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨u, he, _, hu2⟩ ↦ ⟨he, hu2⟩, fun ⟨he, hv2⟩ ↦
        ⟨⟨e.1.1, hV1 e he⟩, he, rfl, hv2⟩⟩
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro e _ h1 h2
      exact hne (Subtype.ext (h1.1.symm.trans h2.1))
  have heval : (BoxSpace.toFinsupp
      (∑ e ∈ s, c e • (BoxSpace.single e.1.1 1 - BoxSpace.single e.1.2 1))) v.1 =
      (∑ e ∈ s with e.1.1 = v.1, c e) - (∑ e ∈ s with e.1.2 = v.1, c e) := by
    rw [BoxSpace.toFinsupp_sum, Finset.sum_apply']
    have hsub : ∀ e ∈ s,
        (BoxSpace.toFinsupp (c e • (BoxSpace.single e.1.1 1 - BoxSpace.single e.1.2 1))) v.1 =
          (if e.1.1 = v.1 then c e else 0) - (if e.1.2 = v.1 then c e else 0) := fun e _ ↦ by
      rw [BoxSpace.toFinsupp_smul, BoxSpace.toFinsupp_sub, BoxSpace.toFinsupp_single,
        BoxSpace.toFinsupp_single, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
  rw [hout_eq, hin_eq]
  rw [heval] at hbox_v
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem sum_paths_endpoint_bound {V : Type*} [Fintype V] [DecidableEq V]
    (paths : List (Digraph.WeightedPath V)) (aMat : V → V → ℝ) (B : V → ℝ)
    (hB_pos : ∀ v, 0 < B v)
    (hP_bnd : ∀ P ∈ paths, P.weight * aMat P.startVertex P.endVertex ≤
      P.weight * max (B P.startVertex) (B P.endVertex)) :
    (paths.map fun P ↦ P.weight * aMat P.startVertex P.endVertex).sum ≤
      ∑ v : V, ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
        Digraph.WeightedPath.weight).sum * B v := by
  have hlist_le : ∀ (l : List (Digraph.WeightedPath V)) (f g : Digraph.WeightedPath V → ℝ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := fun l f g hfg ↦ by
    induction l with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [hfg x (by simp), ih fun y hy ↦ hfg y (by simp [hy])]
  have h1 : (paths.map fun P ↦ P.weight * aMat P.startVertex P.endVertex).sum ≤
      (paths.map fun P ↦
        (if B P.endVertex ≤ B P.startVertex then P.weight * B P.startVertex
          else P.weight * B P.endVertex)).sum := by
    refine hlist_le paths _ _ fun P hP ↦ ?_
    have hpb := hP_bnd P hP
    split_ifs with hcmp
    · rwa [max_eq_left hcmp] at hpb
    · rwa [max_eq_right (le_of_not_ge hcmp)] at hpb
  have h2_gen : ∀ l : List (Digraph.WeightedPath V),
      (l.map fun P ↦
        (if B P.endVertex ≤ B P.startVertex then P.weight * B P.startVertex
          else P.weight * B P.endVertex)).sum ≤
      ∑ v : V, ((l.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
        Digraph.WeightedPath.weight).sum * B v := by
    intro l
    induction l with
    | nil => simp
    | cons P tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit_v (v : V) :
          ((List.filter (fun Q ↦ decide (Q.startVertex = v ∨ Q.endVertex = v))
            (P :: tl)).map Digraph.WeightedPath.weight).sum * B v =
            (if P.startVertex = v ∨ P.endVertex = v then P.weight * B v else 0) +
              ((List.filter (fun Q ↦ decide (Q.startVertex = v ∨ Q.endVertex = v)) tl).map
                Digraph.WeightedPath.weight).sum * B v := by
        by_cases hv : P.startVertex = v ∨ P.endVertex = v
        · rw [List.filter_cons_of_pos (by simpa using hv)]; simp [hv, add_mul]
        · rw [List.filter_cons_of_neg (by simpa using hv)]; simp [hv]
      simp_rw [hsplit_v, Finset.sum_add_distrib]
      have hnonneg : ∀ v : V, 0 ≤ if P.startVertex = v ∨ P.endVertex = v
          then P.weight * B v else 0 := fun v ↦ by
        split_ifs
        · exact mul_nonneg P.weight_pos.le (hB_pos v).le
        · exact le_rfl
      have hhead_le : (if B P.endVertex ≤ B P.startVertex then P.weight * B P.startVertex
            else P.weight * B P.endVertex) ≤
          ∑ v : V, if P.startVertex = v ∨ P.endVertex = v then P.weight * B v else 0 := by
        split_ifs
        · calc P.weight * B P.startVertex
              = (if P.startVertex = P.startVertex ∨ P.endVertex = P.startVertex
                  then P.weight * B P.startVertex else 0) := by simp
            _ ≤ _ := Finset.single_le_sum (fun v _ ↦ hnonneg v) (Finset.mem_univ _)
        · calc P.weight * B P.endVertex
              = (if P.startVertex = P.endVertex ∨ P.endVertex = P.endVertex
                  then P.weight * B P.endVertex else 0) := by simp
            _ ≤ _ := Finset.single_le_sum (fun v _ ↦ hnonneg v) (Finset.mem_univ _)
      linarith
  exact h1.trans (h2_gen paths)

private theorem sum_half_pow_le_one_fifth {V : Type*} [Fintype V] (idx : V → ℕ)
    (hidx_inj : Function.Injective idx) :
    (∑ v : V, (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (idx v + 1)) ≤ 1 / 5 := by
  let N := (Finset.univ : Finset V).sup idx
  have hgeom : ∀ M : ℕ, (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM => rw [Finset.sum_range_succ, ihM]; ring
  calc (∑ v : V, (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (idx v + 1))
      = ∑ k ∈ (Finset.univ : Finset V).image idx, (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [Finset.sum_image]; intro v₁ _ v₂ _ h12; exact hidx_inj h12
    _ ≤ ∑ k ∈ Finset.range (N + 1), (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hk
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v)))
    _ = (1 / 5 : ℝ) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]
    _ ≤ 1 / 5 := by
          rw [hgeom (N + 1)]
          have hp : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
          linarith

private theorem sum_finset_edge_eq {I : Type*} [DecidableEq I] {α : I → I → WithBot ℝ}
    (s : Finset {e : I × I // α e.1 e.2 ≠ ⊥}) (c : {e : I × I // α e.1 e.2 ≠ ⊥} → ℝ)
    (hc : ∀ ν ∈ s, 0 ≤ c ν)
    (Vfin : Finset I) (hV1 : ∀ e ∈ s, e.1.1 ∈ Vfin) (hV2 : ∀ e ∈ s, e.1.2 ∈ Vfin)
    (aMat : {i : I // i ∈ Vfin} → {i : I // i ∈ Vfin} → ℝ)
    (haMat : ∀ u v, 0 < (∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e) →
      ((aMat u v : ℝ) : WithBot ℝ) = α u.1 v.1) :
    (∑ ν ∈ s, c ν * (α ν.1.1 ν.1.2).unbot ν.2) =
      ∑ u : {i : I // i ∈ Vfin}, ∑ v : {i : I // i ∈ Vfin},
        (∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e) * aMat u v := by
  let V := {i : I // i ∈ Vfin}
  let w : V → V → ℝ := fun u v ↦ ∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e
  have hw_nonneg : ∀ u v : V, 0 ≤ w u v := fun u v ↦
    Finset.sum_nonneg fun e he ↦ hc e (Finset.mem_filter.1 he).1
  have hpart : s = Finset.biUnion (Finset.univ : Finset (V × V))
      (fun uv ↦ s.filter fun e ↦ e.1.1 = uv.1.1 ∧ e.1.2 = uv.2.1) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun he ↦ ⟨(⟨e.1.1, hV1 e he⟩, ⟨e.1.2, hV2 e he⟩), he, rfl, rfl⟩,
      fun ⟨_, he, _⟩ ↦ he⟩
  conv_lhs => rw [hpart, Finset.sum_biUnion (by
    intro uv₁ _ uv₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro e _ h1 h2
    exact hne (Prod.ext (Subtype.ext (h1.1.symm.trans h2.1)) (Subtype.ext (h1.2.symm.trans h2.2))))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hwpos : 0 < w u v
  · have hcoe := haMat u v hwpos
    calc (∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e * (α e.1.1 e.1.2).unbot e.2)
        = ∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e * aMat u v :=
          Finset.sum_congr rfl fun e he ↦ by
            have he' := Finset.mem_filter.1 he
            have hval : (((α e.1.1 e.1.2).unbot e.2 : ℝ) : WithBot ℝ) =
                ((aMat u v : ℝ) : WithBot ℝ) := by
              rw [WithBot.coe_unbot, he'.2.1, he'.2.2, hcoe]
            rw [WithBot.coe_eq_coe.1 hval]
      _ = w u v * aMat u v := (Finset.sum_mul _ _ _).symm
  · have hw0 : w u v = 0 := le_antisymm (not_lt.1 hwpos) (hw_nonneg u v)
    change (∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e * (α e.1.1 e.1.2).unbot e.2) =
      w u v * aMat u v
    rw [hw0, zero_mul]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he' := Finset.mem_filter.1 he
    have hle : c e ≤ w u v :=
      Finset.single_le_sum (fun e' he'' ↦ hc e' (Finset.mem_filter.1 he'').1) he
    have hc0 : c e = 0 := by linarith [hc e he'.1]
    simp [hc0]

private theorem sum_list_arc_mul_eq {V : Type*} [Fintype V] {T : Type*}
    (l : List T) (f : T → V → V → ℝ) (aMat : V → V → ℝ) :
    (∑ u : V, ∑ v : V, (l.map fun t ↦ f t u v).sum * aMat u v) =
      (l.map fun t ↦ ∑ u : V, ∑ v : V, f t u v * aMat u v).sum := by
  induction l with
  | nil => simp
  | cons t tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]

private theorem list_sum_nonpos {l : List ℝ} (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    rw [List.sum_cons]
    exact add_nonpos (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private theorem list_map_sum_le_sum {T : Type*} (l : List T) (f g : T → ℝ)
    (h : ∀ t ∈ l, f t ≤ g t) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons t tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h t List.mem_cons_self) (ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

private theorem hasSolution_of_isTriangleClosed_disjoint {I : Type*}
    {α : I → I → WithBot ℝ} (h : IsTriangleClosed α)
    (idx : I → ℕ) (hidx_inj : Function.Injective idx) (bound : ℕ → ℝ)
    (hbound_pos : ∀ n, 0 < bound n)
    (ha_le_bound : ∀ i j : I, ∀ r : ℝ, α i j = (r : WithBot ℝ) →
      r ≤ bound (max (idx i) (idx j)))
    (s : Finset {e : I × I // α e.1 e.2 ≠ ⊥})
    (c : {e : I × I // α e.1 e.2 ≠ ⊥} → ℝ) (hc : ∀ ν ∈ s, 0 ≤ c ν)
    (hbox : (∑ ν ∈ s, c ν • (BoxSpace.single ν.1.1 1 - BoxSpace.single ν.1.2 1)) ∈
      BoxSpace.boxSet (fun i ↦ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (idx i + 1) / bound (idx i))) :
    (∑ ν ∈ s, c ν * (α ν.1.1 ν.1.2).unbot ν.2) ≤ 1 / 5 := by
  classical
  let ε : I → ℝ := fun i ↦ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (idx i + 1) / bound (idx i)
  let Vfin : Finset I := s.image (fun e ↦ e.1.1) ∪ s.image (fun e ↦ e.1.2)
  let V := ↥Vfin
  let w : V → V → ℝ := fun u v ↦ ∑ e ∈ s with e.1.1 = u.1 ∧ e.1.2 = v.1, c e
  have hw_nonneg : ∀ u v : V, 0 ≤ w u v := fun u v ↦
    Finset.sum_nonneg fun e he ↦ hc e (Finset.mem_filter.1 he).1
  have hw_edge_ne_bot : ∀ u v : V, 0 < w u v → α u.1 v.1 ≠ ⊥ := by
    intro u v hwpos
    have hne_f : (s.filter fun e ↦ e.1.1 = u.1 ∧ e.1.2 = v.1).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : w u v = 0 := by simp [w, hemp]
      linarith
    obtain ⟨e₀, he₀⟩ := hne_f
    have he₀' := Finset.mem_filter.1 he₀
    simpa [he₀'.2.1, he₀'.2.2] using e₀.2
  obtain ⟨w', cycles, hw'_nonneg, hacyc', hw_eq, hbal_eq⟩ :=
    Digraph.exists_acyclic_cycle_peeling w hw_nonneg
  have hbal' : ∀ v : V, |∑ x : V, w' x v - ∑ y : V, w' v y| ≤ ε v.1 := fun v ↦ by
    have hb := box_combination_balance s c hbox Vfin
      (fun e he ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      (fun e he ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) v
    have hbv := hbal_eq v
    rw [abs_le] at hb ⊢; exact ⟨by linarith, by linarith⟩
  obtain ⟨paths, hvalid, hdecomp, _, hpaths_v, _, _⟩ :=
    Digraph.exists_weightedPath_decomposition_of_nearlyBalanced w' hw'_nonneg hacyc'
      (fun v ↦ ε v.1) hbal'
  let aMat : V → V → ℝ := fun u v ↦ (α u.1 v.1).unbotD 0
  have haMat_eq : ∀ u v : V, 0 < w u v → ((aMat u v : ℝ) : WithBot ℝ) = α u.1 v.1 := by
    intro u v hwpos
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 (hw_edge_ne_bot u v hwpos)
    simp [aMat, ← hr]
  have hw'_le_w : ∀ u v : V, w' u v ≤ w u v := fun u v ↦ by
    have hsum_nonneg : 0 ≤ (cycles.map fun C ↦ C.arcWeight u v).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨C, _, rfl⟩ := List.mem_map.1 hx; exact C.arcWeight_nonneg u v
    linarith [hw_eq u v]
  have h_s_eq : (∑ ν ∈ s, c ν * (α ν.1.1 ν.1.2).unbot ν.2) =
      ∑ u : V, ∑ v : V, w u v * aMat u v :=
    sum_finset_edge_eq s c hc Vfin
      (fun e he ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      (fun e he ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
      aMat haMat_eq
  have hcycles_nonpos : (cycles.map fun C ↦ ∑ u : V, ∑ v : V, C.arcWeight u v * aMat u v).sum ≤
      0 := by
    refine list_sum_nonpos fun x hx ↦ ?_
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
    refine cycle_arc_sum_nonpos h w aMat Subtype.val haMat_eq C fun e he ↦ ?_
    have hsum_ge : C.weight ≤ (cycles.map fun C' ↦ C'.arcWeight e.1 e.2).sum :=
      List.single_le_sum (fun y hy ↦ by
        obtain ⟨C', _, rfl⟩ := List.mem_map.1 hy; exact C'.arcWeight_nonneg e.1 e.2) _
        (List.mem_map.2 ⟨C, hC, Digraph.WeightedCycle.arcWeight_of_mem C he⟩)
    linarith [hw_eq e.1 e.2, hw'_nonneg e.1 e.2, C.weight_pos]
  have hP_tri : ∀ P ∈ paths, (((P.arcs.map fun e ↦ aMat e.1 e.2).sum : ℝ) : WithBot ℝ) ≤
      α P.startVertex.1 P.endVertex.1 := fun P hP ↦
    listArcs_aMat_le h w aMat Subtype.val haMat_eq P.vertices P.vertices_ne_nil P.length_ge_two
      fun e he ↦ by
        have hadj : 0 < w' e.1 e.2 := hvalid P hP e he
        linarith [hw'_le_w e.1 e.2]
  have hpaths_le : (paths.map fun P ↦ ∑ u : V, ∑ v : V, P.arcWeight u v * aMat u v).sum ≤
      (paths.map fun P ↦ P.weight * aMat P.startVertex P.endVertex).sum := by
    refine list_map_sum_le_sum paths _ _ fun P hP ↦ ?_
    have hp_tri := hP_tri P hP
    have harcs_le : (P.arcs.map fun e ↦ aMat e.1 e.2).sum ≤ aMat P.startVertex P.endVertex := by
      cases hα : α P.startVertex.1 P.endVertex.1 with
      | bot => rw [hα] at hp_tri; exact absurd hp_tri (not_le.2 (WithBot.bot_lt_coe _))
      | coe r =>
        rw [hα, WithBot.coe_le_coe] at hp_tri
        dsimp [aMat]
        rw [hα, WithBot.unbotD_coe]
        exact hp_tri
    rw [sum_path_arcWeight_mul]
    exact mul_le_mul_of_nonneg_left harcs_le P.weight_pos.le
  have hP_bnd : ∀ P ∈ paths, P.weight * aMat P.startVertex P.endVertex ≤
      P.weight * max (bound (idx P.startVertex.1)) (bound (idx P.endVertex.1)) := by
    intro P hP
    have hp_tri := hP_tri P hP
    have hne_bot : α P.startVertex.1 P.endVertex.1 ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hp_tri; exact not_le.2 (WithBot.bot_lt_coe _) hp_tri
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 hne_bot
    have ha_eq : aMat P.startVertex P.endVertex = r := by simp [aMat, ← hr]
    have hr_le : r ≤ bound (max (idx P.startVertex.1) (idx P.endVertex.1)) :=
      ha_le_bound _ _ r hr.symm
    have hmax_le : bound (max (idx P.startVertex.1) (idx P.endVertex.1)) ≤
        max (bound (idx P.startVertex.1)) (bound (idx P.endVertex.1)) := by
      rcases le_total (idx P.startVertex.1) (idx P.endVertex.1) with hle | hle
      · rw [max_eq_right hle]; exact le_max_right _ _
      · rw [max_eq_left hle]; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left (ha_eq ▸ hr_le.trans hmax_le) P.weight_pos.le
  have hS_le := sum_paths_endpoint_bound paths aMat (fun v : V ↦ bound (idx v.1))
    (fun v ↦ hbound_pos (idx v.1)) hP_bnd
  have hε_bound : (∑ v : V, ((paths.filter fun P ↦ P.startVertex = v ∨ P.endVertex = v).map
      Digraph.WeightedPath.weight).sum * bound (idx v.1)) ≤ (1 / 5 : ℝ) := by
    calc _ ≤ ∑ v : V, ε v.1 * bound (idx v.1) := Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right (hpaths_v v) (hbound_pos (idx v.1)).le
      _ = ∑ v : V, (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (idx v.1 + 1) := Finset.sum_congr rfl fun v _ ↦ by
          dsimp [ε]; have hb := (hbound_pos (idx v.1)).ne'; field_simp
      _ ≤ 1 / 5 := sum_half_pow_le_one_fifth (fun v : V ↦ idx v.1) fun _ _ h12 ↦
          Subtype.ext (hidx_inj h12)
  have hw_split : (∑ u : V, ∑ v : V, w u v * aMat u v) =
      (∑ u : V, ∑ v : V, w' u v * aMat u v) +
        (cycles.map fun C ↦ ∑ u : V, ∑ v : V, C.arcWeight u v * aMat u v).sum := by
    have h1 : ∀ u v : V, w u v * aMat u v =
        w' u v * aMat u v + (cycles.map fun C ↦ C.arcWeight u v).sum * aMat u v := fun u v ↦ by
      rw [hw_eq u v, add_mul]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [sum_list_arc_mul_eq cycles Digraph.WeightedCycle.arcWeight aMat]
  have hw'_split : (∑ u : V, ∑ v : V, w' u v * aMat u v) =
      (paths.map fun P ↦ ∑ u : V, ∑ v : V, P.arcWeight u v * aMat u v).sum := by
    simp_rw [hdecomp]
    exact sum_list_arc_mul_eq paths Digraph.WeightedPath.arcWeight aMat
  rw [h_s_eq, hw_split, hw'_split]
  linarith

/-- **Countable feasibility of triangle-closed difference systems (via Ky Fan, box topology, and
DAG path decomposition).** -/
theorem hasSolution_of_isTriangleClosed_of_countable {I : Type*} [Countable I]
    {α : I → I → WithBot ℝ} (h : IsTriangleClosed α) :
    HasSolution α := by
  classical
  let νIdx := {e : I × I // α e.1 e.2 ≠ ⊥}
  let xVec : νIdx → BoxSpace I := fun e ↦ BoxSpace.single e.1.1 1 - BoxSpace.single e.1.2 1
  let aVal : νIdx → ℝ := fun e ↦ (α e.1.1 e.1.2).unbot e.2
  let enc : Encodable I := Encodable.ofCountable I
  let idx : I → ℕ := @Encodable.encode I enc
  have hidx_inj : Function.Injective idx := @Encodable.encode_injective I enc
  let bound : ℕ → ℝ := fun n ↦
    (Finset.sum (Finset.range (n + 1)) fun a ↦
      Finset.sum (Finset.range (n + 1)) fun b ↦
        max (match (@Encodable.decode I enc a, @Encodable.decode I enc b) with
          | (some i, some j) => match α i j with | ⊥ => 0 | some r => r
          | _ => 0) 0) + 1
  have hbound_pos : ∀ n, 0 < bound n := fun n ↦ by
    dsimp [bound]
    have hs : 0 ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        max (match (@Encodable.decode I enc a, @Encodable.decode I enc b) with
          | (some i, some j) => match α i j with | ⊥ => 0 | some r => r
          | _ => 0) 0 :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ le_max_right _ _
    linarith
  have ha_le_bound : ∀ i j : I, ∀ r : ℝ, α i j = (r : WithBot ℝ) →
      r ≤ bound (max (idx i) (idx j)) := by
    intro i j r hr
    let n := max (idx i) (idx j)
    let f : ℕ → ℕ → ℝ := fun a b ↦
      max (match (@Encodable.decode I enc a, @Encodable.decode I enc b) with
        | (some i', some j') => match α i' j' with | ⊥ => 0 | some r' => r'
        | _ => 0) 0
    have hinner : f (idx i) (idx j) ≤ ∑ b ∈ Finset.range (n + 1), f (idx i) b :=
      Finset.single_le_sum (s := Finset.range (n + 1)) (f := f (idx i))
        (fun b _ ↦ le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right _ _)))
    have houter : (∑ b ∈ Finset.range (n + 1), f (idx i) b) ≤
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), f a b :=
      Finset.single_le_sum (s := Finset.range (n + 1))
        (f := fun a ↦ ∑ b ∈ Finset.range (n + 1), f a b)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_left _ _)))
    have hf_val : r ≤ f (idx i) (idx j) := by
      dsimp [f, idx]; rw [@Encodable.encodek I enc, @Encodable.encodek I enc]; simp [hr]
    change r ≤ (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), f a b) + 1
    linarith
  let ε : I → ℝ := fun i ↦ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (idx i + 1) / bound (idx i)
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ by have hb := hbound_pos (idx i); positivity
  have hky : ∃ f : StrongDual ℝ (BoxSpace I), ∀ e : νIdx, aVal e ≤ f (xVec e) := by
    rw [LocallyConvex.exists_strongDual_le_iff_exists_nhds_disjoint]
    refine ⟨BoxSpace.boxSet ε ×ˢ Set.Ioi (1 / 2 : ℝ),
      prod_mem_nhds (BoxSpace.boxSet_mem_nhds_zero hε_pos)
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      fun s c hc ⟨hbox, hgt⟩ ↦ ?_⟩
    change (1 / 2 : ℝ) < ∑ ν ∈ s, c ν * aVal ν at hgt
    have hle := hasSolution_of_isTriangleClosed_disjoint h idx hidx_inj bound hbound_pos
      ha_le_bound s c hc hbox
    linarith
  obtain ⟨f, hf⟩ := hky
  refine ⟨fun i ↦ f (BoxSpace.single i 1), fun i j ↦ ?_⟩
  cases hij : α i j with
  | bot => exact bot_le
  | coe r =>
    have hfe := hf ⟨(i, j), by simp [hij]⟩
    have ha : aVal ⟨(i, j), by simp [hij]⟩ = r := by change ((α i j).unbot _) = r; simp [hij]
    have hx : xVec ⟨(i, j), by simp [hij]⟩ = BoxSpace.single i 1 - BoxSpace.single j 1 := rfl
    rw [ha, hx, map_sub] at hfe
    exact WithBot.coe_le_coe.2 hfe

/-- **Countable Rockafellar-type feasibility characterization for difference-inequality
systems.** -/
theorem hasSolution_iff_isPathBounded_of_countable {I : Type*} [Countable I]
    (α : I → I → WithBot ℝ) :
    HasSolution α ↔ IsPathBounded α := by
  refine ⟨HasSolution.isPathBounded, fun hpb ↦ ?_⟩
  rw [← hasSolution_pathClosure_iff hpb]
  exact hasSolution_of_isTriangleClosed_of_countable (isTriangleClosed_pathClosure hpb)

end CountableFeasibility

section BasepointAndSingleClass

/-- **Arbitrary-cardinality solvability from a universal outgoing basepoint**: if `α` is
triangle-closed and some `i₀ : I` reaches every `i : I` with finite weight `α i₀ i ≠ ⊥`,
then `x i := -(α i₀ i).unbot` solves the system on arbitrary (possibly uncountable) `I`. -/
theorem hasSolution_of_isTriangleClosed_of_forall_ne_bot_left {I : Type*}
    {α : I → I → WithBot ℝ} (h : IsTriangleClosed α) (i₀ : I)
    (hconn : ∀ i : I, α i₀ i ≠ ⊥) :
    HasSolution α := by
  refine ⟨fun i ↦ -((α i₀ i).unbot (hconn i)), fun i j ↦ ?_⟩
  have htri := h.2 i₀ i j
  cases hij : α i j with
  | bot => exact bot_le
  | coe r =>
    have hi : (( (α i₀ i).unbot (hconn i) : ℝ) : WithBot ℝ) = α i₀ i := WithBot.coe_unbot _ _
    have hj : (( (α i₀ j).unbot (hconn j) : ℝ) : WithBot ℝ) = α i₀ j := WithBot.coe_unbot _ _
    rw [hij, ← hi, ← hj, ← WithBot.coe_add, WithBot.coe_le_coe] at htri
    rw [WithBot.coe_le_coe]
    linarith

/-- **Arbitrary-cardinality solvability from a universal incoming basepoint**: if `α` is
triangle-closed and every `i : I` reaches some `i₀ : I` with finite weight `α i i₀ ≠ ⊥`,
then `x i := (α i i₀).unbot` solves the system on arbitrary (possibly uncountable) `I`. -/
theorem hasSolution_of_isTriangleClosed_of_forall_ne_bot_right {I : Type*}
    {α : I → I → WithBot ℝ} (h : IsTriangleClosed α) (i₀ : I)
    (hconn : ∀ i : I, α i i₀ ≠ ⊥) :
    HasSolution α := by
  refine ⟨fun i ↦ (α i i₀).unbot (hconn i), fun i j ↦ ?_⟩
  have htri := h.2 i j i₀
  cases hij : α i j with
  | bot => exact bot_le
  | coe r =>
    have hi : (( (α i i₀).unbot (hconn i) : ℝ) : WithBot ℝ) = α i i₀ := WithBot.coe_unbot _ _
    have hj : (( (α j i₀).unbot (hconn j) : ℝ) : WithBot ℝ) = α j i₀ := WithBot.coe_unbot _ _
    rw [hij, ← hi, ← hj, ← WithBot.coe_add, WithBot.coe_le_coe] at htri
    rw [WithBot.coe_le_coe]
    linarith

/-- **Arbitrary-cardinality solvability for single-class path-bounded systems**: if `α` is
path-bounded and every pair `(i, j)` is finitely path-connected (in particular, if the digraph
of finite entries has a single bidirectional strongly connected component), then `α` admits a
real solution without any countability hypothesis. -/
theorem hasSolution_of_isPathBounded_of_forall_finite_path {I : Type*}
    {α : I → I → WithBot ℝ} (hpb : IsPathBounded α)
    (hconn : ∀ i j : I, ∃ (m : ℕ) (p : Fin (m + 1) → I),
      1 ≤ m ∧ p 0 = i ∧ p (Fin.last m) = j ∧ pathSum α p ≠ ⊥) :
    HasSolution α := by
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    rw [← hasSolution_pathClosure_iff hpb]
    refine hasSolution_of_isTriangleClosed_of_forall_ne_bot_left
      (isTriangleClosed_pathClosure hpb) i₀ fun i ↦ ?_
    obtain ⟨m, p, hm, hp0, hpm, hne⟩ := hconn i₀ i
    have hle := pathSum_le_pathClosure hpb hm p
    rw [hp0, hpm] at hle
    intro hbot
    rw [hbot] at hle
    exact hne (le_bot_iff.1 hle)
  · refine ⟨fun i ↦ absurd ⟨i⟩ hI, fun i ↦ absurd ⟨i⟩ hI⟩

end BasepointAndSingleClass

section Counterexample

/-- Explicit uncountable index type `I = (ℕ → ℝ) ⊕ ℕ` witnessing that countable feasibility fails
without countability. -/
private abbrev UncountableIdx := (ℕ → ℝ) ⊕ ℕ

private noncomputable def counterexampleMatrix : UncountableIdx → UncountableIdx → WithBot ℝ
  | Sum.inl f, Sum.inr n => ((f n : ℝ) : WithBot ℝ)
  | Sum.inl f, Sum.inl g => by
      classical
      exact if f = g then 0 else ⊥
  | Sum.inr m, Sum.inr n => if m = n then 0 else ⊥
  | Sum.inr _, Sum.inl _ => ⊥

private theorem counterexampleMatrix_isTriangleClosed :
    IsTriangleClosed counterexampleMatrix := by
  classical
  constructor
  · intro i
    cases i <;> simp [counterexampleMatrix]
  · intro i k j
    cases i with
    | inl f =>
      cases k with
      | inl g =>
        by_cases hfg : f = g
        · subst hfg; simp [counterexampleMatrix]
        · have hbot : counterexampleMatrix (Sum.inl f) (Sum.inl g) = ⊥ := by
            simp [counterexampleMatrix, hfg]
          rw [hbot]
          exact le_trans (by simp) bot_le
      | inr n =>
        cases j with
        | inl _ => simp [counterexampleMatrix]
        | inr m =>
          by_cases hnm : n = m
          · subst hnm; simp [counterexampleMatrix]
          · simp [counterexampleMatrix, hnm]
    | inr m =>
      cases k with
      | inl _ => simp [counterexampleMatrix]
      | inr n =>
        cases j with
        | inl _ => simp [counterexampleMatrix]
        | inr p =>
          by_cases hmn : m = n
          · subst hmn; simp [counterexampleMatrix]
          · simp [counterexampleMatrix, hmn]

private theorem counterexampleMatrix_diag_eq_zero (i : UncountableIdx) :
    counterexampleMatrix i i = 0 := by
  classical
  cases i <;> simp [counterexampleMatrix]

private theorem not_hasSolution_counterexampleMatrix :
    ¬ HasSolution counterexampleMatrix := by
  rintro ⟨x, hx⟩
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) - x (Sum.inr n)
  have hle : ∀ n : ℕ, (n : ℝ) ≤ x (Sum.inl f) := by
    intro n
    have h := hx (Sum.inl f) (Sum.inr n)
    change ((f n : ℝ) : WithBot ℝ) ≤ ((x (Sum.inl f) - x (Sum.inr n) : ℝ) : WithBot ℝ) at h
    rw [WithBot.coe_le_coe] at h
    have hf : f n = (n : ℝ) - x (Sum.inr n) := rfl
    rw [hf] at h
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (x (Sum.inl f))
  linarith [hle N]

/-- **Uncountable obstruction to real difference-system solvability.**
There exists an index type `I` (`(ℕ → ℝ) ⊕ ℕ`) and a matrix `α : I → I → WithBot ℝ` with
`α i i = 0` for all `i`, `IsTriangleClosed α` (hence `IsPathBounded α`), such that
`¬ HasSolution α`. -/
theorem exists_uncountable_isTriangleClosed_not_hasSolution :
    ∃ (I : Type) (α : I → I → WithBot ℝ),
      (∀ i, α i i = 0) ∧ IsTriangleClosed α ∧ IsPathBounded α ∧ ¬ HasSolution α :=
  ⟨(ℕ → ℝ) ⊕ ℕ, counterexampleMatrix, counterexampleMatrix_diag_eq_zero,
    counterexampleMatrix_isTriangleClosed, counterexampleMatrix_isTriangleClosed.isPathBounded,
    not_hasSolution_counterexampleMatrix⟩

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 2`:
1. A solvable triangle-closed matrix `α` (`α 0 1 = 1`, `α 1 0 = -2`, `0` on the diagonal)
   satisfying `IsTriangleClosed α ∧ IsPathBounded α ∧ HasSolution α`.
2. A positive-cycle matrix `β` (`β 0 1 = 1`, `β 1 0 = 1`) satisfying
   `¬ IsTriangleClosed β ∧ ¬ IsPathBounded β ∧ ¬ HasSolution β`. -/
theorem exists_nontrivial_differenceSystem_witnesses :
    (∃ α : Fin 2 → Fin 2 → WithBot ℝ,
      IsTriangleClosed α ∧ IsPathBounded α ∧ HasSolution α) ∧
    (∃ β : Fin 2 → Fin 2 → WithBot ℝ,
      ¬ IsTriangleClosed β ∧ ¬ IsPathBounded β ∧ ¬ HasSolution β) := by
  let α : Fin 2 → Fin 2 → WithBot ℝ := fun i j ↦
    if i = j then 0 else if i = 0 ∧ j = 1 then 1 else ((-2 : ℝ) : WithBot ℝ)
  let β : Fin 2 → Fin 2 → WithBot ℝ := fun i j ↦ if i = j then 0 else 1
  constructor
  · have htri : IsTriangleClosed α := by
      refine ⟨fun i ↦ by fin_cases i <;> simp [α], fun i k j ↦ ?_⟩
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp only [α, Fin.reduceFinMk,
        zero_ne_one, ↓reduceIte, one_ne_zero, and_self, add_zero, zero_add, le_refl]
      · suffices (((1 + (-2 : ℝ) : ℝ) : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ)) by
          simpa using this
        exact WithBot.coe_le_coe.2 (by norm_num)
      · suffices ((((-2 : ℝ) + 1 : ℝ) : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ)) by
          simpa using this
        exact WithBot.coe_le_coe.2 (by norm_num)
    have hsol : HasSolution α := ⟨![1, 0], fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [α]⟩
    exact ⟨α, htri, htri.isPathBounded, hsol⟩
  · refine ⟨β, ?_, ?_, ?_⟩
    · intro htri
      have h2 := htri.2 0 1 0
      simp [β] at h2
      norm_cast at h2
    · intro hpb
      obtain ⟨M, hM⟩ := hpb 0 0
      obtain ⟨N, hN⟩ := exists_nat_gt M
      have hloop : ∀ k : ℕ, 1 ≤ k → ∃ (n : ℕ) (p : Fin (n + 1) → Fin 2),
          1 ≤ n ∧ p 0 = 0 ∧ p (Fin.last n) = 0 ∧
            pathSum β p = (((2 * k : ℕ) : ℝ) : WithBot ℝ) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with rfl | hk'
          · refine ⟨2, ![0, 1, 0], by norm_num, rfl, rfl, ?_⟩
            rw [pathSum_def, Fin.sum_univ_two]
            simp [β]
            norm_cast
          · obtain ⟨n, q, hn, hq0, hqn, hsum⟩ := ih hk'
            refine ⟨n + 2, concatPath q ![0, 1, 0], by omega, ?_, ?_, ?_⟩
            · rw [concatPath_zero, hq0]
            · rw [concatPath_last (by norm_num)]; rfl
            · rw [pathSum_concatPath β q ![0, 1, 0] hqn, hsum]
              have hstep : pathSum β (![0, 1, 0] : Fin 3 → Fin 2) = ((2 : ℝ) : WithBot ℝ) := by
                rw [pathSum_def, Fin.sum_univ_two]; simp [β]; norm_cast
              rw [hstep, ← WithBot.coe_add, WithBot.coe_eq_coe]
              push_cast; ring
      obtain ⟨n, p, hn, hp0, hpn, hsum⟩ := hloop (max N 1) (le_max_right _ _)
      have hle := hM n p hn hp0 hpn
      rw [hsum, WithBot.coe_le_coe] at hle
      have hN' : M < (2 * max N 1 : ℕ) := by
        have : (N : ℝ) ≤ (2 * max N 1 : ℕ) := by exact_mod_cast by omega
        linarith
      linarith
    · rintro ⟨x, hx⟩
      have h01 := hx 0 1
      have h10 := hx 1 0
      simp only [β, Fin.isValue, Fin.reduceEq, ↓reduceIte, ← WithBot.coe_one,
        WithBot.coe_le_coe] at h01 h10
      linarith

end Counterexample

end DifferenceSystem
