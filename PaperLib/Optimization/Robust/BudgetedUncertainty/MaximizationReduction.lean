module

public import PaperLib.Optimization.Robust.BudgetedUncertainty.DiscreteReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lee--Kwon Discrete Maximization Reduction for Budgeted Uncertainty

Combinatorial maximization reduction for Lee--Kwon (2014) Step-2 threshold reformulation of
discrete budgeted uncertainty problems, proved under standard Lean axioms:

1. **Maximization subproblem objective and value (`PaperLib.Optimization.leeKwonMaxSubprobObj`,
   `PaperLib.Optimization.leeKwonMaxSubprobVal`)**: threshold-indexed surrogate objective,
   subtraction identity (`PaperLib.Optimization.leeKwonMaxSubprobObj_eq_sub`), terminal
   simplification at `k = m` (`PaperLib.Optimization.leeKwonMaxSubprobObj_last`), and set supremum
   `PaperLib.Optimization.leeKwonMaxSubprobVal`.
2. **Upper bound via Bertsimas--Sim weak duality**: pointwise bound
   (`PaperLib.Optimization.leeKwonMaxSubprobObj_le_sub_discreteBudgetMax`) and supremum bound
   (`PaperLib.Optimization.leeKwonMaxSubprobVal_le_sSup`).
3. **Lee--Kwon index-set attainment and exact maximization reduction**: pointwise attainment over
   `PaperLib.Optimization.leeKwonIndices`
   (`PaperLib.Optimization.exists_mem_leeKwonIndices_le_leeKwonMaxSubprobObj`) and exact supremum
   equivalence (`PaperLib.Optimization.sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices`).

## Main definitions

- `PaperLib.Optimization.leeKwonMaxSubprobObj`: threshold-indexed maximization subproblem
  objective.
- `PaperLib.Optimization.leeKwonMaxSubprobVal`: supremum of `leeKwonMaxSubprobObj` over a feasible
  set.

## Main results

- `PaperLib.Optimization.leeKwonMaxSubprobObj_def`,
  `PaperLib.Optimization.leeKwonMaxSubprobObj_apply`,
  `PaperLib.Optimization.leeKwonMaxSubprobObj_eq_sub`,
  `PaperLib.Optimization.leeKwonMaxSubprobObj_last`,
  `PaperLib.Optimization.leeKwonMaxSubprobVal_def`.
- `PaperLib.Optimization.leeKwonMaxSubprobObj_le_sub_discreteBudgetMax`,
  `PaperLib.Optimization.leeKwonMaxSubprobVal_le_sSup`,
  `PaperLib.Optimization.exists_mem_leeKwonIndices_le_leeKwonMaxSubprobObj`,
  `PaperLib.Optimization.sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices`.

## References

- D. Bertsimas and M. Sim, *Robust discrete optimization and network flows*, Mathematical
  Programming 98 (2003), 49--71, DOI:10.1007/s10107-003-0396-4.
- T. Lee and C. Kwon, *A short note on the robust combinatorial optimization problems with
  cardinality constrained uncertainty*, Computers & Operations Research 44 (2014), 1--4,
  DOI:10.1016/j.cor.2013.10.008.
-/

public section

open Optimization (IsBinary isBinary_iff)

namespace PaperLib.Optimization

/-! ### Maximization subproblem objective and value -/

section MaxSubproblem

/-- Threshold-indexed maximization subproblem objective for Lee--Kwon discrete budgeted
uncertainty reduction:
`-(Γ : ℝ) * w k + (f₀ y - ∑ i : Fin m, (if i.val < k.val then w i.castSucc - w k else 0) * l y i)`.
-/
@[expose] def leeKwonMaxSubprobObj {α : Type*} (m : ℕ) (f₀ : α → ℝ) (w : Fin (m + 1) → ℝ)
    (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) (y : α) : ℝ :=
  -(Γ : ℝ) * w k + (f₀ y - ∑ i : Fin m,
    (if i.val < k.val then w i.castSucc - w k else 0) * l y i)

lemma leeKwonMaxSubprobObj_def {α : Type*} (m : ℕ) (f₀ : α → ℝ) (w : Fin (m + 1) → ℝ)
    (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) :
    leeKwonMaxSubprobObj m f₀ w l Γ k = fun y ↦ -(Γ : ℝ) * w k + (f₀ y - ∑ i : Fin m,
      (if i.val < k.val then w i.castSucc - w k else 0) * l y i) := rfl

@[grind =]
lemma leeKwonMaxSubprobObj_apply {α : Type*} (m : ℕ) (f₀ : α → ℝ) (w : Fin (m + 1) → ℝ)
    (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) (y : α) :
    leeKwonMaxSubprobObj m f₀ w l Γ k y = -(Γ : ℝ) * w k + (f₀ y - ∑ i : Fin m,
      (if i.val < k.val then w i.castSucc - w k else 0) * l y i) := rfl

/-- Subtraction form of `leeKwonMaxSubprobObj`, grouping the positive dual penalty together. -/
theorem leeKwonMaxSubprobObj_eq_sub {α : Type*} {m : ℕ} {f₀ : α → ℝ} {w : Fin (m + 1) → ℝ}
    {l : α → Fin m → ℝ} {Γ : ℕ} {k : Fin (m + 1)} {y : α} :
    leeKwonMaxSubprobObj m f₀ w l Γ k y =
      f₀ y - ((Γ : ℝ) * w k + ∑ i : Fin m,
        (if i.val < k.val then w i.castSucc - w k else 0) * l y i) := by
  rw [leeKwonMaxSubprobObj_apply]
  ring

/-- At the terminal index `⟨m, Nat.lt_succ_self m⟩` where `w ⟨m, ...⟩ = 0`, `leeKwonMaxSubprobObj`
simplifies to `f₀ y - ∑ i : Fin m, w i.castSucc * l y i`. -/
theorem leeKwonMaxSubprobObj_last {α : Type*} {m : ℕ} {f₀ : α → ℝ} {w : Fin (m + 1) → ℝ}
    (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0) {l : α → Fin m → ℝ} {Γ : ℕ} {y : α} :
    leeKwonMaxSubprobObj m f₀ w l Γ ⟨m, Nat.lt_succ_self m⟩ y =
      f₀ y - ∑ i : Fin m, w i.castSucc * l y i := by
  rw [leeKwonMaxSubprobObj_apply, hwm]
  simp

/-- Supremum of `leeKwonMaxSubprobObj m f₀ w l Γ k` over a feasible set `Y : Set α`. -/
@[expose] noncomputable def leeKwonMaxSubprobVal {α : Type*} (m : ℕ) (Y : Set α) (f₀ : α → ℝ)
    (w : Fin (m + 1) → ℝ) (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) : ℝ :=
  sSup (leeKwonMaxSubprobObj m f₀ w l Γ k '' Y)

lemma leeKwonMaxSubprobVal_def {α : Type*} (m : ℕ) (Y : Set α) (f₀ : α → ℝ)
    (w : Fin (m + 1) → ℝ) (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) :
    leeKwonMaxSubprobVal m Y f₀ w l Γ k = sSup (leeKwonMaxSubprobObj m f₀ w l Γ k '' Y) := rfl

end MaxSubproblem

/-! ### Weak duality upper bound and exact Lee--Kwon maximization reduction -/

section MaxReduction

/-- Pointwise upper bound via Bertsimas--Sim weak duality and polytope equivalence: for antitone
weights `w` with `w m = 0` and binary indicators `l y`, every threshold objective
`leeKwonMaxSubprobObj ... k y` is at most
`f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i)`. -/
theorem leeKwonMaxSubprobObj_le_sub_discreteBudgetMax {α : Type*} {m : ℕ} (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} {y : α} (hy : ∀ i, IsBinary (l y i)) (Γ : ℕ) (k : Fin (m + 1)) :
    leeKwonMaxSubprobObj m f₀ w l Γ k y ≤
      f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i) := by
  let a : Fin m → ℝ := fun i ↦ w i.castSucc * l y i
  let q : Fin m → ℝ := fun i ↦ (if i.val < k.val then w i.castSucc - w k else 0) * l y i
  have hwk_nonneg : 0 ≤ w k := by
    simpa [hwm] using hw (show k ≤ ⟨m, Nat.lt_succ_self m⟩ from Fin.le_last k)
  have hdual : IsBertsimasSimDualFeasible a (w k) q := by
    rw [isBertsimasSimDualFeasible_iff]
    refine ⟨hwk_nonneg, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hik : i.val < k.val
      · have hle : i.castSucc ≤ k := Fin.le_def.mpr (by simpa [Fin.val_castSucc] using hik.le)
        simp only [q, hik, ↓reduceIte]
        exact mul_nonneg (sub_nonneg.mpr (hw hle)) (hy i).nonneg
      · simp [q, hik]
    · by_cases hik : i.val < k.val
      · simp only [a, q, hik, ↓reduceIte]
        rcases (isBinary_iff (l y i)).mp (hy i) with h | h
        · simpa [h] using hwk_nonneg
        · simp [h]
      · have hle : k ≤ i.castSucc :=
          Fin.le_def.mpr (by simpa [Fin.val_castSucc] using Nat.le_of_not_lt hik)
        simp only [a, q, hik, ↓reduceIte, zero_mul, add_zero]
        rcases (isBinary_iff (l y i)).mp (hy i) with h | h
        · simpa [h] using hwk_nonneg
        · simpa [h] using hw hle
  have hpoly_ne : (budgetPolytope (Fin m) (Γ : ℝ)).Nonempty :=
    budgetPolytope_nonempty_iff.mpr (Nat.cast_nonneg Γ)
  have hdisc_le : discreteBudgetMax Γ a ≤ (Γ : ℝ) * w k + ∑ i : Fin m, q i := by
    rw [discreteBudgetMax_eq_sSup_budgetPolytope]
    refine csSup_le (hpoly_ne.image _) ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact bertsimasSim_weak_duality hδ hdual
  rw [leeKwonMaxSubprobObj_eq_sub]
  exact sub_le_sub_left hdisc_le (f₀ y)

/-- Supremum upper bound: under nonemptiness, antitonicity with `w m = 0`, binary indicators on `Y`,
and upper boundedness of the exact objective on `Y`, every `leeKwonMaxSubprobVal` is at most the
exact robust maximization supremum. -/
theorem leeKwonMaxSubprobVal_le_sSup {α : Type*} {m : ℕ} {Y : Set α} (hY : Y.Nonempty)
    (f₀ : α → ℝ) {w : Fin (m + 1) → ℝ} (hw : Antitone w) (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} (hl : ∀ y ∈ Y, ∀ i, IsBinary (l y i)) (Γ : ℕ) (k : Fin (m + 1))
    (hbdd : BddAbove ((fun y ↦ f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i)) '' Y)) :
    leeKwonMaxSubprobVal m Y f₀ w l Γ k ≤
      sSup ((fun y ↦ f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i)) '' Y) := by
  rw [leeKwonMaxSubprobVal_def]
  refine csSup_le (hY.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (leeKwonMaxSubprobObj_le_sub_discreteBudgetMax f₀ hw hwm (hl y hy) Γ k).trans
    (le_csSup hbdd ⟨y, hy, rfl⟩)

/-- Pointwise attainment on `leeKwonIndices m Γ`: derived from
`PaperLib.Optimization.iInf_leeKwonSubproblem_eq` on `({()} : Set Unit)` and finite minimum
extraction over `leeKwonIndices m Γ`. -/
theorem exists_mem_leeKwonIndices_le_leeKwonMaxSubprobObj {α : Type*} {m : ℕ} (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} {y : α} (hy : ∀ i, IsBinary (l y i)) (Γ : ℕ) :
    ∃ k ∈ leeKwonIndices m Γ,
      f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i) ≤
        leeKwonMaxSubprobObj m f₀ w l Γ k y := by
  let X : Set Unit := {()}
  let fZero : Unit → ℝ := fun _ ↦ 0
  let lUnit : Unit → Fin m → ℝ := fun _ ↦ l y
  have hlUnit : ∀ x ∈ X, ∀ i, IsBinary (lUnit x i) := fun _ _ ↦ hy
  have hEq := iInf_leeKwonSubproblem_eq m X fZero hw hwm hlUnit Γ
  let g : Fin (m + 1) → ℝ := fun k ↦
    (Γ : ℝ) * w k + ∑ i : Fin m, (if i.val < k.val then w i.castSucc - w k else 0) * l y i
  have hsub : ∀ k : Fin (m + 1), leeKwonSubproblem m X fZero w lUnit Γ k = (g k : EReal) :=
    fun k ↦ by
    rw [leeKwonSubproblem_eq_iInf]
    simp [X, fZero, lUnit, g]
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf' (leeKwonIndices_nonempty m Γ) g
  have hk₀_le_ereal : (g k₀ : EReal) ≤ ⨅ k ∈ leeKwonIndices m Γ, (g k : EReal) :=
    le_iInf₂ fun k hk ↦ EReal.coe_le_coe_iff.mpr (hk₀_eq ▸ Finset.inf'_le g hk)
  have hrhs : (⨅ x ∈ X, ((fZero x + discreteBudgetMax Γ (fun i ↦ w i.castSucc * lUnit x i) : ℝ) :
      EReal)) = (discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i) : EReal) := by
    simp [X, fZero, lUnit]
  have hgk₀_le : g k₀ ≤ discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i) := by
    rw [← EReal.coe_le_coe_iff, ← hrhs, ← hEq]
    simpa [hsub] using hk₀_le_ereal
  refine ⟨k₀, hk₀_mem, ?_⟩
  rw [leeKwonMaxSubprobObj_eq_sub]
  exact sub_le_sub_left hgk₀_le (f₀ y)

/-- **Lee--Kwon discrete maximization reduction theorem**: for any nonempty feasible set `Y`,
nominal objective `f₀`, antitone weights `w` with `w m = 0`, binary indicators `l` on `Y`, and
integer budget `Γ`, maximizing `f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i)` over
`Y` equals the maximum over `k ∈ leeKwonIndices m Γ` of `leeKwonMaxSubprobVal m Y f₀ w l Γ k`. -/
theorem sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices {α : Type*} {m : ℕ} {Y : Set α}
    (hY : Y.Nonempty) (f₀ : α → ℝ) {w : Fin (m + 1) → ℝ} (hw : Antitone w)
    (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0) {l : α → Fin m → ℝ} (hl : ∀ y ∈ Y, ∀ i, IsBinary (l y i))
    (Γ : ℕ) (hbdd : ∀ k ∈ leeKwonIndices m Γ, BddAbove (leeKwonMaxSubprobObj m f₀ w l Γ k '' Y)) :
    sSup ((fun y ↦ f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i)) '' Y) =
      (leeKwonIndices m Γ).sup' (leeKwonIndices_nonempty m Γ) fun k ↦
        leeKwonMaxSubprobVal m Y f₀ w l Γ k := by
  let R : ℝ :=
    (leeKwonIndices m Γ).sup' (leeKwonIndices_nonempty m Γ) fun k ↦
      leeKwonMaxSubprobVal m Y f₀ w l Γ k
  have hpt : ∀ y ∈ Y, f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i) ≤ R := by
    intro y hy
    obtain ⟨k, hk_mem, hk_le⟩ :=
      exists_mem_leeKwonIndices_le_leeKwonMaxSubprobObj f₀ hw hwm (hl y hy) Γ
    exact hk_le.trans ((le_csSup (hbdd k hk_mem) ⟨y, hy, rfl⟩).trans
      (Finset.le_sup' (fun j ↦ leeKwonMaxSubprobVal m Y f₀ w l Γ j) hk_mem))
  have hbdd_obj :
      BddAbove ((fun y ↦ f₀ y - discreteBudgetMax Γ (fun i ↦ w i.castSucc * l y i)) '' Y) :=
    ⟨R, by rintro _ ⟨y, hy, rfl⟩; exact hpt y hy⟩
  refine le_antisymm (csSup_le (hY.image _) ?_) (Finset.sup'_le _ _ fun k _ ↦ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact hpt y hy
  · exact leeKwonMaxSubprobVal_le_sSup hY f₀ hw hwm hl Γ k hbdd_obj

end MaxReduction

/-! ### Non-vacuity and sharpness witnesses -/

section MaxReductionWitnesses

private lemma discreteBudgetMax_one_eq_max {ι : Type*} [Fintype ι] {w : ι → ℝ} {i₀ : ι}
    (hmax : ∀ i : ι, w i ≤ w i₀) (hnonneg : 0 ≤ w i₀) : discreteBudgetMax 1 w = w i₀ := by
  refine le_antisymm (discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (by simpa using sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {i₀}) (by simp))
  rw [Finset.card_le_one] at hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hnonneg
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hS b hb a ha⟩,
      Finset.sum_singleton]
    exact hmax a

/-- Non-vacuity witness on `Fin 3` (`m = 3`, `Γ = 1`, `w = ![5, 2, 1, 0]`): verifies
`card_leeKwonIndices = 2`, distinct feasible objectives, and exact maximization reduction to `6`. -/
private theorem fin3_leeKwonMaxReduction_witness :
    let w : Fin 4 → ℝ := ![5, 2, 1, 0]
    let f₀ : Fin 2 → ℝ := ![10, 8]
    let l : Fin 2 → Fin 3 → ℝ := ![![1, 1, 0], ![0, 1, 1]]
    Antitone w ∧ w ⟨3, Nat.lt_succ_self 3⟩ = 0 ∧
      (∀ y ∈ (Set.univ : Set (Fin 2)), ∀ i, IsBinary (l y i)) ∧
      (leeKwonIndices 3 1).card = 2 ∧
      sSup ((fun y ↦ f₀ y - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l y i)) ''
        (Set.univ : Set (Fin 2))) = 6 ∧
      ((leeKwonIndices 3 1).sup' (leeKwonIndices_nonempty 3 1) fun k ↦
        leeKwonMaxSubprobVal 3 (Set.univ : Set (Fin 2)) f₀ w l 1 k) = 6 := by
  intro w f₀ l
  have hw : Antitone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [w]
  have hwm : w ⟨3, Nat.lt_succ_self 3⟩ = 0 := by norm_num [w]
  have hl : ∀ y ∈ (Set.univ : Set (Fin 2)), ∀ i : Fin 3, IsBinary (l y i) := fun y _ i ↦ by
    fin_cases y <;> fin_cases i <;> simp [l]
  have hcard : (leeKwonIndices 3 1).card = 2 := by
    simpa using card_leeKwonIndices (m := 3) (by decide)
  have hdisc0 : discreteBudgetMax 1 (fun i : Fin 3 ↦ w i.castSucc * l 0 i) = 5 := by
    simpa [w, l] using discreteBudgetMax_one_eq_max
      (w := fun i : Fin 3 ↦ w i.castSucc * l 0 i) (i₀ := 0)
      (fun i ↦ by fin_cases i <;> norm_num [w, l]) (by norm_num [w, l])
  have hdisc1 : discreteBudgetMax 1 (fun i : Fin 3 ↦ w i.castSucc * l 1 i) = 2 := by
    simpa [w, l] using discreteBudgetMax_one_eq_max
      (w := fun i : Fin 3 ↦ w i.castSucc * l 1 i) (i₀ := 1)
      (fun i ↦ by fin_cases i <;> norm_num [w, l]) (by norm_num [w, l])
  have hsSup : sSup ((fun y ↦ f₀ y - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l y i)) ''
      (Set.univ : Set (Fin 2))) = 6 := by
    refine IsGreatest.csSup_eq ⟨⟨1, Set.mem_univ 1, by dsimp only; rw [hdisc1]; norm_num [f₀]⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    fin_cases y
    · change f₀ 0 - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l 0 i) ≤ 6
      rw [hdisc0]; norm_num [f₀]
    · change f₀ 1 - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l 1 i) ≤ 6
      rw [hdisc1]; norm_num [f₀]
  have hbdd : ∀ k ∈ leeKwonIndices 3 1,
      BddAbove (leeKwonMaxSubprobObj 3 f₀ w l 1 k '' (Set.univ : Set (Fin 2))) :=
    fun k _ ↦ (Set.finite_univ.image _).bddAbove
  have hred :=
    (sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices (Set.univ_nonempty (α := Fin 2)) f₀ hw hwm
      hl 1 hbdd).symm.trans hsSup
  exact ⟨hw, hwm, hl, hcard, hsSup, hred⟩

/-- Sharpness witness for `Antitone w` on `Fin 2` (`m = 2`, `Γ = 1`, non-antitone `w = ![1, 5, 0]`):
the reduced supremum over `leeKwonIndices 2 1 = {1, 2}` is `-1`, whereas the exact discrete budgeted
maximization value is `-5`. -/
private theorem not_leeKwonMaxReduction_without_antitone_witness :
    let w : Fin 3 → ℝ := ![1, 5, 0]
    let f₀ : Unit → ℝ := fun _ ↦ 0
    let l : Unit → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    ¬ Antitone w ∧ w ⟨2, Nat.lt_succ_self 2⟩ = 0 ∧
      (∀ y ∈ (Set.univ : Set Unit), ∀ i, IsBinary (l y i)) ∧
      sSup ((fun y ↦ f₀ y - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l y i)) ''
        (Set.univ : Set Unit)) = -5 ∧
      ((leeKwonIndices 2 1).sup' (leeKwonIndices_nonempty 2 1) fun k ↦
        leeKwonMaxSubprobVal 2 (Set.univ : Set Unit) f₀ w l 1 k) = -1 ∧
      sSup ((fun y ↦ f₀ y - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l y i)) ''
        (Set.univ : Set Unit)) ≠
        ((leeKwonIndices 2 1).sup' (leeKwonIndices_nonempty 2 1) fun k ↦
          leeKwonMaxSubprobVal 2 (Set.univ : Set Unit) f₀ w l 1 k) := by
  intro w f₀ l
  have hnot : ¬ Antitone w := fun hw ↦ by
    have hle : w 1 ≤ w 0 := hw (by decide)
    norm_num [w] at hle
  have hwm : w ⟨2, Nat.lt_succ_self 2⟩ = 0 := by norm_num [w]
  have hl : ∀ y ∈ (Set.univ : Set Unit), ∀ i : Fin 2, IsBinary (l y i) := fun _ _ i ↦ by
    fin_cases i <;> simp [l]
  have hdisc : discreteBudgetMax 1 (fun i : Fin 2 ↦ w i.castSucc * l () i) = 5 := by
    simpa [w, l] using discreteBudgetMax_one_eq_max
      (w := fun i : Fin 2 ↦ w i.castSucc * l () i) (i₀ := 1)
      (fun i ↦ by fin_cases i <;> norm_num [w, l]) (by norm_num [w, l])
  have hsSup : sSup ((fun y ↦ f₀ y - discreteBudgetMax 1 (fun i ↦ w i.castSucc * l y i)) ''
      (Set.univ : Set Unit)) = -5 := by
    refine IsGreatest.csSup_eq ⟨⟨(), Set.mem_univ (), by dsimp only; rw [hdisc]; norm_num [f₀]⟩, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    dsimp only; rw [hdisc]; norm_num [f₀]
  have hval1 : leeKwonMaxSubprobVal 2 (Set.univ : Set Unit) f₀ w l 1 1 = -1 := by
    rw [leeKwonMaxSubprobVal_def]
    refine IsGreatest.csSup_eq ⟨⟨(), Set.mem_univ (), by
      simp [leeKwonMaxSubprobObj_apply, f₀, w, l]; norm_num⟩, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp [leeKwonMaxSubprobObj_apply, f₀, w, l]
  have hval2 : leeKwonMaxSubprobVal 2 (Set.univ : Set Unit) f₀ w l 1 2 = -6 := by
    rw [leeKwonMaxSubprobVal_def]
    refine IsGreatest.csSup_eq ⟨⟨(), Set.mem_univ (), by
      simp [leeKwonMaxSubprobObj_apply, f₀, w, l]; norm_num⟩, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    simp [leeKwonMaxSubprobObj_apply, f₀, w, l]; norm_num
  have hsup : ((leeKwonIndices 2 1).sup' (leeKwonIndices_nonempty 2 1) fun k ↦
      leeKwonMaxSubprobVal 2 (Set.univ : Set Unit) f₀ w l 1 k) = -1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · fin_cases k
      · simp [mem_leeKwonIndices_iff] at hk
      · exact hval1.le
      · change leeKwonMaxSubprobVal 2 Set.univ f₀ w l 1 2 ≤ -1; rw [hval2]; norm_num
    · rw [← hval1]
      exact Finset.le_sup' (fun k ↦ leeKwonMaxSubprobVal 2 (Set.univ : Set Unit) f₀ w l 1 k)
        (by simp [mem_leeKwonIndices_iff])
  exact ⟨hnot, hwm, hl, hsSup, hsup, by rw [hsSup, hsup]; norm_num⟩

end MaxReductionWitnesses

end PaperLib.Optimization
