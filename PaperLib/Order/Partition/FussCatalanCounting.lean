/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.ColoredMeanderDeterminant
public import PaperLib.Order.Partition.SingletonSplitting
public import TauCeti.Combinatorics.NoncrossingPartition.Basic

import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.NoncrossingPartition.Geodesic
import TauCeti.Combinatorics.NoncrossingPartition.PerfectMatching
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Dyck and Fuss–Catalan Stack Walk Counts and Even Noncrossing Partition Fattening

Combinatorial counting theorems for colored stack walks (`coloredWalkCount`, `coloredWalkDownSteps`,
`listWalkCount`, `listWalkDownSteps`), one-color Dyck (`coloredWalkDownSteps_unit`) and two-color
`(abba)^s` Fuss–Catalan (`abbaColor`, `coloredWalkDownSteps_abba`) down-step counts, and even-block
noncrossing fattening (`ncEvenFatteningEquiv`, `card_parts_sup_ncEvenFatteningEquiv`).

All proofs use only standard Lean axioms.
-/

public section

open Finpartition

namespace PaperLib.Finpartition

open Finset _root_.PowerSeries PaperLib.PowerSeries

/-! ### 1. Colored Stack Walk Counts -/
section StackWalks
variable {α : Type*} [DecidableEq α]
private lemma trl_eq (c : α) (w : List α) :
    coloredTrailingRun c (w ++ [c]) = coloredTrailingRun c w + 1 := by
  simp [coloredTrailingRun_append_singleton]
private lemma trl_ne {c d : α} (h : d ≠ c) (w : List α) :
    coloredTrailingRun c (w ++ [d]) = 0 := by simp [coloredTrailingRun_append_singleton, h]
private lemma trl_replicate (k : ℕ) (c : α) : coloredTrailingRun c (List.replicate k c) = k := by
  induction k <;> simp_all [List.replicate_succ']
private lemma cwc_succ {n : ℕ} (col : Fin (n + 1) → α) (w : List α) :
    coloredWalkCount col w = (match w.reverse with
      | d :: r => if d = col (Fin.last n) then coloredWalkCount (Fin.init col) r.reverse else 0
      | [] => 0) + coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) := by
  by_cases h0 : coloredTrailingRun (col (Fin.last n)) w = 0
  · rw [coloredWalkCount_succ_of_trailingRun_eq_zero col h0]
    cases hr : w.reverse with
    | nil => simp
    | cons d r =>
      have hne : d ≠ col (Fin.last n) := fun hEq ↦ by
        subst hEq
        exact (coloredTrailingRun_eq_zero_iff (col (Fin.last n)) w).mp h0 r.reverse
          (by rw [← List.reverse_reverse w, hr, List.reverse_cons])
      simp [hne]
  · obtain ⟨w₀, rfl⟩ :=
      (coloredTrailingRun_pos_iff (col (Fin.last n)) w).mp (Nat.pos_of_ne_zero h0)
    rw [coloredWalkCount_succ_append col w₀]; simp
private lemma cwds_succ {n : ℕ} (col : Fin (n + 1) → α) (w : List α) (r : ℕ) :
    coloredWalkDownSteps col w r = (match w.reverse with
      | d :: q => if d =
        col (Fin.last n) then coloredWalkDownSteps (Fin.init col) q.reverse r else 0
      | [] => 0) + coloredWalkDownSteps (Fin.init col) (w ++ [col (Fin.last n)]) r +
      (if coloredTrailingRun (col (Fin.last n)) w + 1 = r then
        coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) else 0) := by
  by_cases h0 : coloredTrailingRun (col (Fin.last n)) w = 0
  · rw [coloredWalkDownSteps_succ_of_trailingRun_eq_zero col h0 r, h0, zero_add]
    cases hr : w.reverse with
    | nil => simp
    | cons d q =>
      have hne : d ≠ col (Fin.last n) := fun hEq ↦ by
        subst hEq
        exact (coloredTrailingRun_eq_zero_iff (col (Fin.last n)) w).mp h0 q.reverse
          (by rw [← List.reverse_reverse w, hr, List.reverse_cons])
      simp [hne]
  · obtain ⟨w₀, rfl⟩ :=
      (coloredTrailingRun_pos_iff (col (Fin.last n)) w).mp (Nat.pos_of_ne_zero h0)
    rw [coloredWalkDownSteps_succ_append col w₀ r]; simp
private def revWalkCount : List α → List α → ℕ
  | [], w => if w = [] then 1 else 0
  | c :: cs, w => (match w.reverse with
      | d :: r => if d = c then revWalkCount cs r.reverse else 0 | [] => 0) +
      revWalkCount cs (w ++ [c])
private def revWalkDownSteps : List α → List α → ℕ → ℕ
  | [], _, _ => 0
  | c :: cs, w, r => (match w.reverse with
      | d :: q => if d = c then revWalkDownSteps cs q.reverse r else 0 | [] => 0) +
      revWalkDownSteps cs (w ++ [c]) r +
      (if coloredTrailingRun c w + 1 = r then revWalkCount cs (w ++ [c]) else 0)
/-- List-indexed reformulation of `coloredWalkCount`, reading `cs` left-to-right. -/
def listWalkCount (cs w : List α) : ℕ := revWalkCount cs.reverse w
/-- Base case `cs = []` of `Finpartition.listWalkCount`. -/
@[simp] theorem listWalkCount_nil (w : List α) :
    listWalkCount ([] : List α) w = if w = [] then 1 else 0 := by rfl
/-- Right-append recurrence of `Finpartition.listWalkCount`. -/
theorem listWalkCount_append_singleton (cs : List α) (c : α) (w : List α) :
    listWalkCount (cs ++ [c]) w = (match w.reverse with
      | d :: r => if d = c then listWalkCount cs r.reverse else 0 | [] => 0) +
      listWalkCount cs (w ++ [c]) := by
  rw [listWalkCount, List.reverse_append, List.reverse_singleton, List.singleton_append,
    revWalkCount]; cases w.reverse <;> rfl
/-- List-indexed reformulation of `coloredWalkDownSteps`, reading `cs` left-to-right. -/
def listWalkDownSteps (cs w : List α) (r : ℕ) : ℕ := revWalkDownSteps cs.reverse w r
/-- Base case `cs = []` of `Finpartition.listWalkDownSteps`. -/
@[simp] theorem listWalkDownSteps_nil (w : List α) (r : ℕ) :
    listWalkDownSteps ([] : List α) w r = 0 := by rfl
/-- Right-append recurrence of `Finpartition.listWalkDownSteps`. -/
theorem listWalkDownSteps_append_singleton (cs : List α) (c : α) (w : List α) (r : ℕ) :
    listWalkDownSteps (cs ++ [c]) w r = (match w.reverse with
      | d :: q => if d = c then listWalkDownSteps cs q.reverse r else 0 | [] => 0) +
      listWalkDownSteps cs (w ++ [c]) r +
      (if coloredTrailingRun c w + 1 = r then listWalkCount cs (w ++ [c]) else 0) := by
  rw [listWalkDownSteps, List.reverse_append, List.reverse_singleton, List.singleton_append,
    revWalkDownSteps]; cases w.reverse <;> rfl
omit [DecidableEq α] in
private lemma ofFn_snoc {n : ℕ} (col : Fin (n + 1) → α) :
    List.ofFn col = List.ofFn (Fin.init col) ++ [col (Fin.last n)] := by
  rw [List.ofFn_succ', List.concat_eq_append]; rfl
/-- `coloredWalkCount` coincides with `listWalkCount` on `List.ofFn col`. -/
theorem coloredWalkCount_eq_listWalkCount {n : ℕ} (col : Fin n → α) (w : List α) :
    coloredWalkCount col w = listWalkCount (List.ofFn col) w := by
  induction n generalizing w with
  | zero => simp
  | succ _ ih =>
      rw [cwc_succ, ofFn_snoc, listWalkCount_append_singleton]
      cases w.reverse <;> simp [ih]
/-- `coloredWalkDownSteps` coincides with `listWalkDownSteps` on `List.ofFn col`. -/
theorem coloredWalkDownSteps_eq_listWalkDownSteps {n : ℕ} (col : Fin n → α) (w : List α) (r : ℕ) :
    coloredWalkDownSteps col w r = listWalkDownSteps (List.ofFn col) w r := by
  induction n generalizing w with
  | zero => simp
  | succ _ ih =>
      rw [cwds_succ, ofFn_snoc, listWalkDownSteps_append_singleton,
        coloredWalkCount_eq_listWalkCount]; cases w.reverse <;> simp [ih]
private def wStep {R : Type*} [AddCommMonoid R] (f : List α → R) (c : α) (w : List α) : R :=
  (match w.reverse with | d :: r => if d = c then f r.reverse else 0 | [] => 0) + f (w ++ [c])
private def lWB : List α → List α → List α → ℕ
  | [], u, v => if u = v then 1 else 0 | c :: cs, u, v => wStep (fun w ↦ lWB cs w v) c u
private lemma wStep_ite (c : α) (u v : List α) :
    wStep (fun w ↦ if w = v then 1 else 0) c u =
      (if u = v ++ [c] then 1 else 0) + (if u ++ [c] = v then 1 else 0) := by
  dsimp [wStep]; congr 1; cases hu : u.reverse with
  | nil => rw [List.reverse_eq_nil_iff.mp hu]; simp
  | cons d r =>
      have hu' : u = r.reverse ++ [d] := by simpa using congrArg List.reverse hu
      subst hu'; by_cases hdc : d = c
      · subst hdc; simp
      · simp [hdc, show r.reverse ++ [d] ≠ v ++ [c] from fun h ↦
          hdc (List.singleton_injective (List.append_inj_right' h rfl))]
private lemma lWB_app (cs : List α) (c : α) (u v : List α) :
    lWB (cs ++ [c]) u v = wStep (fun w ↦ lWB cs u w) c v := by
  induction cs generalizing u with
  | nil =>
      simp only [List.nil_append, lWB]; rw [wStep_ite,
        show (fun w ↦ if u = w then 1 else 0) = (fun w ↦ if w = u then 1 else 0) by
          funext w; simp [eq_comm], wStep_ite, add_comm]; congr 1 <;> simp [eq_comm]
  | cons a cs ih =>
      simp only [List.cons_append, lWB, wStep]; rw [ih (u ++ [a])]; cases u.reverse with
      | nil => simp [wStep]
      | cons _ q =>
          dsimp; split_ifs
          · rw [ih q.reverse]; dsimp [wStep]
            cases v.reverse with | nil => ring | cons _ _ => dsimp; split_ifs <;> ring
          · simp [wStep]
private lemma lWB_nil (cs w : List α) : lWB cs [] w = listWalkCount cs w := by
  induction cs using List.reverseRecOn generalizing w with
  | nil => simp [lWB, eq_comm]
  | append_singleton _ _ ih =>
      rw [lWB_app, listWalkCount_append_singleton, wStep]; rw [ih]; cases w.reverse <;> simp [ih]
private lemma lWB_rev (cs u v : List α) : lWB cs.reverse v u = lWB cs u v := by
  induction cs generalizing u v with
  | nil => simp [lWB, eq_comm]
  | cons _ _ ih =>
      rw [List.reverse_cons, lWB_app, lWB]; dsimp [wStep]; rw [ih]; cases u.reverse <;> simp [ih]
private lemma listWalkDownSteps_eq_sum [Inhabited α] (cs v : List α) (r N : ℕ)
    (W : Finset (List α)) (hW : ∀ u, u.length ≤ N → u ∈ W) (hN : cs.length + v.length ≤ N) :
    listWalkDownSteps cs v r = ∑ j ∈ range cs.length, ∑ w ∈ W,
      if coloredTrailingRun (cs.getD j default) w + 1 = r then
        listWalkCount (cs.take j) (w ++ [cs.getD j default]) * lWB (cs.drop (j + 1)) w v
      else 0 := by
  induction cs using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton cs c ih =>
      let T (xs u : List α) (j : ℕ) := ∑ w ∈ W,
        if coloredTrailingRun (xs.getD j default) w + 1 = r
        then listWalkCount (xs.take j) (w ++ [xs.getD j default]) * lWB (xs.drop (j + 1)) w u
        else 0
      change _ = ∑ j ∈ range (cs ++ [c]).length, T (cs ++ [c]) v j
      rw [listWalkDownSteps_append_singleton, List.length_append, List.length_singleton,
        sum_range_succ]
      rw [show T (cs ++ [c]) v cs.length =
          if coloredTrailingRun c v + 1 = r then listWalkCount cs (v ++ [c]) else 0 by
        dsimp [T]; rw [show (cs ++ [c]).getD cs.length default = c by simp [List.getD],
          show (cs ++ [c]).take cs.length = cs by simp,
          show (cs ++ [c]).drop (cs.length + 1) = [] by simp,
          sum_eq_single v (fun _ _ hw ↦ by simp [lWB, hw])
            (fun h ↦ (h (hW v (by simp at hN; omega))).elim)]; simp [lWB]]
      congr 1; symm; rw [sum_congr rfl fun j hj ↦ (by
        rw [mem_range] at hj; dsimp [T, wStep]
        rw [show (cs ++ [c]).getD j default = cs.getD j default by
              simp [List.getD, List.getElem?_append_left hj],
          List.take_append_of_le_length hj.le, List.drop_append_of_le_length hj]
        cases hv : v.reverse with
        | nil => simp only [zero_add]
                 exact sum_congr rfl fun _ _ ↦ by simp [lWB_app, wStep, hv]
        | cons _ _ =>
            dsimp; split_ifs with hdc
            · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by
                rw [lWB_app, wStep, hv, hdc]; simp only [Nat.add_comm]; split_ifs <;> ring
            · simp only [zero_add]
              exact sum_congr rfl fun _ _ ↦ by simp [lWB_app, wStep, hv, hdc] :
          T (cs ++ [c]) v j = wStep (T cs · j) c v)]
      dsimp [wStep]; rw [sum_add_distrib, ih (v ++ [c]) (by simp at hN ⊢; omega)]; congr 1
      cases hv : v.reverse with
      | nil => simp
      | cons _ q =>
          dsimp; split_ifs with hdc <;> try simp
          exact (ih q.reverse (by have := congrArg List.length hv; simp at this hN ⊢; omega)).symm
end StackWalks

/-! ### 2. One-Color Dyck Down-Step Multiplicity -/
private def dyckCount (n k : ℕ) : ℕ := coloredWalkCount (fun _ : Fin n ↦ ()) (List.replicate k ())
private lemma dyckCount_succ (n k : ℕ) :
    dyckCount (n + 1) k = (if k = 0 then 0 else dyckCount n (k - 1)) + dyckCount n (k + 1) := by
  dsimp [dyckCount]; rw [cwc_succ, List.replicate_succ'.symm]
  cases k with | zero => simp | succ _ => rw [List.reverse_replicate, List.replicate_succ]; simp
private noncomputable def catS : PowerSeries ℚ := fussCatalanSeries 1
private lemma catS_eq : catS = 1 + X * catS ^ 2 := fussCatalanSeries_eq_one_add_X_mul_pow 1
private lemma dyckCount_eq_coeff_catS (n k : ℕ) : (dyckCount n k : ℚ) =
    if k ≤ n ∧ (n + k) % 2 = 0 then coeff ((n - k) / 2) (catS ^ (k + 1)) else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [dyckCount, catS]
  | succ n ih =>
      rw [dyckCount_succ]; push_cast; rw [ih (k + 1)]
      by_cases hc : k ≤ n + 1 ∧ (n + 1 + k) % 2 = 0
      · simp only [hc]; cases k with
        | zero =>
            simp only [↓reduceIte, zero_add, Nat.sub_zero, pow_one,
              show 1 ≤ n ∧ (n + 1) % 2 = 0 by omega]
            rw [show (n + 1) / 2 = (n - 1) / 2 + 1 by omega]; conv_rhs => rw [catS_eq]
            rw [map_add, coeff_succ_X_mul]; simp
        | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, ih k, show k ≤ n ∧ (n + k) % 2 = 0 by omega]
            by_cases hlt : k + 2 ≤ n
            · simp only [hlt, show (n + (k + 2)) % 2 = 0 by omega, and_self, ↓reduceIte]
              rw [show (n - k) / 2 = (n - (k + 2)) / 2 + 1 by omega,
                show (n + 1 - (k + 1)) / 2 = (n - (k + 2)) / 2 + 1 by omega,
                show catS ^ (k + 2) = catS ^ (k + 1) + X * catS ^ (k + 3) by
                  rw [show k + 3 = (k + 1) + 2 by omega, pow_add, pow_succ]
                  linear_combination catS ^ (k + 1) * catS_eq, map_add, coeff_succ_X_mul]
            · have heq : k = n := by omega
              subst heq; simp [hlt, coeff_zero_eq_constantCoeff, catS]
      · simp only [hc, show ¬(k + 1 ≤ n ∧ (n + (k + 1)) % 2 = 0) by omega, ↓reduceIte, add_zero]
        cases k with
        | zero => simp | succ k => simp [ih k, show ¬(k ≤ n ∧ (n + k) % 2 = 0) by omega]
/-- **One-color Dyck down-step count**: for `1 ≤ r`, the down-steps of height `r` across Dyck
walks of length `2 * s` equal `C(2s, s - r) - C(2s, s - r - 1)`. -/
theorem coloredWalkDownSteps_unit (s r : ℕ) (hr : 1 ≤ r) :
    (coloredWalkDownSteps (fun _ : Fin (2 * s) ↦ ()) [] r : ℤ) =
      (if r ≤ s then ((2 * s).choose (s - r) : ℤ) else 0) -
        (if r + 1 ≤ s then ((2 * s).choose (s - r - 1) : ℤ) else 0) := by
  suffices hq : ((coloredWalkDownSteps (fun _ : Fin (2 * s) ↦ ()) [] r : ℕ) : ℚ) =
      (if r ≤ s then ((2 * s).choose (s - r) : ℚ) else 0) -
        (if r + 1 ≤ s then ((2 * s).choose (s - r - 1) : ℚ) else 0) by
    exact Int.cast_injective (α := ℚ) (by simpa [apply_ite (Int.cast (R := ℚ))] using hq)
  have hunit_eq : ∀ n, List.ofFn (fun _ : Fin n ↦ ()) = List.replicate n () := fun n ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ rfl
  have hunit_sum : coloredWalkDownSteps (fun _ : Fin (2 * s) ↦ ()) [] r =
      ∑ i ∈ range (2 * s), dyckCount i r * dyckCount (2 * s - 1 - i) (r - 1) := by
    let W := (range (2 * s + r + 1)).image (fun k ↦ List.replicate k ())
    rw [coloredWalkDownSteps_eq_listWalkDownSteps, hunit_eq,
      listWalkDownSteps_eq_sum _ _ r (2 * s + r) W (fun u hu ↦ mem_image.mpr ⟨u.length,
        mem_range.mpr (by omega), (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ ↦ rfl⟩).symm⟩)
        (by simp), List.length_replicate]
    refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
    rw [sum_eq_single (List.replicate (r - 1) ())
      (fun _ hw hne ↦ by rcases mem_image.mp hw with ⟨k, _, rfl⟩
                         simp only [PUnit.default_eq_unit, trl_replicate]
                         split_ifs <;> first | exact (hne (by congr 1; omega)).elim | rfl)
      (fun h ↦ (h (mem_image.mpr ⟨r - 1, mem_range.mpr (by omega), rfl⟩)).elim),
      ← lWB_rev, List.drop_replicate, List.reverse_replicate, lWB_nil,
      show (List.replicate (2 * s) ()).getD j default = () by simp [List.getD, hj]]
    simp only [trl_replicate, show r - 1 + 1 = r by omega, ↓reduceIte,
      List.take_replicate, min_eq_left hj.le, ← List.replicate_succ',
      show 2 * s - (j + 1) = 2 * s - 1 - j by omega]
    rw [← hunit_eq j, ← hunit_eq (2 * s - 1 - j),
      ← coloredWalkCount_eq_listWalkCount, ← coloredWalkCount_eq_listWalkCount]; rfl
  rw [hunit_sum, Nat.cast_sum]; by_cases hrs : r ≤ s
  · simp only [hrs, ↓reduceIte]
    rw [show ∑ i ∈ range (2 * s),
        ((dyckCount i r * dyckCount (2 * s - 1 - i) (r - 1) : ℕ) : ℚ) =
        coeff (s - r) (catS ^ (2 * r + 1)) by
      rw [show catS ^ (2 * r + 1) = catS ^ (r + 1) * catS ^ r by rw [← pow_add]; congr 1; omega,
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ coeff a (catS ^ (r + 1)) * coeff b (catS ^ r)),
        ← sum_subset (s₁ := (range (s - r + 1)).image (fun a ↦ 2 * a + r))
          (fun _ hi ↦ by rcases mem_image.mp hi with ⟨_, ha, rfl⟩; rw [mem_range] at ha ⊢; omega)]
      · rw [sum_image (fun _ _ _ _ h ↦ by omega)]; refine sum_congr rfl fun a ha ↦ ?_
        rw [mem_range] at ha; rw [Nat.cast_mul, dyckCount_eq_coeff_catS, dyckCount_eq_coeff_catS]
        simp only [show r ≤ 2 * a + r ∧ (2 * a + r + r) % 2 = 0 by omega,
          show r - 1 ≤ 2 * s - 1 - (2 * a + r) ∧ (2 * s - 1 - (2 * a + r) + (r - 1)) % 2 = 0 by
            omega, and_self, ↓reduceIte, show (2 * a + r - r) / 2 = a by omega,
          show (2 * s - 1 - (2 * a + r) - (r - 1)) / 2 = s - r - a by omega,
          show r - 1 + 1 = r by omega]
      · intro i hi hiS; rw [mem_range] at hi
        rw [Nat.cast_mul, dyckCount_eq_coeff_catS, dyckCount_eq_coeff_catS]
        split_ifs <;> first | exact (hiS (mem_image.mpr
          ⟨(i - r) / 2, mem_range.mpr (by omega), by omega⟩)).elim | simp]
    have hmul := mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow (p := 2) (by omega)
      catS_eq (s - r) (2 * r + 1)
    rw [show 2 * (s - r) + (2 * r + 1) = 2 * s + 1 by omega] at hmul
    apply mul_left_cancel₀ (show ((2 * s + 1 : ℕ) : ℚ) ≠ 0 by positivity); rw [hmul]
    by_cases hlt : r + 1 ≤ s
    · simp only [hlt, ↓reduceIte]
      have h1 : (2 * s + 1) * (2 * s).choose (s - r) = (s + r + 1) * (2 * s + 1).choose (s - r) :=
        by rw [show (2 * s).choose (s - r) = (2 * s).choose (s + r) by
              rw [← Nat.choose_symm (by omega : s - r ≤ 2 * s)]; congr 1; omega,
            show (2 * s + 1).choose (s - r) = (2 * s + 1).choose (s + r + 1) by
              rw [← Nat.choose_symm (by omega : s - r ≤ 2 * s + 1)]; congr 1; omega,
            Nat.add_one_mul_choose_eq]; ring
      have h2 := Nat.add_one_mul_choose_eq (2 * s) (s - r - 1)
      rw [show s - r - 1 + 1 = s - r by omega] at h2
      have hqnat : ((2 * s + 1 : ℕ) : ℚ) * ((2 * s).choose (s - r) : ℚ) =
          ((2 * s + 1 : ℕ) : ℚ) * ((2 * s).choose (s - r - 1) : ℚ) +
          ((2 * r + 1 : ℕ) : ℚ) * ((2 * s + 1).choose (s - r) : ℚ) := by
        exact_mod_cast (by nlinarith [show s + r + 1 = (s - r) + (2 * r + 1) by omega] :
          (2 * s + 1) * (2 * s).choose (s - r) =
            (2 * s + 1) * (2 * s).choose (s - r - 1) + (2 * r + 1) * (2 * s + 1).choose (s - r))
      linarith
    · have hsr : s = r := by omega
      subst hsr; simp [hlt]
  · simp only [hrs, show ¬(r + 1 ≤ s) by omega, ↓reduceIte, sub_self]
    refine sum_eq_zero fun i hi ↦ ?_; rw [mem_range] at hi
    rw [Nat.cast_mul, dyckCount_eq_coeff_catS, dyckCount_eq_coeff_catS]
    split_ifs <;> first | omega | simp

/-! ### 3. Two-Color `(abba)^s` Fuss–Catalan Down-Step Multiplicity -/
/-- Periodic two-color pattern `(a, b, b, a)^s` on `Fin (4 * s)` (`false = a`, `true = b`). -/
def abbaColor (s : ℕ) (i : Fin (4 * s)) : Bool := decide (i.1 % 4 = 1 ∨ i.1 % 4 = 2)
/-- Evaluation of `Finpartition.abbaColor`. -/
@[simp, grind =] theorem abbaColor_apply (s : ℕ) (i : Fin (4 * s)) :
    abbaColor s i = decide (i.1 % 4 = 1 ∨ i.1 % 4 = 2) := by rfl
section Abba
open List (replicate replicate_succ replicate_succ' length_append length_singleton
  length_replicate append_assoc cons_append getLast?_concat append_inj_left' reverse_reverse)
private def aBit (j : ℕ) : Bool := decide (j % 4 = 1 ∨ j % 4 = 2)
private def aPfx (m : ℕ) : List Bool := List.ofFn fun i : Fin m ↦ aBit i.1
private lemma aPfx_succ (m : ℕ) : aPfx (m + 1) = aPfx m ++ [aBit m] := by
  rw [aPfx, aPfx, List.ofFn_succ', List.concat_eq_append]; rfl
private lemma aPfx_drop_rev {s j : ℕ} (hj : j < 4 * s) :
    ((aPfx (4 * s)).drop (j + 1)).reverse = aPfx (4 * s - 1 - j) := by
  refine List.ext_getElem (by simp [aPfx]; omega) fun i hi _ ↦ ?_
  have : i < 4 * s - (j + 1) := by simpa [aPfx] using hi
  simp only [List.getElem_reverse, List.getElem_drop, aPfx, List.getElem_ofFn, List.length_drop,
    List.length_ofFn, aBit, show j + 1 + (4 * s - (j + 1) - 1 - i) = 4 * s - 1 - i by omega,
    decide_eq_decide]; omega
private def dbl (u : List Bool) : List Bool := u.flatMap fun b ↦ [b, b]
private lemma dbl_len (u : List Bool) : (dbl u).length = 2 * u.length := by simp [dbl]; omega
private def unDbl : List Bool → Option (List Bool)
  | [] => some [] | [_] => none
  | a :: b :: r => if a = b then (unDbl r).map (a :: ·) else none
private lemma unDbl_dbl (u : List Bool) : unDbl (dbl u) = some u := by
  induction u <;> simp_all [dbl, unDbl]
private lemma unDbl_some {w u : List Bool} : unDbl w = some u ↔ w = dbl u :=
  ⟨fun h ↦ by
    induction w using unDbl.induct generalizing u with
    | case1 => simp only [unDbl, Option.some.injEq] at h; subst h; rfl
    | case2 _ => simp [unDbl] at h
    | case3 _ _ ih =>
        simp only [unDbl, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨_, hu', rfl⟩; rw [dbl, List.flatMap_cons, ← dbl, ih hu']; rfl
    | case4 _ _ _ hne => simp [unDbl, hne] at h, fun h ↦ by rw [h, unDbl_dbl]⟩
private def pD : List Bool → Option (List Bool) | false :: r => unDbl r | _ => none
private def pDE (b : Bool) (w : List Bool) : Option (List Bool) :=
  match w.reverse with | d :: r => if d = b then pD r.reverse else none | [] => none
private lemma pD_some {w u : List Bool} : pD w = some u ↔ w = false :: dbl u := by
  cases w with | nil => simp [pD] | cons a _ => cases a <;> simp [pD, unDbl_some]
private lemma pDE_some {b : Bool} {w u : List Bool} :
    pDE b w = some u ↔ w = false :: (dbl u ++ [b]) :=
  ⟨fun h ↦ by
    dsimp [pDE] at h; rcases hr : w.reverse with _ | ⟨d, rev⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; dsimp at h; split_ifs at h with hd; subst hd
      rw [show w = rev.reverse ++ [d] by simpa using congrArg List.reverse hr, pD_some.mp h]; rfl,
   fun h ↦ by subst h; simp [pDE, cons_append, pD, unDbl_dbl]⟩
private lemma pDE_app (b c : Bool) (w : List Bool) :
    pDE b (w ++ [c]) = if c = b then pD w else none := by simp [pDE]
private lemma pD_app (b : Bool) (w : List Bool) :
    pD (w ++ [b]) = if w = [] ∧ b = false then some [] else (pDE b w).map (· ++ [b]) := by
  rcases hw : pD (w ++ [b]) with _ | u
  · symm; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp [pD, unDbl] at hw
    · cases he : pDE b w with
      | none => rfl
      | some u => rw [pD_some.mpr (by rw [pDE_some.mp he]; simp [dbl] :
          w ++ [b] = false :: dbl (u ++ [b]))] at hw; simp at hw
  · have hu := pD_some.mp hw; cases u using List.reverseRecOn with
    | nil =>
        have hnil : w = [] := by simpa [dbl] using congrArg List.length hu
        subst hnil; simp [dbl] at hu; simp [hu]
    | append_singleton u' d =>
        have hu' : w ++ [b] = (false :: (dbl u' ++ [d])) ++ [d] := by simpa [dbl] using hu
        have hdb : b = d := List.singleton_injective (List.append_inj_right' hu' rfl)
        subst hdb; have hwe := append_inj_left' hu' rfl
        simp [show w ≠ [] by rw [hwe]; simp, pDE_some.mpr hwe]
private def baT : List Bool → ℕ
  | [] | [_] => 0 | true :: false :: r => baT (false :: r) + 1 | _ :: b :: r => baT (b :: r)
private def bR (u : List Bool) : ℕ := baT u + if u.getLast? = some true then 1 else 0
private lemma baT_appT : ∀ u : List Bool, baT (u ++ [true]) = baT u
  | [] | [false] | [true] => rfl
  | false :: b :: r => by simpa [baT] using baT_appT (b :: r)
  | true :: false :: r => by simpa [baT] using baT_appT (false :: r)
  | true :: true :: r => by simpa [baT] using baT_appT (true :: r)
private lemma baT_appF : ∀ u : List Bool, baT (u ++ [false]) = bR u
  | [] | [false] | [true] => rfl
  | false :: b :: r => by simpa [baT, bR, List.getLast?_cons_cons] using baT_appF (b :: r)
  | true :: false :: r => by
      have ih := baT_appF (false :: r)
      simp only [cons_append, baT, bR, List.getLast?_cons_cons] at ih ⊢; omega
  | true :: true :: r => by simpa [baT, bR, List.getLast?_cons_cons] using baT_appF (true :: r)
private lemma bR_appF (u : List Bool) : bR (u ++ [false]) = bR u := by simp [bR, baT_appF]
private lemma bR_appT (u : List Bool) : bR (u ++ [true]) = baT u + 1 := by simp [bR, baT_appT]
private lemma baT_last_le (u : List Bool) :
    2 * baT u + (if u.getLast? = some true then 1 else 0) ≤ u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [baT]
  | append_singleton u b ih =>
      cases b <;> simp only [baT_appF, baT_appT, bR, getLast?_concat, length_append,
        length_singleton, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
        split_ifs at ih ⊢ <;> omega
private lemma bR_le (u : List Bool) : bR u ≤ u.length := by
  have := baT_last_le u; dsimp [bR]; split_ifs at this ⊢ <;> omega
private lemma baT_le (u : List Bool) : baT u ≤ u.length := by
  have := baT_last_le u; split_ifs at this <;> omega
private noncomputable def fcF : PowerSeries ℚ := fussCatalanSeries 2
private noncomputable def fcQ : PowerSeries ℚ := fcF - 1
private lemma fcF_eq : fcF = 1 + X * fcF ^ 3 := fussCatalanSeries_eq_one_add_X_mul_pow 2
private lemma one_add_fcQ : 1 + fcQ = fcF := by simp [fcQ]
private lemma fcQ_eq : fcQ = X * fcF ^ 3 := by have h := fcF_eq; dsimp [fcQ]; linear_combination h
private lemma fc_step (a b : ℕ) :
    fcQ ^ a * fcF ^ (b + 1) = fcQ ^ a * fcF ^ b + fcQ ^ (a + 1) * fcF ^ b := by
  rw [pow_succ, pow_succ]; linear_combination fcQ ^ a * fcF ^ b * one_add_fcQ.symm
private lemma coeff_fcQ_lt {k n : ℕ} (h : n < k) (g : PowerSeries ℚ) :
    coeff n (fcQ ^ k * g) = 0 := by
  rw [show fcQ ^ k * g = X ^ k * (fcF ^ (3 * k) * g) by rw [fcQ_eq, mul_pow, ← pow_mul]; ring,
    coeff_X_pow_mul']; simp [show ¬(k ≤ n) by omega]
private lemma coeff_wStep (k : ℕ) (f : List Bool → PowerSeries ℚ) (g : List Bool → ℕ)
    (h : ∀ w, coeff k (f w) = (g w : ℚ)) (c : Bool) (w : List Bool) :
    coeff k (wStep f c w) = ((wStep g c w : ℕ) : ℚ) := by
  dsimp [wStep]; rw [map_add, h (w ++ [c])]; push_cast; congr 1
  cases w.reverse with | nil => simp | cons _ _ => dsimp; split_ifs <;> simp [h]
private noncomputable def H0 (w : List Bool) : PowerSeries ℚ := if w = [] then fcF else
  match pDE false w with | some u => fcQ ^ (u.length + 1 - bR u) * fcF ^ (1 + bR u) | none => 0
private noncomputable def H1 (w : List Bool) : PowerSeries ℚ := match pD w with
  | some u => fcQ ^ (u.length - baT u) * fcF ^ (2 + baT u) | none => 0
private noncomputable def H2 (w : List Bool) : PowerSeries ℚ := match pDE true w with
  | some u => fcQ ^ (u.length - baT u) * fcF ^ (3 + baT u) | none => 0
private noncomputable def H3 (w : List Bool) : PowerSeries ℚ := match pD w with
  | some u => fcQ ^ (u.length - bR u) * fcF ^ (3 + bR u) | none => 0
private lemma H0_eq u : H0 (false :: (dbl u ++ [false])) =
    fcQ ^ (u.length + 1 - bR u) * fcF ^ (1 + bR u) := by simp [H0, pDE_some.mpr rfl]
private lemma H1_eq u : H1 (false :: dbl u) =
    fcQ ^ (u.length - baT u) * fcF ^ (2 + baT u) := by simp [H1, pD_some.mpr rfl]
private lemma H2_eq u : H2 (false :: (dbl u ++ [true])) =
    fcQ ^ (u.length - baT u) * fcF ^ (3 + baT u) := by simp [H2, pDE_some.mpr rfl]
private lemma H3_eq u : H3 (false :: dbl u) =
    fcQ ^ (u.length - bR u) * fcF ^ (3 + bR u) := by simp [H3, pD_some.mpr rfl]
private lemma H0_zero {w} (h1 : w ≠ []) (h2 : ∀ u, w ≠ false :: (dbl u ++ [false])) : H0 w = 0 := by
  simp only [H0, h1, ↓reduceIte]
  cases h : pDE false w with | none => rfl | some u => exact (h2 u (pDE_some.mp h)).elim
private lemma H1_zero {w} (h : ∀ u, w ≠ false :: dbl u) : H1 w = 0 := by
  dsimp [H1]; cases hp : pD w with | none => rfl | some u => exact (h u (pD_some.mp hp)).elim
private lemma H2_zero {w} (h : ∀ u, w ≠ false :: (dbl u ++ [true])) : H2 w = 0 := by
  dsimp [H2]; cases hp : pDE true w with | none => rfl | some u => exact (h u (pDE_some.mp hp)).elim
private lemma H3_zero {w} (h : ∀ u, w ≠ false :: dbl u) : H3 w = 0 := by
  dsimp [H3]; cases hp : pD w with | none => rfl | some u => exact (h u (pD_some.mp hp)).elim
private lemma pD_none {b : Bool} {w r u : List Bool} (hp : pD w = none) (hr : w.reverse = b :: r)
    (he : pDE b r.reverse = some u) : False := by
  have hw : w = false :: dbl (u ++ [b]) := by
    rw [show w = r.reverse ++ [b] by simpa using congrArg List.reverse hr, pDE_some.mp he]
    simp [dbl]
  rw [pD_some.mpr hw] at hp; simp at hp
private lemma rev_dbl_app (u : List Bool) (b : Bool) :
    (false :: dbl (u ++ [b])).reverse = b :: (false :: (dbl u ++ [b])).reverse := by simp [dbl]
private lemma step_H01 (w : List Bool) : H1 w = wStep H0 false w := by
  dsimp only [H1, wStep, H0]; rw [pDE_app]
  simp only [List.append_eq_nil_iff, List.cons_ne_self, and_false, ↓reduceIte]
  rcases hp : pD w with _ | u
  · simp only [add_zero]; cases hr : w.reverse with
    | nil => rfl
    | cons d r =>
        dsimp; split_ifs with hd hnil <;> try rfl
        · subst hd; rw [show w = [false] by simpa [hnil] using congrArg List.reverse hr] at hp
          simp [pD, unDbl] at hp
        · subst hd; cases he : pDE false r.reverse with
          | none => rfl | some _ => exact (pD_none hp hr he).elim
  · have hw := pD_some.mp hp; subst hw; cases u using List.reverseRecOn with
    | nil => simp [dbl, baT, bR]; linear_combination fcF * one_add_fcQ.symm
    | append_singleton u b => cases b with
      | false =>
          rw [rev_dbl_app]; dsimp; rw [reverse_reverse]; have := bR_le u
          simp only [↓reduceIte, List.cons_ne_nil, pDE_some.mpr rfl, length_append,
            length_singleton, bR_appF, baT_appF]
          rw [show u.length + 1 + 1 - bR u = (u.length + 1 - bR u) + 1 by omega,
            show 2 + bR u = (1 + bR u) + 1 by omega]; exact fc_step _ _
      | true =>
          rw [rev_dbl_app]; have := baT_le u
          simp only [Bool.true_eq_false, ↓reduceIte, zero_add, length_append, length_singleton,
            bR_appT, baT_appT]; congr 1 <;> congr 1 <;> omega
private lemma step_H12 (w : List Bool) : H2 w = wStep H1 true w := by
  dsimp only [H2, wStep, H1]; rw [pD_app]; simp only [Bool.true_eq_false, and_false, ↓reduceIte]
  rcases h : pDE true w with _ | u
  · simp only [Option.map_none, add_zero]; cases hr : w.reverse with
    | nil => rfl
    | cons _ _ => dsimp [pDE] at h; rw [hr] at h; dsimp at h ⊢; split_ifs at h ⊢ <;> simp [h]
  · rw [show w.reverse = true :: (false :: dbl u).reverse by rw [pDE_some.mp h]; simp]
    dsimp; rw [reverse_reverse, pD_some.mpr rfl]; have := baT_le u
    simp only [length_append, length_singleton, baT_appT]
    rw [show u.length + 1 - baT u = (u.length - baT u) + 1 by omega,
      show 3 + baT u = (2 + baT u) + 1 by omega]; exact fc_step _ _
private lemma step_H23 (w : List Bool) : H3 w = wStep H2 true w := by
  dsimp only [H3, wStep, H2]; rw [pDE_app]; simp only [↓reduceIte]
  rcases hp : pD w with _ | u
  · simp only [add_zero]; cases hr : w.reverse with
    | nil => rfl
    | cons d r =>
        dsimp; split_ifs with hd <;> try rfl
        subst hd; cases he : pDE true r.reverse with
        | none => rfl | some _ => exact (pD_none hp hr he).elim
  · have hw := pD_some.mp hp; subst hw; cases u using List.reverseRecOn with
    | nil => simp [dbl, bR, baT]
    | append_singleton u b => cases b with
      | false => rw [rev_dbl_app]; simp [bR_appF, baT_appF]
      | true =>
          rw [rev_dbl_app]; dsimp; rw [reverse_reverse, pDE_some.mpr rfl]; have := baT_le u
          simp only [length_append, length_singleton, baT_appT, bR_appT]
          rw [show u.length + 1 - (baT u + 1) = u.length - baT u by omega,
            show u.length + 1 - baT u = (u.length - baT u) + 1 by omega,
            show 3 + (baT u + 1) = (3 + baT u) + 1 by omega]; exact fc_step _ _
private lemma step_H30 (w : List Bool) :
    H0 w = (if w = [] then 1 else 0) + X * wStep H3 false w := by
  dsimp only [H0, wStep, H3]; rw [pD_app]; by_cases hnil : w = []
  · subst hnil; simp only [↓reduceIte, and_self, List.reverse_nil, zero_add, List.length_nil,
      bR, baT, List.getLast?_nil, reduceCtorEq, add_zero, Nat.sub_zero, pow_zero, one_mul]
    exact fcF_eq
  · simp only [hnil, ↓reduceIte, false_and, zero_add]; rcases h : pDE false w with _ | u
    · simp only [Option.map_none, add_zero]; cases hr : w.reverse with
      | nil => simp
      | cons _ _ => dsimp [pDE] at h; rw [hr] at h; dsimp at h ⊢; split_ifs at h ⊢ <;> simp [h]
    · rw [show w.reverse = false :: (false :: dbl u).reverse by rw [pDE_some.mp h]; simp]
      dsimp; rw [reverse_reverse, pD_some.mpr rfl]; have := bR_le u
      simp only [length_append, length_singleton, bR_appF]
      rw [show u.length + 1 - bR u = (u.length - bR u) + 1 by omega,
        pow_succ, pow_add, pow_one, pow_add]
      linear_combination fcQ ^ (u.length - bR u) * fcF ^ bR u *
        ((1 + fcQ) * fcQ_eq + fcQ * one_add_fcQ.symm)
private lemma coeff_H_eq (s : ℕ) :
    (∀ w, coeff s (H0 w) = (listWalkCount (aPfx (4 * s)) w : ℚ)) ∧
    (∀ w, coeff s (H1 w) = (listWalkCount (aPfx (4 * s + 1)) w : ℚ)) ∧
    (∀ w, coeff s (H2 w) = (listWalkCount (aPfx (4 * s + 2)) w : ℚ)) ∧
    (∀ w, coeff s (H3 w) = (listWalkCount (aPfx (4 * s + 3)) w : ℚ)) := by
  have lwc : ∀ (cs : List Bool) c w,
      listWalkCount (cs ++ [c]) w = wStep (listWalkCount cs) c w := fun _ _ _ ↦ by
    rw [listWalkCount_append_singleton, wStep]; rfl
  have st : ∀ (m : ℕ) (c : Bool) (F G : List Bool → PowerSeries ℚ), (∀ w, G w = wStep F c w) →
      aBit m = c → ∀ k, (∀ w, coeff k (F w) = (listWalkCount (aPfx m) w : ℚ)) →
      ∀ w, coeff k (G w) = (listWalkCount (aPfx (m + 1)) w : ℚ) := fun _ _ _ _ hFG hb k ih w ↦ by
    rw [hFG, aPfx_succ, lwc, hb]; exact coeff_wStep k _ _ ih _ w
  have s01 := fun k ↦ st (4 * k) false H0 H1 step_H01 (by simp [aBit]) k
  have s12 := fun k ↦ st (4 * k + 1) true H1 H2 step_H12 (by simp [aBit]) k
  have s23 := fun k ↦ st (4 * k + 2) true H2 H3 step_H23 (by simp [aBit]) k
  have h0 : ∀ k w, coeff k (H0 w) = (listWalkCount (aPfx (4 * k)) w : ℚ) := fun k ↦ by
    induction k with
    | zero =>
        intro w; rw [step_H30]; simp only [map_add, coeff_zero_eq_constantCoeff, aPfx,
          List.ofFn_zero, listWalkCount_nil, map_mul, constantCoeff_X, zero_mul, add_zero]
        split_ifs <;> simp
    | succ k ih =>
        intro w; rw [step_H30, show 4 * (k + 1) = (4 * k + 3) + 1 by omega, aPfx_succ, lwc,
          show aBit (4 * k + 3) = false by simp [aBit], map_add, coeff_succ_X_mul,
          show coeff (k + 1) (if w = [] then (1 : PowerSeries ℚ) else 0) = 0 by split_ifs <;> simp,
          zero_add]
        exact coeff_wStep k H3 _ (s23 k (s12 k (s01 k ih))) false w
  exact ⟨h0 s, s01 s (h0 s), s12 s (s01 s (h0 s)), s23 s (s12 s (s01 s (h0 s)))⟩
private def wLen : ℕ → Finset (List Bool)
  | 0 => {[]} | n + 1 => (wLen n).image (false :: ·) ∪ (wLen n).image (true :: ·)
private lemma mem_wLen {n : ℕ} {w : List Bool} : w ∈ wLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wLen]
  | succ _ ih =>
      simp only [wLen, mem_union, mem_image, ih]
      cases w with | nil => simp | cons b _ => cases b <;> simp
private def wUpTo (n : ℕ) : Finset (List Bool) := (range (n + 1)).biUnion wLen
private lemma mem_wUpTo {n : ℕ} {w : List Bool} : w ∈ wUpTo n ↔ w.length ≤ n := by
  simp only [wUpTo, mem_biUnion, mem_range, mem_wLen]
  exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨w.length, by omega, rfl⟩⟩
private lemma coloredWalkDownSteps_abba_eq_sum (s r N : ℕ) (hN : 4 * s ≤ N) :
    coloredWalkDownSteps (abbaColor s) [] r = ∑ j ∈ range (4 * s), ∑ w ∈ wUpTo N,
      if coloredTrailingRun (aBit j) w + 1 = r then
        listWalkCount (aPfx j) (w ++ [aBit j]) * listWalkCount (aPfx (4 * s - 1 - j)) w else 0 := by
  rw [coloredWalkDownSteps_eq_listWalkDownSteps, show List.ofFn (abbaColor s) =
    aPfx (4 * s) from rfl,
    listWalkDownSteps_eq_sum _ _ _ N (wUpTo N) (fun _ ↦ mem_wUpTo.mpr)
      (by simpa [aPfx] using hN), show (aPfx (4 * s)).length = 4 * s by simp [aPfx]]
  refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
  rw [show (aPfx (4 * s)).getD j default = aBit j by simp [List.getD, aPfx, hj],
    show (aPfx (4 * s)).take j = aPfx j from
      List.ext_getElem (by simp [aPfx, hj.le]) fun _ _ _ ↦ by simp [aPfx]]
  exact sum_congr rfl fun _ _ ↦ by rw [← lWB_rev, aPfx_drop_rev hj, lWB_nil]
private noncomputable def fcD : PowerSeries ℚ := 1 - 3 * X * fcF ^ 2
private lemma fcF_mul_fcD : fcF * fcD = 3 - 2 * fcF := by
  have h := fcF_eq; dsimp [fcD]; linear_combination 3 * h
private lemma isUnit_fcD : IsUnit fcD := isUnit_iff_constantCoeff.mpr (by simp [fcD])
private lemma isUnit_fcF : IsUnit fcF := isUnit_iff_constantCoeff.mpr (by simp [fcF])
private noncomputable def invFcD : PowerSeries ℚ := (isUnit_fcD.unit⁻¹ : (PowerSeries ℚ)ˣ)
private lemma fcD_mul_invFcD : fcD * invFcD = 1 := Units.mul_inv isUnit_fcD.unit
private lemma coeff_fcF_invD (k m : ℕ) (hk : 3 ≤ k) :
    coeff m (fcF ^ k * invFcD) = ((3 * m + k).choose m : ℚ) := by
  have hdd : fcD * derivative fcF = fcF ^ 3 := by
    have h := congrArg derivative fcF_eq
    simp only [map_add, Derivation.leibniz, derivative_X, derivative_pow, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [Derivation.map_one_eq_zero derivative, zero_add, show (3 : ℕ) - 1 = 2 from rfl] at h
    dsimp [fcD]; linear_combination h
  have hderiv : derivative (fcF ^ (k - 2)) =
      ((k - 2 : ℕ) : PowerSeries ℚ) * (fcF ^ k * invFcD) := by
    have hinv : invFcD * fcD = 1 := Units.inv_mul isUnit_fcD.unit
    simpa only [← mul_assoc, hinv, one_mul] using congrArg (invFcD * ·) (by
      rw [derivative_pow, show fcD * ((k - 2 : ℕ) * fcF ^ (k - 2 - 1) * derivative fcF) =
        ((k - 2 : ℕ) : PowerSeries ℚ) * fcF ^ (k - 2 - 1) * (fcD * derivative fcF) by ring, hdd,
        mul_assoc, show fcF ^ (k - 2 - 1) * fcF ^ 3 = fcF ^ k by rw [← pow_add]; congr 1; omega]
      linear_combination -((k - 2 : ℕ) : PowerSeries ℚ) * fcF ^ k * fcD_mul_invFcD :
      fcD * derivative (fcF ^ (k - 2)) =
        fcD * (((k - 2 : ℕ) : PowerSeries ℚ) * (fcF ^ k * invFcD)))
  have hc := congrArg (coeff m) hderiv
  rw [coeff_derivative, show ((k - 2 : ℕ) : PowerSeries ℚ) = C ((k - 2 : ℕ) : ℚ) by simp,
    coeff_C_mul, show ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) by push_cast; rfl] at hc
  have hfc := mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow (p := 3) (by omega) fcF_eq
    (m + 1) (k - 2)
  rw [show 3 * (m + 1) + (k - 2) = 3 * m + k + 1 by omega] at hfc
  have hchq : ((3 * m + k + 1 : ℕ) : ℚ) * ((3 * m + k).choose m : ℚ) =
      ((3 * m + k + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (3 * m + k) m
  have : (k - 2 : ℕ) ≠ 0 := by omega
  apply mul_left_cancel₀ (show ((3 * m + k + 1 : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) ≠ 0 by positivity)
  linear_combination ((3 * m + k + 1 : ℕ) : ℚ) * hc.symm + ((m + 1 : ℕ) : ℚ) * hfc -
    ((k - 2 : ℕ) : ℚ) * hchq
private lemma coeff_abba_target (s r : ℕ) (hr : 1 ≤ r) :
    coeff s (fcQ ^ r * (2 - fcF) * invFcD) = (if r ≤ s then ((3 * s).choose (s - r) : ℚ) else 0) -
      (if r + 1 ≤ s then ((3 * s).choose (s - r - 1) : ℚ) else 0) := by
  have hsplit : fcQ ^ r * (2 - fcF) * invFcD = X ^ r * (fcF ^ (3 * r) * invFcD) -
      X ^ (r + 1) * (fcF ^ (3 * r + 3) * invFcD) := by
    have h2 : 2 - fcF = 1 - X * fcF ^ 3 := by linear_combination -fcF_eq
    rw [fcQ_eq, mul_pow, ← pow_mul, h2, pow_succ, pow_add]; ring
  rw [hsplit, map_sub, coeff_X_pow_mul', coeff_X_pow_mul']; congr 1 <;> split_ifs <;> try rfl
  · rw [coeff_fcF_invD (3 * r) (s - r) (by omega), show 3 * (s - r) + 3 * r = 3 * s by omega]
  · rw [coeff_fcF_invD (3 * r + 3) (s - (r + 1)) (by omega),
      show 3 * (s - (r + 1)) + (3 * r + 3) = 3 * s by omega, show s - (r + 1) = s - r - 1 by omega]
private lemma mul_X_fcQ_fcF (a b c d : ℕ) (hb : 3 ≤ b + d) :
    X * (fcQ ^ a * fcF ^ b * (fcQ ^ c * fcF ^ d)) = fcQ ^ (a + c + 1) * fcF ^ (b + d - 3) := by
  rw [show X * (fcQ ^ a * fcF ^ b * (fcQ ^ c * fcF ^ d)) =
    (X * fcF ^ 3) * (fcQ ^ a * fcQ ^ c) * fcF ^ (b + d - 3) by
      linear_combination X * fcQ ^ a * fcQ ^ c *
        (by rw [← pow_add, ← pow_add]; congr 1; omega :
          fcF ^ b * fcF ^ d = fcF ^ 3 * fcF ^ (b + d - 3)),
    ← fcQ_eq, ← pow_add, pow_succ']
private def psEq (s : ℕ) (A B : PowerSeries ℚ) : Prop := ∀ n ≤ s, coeff n A = coeff n B
private lemma psEq_mul {s : ℕ} {A B C : PowerSeries ℚ} (h : psEq s A B) :
    psEq s (C * A) (C * B) := fun _ hn ↦ by
  rw [coeff_mul, coeff_mul]
  exact sum_congr rfl fun _ hp ↦ by rw [mem_antidiagonal] at hp; rw [h _ (by omega)]
private lemma psEq_cancel {s : ℕ} {U A B : PowerSeries ℚ} (hU : IsUnit U)
    (h : psEq s (U * A) (U * B)) : psEq s A B := fun n hn ↦ by
  have hinv : ((hU.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * U = 1 := Units.inv_mul hU.unit
  simpa only [← mul_assoc, hinv, one_mul] using
    psEq_mul (C := (hU.unit⁻¹ : (PowerSeries ℚ)ˣ)) h n hn
private noncomputable def geomQ (s : ℕ) : PowerSeries ℚ := ∑ k ∈ range (s + 1), fcQ ^ (2 * k)
private lemma psEq_geom (s : ℕ) : psEq s ((1 - fcQ ^ 2) * geomQ s) 1 := fun n hn ↦ by
  rw [show (1 - fcQ ^ 2) * geomQ s = 1 - fcQ ^ (2 * (s + 1)) by
    rw [show geomQ s = ∑ k ∈ range (s + 1), (fcQ ^ 2) ^ k from
      sum_congr rfl fun k _ ↦ pow_mul fcQ 2 k, pow_mul]
    linear_combination -(geom_sum_mul (fcQ ^ 2) (s + 1)), map_sub,
    show coeff n (fcQ ^ (2 * (s + 1))) = 0 by simpa using coeff_fcQ_lt (by omega) 1, sub_zero]
private lemma dbl_inj : Function.Injective dbl := fun u₁ _ h ↦ by
  have := unDbl_dbl u₁; rw [h, unDbl_dbl] at this; exact Option.some.inj this.symm
private lemma list_pfx_rep (c : Bool) (u : List Bool) :
    ∃ v, u = v ++ replicate (coloredTrailingRun c u) c ∧ v.getLast? ≠ some c := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨[], by simp, by simp⟩
  | append_singleton u b ih =>
      by_cases hbc : b = c
      · subst hbc; rcases ih with ⟨v, hv, hl⟩
        exact ⟨v, by rw [trl_eq, replicate_succ',
          ← append_assoc, ← hv], hl⟩
      · exact ⟨u ++ [b], by simp [trl_ne hbc], by simp [hbc]⟩
private lemma trlT_dbl (u : List Bool) :
    coloredTrailingRun true (false :: dbl u) = 2 * coloredTrailingRun true u := by
  induction u using List.reverseRecOn with
  | nil => simp [dbl, coloredTrailingRun_def]
  | append_singleton u b ih => cases b with
    | false => rw [show false :: dbl (u ++ [false]) = (false :: (dbl u ++ [false])) ++ [false] by
        simp [dbl], trl_ne (by decide),
        trl_ne (by decide)]
    | true => rw [show false :: dbl (u ++ [true]) = ((false :: dbl u) ++ [true]) ++ [true] by
        simp [dbl], trl_eq, trl_eq,
        trl_eq, ih]; omega
private lemma trl_rep (c : Bool) (v : List Bool) (k : ℕ) :
    coloredTrailingRun c (v ++ replicate k c) = coloredTrailingRun c v + k := by
  induction k <;> simp_all [replicate_succ', ← append_assoc, Nat.add_assoc]
private lemma trl_rep_ne {c : Bool} {v : List Bool} (hv : v.getLast? ≠ some c) (k : ℕ) :
    coloredTrailingRun c (v ++ replicate k c) = k := by
  rw [trl_rep, show coloredTrailingRun c v = 0 by cases v using List.reverseRecOn with
    | nil => simp
    | append_singleton v' _ =>
        exact trl_ne (fun h ↦ hv (by simp [h])) v',
    zero_add]
private lemma baT_repT (v : List Bool) (k : ℕ) : baT (v ++ replicate k true) = baT v := by
  induction k <;> simp_all [replicate_succ', ← append_assoc, baT_appT]
private lemma bR_repF (v : List Bool) (k : ℕ) : bR (v ++ replicate k false) = bR v := by
  induction k <;> simp_all [replicate_succ', ← append_assoc, bR_appF]
private lemma dbl_rep (k : ℕ) (b : Bool) : dbl (replicate k b) = replicate (2 * k) b := by
  induction k with | zero => rfl | succ k ih =>
    rw [replicate_succ, dbl, List.flatMap_cons, ← dbl, ih,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, replicate_succ, replicate_succ]; rfl
private def validV (N : ℕ) : Finset (List Bool) := (wUpTo N).filter (·.getLast? ≠ some true)
private noncomputable def wV (v : List Bool) : PowerSeries ℚ :=
  fcQ ^ (2 * v.length - 2 * baT v) * fcF ^ (2 * baT v)
private noncomputable def sumV (N : ℕ) : PowerSeries ℚ := ∑ v ∈ validV N, wV v
private lemma inj_repT (s : ℕ) :
    Set.InjOn (fun p : ℕ × List Bool ↦ p.2 ++ replicate (p.1 + 1) true)
      ((range (s + 1) ×ˢ validV s : Finset (ℕ × List Bool)) : Set (ℕ × List Bool)) := by
  intro ⟨k₁, v₁⟩ h₁ ⟨k₂, v₂⟩ h₂ heq
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range, validV, mem_filter] at h₁ h₂
  have ht := congrArg (coloredTrailingRun true) heq; rw [trl_rep_ne h₁.2.2, trl_rep_ne h₂.2.2] at ht
  have hk : k₁ = k₂ := by omega
  subst hk; exact Prod.ext rfl (append_inj_left' heq rfl)
private lemma psEq_sumV_rec (s : ℕ) :
    psEq s (sumV s) (1 + fcQ ^ 2 * sumV s + fcQ ^ 2 * geomQ s * fcF ^ 2 * sumV s) := by
  let f1 : List Bool → List Bool := (· ++ [false])
  let f2 : ℕ × List Bool → List Bool := fun p ↦ p.2 ++ replicate (p.1 + 1) true ++ [false]
  let S0 : Finset (List Bool) := {[]}; let S1 := (validV s).image f1
  let S2 := (range (s + 1) ×ˢ validV s).image f2
  have hd0 : Disjoint S0 S1 ∧ Disjoint S0 S2 ∧ Disjoint S1 S2 :=
    ⟨Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
      rcases mem_image.mp h1 with ⟨_, _, hv⟩; simp [f1, mem_singleton.mp h0] at hv,
     Finset.disjoint_left.mpr fun _ h0 h2 ↦ by
      rcases mem_image.mp h2 with ⟨_, _, hp⟩; simp [f2, mem_singleton.mp h0] at hp,
     Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨_, hv₁, rfl⟩; rcases mem_image.mp h2 with ⟨⟨_, _⟩, _, heq⟩
      simp only [validV, mem_filter] at hv₁
      rw [← append_inj_left' heq rfl, replicate_succ', ← append_assoc] at hv₁
      exact hv₁.2 (by simp)⟩
  have hsub : validV s ⊆ S0 ∪ S1 ∪ S2 := fun v hv ↦ by
    simp only [validV, mem_filter, mem_wUpTo] at hv; cases v using List.reverseRecOn with
    | nil => simp [S0]
    | append_singleton v' b => cases b with
      | true => exact (hv.2 (by simp)).elim
      | false =>
          by_cases hlast : v'.getLast? = some true
          · obtain ⟨v₀, hv₀, hlast₀⟩ := list_pfx_rep true v'
            have htpos : 1 ≤ coloredTrailingRun true v' := by
              cases v' using List.reverseRecOn with
              | nil => simp at hlast
              | append_singleton _ _ =>
                  simp only [getLast?_concat, Option.some.injEq] at hlast; subst hlast; simp
            set k := coloredTrailingRun true v' - 1
            have hv'_eq : v' = v₀ ++ replicate (k + 1) true := by
              rw [show k + 1 = coloredTrailingRun true v' by omega]; exact hv₀
            have hlen := congrArg List.length hv'_eq
            refine mem_union_right _ (mem_image.mpr ⟨(k, v₀), ?_, by dsimp [f2]; rw [← hv'_eq]⟩)
            simp only [mem_product, mem_range, validV, mem_filter, mem_wUpTo]
            simp only [length_append, length_replicate, length_singleton] at hlen hv
            exact ⟨by omega, by omega, hlast₀⟩
          · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v', ?_, rfl⟩))
            simp only [validV, mem_filter, mem_wUpTo]; exact ⟨by simp at hv; omega, hlast⟩
  have hsum_eq : ∑ v ∈ S0 ∪ S1 ∪ S2, wV v =
      1 + fcQ ^ 2 * sumV s + fcQ ^ 2 * geomQ s * fcF ^ 2 * sumV s := by
    rw [sum_union (disjoint_union_left.mpr ⟨hd0.2.1, hd0.2.2⟩), sum_union hd0.1,
      show ∑ v ∈ S0, wV v = 1 by simp [S0, wV, baT]]; congr 1
    · congr 1; rw [sum_image (fun _ _ _ _ h ↦ append_inj_left' h rfl), sumV, mul_sum]
      refine sum_congr rfl fun v hv ↦ ?_; simp only [validV, mem_filter] at hv
      have := baT_le v; dsimp [wV, f1]; rw [length_append, length_singleton, baT_appF, bR,
        show (if v.getLast? = some true then 1 else 0) = 0 by simp [hv.2], add_zero,
        show 2 * (v.length + 1) - 2 * baT v = 2 + (2 * v.length - 2 * baT v) by omega, pow_add]
      ring
    · rw [sum_image (fun _ h₁ _ h₂ heq ↦ inj_repT s h₁ h₂ (append_inj_left' heq rfl)),
        sum_product, geomQ, mul_sum, sumV, sum_mul, sum_mul]
      refine sum_congr rfl fun k _ ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
      have hba : baT (f2 (k, v)) = baT v + 1 := by
        dsimp [f2]; rw [baT_appF, replicate_succ', ← append_assoc, bR_appT, baT_repT]
      have := baT_le v; dsimp [wV, f2]
      rw [length_append, length_append, length_replicate, length_singleton, hba,
        show 2 * (v.length + (k + 1) + 1) - 2 * (baT v + 1) =
          (2 + 2 * k) + (2 * v.length - 2 * baT v) by omega,
        show 2 * (baT v + 1) = 2 + 2 * baT v by omega, pow_add, pow_add, pow_add]; ring
  intro n hn; rw [← hsum_eq, sumV, map_sum, map_sum]; refine sum_subset hsub fun v hv hv' ↦ ?_
  have hgt : s < v.length := by
    by_contra hle; push Not at hle; refine hv' (mem_filter.mpr ⟨mem_wUpTo.mpr hle, ?_⟩)
    rcases mem_union.mp hv with h01 | h2
    · rcases mem_union.mp h01 with h0 | h1
      · simp [mem_singleton.mp h0]
      · rcases mem_image.mp h1 with ⟨_, _, rfl⟩; simp [f1]
    · rcases mem_image.mp h2 with ⟨_, _, rfl⟩; simp [f2]
  have hle := baT_last_le v; have : 2 * baT v ≤ v.length := by split_ifs at hle <;> omega
  exact coeff_fcQ_lt (by omega) _
private lemma psEq_true_factor (s : ℕ) : psEq s (fcF ^ 2 * sumV s) ((2 - fcF) * invFcD) :=
  psEq_cancel (isUnit_fcF.mul isUnit_fcD) fun n hn ↦ by
    rw [show (fcF * fcD) * (fcF ^ 2 * sumV s) = (1 - fcQ ^ 2) * sumV s -
        (1 - fcQ ^ 2) * (fcQ ^ 2 * sumV s) - fcQ ^ 2 * fcF ^ 2 * sumV s by
          rw [fcF_mul_fcD]; dsimp [fcQ]; ring,
      show (fcF * fcD) * ((2 - fcF) * invFcD) = (2 - fcF) * fcF by
        linear_combination (2 - fcF) * fcF * fcD_mul_invFcD,
      map_sub, map_sub, psEq_mul (C := 1 - fcQ ^ 2) (psEq_sumV_rec s) n hn,
      show (1 - fcQ ^ 2) * (1 + fcQ ^ 2 * sumV s + fcQ ^ 2 * geomQ s * fcF ^ 2 * sumV s) =
        (1 - fcQ ^ 2) + (1 - fcQ ^ 2) * (fcQ ^ 2 * sumV s) +
        (fcQ ^ 2 * fcF ^ 2 * sumV s) * ((1 - fcQ ^ 2) * geomQ s) by ring, map_add, map_add,
      psEq_mul (C := fcQ ^ 2 * fcF ^ 2 * sumV s) (psEq_geom s) n hn, mul_one,
      show 1 - fcQ ^ 2 = (2 - fcF) * fcF by dsimp [fcQ]; ring]; ring
private lemma psEq_false_factor (s : ℕ) :
    psEq s (fcF + fcQ * geomQ s * fcF ^ 3 * sumV s) ((2 - fcF) * invFcD) := by
  have hu : IsUnit (2 - fcF) := isUnit_iff_constantCoeff.mpr <| by
    rw [show constantCoeff (2 - fcF) = 1 by
      rw [map_sub, map_ofNat, fcF, constantCoeff_fussCatalanSeries]; norm_num]; exact isUnit_one
  refine psEq_cancel (hu.mul isUnit_fcF) fun n hn ↦ ?_
  rw [show ((2 - fcF) * fcF) * (fcF + fcQ * geomQ s * fcF ^ 3 * sumV s) = (2 - fcF) * fcF ^ 2 +
      (fcQ * fcF ^ 3 * sumV s) * ((1 - fcQ ^ 2) * geomQ s) by dsimp [fcQ]; ring,
    map_add, psEq_mul (C := fcQ * fcF ^ 3 * sumV s) (psEq_geom s) n hn, mul_one,
    show fcQ * fcF ^ 3 * sumV s = fcQ * fcF * (fcF ^ 2 * sumV s) by ring,
    psEq_mul (C := fcQ * fcF) (psEq_true_factor s) n hn, ← map_add]
  congr 1; have hsum : fcF * fcD + fcQ = 2 - fcF := by rw [fcF_mul_fcD]; dsimp [fcQ]; ring
  linear_combination (2 - fcF) * fcF ^ 2 * fcD_mul_invFcD.symm + (2 - fcF) * fcF * invFcD * hsum
private noncomputable def abbaSum (N r : ℕ) (c : Bool) (F G : List Bool → PowerSeries ℚ) :=
  ∑ w ∈ wUpTo N, if coloredTrailingRun c w + 1 = r then X * (F (w ++ [c]) * G w) else 0
private lemma sum_wUpTo_shift (N : ℕ) (hN : 1 ≤ N) (c : Bool) (f : List Bool → PowerSeries ℚ)
    (h0 : ∀ w ∈ wUpTo N, w ∉ (wUpTo (N - 1)).image (· ++ [c]) → f w = 0) :
    ∑ w ∈ wUpTo N, f w = ∑ w' ∈ wUpTo (N - 1), f (w' ++ [c]) := by
  rw [← sum_subset (s₁ := (wUpTo (N - 1)).image (· ++ [c])) (fun _ hw ↦ by
      rcases mem_image.mp hw with ⟨_, hw', rfl⟩; rw [mem_wUpTo] at hw' ⊢; simp; omega) h0,
    sum_image (fun _ _ _ _ h ↦ append_inj_left' h rfl)]
private lemma psEq_true_H21 (s r N : ℕ) (hN : 4 * s + 2 * r + 2 ≤ N) (hodd : r % 2 = 1) :
    psEq s (abbaSum N r true H2 H1) (fcQ ^ r * (fcF ^ 2 * sumV s)) := by
  set t := r / 2; have hr_eq : r = 2 * t + 1 := by omega
  let g : List Bool → List Bool := fun v ↦ false :: dbl (v ++ replicate t true)
  have hg_sub : (validV s).image g ⊆ wUpTo N := fun _ hw ↦ by
    rcases mem_image.mp hw with ⟨_, hv, rfl⟩; simp only [validV, mem_filter, mem_wUpTo] at hv
    rw [mem_wUpTo]; simp [g, dbl_len]; omega
  intro n hn; rw [abbaSum, map_sum, ← sum_subset hg_sub]
  · rw [sum_image (fun _ _ _ _ h ↦ append_inj_left' (dbl_inj (List.cons.inj h).2) rfl),
      sumV, mul_sum, mul_sum, map_sum]
    refine sum_congr rfl fun v hv ↦ ?_; simp only [validV, mem_filter] at hv
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show coloredTrailingRun true (g v) + 1 = r by
        dsimp [g]; rw [trlT_dbl, trl_rep_ne hv.2]; omega) h,
      cons_append, H2_eq, H1_eq, mul_X_fcQ_fcF _ _ _ _ (by omega)]
    have := baT_le v; simp only [length_append, length_replicate, baT_repT]; congr 1; dsimp [wV]
    rw [show (v.length + t - baT v) + (v.length + t - baT v) + 1 =
        r + (2 * v.length - 2 * baT v) by omega,
      show 3 + baT v + (2 + baT v) - 3 = 2 + 2 * baT v by omega, pow_add, pow_add]; ring
  · intro w _ hw_not; split_ifs with htr <;> try simp
    by_cases hw1 : ∃ u, w = false :: dbl u
    · rcases hw1 with ⟨u, rfl⟩; obtain ⟨v, hv, hlast⟩ := list_pfx_rep true u
      have hu_eq : u = v ++ replicate t true := by
        rw [show t = coloredTrailingRun true u by rw [trlT_dbl] at htr; omega]; exact hv
      have hv_gt : s < v.length := by
        by_contra hle; push Not at hle
        exact hw_not (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_wUpTo.mpr hle, hlast⟩,
          by simp [g, hu_eq]⟩)
      rw [cons_append, H2_eq, H1_eq, mul_X_fcQ_fcF _ _ _ _ (by omega), hu_eq]
      have hle2 := baT_last_le v; have : 2 * baT v ≤ v.length := by split_ifs at hle2 <;> omega
      simp only [length_append, length_replicate, baT_repT]; exact coeff_fcQ_lt (by omega) _
    · push Not at hw1; rw [H1_zero hw1, mul_zero, mul_zero, map_zero]
private lemma coeff_abba_true_sum (s r : ℕ) (hr : 1 ≤ r) :
    coeff s (abbaSum (4 * s + 2 * r + 4) r true H1 H2 + abbaSum (4 * s + 2 * r + 4) r true H2 H1) =
      coeff s (fcQ ^ r * (fcF ^ 2 * sumV s)) := by
  let N := 4 * s + 2 * r + 4; by_cases hpar : r % 2 = 0
  · have h21 : abbaSum N r true H2 H1 = 0 := sum_eq_zero fun _ _ ↦ by
      split_ifs with htr <;> try rfl
      rw [H1_zero fun u hu ↦ by rw [hu, trlT_dbl] at htr; omega, mul_zero, mul_zero]
    have hsh : ∀ w, H1 ((w ++ [true]) ++ [true]) * H2 (w ++ [true]) =
        fcQ * (H2 (w ++ [true]) * H1 w) := fun w ↦ by
      cases hp : pD w with
      | none => simp [H2, pDE_app, hp]
      | some u =>
          have hw := pD_some.mp hp; subst hw; have := baT_le u
          rw [show (false :: dbl u ++ [true]) ++ [true] = false :: dbl (u ++ [true]) by simp [dbl],
            cons_append, H1_eq, H2_eq, H1_eq]; simp only [length_append, length_singleton, baT_appT]
          rw [show u.length + 1 - baT u = (u.length - baT u) + 1 by omega, pow_succ]; ring
    have h12 : abbaSum N r true H1 H2 = fcQ * abbaSum (N - 1) (r - 1) true H2 H1 := by
      rw [abbaSum, sum_wUpTo_shift N (by omega) true _ (fun w hw hw_not ↦ by
        split_ifs with htr <;> try rfl
        rw [H2_zero fun u hu ↦ hw_not (mem_image.mpr ⟨false :: dbl u,
          mem_wUpTo.mpr (by rw [mem_wUpTo, hu] at hw; simp at hw ⊢; omega), hu.symm⟩),
          mul_zero, mul_zero]), abbaSum, mul_sum]
      refine sum_congr rfl fun w' _ ↦ ?_; rw [trl_eq]
      split_ifs <;> first | omega | (rw [hsh]; ring) | simp
    rw [h21, add_zero, h12,
      psEq_mul (C := fcQ) (psEq_true_H21 s (r - 1) (N - 1) (by omega) (by omega)) s le_rfl]
    congr 1; rw [← mul_assoc, ← pow_succ', show r - 1 + 1 = r by omega]
  · have h12 : abbaSum N r true H1 H2 = 0 := sum_eq_zero fun _ _ ↦ by
      split_ifs with htr <;> try rfl
      rw [H2_zero fun u hu ↦ by
        rw [hu, show false :: (dbl u ++ [true]) = (false :: dbl u) ++ [true] by rfl,
          trl_eq, trlT_dbl] at htr; omega, mul_zero, mul_zero]
    rw [h12, zero_add]; exact psEq_true_H21 s r N (by omega) (by omega) s le_rfl
private lemma psEq_false_H03 (s r N : ℕ) (hN : 4 * s + 2 * r + 2 ≤ N) (hr : 1 ≤ r) :
    psEq s (abbaSum N r false H0 H3)
      (if r % 2 = 0 then fcQ ^ r * fcF else fcQ ^ r * (fcQ * geomQ s * fcF ^ 3 * sumV s)) := by
  have hall_false : ∀ u, (∃ m, u = replicate m false) ∨ ∃ k v₀ m,
      u = v₀ ++ replicate (k + 1) true ++ replicate m false ∧ v₀.getLast? ≠ some true := fun u ↦ by
    obtain ⟨v, hv, hlast⟩ := list_pfx_rep false u; cases v using List.reverseRecOn with
    | nil => exact Or.inl ⟨coloredTrailingRun false u, by simpa using hv⟩
    | append_singleton v' b => cases b with
      | false => exact (hlast (by simp)).elim
      | true =>
          obtain ⟨v₀, hv₀, hlast₀⟩ := list_pfx_rep true (v' ++ [true])
          exact Or.inr ⟨coloredTrailingRun true v', v₀, coloredTrailingRun false u, by
            rw [← trl_eq, ← hv₀, ← hv], hlast₀⟩
  have htr_fd : ∀ u,
      (∀ m, u = replicate m false → coloredTrailingRun false (false :: dbl u) = 2 * m + 1) ∧
      (∀ k v₀ m, u = v₀ ++ replicate (k + 1) true ++ replicate m false →
        coloredTrailingRun false (false :: dbl u) = 2 * m) := fun u ↦
    ⟨fun m hm ↦ by subst hm; rw [dbl_rep, ← replicate_succ, trl_replicate],
     fun k v₀ m hm ↦ by
      subst hm; rw [show dbl (v₀ ++ replicate (k + 1) true ++ replicate m false) =
          dbl (v₀ ++ replicate (k + 1) true) ++ dbl (replicate m false) by simp [dbl],
        dbl_rep, ← cons_append, trl_rep, replicate_succ', ← append_assoc,
        show false :: dbl (v₀ ++ replicate k true ++ [true]) =
          (false :: (dbl (v₀ ++ replicate k true) ++ [true])) ++ [true] by simp [dbl],
        trl_ne (by decide), zero_add]⟩
  by_cases hpar : r % 2 = 0
  · simp only [hpar, ↓reduceIte]; set t := r / 2 - 1; have hr_eq : r = 2 * t + 2 := by omega
    let w0 : List Bool := false :: dbl (replicate t false)
    intro n _; rw [abbaSum, sum_eq_single w0]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [(htr_fd _).1 t rfl]; omega) h, cons_append,
        H0_eq, H3_eq, mul_X_fcQ_fcF _ _ _ _ (by omega), length_replicate,
        show bR (replicate t false) = 0 by simpa [bR, baT] using bR_repF [] t,
        show t + 1 - 0 + (t - 0) + 1 = r by omega]; simp
    · intro w _ hne; split_ifs with htr <;> try rfl
      by_cases hw3 : ∃ u, w = false :: dbl u
      · rcases hw3 with ⟨u, rfl⟩; rcases hall_false u with ⟨m, rfl⟩ | ⟨k, v₀, m, rfl, _⟩
        · rw [(htr_fd _).1 m rfl] at htr; have hm : m = t := by omega
          subst hm; exact (hne rfl).elim
        · rw [(htr_fd _).2 k v₀ m rfl] at htr; omega
      · push Not at hw3; rw [H3_zero hw3, mul_zero, mul_zero]
    · intro hw0; exact (hw0 (mem_wUpTo.mpr (by simp [w0, dbl_len]; omega))).elim
  · simp only [hpar, ↓reduceIte]; set t := r / 2; have hr_eq : r = 2 * t + 1 := by omega
    have hbr_form : ∀ v k, bR (v ++ replicate (k + 1) true ++ replicate t false) = baT v + 1 :=
      fun _ _ ↦ by rw [bR_repF, replicate_succ', ← append_assoc, bR_appT, baT_repT]
    let g : ℕ × List Bool → List Bool := fun p ↦
      false :: dbl (p.2 ++ replicate (p.1 + 1) true ++ replicate t false)
    have hg_sub : (range (s + 1) ×ˢ validV s).image g ⊆ wUpTo N := fun _ hw ↦ by
      rcases mem_image.mp hw with ⟨⟨_, _⟩, hp, rfl⟩
      simp only [mem_product, mem_range, validV, mem_filter, mem_wUpTo] at hp
      rw [mem_wUpTo]; simp [g, dbl_len]; omega
    intro n hn; rw [abbaSum, map_sum, ← sum_subset hg_sub]
    · rw [sum_image (fun _ h₁ _ h₂ heq ↦ inj_repT s h₁ h₂
          (append_inj_left' (dbl_inj (List.cons.inj heq).2) rfl)),
        sum_product, geomQ, mul_sum, sumV, sum_mul, sum_mul, mul_sum, map_sum]
      refine sum_congr rfl fun k _ ↦ ?_; rw [mul_sum, mul_sum, map_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [g]; rw [(htr_fd _).2 k v t rfl]; omega) h,
        cons_append, H0_eq, H3_eq, mul_X_fcQ_fcF _ _ _ _ (by omega), hbr_form]
      have := baT_le v; simp only [length_append, length_replicate]; congr 1; dsimp [wV]
      rw [show v.length + (k + 1) + t + 1 - (baT v + 1) +
          (v.length + (k + 1) + t - (baT v + 1)) + 1 =
          r + (1 + 2 * k) + (2 * v.length - 2 * baT v) by omega,
        show 1 + (baT v + 1) + (3 + (baT v + 1)) - 3 = 3 + 2 * baT v by omega,
        pow_add, pow_add, pow_add, pow_add]; ring
    · intro w _ hw_not; split_ifs with htr <;> try simp
      by_cases hw3 : ∃ u, w = false :: dbl u
      · rcases hw3 with ⟨u, rfl⟩; rcases hall_false u with ⟨m, rfl⟩ | ⟨k, v₀, m, rfl, hlast₀⟩
        · rw [(htr_fd _).1 m rfl] at htr; omega
        · have hm : m = t := by rw [(htr_fd _).2 k v₀ m rfl] at htr; omega
          subst hm; have hgt : s < k ∨ s < v₀.length := by
            by_contra hle; push Not at hle
            exact hw_not (mem_image.mpr ⟨(k, v₀), mem_product.mpr ⟨mem_range.mpr (by omega),
              mem_filter.mpr ⟨mem_wUpTo.mpr hle.2, hlast₀⟩⟩, rfl⟩)
          rw [cons_append, H0_eq, H3_eq, mul_X_fcQ_fcF _ _ _ _ (by omega), hbr_form]
          have hle2 := baT_last_le v₀
          have : 2 * baT v₀ ≤ v₀.length := by split_ifs at hle2 <;> omega
          simp only [length_append, length_replicate]; exact coeff_fcQ_lt (by omega) _
      · push Not at hw3; rw [H3_zero hw3, mul_zero, mul_zero, map_zero]
private lemma coeff_abba_false_sum (s r : ℕ) (hr : 1 ≤ r) :
    coeff s (abbaSum (4 * s + 2 * r + 4) r false H0 H3 +
        abbaSum (4 * s + 2 * r + 4) r false H3 H0) =
      coeff s (fcQ ^ r * (fcF + fcQ * geomQ s * fcF ^ 3 * sumV s)) := by
  let N := 4 * s + 2 * r + 4; rw [map_add, psEq_false_H03 s r N (by omega) hr s le_rfl]
  by_cases hr1 : r = 1
  · subst hr1
    have h2 : abbaSum N 1 false H3 H0 = fcQ * fcF := by
      rw [abbaSum, sum_eq_single [] (fun _ _ hne ↦ by
          split_ifs with htr <;> try rfl
          rw [H0_zero hne fun u hu ↦ by
            rw [hu, show false :: (dbl u ++ [false]) = (false :: dbl u) ++ [false] by rfl,
              trl_eq] at htr; omega, mul_zero, mul_zero])
        (fun h ↦ (h (mem_wUpTo.mpr (by simp))).elim)]
      simp only [coloredTrailingRun_nil, zero_add, ↓reduceIte, List.nil_append,
        show H3 [false] = fcF ^ 3 by simpa [dbl, bR, baT] using H3_eq [], H0]
      rw [← mul_assoc, ← fcQ_eq]
    rw [h2, ← map_add]; congr 1; simp [mul_add, add_comm]
  · have hsh : ∀ w, H3 ((w ++ [false]) ++ [false]) * H0 (w ++ [false]) =
        fcQ * (H0 (w ++ [false]) * H3 w) := fun w ↦ by
      cases hp : pD w with
      | none => simp [H0, pDE_app, hp]
      | some u =>
          have hw := pD_some.mp hp; subst hw; have := bR_le u
          rw [show (false :: dbl u ++ [false]) ++ [false] = false :: dbl (u ++ [false]) by
            simp [dbl], cons_append, H3_eq, H0_eq, H3_eq]
          simp only [length_append, length_singleton, bR_appF]
          rw [show u.length + 1 - bR u = (u.length - bR u) + 1 by omega, pow_succ]; ring
    have h2 : abbaSum N r false H3 H0 = fcQ * abbaSum (N - 1) (r - 1) false H0 H3 := by
      rw [abbaSum, sum_wUpTo_shift N (by omega) false _ (fun w hw hw_not ↦ by
        split_ifs with htr <;> try rfl
        rw [H0_zero (by intro h; subst h; simp at htr; omega) fun u hu ↦
          hw_not (mem_image.mpr ⟨false :: dbl u,
            mem_wUpTo.mpr (by rw [mem_wUpTo, hu] at hw; simp at hw ⊢; omega), hu.symm⟩),
          mul_zero, mul_zero]), abbaSum, mul_sum]
      refine sum_congr rfl fun w' _ ↦ ?_; rw [trl_eq]
      split_ifs <;> first | omega | (rw [hsh]; ring) | simp
    rw [h2, psEq_mul (C := fcQ) (psEq_false_H03 s (r - 1) (N - 1) (by omega) (by omega)) s le_rfl,
      ← map_add]; congr 1
    by_cases hpar : r % 2 = 0
    · simp only [hpar, show ¬((r - 1) % 2 = 0) by omega, ↓reduceIte, ← mul_assoc, ← pow_succ',
        show r - 1 + 1 = r by omega]; ring
    · simp only [hpar, show (r - 1) % 2 = 0 by omega, ↓reduceIte, ← mul_assoc, ← pow_succ',
        show r - 1 + 1 = r by omega]; ring
/-- **Two-color `(abba)^s` Fuss–Catalan down-step count**: for `1 ≤ r`, the down-steps of run
length `r` for `abbaColor s` equal `2 * (C(3s, s - r) - C(3s, s - r - 1))`. -/
theorem coloredWalkDownSteps_abba (s r : ℕ) (hr : 1 ≤ r) :
    (coloredWalkDownSteps (abbaColor s) [] r : ℤ) =
      2 * ((if r ≤ s then ((3 * s).choose (s - r) : ℤ) else 0) -
        (if r + 1 ≤ s then ((3 * s).choose (s - r - 1) : ℤ) else 0)) := by
  rcases s with _ | s'
  · simp [show ¬(r ≤ 0) by omega, show ¬(r + 1 ≤ 0) by omega]
  · set s := s' + 1; let N := 4 * s + 2 * r + 4
    suffices hq : (coloredWalkDownSteps (abbaColor s) [] r : ℚ) =
        2 * ((if r ≤ s then ((3 * s).choose (s - r) : ℚ) else 0) -
          (if r + 1 ≤ s then ((3 * s).choose (s - r - 1) : ℚ) else 0)) by
      exact Int.cast_injective (α := ℚ) (by simpa [apply_ite (Int.cast (R := ℚ))] using hq)
    rw [coloredWalkDownSteps_abba_eq_sum s r N (by omega), sum_comm, Nat.cast_sum]
    have h4mul (f : ℕ → ℚ) : ∑ j ∈ range (4 * s), f j =
        ∑ a ∈ range s, (f (4 * a) + f (4 * a + 1) + f (4 * a + 2) + f (4 * a + 3)) := by
      induction s with | zero => simp | succ k ih =>
        rw [show 4 * (k + 1) = 4 * k + 4 by omega, sum_range_succ, sum_range_succ,
          sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
    have hphase : ∀ m < 4, ∀ c (F G : PowerSeries ℚ) w, (∀ a, aBit (4 * a + m) = c) →
        (∀ a, coeff a F = (listWalkCount (aPfx (4 * a + m)) (w ++ [c]) : ℚ)) →
        (∀ a, coeff a G = (listWalkCount (aPfx (4 * a + (3 - m))) w : ℚ)) →
        (∑ a ∈ range s, ((if coloredTrailingRun (aBit (4 * a + m)) w + 1 = r then
            listWalkCount (aPfx (4 * a + m)) (w ++ [aBit (4 * a + m)]) *
              listWalkCount (aPfx (4 * s - 1 - (4 * a + m))) w else 0 : ℕ) : ℚ)) =
          if coloredTrailingRun c w + 1 = r then coeff s (X * (F * G)) else 0 :=
      fun m hm _ F G _ hb hF hG ↦ by
        split_ifs with htr
        · rw [show s = s' + 1 from rfl, coeff_succ_X_mul, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a F * coeff b G)]
          refine sum_congr rfl fun a ha ↦ ?_; rw [mem_range] at ha
          rw [hb a, show 4 * s - 1 - (4 * a + m) = 4 * (s' - a) + (3 - m) by omega,
            hF a, hG (s' - a)]; simp [htr]
        · exact sum_eq_zero fun a _ ↦ by simp [hb a, htr]
    have hinner : ∀ w ∈ wUpTo N, ((∑ j ∈ range (4 * s), if coloredTrailingRun (aBit j) w + 1 =
      r then
            listWalkCount (aPfx j) (w ++ [aBit j]) *
              listWalkCount (aPfx (4 * s - 1 - j)) w else 0 : ℕ) : ℚ) =
        coeff s ((if coloredTrailingRun true w + 1 = r then X * (H1 (w ++ [true]) * H2 w) else 0) +
          (if coloredTrailingRun true w + 1 = r then X * (H2 (w ++ [true]) * H1 w) else 0) +
          ((if coloredTrailingRun false w + 1 = r then X * (H0 (w ++ [false]) * H3 w) else 0) +
           (if coloredTrailingRun false w + 1 = r then X * (H3 (w ++ [false]) * H0 w) else 0))) :=
      fun w _ ↦ by
        rw [Nat.cast_sum, h4mul, sum_add_distrib, sum_add_distrib, sum_add_distrib]
        have hs0 := hphase 0 (by omega) false _ _ w (fun _ ↦ by simp [aBit])
          (fun a ↦ (coeff_H_eq a).1 _) (fun a ↦ (coeff_H_eq a).2.2.2 _)
        simp only [add_zero] at hs0
        rw [hs0, hphase 1 (by omega) true _ _ w (fun _ ↦ by simp [aBit])
            (fun a ↦ (coeff_H_eq a).2.1 _) (fun a ↦ (coeff_H_eq a).2.2.1 _),
          hphase 2 (by omega) true _ _ w (fun _ ↦ by simp [aBit]) (fun a ↦ (coeff_H_eq a).2.2.1 _)
            (fun a ↦ (coeff_H_eq a).2.1 _),
          hphase 3 (by omega) false _ _ w (fun _ ↦ by simp [aBit]) (fun a ↦ (coeff_H_eq a).2.2.2 _)
            (fun a ↦ (coeff_H_eq a).1 _), map_add, map_add, map_add]
        split_ifs <;> (try simp only [map_zero, add_zero, zero_add]); ring
    rw [sum_congr rfl hinner, ← map_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      map_add, ← abbaSum, ← abbaSum, ← abbaSum, ← abbaSum, coeff_abba_true_sum s r hr,
      coeff_abba_false_sum s r hr, psEq_mul (C := fcQ ^ r) (psEq_true_factor s) s le_rfl,
      psEq_mul (C := fcQ ^ r) (psEq_false_factor s) s le_rfl, ← mul_assoc,
      coeff_abba_target s r hr]; ring
end Abba

/-! ### 4. Even Noncrossing Partition Fattening -/
section Fattening
open TauCeti (orbitCount NoncrossingPartition PerfectMatching)
open Equiv (Perm)
private abbrev NCP (k : ℕ) := NoncrossingPartition (univ : Finset (Fin k))
private abbrev OrbQ {α : Type*} (H : Subgroup (Perm α)) := MulAction.orbitRel.Quotient H α
private def pSplit {k m : ℕ} (hm : 2 * k = m) : Fin k ⊕ Fin k ≃ Fin m where
  toFun | Sum.inl i => ⟨2 * i.1 + 1, by omega⟩ | Sum.inr j => ⟨2 * j.1, by omega⟩
  invFun x := if x.1 % 2 = 1 then Sum.inl ⟨x.1 / 2, by omega⟩ else Sum.inr ⟨x.1 / 2, by omega⟩
  left_inv
    | Sum.inl _ => by dsimp; split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
    | Sum.inr _ => by dsimp; split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
  right_inv _ := by dsimp; split_ifs <;> (ext; dsimp; omega)
private def bpP {k : ℕ} (σ : Perm (Fin k)) : Perm (Fin k ⊕ Fin k) :=
  ⟨Sum.elim (Sum.inr ∘ σ) (Sum.inl ∘ σ.symm), Sum.elim (Sum.inr ∘ σ) (Sum.inl ∘ σ.symm),
    fun | Sum.inl _ | Sum.inr _ => by simp, fun | Sum.inl _ | Sum.inr _ => by simp⟩
private def bpM {k m : ℕ} (hm : 2 * k = m) (σ : Perm (Fin k)) : PerfectMatching (Fin m) :=
  PerfectMatching.mk ((pSplit hm).permCongr (bpP σ))
    (fun x ↦ by obtain ⟨_ | _, rfl⟩ := (pSplit hm).surjective x <;> simp [bpP])
    (fun x hx ↦ by
      obtain ⟨_ | _, rfl⟩ := (pSplit hm).surjective x <;>
        (rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hx
         nomatch (pSplit hm).injective hx))
private lemma bpM_inl {k m : ℕ} (hm : 2 * k = m) (σ : Perm (Fin k)) (i : Fin k) :
    (bpM hm σ).val (pSplit hm (Sum.inl i)) = pSplit hm (Sum.inr (σ i)) := by simp [bpM, bpP]
private lemma bpM_inr {k m : ℕ} (hm : 2 * k = m) (σ : Perm (Fin k)) (j : Fin k) :
    (bpM hm σ).val (pSplit hm (Sum.inr j)) = pSplit hm (Sum.inl (σ.symm j)) := by simp [bpM, bpP]
private lemma orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β] (τ₁ : Perm α) (τ₂ : Perm β) :
    orbitCount (Perm.sumCongr τ₁ τ₂) = orbitCount τ₁ + orbitCount τ₂ := by
  have hz : ∀ n : ℤ, (Perm.sumCongr τ₁ τ₂) ^ n = Perm.sumCongr (τ₁ ^ n) (τ₂ ^ n) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => ext x; cases x <;> rfl
    | succ _ ih => ext x; cases x <;> simp [zpow_add_one, ih]
    | pred _ ih => ext x; cases x <;> simp [zpow_sub_one, ih]
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def, TauCeti.orbitCount_def, ← Nat.card_sum]
  exact Nat.card_congr ⟨Quotient.lift (Sum.map (Quotient.mk _) (Quotient.mk _)) fun s₁ s₂ ⟨n, hn⟩ ↦
    by
      rw [hz] at hn; rcases s₁ with _ | _ <;> rcases s₂ with _ | _ <;>
        simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq] at hn
      · exact congrArg Sum.inl (Quotient.sound ⟨n, hn⟩)
      · exact congrArg Sum.inr (Quotient.sound ⟨n, hn⟩),
    Sum.elim (Quotient.lift (Quotient.mk _ ∘ Sum.inl) fun _ _ ⟨n, hn⟩ ↦ Quotient.sound
        ⟨n, by rw [hz]; simpa using hn⟩)
      (Quotient.lift (Quotient.mk _ ∘ Sum.inr) fun _ _ ⟨n, hn⟩ ↦ Quotient.sound
        ⟨n, by rw [hz]; simpa using hn⟩),
    fun q ↦ Quotient.inductionOn q fun s ↦ by cases s <;> rfl,
    fun s ↦ by rcases s with q | q <;> exact Quotient.inductionOn q fun _ ↦ rfl⟩
private lemma fp_toFP {α : Type*} [Fintype α] [LinearOrder α] (D : PerfectMatching α) :
    D.toFinpartition.formPerm = D.val := Equiv.ext fun x ↦ by
  have hm := D.toFinpartition.formPerm_apply_mem_part (mem_univ x)
  rw [D.part_toFinpartition, mem_insert, mem_singleton] at hm
  exact hm.resolve_left fun h1 ↦ by
    have hc := D.toFinpartition.formPerm_apply_eq_self_iff.mp h1
    rw [D.part_toFinpartition, card_pair (D.apply_ne x).symm] at hc; omega
private lemma nc_bpM {k m : ℕ} (hm : 2 * k = m) (π : NCP k) :
    (bpM hm π.1.formPerm).toFinpartition.IsNoncrossing := by
  subst hm; rcases eq_or_ne k 0 with rfl | hk
  · rw [Finpartition.isNoncrossing_iff]; intro _ _ _ _ a; exact Fin.elim0 a
  · set σ := π.1.formPerm; set D := bpM rfl σ
    have hconj : (pSplit rfl).permCongr (Perm.sumCongr (σ⁻¹ * finRotate k) σ) =
        D.val * finRotate (2 * k) := Equiv.ext fun x ↦ by
      obtain ⟨i | j, rfl⟩ := (pSplit rfl).surjective x <;>
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, Perm.mul_apply]
      · rw [show finRotate (2 * k) (pSplit rfl (Sum.inl i)) =
          pSplit rfl (Sum.inr (finRotate k i)) by
            ext; simp only [pSplit, Equiv.coe_fn_mk, Fin.coe_finRotate_eq_ite]; split_ifs <;> omega,
          bpM_inr]; rfl
      · rw [show finRotate (2 * k) (pSplit rfl (Sum.inr j)) = pSplit rfl (Sum.inl j) by
          ext; simp only [pSplit, Equiv.coe_fn_mk, Fin.coe_finRotate_eq_ite]; split_ifs <;> omega,
          bpM_inl]
    have hsum : orbitCount D.val + orbitCount (D.val⁻¹ * finRotate (2 * k)) = 2 * k + 1 := by
      have h1 : 2 * orbitCount D.val = 2 * k := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using D.prop.two_mul_orbitCount
      rw [show D.val⁻¹ = D.val from Equiv.ext fun x ↦ Perm.inv_eq_iff_eq.mpr
        (D.apply_apply x).symm, ← hconj, Equiv.orbitCount_permCongr, orbitCount_sumCongr]
      have := NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate hk π
      dsimp only [σ]; omega
    obtain ⟨Q, hQ⟩ := (NoncrossingPartition.orbitCount_add_orbitCount_inv_mul_finRotate_eq_iff
      (by omega : 2 * k ≠ 0)).mp hsum
    rw [← fp_toFP D] at hQ; exact Finpartition.formPerm_injective hQ.symm ▸ Q.2
private noncomputable def fattenEquiv' {k m : ℕ} (hm : 2 * k = m) :
    NCP k ≃ {D : Finpartition (univ : Finset (Fin m)) // D ∈ ncPairingFinset m} := by
  let f (π : NCP k) : {D : Finpartition (univ : Finset (Fin m)) // D ∈ ncPairingFinset m} :=
    ⟨(bpM hm π.1.formPerm).toFinpartition,
      mem_ncPairingFinset_iff.mpr ⟨nc_bpM hm π, (bpM hm _).isPairing_toFinpartition⟩⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun π₁ π₂ h ↦
    Subtype.ext <| Finpartition.formPerm_injective (Equiv.ext fun i ↦ by
      have hfp : (bpM hm π₁.1.formPerm).val = (bpM hm π₂.1.formPerm).val := by
        simpa [f, fp_toFP] using congrArg (fun x : {D // _} ↦ x.1.formPerm) h
      have hi := congrArg (fun g : Perm _ ↦ g (pSplit hm (Sum.inl i))) hfp
      rw [bpM_inl, bpM_inl] at hi; exact Sum.inr.inj ((pSplit hm).injective hi)), ?_⟩)
  subst hm; rw [NoncrossingPartition.card_fin_eq_catalan,
    ← NoncrossingPartition.card_isPairing_fin_eq_catalan]
  exact Fintype.card_congr ⟨fun P ↦ ⟨P.1.1, mem_ncPairingFinset_iff.mpr ⟨P.1.2, P.2⟩⟩,
    fun D ↦ ⟨⟨D.1, (mem_ncPairingFinset_iff.mp D.2).1⟩, (mem_ncPairingFinset_iff.mp D.2).2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma even_iff_mono (s : ℕ) (hm : 2 * (2 * s) = 4 * s) (π : NCP (2 * s)) :
    (∀ B ∈ π.1.parts, Even #B) ↔ ∀ B ∈ (bpM hm π.1.formPerm).toFinpartition.parts,
        ∀ a ∈ B, ∀ b ∈ B, abbaColor s a = abbaColor s b := by
  have hcol : ∀ i j : Fin (2 * s),
      abbaColor s (pSplit hm (Sum.inl i)) = abbaColor s (pSplit hm (Sum.inr j)) ↔
        i.1 % 2 ≠ j.1 % 2 := fun _ _ ↦ by
    simp only [abbaColor_apply, decide_eq_decide, pSplit, Equiv.coe_fn_mk]; omega
  have hmono : (∀ B ∈ (bpM hm π.1.formPerm).toFinpartition.parts,
        ∀ a ∈ B, ∀ b ∈ B, abbaColor s a = abbaColor s b) ↔
      ∀ i : Fin (2 * s), i.1 % 2 ≠ (π.1.formPerm i).1 % 2 :=
    ⟨fun h i ↦ (hcol i _).mp (h _
      ((bpM hm π.1.formPerm).toFinpartition.part_mem.2 (mem_univ (pSplit hm (Sum.inl i)))) _
      (by rw [(bpM hm _).part_toFinpartition]; simp) _
      (by rw [(bpM hm _).part_toFinpartition, bpM_inl]; simp)),
     fun h B hB a ha b hb ↦ by
      rw [show B = {a, (bpM hm π.1.formPerm).val a} by
        rw [← (bpM hm _).part_toFinpartition a, (bpM hm _).toFinpartition.part_eq_of_mem hB ha],
        mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl <;> try rfl
      obtain ⟨u | v, rfl⟩ := (pSplit hm).surjective a
      · rw [bpM_inl]; exact (hcol u _).mpr (h u)
      · rw [bpM_inr]; have hv := h (π.1.formPerm.symm v); rw [Equiv.apply_symm_apply] at hv
        exact ((hcol _ v).mpr hv).symm⟩
  rw [hmono]; constructor
  · intro heven i; set j := π.1.formPerm i; set P := π.1.part i
    have ⟨hPmem, him, hjm⟩ : P ∈ π.1.parts ∧ i ∈ P ∧ j ∈ P :=
      ⟨π.1.part_mem.2 (mem_univ i), π.1.mem_part_self.2 (mem_univ i),
        π.1.formPerm_apply_mem_part (mem_univ i)⟩
    have hjne : j ≠ i := fun h ↦ by
      have hle : #P ≤ 1 := π.1.formPerm_apply_eq_self_iff.mp h; obtain ⟨_, _⟩ := heven P hPmem
      have : 0 < #P := card_pos.mpr ⟨i, him⟩; omega
    set a := min i j; set b := max i j
    have hab : a < b := lt_of_le_of_ne min_le_max (by rcases lt_or_gt_of_ne hjne with h | h <;>
      simp [a, b, min_eq_left h.le, max_eq_right h.le, min_eq_right h.le, max_eq_left h.le, h.ne])
    have ham : a ∈ P := by rcases min_choice i j with h | h <;> simp [a, h, him, hjm]
    have hbm : b ∈ P := by rcases max_choice i j with h | h <;> simp [b, h, him, hjm]
    let T : Finset (Fin (2 * s)) := univ.filter fun x ↦ a < x ∧ x < b
    have hPT_even : Even #(P ∩ T) := by
      have hfp := (π.1.formPerm_apply_eq_iff (mem_univ i)).mp (rfl : π.1.formPerm i = j)
      by_cases hij : i < j
      · have h0 : P ∩ T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          simp only [T, mem_inter, mem_filter, mem_univ, true_and, a, b, min_eq_left hij.le,
            max_eq_right hij.le] at hx
          exact absurd (hfp.2.1 hij x hx.1 hx.2.1) (not_le_of_gt hx.2.2)
        rw [h0, card_empty]; exact ⟨0, rfl⟩
      · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) hjne
        have hsub : {j, i} ⊆ P := fun _ hx ↦ by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        rw [show P ∩ T = P \ {j, i} by
          ext x; simp only [T, mem_inter, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert,
            mem_singleton, a, b, min_eq_right hji.le, max_eq_left hji.le]
          refine ⟨fun ⟨hP, _, _⟩ ↦ ⟨hP, fun h ↦ by rcases h with rfl | rfl <;> omega⟩,
            fun ⟨hP, hne⟩ ↦ ⟨hP, ?_⟩⟩
          have hle := hfp.2.2 (le_of_not_gt hij) x hP
          exact ⟨lt_of_le_of_ne hle.1 (fun h ↦ hne (Or.inl h.symm)),
            lt_of_le_of_ne hle.2 (fun h ↦ hne (Or.inr h))⟩,
          card_sdiff, inter_eq_left.mpr hsub, card_pair hjne]
        obtain ⟨m, _⟩ := heven P hPmem
        have : 2 ≤ #P := (card_pair hjne).symm.trans_le (card_le_card hsub)
        exact ⟨m - 1, by omega⟩
    have hTeven : Even #T := by
      rw [show T = (P ∩ T) ∪ ((π.1.parts.erase P).filter (· ⊆ T)).biUnion id by
          ext x; simp only [mem_union, mem_inter, mem_biUnion, mem_filter, mem_erase, id_eq]
          refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.right fun ⟨_, ⟨_, hsub⟩, hx⟩ ↦ hsub hx⟩
          by_cases hxP : x ∈ P
          · exact Or.inl ⟨hxP, hx⟩
          · have hxm := π.1.mem_part_self.2 (mem_univ x); have hpm := π.1.part_mem.2 (mem_univ x)
            have hne : π.1.part x ≠ P := fun h ↦ hxP (h ▸ hxm)
            refine Or.inr ⟨π.1.part x, ⟨⟨hne, hpm⟩, fun y hyB ↦ ?_⟩, hxm⟩
            by_contra hyT; simp only [T, mem_filter, mem_univ, true_and] at hx hyT
            have hd := π.1.disjoint hpm hPmem hne; have hnc := Finpartition.isNoncrossing_iff.mp π.2
            have hya : y ≠ a := fun h ↦ Finset.disjoint_left.mp hd hyB (h ▸ ham)
            rcases lt_or_gt_of_ne hya with hyl | hyg
            · exact hne (hnc _ hpm _ hPmem _ hyB _ ham _ hxm _ hbm hyl hx.1 hx.2)
            · have hyb : y ≠ b := fun h ↦ Finset.disjoint_left.mp hd hyB (h ▸ hbm)
              exact hne.symm (hnc _ hPmem _ hpm _ ham _ hxm _ hbm _ hyB hx.1 hx.2
                (lt_of_le_of_ne (not_lt.mp fun h ↦ hyT ⟨hyg, h⟩) hyb.symm)),
        card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [mem_inter, mem_biUnion, mem_filter, mem_erase, id_eq] at h1 h2
          rcases h2 with ⟨_, ⟨⟨hBP, hB⟩, _⟩, hxB⟩
          exact Finset.disjoint_left.mp (π.1.disjoint hB hPmem hBP) hxB h1.1),
        card_biUnion fun _ h₁ _ h₂ hne ↦ π.1.disjoint (mem_erase.mp (mem_filter.mp h₁).1).2
          (mem_erase.mp (mem_filter.mp h₂).1).2 hne]
      exact hPT_even.add (even_sum _ fun B hB ↦ heven B (mem_erase.mp (mem_filter.mp hB).1).2)
    have hTcard : #T = b.1 - a.1 - 1 := by
      rw [← Nat.card_Ioo]; exact card_bij (fun x _ ↦ x.1)
        (fun _ hx ↦ mem_Ioo.mpr (by simpa [T] using hx)) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, by rw [mem_Ioo] at hn; omega⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hn).1, (mem_Ioo.mp hn).2⟩, rfl⟩)
    rcases hTeven with ⟨_, _⟩; have : a.1 < b.1 := hab
    rcases lt_or_gt_of_ne hjne with h | h <;>
      simp only [a, b, min_eq_left h.le, max_eq_right h.le, min_eq_right h.le,
        max_eq_left h.le] at hTcard this <;> omega
  · intro hpar B hB
    have hcard : #(B.filter fun x ↦ x.1 % 2 = 0) = #(B.filter fun x ↦ x.1 % 2 = 1) :=
      card_bij (fun x _ ↦ π.1.formPerm x) (fun x hx ↦ by
          simp only [mem_filter] at hx ⊢; have := hpar x
          exact ⟨by rw [← π.1.part_eq_of_mem hB hx.1]
                    exact π.1.formPerm_apply_mem_part (mem_univ x),
            by omega⟩) (fun _ _ _ _ h ↦ π.1.formPerm.injective h) (fun y hy ↦ by
          simp only [mem_filter] at hy; have := hpar (π.1.formPerm.symm y)
          rw [Equiv.apply_symm_apply] at this
          exact ⟨π.1.formPerm.symm y, mem_filter.mpr ⟨by
            rw [← π.1.part_eq_of_mem hB hy.1]; exact π.1.formPerm_symm_apply_mem_part (mem_univ y),
            by omega⟩, Equiv.apply_symm_apply _ y⟩)
    rw [show B = (B.filter fun x ↦ x.1 % 2 = 0) ∪ (B.filter fun x ↦ x.1 % 2 = 1) by
        ext x; simp only [mem_union, mem_filter]
        exact ⟨fun hx ↦ by rcases Nat.mod_two_eq_zero_or_one x.1 with h | h <;> simp [hx, h],
          fun h ↦ h.elim And.left And.left⟩,
      card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega),
      hcard]; exact ⟨_, rfl⟩
private lemma card_eq_quot {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finpartition (univ : Finset α)) (s : Setoid α) (hs : ∀ x y, s x y ↔ R.SameBlock x y) :
    #R.parts = Nat.card (Quotient s) := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun B ↦ Quotient.mk s (R.partRep B.2),
    Quotient.lift (fun x ↦ ⟨R.part x, R.part_mem.2 (mem_univ x)⟩) fun x y hxy ↦ Subtype.ext <|
      let ⟨_, hB, hx, hy⟩ := (sameBlock_iff _ x y).mp ((hs x y).mp hxy)
      (R.part_eq_of_mem hB hx).trans (R.part_eq_of_mem hB hy).symm,
    fun B ↦ Subtype.ext (R.part_partRep B.2),
    fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound <| (hs _ _).mpr <|
      (sameBlock_iff _ _ _).mpr ⟨_, R.part_mem.2 (mem_univ x),
        R.partRep_mem (R.part_mem.2 (mem_univ x)), R.mem_part_self.2 (mem_univ x)⟩⟩
private lemma card_sup_bpM {k m : ℕ} (hm : 2 * k = m) (σ τ : Perm (Fin k)) :
    #((bpM hm σ).toFinpartition ⊔ (bpM hm τ).toFinpartition).parts = orbitCount (σ⁻¹ * τ) := by
  classical
  subst hm; set D₁ := bpM rfl σ; set D₂ := bpM rfl τ
  let rGen := Relation.EqvGen.setoid fun a b : Fin (2 * k) ↦ b = D₂.val a ∨ b = D₁.val a
  have hsb : ∀ (D : PerfectMatching (Fin (2 * k))) a b,
      D.toFinpartition.SameBlock a b ↔ b = a ∨ b = D.val a := fun D a b ↦ by
    rw [sameBlock_comm, sameBlock_iff_mem_part, D.part_toFinpartition, mem_insert, mem_singleton]
  have hrel : ∀ x y, rGen x y ↔ (D₁.toFinpartition ⊔ D₂.toFinpartition).SameBlock x y := fun x y ↦
    ⟨fun h ↦ by
      induction h with
      | rel u _ huv =>
          exact huv.elim (· ▸ SameBlock.mono le_sup_right ((hsb D₂ u _).mpr (Or.inr rfl)))
            (· ▸ SameBlock.mono le_sup_left ((hsb D₁ u _).mpr (Or.inr rfl)))
      | refl u => exact (D₁.toFinpartition ⊔ D₂.toFinpartition).sameBlock_refl (mem_univ u)
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂,
     fun h ↦ by
      have hle : D₁.toFinpartition ⊔ D₂.toFinpartition ≤ ofSetoid rGen := sup_le
        (by rw [le_iff_sameBlock]; intro a _ b _ hab
            rw [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel]
            exact ((hsb D₁ a b).mp hab).elim (· ▸ .refl _) (· ▸ .rel _ _ (Or.inr rfl)))
        (by rw [le_iff_sameBlock]; intro a _ b _ hab
            rw [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel]
            exact ((hsb D₂ a b).mp hab).elim (· ▸ .refl _) (· ▸ .rel _ _ (Or.inl rfl)))
      have h2 := SameBlock.mono hle h
      rwa [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel] at h2⟩
  have h2 := D₁.prop.two_mul_card_quotient_eqvGen D₂.prop
  have hconj : (pSplit rfl).permCongr (Perm.sumCongr (σ⁻¹ * τ) (σ * τ⁻¹)) = D₁.val * D₂.val :=
    Equiv.ext fun x ↦ by
      obtain ⟨i | j, rfl⟩ := (pSplit rfl).surjective x <;>
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, Perm.mul_apply]
      · exact (bpM_inr rfl σ (τ i)).symm.trans (by rw [bpM_inl rfl τ i])
      · exact (bpM_inl rfl σ (τ.symm j)).symm.trans (by rw [bpM_inr rfl τ j])
  have horb : orbitCount (D₁.val * D₂.val) = 2 * orbitCount (σ⁻¹ * τ) := by
    rw [← hconj, Equiv.orbitCount_permCongr, orbitCount_sumCongr, two_mul,
      TauCeti.orbitCount_mul_comm σ τ⁻¹, ← Perm.orbitCount_inv (τ⁻¹ * σ), _root_.mul_inv_rev,
      inv_inv]
  rw [card_eq_quot _ rGen hrel]
  change 2 * Nat.card (Quotient rGen) = orbitCount (D₁.val * D₂.val) at h2; omega
private lemma card_sup_fNC {k m : ℕ} (hm : 2 * k = m) (π σ : NCP k) :
    #((bpM hm π.1.formPerm).toFinpartition ⊔ (bpM hm σ.1.formPerm).toFinpartition).parts +
      #π.1.parts + #σ.1.parts = k + 2 * #(π.1 ⊔ σ.1).parts := by
  rw [card_sup_bpM]; rcases eq_or_ne k 0 with rfl | hk
  · have h0 (P : Finpartition (univ : Finset (Fin 0))) : #P.parts = 0 := by
      rw [← P.orbitCount_formPerm, Subsingleton.elim P.formPerm 1, TauCeti.orbitCount_one]; simp
    simp [h0, Subsingleton.elim (π.1.formPerm⁻¹ * σ.1.formPerm) 1, TauCeti.orbitCount_one]
  · set pπ := π.1.formPerm; set pσ := σ.1.formPerm; set δ := pπ * (finRotate k)⁻¹
    obtain ⟨L, hswap, hprod, hlen⟩ :=
      δ.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
    have horb_δ : orbitCount δ + orbitCount pπ = k + 1 := by
      rw [← Perm.orbitCount_inv δ, show δ⁻¹ = finRotate k * pπ⁻¹ by simp [δ, _root_.mul_inv_rev],
        TauCeti.orbitCount_mul_comm, add_comm]
      exact NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate hk π
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlen
    have hL_prod : L.prod * finRotate k = pπ := by simp [hprod, δ]
    have hbase : orbitCount (finRotate k) + orbitCount pσ⁻¹ + orbitCount (pσ⁻¹ * finRotate k) =
        Nat.card (Fin k) + 2 * Nat.card (OrbQ (Subgroup.closure {finRotate k, pσ⁻¹})) := by
      let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      have hw : ∀ n < k, (((finRotate k) ^ n) i₀ : ℕ) = n := fun n ↦ by
        induction n with | zero => intro _; rfl | succ n ih =>
          intro hn; rw [pow_succ', Perm.mul_apply,
            Fin.coe_finRotate_of_add_one_lt (by rw [ih (by omega)]; exact hn), ih (by omega)]
      let _ : Unique (OrbQ (Subgroup.closure {finRotate k, pσ⁻¹})) :=
        ⟨⟨Quotient.mk _ i₀⟩, fun q ↦ Quotient.inductionOn q fun j ↦ Quotient.sound <|
          ⟨⟨(finRotate k) ^ j.1, pow_mem (Subgroup.subset_closure (by simp)) j.1⟩,
            Fin.ext (hw j.1 j.2)⟩⟩
      rw [show orbitCount (finRotate k) = 1 by rw [TauCeti.orbitCount_finRotate]; simp [hk],
        Perm.orbitCount_inv pσ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_unique]
      have := NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate hk σ
      dsimp only [pσ]; omega
    have hbound : ∀ M : List (Perm (Fin k)), (∀ g ∈ M, g.IsSwap) →
        orbitCount (M.prod * finRotate k) ≤ M.length + 1 := fun M ↦ by
      induction M with | nil => intro _; simp [TauCeti.orbitCount_finRotate, hk] | cons g M ih =>
        intro hM; obtain ⟨a, b, hab, rfl⟩ := hM g (by simp)
        have := ih fun x hx ↦ hM x (by simp [hx]); rw [List.prod_cons, mul_assoc, List.length_cons]
        by_cases hsc : (M.prod * finRotate k).SameCycle a b
        · rw [TauCeti.orbitCount_swap_mul_of_sameCycle hab hsc]; omega
        · have := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hsc; omega
    have hstep : ∀ M : List (Perm (Fin k)), (∀ g ∈ M, g.IsSwap) →
        orbitCount (M.prod * finRotate k) = M.length + 1 →
        orbitCount (M.prod * finRotate k) + orbitCount pσ⁻¹ +
          orbitCount (pσ⁻¹ * (M.prod * finRotate k)) =
        Nat.card (Fin k) + 2 * Nat.card (OrbQ (Subgroup.closure {M.prod * finRotate k, pσ⁻¹})) :=
      fun M ↦ by
        induction M with
        | nil => intro _ _; rw [List.prod_nil, one_mul]; exact hbase
        | cons g M ih =>
          intro hM heq; obtain ⟨a, b, hab, rfl⟩ := hM g (by simp)
          have hM' : ∀ x ∈ M, x.IsSwap := fun x hx ↦ hM x (by simp [hx])
          have := hbound M hM'; rw [List.prod_cons, mul_assoc, List.length_cons] at heq
          have hsc : (M.prod * finRotate k).SameCycle a b := by
            by_contra hns; have := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hns; omega
          rw [List.prod_cons, mul_assoc]
          exact TauCeti.orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq hsc
            (ih hM' (by rw [TauCeti.orbitCount_swap_mul_of_sameCycle hab hsc] at heq; omega))
    have hmain := hstep L hswap (by rw [hL_prod]; omega)
    rw [hL_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Perm.orbitCount_inv pσ,
      ← Perm.orbitCount_inv (pσ⁻¹ * pπ), _root_.mul_inv_rev, inv_inv] at hmain
    have hcl : Subgroup.closure ({pπ, pσ⁻¹} : Set (Perm (Fin k))) =
        Subgroup.closure ({pπ, pσ} : Set (Perm (Fin k))) := by
      apply le_antisymm <;> refine (Subgroup.closure_le _).mpr fun g hg ↦
        (Set.mem_insert_iff.mp hg).elim (· ▸ Subgroup.subset_closure (by simp)) fun h ↦ ?_
      · rw [Set.mem_singleton_iff.mp h]; exact inv_mem (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp h, ← inv_inv pσ]
        exact inv_mem (Subgroup.subset_closure (by simp))
    have hsup : #(π.1 ⊔ σ.1).parts = Nat.card (OrbQ (Subgroup.closure ({pπ, pσ} : Set _))) := by
      classical
      let H := Subgroup.closure ({pπ, pσ} : Set (Perm (Fin k)))
      have hsc_sb : ∀ (P : Finpartition (univ : Finset (Fin k))) x y,
          P.SameBlock x y ↔ P.formPerm.SameCycle x y := fun P x y ↦ by
        rw [sameBlock_comm, sameBlock_iff_mem_part, ← P.sameCycle_formPerm_iff (mem_univ _)]
      have hle_side : ∀ (P : Finpartition (univ : Finset (Fin k))), P.formPerm ∈ H →
          P ≤ ofSetoid (MulAction.orbitRel H (Fin k)) := fun P hP ↦ by
        rw [le_iff_sameBlock]; intro a _ b _ hab; obtain ⟨n, rfl⟩ := (hsc_sb P a b).mp hab
        rw [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel,
          MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        exact ⟨⟨P.formPerm ^ (-n), zpow_mem hP (-n)⟩, by simp⟩
      refine card_eq_quot (π.1 ⊔ σ.1) (MulAction.orbitRel H (Fin k)) fun x y ↦
        ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
        have hall : ∀ {g : Perm (Fin k)}, g ∈ H → ∀ z, (π.1 ⊔ σ.1).SameBlock (g z) z := fun hg ↦ by
          induction hg using Subgroup.closure_induction with
          | mem _ hg =>
              intro z
              exact (Set.mem_insert_iff.mp hg).elim
                (· ▸ SameBlock.mono le_sup_left ((hsc_sb π.1 _ _).mpr ⟨-1, by simp [pπ]⟩))
                (fun h ↦ (Set.mem_singleton_iff.mp h) ▸
                  SameBlock.mono le_sup_right ((hsc_sb σ.1 _ _).mpr ⟨-1, by simp [pσ]⟩))
          | one => intro z; exact (π.1 ⊔ σ.1).sameBlock_refl (mem_univ z)
          | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans (ih₂ z)
          | inv g _ ih =>
              intro z; have h1 := (ih (g⁻¹ z)).symm
              rwa [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
        exact hall hg y
      · have h2 := SameBlock.mono (sup_le (hle_side π.1 (Subgroup.subset_closure (by simp [pπ])))
          (hle_side σ.1 (Subgroup.subset_closure (by simp [pσ])))) h
        rwa [sameBlock_comm, sameBlock_iff_mem_part, mem_part_ofSetoid_iff_rel] at h2
    rw [hcl, ← hsup, π.1.orbitCount_formPerm, σ.1.orbitCount_formPerm] at hmain; omega
end Fattening
/-- Restriction of the noncrossing fattening bijection to even-block noncrossing partitions:
`ncEvenFinset (2 * s)` is in bijection with the `abbaColor s`-monochromatic noncrossing pair
partitions in `ncPairingFinset (4 * s)`. -/
noncomputable def ncEvenFatteningEquiv (s : ℕ) :
    {P : Finpartition (univ : Finset (Fin (2 * s))) // P ∈ ncEvenFinset (2 * s)} ≃
      {D : Finpartition (univ : Finset (Fin (4 * s))) // D ∈ ncPairingFinset (4 * s) ∧
          ∀ B ∈ D.parts, ∀ i ∈ B, ∀ j ∈ B, abbaColor s i = abbaColor s j} :=
  let hm : 2 * (2 * s) = 4 * s := by omega
  let e := fattenEquiv' hm
  ⟨fun P ↦ let p : NCP (2 * s) := ⟨P.1, (mem_ncEvenFinset_iff.mp P.2).1⟩
      ⟨(e p).1, (e p).2, (even_iff_mono s hm p).mp (mem_ncEvenFinset_iff.mp P.2).2⟩,
   fun D ↦ let p := e.symm ⟨D.1, D.2.1⟩
      ⟨p.1, mem_ncEvenFinset_iff.mpr ⟨p.2, (even_iff_mono s hm p).mpr <| by
        have hv : (bpM hm p.1.formPerm).toFinpartition = D.1 :=
          congrArg Subtype.val (e.apply_symm_apply ⟨D.1, D.2.1⟩)
        rw [hv]; exact D.2.2⟩⟩,
   fun P ↦ Subtype.ext (by
      dsimp only; exact congrArg Subtype.val (e.symm_apply_apply
        ⟨P.1, (mem_ncEvenFinset_iff.mp P.2).1⟩)),
   fun D ↦ Subtype.ext (by
      dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨D.1, D.2.1⟩))⟩
/-- **Join block-count law along `ncEvenFatteningEquiv`**: for all even-block noncrossing
partitions `P, Q ∈ ncEvenFinset (2 * s)`,
`#((ncEvenFatteningEquiv s P).1 ⊔ (ncEvenFatteningEquiv s Q).1).parts + #P.1.parts + #Q.1.parts =
2 * s + 2 * #(P.1 ⊔ Q.1).parts`. -/
theorem card_parts_sup_ncEvenFatteningEquiv (s : ℕ)
    (P Q : {P : Finpartition (univ : Finset (Fin (2 * s))) // P ∈ ncEvenFinset (2 * s)}) :
    #((ncEvenFatteningEquiv s P).1 ⊔ (ncEvenFatteningEquiv s Q).1).parts +
      #P.1.parts + #Q.1.parts = 2 * s + 2 * #(P.1 ⊔ Q.1).parts :=
  card_sup_fNC (by omega) ⟨P.1, (mem_ncEvenFinset_iff.mp P.2).1⟩
    ⟨Q.1, (mem_ncEvenFinset_iff.mp Q.2).1⟩
end PaperLib.Finpartition
