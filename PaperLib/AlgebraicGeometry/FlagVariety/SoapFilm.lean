module

public import PaperLib.AlgebraicGeometry.FlagVariety.BraidVariety

import Mathlib.Tactic.FinCases

/-!
# Combinatorial Soap Films Along Positive Distinguished Subexpressions

Right-to-left combinatorial soap film states on $n$ strands, local bridge and crossing transitions,
recursive soap film propagation along a Positive Distinguished Subexpression (PDS), Coxeter
monotonicity invariants, linearized region-indicator transitions at crossings, and Case A / Case B
inductive shift identities.

## Main declarations

* `BraidVariety.StrandRel`, `BraidVariety.SoapState`: strand passage relation and slice state of a
  soap film.
* `BraidVariety.soapBridgeStep`, `BraidVariety.soapCrossingStep`, `BraidVariety.soapStep`,
  `BraidVariety.soapFilm`: local transitions and recursive right-to-left soap film propagation.
* `BraidVariety.SoapState.IsMonotoneFor`, `BraidVariety.soapFilm_isMonotoneFor`,
  `BraidVariety.soapCrossingStep_reg_int`: Coxeter monotonicity invariant and linearized crossing
  indicator formula.
* `BraidVariety.soapFilm_caseB_succ`, `BraidVariety.soapFilm_caseB_zero`,
  `BraidVariety.soapFilm_caseA_succ`, `BraidVariety.soapFilm_caseA_zero`: Case A and Case B shift
  identities.
-/

public section

namespace BraidVariety

open TauCeti TauCeti.BraidGroup

section SoapFilm

variable {n : ℕ}

/-- Passage relation of a strand between two adjacent covered regions of a soap film. -/
inductive StrandRel where | over | under deriving DecidableEq, Repr

/-- State of a right-to-left soap film at a braid slice on `n` strands. -/
@[ext] structure SoapState (n : ℕ) where
  /-- Whether region `r` (between strands `r` and `r + 1`) is covered by the film. -/
  reg : Fin (n - 1) → Bool
  /-- Strand passage relation used when both adjacent regions are covered. -/
  rel : Fin n → StrandRel

namespace SoapState

/-- Region membership lookup at index `k : ℕ`, returning `false` out of bounds. -/
def regAt (s : SoapState n) (k : ℕ) : Bool := if hk : k < n - 1 then s.reg ⟨k, hk⟩ else false

/-- Definitional unfolding of `SoapState.regAt`. -/
theorem regAt_def (s : SoapState n) (k : ℕ) :
    s.regAt k = if hk : k < n - 1 then s.reg ⟨k, hk⟩ else false := by rfl

/-- In-bounds evaluation of `SoapState.regAt`. -/
@[simp] theorem regAt_of_lt (s : SoapState n) {k : ℕ} (hk : k < n - 1) :
    s.regAt k = s.reg ⟨k, hk⟩ := by simp [regAt_def, hk]

/-- Out-of-bounds evaluation of `SoapState.regAt`. -/
@[simp] theorem regAt_of_ge (s : SoapState n) {k : ℕ} (hk : n - 1 ≤ k) :
    s.regAt k = false := by simp [regAt_def, Nat.not_lt.mpr hk]

/-- Evaluation of `SoapState.regAt` on `r.val`. -/
theorem regAt_val (s : SoapState n) (r : Fin (n - 1)) :
    s.regAt r.val = s.reg r := by simp [r.isLt]

/-- Whether the region immediately below strand `i : Fin n` is covered. -/
def below (s : SoapState n) (i : Fin n) : Bool := if i.val = 0 then false else s.regAt (i.val - 1)

/-- Definitional unfolding of `SoapState.below`. -/
theorem below_def (s : SoapState n) (i : Fin n) :
    s.below i = if i.val = 0 then false else s.regAt (i.val - 1) := by rfl

/-- Whether the region immediately above strand `i : Fin n` is covered. -/
def above (s : SoapState n) (i : Fin n) : Bool := s.regAt i.val

/-- Definitional unfolding of `SoapState.above`. -/
theorem above_def (s : SoapState n) (i : Fin n) : s.above i = s.regAt i.val := by rfl

/-- Region below the lower strand of simple index `r`. -/
@[simp] theorem below_strand (s : SoapState n) (r : Fin (n - 1)) :
    s.below (strand r) = if hr : 0 < r.val then s.reg ⟨r.val - 1, by omega⟩ else false := by
  rw [below_def, val_strand]; split_ifs with h1 h2
  · omega
  · rfl
  · exact s.regAt_of_lt (by omega)
  · omega

/-- Region above the lower strand of simple index `r` is region `r`. -/
@[simp] theorem above_strand (s : SoapState n) (r : Fin (n - 1)) :
    s.above (strand r) = s.reg r := by rw [above_def, val_strand, regAt_val]

/-- Region below the upper strand of simple index `r` is region `r`. -/
@[simp] theorem below_strandSucc (s : SoapState n) (r : Fin (n - 1)) :
    s.below (strandSucc r) = s.reg r := by rw [below_def, val_strandSucc]; simp

/-- Region above the upper strand of simple index `r`. -/
@[simp] theorem above_strandSucc (s : SoapState n) (r : Fin (n - 1)) :
    s.above (strandSucc r) =
      if hr : r.val + 1 < n - 1 then s.reg ⟨r.val + 1, hr⟩ else false := by
  rw [above_def, val_strandSucc, regAt_def]

/-- The empty soap film state with all regions uncovered. -/
def empty (n : ℕ) : SoapState n := ⟨fun _ ↦ false, fun _ ↦ .over⟩

/-- Definitional unfolding of `SoapState.empty`. -/
theorem empty_def (n : ℕ) : empty n = ⟨fun _ ↦ false, fun _ ↦ .over⟩ := by rfl

/-- Every region is uncovered in `SoapState.empty`. -/
@[simp] theorem empty_reg (q : Fin (n - 1)) : (empty n).reg q = false := by rfl

/-- Every strand has relation `.over` in `SoapState.empty`. -/
@[simp] theorem empty_rel (i : Fin n) : (empty n).rel i = .over := by rfl

/-- Every lookup in `SoapState.empty` returns `false`. -/
@[simp] theorem empty_regAt (k : ℕ) : (empty n).regAt k = false := by
  rw [regAt_def]; split_ifs <;> simp

/-- Every `below` lookup in `SoapState.empty` returns `false`. -/
@[simp] theorem empty_below (i : Fin n) : (empty n).below i = false := by
  rw [below_def]; split_ifs <;> simp

/-- Every `above` lookup in `SoapState.empty` returns `false`. -/
@[simp] theorem empty_above (i : Fin n) : (empty n).above i = false := by
  rw [above_def, empty_regAt]

/-- The initial soap film state born at region `r₀ : Fin (n - 1)`. -/
def birth (r₀ : Fin (n - 1)) : SoapState n := ⟨fun r ↦ decide (r = r₀), fun _ ↦ .over⟩

/-- Definitional unfolding of `SoapState.birth`. -/
theorem birth_def (r₀ : Fin (n - 1)) :
    birth r₀ = ⟨fun r ↦ decide (r = r₀), fun _ ↦ .over⟩ := by rfl

/-- Region indicator of `SoapState.birth r₀`. -/
@[simp] theorem birth_reg (r₀ q : Fin (n - 1)) : (birth r₀).reg q = decide (q = r₀) := by rfl

/-- Strand relation of `SoapState.birth r₀`. -/
@[simp] theorem birth_rel (r₀ : Fin (n - 1)) (i : Fin n) : (birth r₀).rel i = .over := by rfl

end SoapState

/-- Right-to-left soap film transition across a bridge at simple index `r`. -/
def soapBridgeStep (r : Fin (n - 1)) (s : SoapState n) : SoapState n :=
  let keep := (s.below (strand r) && decide (s.rel (strand r) = .under)) ||
    (s.above (strandSucc r) && decide (s.rel (strandSucc r) = .over))
  if s.reg r && !keep then ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩ else s

/-- Definitional unfolding of `soapBridgeStep`. -/
theorem soapBridgeStep_def (r : Fin (n - 1)) (s : SoapState n) :
    soapBridgeStep r s =
      let keep := (s.below (strand r) && decide (s.rel (strand r) = .under)) ||
        (s.above (strandSucc r) && decide (s.rel (strandSucc r) = .over))
      if s.reg r && !keep then ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩ else s := by rfl

/-- A bridge step fixes the empty soap film state. -/
@[simp] theorem soapBridgeStep_empty (r : Fin (n - 1)) :
    soapBridgeStep r (SoapState.empty n) = SoapState.empty n := by simp [soapBridgeStep_def]

/-- A bridge step at `r` does not alter regions `q ≠ r`. -/
theorem soapBridgeStep_reg_of_ne (r : Fin (n - 1)) (s : SoapState n) {q : Fin (n - 1)}
    (hq : q ≠ r) : (soapBridgeStep r s).reg q = s.reg q := by
  rw [soapBridgeStep_def]; dsimp only; split_ifs <;> simp [hq]

/-- Right-to-left soap film transition across a crossing at simple index `r`. -/
def soapCrossingStep (r : Fin (n - 1)) (s : SoapState n) : SoapState n :=
  match s.below (strand r), s.reg r, s.above (strandSucc r) with
  | true, false, false =>
    ⟨fun q ↦ if q = r then true else s.reg q, fun i ↦ if i = strand r then .under else s.rel i⟩
  | false, false, true =>
    ⟨fun q ↦ if q = r then true else s.reg q, fun i ↦ if i = strandSucc r then .over else s.rel i⟩
  | true, true, false => ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩
  | false, true, true => ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩
  | true, true, true =>
    ⟨s.reg, fun i ↦
      if i = strand r then s.rel (strandSucc r)
      else if i = strandSucc r then s.rel (strand r) else s.rel i⟩
  | _, _, _ => s

/-- Definitional unfolding of `soapCrossingStep`. -/
theorem soapCrossingStep_def (r : Fin (n - 1)) (s : SoapState n) :
    soapCrossingStep r s =
      match s.below (strand r), s.reg r, s.above (strandSucc r) with
      | true, false, false =>
        ⟨fun q ↦ if q = r then true else s.reg q,
          fun i ↦ if i = strand r then .under else s.rel i⟩
      | false, false, true =>
        ⟨fun q ↦ if q = r then true else s.reg q,
          fun i ↦ if i = strandSucc r then .over else s.rel i⟩
      | true, true, false => ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩
      | false, true, true => ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩
      | true, true, true =>
        ⟨s.reg, fun i ↦
          if i = strand r then s.rel (strandSucc r)
          else if i = strandSucc r then s.rel (strand r) else s.rel i⟩
      | _, _, _ => s := by rfl

/-- A crossing step fixes the empty soap film state. -/
@[simp] theorem soapCrossingStep_empty (r : Fin (n - 1)) :
    soapCrossingStep r (SoapState.empty n) = SoapState.empty n := by simp [soapCrossingStep_def]

/-- A crossing step at `r` does not alter regions `q ≠ r`. -/
theorem soapCrossingStep_reg_of_ne (r : Fin (n - 1)) (s : SoapState n) {q : Fin (n - 1)}
    (hq : q ≠ r) : (soapCrossingStep r s).reg q = s.reg q := by
  rw [soapCrossingStep_def]
  cases s.below (strand r) <;> cases s.reg r <;> cases s.above (strandSucc r) <;> simp [hq]

/-- One step of soap film propagation at letter `j : Fin β.length` from right to left. -/
def soapStep (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (j : Fin β.length)
    (s : SoapState n) : SoapState n :=
  if isBridge u β j then soapBridgeStep β[j] s else soapCrossingStep β[j] s

/-- Definitional unfolding of `soapStep`. -/
theorem soapStep_def (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (j : Fin β.length)
    (s : SoapState n) :
    soapStep u β j s =
      if isBridge u β j then soapBridgeStep β[j] s else soapCrossingStep β[j] s := by rfl

/-- `soapStep` fixes `SoapState.empty n`. -/
@[simp] theorem soapStep_empty (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (j : Fin β.length) : soapStep u β j (SoapState.empty n) = SoapState.empty n := by
  rw [soapStep_def]; split_ifs <;> simp

/-- `soapStep` at letter `j` does not alter regions `q ≠ β[j]`. -/
theorem soapStep_reg_of_ne (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (j : Fin β.length)
    (s : SoapState n) {q : Fin (n - 1)} (hq : q ≠ β[j]) :
    (soapStep u β j s).reg q = s.reg q := by
  rw [soapStep_def]; split_ifs
  · exact soapBridgeStep_reg_of_ne β[j] s hq
  · exact soapCrossingStep_reg_of_ne β[j] s hq

/-- Soap film state born at position `p : Fin β.length` evaluated at slice `t : ℕ`. -/
def soapFilm (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length) (t : ℕ) :
    SoapState n :=
  if hlt : t < p.val then soapStep u β ⟨t, by omega⟩ (soapFilm u β p (t + 1))
  else if t = p.val then if isBridge u β p then SoapState.birth β[p] else SoapState.empty n
  else SoapState.empty n
termination_by p.val - t

/-- A soap film born at `p` is empty at every slice `t > p`. -/
@[simp] theorem soapFilm_gt (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length)
    {t : ℕ} (ht : p.val < t) : soapFilm u β p t = SoapState.empty n := by
  rw [soapFilm]; split_ifs <;> first | omega | rfl

/-- Evaluation of `soapFilm` at its birth slice `t = p.val`. -/
theorem soapFilm_self (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length) :
    soapFilm u β p p.val =
      if isBridge u β p then SoapState.birth β[p] else SoapState.empty n := by
  rw [soapFilm]; split_ifs <;> first | omega | rfl

/-- Evaluation of `soapFilm` at a bridge birth slice `t = p.val`. -/
@[simp] theorem soapFilm_self_of_isBridge (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    {p : Fin β.length} (hp : isBridge u β p = true) :
    soapFilm u β p p.val = SoapState.birth β[p] := by rw [soapFilm_self, hp]; rfl

/-- Recursive right-to-left propagation step of `soapFilm` for `t < p.val`. -/
theorem soapFilm_step (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p : Fin β.length)
    {t : ℕ} (ht : t < p.val) :
    soapFilm u β p t = soapStep u β ⟨t, by omega⟩ (soapFilm u β p (t + 1)) := by
  rw [soapFilm]; simp [ht]

/-- A soap film at a non-bridge position is empty at every slice. -/
@[simp] theorem soapFilm_of_not_isBridge (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    {p : Fin β.length} (hp : isBridge u β p = false) (t : ℕ) :
    soapFilm u β p t = SoapState.empty n := by
  generalize hd : p.val - t = d
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    by_cases hlt : t < p.val
    · rw [soapFilm_step u β p hlt, ih (p.val - (t + 1)) (by omega) (t + 1) rfl, soapStep_empty]
    · by_cases heq : t = p.val
      · subst heq; rw [soapFilm_self, hp]; simp
      · exact soapFilm_gt u β p (by omega)

/-- Stepping `soapFilm` across slice `j` preserves regions `q ≠ β[j]`. -/
theorem soapFilm_reg_of_ne (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1))) (p j : Fin β.length)
    {q : Fin (n - 1)} (hq : q ≠ β[j]) :
    (soapFilm u β p j.val).reg q = (soapFilm u β p (j.val + 1)).reg q := by
  by_cases hlt : j.val < p.val
  · rw [soapFilm_step u β p hlt]; exact soapStep_reg_of_ne u β j _ hq
  · by_cases heq : j.val = p.val
    · obtain rfl : j = p := Fin.ext heq
      rw [soapFilm_self, soapFilm_gt u β j (Nat.lt_succ_self _)]
      split_ifs <;> simp [show q ≠ β[j.val] from hq]
    · rw [soapFilm_gt u β p (by omega), soapFilm_gt u β p (by omega)]

end SoapFilm

section MonotonicityAndShifts

variable {n : ℕ}

namespace SoapState

/-- Strand `i` is a low endpoint in soap state `s`. -/
def isLow (s : SoapState n) (i : Fin n) : Prop :=
  s.below i ≠ s.above i ∨ (s.below i = true ∧ s.above i = true ∧ s.rel i = .under)

/-- Characterization of `SoapState.isLow`. -/
theorem isLow_iff (s : SoapState n) (i : Fin n) :
    s.isLow i ↔
      s.below i ≠ s.above i ∨ (s.below i = true ∧ s.above i = true ∧ s.rel i = .under) := by rfl

/-- Strand `i` is a high endpoint in soap state `s`. -/
def isHigh (s : SoapState n) (i : Fin n) : Prop :=
  s.below i ≠ s.above i ∨ (s.below i = true ∧ s.above i = true ∧ s.rel i = .over)

/-- Characterization of `SoapState.isHigh`. -/
theorem isHigh_iff (s : SoapState n) (i : Fin n) :
    s.isHigh i ↔
      s.below i ≠ s.above i ∨ (s.below i = true ∧ s.above i = true ∧ s.rel i = .over) := by rfl

/-- Coxeter monotonicity invariant of `s` with respect to a permutation `w`. -/
def IsMonotoneFor (s : SoapState n) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i₁ i₂ : Fin n, i₁ < i₂ → s.isLow i₁ → s.isHigh i₂ → w i₁ < w i₂

/-- Characterization of `SoapState.IsMonotoneFor`. -/
theorem isMonotoneFor_iff (s : SoapState n) (w : Equiv.Perm (Fin n)) :
    s.IsMonotoneFor w ↔
      ∀ i₁ i₂ : Fin n, i₁ < i₂ → s.isLow i₁ → s.isHigh i₂ → w i₁ < w i₂ := by rfl

/-- The empty state is monotone for every permutation. -/
@[simp] theorem isMonotoneFor_empty (w : Equiv.Perm (Fin n)) : (empty n).IsMonotoneFor w := by
  intro i₁ _ _ hlow _; simp [isLow_iff] at hlow

private lemma birth_regAt_eq_true_iff (r₀ : Fin (n - 1)) (k : ℕ) :
    (birth r₀).regAt k = true ↔ k = r₀.val := by
  rw [regAt_def]; split_ifs with hk
  · simp [Fin.ext_iff]
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd (h ▸ r₀.isLt) hk⟩

/-- The birth state at `r₀` is monotone for any permutation without right descent `r₀`. -/
theorem isMonotoneFor_birth {r₀ : Fin (n - 1)} {w : Equiv.Perm (Fin n)}
    (hw : ¬ (permCoxeterSystem n).IsRightDescent w r₀) : (birth r₀).IsMonotoneFor w := by
  rw [isRightDescent_permCoxeterSystem_iff, not_lt] at hw
  have hlt : w (strand r₀) < w (strandSucc r₀) :=
    lt_of_le_of_ne hw (w.injective.ne (strand_ne_strandSucc r₀))
  have hpair : ∀ i : Fin n,
      (birth r₀).isLow i ∨ (birth r₀).isHigh i → i = strand r₀ ∨ i = strandSucc r₀ := by
    intro i hi
    have hnot_both : ¬ ((birth r₀).below i = true ∧ (birth r₀).above i = true) := by
      rintro ⟨hb, ha⟩; rw [above_def, birth_regAt_eq_true_iff] at ha; rw [below_def] at hb
      by_cases h0 : i.val = 0
      · simp [h0] at hb
      · simp only [h0, ↓reduceIte, birth_regAt_eq_true_iff] at hb; omega
    have hne : (birth r₀).below i ≠ (birth r₀).above i := by
      rcases hi with (h | ⟨hb, ha, _⟩) | (h | ⟨hb, ha, _⟩) <;>
        first | exact h | exact absurd ⟨hb, ha⟩ hnot_both
    cases hai : (birth r₀).above i
    · have hbi : (birth r₀).below i = true := by cases h : (birth r₀).below i <;> simp_all
      right; rw [below_def] at hbi
      by_cases h0 : i.val = 0
      · simp [h0] at hbi
      · simp only [h0, ↓reduceIte, birth_regAt_eq_true_iff] at hbi
        exact Fin.ext (by simp only [val_strandSucc]; omega)
    · left; rw [above_def, birth_regAt_eq_true_iff] at hai
      exact Fin.ext (by simp only [val_strand]; exact hai)
  intro i₁ i₂ hi₁₂ hlow hhigh
  rcases hpair i₁ (Or.inl hlow) with rfl | rfl <;>
    rcases hpair i₂ (Or.inr hhigh) with rfl | rfl
  · exact absurd hi₁₂ (lt_irrefl _)
  · exact hlt
  · exfalso; rw [Fin.lt_def, val_strandSucc, val_strand] at hi₁₂; omega
  · exact absurd hi₁₂ (lt_irrefl _)

end SoapState

private lemma soapState_endpoints_congr {s s' : SoapState n} {r : Fin (n - 1)}
    (hreg : ∀ q, q ≠ r → s'.reg q = s.reg q)
    (hrel : ∀ i, i ≠ strand r → i ≠ strandSucc r → s'.rel i = s.rel i)
    {i : Fin n} (hi1 : i ≠ strand r) (hi2 : i ≠ strandSucc r) :
    (s'.isLow i ↔ s.isLow i) ∧ (s'.isHigh i ↔ s.isHigh i) := by
  have hb : s'.below i = s.below i := by
    rw [SoapState.below_def, SoapState.below_def]; split_ifs with h0
    · rfl
    · simp only [SoapState.regAt_def]; split_ifs with hk
      · exact hreg ⟨i.val - 1, hk⟩ fun h ↦ hi2 (Fin.ext (by
          have hval : i.val - 1 = r.val := congrArg Fin.val h
          simp only [val_strandSucc]; omega))
      · rfl
  have ha : s'.above i = s.above i := by
    rw [SoapState.above_def, SoapState.above_def, SoapState.regAt_def, SoapState.regAt_def]
    split_ifs with hk
    · exact hreg ⟨i.val, hk⟩ fun h ↦ hi1 (Fin.ext (by
        have hval : i.val = r.val := congrArg Fin.val h; simp only [val_strand]; exact hval))
    · rfl
  simp only [SoapState.isLow_iff, SoapState.isHigh_iff, hb, ha, hrel i hi1 hi2, and_self]

private lemma soapBridgeStep_isMonotoneFor {r : Fin (n - 1)} {s : SoapState n}
    {w : Equiv.Perm (Fin n)} (hs : s.IsMonotoneFor w)
    (hw : ¬ (permCoxeterSystem n).IsRightDescent w r) : (soapBridgeStep r s).IsMonotoneFor w := by
  rw [isRightDescent_permCoxeterSystem_iff, not_lt] at hw
  have hlt : w (strand r) < w (strandSucc r) :=
    lt_of_le_of_ne hw (w.injective.ne (strand_ne_strandSucc r))
  rw [soapBridgeStep_def]; dsimp only; split_ifs with hcond
  · set s' : SoapState n := ⟨fun q ↦ if q = r then false else s.reg q, s.rel⟩
    have hcond' := hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not] at hcond'
    rcases hcond' with ⟨hb, hc, ha⟩
    have hlow_succ : s.isLow (strandSucc r) := by
      rw [SoapState.isLow_iff, SoapState.below_strandSucc, hb]
      cases hai : s.above (strandSucc r) with
      | false => exact Or.inl (by simp)
      | true =>
        refine Or.inr ⟨rfl, rfl, ?_⟩
        rcases ha with haf | hrel
        · simp [hai] at haf
        · cases hrv : s.rel (strandSucc r) with | under => rfl | over => exact absurd hrv hrel
    have hhigh_r : s.isHigh (strand r) := by
      rw [SoapState.isHigh_iff, SoapState.above_strand, hb]
      cases hci : s.below (strand r) with
      | false => exact Or.inl (by simp)
      | true =>
        refine Or.inr ⟨rfl, rfl, ?_⟩
        rcases hc with hcf | hrel
        · simp [hci] at hcf
        · cases hrv : s.rel (strand r) with | over => rfl | under => exact absurd hrv hrel
    have hneq := fun i (hi1 : i ≠ strand r) (hi2 : i ≠ strandSucc r) ↦
      soapState_endpoints_congr (s := s) (s' := s') (r := r)
        (fun q hq ↦ by simp [s', hq]) (fun _ _ _ ↦ rfl) hi1 hi2
    intro i₁ i₂ hi₁₂ hlow hhigh
    by_cases h1r : i₁ = strand r
    · subst h1r; by_cases h2s : i₂ = strandSucc r
      · subst h2s; exact hlt
      · have h2gt : strandSucc r < i₂ := by
          rw [Fin.lt_def, val_strand] at hi₁₂; rw [Fin.lt_def, val_strandSucc]
          have : i₂.val ≠ r.val + 1 := fun h ↦ h2s (Fin.ext (by simp [h])); omega
        exact lt_trans hlt (hs _ _ h2gt hlow_succ ((hneq i₂ (Fin.ne_of_gt hi₁₂) h2s).2.mp hhigh))
    · by_cases h1s : i₁ = strandSucc r
      · subst h1s
        have h2ne1 : i₂ ≠ strand r := fun h ↦ by
          subst h; rw [Fin.lt_def, val_strandSucc, val_strand] at hi₁₂; omega
        exact hs _ _ hi₁₂ hlow_succ ((hneq i₂ h2ne1 (Fin.ne_of_gt hi₁₂)).2.mp hhigh)
      · have hl1 := (hneq i₁ h1r h1s).1.mp hlow
        by_cases h2s : i₂ = strandSucc r
        · subst h2s
          have h1lt : i₁ < strand r := by
            rw [Fin.lt_def, val_strandSucc] at hi₁₂; rw [Fin.lt_def, val_strand]
            have : i₁.val ≠ r.val := fun h ↦ h1r (Fin.ext (by simp [h])); omega
          exact lt_trans (hs _ _ h1lt hl1 hhigh_r) hlt
        · by_cases h2r : i₂ = strand r
          · subst h2r; exact hs _ _ hi₁₂ hl1 hhigh_r
          · exact hs _ _ hi₁₂ hl1 ((hneq i₂ h2r h2s).2.mp hhigh)
  · exact hs

private lemma soapCrossingStep_not_bad_triples {r : Fin (n - 1)} {s : SoapState n}
    {w : Equiv.Perm (Fin n)} (hs : s.IsMonotoneFor w)
    (hw : (permCoxeterSystem n).IsRightDescent w r) :
    ¬ (s.below (strand r) = false ∧ s.reg r = true ∧ s.above (strandSucc r) = false) ∧
      ¬ (s.below (strand r) = true ∧ s.reg r = false ∧ s.above (strandSucc r) = true) := by
  rw [isRightDescent_permCoxeterSystem_iff] at hw
  have hlt : strand r < strandSucc r := by rw [Fin.lt_def]; simp
  constructor <;> rintro ⟨hc, hb, ha⟩ <;>
    exact absurd (hs _ _ hlt (Or.inl (by simp [hc, hb])) (Or.inl (by simp [hb, ha])))
      (not_lt_of_gt hw)

private lemma soapCrossingStep_endpoint_lift {r : Fin (n - 1)} {s : SoapState n}
    {w : Equiv.Perm (Fin n)} (hs : s.IsMonotoneFor w)
    (hw : (permCoxeterSystem n).IsRightDescent w r) :
    ((soapCrossingStep r s).isLow (strand r) → s.isLow (strandSucc r) ∨ s.isLow (strand r)) ∧
      ((soapCrossingStep r s).isLow (strandSucc r) → s.isLow (strand r)) ∧
      ((soapCrossingStep r s).isHigh (strand r) → s.isHigh (strandSucc r)) ∧
      ((soapCrossingStep r s).isHigh (strandSucc r) →
        s.isHigh (strand r) ∨ s.isHigh (strandSucc r)) := by
  obtain ⟨hbad1, hbad2⟩ := soapCrossingStep_not_bad_triples hs hw
  have hne_str := strand_ne_strandSucc r
  have h_c (val : Bool) (rel' : Fin n → StrandRel) :
      (SoapState.mk (fun q ↦ if q = r then val else s.reg q) rel').below (strand r) =
        s.below (strand r) := by
    rw [SoapState.below_strand, SoapState.below_strand]; split_ifs with hr
    · simp only [Fin.ext_iff]; rw [ite_eq_right_iff.mpr (by omega)]
    · rfl
  have h_a (val : Bool) (rel' : Fin n → StrandRel) :
      (SoapState.mk (fun q ↦ if q = r then val else s.reg q) rel').above (strandSucc r) =
        s.above (strandSucc r) := by
    rw [SoapState.above_strandSucc, SoapState.above_strandSucc]; split_ifs with hr
    · simp only [Fin.ext_iff]; rw [ite_eq_right_iff.mpr (by omega)]
    · rfl
  rw [soapCrossingStep_def]
  cases hc : s.below (strand r) <;> cases hb : s.reg r <;> cases ha : s.above (strandSucc r)
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SoapState.isLow_iff, SoapState.isHigh_iff, hc, hb, ha]
  · refine ⟨fun _ ↦ Or.inl (Or.inl (by simp [hb, ha])),
      fun h ↦ by exfalso; rw [SoapState.isLow_iff, h_a, ha] at h; simp at h,
      fun _ ↦ Or.inl (by simp [hb, ha]), fun _ ↦ Or.inr (Or.inl (by simp [hb, ha]))⟩
  · exact absurd ⟨hc, hb, ha⟩ hbad1
  · refine ⟨fun h ↦ by exfalso; rw [SoapState.isLow_iff, h_c, hc] at h; simp at h,
      fun _ ↦ Or.inl (by simp [hc, hb]),
      fun h ↦ by exfalso; rw [SoapState.isHigh_iff, h_c, hc] at h; simp at h,
      fun _ ↦ Or.inl (Or.inl (by simp [hc, hb]))⟩
  · refine ⟨fun _ ↦ Or.inr (Or.inl (by simp [hc, hb])), fun _ ↦ Or.inl (by simp [hc, hb]),
      fun h ↦ by exfalso; rw [SoapState.isHigh_iff, h_c, hc] at h; simp at h,
      fun _ ↦ Or.inl (Or.inl (by simp [hc, hb]))⟩
  · exact absurd ⟨hc, hb, ha⟩ hbad2
  · refine ⟨fun _ ↦ Or.inl (Or.inl (by simp [hb, ha])),
      fun h ↦ by exfalso; rw [SoapState.isLow_iff, h_a, ha] at h; simp at h,
      fun _ ↦ Or.inl (by simp [hb, ha]),
      fun h ↦ by exfalso; rw [SoapState.isHigh_iff, h_a, ha] at h; simp at h⟩
  · have hbc (rel' : Fin n → StrandRel) : (SoapState.mk s.reg rel').below (strand r) = true := by
      rw [SoapState.below_strand]; simpa [SoapState.below_strand] using hc
    have hac (rel' : Fin n → StrandRel) :
        (SoapState.mk s.reg rel').above (strandSucc r) = true := by
      rw [SoapState.above_strandSucc]; simpa [SoapState.above_strandSucc] using ha
    refine ⟨fun h ↦ Or.inl ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
    · rw [SoapState.isLow_iff, hbc] at h; simpa [SoapState.isLow_iff, hb, ha] using h
    · rw [SoapState.isLow_iff, hac] at h
      simpa [SoapState.isLow_iff, hb, hc, hne_str.symm] using h
    · rw [SoapState.isHigh_iff, hbc] at h; simpa [SoapState.isHigh_iff, hb, ha] using h
    · rw [SoapState.isHigh_iff, hac] at h
      simpa [SoapState.isHigh_iff, hb, hc, hne_str.symm] using h

private lemma soapCrossingStep_isMonotoneFor {r : Fin (n - 1)} {s : SoapState n}
    {w : Equiv.Perm (Fin n)} (hs : s.IsMonotoneFor w)
    (hw : (permCoxeterSystem n).IsRightDescent w r) :
    (soapCrossingStep r s).IsMonotoneFor (w * transposition r) := by
  have hdesc := isRightDescent_permCoxeterSystem_iff.mp hw
  obtain ⟨hL_r, hL_s, hH_r, hH_s⟩ := soapCrossingStep_endpoint_lift hs hw
  have hneq := fun i (hi1 : i ≠ strand r) (hi2 : i ≠ strandSucc r) ↦
    soapState_endpoints_congr (s := s) (s' := soapCrossingStep r s) (r := r)
      (fun q hq ↦ soapCrossingStep_reg_of_ne r s hq)
      (fun j hj1 hj2 ↦ by
        rw [soapCrossingStep_def]
        cases s.below (strand r) <;> cases s.reg r <;> cases s.above (strandSucc r) <;>
          simp [hj1, hj2]) hi1 hi2
  have hfix : ∀ i : Fin n, i ≠ strand r → i ≠ strandSucc r → transposition r i = i := fun i h1 h2 ↦
    by rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne h1 h2
  intro i₁ i₂ hi₁₂ hlow hhigh
  by_cases h1r : i₁ = strand r
  · subst h1r; by_cases h2s : i₂ = strandSucc r
    · subst h2s; simp [hdesc]
    · have hh2 := (hneq i₂ (Fin.ne_of_gt hi₁₂) h2s).2.mp hhigh
      have h2gt : strandSucc r < i₂ := by
        rw [Fin.lt_def, val_strand] at hi₁₂; rw [Fin.lt_def, val_strandSucc]
        have : i₂.val ≠ r.val + 1 := fun h ↦ h2s (Fin.ext (by simp [h])); omega
      simp only [Equiv.Perm.mul_apply, transposition_apply_strand, hfix i₂ (Fin.ne_of_gt hi₁₂) h2s]
      rcases hL_r hlow with hl_succ | hl_r
      · exact hs _ _ h2gt hl_succ hh2
      · exact lt_trans hdesc (hs _ _ hi₁₂ hl_r hh2)
  · by_cases h1s : i₁ = strandSucc r
    · subst h1s
      have h2ne1 : i₂ ≠ strand r := fun h ↦ by
        subst h; rw [Fin.lt_def, val_strandSucc, val_strand] at hi₁₂; omega
      have hh2 := (hneq i₂ h2ne1 (Fin.ne_of_gt hi₁₂)).2.mp hhigh
      simp only [Equiv.Perm.mul_apply, transposition_apply_strandSucc,
        hfix i₂ h2ne1 (Fin.ne_of_gt hi₁₂)]
      exact hs _ _ (lt_trans (by rw [Fin.lt_def]; simp) hi₁₂) (hL_s hlow) hh2
    · have hl1 := (hneq i₁ h1r h1s).1.mp hlow
      by_cases h2r : i₂ = strand r
      · subst h2r
        simp only [Equiv.Perm.mul_apply, hfix i₁ h1r h1s, transposition_apply_strand]
        exact hs _ _ (lt_trans hi₁₂ (by rw [Fin.lt_def]; simp)) hl1 (hH_r hhigh)
      · by_cases h2s : i₂ = strandSucc r
        · subst h2s
          have h1lt_r : i₁ < strand r := by
            rw [Fin.lt_def, val_strandSucc] at hi₁₂; rw [Fin.lt_def, val_strand]
            have : i₁.val ≠ r.val := fun h ↦ h1r (Fin.ext (by simp [h])); omega
          simp only [Equiv.Perm.mul_apply, hfix i₁ h1r h1s, transposition_apply_strandSucc]
          rcases hH_s hhigh with hh_r | hh_s
          · exact hs _ _ h1lt_r hl1 hh_r
          · exact lt_trans (hs _ _ hi₁₂ hl1 hh_s) hdesc
        · simp only [Equiv.Perm.mul_apply, hfix i₁ h1r h1s, hfix i₂ h2r h2s]
          exact hs _ _ hi₁₂ hl1 ((hneq i₂ h2r h2s).2.mp hhigh)

/-- Every soap film born at a bridge satisfies `IsMonotoneFor` along `pdsPerms u β`. -/
theorem soapFilm_isMonotoneFor (u : Equiv.Perm (Fin n)) (β : List (Fin (n - 1)))
    (p : Fin β.length) (t : ℕ) (ht : t ≤ β.length) :
    (soapFilm u β p t).IsMonotoneFor ((pdsPerms u β)[t]'(by rw [length_pdsPerms]; omega)) := by
  by_cases hp : isBridge u β p = true
  · generalize hd : p.val - t = d
    induction d using Nat.strongRecOn generalizing t with
    | ind d ih =>
      by_cases hlt : t < p.val
      · have ih_next := ih (p.val - (t + 1)) (by omega) (t + 1) (by omega) rfl
        rw [soapFilm_step u β p hlt, soapStep_def]
        by_cases hbj : isBridge u β ⟨t, by omega⟩ = true
        · rw [hbj, ite_eq_left_iff.mpr (by simp), (isBridge_iff_eq u β ⟨t, by omega⟩).mp hbj]
          exact soapBridgeStep_isMonotoneFor ih_next
            ((isBridge_iff_not_isRightDescent u β ⟨t, by omega⟩).mp hbj)
        · have hbf := Bool.eq_false_iff.mpr hbj
          have hrd := (isBridge_eq_false_iff_isRightDescent u β ⟨t, by omega⟩).mp hbf
          rw [hbf, ite_eq_right_iff.mpr (by simp), (getElem_pdsPerms_succ u β ⟨t, by omega⟩).trans
            (demazureStepRight_of_isRightDescent hrd)]
          exact soapCrossingStep_isMonotoneFor ih_next hrd
      · by_cases heq : t = p.val
        · subst heq
          rw [soapFilm_self_of_isBridge u β hp, (isBridge_iff_eq u β p).mp hp]
          exact SoapState.isMonotoneFor_birth ((isBridge_iff_not_isRightDescent u β p).mp hp)
        · rw [soapFilm_gt u β p (by omega)]; exact SoapState.isMonotoneFor_empty _
  · rw [soapFilm_of_not_isBridge u β (Bool.eq_false_iff.mpr hp)]
    exact SoapState.isMonotoneFor_empty _

/-- Linearized region-indicator transition across a crossing under `IsMonotoneFor`. -/
theorem soapCrossingStep_reg_int {r : Fin (n - 1)} {s : SoapState n} {w : Equiv.Perm (Fin n)}
    (hs : s.IsMonotoneFor w) (hw : (permCoxeterSystem n).IsRightDescent w r) (q : Fin (n - 1)) :
    (((soapCrossingStep r s).reg q).toNat : ℤ) =
      if q = r then
        ((s.below (strand r)).toNat : ℤ) + ((s.above (strandSucc r)).toNat : ℤ) -
          ((s.reg r).toNat : ℤ)
      else ((s.reg q).toNat : ℤ) := by
  by_cases hqr : q = r
  · subst hqr; simp only [↓reduceIte]
    obtain ⟨hbad1, hbad2⟩ := soapCrossingStep_not_bad_triples hs hw
    rw [soapCrossingStep_def]
    cases hc : s.below (strand q) <;> cases hb : s.reg q <;> cases ha : s.above (strandSucc q)
    · simp [hb]
    · simp
    · exact absurd ⟨hc, hb, ha⟩ hbad1
    · simp
    · simp
    · exact absurd ⟨hc, hb, ha⟩ hbad2
    · simp
    · simp [hb]
  · simp [hqr, soapCrossingStep_reg_of_ne r s hqr]

private lemma soapFilm_cons_shift {u u' : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    {β' : List (Fin (n - 1))}
    (hbr : ∀ q : Fin β'.length, isBridge u (i :: β') q.succ = isBridge u' β' q)
    (p : Fin β'.length) (t : ℕ) :
    soapFilm u (i :: β') p.succ (t + 1) = soapFilm u' β' p t := by
  generalize hd : p.val - t = d
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    by_cases hlt : t < p.val
    · rw [soapFilm_step u (i :: β') p.succ (by simp; omega), soapFilm_step u' β' p hlt,
        ih (p.val - (t + 1)) (by omega) (t + 1) rfl, soapStep_def, soapStep_def]
      have hidx : (⟨t + 1, by simp; omega⟩ : Fin (i :: β').length) =
          (⟨t, by omega⟩ : Fin β'.length).succ := rfl
      rw [hidx, hbr ⟨t, by omega⟩]; rfl
    · by_cases heq : t = p.val
      · subst heq
        change soapFilm u (i :: β') p.succ p.succ.val = soapFilm u' β' p p.val
        rw [soapFilm_self u (i :: β') p.succ, soapFilm_self u' β' p, hbr p]; rfl
      · rw [soapFilm_gt u (i :: β') p.succ (by simp; omega), soapFilm_gt u' β' p (by omega)]

/-- Case B shift formula for `soapFilm` when position `0` of `i :: β'` is a bridge. -/
theorem soapFilm_caseB_succ {u : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {β' : List (Fin (n - 1))}
    (hsub : IsSubword u (i :: β')) (hb : isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ = true)
    (p : Fin β'.length) (t : ℕ) :
    soapFilm u (i :: β') p.succ (t + 1) = soapFilm u β' p t :=
  soapFilm_cons_shift (pds_caseB hsub hb).2.2 p t

/-- In Case B, the soap film born at `0` in `i :: β'` is `birth i` at `t = 0` and `empty` for
`t ≥ 1`. -/
theorem soapFilm_caseB_zero (u : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (β' : List (Fin (n - 1)))
    (hb : isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ = true) :
    soapFilm u (i :: β') ⟨0, Nat.succ_pos _⟩ 0 = SoapState.birth i ∧
      ∀ t : ℕ, 0 < t → soapFilm u (i :: β') ⟨0, Nat.succ_pos _⟩ t = SoapState.empty n :=
  ⟨by simpa using soapFilm_self_of_isBridge u (i :: β') hb,
    fun _ ht ↦ soapFilm_gt u (i :: β') ⟨0, Nat.succ_pos _⟩ ht⟩

/-- Case A shift formula for `soapFilm` when position `0` of `i :: β'` is a crossing. -/
theorem soapFilm_caseA_succ {u : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {β' : List (Fin (n - 1))}
    (hsub : IsSubword u (i :: β')) (hb : isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ = false)
    (p : Fin β'.length) (t : ℕ) :
    soapFilm u (i :: β') p.succ (t + 1) = soapFilm (transposition i * u) β' p t :=
  soapFilm_cons_shift (pds_caseA hsub hb).2.2.2.2 p t

/-- In Case A, evaluating `soapFilm u (i :: β') p.succ` at `t = 0` applies `soapCrossingStep i`
to `soapFilm (transposition i * u) β' p 0`. -/
theorem soapFilm_caseA_zero {u : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {β' : List (Fin (n - 1))}
    (hsub : IsSubword u (i :: β')) (hb : isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ = false)
    (p : Fin β'.length) :
    soapFilm u (i :: β') p.succ 0 =
      soapCrossingStep i (soapFilm (transposition i * u) β' p 0) := by
  rw [soapFilm_step u (i :: β') p.succ (Nat.succ_pos _), soapFilm_caseA_succ hsub hb p 0,
    soapStep_def]
  change (if isBridge u (i :: β') ⟨0, Nat.succ_pos _⟩ then _ else _) = _
  rw [hb]; rfl

end MonotonicityAndShifts

end BraidVariety
