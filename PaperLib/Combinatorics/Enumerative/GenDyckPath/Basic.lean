/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Int.ModEq

import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Generalized $k_t$-Dyck Paths and Prefix Heights

This module defines generalized $k_t$-Dyck paths of length $(k + 1)n$
(`PaperLib.Combinatorics.Enumerative.GenDyckPath k t n`) under standard Lean axioms. For
parameters $k, t, n \in \mathbb{N}$, a $k_t$-Dyck path is a lattice path starting at $(0, 0)$ and
ending at $((k + 1)n, 0)$ formed from $kn$ up-steps $(1, 1)$ (`DyckStep.U`) and $n$ down-steps
$(1, -k)$ (`DyckStep.D`) whose vertices all lie weakly above the horizontal boundary $y = -t$.

We develop the basic API for $k_t$-Dyck paths:
1. **Step displacement and prefix heights**: `stepDisplacement`, `height`, `step`, prefix-count
   height formula `height_eq_count_up_sub`, endpoint vanishing `height_final`, lower-bound
   invariance `neg_t_le_height`, stepwise transitions `height_succ`, and congruence modulo $k$ of
   vertex heights to preceding up-step counts `height_modEq_count_up`.
2. **Canonical inhabitants and boundary inclusion**: the unique $n = 0$ path `empty`, the
   non-negative top-arch path `topArch` (giving `Inhabited (GenDyckPath k t n)`), and the
   injective boundary-relaxation embedding `ofLe` for $t_1 \le t_2$ together with its functorial
   and step-preservation laws.
3. **Classical Dyck specialization**: the canonical bijection `equivDyckWord` at $(k, t) = (1, 0)$
   with Mathlib's `DyckWord`s of semilength $n$.

## Main definitions

- `PaperLib.Combinatorics.Enumerative.GenDyckPath.stepDisplacement`: vertical displacement (`+1` on
  `.U`, `-k` on `.D`).
- `PaperLib.Combinatorics.Enumerative.GenDyckPath`: carrier structure for $k_t$-Dyck paths of
  length $(k + 1)n$ staying weakly above $y = -t$.
- `PaperLib.Combinatorics.Enumerative.GenDyckPath.height`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.step`: prefix heights and indexed step lookup.
- `PaperLib.Combinatorics.Enumerative.GenDyckPath.empty`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.topArch`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.ofLe`: canonical paths and monotone inclusion in
  $t$.
- `PaperLib.Combinatorics.Enumerative.GenDyckPath.equivDyckWord`: bijection at $(k, t) = (1, 0)$
  with classical `DyckWord`s of semilength $n$.

## Main results

- `PaperLib.Combinatorics.Enumerative.GenDyckPath.sum_map_stepDisplacement`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.length_steps`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_zero`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_eq_count_up_sub`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_final`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_eq_zero_of_le`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.neg_t_le_height`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_succ`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_succ_of_lt`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.height_modEq_count_up`: prefix-height calculus,
  boundary lower bound, stepwise recurrence, and modular congruence.
- `PaperLib.Combinatorics.Enumerative.GenDyckPath.instUniqueZero`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.instInhabited`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.ofLe_injective`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.ofLe_rfl`,
  `PaperLib.Combinatorics.Enumerative.GenDyckPath.ofLe_ofLe`: uniqueness at $n = 0$, general
  inhabitation, and injectivity/functoriality of boundary relaxation.

## References

* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), Addison-Wesley, Section 7.5, ISBN 978-0-201-55802-9.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 1, ISBN 978-1-107-60262-5.

## Tags

generalized Dyck path, Fuss-Catalan, lattice path, prefix height, enumerative combinatorics
-/

public section

namespace PaperLib.Combinatorics.Enumerative

/-! ### Step displacement and generalized Dyck path carrier -/

/-- Vertical displacement of a step in a generalized $k$-Dyck path: `+1` for an up-step `(1, 1)`
(`DyckStep.U`) and `-k` for a down-step `(1, -k)` (`DyckStep.D`). -/
def GenDyckPath.stepDisplacement (k : ℕ) : DyckStep → ℤ
  | .U => 1
  | .D => -(k : ℤ)

/-- A $k_t$-Dyck path of length $(k + 1)n$: a lattice path from `(0, 0)` to `((k + 1) * n, 0)`
consisting of `k * n` up-steps `(1, 1)` and `n` down-steps `(1, -k)` that stays weakly above the
horizontal line `y = -t`. -/
@[ext]
structure GenDyckPath (k t n : ℕ) where
  /-- Sequence of up-steps `(1, 1)` (`DyckStep.U`) and down-steps `(1, -k)` (`DyckStep.D`). -/
  steps : List DyckStep
  /-- Exact count of `k * n` up-steps `(1, 1)`. -/
  count_up : steps.count .U = k * n
  /-- Exact count of `n` down-steps `(1, -k)`. -/
  count_down : steps.count .D = n
  /-- Every vertex along the path stays weakly above `y = -t`. -/
  height_ge : ∀ m ≤ steps.length,
    -(t : ℤ) ≤ ((steps.take m).map (GenDyckPath.stepDisplacement k)).sum
  deriving DecidableEq

namespace GenDyckPath

/-- Definitional formula for `PaperLib.Combinatorics.Enumerative.GenDyckPath.stepDisplacement`. -/
theorem stepDisplacement_def (k : ℕ) (s : DyckStep) :
    stepDisplacement k s = match s with | .U => 1 | .D => -(k : ℤ) := by
  rfl

/-- Vertical displacement of an up-step `DyckStep.U` is `1`. -/
@[simp, grind =]
theorem stepDisplacement_U (k : ℕ) : stepDisplacement k .U = 1 := by
  rfl

/-- Vertical displacement of a down-step `DyckStep.D` is `-(k : ℤ)`. -/
@[simp, grind =]
theorem stepDisplacement_D (k : ℕ) : stepDisplacement k .D = -(k : ℤ) := by
  rfl

/-- Total vertical displacement of an arbitrary step list in terms of its `.U` and `.D` counts. -/
theorem sum_map_stepDisplacement (k : ℕ) (l : List DyckStep) :
    (l.map (stepDisplacement k)).sum = (l.count .U : ℤ) - (k : ℤ) * (l.count .D : ℤ) := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | U =>
      simp only [List.map_cons, stepDisplacement_U, List.sum_cons, List.count_cons,
        beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, ih]
      push_cast
      ring
    | D =>
      simp only [List.map_cons, stepDisplacement_D, List.sum_cons, List.count_cons,
        beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, ih]
      push_cast
      ring

private lemma take_succ_eq_append_getElem (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

section Basic

variable {k t n : ℕ}

/-- Height ($y$-coordinate) of the vertex of `p` after `m` steps (equal to `0` once `m` reaches or
exceeds `(k + 1) * n`). -/
def height (p : GenDyckPath k t n) (m : ℕ) : ℤ :=
  ((p.steps.take m).map (stepDisplacement k)).sum

/-- Definitional formula for `PaperLib.Combinatorics.Enumerative.GenDyckPath.height`. -/
theorem height_def (p : GenDyckPath k t n) (m : ℕ) :
    p.height m = ((p.steps.take m).map (stepDisplacement k)).sum := by
  rfl

/-- Every $k_t$-Dyck path with parameter `n` has total step length `(k + 1) * n`. -/
@[simp, grind =]
theorem length_steps (p : GenDyckPath k t n) : p.steps.length = (k + 1) * n := by
  rw [← List.count_U_add_count_D p.steps, p.count_up, p.count_down]
  ring

/-- Height of any $k_t$-Dyck path at its left endpoint `0` is `0`. -/
@[simp, grind =]
theorem height_zero (p : GenDyckPath k t n) : p.height 0 = 0 := by
  simp [height]

/-- Height of `p` after `m` steps expressed in terms of prefix counts of up-steps and
down-steps. -/
theorem height_eq_count_up_sub (p : GenDyckPath k t n) (m : ℕ) :
    p.height m = ((p.steps.take m).count .U : ℤ) - (k : ℤ) * ((p.steps.take m).count .D : ℤ) :=
  sum_map_stepDisplacement k (p.steps.take m)

/-- Every $k_t$-Dyck path returns to height `0` at its right endpoint `((k + 1) * n, 0)`. -/
@[simp, grind =]
theorem height_final (p : GenDyckPath k t n) : p.height ((k + 1) * n) = 0 := by
  rw [height_eq_count_up_sub, ← p.length_steps, List.take_length, p.count_up, p.count_down]
  push_cast
  ring

/-- For `m ≥ (k + 1) * n`, `List.take m` takes the entire step sequence so the height is `0`. -/
theorem height_eq_zero_of_le (p : GenDyckPath k t n) {m : ℕ} (hm : (k + 1) * n ≤ m) :
    p.height m = 0 := by
  have htake : p.steps.take m = p.steps :=
    List.take_of_length_le (by rw [p.length_steps]; exact hm)
  rw [height_def, htake, ← List.take_length (l := p.steps), p.length_steps, ← height_def,
    height_final]

/-- Every prefix height of `p` (for arbitrary `m : ℕ`) is bounded below by `-t`. -/
theorem neg_t_le_height (p : GenDyckPath k t n) (m : ℕ) : -(t : ℤ) ≤ p.height m := by
  by_cases hm : m ≤ p.steps.length
  · exact p.height_ge m hm
  · rw [height_eq_zero_of_le p (by rw [← p.length_steps]; omega)]
    omega

/-- The `idx`-th step of `p` (`0`-indexed in `Fin ((k + 1) * n)`). -/
def step (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) : DyckStep :=
  p.steps[idx.val]'(by rw [p.length_steps]; exact idx.isLt)

/-- Definitional formula for `PaperLib.Combinatorics.Enumerative.GenDyckPath.step`. -/
theorem step_def (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) :
    p.step idx = p.steps[idx.val]'(by rw [p.length_steps]; exact idx.isLt) := by
  rfl

/-- Evaluation of `PaperLib.Combinatorics.Enumerative.GenDyckPath.step` at index `idx`. -/
@[grind =]
theorem step_apply (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) :
    p.step idx = p.steps[idx.val]'(by rw [p.length_steps]; exact idx.isLt) := by
  rfl

/-- Stepping from vertex `idx` to `idx + 1` changes height by `stepDisplacement k (p.step idx)`. -/
theorem height_succ (p : GenDyckPath k t n) (idx : Fin ((k + 1) * n)) :
    p.height (idx.val + 1) = p.height idx.val + stepDisplacement k (p.step idx) := by
  have hlt : idx.val < p.steps.length := by rw [p.length_steps]; exact idx.isLt
  rw [height_def, height_def, take_succ_eq_append_getElem p.steps hlt, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton, step_def]

/-- Stepping from vertex `i < p.steps.length` to `i + 1` changes height by
`stepDisplacement k p.steps[i]`. -/
theorem height_succ_of_lt (p : GenDyckPath k t n) {i : ℕ} (hi : i < (k + 1) * n) :
    p.height (i + 1) = p.height i +
      stepDisplacement k (p.steps[i]'(by rw [p.length_steps]; exact hi)) :=
  p.height_succ ⟨i, hi⟩

/-- Down-steps `(1, -k)` contribute `0` modulo `k`, so the height after `m` steps is congruent
modulo `k` to the number of up-steps among the first `m` steps. -/
theorem height_modEq_count_up (p : GenDyckPath k t n) (m : ℕ) :
    p.height m ≡ ((p.steps.take m).count .U : ℤ) [ZMOD (k : ℤ)] := by
  rw [height_eq_count_up_sub, Int.modEq_iff_dvd]
  exact ⟨(p.steps.take m).count .D, by ring⟩

end Basic

/-! ### Canonical inhabitants, boundary monotonicity, and classical Dyck specialization -/

/-- The unique empty $k_t$-Dyck path of length `0` (`n = 0`). -/
def empty (k t : ℕ) : GenDyckPath k t 0 where
  steps := []
  count_up := by simp
  count_down := by simp
  height_ge := by intro m _; simp

/-- Underlying step list of the empty $k_t$-Dyck path is `[]`. -/
@[simp, grind =]
theorem steps_empty (k t : ℕ) : (empty k t).steps = [] := by
  rfl

/-- Prefix height of the empty $k_t$-Dyck path at any step index is `0`. -/
@[simp]
theorem height_empty (k t m : ℕ) : (empty k t).height m = 0 := by
  simp [height]

/-- There is a unique $k_t$-Dyck path when `n = 0`. -/
instance instUniqueZero (k t : ℕ) : Unique (GenDyckPath k t 0) where
  default := empty k t
  uniq p := by
    ext1
    have hlen := p.length_steps
    simp only [mul_zero, List.length_eq_zero_iff] at hlen
    rw [steps_empty, hlen]

/-- The top-arch $k_t$-Dyck path taking all `k * n` up-steps followed by all `n` down-steps,
staying non-negative throughout. -/
def topArch (k t n : ℕ) : GenDyckPath k t n where
  steps := List.replicate (k * n) .U ++ List.replicate n .D
  count_up := by simp [List.count_replicate]
  count_down := by simp [List.count_replicate]
  height_ge m hm := by
    rw [sum_map_stepDisplacement]
    by_cases h : m ≤ k * n
    · rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact h),
        List.take_replicate, min_eq_left h]
      simp [List.count_replicate]
    · have hle : m - k * n ≤ n := by
        simp only [List.length_append, List.length_replicate] at hm
        omega
      rw [List.take_append, List.take_of_length_le (by rw [List.length_replicate]; omega),
        List.length_replicate, List.take_replicate, min_eq_left hle]
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
      have hDU : (DyckStep.D == DyckStep.U) = false := rfl
      have hUD : (DyckStep.U == DyckStep.D) = false := rfl
      rw [hDU, hUD]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
      have hmul : (k : ℤ) * ((m - k * n : ℕ) : ℤ) ≤ (k : ℤ) * (n : ℤ) := by
        gcongr
      have hk : ((k * n : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) := by push_cast; ring
      linarith

/-- Underlying step list of `topArch k t n` consists of `k * n` up-steps followed by `n`
down-steps. -/
@[simp, grind =]
theorem steps_topArch (k t n : ℕ) :
    (topArch k t n).steps = List.replicate (k * n) .U ++ List.replicate n .D := by
  rfl

/-- Every `GenDyckPath k t n` type is inhabited via `topArch`. -/
instance instInhabited (k t n : ℕ) : Inhabited (GenDyckPath k t n) := ⟨topArch k t n⟩

/-- Relaxing the lower boundary from `y = -t₁` to `y = -t₂` (`t₁ ≤ t₂`) embeds $k_{t₁}$-Dyck paths
into $k_{t₂}$-Dyck paths. -/
def ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) : GenDyckPath k t₂ n where
  steps := p.steps
  count_up := p.count_up
  count_down := p.count_down
  height_ge m hm := le_trans (by omega) (p.height_ge m hm)

/-- Boundary relaxation `ofLe` preserves the underlying step list. -/
@[simp, grind =]
theorem steps_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) :
    (ofLe h p).steps = p.steps := by
  rfl

/-- Boundary relaxation `ofLe` preserves every indexed step. -/
@[simp, grind =]
theorem step_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n)
    (idx : Fin ((k + 1) * n)) :
    (ofLe h p).step idx = p.step idx := by
  rfl

/-- Boundary relaxation `ofLe` preserves all prefix heights. -/
@[simp, grind =]
theorem height_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) (m : ℕ) :
    (ofLe h p).height m = p.height m := by
  rfl

/-- Boundary relaxation along `le_rfl` is the identity map. -/
@[simp]
theorem ofLe_rfl {k t n : ℕ} (p : GenDyckPath k t n) : ofLe le_rfl p = p := by
  rfl

/-- Composing two boundary relaxations yields the combined relaxation. -/
@[simp]
theorem ofLe_ofLe {k t₁ t₂ t₃ n : ℕ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    (p : GenDyckPath k t₁ n) :
    ofLe h₂₃ (ofLe h₁₂ p) = ofLe (h₁₂.trans h₂₃) p := by
  rfl

/-- Boundary relaxation preserves the empty path at `n = 0`. -/
@[simp]
theorem ofLe_empty {k t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ofLe h (empty k t₁) = empty k t₂ := by
  rfl

/-- Boundary relaxation preserves the top-arch path. -/
@[simp]
theorem ofLe_topArch {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) :
    ofLe h (topArch k t₁ n) = topArch k t₂ n := by
  rfl

/-- Inclusion of $k_{t₁}$-Dyck paths into $k_{t₂}$-Dyck paths for `t₁ ≤ t₂` is injective. -/
theorem ofLe_injective {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) :
    Function.Injective (ofLe (k := k) (n := n) h) := by
  intro p₁ p₂ hp
  ext1
  simpa using congrArg GenDyckPath.steps hp

/-- At `(k, t) = (1, 0)`, $1_0$-Dyck paths of length `2 * n` correspond bijectively to Mathlib
`DyckWord`s of semilength `n`. -/
def equivDyckWord (n : ℕ) : GenDyckPath 1 0 n ≃ {w : DyckWord // w.semilength = n} where
  toFun p :=
    ⟨{ toList := p.steps
       count_U_eq_count_D := by rw [p.count_up, p.count_down, one_mul]
       count_D_le_count_U := fun i ↦ by
         have h := p.neg_t_le_height i
         rw [p.height_eq_count_up_sub] at h
         omega },
     by
       change p.steps.count .U = n
       rw [p.count_up, one_mul]⟩
  invFun w :=
    { steps := w.1.toList
      count_up := by
        have h : w.1.toList.count .U = n := w.2
        simpa using h
      count_down := by
        have h : w.1.toList.count .U = n := w.2
        rw [← w.1.count_U_eq_count_D, h]
      height_ge := fun m _ ↦ by
        rw [sum_map_stepDisplacement]
        have h := w.1.count_D_le_count_U m
        omega }
  left_inv p := by ext1; rfl
  right_inv w := by ext1; ext1; rfl

/-- Underlying step list of `(equivDyckWord n p).1` equals `p.steps`. -/
@[simp, grind =]
theorem toList_equivDyckWord (n : ℕ) (p : GenDyckPath 1 0 n) :
    (equivDyckWord n p).1.toList = p.steps := by
  rfl

/-- Underlying step list of `(equivDyckWord n).symm w` equals `w.1.toList`. -/
@[simp, grind =]
theorem steps_equivDyckWord_symm (n : ℕ) (w : {w : DyckWord // w.semilength = n}) :
    ((equivDyckWord n).symm w).steps = w.1.toList := by
  rfl

/-! ### Non-vacuity and boundary-sharpness examples -/

/-- The `2_1`-Dyck path `[.U, .D, .U]` reaches height `-1` at `m = 2`, illustrating that `ofLe`
is strictly enlarging for `0 < 1` and `neg_t_le_height` is sharp. -/
example : ∃ p : GenDyckPath 2 1 1, p.height 2 = -1 ∧ ¬ ∃ q : GenDyckPath 2 0 1,
    ofLe (Nat.zero_le 1) q = p := by
  let p : GenDyckPath 2 1 1 :=
    { steps := [.U, .D, .U]
      count_up := rfl
      count_down := rfl
      height_ge := by
        intro m hm
        rcases m with _ | _ | _ | _ | m
        · decide
        · decide
        · decide
        · decide
        · simp only [List.length_cons, List.length_nil] at hm
          omega }
  refine ⟨p, rfl, ?_⟩
  rintro ⟨q, hq⟩
  have hheight := q.neg_t_le_height 2
  rw [← height_ofLe (Nat.zero_le 1) q 2, hq] at hheight
  simp only [Nat.cast_zero, neg_zero] at hheight
  have hp2 : p.height 2 = -1 := rfl
  omega

end GenDyckPath

end PaperLib.Combinatorics.Enumerative
