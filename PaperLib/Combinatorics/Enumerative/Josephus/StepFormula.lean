module

public import PaperLib.Combinatorics.Enumerative.Josephus.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Josephus Single-Tick Queue Dynamics, Backward Orbit Formula, and Batch Reduction

This module develops the single-tick queue formulation of circular Josephus elimination, the
backward non-multiple step bijection, the backward-orbit survivor formula, affine-exponential
growth bounds on iterates of the backward step map, and the batch-elimination reduction:

1. **Single-tick queue dynamics**: `PaperLib.List.josephusQueueTick` and
   `PaperLib.List.josephusQueue` split each `k`-count round into `k - 1` rotations (`List.rotate 1`)
   and one head deletion (`List.tail`), proving prefix-shift laws, the non-elimination jump
   `PaperLib.List.josephusQueue_nonElim_jump`, and exact agreement with
   `PaperLib.List.josephusRound` and `PaperLib.List.josephusElim`
   (`PaperLib.List.josephusQueue_end`).
2. **Backward step map and stopping index**: `PaperLib.Nat.josephusStep` (`x + x / (k - 1) + 1`)
   bijects `ℕ` onto `{y : ℕ // y % k ≠ 0}` for `2 ≤ k`
   (`PaperLib.Nat.josephusStepEquivNonMultiple`), governs backward time jumps across queue states,
   and enters `[n * (k - 1), n * k)` at `PaperLib.Nat.josephusIterCount`.
3. **Backward-orbit formula, real growth sandwich, and batch step**: iterating the backward jump
   yields `PaperLib.List.josephusElim_eq_getElem_sub_iter`, `PaperLib.Nat.josephus_eq_mul_sub_iter`,
   and `PaperLib.Nat.josephusZero_eq_mul_sub_one_sub_iter`; real geometric bounds sandwich
   `(PaperLib.Nat.josephusStep k)^[p] (k - 1)` within factor `2` of `(k - 1) * (k / (k - 1)) ^ p`;
   and advancing `(n / k) * k` ticks yields the `n → n - n / k` reduction
   `PaperLib.Nat.josephusZero_batch`.

## Main definitions

- `PaperLib.List.josephusQueueTick`, `PaperLib.List.josephusQueue`: single-tick circular queue
  transitions and multi-tick queue state.
- `PaperLib.Nat.josephusStep`, `PaperLib.Nat.josephusStepEquivNonMultiple`,
  `PaperLib.Nat.josephusIterCount`: backward step map, bijection onto non-multiples of `k`, and
  minimal stopping index.

## Main results

- `PaperLib.List.josephusQueueTick_def`, `PaperLib.List.josephusQueueTick_nil`,
  `PaperLib.List.josephusQueue_zero`, `PaperLib.List.josephusQueue_succ`,
  `PaperLib.List.josephusQueue_nil`, `PaperLib.List.length_josephusQueue`,
  `PaperLib.List.length_josephusQueue_pos`, `PaperLib.List.josephusQueue_getElem_prefix`,
  `PaperLib.List.josephusQueue_getElem_zero_of_lt`, `PaperLib.List.josephusQueue_add_getElem_zero`,
  `PaperLib.List.josephusQueue_nonElim_jump`: queue length, prefix shift laws, and non-elimination
  jump.
- `PaperLib.List.josephusQueue_mul_add`, `PaperLib.List.josephusQueue_self`,
  `PaperLib.List.josephusQueue_sub_one_mul`, `PaperLib.List.josephusQueue_end`,
  `PaperLib.List.josephusElim_josephusQueue_mul`: modular block periodicity, single-round
  identification, terminal survivor singletons, and round invariance.
- `PaperLib.Nat.josephusStep_def`, `PaperLib.Nat.josephusStep_zero`,
  `PaperLib.Nat.lt_josephusStep`, `PaperLib.Nat.strictMono_josephusStep`,
  `PaperLib.Nat.strictMono_josephusStep_iterate`, `PaperLib.Nat.add_le_josephusStep_iterate`,
  `PaperLib.Nat.josephusStep_iterate_zero_of_le`, `PaperLib.Nat.josephusStep_iterate_add_pred`:
  backward step monotonicity and initial orbit.
- `PaperLib.Nat.josephusStep_div`, `PaperLib.Nat.josephusStep_mod`,
  `PaperLib.Nat.josephusStep_mod_ne_zero`, `PaperLib.Nat.coe_josephusStepEquivNonMultiple_apply`,
  `PaperLib.Nat.josephusStepEquivNonMultiple_symm_apply`, `PaperLib.Nat.josephusStep_lt_mul`,
  `PaperLib.Nat.mul_sub_one_sub_josephusStep_mod`,
  `PaperLib.Nat.add_mul_sub_one_sub_josephusStep_div`: non-multiple bijection and reflected-tick
  conjugacy.
- `PaperLib.Nat.josephusIterCount_zero`, `PaperLib.Nat.josephusIterCount_one`,
  `PaperLib.Nat.mul_pred_le_josephusStep_iter`, `PaperLib.Nat.josephusStep_iter_lt_mul_pred`,
  `PaperLib.Nat.one_le_josephusIterCount`, `PaperLib.Nat.josephusStep_iter_pred_lt_mul_pred`,
  `PaperLib.Nat.josephusStep_iter_lt_mul`, `PaperLib.Nat.josephusIterCount_eq_iff`,
  `PaperLib.Nat.josephusIterCount_eq_iff_of_two_le`: minimal stopping index characterizations.
- `PaperLib.List.josephusElim_eq_getElem_sub_iter`,
  `PaperLib.Nat.josephusZero_eq_mul_sub_one_sub_iter`, `PaperLib.Nat.josephus_eq_mul_sub_iter`:
  backward-orbit survivor formulas on non-empty lists and `ℕ`.
- `PaperLib.Nat.josephusStep_iter_ge_geom`, `PaperLib.Nat.josephusStep_iter_add_le_two_mul_geom`:
  lower and upper affine-exponential growth bounds on `(PaperLib.Nat.josephusStep k)^[p] (k - 1)`
  over `ℝ`.
- `PaperLib.Nat.josephusZero_batch`: batch-elimination reduction from `n` to `n - n / k` for
  `2 ≤ k ≤ n`.

## References

- A. M. Odlyzko and H. S. Wilf, *Functional iteration and the Josephus problem*, Glasgow Math. J.
  **33** (1991), 235–240, `doi:10.1017/s0017089500008272`.
- L. Halbeisen and N. Hungerbühler, *The Josephus problem*, J. Théor. Nombres Bordeaux **9** (1997),
  303–318, `doi:10.5802/jtnb.204`.
- R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison–Wesley,
  1994.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.List

open _root_.List

section QueueDynamics

variable {α : Type*}

/-- Single-tick transition of the circular Josephus queue with step size `k` at tick `t`: when
`t % k = k - 1` the front element is eliminated via `List.tail`, and otherwise the front element
is rotated to the back via `List.rotate 1`. -/
@[expose]
def josephusQueueTick (k t : ℕ) (q : List α) : List α :=
  if t % k = k - 1 then q.tail else q.rotate 1

/-- Definitional equation for `PaperLib.List.josephusQueueTick`. -/
theorem josephusQueueTick_def (k t : ℕ) (q : List α) :
    josephusQueueTick k t q = if t % k = k - 1 then q.tail else q.rotate 1 :=
  rfl

/-- Applying a single queue tick to the empty list returns the empty list. -/
@[simp, grind =]
theorem josephusQueueTick_nil (k t : ℕ) : josephusQueueTick k t ([] : List α) = [] := by
  simp [josephusQueueTick_def]

/-- State of the circular Josephus queue with step size `k` after `t` single-tick transitions
starting from `l`. -/
@[expose]
def josephusQueue (k : ℕ) : ℕ → List α → List α
  | 0, l => l
  | t + 1, l => josephusQueueTick k t (josephusQueue k t l)

/-- At tick `0`, `PaperLib.List.josephusQueue` equals the initial list `l`. -/
@[simp, grind =]
theorem josephusQueue_zero (k : ℕ) (l : List α) : josephusQueue k 0 l = l :=
  rfl

/-- Successor unfolding equation for `PaperLib.List.josephusQueue` at tick `t + 1`. -/
@[grind =]
theorem josephusQueue_succ (k t : ℕ) (l : List α) :
    josephusQueue k (t + 1) l = josephusQueueTick k t (josephusQueue k t l) :=
  rfl

/-- Starting from the empty list, `PaperLib.List.josephusQueue` remains empty at every tick `t`. -/
@[simp, grind =]
theorem josephusQueue_nil (k t : ℕ) : josephusQueue k t ([] : List α) = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simp [josephusQueue_succ, ih]

private theorem add_one_div_of_mod_eq_pred {t k : ℕ} (hk : 1 ≤ k) (hmod : t % k = k - 1) :
    (t + 1) / k = t / k + 1 := by
  have hdiv : k * (t / k) + t % k = t := _root_.Nat.div_add_mod t k
  have heq : t + 1 = (t / k + 1) * k := by
    calc
      t + 1 = k * (t / k) + t % k + 1 := by rw [hdiv]
      _ = k * (t / k) + (k - 1) + 1 := by rw [hmod]
      _ = k * (t / k) + k := by omega
      _ = (t / k + 1) * k := by ring
  rw [heq, _root_.Nat.mul_div_cancel _ hk]

private theorem add_one_div_of_mod_ne_pred {t k : ℕ} (hk : 1 ≤ k) (hmod : t % k ≠ k - 1) :
    (t + 1) / k = t / k := by
  have hlt : t % k < k := _root_.Nat.mod_lt t hk
  have hdiv : k * (t / k) + t % k = t := _root_.Nat.div_add_mod t k
  have heq : t + 1 = (t % k + 1) + k * (t / k) := by omega
  rw [heq, _root_.Nat.add_mul_div_left _ _ hk, _root_.Nat.div_eq_of_lt (by omega),
    _root_.Nat.zero_add]

/-- After `t` ticks with step size `1 ≤ k`, `t / k` elements have been eliminated so the queue has
length `l.length - t / k`. -/
theorem length_josephusQueue {k t : ℕ} (hk : 1 ≤ k) (l : List α) :
    (josephusQueue k t l).length = l.length - t / k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [josephusQueue_succ, josephusQueueTick_def]
    split_ifs with hmod
    · rw [length_tail, ih, add_one_div_of_mod_eq_pred hk hmod]
      omega
    · rw [length_rotate, ih, add_one_div_of_mod_ne_pred hk hmod]

/-- For `t < l.length * k` with `1 ≤ k`, the queue `PaperLib.List.josephusQueue k t l` is
non-empty. -/
theorem length_josephusQueue_pos {k t : ℕ} (hk : 1 ≤ k) {l : List α} (ht : t < l.length * k) :
    0 < (josephusQueue k t l).length := by
  have hdiv : t / k < l.length := (_root_.Nat.div_lt_iff_lt_mul hk).mpr ht
  rw [length_josephusQueue hk l]
  omega

private theorem getElem_congr_coll {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

private theorem getElem_congr_idx {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- During the first `l.length` ticks (`t < l.length`), the untouched suffix `l[t], ..., l[n - 1]`
occupies the leading `l.length - t` positions of `PaperLib.List.josephusQueue k t l`. -/
theorem josephusQueue_getElem_prefix {k t i : ℕ} (hk : 1 ≤ k) (l : List α) (ht : t < l.length)
    (hi : i < l.length - t) :
    (josephusQueue k t l)[i]'(by
        rw [length_josephusQueue hk l]; have := _root_.Nat.div_le_self t k; omega) =
      l[t + i]'(by omega) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have hq_len : i + 1 < (josephusQueue k t l).length := by
      rw [length_josephusQueue hk l]; have := _root_.Nat.div_le_self t k; omega
    have hstep := ih (_root_.Nat.lt_of_succ_lt ht) (by omega : i + 1 < l.length - t)
    have hidx : t + (i + 1) = t + 1 + i := by omega
    simp only [josephusQueue_succ, josephusQueueTick_def]
    split_ifs with hmod
    · simp only [getElem_tail, hstep, hidx]
    · simp only [getElem_rotate, _root_.Nat.mod_eq_of_lt hq_len, hstep, hidx]

/-- At any tick `t < l.length` (`1 ≤ k`), the front element of `PaperLib.List.josephusQueue k t l`
is `l[t]`. -/
theorem josephusQueue_getElem_zero_of_lt {k t : ℕ} (hk : 1 ≤ k) (l : List α) (ht : t < l.length) :
    (josephusQueue k t l)[0]'(by
        rw [length_josephusQueue hk l]; have := _root_.Nat.div_le_self t k; omega) =
      l[t] := by
  simpa using josephusQueue_getElem_prefix hk l ht (_root_.Nat.sub_pos_of_lt ht)

private theorem add_div_le_div_add {t d k : ℕ} (hk : 1 ≤ k) : (t + d) / k ≤ t / k + d := by
  have hmod : t % k < k := _root_.Nat.mod_lt t hk
  have hdiv : k * (t / k) + t % k = t := _root_.Nat.div_add_mod t k
  have hd : d ≤ d * k := _root_.Nat.le_mul_of_pos_right d hk
  have hexp : (t / k + d + 1) * k = k * (t / k) + d * k + k := by ring
  have hlt : (t + d) / k < t / k + d + 1 := (_root_.Nat.div_lt_iff_lt_mul hk).mpr (by omega)
  omega

private theorem josephusQueue_add_getElem_aux {k t d i : ℕ} (hk : 1 ≤ k) (l : List α)
    (hdi : d + i < (josephusQueue k t l).length) :
    (josephusQueue k (t + d) l)[i]'(by
        have hlen := length_josephusQueue hk l (t := t)
        have hd := add_div_le_div_add (t := t) (d := d) hk
        rw [length_josephusQueue hk l]; omega) =
      (josephusQueue k t l)[d + i]'hdi := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hstep := ih (by omega : d + (i + 1) < (josephusQueue k t l).length)
    have hq_len : i + 1 < (josephusQueue k (t + d) l).length := by
      have hlen := length_josephusQueue hk l (t := t)
      have hd := add_div_le_div_add (t := t) (d := d) hk
      rw [length_josephusQueue hk l]; omega
    have heq_t : t + (d + 1) = (t + d) + 1 := by omega
    have hidx : d + (i + 1) = d + 1 + i := by omega
    conv_lhs => simp only [heq_t, josephusQueue_succ, josephusQueueTick_def]
    split_ifs with hmod
    · simp only [getElem_tail, hstep, hidx]
    · simp only [getElem_rotate, _root_.Nat.mod_eq_of_lt hq_len, hstep, hidx]

/-- Advancing `j` ticks from tick `t` brings `(PaperLib.List.josephusQueue k t l)[j]` to the front
of the queue whenever `j < (PaperLib.List.josephusQueue k t l).length`. -/
theorem josephusQueue_add_getElem_zero {k t j : ℕ} (hk : 1 ≤ k) (l : List α)
    (hj : j < (josephusQueue k t l).length) :
    (josephusQueue k (t + j) l)[0]'(by
        have hmod : t % k < k := _root_.Nat.mod_lt t hk
        have hdm : k * (t / k) + t % k = t := _root_.Nat.div_add_mod t k
        have hj_le : j ≤ j * k := _root_.Nat.le_mul_of_pos_right j hk
        have hexp : (t / k + j + 1) * k = k * (t / k) + j * k + k := by ring
        have hdiv : (t + j) / k < t / k + j + 1 :=
          (_root_.Nat.div_lt_iff_lt_mul hk).mpr (by omega)
        have hlen := length_josephusQueue hk l (t := t)
        rw [length_josephusQueue hk l]; omega) =
      (josephusQueue k t l)[j] := by
  simpa using josephusQueue_add_getElem_aux hk l (d := j) (i := 0) (by simpa using hj)

/-- At a non-elimination tick `s < l.length * k` (`s % k ≠ k - 1`, `2 ≤ k`), the front element of
`PaperLib.List.josephusQueue k s l` rotates to the back at tick `s + 1` and returns to the front at
tick `l.length + s - s / k`. -/
theorem josephusQueue_nonElim_jump {k s : ℕ} (hk : 2 ≤ k) (l : List α) (hs : s < l.length * k)
    (hmod : s % k ≠ k - 1) :
    (josephusQueue k (l.length + s - s / k) l)[0]'(
        length_josephusQueue_pos (by omega) (by
          have hk1 : 1 ≤ k := by omega
          have hs_div : s / k < l.length := (_root_.Nat.div_lt_iff_lt_mul hk1).mpr hs
          have hs_mod_lt : s % k < k := _root_.Nat.mod_lt s hk1
          have hdm : k * (s / k) + s % k = s := _root_.Nat.div_add_mod s k
          have hk_sub : k * (s / k) = (k - 1) * (s / k) + s / k := by
            rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel hk1]
          have hmul : (k - 1) * (s / k) ≤ (k - 1) * (l.length - 1) :=
            _root_.Nat.mul_le_mul_left _ (by omega)
          have hexp : (k - 1) * (l.length - 1) + (l.length - 1) + k = l.length * k := by
            rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel hk1, ← _root_.Nat.mul_add_one,
              _root_.Nat.sub_add_cancel (_root_.Nat.zero_lt_of_lt hs_div), _root_.Nat.mul_comm]
          omega)) =
      (josephusQueue k s l)[0]'(length_josephusQueue_pos (by omega) hs) := by
  have hk1 : 1 ≤ k := by omega
  have hs_div : s / k < l.length := (_root_.Nat.div_lt_iff_lt_mul hk1).mpr hs
  have hlen_s : (josephusQueue k s l).length = l.length - s / k := length_josephusQueue hk1 l
  have hlen_s1 : (josephusQueue k (s + 1) l).length = l.length - s / k := by
    rw [length_josephusQueue hk1 l, add_one_div_of_mod_ne_pred hk1 hmod]
  have hj : l.length - s / k - 1 < (josephusQueue k (s + 1) l).length := by omega
  have htime : s + 1 + (l.length - s / k - 1) = l.length + s - s / k := by omega
  have hshift := josephusQueue_add_getElem_zero hk1 l hj
  have hjump_lt : l.length + s - s / k < l.length * k := by
    have hs_mod_lt : s % k < k := _root_.Nat.mod_lt s hk1
    have hdm : k * (s / k) + s % k = s := _root_.Nat.div_add_mod s k
    have hk_sub : k * (s / k) = (k - 1) * (s / k) + s / k := by
      rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel hk1]
    have hmul : (k - 1) * (s / k) ≤ (k - 1) * (l.length - 1) :=
      _root_.Nat.mul_le_mul_left _ (by omega)
    have hexp : (k - 1) * (l.length - 1) + (l.length - 1) + k = l.length * k := by
      rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel hk1, ← _root_.Nat.mul_add_one,
        _root_.Nat.sub_add_cancel (_root_.Nat.zero_lt_of_lt hs_div), _root_.Nat.mul_comm]
    omega
  have hcongr :
      (josephusQueue k (l.length + s - s / k) l)[0]'(length_josephusQueue_pos hk1 hjump_lt) =
        (josephusQueue k (s + 1 + (l.length - s / k - 1)) l)[0]'(by
          rw [htime]; exact length_josephusQueue_pos hk1 hjump_lt) :=
    getElem_congr_coll (congrArg (fun t ↦ josephusQueue k t l) htime.symm) _ _
  have hcongr2 :
      (josephusQueue k (s + 1 + (l.length - s / k - 1)) l)[0]'(by
          rw [htime]; exact length_josephusQueue_pos hk1 hjump_lt) =
        (josephusQueue k (s + 1) l)[l.length - s / k - 1]'hj :=
    (getElem_congr_coll rfl _ _).trans hshift
  rw [hcongr, hcongr2]
  simp only [josephusQueue_succ, josephusQueueTick_def, hmod, ↓reduceIte, getElem_rotate]
  have hmod_self : (l.length - s / k - 1 + 1) % (josephusQueue k s l).length = 0 := by
    rw [show l.length - s / k - 1 + 1 = (josephusQueue k s l).length by omega,
      _root_.Nat.mod_self]
  exact getElem_congr_idx hmod_self _ _

/-- Periodicity of `PaperLib.List.josephusQueue` modulo `k`: running `m * k + r` ticks equals
running `m * k` ticks followed by `r` ticks from the resulting state. -/
theorem josephusQueue_mul_add (k m r : ℕ) (l : List α) :
    josephusQueue k (m * k + r) l = josephusQueue k r (josephusQueue k (m * k) l) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hmod : (m * k + r) % k = r % k := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right]
    rw [← _root_.Nat.add_assoc, josephusQueue_succ, ih, josephusQueue_succ, josephusQueueTick_def,
      josephusQueueTick_def, hmod]

private theorem josephusQueue_le_pred {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k - 1) (l : List α) :
    josephusQueue k r l = l.rotate r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmod : r % k ≠ k - 1 := by
      rw [_root_.Nat.mod_eq_of_lt (by omega)]
      omega
    rw [josephusQueue_succ, ih (by omega), josephusQueueTick_def]
    simp only [hmod, ↓reduceIte, rotate_rotate]

/-- One block of `k` single-tick transitions (`1 ≤ k`) coincides with one circular elimination round
`PaperLib.List.josephusRound k`. -/
theorem josephusQueue_self {k : ℕ} (hk : 1 ≤ k) (l : List α) :
    josephusQueue k k l = josephusRound k l := by
  have hstep : josephusQueue k k l = josephusQueue k ((k - 1) + 1) l := by
    congr 1
    omega
  have hmod : (k - 1) % k = k - 1 := _root_.Nat.mod_eq_of_lt (by omega)
  rw [hstep, josephusQueue_succ, josephusQueue_le_pred hk (le_refl _), josephusQueueTick_def]
  simp only [hmod, ↓reduceIte, josephusRound_def]

/-- After `(l.length - 1) * k` ticks (`1 ≤ k`) on a non-empty list `l`, the queue consists of the
singleton `[PaperLib.List.josephusElim k l hl]`. -/
theorem josephusQueue_sub_one_mul {k : ℕ} (hk : 1 ≤ k) (l : List α) (hl : l ≠ []) :
    josephusQueue k ((l.length - 1) * k) l = [josephusElim k l hl] := by
  if hlen : l.length = 1 then
    rw [hlen, _root_.Nat.sub_self, _root_.Nat.zero_mul, josephusQueue_zero,
      josephusElim_of_length_eq_one hl hlen]
    rcases l with _ | ⟨a, _ | _⟩
    · exact absurd rfl hl
    · rfl
    · simp at hlen
  else
    have htwo : 2 ≤ l.length := by
      have hpos : 0 < l.length := length_pos_iff.mpr hl
      omega
    have hsplit : (l.length - 1) * k = 1 * k + (l.length - 2) * k := by
      have : l.length - 1 = 1 + (l.length - 2) := by omega
      rw [this, _root_.Nat.add_mul]
    rw [hsplit, josephusQueue_mul_add, _root_.Nat.one_mul, josephusQueue_self hk]
    have hlen_round : (josephusRound k l).length - 1 = l.length - 2 := by
      rw [length_josephusRound]
      omega
    rw [← hlen_round,
      josephusQueue_sub_one_mul hk (josephusRound k l) (josephusRound_ne_nil htwo),
      josephusElim_of_two_le_length hl htwo]
termination_by l.length
decreasing_by
  rw [length_josephusRound]
  omega

/-- At the terminal tick `l.length * k - 1` (`1 ≤ k`) on a non-empty list `l`, the queue reduces to
the singleton `[PaperLib.List.josephusElim k l hl]`. -/
theorem josephusQueue_end {k : ℕ} (hk : 1 ≤ k) (l : List α) (hl : l ≠ []) :
    josephusQueue k (l.length * k - 1) l = [josephusElim k l hl] := by
  have hpos : 1 ≤ l.length := length_pos_iff.mpr hl
  have hsplit : l.length * k - 1 = (l.length - 1) * k + (k - 1) := by
    cases hlen : l.length with
    | zero => omega
    | succ m =>
      rw [_root_.Nat.add_sub_cancel, _root_.Nat.succ_mul]
      omega
  rw [hsplit, josephusQueue_mul_add, josephusQueue_sub_one_mul hk l hl,
    josephusQueue_le_pred hk (le_refl _), rotate_singleton]

/-- Advancing `m * k` ticks (`m < l.length`, `1 ≤ k`) preserves the circular survivor. -/
theorem josephusElim_josephusQueue_mul {k m : ℕ} (hk : 1 ≤ k) (l : List α) (hm : m < l.length) :
    josephusElim k (josephusQueue k (m * k) l)
        (ne_nil_of_length_pos
          (length_josephusQueue_pos hk (_root_.Nat.mul_lt_mul_of_pos_right hm hk))) =
      josephusElim k l (ne_nil_of_length_pos (_root_.Nat.zero_lt_of_lt hm)) := by
  have hl : l ≠ [] := ne_nil_of_length_pos (_root_.Nat.zero_lt_of_lt hm)
  have hq : josephusQueue k (m * k) l ≠ [] :=
    ne_nil_of_length_pos (length_josephusQueue_pos hk (_root_.Nat.mul_lt_mul_of_pos_right hm hk))
  have hq_len : (josephusQueue k (m * k) l).length - 1 = l.length - 1 - m := by
    rw [length_josephusQueue hk l, _root_.Nat.mul_div_cancel _ hk]
    omega
  have hadd : m * k + (l.length - 1 - m) * k = (l.length - 1) * k := by
    rw [← _root_.Nat.add_mul]
    congr 1
    omega
  have heq := josephusQueue_sub_one_mul hk (josephusQueue k (m * k) l) hq
  rw [hq_len, ← josephusQueue_mul_add, hadd, josephusQueue_sub_one_mul hk l hl] at heq
  exact _root_.List.singleton_injective heq.symm

end QueueDynamics

end PaperLib.List

namespace PaperLib.Nat

open _root_.Nat

/-- Backward non-multiple step map `x ↦ x + x / (k - 1) + 1` for the Josephus process with step
size `k`. -/
@[expose]
def josephusStep (k x : ℕ) : ℕ :=
  x + x / (k - 1) + 1

/-- Definitional equation for `PaperLib.Nat.josephusStep`. -/
theorem josephusStep_def (k x : ℕ) : josephusStep k x = x + x / (k - 1) + 1 :=
  rfl

/-- At `x = 0`, `PaperLib.Nat.josephusStep k 0 = 1` for every `k`. -/
@[simp, grind =]
theorem josephusStep_zero (k : ℕ) : josephusStep k 0 = 1 := by
  simp [josephusStep_def]

/-- Every backward step strictly increases its argument: `x < PaperLib.Nat.josephusStep k x`. -/
theorem lt_josephusStep (k x : ℕ) : x < josephusStep k x := by
  rw [josephusStep_def]
  exact _root_.Nat.lt_succ_of_le (_root_.Nat.le_add_right x (x / (k - 1)))

/-- The backward step map `PaperLib.Nat.josephusStep k` is strictly monotone. -/
theorem strictMono_josephusStep (k : ℕ) : StrictMono (josephusStep k) := by
  intro x y hxy
  rw [josephusStep_def, josephusStep_def]
  exact _root_.Nat.succ_lt_succ
    (_root_.Nat.add_lt_add_of_lt_of_le hxy (_root_.Nat.div_le_div_right (_root_.Nat.le_of_lt hxy)))

/-- Iterating `PaperLib.Nat.josephusStep k` from any starting point `x` is strictly monotone in the
iterate count `p`. -/
theorem strictMono_josephusStep_iterate (k x : ℕ) :
    StrictMono (fun p ↦ (josephusStep k)^[p] x) :=
  strictMono_nat_of_lt_succ fun p ↦ by
    rw [Function.iterate_succ_apply']
    exact lt_josephusStep k _

/-- Iterating `PaperLib.Nat.josephusStep k` `p` times increases `x` by at least `p`. -/
theorem add_le_josephusStep_iterate (k p x : ℕ) : x + p ≤ (josephusStep k)^[p] x := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    have hlt := lt_josephusStep k ((josephusStep k)^[p] x)
    omega

/-- For `m ≤ k - 1`, the first `m` iterates of `PaperLib.Nat.josephusStep k` starting from `0`
increment by `1` at each step, yielding `(PaperLib.Nat.josephusStep k)^[m] 0 = m`. -/
theorem josephusStep_iterate_zero_of_le {k m : ℕ} (hm : m ≤ k - 1) :
    (josephusStep k)^[m] 0 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), josephusStep_def,
      _root_.Nat.div_eq_of_lt (by omega)]

/-- Shifting the starting point of `PaperLib.Nat.josephusStep k` from `0` by `k - 1` steps lands at
`k - 1`, so `(PaperLib.Nat.josephusStep k)^[p + (k - 1)] 0 = (PaperLib.Nat.josephusStep k)^[p]
(k - 1)`. -/
theorem josephusStep_iterate_add_pred (k p : ℕ) :
    (josephusStep k)^[p + (k - 1)] 0 = (josephusStep k)^[p] (k - 1) := by
  rw [Function.iterate_add_apply, josephusStep_iterate_zero_of_le (le_refl _)]

private theorem josephusStep_eq_mul_add_mod {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    josephusStep k x = k * (x / (k - 1)) + (x % (k - 1) + 1) := by
  have hdiv : (k - 1) * (x / (k - 1)) + x % (k - 1) = x := _root_.Nat.div_add_mod x (k - 1)
  have hmul : k * (x / (k - 1)) = (k - 1) * (x / (k - 1)) + x / (k - 1) := by
    rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel (by omega)]
  rw [josephusStep_def]
  omega

/-- Quotient of `PaperLib.Nat.josephusStep k x` upon division by `k` (`2 ≤ k`). -/
theorem josephusStep_div {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    josephusStep k x / k = x / (k - 1) := by
  have hmod : x % (k - 1) < k - 1 := _root_.Nat.mod_lt x (by omega)
  rw [josephusStep_eq_mul_add_mod hk x, _root_.Nat.add_comm,
    _root_.Nat.add_mul_div_left _ _ (by omega), _root_.Nat.div_eq_of_lt (by omega),
    _root_.Nat.zero_add]

/-- Remainder of `PaperLib.Nat.josephusStep k x` modulo `k` (`2 ≤ k`). -/
theorem josephusStep_mod {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    josephusStep k x % k = x % (k - 1) + 1 := by
  have hmod : x % (k - 1) < k - 1 := _root_.Nat.mod_lt x (by omega)
  rw [josephusStep_eq_mul_add_mod hk x, _root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_left,
    _root_.Nat.mod_eq_of_lt (by omega)]

/-- For `2 ≤ k`, `PaperLib.Nat.josephusStep k x` is never divisible by `k`. -/
theorem josephusStep_mod_ne_zero {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    josephusStep k x % k ≠ 0 := by
  rw [josephusStep_mod hk x]
  omega

/-- Order-preserving bijection between `ℕ` and the non-multiples `{y : ℕ // y % k ≠ 0}` induced by
`PaperLib.Nat.josephusStep k` for `2 ≤ k`, with inverse `y ↦ y - y / k - 1`. -/
@[expose]
def josephusStepEquivNonMultiple {k : ℕ} (hk : 2 ≤ k) : ℕ ≃ {y : ℕ // y % k ≠ 0} where
  toFun x := ⟨josephusStep k x, josephusStep_mod_ne_zero hk x⟩
  invFun y := y.1 - y.1 / k - 1
  left_inv x := by
    have hdiv := josephusStep_div hk x
    dsimp only
    rw [hdiv, josephusStep_def]
    omega
  right_inv y := by
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    dsimp only
    have hdiv_mod : k * (y / k) + y % k = y := _root_.Nat.div_add_mod y k
    have hmod_lt : y % k < k := _root_.Nat.mod_lt y (by omega)
    have hmod_pos : 1 ≤ y % k := _root_.Nat.pos_of_ne_zero hy
    have hy_div : y / k < y := _root_.Nat.div_lt_self (by omega) hk
    have hx_eq : y - y / k - 1 = (y % k - 1) + (k - 1) * (y / k) := by
      have hkmul : k * (y / k) = (k - 1) * (y / k) + y / k := by
        rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel (by omega)]
      omega
    have hx_div : (y - y / k - 1) / (k - 1) = y / k := by
      rw [hx_eq, _root_.Nat.add_mul_div_left _ _ (by omega), _root_.Nat.div_eq_of_lt (by omega),
        _root_.Nat.zero_add]
    rw [josephusStep_def, hx_div]
    omega

/-- Underlying natural number of `PaperLib.Nat.josephusStepEquivNonMultiple hk x`. -/
@[simp, grind =]
theorem coe_josephusStepEquivNonMultiple_apply {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    (josephusStepEquivNonMultiple hk x : ℕ) = josephusStep k x :=
  rfl

/-- Inverse evaluation of `PaperLib.Nat.josephusStepEquivNonMultiple hk` on
`y : {y : ℕ // y % k ≠ 0}`. -/
@[simp, grind =]
theorem josephusStepEquivNonMultiple_symm_apply {k : ℕ} (hk : 2 ≤ k)
    (y : {y : ℕ // y % k ≠ 0}) :
    (josephusStepEquivNonMultiple hk).symm y = y.1 - y.1 / k - 1 :=
  rfl

/-- If `x < n * (k - 1)` (`2 ≤ k`), then `PaperLib.Nat.josephusStep k x < n * k`. -/
theorem josephusStep_lt_mul {n k x : ℕ} (hk : 2 ≤ k) (hx : x < n * (k - 1)) :
    josephusStep k x < n * k := by
  have hn : 1 ≤ n := by rcases eq_or_ne n 0 with rfl | hn0 <;> [simp at hx; omega]
  have hq : x / (k - 1) < n := (_root_.Nat.div_lt_iff_lt_mul (by omega)).mpr hx
  have hr : x % (k - 1) < k - 1 := _root_.Nat.mod_lt x (by omega)
  have hmul : k * (x / (k - 1)) ≤ k * (n - 1) := _root_.Nat.mul_le_mul_left k (by omega)
  have hkn : k * (n - 1) + k = n * k := by
    rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel hn, _root_.Nat.mul_comm]
  rw [josephusStep_eq_mul_add_mod hk x]
  omega

private theorem mul_sub_one_sub_josephusStep_decomp {n k x : ℕ} (hk : 2 ≤ k)
    (hx : x < n * (k - 1)) :
    n * k - 1 - josephusStep k x =
      (k - 1 - (x % (k - 1) + 1)) + k * (n - 1 - x / (k - 1)) := by
  have hn : 1 ≤ n := by rcases eq_or_ne n 0 with rfl | hn0 <;> [simp at hx; omega]
  have hq : x / (k - 1) ≤ n - 1 := by
    have := (_root_.Nat.div_lt_iff_lt_mul (by omega)).mpr hx; omega
  have hr : x % (k - 1) + 1 ≤ k - 1 := by
    have := _root_.Nat.mod_lt x (by omega : 0 < k - 1); omega
  have hkmul : k * (n - 1 - x / (k - 1)) + k * (x / (k - 1)) = k * (n - 1) := by
    rw [← _root_.Nat.mul_add, _root_.Nat.sub_add_cancel hq]
  have hkn : k * (n - 1) + k = n * k := by
    rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel hn, _root_.Nat.mul_comm]
  have hstep := josephusStep_eq_mul_add_mod hk x
  omega

/-- For `x < n * (k - 1)` (`2 ≤ k`), the reflected tick `n * k - 1 - PaperLib.Nat.josephusStep k x`
is a non-elimination tick (`% k ≠ k - 1`). -/
theorem mul_sub_one_sub_josephusStep_mod {n k x : ℕ} (hk : 2 ≤ k) (hx : x < n * (k - 1)) :
    (n * k - 1 - josephusStep k x) % k ≠ k - 1 := by
  have hr : x % (k - 1) + 1 ≤ k - 1 := by
    have := _root_.Nat.mod_lt x (by omega : 0 < k - 1); omega
  rw [mul_sub_one_sub_josephusStep_decomp hk hx, _root_.Nat.add_mul_mod_self_left,
    _root_.Nat.mod_eq_of_lt (by omega)]
  omega

/-- For `x < n * (k - 1)` (`2 ≤ k`), the forward non-elimination jump from tick
`s = n * k - 1 - PaperLib.Nat.josephusStep k x` lands at tick `n + s - s / k = n * k - 1 - x`. -/
theorem add_mul_sub_one_sub_josephusStep_div {n k x : ℕ} (hk : 2 ≤ k) (hx : x < n * (k - 1)) :
    n + (n * k - 1 - josephusStep k x) - (n * k - 1 - josephusStep k x) / k =
      n * k - 1 - x := by
  have hn : 1 ≤ n := by rcases eq_or_ne n 0 with rfl | hn0 <;> [simp at hx; omega]
  have hq : x / (k - 1) < n := (_root_.Nat.div_lt_iff_lt_mul (by omega)).mpr hx
  have : josephusStep k x < n * k := josephusStep_lt_mul hk hx
  have hnk : n * (k - 1) + n = n * k := by
    rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel (by omega)]
  have hs_div : (n * k - 1 - josephusStep k x) / k = n - 1 - x / (k - 1) := by
    have : x % (k - 1) + 1 ≤ k - 1 := by
      have := _root_.Nat.mod_lt x (by omega : 0 < k - 1); omega
    rw [mul_sub_one_sub_josephusStep_decomp hk hx, _root_.Nat.add_mul_div_left _ _ (by omega),
      _root_.Nat.div_eq_of_lt (by omega), _root_.Nat.zero_add]
  rw [hs_div, josephusStep_def]
  omega

/-- Minimal stopping index `p` for which `n * (k - 1) ≤ (PaperLib.Nat.josephusStep k)^[p] (k - 1)`
when `2 ≤ k` (and `0` when `k < 2`), computed by bounded forward search over `n * (k - 1)` steps.
-/
@[expose]
def josephusIterCount (n k : ℕ) : ℕ :=
  if 2 ≤ k then loop (n * (k - 1)) k (k - 1) (n * (k - 1)) else 0
where
  /-- Bounded recursive search for the first iterate reaching `bound`. -/
  loop (bound k cur fuel : ℕ) : ℕ :=
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      if bound ≤ cur then 0 else loop bound k (josephusStep k cur) fuel' + 1

private theorem josephusIterCount_loop_spec {bound k cur fuel : ℕ} (h : bound ≤ cur + fuel) :
    bound ≤ (josephusStep k)^[josephusIterCount.loop bound k cur fuel] cur := by
  induction fuel generalizing cur with
  | zero => simpa [josephusIterCount.loop] using h
  | succ fuel' ih =>
    simp only [josephusIterCount.loop]
    split_ifs with hle
    · simpa using hle
    · have hlt : cur < josephusStep k cur := lt_josephusStep k cur
      rw [Function.iterate_succ_apply]
      exact ih (by omega)

private theorem josephusIterCount_loop_lt {bound k cur fuel q : ℕ}
    (hq : q < josephusIterCount.loop bound k cur fuel) :
    (josephusStep k)^[q] cur < bound := by
  induction fuel generalizing cur q with
  | zero => simp [josephusIterCount.loop] at hq
  | succ fuel' ih =>
    simp only [josephusIterCount.loop] at hq
    split_ifs at hq with hle
    · simp at hq
    · cases q with
      | zero => simpa using _root_.Nat.lt_of_not_ge hle
      | succ q' =>
        rw [Function.iterate_succ_apply]
        exact ih (by omega)

/-- At `n = 0`, `PaperLib.Nat.josephusIterCount 0 k = 0`. -/
@[simp, grind =]
theorem josephusIterCount_zero (k : ℕ) : josephusIterCount 0 k = 0 := by
  simp [josephusIterCount, josephusIterCount.loop]

/-- At `n = 1`, `PaperLib.Nat.josephusIterCount 1 k = 0`. -/
@[simp, grind =]
theorem josephusIterCount_one (k : ℕ) : josephusIterCount 1 k = 0 := by
  simp only [josephusIterCount, _root_.Nat.one_mul]
  split_ifs with hk
  · cases h : k - 1 with
    | zero => rfl
    | succ d => simp [josephusIterCount.loop]
  · rfl

/-- For `2 ≤ k`, the `PaperLib.Nat.josephusIterCount n k`-th iterate of
`PaperLib.Nat.josephusStep k` from `k - 1` is at least `n * (k - 1)`. -/
theorem mul_pred_le_josephusStep_iter {n k : ℕ} (hk : 2 ≤ k) :
    n * (k - 1) ≤ (josephusStep k)^[josephusIterCount n k] (k - 1) := by
  simp only [josephusIterCount, hk, ↓reduceIte]
  exact josephusIterCount_loop_spec (_root_.Nat.le_add_left _ _)

/-- Every iterate strictly prior to `PaperLib.Nat.josephusIterCount n k` (`2 ≤ k`) lies strictly
below `n * (k - 1)`. -/
theorem josephusStep_iter_lt_mul_pred {n k q : ℕ} (hk : 2 ≤ k)
    (hq : q < josephusIterCount n k) :
    (josephusStep k)^[q] (k - 1) < n * (k - 1) := by
  simp only [josephusIterCount, hk, ↓reduceIte] at hq
  exact josephusIterCount_loop_lt hq

/-- For `2 ≤ n` and `2 ≤ k`, at least one backward step is needed:
`1 ≤ PaperLib.Nat.josephusIterCount n k`. -/
theorem one_le_josephusIterCount {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    1 ≤ josephusIterCount n k := by
  by_contra hlt
  have h0 : josephusIterCount n k = 0 := by omega
  have hle := mul_pred_le_josephusStep_iter (n := n) hk
  rw [h0, Function.iterate_zero_apply] at hle
  have hgt : k - 1 < n * (k - 1) := by
    have : 2 * (k - 1) ≤ n * (k - 1) := _root_.Nat.mul_le_mul_right _ hn
    omega
  omega

/-- For `2 ≤ n` and `2 ≤ k`, the iterate immediately preceding `PaperLib.Nat.josephusIterCount n k`
lies strictly below `n * (k - 1)`. -/
theorem josephusStep_iter_pred_lt_mul_pred {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (josephusStep k)^[josephusIterCount n k - 1] (k - 1) < n * (k - 1) := by
  have hpos := one_le_josephusIterCount hn hk
  exact josephusStep_iter_lt_mul_pred hk (by omega)

/-- For `1 ≤ n` and `2 ≤ k`,
`(PaperLib.Nat.josephusStep k)^[PaperLib.Nat.josephusIterCount n k] (k - 1)` is strictly less
than `n * k`. -/
theorem josephusStep_iter_lt_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (josephusStep k)^[josephusIterCount n k] (k - 1) < n * k := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [josephusIterCount_one, Function.iterate_zero_apply, _root_.Nat.one_mul]
    omega
  · have hn2 : 2 ≤ n := by omega
    have hpos : 1 ≤ josephusIterCount n k := one_le_josephusIterCount hn2 hk
    have hpred : josephusIterCount n k = (josephusIterCount n k - 1) + 1 := by omega
    rw [hpred, Function.iterate_succ_apply']
    exact josephusStep_lt_mul hk (josephusStep_iter_pred_lt_mul_pred hn2 hk)

/-- Uniqueness characterization of `PaperLib.Nat.josephusIterCount n k` (`2 ≤ k`) as the least
iterate index `p` reaching `n * (k - 1)`. -/
theorem josephusIterCount_eq_iff {n k p : ℕ} (hk : 2 ≤ k) :
    p = josephusIterCount n k ↔
      (∀ q < p, (josephusStep k)^[q] (k - 1) < n * (k - 1)) ∧
        n * (k - 1) ≤ (josephusStep k)^[p] (k - 1) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hq ↦ josephusStep_iter_lt_mul_pred hk hq, mul_pred_le_josephusStep_iter hk⟩
  · rintro ⟨hlt, hge⟩
    by_contra hne
    rcases _root_.Nat.lt_or_gt_of_ne hne with hp | hp
    · exact absurd hge (not_le_of_gt (josephusStep_iter_lt_mul_pred hk hp))
    · exact absurd (mul_pred_le_josephusStep_iter hk) (not_le_of_gt (hlt _ hp))

/-- Two-sided bracket characterization of `PaperLib.Nat.josephusIterCount n k` for `2 ≤ n` and
`2 ≤ k`. -/
theorem josephusIterCount_eq_iff_of_two_le {n k p : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    p = josephusIterCount n k ↔
      1 ≤ p ∧ (josephusStep k)^[p - 1] (k - 1) < n * (k - 1) ∧
        n * (k - 1) ≤ (josephusStep k)^[p] (k - 1) := by
  rw [josephusIterCount_eq_iff hk]
  constructor
  · rintro ⟨hlt, hge⟩
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      rw [hpz, Function.iterate_zero_apply] at hge
      have : 2 * (k - 1) ≤ n * (k - 1) := _root_.Nat.mul_le_mul_right _ hn
      omega
    exact ⟨hp1, hlt (p - 1) (by omega), hge⟩
  · rintro ⟨hp1, hpred, hge⟩
    refine ⟨fun q hq ↦ ?_, hge⟩
    have hle : (josephusStep k)^[q] (k - 1) ≤ (josephusStep k)^[p - 1] (k - 1) :=
      (strictMono_josephusStep_iterate k (k - 1)).monotone (by omega)
    exact lt_of_le_of_lt hle hpred

end PaperLib.Nat

namespace PaperLib.List

open _root_.List

section BackwardOrbit

variable {α : Type*}

private theorem sub_any_lt_mul {n k m : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    n * k - 1 - m < n * k := by
  have := _root_.Nat.mul_pos hn (by omega : 0 < k); omega

private theorem josephusQueue_sub_iter_getElem_zero {k q : ℕ} (hk : 2 ≤ k) (l : List α)
    (hl : l ≠ []) (hq : q ≤ PaperLib.Nat.josephusIterCount l.length k) :
    (josephusQueue k
        (l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[q] (k - 1)) l)[0]'(
        length_josephusQueue_pos (by omega) (sub_any_lt_mul (length_pos_iff.mpr hl) hk)) =
      josephusElim k l hl := by
  have hn : 1 ≤ l.length := length_pos_iff.mpr hl
  induction q with
  | zero =>
    have ht0 :
        l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[0] (k - 1) = (l.length - 1) * k := by
      rw [Function.iterate_zero_apply]
      cases hlen : l.length with
      | zero => omega
      | succ m => rw [_root_.Nat.add_sub_cancel, _root_.Nat.succ_mul]; omega
    have hcongr :
        (josephusQueue k
            (l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[0] (k - 1)) l)[0]'(
            length_josephusQueue_pos (by omega) (sub_any_lt_mul hn hk)) =
          ([josephusElim k l hl])[0]'(by simp) :=
      getElem_congr_coll (by rw [ht0, josephusQueue_sub_one_mul (by omega) l hl]) _ _
    simpa using hcongr
  | succ q ih =>
    have hq_lt : q < PaperLib.Nat.josephusIterCount l.length k := _root_.Nat.lt_of_succ_le hq
    have hx_lt := PaperLib.Nat.josephusStep_iter_lt_mul_pred hk hq_lt
    let s := l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[q + 1] (k - 1)
    have hs_eq : s =
        l.length * k - 1 -
          PaperLib.Nat.josephusStep k ((PaperLib.Nat.josephusStep k)^[q] (k - 1)) := by
      simp [s, Function.iterate_succ_apply']
    have hs_lt : s < l.length * k := sub_any_lt_mul hn hk
    have hs_mod : s % k ≠ k - 1 :=
      hs_eq ▸ PaperLib.Nat.mul_sub_one_sub_josephusStep_mod hk hx_lt
    have hs_jump : l.length + s - s / k =
        l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[q] (k - 1) :=
      hs_eq ▸ PaperLib.Nat.add_mul_sub_one_sub_josephusStep_div hk hx_lt
    have hjump := josephusQueue_nonElim_jump hk l hs_lt hs_mod
    have hcongr :
        (josephusQueue k (l.length + s - s / k) l)[0]'(by
            rw [hs_jump]; exact length_josephusQueue_pos (by omega) (sub_any_lt_mul hn hk)) =
          (josephusQueue k
              (l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[q] (k - 1)) l)[0]'(
            length_josephusQueue_pos (by omega) (sub_any_lt_mul hn hk)) :=
      getElem_congr_coll (congrArg (fun t ↦ josephusQueue k t l) hs_jump) _ _
    exact ((getElem_congr_coll rfl _ _).trans hjump.symm).trans
      ((getElem_congr_coll rfl _ _).trans (hcongr.trans (ih (_root_.Nat.le_of_lt hq_lt))))

/-- Backward-orbit survivor formula on any non-empty list `l` (`2 ≤ k`): the survivor of circular
elimination is the element of `l` at index
`l.length * k - 1 - (PaperLib.Nat.josephusStep k)^[PaperLib.Nat.josephusIterCount l.length k]
(k - 1)`. -/
theorem josephusElim_eq_getElem_sub_iter {k : ℕ} (hk : 2 ≤ k) (l : List α) (hl : l ≠ []) :
    josephusElim k l hl =
      l[l.length * k - 1 -
          (PaperLib.Nat.josephusStep k)^[PaperLib.Nat.josephusIterCount l.length k] (k - 1)]'(by
        have hn : 1 ≤ l.length := length_pos_iff.mpr hl
        have hge := PaperLib.Nat.mul_pred_le_josephusStep_iter (n := l.length) hk
        have hnk : l.length * (k - 1) + l.length = l.length * k := by
          rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel (by omega)]
        omega) := by
  have hn : 1 ≤ l.length := length_pos_iff.mpr hl
  have ht_lt :
      l.length * k - 1 -
          (PaperLib.Nat.josephusStep k)^[PaperLib.Nat.josephusIterCount l.length k] (k - 1) <
        l.length := by
    have hge := PaperLib.Nat.mul_pred_le_josephusStep_iter (n := l.length) hk
    have hnk : l.length * (k - 1) + l.length = l.length * k := by
      rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel (by omega)]
    omega
  have h0 := josephusQueue_sub_iter_getElem_zero hk l hl (le_refl _)
  have hpre := josephusQueue_getElem_zero_of_lt (k := k) (by omega) l ht_lt
  exact h0.symm.trans ((getElem_congr_coll rfl _ _).trans hpre)

end BackwardOrbit

end PaperLib.List

namespace PaperLib.Nat

open _root_.Nat

/-- Backward-orbit formula for the 0-indexed Josephus survivor (`1 ≤ n`, `2 ≤ k`):
`PaperLib.Nat.josephusZero n k = n * k - 1 -
(PaperLib.Nat.josephusStep k)^[PaperLib.Nat.josephusIterCount n k] (k - 1)`. -/
theorem josephusZero_eq_mul_sub_one_sub_iter {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    josephusZero n k =
      n * k - 1 - (josephusStep k)^[josephusIterCount n k] (k - 1) := by
  have hne : n ≠ 0 := by omega
  rw [josephusZero_def]; simp only [hne, ↓reduceDIte]
  rw [PaperLib.List.josephusElim_eq_getElem_sub_iter hk (_root_.List.range n)
    (_root_.List.range_ne_nil.mpr hne)]; simp

/-- Backward-orbit formula for the 1-indexed Josephus survivor (`1 ≤ n`, `2 ≤ k`):
`PaperLib.Nat.josephus n k = n * k -
(PaperLib.Nat.josephusStep k)^[PaperLib.Nat.josephusIterCount n k] (k - 1)`. -/
theorem josephus_eq_mul_sub_iter {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    josephus n k = n * k - (josephusStep k)^[josephusIterCount n k] (k - 1) := by
  have hlt := josephusStep_iter_lt_mul hn hk
  rw [josephus_eq_josephusZero_add_one hn k, josephusZero_eq_mul_sub_one_sub_iter hn hk]
  omega

/-- Exponential lower bound on iterates of `PaperLib.Nat.josephusStep k` (`2 ≤ k`):
`((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ p ≤
((PaperLib.Nat.josephusStep k)^[p] (k - 1) : ℝ)`. -/
theorem josephusStep_iter_ge_geom {k : ℕ} (hk : 2 ≤ k) (p : ℕ) :
    ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ p ≤ ((josephusStep k)^[p] (k - 1) : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := _root_.Nat.ofNat_le_cast.mpr hk; linarith
  induction p with
  | zero => simp [_root_.Nat.cast_sub hk1]
  | succ p ih =>
    let u := (josephusStep k)^[p] (k - 1)
    have hdiv_nat : u ≤ (k - 1) * (u / (k - 1) + 1) := by
      have hdm := _root_.Nat.div_add_mod u (k - 1)
      have hrm := _root_.Nat.mod_lt u (by omega : 0 < k - 1)
      have : (k - 1) * (u / (k - 1) + 1) = (k - 1) * (u / (k - 1)) + (k - 1) := by ring
      omega
    have hdiv_real : (u : ℝ) ≤ ((k : ℝ) - 1) * ((u / (k - 1) : ℕ) + 1 : ℝ) := by
      simpa [_root_.Nat.cast_mul, _root_.Nat.cast_add, _root_.Nat.cast_sub hk1] using
        (_root_.Nat.cast_le (α := ℝ)).mpr hdiv_nat
    have hstep_div :
        ((k : ℝ) / ((k : ℝ) - 1)) * (u : ℝ) ≤ ((josephusStep k u : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos, josephusStep_def]; push_cast; nlinarith
    rw [Function.iterate_succ_apply']
    calc
      ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (p + 1)
        = ((k : ℝ) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ p) := by ring
      _ ≤ ((k : ℝ) / ((k : ℝ) - 1)) * (u : ℝ) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg (_root_.Nat.cast_nonneg k) (le_of_lt hd_pos))
      _ ≤ ((josephusStep k u : ℕ) : ℝ) := hstep_div

/-- Exponential upper bound on iterates of `PaperLib.Nat.josephusStep k` (`2 ≤ k`):
`((PaperLib.Nat.josephusStep k)^[p] (k - 1) : ℝ) + ((k : ℝ) - 1) ≤
  2 * ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ p`. -/
theorem josephusStep_iter_add_le_two_mul_geom {k : ℕ} (hk : 2 ≤ k) (p : ℕ) :
    ((josephusStep k)^[p] (k - 1) : ℝ) + ((k : ℝ) - 1) ≤
      2 * ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ p := by
  have hk1 : 1 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := _root_.Nat.ofNat_le_cast.mpr hk; linarith
  induction p with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, _root_.Nat.cast_sub hk1, _root_.Nat.cast_one]
    linarith
  | succ p ih =>
    let u := (josephusStep k)^[p] (k - 1)
    have hdiv_real : (((k : ℝ) - 1) * ((u / (k - 1) : ℕ) : ℝ)) ≤ (u : ℝ) := by
      simpa [_root_.Nat.cast_mul, _root_.Nat.cast_sub hk1] using
        (_root_.Nat.cast_le (α := ℝ)).mpr (_root_.Nat.mul_div_le u (k - 1))
    have hstep_div :
        ((josephusStep k u : ℕ) : ℝ) + ((k : ℝ) - 1) ≤
          ((k : ℝ) / ((k : ℝ) - 1)) * ((u : ℝ) + ((k : ℝ) - 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos, josephusStep_def]; push_cast; nlinarith
    rw [Function.iterate_succ_apply']
    calc
      ((josephusStep k u : ℕ) : ℝ) + ((k : ℝ) - 1)
        ≤ ((k : ℝ) / ((k : ℝ) - 1)) * ((u : ℝ) + ((k : ℝ) - 1)) := hstep_div
      _ ≤ ((k : ℝ) / ((k : ℝ) - 1)) *
            (2 * ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ p) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg (_root_.Nat.cast_nonneg k) (le_of_lt hd_pos))
      _ = 2 * ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (p + 1) := by ring

private theorem josephusQueue_range_of_le {n k t : ℕ} (ht : t ≤ n) :
    PaperLib.List.josephusQueue k t (_root_.List.range n) =
      _root_.List.Ico t n ++ (_root_.List.range t).filter (fun s ↦ decide (s % k ≠ k - 1)) := by
  induction t with
  | zero => simp [_root_.List.Ico.zero_bot]
  | succ t ih =>
    have ht_lt : t < n := _root_.Nat.lt_of_succ_le ht
    rw [PaperLib.List.josephusQueue_succ, ih (_root_.Nat.le_of_lt ht_lt),
      _root_.List.Ico.eq_cons ht_lt, _root_.List.cons_append, PaperLib.List.josephusQueueTick_def,
      _root_.List.range_succ, _root_.List.filter_append]
    by_cases hmod : t % k = k - 1 <;>
      simp [hmod, _root_.List.rotate_cons_succ, _root_.List.append_assoc]

private theorem filter_range_mul_eq_map {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (_root_.List.range (m * k)).filter (fun s ↦ decide (s % k ≠ k - 1)) =
      (_root_.List.range (m * (k - 1))).map (fun i ↦ i + i / (k - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk_split : (m + 1) * k = m * k + (k - 1) + 1 := by
      rw [_root_.Nat.succ_mul]
      omega
    have hpred_split : (m + 1) * (k - 1) = m * (k - 1) + (k - 1) :=
      _root_.Nat.succ_mul m (k - 1)
    have hlast : (m * k + (k - 1)) % k = k - 1 := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right,
        _root_.Nat.mod_eq_of_lt (by omega)]
    have hlhs :
        (_root_.List.range ((m + 1) * k)).filter (fun s ↦ decide (s % k ≠ k - 1)) =
          (_root_.List.range (m * k)).filter (fun s ↦ decide (s % k ≠ k - 1)) ++
            ((_root_.List.range (k - 1)).map (m * k + ·)).filter
              (fun s ↦ decide (s % k ≠ k - 1)) := by
      rw [hk_split, _root_.List.range_succ, _root_.List.filter_append, _root_.List.range_add,
        _root_.List.filter_append]
      simp [hlast]
    have hkeep :
        ((_root_.List.range (k - 1)).map (m * k + ·)).filter (fun s ↦ decide (s % k ≠ k - 1)) =
          (_root_.List.range (k - 1)).map (m * k + ·) := by
      rw [_root_.List.filter_eq_self]
      intro s hs
      rcases _root_.List.mem_map.mp hs with ⟨r, hr, rfl⟩
      rw [_root_.List.mem_range] at hr
      simp only [decide_eq_true_eq]
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right,
        _root_.Nat.mod_eq_of_lt (by omega)]
      omega
    have hrhs :
        (_root_.List.range ((m + 1) * (k - 1))).map (fun i ↦ i + i / (k - 1)) =
          (_root_.List.range (m * (k - 1))).map (fun i ↦ i + i / (k - 1)) ++
            ((_root_.List.range (k - 1)).map (m * (k - 1) + ·)).map
              (fun i ↦ i + i / (k - 1)) := by
      rw [hpred_split, _root_.List.range_add, _root_.List.map_append]
    have htail :
        (_root_.List.range (k - 1)).map (m * k + ·) =
          ((_root_.List.range (k - 1)).map (m * (k - 1) + ·)).map
            (fun i ↦ i + i / (k - 1)) := by
      rw [_root_.List.map_map]
      apply _root_.List.map_congr_left
      intro r hr
      rw [_root_.List.mem_range] at hr
      dsimp only [Function.comp_apply]
      have hdiv : (m * (k - 1) + r) / (k - 1) = m := by
        rw [_root_.Nat.add_comm, _root_.Nat.mul_comm, _root_.Nat.add_mul_div_left _ _ (by omega),
          _root_.Nat.div_eq_of_lt hr, _root_.Nat.zero_add]
      rw [hdiv]
      have hkm : m * k = m * (k - 1) + m := by
        rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel (by omega)]
      omega
    rw [hlhs, ih, hkeep, htail, ← hrhs]

private theorem josephusQueue_range_div_mul_eq_map {n k : ℕ} (hk : 2 ≤ k) :
    PaperLib.List.josephusQueue k ((n / k) * k) (_root_.List.range n) =
      (_root_.List.range (n - n / k)).map
        (fun j ↦ if j < n % k then j + n - n % k else (j - n % k) + (j - n % k) / (k - 1)) := by
  have hm_le : (n / k) * k ≤ n := by rw [_root_.Nat.mul_comm]; exact _root_.Nat.mul_div_le n k
  have hdm : (n / k) * k + n % k = n := by
    rw [_root_.Nat.mul_comm]; exact _root_.Nat.div_add_mod n k
  have hrem : n - (n / k) * k = n % k := by omega
  have hlen_sub : n % k + (n / k) * (k - 1) = n - n / k := by
    have hkm : (n / k) * k = (n / k) * (k - 1) + n / k := by
      rw [← _root_.Nat.mul_add_one, _root_.Nat.sub_add_cancel (by omega)]
    omega
  rw [josephusQueue_range_of_le hm_le, filter_range_mul_eq_map hk (n / k)]
  apply _root_.List.ext_getElem
  · simp [_root_.List.Ico.length, hrem, hlen_sub]
  · intro j h₁ h₂
    rw [_root_.List.length_map, _root_.List.length_range] at h₂
    simp only [_root_.List.getElem_map, _root_.List.getElem_range]
    split_ifs with hj
    · have hj_ico : j < (_root_.List.Ico ((n / k) * k) n).length := by
        rw [_root_.List.Ico.length, hrem]; exact hj
      rw [_root_.List.getElem_append_left hj_ico]
      simp only [_root_.List.Ico, _root_.List.getElem_range']
      omega
    · have hj_ge : (_root_.List.Ico ((n / k) * k) n).length ≤ j := by
        rw [_root_.List.Ico.length, hrem]; omega
      have hico_len : (_root_.List.Ico ((n / k) * k) n).length = n % k := by
        rw [_root_.List.Ico.length, hrem]
      rw [_root_.List.getElem_append_right hj_ge]
      simp only [hico_len, _root_.List.getElem_map, _root_.List.getElem_range]

/-- Batch-elimination reduction for the 0-indexed Josephus survivor (`2 ≤ k ≤ n`): advancing one
full pass `(n / k) * k` ticks reduces circle size `n` to `n - n / k`. -/
theorem josephusZero_batch {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    josephusZero n k =
      if josephusZero (n - n / k) k < n % k then
        josephusZero (n - n / k) k + n - n % k
      else
        (josephusZero (n - n / k) k - n % k) +
          (josephusZero (n - n / k) k - n % k) / (k - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hdiv_lt : n / k < n := _root_.Nat.div_lt_self (by omega) hk
  have hsub0 : n - n / k ≠ 0 := by omega
  have hm_lt : n / k < (_root_.List.range n).length := by simpa using hdiv_lt
  let g : ℕ → ℕ :=
    fun j ↦ if j < n % k then j + n - n % k else (j - n % k) + (j - n % k) / (k - 1)
  have helim := PaperLib.List.josephusElim_josephusQueue_mul (k := k) (by omega)
    (_root_.List.range n) hm_lt
  rw [josephusZero_def]
  simp only [hn0, ↓reduceDIte]
  rw [← helim]
  simp only [josephusQueue_range_div_mul_eq_map hk]
  rw [PaperLib.List.josephusElim_map g k (_root_.List.range (n - n / k))
      (_root_.List.range_ne_nil.mpr hsub0) _,
    josephusZero_def]
  simp only [hsub0, ↓reduceDIte, g]

end PaperLib.Nat
