module

public import PaperLib.Combinatorics.Enumerative.Josephus.StepFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Josephus Queue Round Synchronization and Logarithmic Stopping Bounds

This module completes the block-of-`k` queue synchronization laws and establishes sharp floor and
ceiling logarithmic bounds on the backward-step stopping index `PaperLib.Nat.josephusIterCount`:

1. **Block-of-`k` queue synchronization and plateau dynamics**: within each block of `k` single-tick
   transitions (`1 ≤ k`), the first `r ≤ k - 1` ticks rotate `PaperLib.List.josephusQueue k (m * k)
   l` left by `r` slots (`PaperLib.List.josephusQueue_mul_add_of_lt_pred`), the `k`-th tick
   completes one `PaperLib.List.josephusRound k` (`PaperLib.List.josephusQueue_succ_mul`), and `m`
   blocks agree with the `m`-fold iterate `(PaperLib.List.josephusRound k)^[m] l`
   (`PaperLib.List.josephusQueue_mul_eq_iterate`). Across the entire survivor plateau
   `(l.length - 1) * k ≤ t < l.length * k`, the queue equals the constant singleton
   `[PaperLib.List.josephusElim k l hl]`
   (`PaperLib.List.josephusQueue_eq_singleton_of_mem_plateau`), and for `l.length * k ≤ t` the queue
   is empty (`PaperLib.List.josephusQueue_eq_nil_of_le`).
2. **Logarithmic floor and ceiling bounds on `PaperLib.Nat.josephusIterCount`**: combining the real
   affine-exponential growth sandwich of `PaperLib.Nat.josephusStep` with logarithms of base
   `k / (k - 1) > 1` (`2 ≤ k`) yields both `ℕ`-valued (`⌈·⌉₊`, `⌊·⌋₊`) and `ℤ`-valued (`⌈·⌉`, `⌊·⌋`)
   two-sided stopping bounds for `1 ≤ n` and `2 ≤ n`, together with the linear-in-`k` ceiling bound
   `⌈log n / log (k / (k - 1))⌉ ≤ ⌈k * log n⌉`.

## Main results

- `PaperLib.List.josephusQueue_mul_add_of_lt_pred`, `PaperLib.List.josephusQueue_succ_mul`,
  `PaperLib.List.josephusQueue_mul_eq_iterate`: sub-block cyclic rotation and `m`-round iteration
  identities for `PaperLib.List.josephusQueue`.
- `PaperLib.List.josephusQueue_eq_singleton_of_mem_plateau`,
  `PaperLib.List.josephusQueue_eq_nil_of_le`: constant singleton survivor plateau on
  `[(l.length - 1) * k, l.length * k)` and emptiness from tick `l.length * k` onward.
- `PaperLib.Nat.ceil_log_add_one_div_two_le_josephusIterCount`,
  `PaperLib.Nat.intCeil_log_add_one_div_two_le_josephusIterCount`,
  `PaperLib.Nat.josephusIterCount_le_ceil_log_div`,
  `PaperLib.Nat.josephusIterCount_le_intCeil_log_div`,
  `PaperLib.Nat.ceil_log_div_le_ceil_mul_log`,
  `PaperLib.Nat.intCeil_log_div_le_intCeil_mul_log`: logarithmic ceiling sandwich for `1 ≤ n` and
  `2 ≤ k`.
- `PaperLib.Nat.floor_log_div_two_add_one_le_josephusIterCount`,
  `PaperLib.Nat.intFloor_log_div_two_add_one_le_josephusIterCount`,
  `PaperLib.Nat.josephusIterCount_le_floor_log_div_add_one`,
  `PaperLib.Nat.josephusIterCount_le_intFloor_log_div_add_one`: logarithmic floor-plus-one sandwich
  for `2 ≤ n` and `2 ≤ k`.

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

section QueueRounds

variable {α : Type*}

/-- Within each block of `k` single-tick transitions (`1 ≤ k`), the first `r ≤ k - 1` ticks after
`m * k` cyclically rotate `PaperLib.List.josephusQueue k (m * k) l` left by `r` positions without
eliminating any element. -/
theorem josephusQueue_mul_add_of_lt_pred {k : ℕ} (hk : 1 ≤ k) (l : List α) (m r : ℕ)
    (hr : r ≤ k - 1) :
    josephusQueue k (m * k + r) l = (josephusQueue k (m * k) l).rotate r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1_lt : r + 1 < k := _root_.Nat.lt_of_le_pred hk hr
    have hmod : (m * k + r) % k ≠ k - 1 := by
      rw [_root_.Nat.add_comm, _root_.Nat.add_mul_mod_self_right,
        _root_.Nat.mod_eq_of_lt (_root_.Nat.lt_of_succ_lt hr1_lt)]
      exact ne_of_lt (_root_.Nat.lt_of_succ_le hr)
    rw [← _root_.Nat.add_assoc, josephusQueue_succ, ih (_root_.Nat.le_of_succ_le hr),
      josephusQueueTick_def]
    simp only [hmod, ↓reduceIte, rotate_rotate]

/-- Advancing from tick `m * k` to tick `(m + 1) * k` (`1 ≤ k`) applies one circular elimination
round `PaperLib.List.josephusRound k` to `PaperLib.List.josephusQueue k (m * k) l`. -/
theorem josephusQueue_succ_mul {k : ℕ} (hk : 1 ≤ k) (l : List α) (m : ℕ) :
    josephusQueue k ((m + 1) * k) l = josephusRound k (josephusQueue k (m * k) l) := by
  rw [_root_.Nat.succ_mul, josephusQueue_mul_add, josephusQueue_self hk]

/-- After `m` full blocks of `k` ticks (`1 ≤ k`), the single-tick queue state
`PaperLib.List.josephusQueue k (m * k) l` equals the `m`-fold round iterate
`(PaperLib.List.josephusRound k)^[m] l`. -/
theorem josephusQueue_mul_eq_iterate {k : ℕ} (hk : 1 ≤ k) (l : List α) (m : ℕ) :
    josephusQueue k (m * k) l = (josephusRound k)^[m] l := by
  induction m with
  | zero => simp
  | succ m ih => rw [josephusQueue_succ_mul hk, ih, Function.iterate_succ_apply']

/-- Across every tick `t` in the survivor plateau `(l.length - 1) * k ≤ t < l.length * k` (`1 ≤ k`)
on a non-empty list `l`, the queue is the constant singleton `[PaperLib.List.josephusElim k l hl]`.
-/
theorem josephusQueue_eq_singleton_of_mem_plateau {k t : ℕ} (hk : 1 ≤ k) (l : List α)
    (hl : l ≠ []) (hlo : (l.length - 1) * k ≤ t) (hhi : t < l.length * k) :
    josephusQueue k t l = [josephusElim k l hl] := by
  have hmul : (l.length - 1) * k + k = l.length * k := by
    rw [← _root_.Nat.add_one_mul, _root_.Nat.sub_add_cancel (length_pos_iff.mpr hl)]
  have ht_eq : t = (l.length - 1) * k + (t - (l.length - 1) * k) :=
    (_root_.Nat.add_sub_of_le hlo).symm
  have hr : t - (l.length - 1) * k ≤ k - 1 := by omega
  rw [ht_eq, josephusQueue_mul_add_of_lt_pred hk l (l.length - 1) _ hr,
    josephusQueue_sub_one_mul hk l hl, rotate_singleton]

/-- Once at least `l.length * k` ticks have elapsed (`1 ≤ k`), all elements have been eliminated and
`PaperLib.List.josephusQueue k t l` is empty. -/
theorem josephusQueue_eq_nil_of_le {k t : ℕ} (hk : 1 ≤ k) (l : List α) (ht : l.length * k ≤ t) :
    josephusQueue k t l = [] := by
  rw [eq_nil_iff_length_eq_zero, length_josephusQueue hk l]
  have hdiv : l.length ≤ t / k := (_root_.Nat.le_div_iff_mul_le hk).mpr ht
  omega

end QueueRounds

end PaperLib.List

namespace PaperLib.Nat

open _root_.Nat

section LogStoppingBounds

private theorem log_div_pred_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
  have hd_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := _root_.Nat.ofNat_le_cast.mpr hk
    linarith
  exact Real.log_pos ((one_lt_div hd_pos).mpr (by linarith))

private theorem one_div_le_log_div_pred {k : ℕ} (hk : 2 ≤ k) :
    1 / (k : ℝ) ≤ Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := _root_.Nat.ofNat_le_cast.mpr hk
    linarith
  have h := Real.one_sub_inv_le_log_of_pos (_root_.div_pos hk_pos hd_pos)
  have hinv : 1 - ((k : ℝ) / ((k : ℝ) - 1))⁻¹ = 1 / (k : ℝ) := by
    rw [inv_div]
    field_simp [hk_pos.ne']
    ring
  linarith

private theorem half_add_one_le_div_pred_pow_iterCount {n k : ℕ} (hk : 2 ≤ k) :
    (((n + 1 : ℕ) : ℝ) / 2) ≤ ((k : ℝ) / ((k : ℝ) - 1)) ^ josephusIterCount n k := by
  set p := josephusIterCount n k
  have hk1 : 1 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := _root_.Nat.ofNat_le_cast.mpr hk
    linarith
  have hge_real : (n : ℝ) * ((k : ℝ) - 1) ≤ (((josephusStep k)^[p] (k - 1) : ℕ) : ℝ) := by
    simpa [_root_.Nat.cast_mul, _root_.Nat.cast_sub hk1] using
      (_root_.Nat.cast_le (α := ℝ)).mpr (mul_pred_le_josephusStep_iter (n := n) hk)
  have hupper := josephusStep_iter_add_le_two_mul_geom hk p
  push_cast
  nlinarith

private theorem log_add_one_div_two_div_le_iterCount {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Real.log (((n + 1 : ℕ) : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤
      (josephusIterCount n k : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := _root_.Nat.one_le_cast.mpr hn
    push_cast
    linarith
  have hpow := half_add_one_le_div_pred_pow_iterCount (n := n) hk
  have hlog := Real.log_le_log (by linarith) hpow
  rw [Real.log_pow] at hlog
  exact (div_le_iff₀ (log_div_pred_pos hk)).mpr hlog

private theorem iterCount_pred_lt_log_div {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((josephusIterCount n k - 1 : ℕ) : ℝ) <
      Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
  set p := josephusIterCount n k
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := _root_.Nat.ofNat_le_cast.mpr hk
    linarith
  have hratio_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) - 1) := _root_.div_pos hk_pos hd_pos
  have hlt_real :
      (((josephusStep k)^[p - 1] (k - 1) : ℕ) : ℝ) < (n : ℝ) * ((k : ℝ) - 1) := by
    simpa [_root_.Nat.cast_mul, _root_.Nat.cast_sub hk1] using
      (_root_.Nat.cast_lt (α := ℝ)).mpr (josephusStep_iter_pred_lt_mul_pred hn hk)
  have hgeom := lt_of_le_of_lt (josephusStep_iter_ge_geom hk (p - 1)) hlt_real
  have hpow_lt : ((k : ℝ) / ((k : ℝ) - 1)) ^ (p - 1) < (n : ℝ) := by nlinarith
  have hlog_lt := Real.log_lt_log (pow_pos hratio_pos _) hpow_lt
  rw [Real.log_pow] at hlog_lt
  exact (lt_div_iff₀ (log_div_pred_pos hk)).mpr hlog_lt

private theorem log_div_le_mul_log {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ (k : ℝ) * Real.log n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (_root_.Nat.one_le_cast.mpr hn)
  have hdiv := div_le_div_of_nonneg_left hlog_nonneg (_root_.div_pos one_pos hk_pos)
    (one_div_le_log_div_pred hk)
  have hsimp : Real.log n / (1 / (k : ℝ)) = (k : ℝ) * Real.log n := by
    field_simp [hk_pos.ne']
  exact hdiv.trans_eq hsimp

/-- Lower logarithmic `Nat.ceil` bound on `PaperLib.Nat.josephusIterCount n k` for `1 ≤ n` and
`2 ≤ k`: `⌈log ((n + 1) / 2) / log (k / (k - 1))⌉₊ ≤ PaperLib.Nat.josephusIterCount n k`. -/
theorem ceil_log_add_one_div_two_le_josephusIterCount {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ⌈Real.log (((n + 1 : ℕ) : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉₊ ≤
      josephusIterCount n k :=
  _root_.Nat.ceil_le.mpr (log_add_one_div_two_div_le_iterCount hn hk)

/-- Lower logarithmic `Int.ceil` bound on `PaperLib.Nat.josephusIterCount n k` for `1 ≤ n` and
`2 ≤ k`: `⌈log ((n + 1) / 2) / log (k / (k - 1))⌉ ≤ (PaperLib.Nat.josephusIterCount n k : ℤ)`. -/
theorem intCeil_log_add_one_div_two_le_josephusIterCount {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ⌈Real.log (((n + 1 : ℕ) : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉ ≤
      (josephusIterCount n k : ℤ) :=
  Int.ceil_le.mpr (by exact_mod_cast log_add_one_div_two_div_le_iterCount hn hk)

/-- Upper logarithmic `Nat.ceil` bound on `PaperLib.Nat.josephusIterCount n k` for `1 ≤ n` and
`2 ≤ k`: `PaperLib.Nat.josephusIterCount n k ≤ ⌈log n / log (k / (k - 1))⌉₊`. -/
theorem josephusIterCount_le_ceil_log_div {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    josephusIterCount n k ≤ ⌈Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉₊ := by
  rcases eq_or_ne n 1 with rfl | hn_ne
  · simp
  · have hn2 : 2 ≤ n := by omega
    have hp1 : 1 ≤ josephusIterCount n k := one_le_josephusIterCount hn2 hk
    have hlt : ((josephusIterCount n k - 1 : ℕ) : ℝ) <
        (⌈Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉₊ : ℝ) :=
      lt_of_lt_of_le (iterCount_pred_lt_log_div hn2 hk) (_root_.Nat.le_ceil _)
    have hlt_nat :
        josephusIterCount n k - 1 < ⌈Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉₊ :=
      _root_.Nat.cast_lt.mp hlt
    omega

/-- Upper logarithmic `Int.ceil` bound on `PaperLib.Nat.josephusIterCount n k` for `1 ≤ n` and
`2 ≤ k`: `(PaperLib.Nat.josephusIterCount n k : ℤ) ≤ ⌈log n / log (k / (k - 1))⌉`. -/
theorem josephusIterCount_le_intCeil_log_div {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (josephusIterCount n k : ℤ) ≤ ⌈Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉ := by
  have hv_nonneg : 0 ≤ Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
    div_nonneg (Real.log_nonneg (_root_.Nat.one_le_cast.mpr hn)) (le_of_lt (log_div_pred_pos hk))
  rw [← Int.natCast_ceil_eq_ceil hv_nonneg]
  exact Int.ofNat_le.mpr (josephusIterCount_le_ceil_log_div hn hk)

/-- Linear-in-`k` `Nat.ceil` upper bound `⌈log n / log (k / (k - 1))⌉₊ ≤ ⌈k * log n⌉₊` for `1 ≤ n`
and `2 ≤ k`. -/
theorem ceil_log_div_le_ceil_mul_log {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ⌈Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉₊ ≤ ⌈(k : ℝ) * Real.log n⌉₊ :=
  _root_.Nat.ceil_mono (log_div_le_mul_log hn hk)

/-- Linear-in-`k` `Int.ceil` upper bound `⌈log n / log (k / (k - 1))⌉ ≤ ⌈k * log n⌉` for `1 ≤ n`
and `2 ≤ k`. -/
theorem intCeil_log_div_le_intCeil_mul_log {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ⌈Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌉ ≤ ⌈(k : ℝ) * Real.log n⌉ :=
  Int.ceil_mono (log_div_le_mul_log hn hk)

/-- Lower logarithmic `Nat.floor`-plus-one bound on `PaperLib.Nat.josephusIterCount n k` for `2 ≤ n`
and `2 ≤ k`: `⌊log (n / 2) / log (k / (k - 1))⌋₊ + 1 ≤ PaperLib.Nat.josephusIterCount n k`. -/
theorem floor_log_div_two_add_one_le_josephusIterCount {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ⌊Real.log ((n : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌋₊ + 1 ≤
      josephusIterCount n k := by
  have hn_half : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := _root_.Nat.ofNat_le_cast.mpr hn
    linarith
  have hlt_pow : (n : ℝ) / 2 < ((k : ℝ) / ((k : ℝ) - 1)) ^ josephusIterCount n k := by
    have hpow := half_add_one_le_div_pred_pow_iterCount (n := n) hk
    push_cast at hpow
    linarith
  have hlog_lt := Real.log_lt_log (by linarith) hlt_pow
  rw [Real.log_pow] at hlog_lt
  have hdiv_lt :
      Real.log ((n : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1)) <
        (josephusIterCount n k : ℝ) :=
    (div_lt_iff₀ (log_div_pred_pos hk)).mpr hlog_lt
  have hnonneg : 0 ≤ Real.log ((n : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
    div_nonneg (Real.log_nonneg hn_half) (le_of_lt (log_div_pred_pos hk))
  exact _root_.Nat.succ_le_of_lt ((_root_.Nat.floor_lt hnonneg).mpr hdiv_lt)

/-- Lower logarithmic `Int.floor`-plus-one bound on `PaperLib.Nat.josephusIterCount n k` for `2 ≤ n`
and `2 ≤ k`: `⌊log (n / 2) / log (k / (k - 1))⌋ + 1 ≤ (PaperLib.Nat.josephusIterCount n k : ℤ)`.
-/
theorem intFloor_log_div_two_add_one_le_josephusIterCount {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ⌊Real.log ((n : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌋ + 1 ≤
      (josephusIterCount n k : ℤ) := by
  have hn_half : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := _root_.Nat.ofNat_le_cast.mpr hn
    linarith
  have hnonneg : 0 ≤ Real.log ((n : ℝ) / 2) / Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
    div_nonneg (Real.log_nonneg hn_half) (le_of_lt (log_div_pred_pos hk))
  rw [← Int.natCast_floor_eq_floor hnonneg]
  exact_mod_cast floor_log_div_two_add_one_le_josephusIterCount hn hk

/-- Upper logarithmic `Nat.floor`-plus-one bound on `PaperLib.Nat.josephusIterCount n k` for `2 ≤ n`
and `2 ≤ k`: `PaperLib.Nat.josephusIterCount n k ≤ ⌊log n / log (k / (k - 1))⌋₊ + 1`. -/
theorem josephusIterCount_le_floor_log_div_add_one {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    josephusIterCount n k ≤ ⌊Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌋₊ + 1 := by
  have hp1 : 1 ≤ josephusIterCount n k := one_le_josephusIterCount hn hk
  have hpred_le :
      josephusIterCount n k - 1 ≤ ⌊Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌋₊ :=
    _root_.Nat.le_floor (le_of_lt (iterCount_pred_lt_log_div hn hk))
  omega

/-- Upper logarithmic `Int.floor`-plus-one bound on `PaperLib.Nat.josephusIterCount n k` for `2 ≤ n`
and `2 ≤ k`: `(PaperLib.Nat.josephusIterCount n k : ℤ) ≤ ⌊log n / log (k / (k - 1))⌋ + 1`. -/
theorem josephusIterCount_le_intFloor_log_div_add_one {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (josephusIterCount n k : ℤ) ≤ ⌊Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1))⌋ + 1 := by
  have hv_nonneg : 0 ≤ Real.log n / Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
    div_nonneg (Real.log_nonneg (_root_.Nat.one_le_cast.mpr (by omega)))
      (le_of_lt (log_div_pred_pos hk))
  rw [← Int.natCast_floor_eq_floor hv_nonneg]
  exact_mod_cast josephusIterCount_le_floor_log_div_add_one hn hk

end LogStoppingBounds

end PaperLib.Nat
