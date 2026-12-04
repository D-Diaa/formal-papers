module

public import PaperLib.Analysis.Sobolev.PeriodicBox.BackwardHeat

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Real Sobolev Algebra Units, Powers, and Entire Power Series (`s > d / 2`)

This module extends the supercritical periodic-box Sobolev algebra product (`s > d / 2`) to the
real-valued Hilbert subspace `realSubmodule L s`:

1. **Real unit and algebra product**: `unitReal` (`1`), `mulReal` (`u * v`), iterated positive
   powers `powRealSucc` (`u ^ (n + 1)`), Banach-algebra bounds, and evaluation identities
   `realEval_unitReal`, `realEval_mulReal`, `realEval_powRealSucc`.
2. **Entire real power series**: `IsEntireRealSeries c` (`∑' n, |c n| * r ^ n` summable),
   scalar sum `entireEval c x` with continuity `continuous_entireEval` and local Lipschitz bound
   `abs_entireEval_sub_le`, and the Sobolev power series `powerSeriesReal hs c u` coinciding in
   `L²` with `realComposeReal` via `inclusionReal_powerSeriesReal`.

## Main declarations

* `PeriodicBox.unitReal`, `PeriodicBox.norm_unitReal`, `PeriodicBox.realEval_unitReal`.
* `PeriodicBox.mulReal`, `PeriodicBox.norm_mulReal_le`, `PeriodicBox.mulReal_comm`,
  `PeriodicBox.mulReal_assoc`, `PeriodicBox.realEval_mulReal`.
* `PeriodicBox.powRealSucc`, `PeriodicBox.norm_powRealSucc_le`,
  `PeriodicBox.norm_powRealSucc_sub_le`, `PeriodicBox.realEval_powRealSucc`.
* `PeriodicBox.IsEntireRealSeries`, `PeriodicBox.entireEval`, `PeriodicBox.summable_entireEval`,
  `PeriodicBox.continuous_entireEval`, `PeriodicBox.abs_entireEval_sub_le`,
  `PeriodicBox.powerSeriesReal`, `PeriodicBox.inclusionReal_powerSeriesReal`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

section PrivateHelpers

variable {d : ℕ}

private lemma nat_succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    calc
      ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
      _ ≤ (2 : ℝ) ^ n + (2 : ℝ) ^ n := add_le_add ih h2
      _ = (2 : ℝ) ^ (n + 1) := by ring

end PrivateHelpers

/-! ### 1. Real Sobolev Algebra Unit and Powers (`s > d / 2`) -/

section RealAlgebra

variable {d : ℕ}

/-- Summability of the modal convolution product `m ↦ ‖u.coeff m‖ * ‖v.coeff (k - m)‖` when
`s > d / 2`. -/
theorem summable_norm_coeff_mul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    Summable fun m ↦ ‖u.coeff m‖ * ‖v.coeff (k - m)‖ := by
  have hbd (m : Fin d → ℤ) : ‖v.coeff (k - m)‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖v‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le v (k - m))
    rw [normWeight_def]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_sobolevWeight L (nonneg_of_div_two_lt hs) _)
  exact ((summable_norm_coeff hs u).mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖v‖)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ mul_le_mul_of_nonneg_left (hbd m) (norm_nonneg _)

/-- Constant multiplicative unit `1` in `realSubmodule L s`. -/
def unitReal (L : Fin d → ℝ) (s : ℝ) : realSubmodule L s :=
  ⟨single L s 0 1, by
    rw [mem_realSubmodule]; ext k
    simp only [conj_coeff, single_coeff, neg_eq_zero]
    split_ifs <;> simp⟩

theorem unitReal_def (L : Fin d → ℝ) (s : ℝ) :
    (unitReal L s : PeriodicBoxSobolev L s) = single L s 0 1 := by rfl

@[simp] theorem coe_unitReal (L : Fin d → ℝ) (s : ℝ) :
    ((unitReal L s : realSubmodule L s) : PeriodicBoxSobolev L s) = single L s 0 1 := by rfl

/-- Fourier coefficients of `unitReal`. -/
theorem unitReal_coeff (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    (unitReal L s).1.coeff k = if k = 0 then 1 else 0 := by
  simp [coe_unitReal, single_coeff]

/-- Exact Sobolev norm `‖unitReal L s‖ = √(boxVol L)`. -/
theorem norm_unitReal (L : Fin d → ℝ) (s : ℝ) :
    ‖unitReal L s‖ = Real.sqrt (boxVol L) := by
  change ‖single L s 0 1‖ = _
  rw [norm_single, norm_one, mul_one, normWeight_def, sobolevWeight_zero_right, mul_one]

/-- Pointwise evaluation `realEval a b (unitReal _ s) x = 1`. -/
theorem realEval_unitReal (a b : Fin d → ℝ) (s : ℝ) (x : Fin d → ℝ) :
    realEval a b (unitReal (fun j ↦ b j - a j) s) x = 1 := by
  simp [realEval_def]

/-- Real Banach-algebra multiplication on `realSubmodule L s` for `s > d / 2`. -/
def mulReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : realSubmodule L s) : realSubmodule L s :=
  ⟨mul hs u.1 v.1, by
    rw [mem_realSubmodule, conj_mul, mem_realSubmodule.1 u.2, mem_realSubmodule.1 v.2]⟩

theorem mulReal_def {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v : realSubmodule L s) :
    (mulReal hs u v : PeriodicBoxSobolev L s) = mul hs u.1 v.1 := by rfl

@[simp] theorem coe_mulReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : realSubmodule L s) :
    ((mulReal hs u v : realSubmodule L s) : PeriodicBoxSobolev L s) = mul hs u.1 v.1 := by rfl

/-- Banach-algebra norm inequality `‖mulReal hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖`. -/
theorem norm_mulReal_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : realSubmodule L s) :
    ‖mulReal hs u v‖ ≤ algConst L s * ‖u‖ * ‖v‖ :=
  norm_mul_le hs u.1 v.1

/-- Commutativity of `mulReal`. -/
theorem mulReal_comm {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v : realSubmodule L s) :
    mulReal hs u v = mulReal hs v u := Subtype.ext (mul_comm hs u.1 v.1)

/-- Associativity of `mulReal`. -/
theorem mulReal_assoc {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v w : realSubmodule L s) :
    mulReal hs (mulReal hs u v) w = mulReal hs u (mulReal hs v w) :=
  Subtype.ext (mul_assoc hs u.1 v.1 w.1)

/-- Right distributivity of `mulReal` over addition. -/
theorem add_mulReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v w : realSubmodule L s) :
    mulReal hs (u + v) w = mulReal hs u w + mulReal hs v w := Subtype.ext (add_mul hs u.1 v.1 w.1)

/-- Left distributivity of `mulReal` over addition. -/
theorem mulReal_add {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v w : realSubmodule L s) :
    mulReal hs u (v + w) = mulReal hs u v + mulReal hs u w := Subtype.ext (mul_add hs u.1 v.1 w.1)

/-- Right distributivity of `mulReal` over subtraction. -/
theorem sub_mulReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v w : realSubmodule L s) :
    mulReal hs (u - v) w = mulReal hs u w - mulReal hs v w := Subtype.ext (sub_mul hs u.1 v.1 w.1)

/-- Left distributivity of `mulReal` over subtraction. -/
theorem mulReal_sub {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u v w : realSubmodule L s) :
    mulReal hs u (v - w) = mulReal hs u v - mulReal hs u w := Subtype.ext (mul_sub hs u.1 v.1 w.1)

/-- Compatibility of `mulReal` with real scalar multiplication on the left. -/
theorem smul_mulReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (r : ℝ)
    (u v : realSubmodule L s) : mulReal hs (r • u) v = r • mulReal hs u v := by
  apply Subtype.ext
  change mul hs ((r • u : realSubmodule L s) : PeriodicBoxSobolev L s) v.1 =
    r • mul hs u.1 v.1
  rw [SetLike.val_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_mul]

/-- Compatibility of `mulReal` with real scalar multiplication on the right. -/
theorem mulReal_smul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (r : ℝ)
    (u v : realSubmodule L s) : mulReal hs u (r • v) = r • mulReal hs u v := by
  apply Subtype.ext
  change mul hs u.1 ((r • v : realSubmodule L s) : PeriodicBoxSobolev L s) =
    r • mul hs u.1 v.1
  rw [SetLike.val_smul, ← Complex.coe_smul, ← Complex.coe_smul, mul_smul]

@[simp] theorem unitReal_mulReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule L s) : mulReal hs (unitReal L s) u = u := by
  apply Subtype.ext; ext k
  rw [coe_mulReal, mul_coeff, tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  · intro m hm; simp [hm]

@[simp] theorem mulReal_unitReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule L s) : mulReal hs u (unitReal L s) = u := by
  rw [mulReal_comm, unitReal_mulReal]

/-- Multiplicativity of `realEval` under `mulReal` for `s > d / 2`. -/
theorem realEval_mulReal (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : realSubmodule (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    realEval a b (mulReal hs u v) x = realEval a b u x * realEval a b v x := by
  have he : eval a b ((mulReal hs u v : realSubmodule _ s) : PeriodicBoxSobolev _ s) x =
      eval a b u.1 x * eval a b v.1 x := by
    simpa only [coe_mulReal] using eval_mul a b hs u.1 v.1 x
  rw [eval_coe_realSubmodule a b (mulReal hs u v) x, eval_coe_realSubmodule a b u x,
    eval_coe_realSubmodule a b v x, ← Complex.ofReal_mul] at he
  exact Complex.ofReal_injective he

/-- Iterated positive power `u ^ (n + 1)` in `realSubmodule L s` (`s > d / 2`). -/
def powRealSucc {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : realSubmodule L s) :
    ℕ → realSubmodule L s
  | 0 => u
  | n + 1 => mulReal hs u (powRealSucc hs u n)

@[simp] theorem powRealSucc_zero {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule L s) : powRealSucc hs u 0 = u := by rfl

@[simp] theorem powRealSucc_succ {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule L s) (n : ℕ) :
    powRealSucc hs u (n + 1) = mulReal hs u (powRealSucc hs u n) := by rfl

/-- Norm growth bound `‖powRealSucc hs u n‖ ≤ (algConst L s * ‖u‖) ^ n * ‖u‖`. -/
theorem norm_powRealSucc_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule L s) (n : ℕ) :
    ‖powRealSucc hs u n‖ ≤ (algConst L s * ‖u‖) ^ n * ‖u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖mulReal hs u (powRealSucc hs u n)‖ ≤ algConst L s * ‖u‖ * ‖powRealSucc hs u n‖ :=
        norm_mulReal_le hs u _
      _ ≤ algConst L s * ‖u‖ * ((algConst L s * ‖u‖) ^ n * ‖u‖) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg (algConst_nonneg L s) (norm_nonneg u))
      _ = (algConst L s * ‖u‖) ^ (n + 1) * ‖u‖ := by ring

/-- Local Lipschitz bound for `powRealSucc hs · n` in `realSubmodule L s`. -/
theorem norm_powRealSucc_sub_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : realSubmodule L s) (n : ℕ) :
    ‖powRealSucc hs u n - powRealSucc hs v n‖ ≤
      ((n : ℝ) + 1) * (algConst L s * max ‖u‖ ‖v‖) ^ n * ‖u - v‖ := by
  let M : ℝ := max ‖u‖ ‖v‖
  have hC : 0 ≤ algConst L s := algConst_nonneg L s
  have huM : ‖u‖ ≤ M := le_max_left _ _
  have hvM : ‖v‖ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (norm_nonneg u).trans huM
  induction n with
  | zero => simp [powRealSucc]
  | succ n ih =>
    have hsplit : powRealSucc hs u (n + 1) - powRealSucc hs v (n + 1) =
        mulReal hs (u - v) (powRealSucc hs u n) +
          mulReal hs v (powRealSucc hs u n - powRealSucc hs v n) := by
      rw [powRealSucc_succ, powRealSucc_succ, sub_mulReal, mulReal_sub]; abel
    have h1 : ‖mulReal hs (u - v) (powRealSucc hs u n)‖ ≤
        (algConst L s * M) ^ (n + 1) * ‖u - v‖ := by
      calc
        ‖mulReal hs (u - v) (powRealSucc hs u n)‖
          ≤ algConst L s * ‖u - v‖ * ‖powRealSucc hs u n‖ := norm_mulReal_le hs _ _
        _ ≤ algConst L s * ‖u - v‖ * ((algConst L s * M) ^ n * M) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (norm_nonneg _))
            exact (norm_powRealSucc_le hs u n).trans (mul_le_mul (pow_le_pow_left₀
              (mul_nonneg hC (norm_nonneg u)) (mul_le_mul_of_nonneg_left huM hC) n)
              huM (norm_nonneg u) (by positivity))
        _ = (algConst L s * M) ^ (n + 1) * ‖u - v‖ := by ring
    have h2 : ‖mulReal hs v (powRealSucc hs u n - powRealSucc hs v n)‖ ≤
        ((n : ℝ) + 1) * (algConst L s * M) ^ (n + 1) * ‖u - v‖ := by
      calc
        ‖mulReal hs v (powRealSucc hs u n - powRealSucc hs v n)‖
          ≤ algConst L s * ‖v‖ * ‖powRealSucc hs u n - powRealSucc hs v n‖ :=
            norm_mulReal_le hs _ _
        _ ≤ algConst L s * M * (((n : ℝ) + 1) * (algConst L s * M) ^ n * ‖u - v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hvM hC) ih (norm_nonneg _) (by positivity)
        _ = ((n : ℝ) + 1) * (algConst L s * M) ^ (n + 1) * ‖u - v‖ := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

/-- Pointwise evaluation `realEval a b (powRealSucc hs u n) x = (realEval a b u x) ^ (n + 1)`. -/
theorem realEval_powRealSucc (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule (fun j ↦ b j - a j) s) (n : ℕ) (x : Fin d → ℝ) :
    realEval a b (powRealSucc hs u n) x = realEval a b u x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powRealSucc_succ, realEval_mulReal, ih]
    ring

end RealAlgebra

/-! ### 2. Entire Real Power Series and Sobolev Evaluation -/

section EntireSeries

variable {d : ℕ}

/-- Majorizing entire real power series condition: `∑' n, |c n| * r ^ n` converges for every
radius `r ≥ 0`. -/
def IsEntireRealSeries (c : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Summable fun n ↦ |c n| * r ^ n

theorem isEntireRealSeries_def (c : ℕ → ℝ) :
    IsEntireRealSeries c = ∀ r : ℝ, 0 ≤ r → Summable fun n ↦ |c n| * r ^ n := by rfl

@[simp, grind =]
theorem isEntireRealSeries_iff {c : ℕ → ℝ} :
    IsEntireRealSeries c ↔ ∀ r : ℝ, 0 ≤ r → Summable fun n ↦ |c n| * r ^ n := Iff.rfl

/-- Real power series evaluation `x ↦ ∑' n, c n * x ^ n`. -/
def entireEval (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, c n * x ^ n

theorem entireEval_def (c : ℕ → ℝ) (x : ℝ) : entireEval c x = ∑' n, c n * x ^ n := by rfl

/-- Summability of `n ↦ c n * x ^ n` at every `x : ℝ` for an entire series. -/
theorem summable_entireEval {c : ℕ → ℝ} (hc : IsEntireRealSeries c) (x : ℝ) :
    Summable fun n ↦ c n * x ^ n :=
  (hc |x| (abs_nonneg x)).of_norm_bounded fun n ↦ by simp

/-- Continuity of `entireEval c` on `ℝ` whenever `IsEntireRealSeries c`. -/
theorem continuous_entireEval (c : ℕ → ℝ) (hc : IsEntireRealSeries c) :
    Continuous (entireEval c) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := |x₀| + 1
  have hcont_on : ContinuousOn (entireEval c) (Icc (-R) R) := by
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      (hc R (by positivity)) fun n x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 hx) n)
      (abs_nonneg _)
  have hx₀_mem : x₀ ∈ Ioo (-R) R := abs_lt.1 (lt_add_one _)
  exact (hcont_on.continuousWithinAt (Ioo_subset_Icc_self hx₀_mem)).continuousAt
    (Icc_mem_nhds hx₀_mem.1 hx₀_mem.2)

/-- Summability of the termwise derivative majorant `((n : ℝ) + 1) * |c (n + 1)| * R ^ n` for an
entire real series and `R ≥ 0`. -/
theorem summable_succ_mul_abs_mul_pow {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {R : ℝ}
    (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |c (n + 1)| * R ^ n := by
  have hsum : Summable fun n : ℕ ↦ |c (n + 1)| * (2 * (R + 1)) ^ (n + 1) :=
    (hc (2 * (R + 1)) (by positivity)).comp_injective Nat.succ_injective
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hpow : ((n : ℝ) + 1) * R ^ n ≤ (2 * (R + 1)) ^ (n + 1) := by
    have h1 : R ^ n ≤ (R + 1) ^ n := pow_le_pow_left₀ hR (le_add_of_nonneg_right zero_le_one) n
    have h2 : (2 * (R + 1)) ^ n ≤ (2 * (R + 1)) ^ (n + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    calc
      ((n : ℝ) + 1) * R ^ n ≤ (2 : ℝ) ^ n * (R + 1) ^ n :=
        mul_le_mul (nat_succ_le_two_pow n) h1 (pow_nonneg hR n) (by positivity)
      _ = (2 * (R + 1)) ^ n := by rw [mul_pow]
      _ ≤ (2 * (R + 1)) ^ (n + 1) := h2
  calc
    ((n : ℝ) + 1) * |c (n + 1)| * R ^ n = |c (n + 1)| * (((n : ℝ) + 1) * R ^ n) := by ring
    _ ≤ |c (n + 1)| * (2 * (R + 1)) ^ (n + 1) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

/-- Local Lipschitz bound for `entireEval c` on `[-R, R]`. -/
theorem abs_entireEval_sub_le {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {R : ℝ} (hR : 0 ≤ R)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |entireEval c x - entireEval c y| ≤
      (∑' n : ℕ, ((n : ℝ) + 1) * |c (n + 1)| * R ^ n) * |x - y| := by
  have hsx := summable_entireEval hc x
  have hsy := summable_entireEval hc y
  have hsx' : Summable fun n ↦ c (n + 1) * x ^ (n + 1) := hsx.comp_injective Nat.succ_injective
  have hsy' : Summable fun n ↦ c (n + 1) * y ^ (n + 1) := hsy.comp_injective Nat.succ_injective
  rw [entireEval_def, entireEval_def, hsx.tsum_eq_zero_add, hsy.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_add_left_eq_sub]
  rw [← hsx'.tsum_sub hsy']
  have hterm_le (n : ℕ) :
      ‖c (n + 1) * x ^ (n + 1) - c (n + 1) * y ^ (n + 1)‖ ≤
        ((n : ℝ) + 1) * |c (n + 1)| * R ^ n * |x - y| := by
    rw [Real.norm_eq_abs, ← _root_.mul_sub, abs_mul]
    have hpow : |x ^ (n + 1) - y ^ (n + 1)| ≤ ((n : ℝ) + 1) * R ^ n * |x - y| := by
      refine (abs_pow_sub_pow_le x y (n + 1)).trans ?_
      have hmax : max |x| |y| ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (by positivity) (max_le hx hy) n
      rw [Nat.add_sub_cancel]
      calc
        |x - y| * ↑(n + 1) * max |x| |y| ^ n ≤ |x - y| * ↑(n + 1) * R ^ n := by gcongr
        _ = ((n : ℝ) + 1) * R ^ n * |x - y| := by push_cast; ring
    exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_eq (by ring)
  have hsum_term : Summable fun n : ℕ ↦ ‖c (n + 1) * x ^ (n + 1) - c (n + 1) * y ^ (n + 1)‖ :=
    ((summable_succ_mul_abs_mul_pow hc hR).mul_right |x - y|).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_le
  refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
  rw [← tsum_mul_right]
  exact Summable.tsum_le_tsum hterm_le hsum_term
    ((summable_succ_mul_abs_mul_pow hc hR).mul_right |x - y|)

private lemma summable_powerSeriesReal_terms {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : IsEntireRealSeries c) (u : realSubmodule L s) :
    Summable fun n ↦ c (n + 1) • powRealSucc hs u n := by
  let r : ℝ := max (algConst L s * ‖u‖) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hbd : Summable fun n ↦ |c (n + 1)| * r ^ (n + 1) * ‖u‖ :=
    ((hc r (by positivity)).comp_injective Nat.succ_injective).mul_right ‖u‖
  refine Summable.of_norm_bounded hbd fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_powRealSucc_le hs u n) (abs_nonneg _)).trans ?_
  have hrn : (algConst L s * ‖u‖) ^ n ≤ r ^ (n + 1) :=
    (pow_le_pow_left₀ (mul_nonneg (algConst_nonneg L s) (norm_nonneg u))
      (le_max_left _ _) n).trans
      (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hr1)
  calc
    |c (n + 1)| * ((algConst L s * ‖u‖) ^ n * ‖u‖) ≤ |c (n + 1)| * (r ^ (n + 1) * ‖u‖) := by gcongr
    _ = |c (n + 1)| * r ^ (n + 1) * ‖u‖ := by ring

/-- Entire power series evaluated in `realSubmodule L s` (`s > d / 2`). -/
def powerSeriesReal {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (c : ℕ → ℝ)
    (u : realSubmodule L s) : realSubmodule L s :=
  c 0 • unitReal L s + ∑' n, c (n + 1) • powRealSucc hs u n

theorem powerSeriesReal_def {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (c : ℕ → ℝ)
    (u : realSubmodule L s) :
    powerSeriesReal hs c u = c 0 • unitReal L s + ∑' n, c (n + 1) • powRealSucc hs u n := by rfl

private noncomputable def realEvalCLM (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (x : Fin d → ℝ) : realSubmodule (fun j ↦ b j - a j) s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ realEval a b u x
      map_add' := fun u v ↦ by
        simp only [realEval_def, Submodule.coe_add, eval_add a b hs, Complex.add_re]
      map_smul' := fun r u ↦ by
        simp only [realEval_def, SetLike.val_smul, ← Complex.coe_smul, eval_smul,
          Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
    (embeddingConst (fun j ↦ b j - a j) s)
    (fun u ↦ (Real.norm_eq_abs _).trans_le (abs_realEval_le a b hs u x))

/-- Identification of `powerSeriesReal` in `L²` (`realSubmodule _ 0`) with
`realComposeReal (entireEval c)`. -/
theorem inclusionReal_powerSeriesReal (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (c : ℕ → ℝ) (hc : IsEntireRealSeries c)
    (u : realSubmodule (fun j ↦ b j - a j) s) :
    inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (powerSeriesReal hs c u) =
      realComposeReal a b hab hs (entireEval c) (continuous_entireEval c hc) u := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  have heval (x : Fin d → ℝ) :
      realEval a b (powerSeriesReal hs c u) x = entireEval c (realEval a b u x) := by
    let Φ := realEvalCLM a b hs x
    have hsum := summable_powerSeriesReal_terms hs hc u
    change Φ (c 0 • unitReal L s + ∑' n, c (n + 1) • powRealSucc hs u n) = _
    rw [map_add, map_smul, Φ.map_tsum hsum]
    have h0 : Φ (unitReal L s) = 1 := realEval_unitReal a b s x
    have hn (n : ℕ) : Φ (c (n + 1) • powRealSucc hs u n) =
        c (n + 1) * realEval a b u x ^ (n + 1) := by
      rw [map_smul, smul_eq_mul]
      exact congrArg (c (n + 1) * ·) (realEval_powRealSucc a b hs u n x)
    rw [h0, smul_eq_mul, mul_one]
    simp_rw [hn]
    rw [entireEval_def, (summable_entireEval hc (realEval a b u x)).tsum_eq_zero_add,
      pow_zero, mul_one]
  apply Subtype.ext; apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_inclusion_ae_eq_eval a b hab hs (powerSeriesReal hs c u).1,
    toL2_realCompose_ae_eq a b hab hs (entireEval c) (continuous_entireEval c hc) u.1]
    with x hx1 hx2
  rw [coe_inclusionReal, coe_realComposeReal, hx1, hx2, eval_coe_realSubmodule a b,
    eval_coe_realSubmodule a b, Complex.ofReal_re, heval x]

end EntireSeries

end PeriodicBox
