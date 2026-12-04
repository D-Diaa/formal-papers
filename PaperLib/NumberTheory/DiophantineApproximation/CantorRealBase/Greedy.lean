module

public import PaperLib.NumberTheory.DiophantineApproximation.CantorRealBase.Basic
public import Mathlib.Order.PiLex

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Greedy Expansions in Cantor Real Bases

This module develops the greedy algorithm on `[0, 1)` for a `PaperLib.CantorRealBase`, proving all
fundamental properties of greedy expansions (Charlier–Cisternino 2021):
- recursive remainders `greedyRem` and digits `greedyDigit` / `greedyExp`;
- partial-sum representation and convergence `val_greedyExp`;
- equivalence with the greedy maximal-digit characterization;
- shift equivariance `shift_greedyExp`;
- tail-bound characterization `eq_greedyExp_iff`;
- lexicographic maximality among all `β`-representations of `x`;
- strict lexicographic monotonicity on `[0, 1)`.

## Main definitions

* `PaperLib.CantorRealBase.greedyStep`: auxiliary greedy remainder sequence before extracting
  digit `n`.
* `PaperLib.CantorRealBase.greedyRem`: greedy remainder `r_{β, n}(x) ∈ [0, 1)`.
* `PaperLib.CantorRealBase.greedyDigit`: greedy digit `ε_{β, n}(x) = ⌊β_n r_{β, n-1}(x)⌋`.
* `PaperLib.CantorRealBase.greedyExp`: greedy `β`-expansion `d_β(x) : ℕ → ℕ`.

## Main results

* `PaperLib.CantorRealBase.greedyExp_inDigitBox`, `PaperLib.CantorRealBase.val_greedyExp`,
  `PaperLib.CantorRealBase.greedyDigit_isGreatest`, `PaperLib.CantorRealBase.shift_greedyExp`,
  `PaperLib.CantorRealBase.eq_greedyExp_iff`,
  `PaperLib.CantorRealBase.lexLe_greedyExp_of_val_eq`,
  `PaperLib.CantorRealBase.greedyExp_lexLt_iff`, `PaperLib.CantorRealBase.greedyExp_injOn`.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* É. Charlier and C. Cisternino, *Expansions in Cantor real bases*, Monatsh. Math. **195** (2021),
  585–610, `doi:10.1007/s00605-021-01598-6`.
-/

public section

open Filter Finset Topology

namespace PaperLib.CantorRealBase

section GreedyDef

variable (β : CantorRealBase)

/-- Auxiliary step function for the greedy algorithm: `greedyStep β x n` is the remainder before
extracting digit `n`, so `greedyStep β x 0 = x` and
`greedyStep β x (n + 1) = β_n * greedyStep β x n - ⌊β_n * greedyStep β x n⌋₊`. -/
noncomputable def greedyStep (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => β.base n * greedyStep x n - (⌊β.base n * greedyStep x n⌋₊ : ℝ)

/-- Definitional unfolding of `greedyStep` at `0`. -/
@[simp, grind =]
theorem greedyStep_zero (x : ℝ) : β.greedyStep x 0 = x := by rfl

/-- Definitional unfolding of `greedyStep` at `n + 1`. -/
@[simp, grind =]
theorem greedyStep_succ (x : ℝ) (n : ℕ) :
    β.greedyStep x (n + 1) =
      β.base n * β.greedyStep x n - (⌊β.base n * β.greedyStep x n⌋₊ : ℝ) := by rfl

/-- The `n`-th greedy remainder `r_{β, n}(x) = greedyStep β x (n + 1)`. -/
noncomputable def greedyRem (x : ℝ) (n : ℕ) : ℝ := β.greedyStep x (n + 1)

/-- Definitional unfolding of `greedyRem`. -/
theorem greedyRem_def (x : ℝ) (n : ℕ) : β.greedyRem x n = β.greedyStep x (n + 1) := by rfl

/-- The `n`-th greedy digit `ε_{β, n}(x) = ⌊β_n * r_{β, n-1}(x)⌋₊` (with `r_{β, -1}(x) = x`). -/
noncomputable def greedyDigit (x : ℝ) (n : ℕ) : ℕ := ⌊β.base n * β.greedyStep x n⌋₊

/-- Definitional unfolding of `greedyDigit`. -/
theorem greedyDigit_def (x : ℝ) (n : ℕ) :
    β.greedyDigit x n = ⌊β.base n * β.greedyStep x n⌋₊ := by rfl

/-- The greedy `β`-expansion `d_β(x) = (ε_{β, n}(x))_{n ∈ ℕ}`. -/
noncomputable def greedyExp (x : ℝ) : ℕ → ℕ := β.greedyDigit x

/-- Definitional unfolding of `greedyExp`. -/
theorem greedyExp_def (x : ℝ) : β.greedyExp x = β.greedyDigit x := by rfl

@[simp, grind =]
theorem greedyExp_apply (x : ℝ) (n : ℕ) : β.greedyExp x n = β.greedyDigit x n := by rfl

@[simp]
theorem greedyDigit_zero (x : ℝ) : β.greedyDigit x 0 = ⌊β.base 0 * x⌋₊ := by rfl

@[simp]
theorem greedyRem_zero (x : ℝ) :
    β.greedyRem x 0 = β.base 0 * x - (β.greedyDigit x 0 : ℝ) := by rfl

@[simp]
theorem greedyDigit_succ (x : ℝ) (n : ℕ) :
    β.greedyDigit x (n + 1) = ⌊β.base (n + 1) * β.greedyRem x n⌋₊ := by rfl

@[simp]
theorem greedyRem_succ (x : ℝ) (n : ℕ) :
    β.greedyRem x (n + 1) = β.base (n + 1) * β.greedyRem x n - (β.greedyDigit x (n + 1) : ℝ) := by
  rfl

/-- Step identity: `β_n * greedyStep β x n = ε_{β, n}(x) + r_{β, n}(x)`. -/
theorem base_mul_greedyStep_eq (x : ℝ) (n : ℕ) :
    β.base n * β.greedyStep x n = (β.greedyDigit x n : ℝ) + β.greedyRem x n := by
  rw [greedyRem_def, greedyStep_succ, greedyDigit_def]
  ring

/-- For `x ∈ [0, 1)`, every `greedyStep β x n` lies in `[0, 1)`. -/
theorem greedyStep_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ β.greedyStep x n ∧ β.greedyStep x n < 1 := by
  induction n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n ih =>
    rw [greedyStep_succ]
    have hnn : 0 ≤ β.base n * β.greedyStep x n := mul_nonneg (β.base_pos n).le ih.1
    exact ⟨sub_nonneg.mpr (Nat.floor_le hnn), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

/-- For `x ∈ [0, 1)`, every greedy remainder `r_{β, n}(x)` lies in `[0, 1)`. -/
theorem greedyRem_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ β.greedyRem x n ∧ β.greedyRem x n < 1 :=
  β.greedyStep_mem_Ico hx0 hx1 (n + 1)

/-- For `x ∈ [0, 1)`, the greedy digit `ε_{β, n}(x)` belongs to `[0, ⌈β_n⌉ - 1]`. -/
theorem greedyDigit_le_digitBound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    β.greedyDigit x n ≤ β.digitBound n := by
  have hstep := β.greedyStep_mem_Ico hx0 hx1 n
  have hlt : β.base n * β.greedyStep x n < β.base n :=
    mul_lt_of_lt_one_right (β.base_pos n) hstep.2
  have hceil : β.base n ≤ (⌈β.base n⌉₊ : ℝ) := Nat.le_ceil (β.base n)
  have hfl : β.greedyDigit x n < ⌈β.base n⌉₊ := by
    rw [greedyDigit_def]
    exact (Nat.floor_lt (mul_nonneg (β.base_pos n).le hstep.1)).mpr (hlt.trans_le hceil)
  rw [digitBound_def]
  omega

/-- For `x ∈ [0, 1)`, the greedy expansion `d_β(x)` lies in the canonical digit box. -/
theorem greedyExp_inDigitBox {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    β.inDigitBox (β.greedyExp x) :=
  inDigitBox_iff.mpr fun n ↦ β.greedyDigit_le_digitBound hx0 hx1 n

/-- Partial-sum identity for the greedy algorithm:
`x = ∑_{n < N} ε_{β, n}(x) / P_β(n+1) + greedyStep β x N / P_β(N)`. -/
theorem greedy_partialSum_add_step (x : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, β.valTerm (β.greedyExp x) n) +
      β.greedyStep x N / β.partialProd N = x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, valTerm_def, greedyExp_apply, add_assoc]
    have hcomb : (β.greedyDigit x N : ℝ) / β.partialProd (N + 1) +
        β.greedyStep x (N + 1) / β.partialProd (N + 1) =
        β.greedyStep x N / β.partialProd N := by
      rw [← add_div, ← greedyRem_def, ← β.base_mul_greedyStep_eq x N, partialProd_succ]
      have h1 : β.partialProd N ≠ 0 := (β.partialProd_pos N).ne'
      have h2 : β.base N ≠ 0 := (β.base_pos N).ne'
      field_simp
    rw [hcomb, ih]

/-- For `x ∈ [0, 1)`, the greedy valuation series converges to `x`. -/
theorem hasSum_greedyExp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (β.valTerm (β.greedyExp x)) x := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (β.valTerm_nonneg _)]
  have hsub : ∀ N, ∑ n ∈ Finset.range N, β.valTerm (β.greedyExp x) n =
      x - β.greedyStep x N / β.partialProd N := fun N ↦ by
    linarith [β.greedy_partialSum_add_step x N]
  simp_rw [hsub]
  have hrem_zero : Tendsto (fun N ↦ β.greedyStep x N / β.partialProd N) atTop (nhds 0) := by
    refine squeeze_zero (fun N ↦ div_nonneg (β.greedyStep_mem_Ico hx0 hx1 N).1
      (β.partialProd_pos N).le) (fun N ↦ ?_) β.tendsto_inv_partialProd
    rw [div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right (β.greedyStep_mem_Ico hx0 hx1 N).2.le
      (inv_nonneg.mpr (β.partialProd_pos N).le)
  simpa using tendsto_const_nhds.sub hrem_zero

/-- For `x ∈ [0, 1)`, `d_β(x)` is `β`-summable. -/
theorem isValSummable_greedyExp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    β.IsValSummable (β.greedyExp x) :=
  isValSummable_iff.mpr (β.hasSum_greedyExp hx0 hx1).summable

/-- For `x ∈ [0, 1)`, `val_β(d_β(x)) = x`. -/
theorem val_greedyExp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    β.val (β.greedyExp x) = x := by
  rw [val_def]
  exact (β.hasSum_greedyExp hx0 hx1).tsum_eq

/-- Equivalence with the greedy maximal-digit definition: `ε_{β, N}(x)` is the greatest integer `d`
such that `∑_{n < N} ε_n / P_β(n+1) + d / P_β(N+1) ≤ x`. -/
theorem greedyDigit_isGreatest {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    IsGreatest
      {d : ℕ | (∑ n ∈ Finset.range N, β.valTerm (β.greedyExp x) n) +
        (d : ℝ) / β.partialProd (N + 1) ≤ x}
      (β.greedyDigit x N) := by
  have hrem := β.greedyRem_mem_Ico hx0 hx1 N
  have hpN := β.partialProd_pos N
  have hpN1 := β.partialProd_pos (N + 1)
  have hsum := β.greedy_partialSum_add_step x N
  have hsum1 := β.greedy_partialSum_add_step x (N + 1)
  constructor
  · change (∑ n ∈ Finset.range N, β.valTerm (β.greedyExp x) n) +
        (β.greedyDigit x N : ℝ) / β.partialProd (N + 1) ≤ x
    rw [Finset.sum_range_succ, valTerm_def, greedyExp_apply] at hsum1
    have hnn : 0 ≤ β.greedyStep x (N + 1) / β.partialProd (N + 1) :=
      div_nonneg hrem.1 hpN1.le
    linarith
  · intro d hd
    change (∑ n ∈ Finset.range N, β.valTerm (β.greedyExp x) n) +
      (d : ℝ) / β.partialProd (N + 1) ≤ x at hd
    have hle : (d : ℝ) / β.partialProd (N + 1) ≤ β.greedyStep x N / β.partialProd N := by
      linarith
    have hmul : (d : ℝ) ≤ β.base N * β.greedyStep x N := by
      have h1 := (div_le_div_iff₀ hpN1 hpN).mp hle
      rw [partialProd_succ] at h1
      have h2 : (d : ℝ) * β.partialProd N ≤ (β.base N * β.greedyStep x N) * β.partialProd N := by
        linarith
      exact le_of_mul_le_mul_right h2 hpN
    rw [greedyDigit_def]
    exact Nat.le_floor hmul

/-- Shifting `greedyStep` by `k` steps gives `greedyStep` of the shifted base at
`greedyStep β x k`. -/
theorem greedyStep_shift (x : ℝ) (k n : ℕ) :
    (β.shift k).greedyStep (β.greedyStep x k) n = β.greedyStep x (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [greedyStep_succ, ← Nat.add_assoc, greedyStep_succ, ih, shift_base]

/-- Shifting the greedy expansion: `σ^n(d_β(x)) = d_{β^{(n)}}(greedyStep β x n)`. -/
theorem shift_greedyExp (x : ℝ) (n : ℕ) :
    SymbolicDynamics.FullShift.shift n (β.greedyExp x) =
      (β.shift n).greedyExp (β.greedyStep x n) := by
  ext k
  simp only [SymbolicDynamics.FullShift.shift_apply, greedyExp_apply, greedyDigit_def,
    shift_base, greedyStep_shift]

/-- Explicit `n + 1` form of `shift_greedyExp`:
`σ^{n+1}(d_β(x)) = d_{β^{(n+1)}}(r_{β, n}(x))`. -/
theorem shift_succ_greedyExp (x : ℝ) (n : ℕ) :
    SymbolicDynamics.FullShift.shift (n + 1) (β.greedyExp x) =
      (β.shift (n + 1)).greedyExp (β.greedyRem x n) :=
  β.shift_greedyExp x (n + 1)

/-- Tail-sum identity for `d_β(x)`: the tail after index `N` equals `r_{β, N}(x) / P_β(N+1)`. -/
theorem tsum_tail_greedyExp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑' k : ℕ, β.valTerm (β.greedyExp x) (N + 1 + k)) =
      β.greedyRem x N / β.partialProd (N + 1) := by
  have hsumm := isValSummable_iff.mp (β.isValSummable_greedyExp hx0 hx1)
  have hsplit := hsumm.sum_add_tsum_nat_add (N + 1)
  rw [← val_def, β.val_greedyExp hx0 hx1] at hsplit
  have hpart := β.greedy_partialSum_add_step x (N + 1)
  have hcomm : (fun k ↦ β.valTerm (β.greedyExp x) (N + 1 + k)) =
      (fun k ↦ β.valTerm (β.greedyExp x) (k + (N + 1))) := by
    ext k; rw [Nat.add_comm]
  rw [hcomm, greedyRem_def]
  linarith

/-- Characterization of greedy expansions by tail inequalities:
for `x ∈ [0, 1)` and `a : ℕ → ℕ`, `a = d_β(x)` iff `IsValSummable a`, `val_β(a) = x`, and for all
`N : ℕ`, `∑_{n > N} a_n / P_β(n+1) < 1 / P_β(N+1)`. -/
theorem eq_greedyExp_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {a : ℕ → ℕ} :
    a = β.greedyExp x ↔
      β.IsValSummable a ∧ β.val a = x ∧
        ∀ N : ℕ, (∑' k : ℕ, β.valTerm a (N + 1 + k)) < (β.partialProd (N + 1))⁻¹ := by
  constructor
  · rintro rfl
    refine ⟨β.isValSummable_greedyExp hx0 hx1, β.val_greedyExp hx0 hx1, fun N ↦ ?_⟩
    rw [β.tsum_tail_greedyExp hx0 hx1 N, div_eq_mul_inv]
    simpa using mul_lt_mul_of_pos_right (β.greedyRem_mem_Ico hx0 hx1 N).2
      (inv_pos.mpr (β.partialProd_pos (N + 1)))
  · rintro ⟨ha_sum, ha_val, htail⟩
    have hstep_eq : ∀ N : ℕ,
        β.partialProd N * (∑' k : ℕ, β.valTerm a (N + k)) = β.greedyStep x N ∧
        (∀ m < N, a m = β.greedyDigit x m) := by
      intro N
      induction N with
      | zero =>
        refine ⟨?_, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
        simpa [val_def] using ha_val
      | succ N ih =>
        obtain ⟨hremN, hprefN⟩ := ih
        have hsumN : Summable (fun k ↦ β.valTerm a (N + k)) := by
          simpa [Nat.add_comm] using (summable_nat_add_iff N).mpr (isValSummable_iff.mp ha_sum)
        have hsplit : (∑' k : ℕ, β.valTerm a (N + k)) =
            β.valTerm a N + ∑' k : ℕ, β.valTerm a (N + 1 + k) := by
          have h1 := hsumN.tsum_eq_zero_add
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
        have hmul : β.base N * β.greedyStep x N =
            (a N : ℝ) + β.partialProd (N + 1) * (∑' k : ℕ, β.valTerm a (N + 1 + k)) := by
          rw [← hremN, hsplit, mul_add]
          have hpN := (β.partialProd_pos N).ne'
          have hbN := (β.base_pos N).ne'
          rw [valTerm_def, partialProd_succ]
          field_simp
        have htail_nn : 0 ≤ β.partialProd (N + 1) * (∑' k : ℕ, β.valTerm a (N + 1 + k)) :=
          mul_nonneg (β.partialProd_pos (N + 1)).le (tsum_nonneg fun k ↦ β.valTerm_nonneg a _)
        have htail_lt : β.partialProd (N + 1) * (∑' k : ℕ, β.valTerm a (N + 1 + k)) < 1 := by
          have := mul_lt_mul_of_pos_left (htail N) (β.partialProd_pos (N + 1))
          rwa [mul_inv_cancel₀ (β.partialProd_pos (N + 1)).ne'] at this
        have haN : a N = β.greedyDigit x N := by
          rw [greedyDigit_def, hmul]
          symm
          exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
        refine ⟨?_, fun m hm ↦ ?_⟩
        · rw [greedyStep_succ, ← greedyDigit_def, ← haN]
          linarith
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hprefN m hlt
          · exact haN
    ext N
    exact (hstep_eq (N + 1)).2 N (Nat.lt_succ_self N)

/-- Lexicographic maximality of `d_β(x)` among all `β`-representations of `x ∈ [0, 1)`. -/
theorem lexLe_greedyExp_of_val_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {a : ℕ → ℕ}
    (ha_sum : β.IsValSummable a) (ha_val : β.val a = x) :
    toLex a ≤ toLex (β.greedyExp x) := by
  rw [← not_lt]
  rintro ⟨N, hpref, hlt⟩
  simp only [Pi.toLex_apply] at hpref hlt
  have hsum_le : (∑ n ∈ Finset.range (N + 1), β.valTerm a n) ≤ β.val a := by
    rw [val_def]
    exact (isValSummable_iff.mp ha_sum).sum_le_tsum (Finset.range (N + 1))
      (fun n _ ↦ β.valTerm_nonneg a n)
  have hpref_sum : ∑ n ∈ Finset.range N, β.valTerm a n =
      ∑ n ∈ Finset.range N, β.valTerm (β.greedyExp x) n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [valTerm_def, valTerm_def, hpref n (Finset.mem_range.mp hn)]
  rw [Finset.sum_range_succ, hpref_sum, ha_val] at hsum_le
  have hgreat := (β.greedyDigit_isGreatest hx0 hx1 N).2
  have hmem : a N ≤ β.greedyDigit x N := hgreat (by simpa [valTerm_def] using hsum_le)
  exact absurd hlt (not_lt.mpr hmem)

/-- Strict monotonicity of `d_β : [0, 1) → ℕ^ℕ` with respect to the lexicographic order. -/
theorem greedyExp_lexLt_iff {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    x < y ↔ toLex (β.greedyExp x) < toLex (β.greedyExp y) := by
  have hmp : ∀ u v : ℝ, 0 ≤ u → u < 1 → 0 ≤ v → v < 1 →
      toLex (β.greedyExp u) < toLex (β.greedyExp v) → u < v := by
    intro u v hu0 hu1 hv0 hv1 ⟨N, hpref, hlt⟩
    simp only [Pi.toLex_apply] at hpref hlt
    have hpref_sum : ∑ n ∈ Finset.range N, β.valTerm (β.greedyExp u) n =
        ∑ n ∈ Finset.range N, β.valTerm (β.greedyExp v) n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [valTerm_def, valTerm_def, hpref n (Finset.mem_range.mp hn)]
    have hu_eq := β.greedy_partialSum_add_step u (N + 1)
    have hv_le : (∑ n ∈ Finset.range (N + 1), β.valTerm (β.greedyExp v) n) ≤ v := by
      calc (∑ n ∈ Finset.range (N + 1), β.valTerm (β.greedyExp v) n)
          ≤ β.val (β.greedyExp v) := by
            rw [val_def]
            exact (isValSummable_iff.mp (β.isValSummable_greedyExp hv0 hv1)).sum_le_tsum
              (Finset.range (N + 1)) (fun n _ ↦ β.valTerm_nonneg _ n)
        _ = v := β.val_greedyExp hv0 hv1
    rw [Finset.sum_range_succ, valTerm_def, greedyExp_apply] at hu_eq
    rw [Finset.sum_range_succ, valTerm_def, greedyExp_apply, ← hpref_sum] at hv_le
    have hrem_lt : β.greedyStep u (N + 1) < 1 := (β.greedyRem_mem_Ico hu0 hu1 N).2
    have hdig_le : (β.greedyDigit u N : ℝ) + 1 ≤ (β.greedyDigit v N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hp := β.partialProd_pos (N + 1)
    have hstep_lt : ((β.greedyDigit u N : ℝ) + β.greedyStep u (N + 1)) / β.partialProd (N + 1) <
        (β.greedyDigit v N : ℝ) / β.partialProd (N + 1) :=
      div_lt_div_of_pos_right (by linarith) hp
    rw [add_div] at hstep_lt
    linarith
  constructor
  · intro hxy
    rcases lt_trichotomy (toLex (β.greedyExp x)) (toLex (β.greedyExp y)) with hlt | heq | hgt
    · exact hlt
    · have : x = y := by
        rw [← β.val_greedyExp hx0 hx1, ← β.val_greedyExp hy0 hy1, toLex_inj.mp heq]
      exact absurd this hxy.ne
    · exact absurd (hmp y x hy0 hy1 hx0 hx1 hgt) (not_lt.mpr hxy.le)
  · exact hmp x y hx0 hx1 hy0 hy1

/-- Injectivity of `d_β` on `[0, 1)`. -/
theorem greedyExp_injOn : Set.InjOn β.greedyExp (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rw [← β.val_greedyExp hx.1 hx.2, ← β.val_greedyExp hy.1 hy.2, hxy]

end GreedyDef

end PaperLib.CantorRealBase
