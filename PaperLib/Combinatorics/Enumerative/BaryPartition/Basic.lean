module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-`b` Partitions of an Integer and Firing Dynamics

This module develops the foundations of $b$-ary partitions of a non-negative integer $n$
(finitely supported sequences $p : \mathbb{N} \to_0 \mathbb{N}$ satisfying
$\sum_i p_i b^i = n$) and their chip/part-firing dynamics under standard Lean axioms:

- **Base-`b` value and raw firing operations**: `Combinatorics.BaryPartition.val`,
  `Combinatorics.BaryPartition.fireFun` ($p_i \mapsto p_i - b$, $p_{i+1} \mapsto p_{i+1} + 1$), and
  `Combinatorics.BaryPartition.unfireFun` ($p_i \mapsto p_i + b$, $p_{i+1} \mapsto p_{i+1} - 1$),
  with value-preservation identities (`val_fireFun`, `val_unfireFun`).
- **The type `Combinatorics.BaryPartition b n`**: finitely supported part functions with base-`b`
  value $n$, canonical length `length`, logarithmic support and length bounds (`eq_zero_of_log_lt`,
  `length_le_log_add_one`), initial partition `initial`, and unique canonical base-`b`
  representation `canonical` (`eq_canonical_of_forall_lt`).
- **Firing transitions and reachability**: labelled firing `FiresAt`, explicit constructors `fire`
  and `unfire`, unlabelled successor relation `Step`, successor set `succSet`, and reflexive-
  transitive reachability `Reachable`.

## Main declarations

- `Combinatorics.BaryPartition.val`: the integer value $v_b(p) = \sum_i p_i b^i$.
- `Combinatorics.BaryPartition.fireFun`, `Combinatorics.BaryPartition.unfireFun`: single-step raw
  firing and reverse-firing maps on $\mathbb{N} \to_0 \mathbb{N}$.
- `Combinatorics.BaryPartition`: the type of $b$-ary partitions of $n$.
- `Combinatorics.BaryPartition.length`: the length of a $b$-ary partition.
- `Combinatorics.BaryPartition.initial`: the initial partition $(n)$ supported at coordinate `0`.
- `Combinatorics.BaryPartition.canonical`: the canonical base-`b` partition of $n$.
- `Combinatorics.BaryPartition.FiresAt`, `Combinatorics.BaryPartition.fire`,
  `Combinatorics.BaryPartition.unfire`: labelled firing relation $p \xrightarrow{i} q$ and
  witnessed transition constructors.
- `Combinatorics.BaryPartition.Step`, `Combinatorics.BaryPartition.succSet`,
  `Combinatorics.BaryPartition.Reachable`: unlabelled firing step, successor set, and
  reflexive-transitive reachability $p \to^* q$.
-/

public section

namespace Combinatorics

open Finset

namespace BaryPartition

/-! ### Value Function and Finitely Supported Tuples -/

/-- The base-`b` value $v_b(p) = \sum_{i} p_i b^i$ of a finitely supported sequence of natural
numbers `p : ℕ →₀ ℕ`. -/
@[expose] def val (b : ℕ) (p : ℕ →₀ ℕ) : ℕ :=
  p.sum fun i c ↦ c * b ^ i

/-- Definitional unfolding of `BaryPartition.val`. -/
theorem val_def (b : ℕ) (p : ℕ →₀ ℕ) :
    val b p = p.sum fun i c ↦ c * b ^ i := rfl

@[simp, grind =]
theorem val_zero (b : ℕ) : val b 0 = 0 := by
  simp [val_def]

@[simp, grind =]
theorem val_single (b i c : ℕ) : val b (Finsupp.single i c) = c * b ^ i := by
  rw [val_def, Finsupp.sum_single_index (by simp)]

@[simp, grind =]
theorem val_add (b : ℕ) (p q : ℕ →₀ ℕ) : val b (p + q) = val b p + val b q := by
  simp only [val_def]
  exact Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

/-- Value of a sequence supported below `K` as a finite sum over `Finset.range K`. -/
theorem val_eq_sum_range (b : ℕ) {p : ℕ →₀ ℕ} {K : ℕ} (hK : ∀ i ∈ p.support, i < K) :
    val b p = ∑ i ∈ range K, p i * b ^ i := by
  rw [val_def, Finsupp.sum]
  refine Finset.sum_subset (fun i hi ↦ mem_range.mpr (hK i hi)) ?_
  intro i _ hi
  simp only [Finsupp.mem_support_iff, not_not] at hi
  simp [hi]

/-- Single-coordinate firing at index `i` on a raw sequence: subtracts `b` at `i` and adds `1`
at `i + 1`. -/
@[expose] noncomputable def fireFun (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) : ℕ →₀ ℕ :=
  Finsupp.update (Finsupp.update p i (p i - b)) (i + 1) (p (i + 1) + 1)

/-- Definitional unfolding of `BaryPartition.fireFun`. -/
theorem fireFun_def (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) :
    fireFun b p i = Finsupp.update (Finsupp.update p i (p i - b)) (i + 1) (p (i + 1) + 1) := rfl

@[simp, grind =]
theorem fireFun_apply_self (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) :
    fireFun b p i i = p i - b := by
  rw [fireFun_def, Finsupp.update_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_succ_self i).ne),
    Finsupp.update_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp, grind =]
theorem fireFun_apply_succ (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) :
    fireFun b p i (i + 1) = p (i + 1) + 1 := by
  rw [fireFun_def, Finsupp.update_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp]
theorem fireFun_apply_of_ne (b : ℕ) (p : ℕ →₀ ℕ) {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    fireFun b p i j = p j := by
  rw [fireFun_def, Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
    Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

/-- Additive relation between `p` and `fireFun b p i` when `b ≤ p i`. -/
theorem fireFun_add_single_eq (b : ℕ) {p : ℕ →₀ ℕ} {i : ℕ} (h : b ≤ p i) :
    fireFun b p i + Finsupp.single i b = p + Finsupp.single (i + 1) 1 := by
  ext j
  by_cases hj1 : j = i
  · subst hj1
    simp [Nat.sub_add_cancel h]
  · by_cases hj2 : j = i + 1
    · subst hj2
      simp [Finsupp.single_eq_of_ne (Nat.ne_of_gt (Nat.lt_succ_self i))]
    · simp [fireFun_apply_of_ne b p hj1 hj2, Finsupp.single_eq_of_ne hj1,
        Finsupp.single_eq_of_ne hj2]

/-- Firing preserves the base-`b` value whenever `b ≤ p i`. -/
theorem val_fireFun (b : ℕ) {p : ℕ →₀ ℕ} {i : ℕ} (h : b ≤ p i) :
    val b (fireFun b p i) = val b p := by
  have hadd := congrArg (val b) (fireFun_add_single_eq b h)
  simp only [val_add, val_single, one_mul] at hadd
  have hpow : b ^ (i + 1) = b * b ^ i := by rw [pow_succ, Nat.mul_comm]
  rw [hpow] at hadd
  omega

/-- Reverse firing at index `i + 1`: adds `b` at `i` and subtracts `1` at `i + 1`. -/
@[expose] noncomputable def unfireFun (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) : ℕ →₀ ℕ :=
  Finsupp.update (Finsupp.update p i (p i + b)) (i + 1) (p (i + 1) - 1)

/-- Definitional unfolding of `BaryPartition.unfireFun`. -/
theorem unfireFun_def (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) :
    unfireFun b p i = Finsupp.update (Finsupp.update p i (p i + b)) (i + 1) (p (i + 1) - 1) := rfl

@[simp, grind =]
theorem unfireFun_apply_self (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) :
    unfireFun b p i i = p i + b := by
  rw [unfireFun_def, Finsupp.update_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_succ_self i).ne),
    Finsupp.update_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp, grind =]
theorem unfireFun_apply_succ (b : ℕ) (p : ℕ →₀ ℕ) (i : ℕ) :
    unfireFun b p i (i + 1) = p (i + 1) - 1 := by
  rw [unfireFun_def, Finsupp.update_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

@[simp]
theorem unfireFun_apply_of_ne (b : ℕ) (p : ℕ →₀ ℕ) {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    unfireFun b p i j = p j := by
  rw [unfireFun_def, Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
    Finsupp.update_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

/-- Firing `unfireFun b p i` at `i` recovers `p` whenever `1 ≤ p (i + 1)`. -/
theorem fireFun_unfireFun (b : ℕ) {p : ℕ →₀ ℕ} {i : ℕ} (h : 1 ≤ p (i + 1)) :
    fireFun b (unfireFun b p i) i = p := by
  ext j
  by_cases hj1 : j = i
  · subst hj1; simp
  · by_cases hj2 : j = i + 1
    · subst hj2; simp [Nat.sub_add_cancel h]
    · simp [fireFun_apply_of_ne b _ hj1 hj2, unfireFun_apply_of_ne b p hj1 hj2]

/-- Reverse firing preserves the base-`b` value whenever `1 ≤ p (i + 1)`. -/
theorem val_unfireFun (b : ℕ) {p : ℕ →₀ ℕ} {i : ℕ} (h : 1 ≤ p (i + 1)) :
    val b (unfireFun b p i) = val b p := by
  have hle : b ≤ unfireFun b p i i := by simp
  have hv := val_fireFun b hle
  rw [fireFun_unfireFun b h] at hv
  exact hv.symm

end BaryPartition

/-! ### The Type of `b`-ary Partitions -/

/-- A $b$-ary partition of $n$: a finitely supported sequence of non-negative integers
$p : \mathbb{N} \to_0 \mathbb{N}$ satisfying $\sum_i p_i b^i = n$. -/
@[ext]
structure BaryPartition (b n : ℕ) where
  /-- The multiplicity (part) function $i \mapsto p_i$ at each power $b^i$. -/
  parts : ℕ →₀ ℕ
  /-- The base-`b` value of `parts` equals `n`. -/
  val_eq : BaryPartition.val b parts = n

namespace BaryPartition

/-- Decidable equality on `BaryPartition b n`, induced from `parts : ℕ →₀ ℕ`. -/
instance (b n : ℕ) : DecidableEq (BaryPartition b n) := fun p q ↦
  decidable_of_iff (p.parts = q.parts) ⟨fun h ↦ BaryPartition.ext h, fun h ↦ congrArg parts h⟩

/-- Allow function application `p i` directly for `p.parts i`. -/
instance (b n : ℕ) : CoeFun (BaryPartition b n) (fun _ ↦ ℕ → ℕ) where
  coe p i := p.parts i

@[simp, grind =]
theorem coe_apply {b n : ℕ} (p : BaryPartition b n) (i : ℕ) : p i = p.parts i := rfl

/-- The length $k$ of a $b$-ary partition: `0` if `p.parts = 0`, otherwise `1 + max (supp p)`.
For $p \neq 0$, this is the unique $k$ with $p_{k-1} \neq 0$ and $p_j = 0$ for all $j \ge k$. -/
@[expose] def length {b n : ℕ} (p : BaryPartition b n) : ℕ :=
  if h : p.parts.support.Nonempty then p.parts.support.max' h + 1 else 0

/-- Definitional unfolding of `BaryPartition.length`. -/
theorem length_def {b n : ℕ} (p : BaryPartition b n) :
    p.length = if h : p.parts.support.Nonempty then p.parts.support.max' h + 1 else 0 := rfl

/-- Every part at index `i ≥ p.length` is `0`. -/
theorem eq_zero_of_length_le {b n : ℕ} (p : BaryPartition b n) {i : ℕ} (hi : p.length ≤ i) :
    p i = 0 := by
  by_contra hne
  have hmem : i ∈ p.parts.support := Finsupp.mem_support_iff.mpr hne
  have hne_s : p.parts.support.Nonempty := ⟨i, hmem⟩
  have hle : i ≤ p.parts.support.max' hne_s := Finset.le_max' _ _ hmem
  rw [length_def] at hi
  split_ifs at hi
  omega

/-- If `p i ≠ 0` then `i < p.length`. -/
theorem lt_length_of_ne_zero {b n : ℕ} (p : BaryPartition b n) {i : ℕ} (hi : p i ≠ 0) :
    i < p.length := by
  by_contra h
  exact hi (p.eq_zero_of_length_le (Nat.le_of_not_lt h))

/-- A nonempty partition has positive top part `p (p.length - 1) ≠ 0`. -/
theorem top_part_ne_zero {b n : ℕ} (p : BaryPartition b n) (hl : 0 < p.length) :
    p (p.length - 1) ≠ 0 := by
  rw [length_def] at hl ⊢
  split_ifs with hne
  · rw [Nat.add_sub_cancel]
    exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
  · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hl
    omega

/-- Characterization of `p.length ≤ k`: all parts at indices `≥ k` vanish. -/
theorem length_le_iff {b n : ℕ} (p : BaryPartition b n) (k : ℕ) :
    p.length ≤ k ↔ ∀ i, k ≤ i → p i = 0 := by
  constructor
  · intro h i hi
    exact p.eq_zero_of_length_le (h.trans hi)
  · intro h
    rw [length_def]
    split_ifs with hne
    · have hlt : p.parts.support.max' hne < k := by
        by_contra hge
        have hmem := Finset.max'_mem p.parts.support hne
        exact Finsupp.mem_support_iff.mp hmem (h _ (Nat.le_of_not_lt hge))
      omega
    · exact Nat.zero_le k

/-- Characterization of `p.length = k` for `k ≥ 1`. -/
theorem length_eq_succ_iff {b n : ℕ} (p : BaryPartition b n) (k : ℕ) :
    p.length = k + 1 ↔ p k ≠ 0 ∧ ∀ i, k + 1 ≤ i → p i = 0 := by
  constructor
  · intro hl
    refine ⟨?_, fun i hi ↦ p.eq_zero_of_length_le (hl.symm ▸ hi)⟩
    have hpos : 0 < p.length := by omega
    have htop := p.top_part_ne_zero hpos
    rwa [hl, Nat.add_sub_cancel] at htop
  · rintro ⟨hk, hzero⟩
    have h1 : p.length ≤ k + 1 := (p.length_le_iff (k + 1)).mpr hzero
    have h2 : k < p.length := p.lt_length_of_ne_zero hk
    omega

/-- Upper bound on each part weighted by `b ^ i`. -/
theorem mul_pow_le {b n : ℕ} (p : BaryPartition b n) (i : ℕ) : p i * b ^ i ≤ n := by
  have hval := p.val_eq
  rw [val_def, Finsupp.sum] at hval
  suffices h : p.parts i * b ^ i ≤ ∑ a ∈ p.parts.support, p.parts a * b ^ a by
    change p.parts i * b ^ i ≤ n
    omega
  by_cases hi : i ∈ p.parts.support
  · exact Finset.single_le_sum (f := fun a ↦ p.parts a * b ^ a) (fun _ _ ↦ Nat.zero_le _) hi
  · simp only [Finsupp.mem_support_iff, not_not] at hi
    simp [hi]

/-- Every part of a $b$-ary partition of $n$ is at most $n$ when $b \ge 1$. -/
theorem part_le {b n : ℕ} (hb : 1 ≤ b) (p : BaryPartition b n) (i : ℕ) : p i ≤ n := by
  calc p i = p i * 1 := (Nat.mul_one _).symm
    _ ≤ p i * b ^ i := Nat.mul_le_mul_left _ (Nat.one_le_pow i b hb)
    _ ≤ n := p.mul_pow_le i

/-- For `b ≥ 2`, every nonzero part index satisfies `b ^ i ≤ n`. -/
theorem pow_le_of_ne_zero {b n : ℕ} (p : BaryPartition b n) {i : ℕ} (hi : p i ≠ 0) :
    b ^ i ≤ n := by
  calc b ^ i = 1 * b ^ i := (Nat.one_mul _).symm
    _ ≤ p i * b ^ i := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr hi)
    _ ≤ n := p.mul_pow_le i

/-- For `b ≥ 2`, every part at index `i > Nat.log b n` vanishes (and for `n = 0`, all parts
vanish). -/
theorem eq_zero_of_log_lt {b n : ℕ} (hb : 2 ≤ b) (p : BaryPartition b n) {i : ℕ}
    (hi : Nat.log b n < i) : p i = 0 := by
  by_contra hne
  have hle := p.pow_le_of_ne_zero hne
  have hlt : n < b ^ i := Nat.lt_pow_of_log_lt hb hi
  omega

/-- For `b ≥ 2`, the length of any $b$-ary partition of $n$ is at most `Nat.log b n + 1`. -/
theorem length_le_log_add_one {b n : ℕ} (hb : 2 ≤ b) (p : BaryPartition b n) :
    p.length ≤ Nat.log b n + 1 := by
  rw [length_le_iff]
  intro i hi
  exact p.eq_zero_of_log_lt hb (by omega)

/-- Every `b`-ary partition of `0` has all parts equal to `0` when `1 ≤ b`. -/
theorem parts_eq_zero_of_n_zero {b : ℕ} (hb : 1 ≤ b) (p : BaryPartition b 0) :
    p.parts = 0 := by
  ext i
  have h := p.part_le hb i
  simp only [Finsupp.zero_apply]
  change p.parts i ≤ 0 at h
  omega

/-- The initial partition `(n)` with all `n` units at coordinate `0`. -/
@[expose] noncomputable def initial (b n : ℕ) : BaryPartition b n where
  parts := Finsupp.single 0 n
  val_eq := by simp

/-- Definitional unfolding of `BaryPartition.initial`. -/
theorem initial_parts (b n : ℕ) : (initial b n).parts = Finsupp.single 0 n := rfl

@[simp, grind =]
theorem initial_apply_zero (b n : ℕ) : initial b n 0 = n := by
  simp [initial_parts]

@[simp, grind =]
theorem initial_apply_succ (b n i : ℕ) : initial b n (i + 1) = 0 := by
  simp [initial_parts]

/-- For `b ≥ 1`, `BaryPartition b 0` has a unique element `initial b 0`. -/
theorem eq_initial_zero {b : ℕ} (hb : 1 ≤ b) (p : BaryPartition b 0) :
    p = initial b 0 := by
  ext i
  rw [parts_eq_zero_of_n_zero hb p, initial_parts, Finsupp.single_zero]

/-- The canonical base-`b` representation of `n` as a `BaryPartition b n` (for `2 ≤ b`). -/
noncomputable def canonical {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : BaryPartition b n where
  parts :=
    (Finset.range (Nat.log b n + 1)).sum fun i ↦ Finsupp.single i (n / b ^ i % b)
  val_eq := by
    have hval : ∀ K : ℕ,
        val b ((Finset.range K).sum fun i ↦ Finsupp.single i (n / b ^ i % b)) = n % b ^ K := by
      intro K
      induction K with
      | zero => simp [Nat.mod_one]
      | succ K ih =>
        rw [Finset.sum_range_succ, val_add, ih, val_single]
        have hdiv : n % b ^ (K + 1) = n % b ^ K + n / b ^ K % b * b ^ K := by
          have h1 := (Nat.mod_add_div (n % b ^ (K + 1)) (b ^ K)).symm
          rw [Nat.mod_mod_of_dvd n (pow_dvd_pow b (Nat.le_succ K))] at h1
          have h2 : n % b ^ (K + 1) / b ^ K = n / b ^ K % b := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          rw [h2, Nat.mul_comm (b ^ K)] at h1
          exact h1
        exact hdiv.symm
    rw [hval, Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self hb n)]

@[simp, grind =]
theorem canonical_apply {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) :
    canonical hb n i = n / b ^ i % b := by
  change ((Finset.range (Nat.log b n + 1)).sum fun j ↦ Finsupp.single j (n / b ^ j % b)) i = _
  rw [Finset.sum_apply']
  by_cases hi : i ∈ Finset.range (Nat.log b n + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact Finsupp.single_eq_of_ne hji.symm
    · intro h; exact absurd hi h
  · rw [Finset.mem_range, not_lt] at hi
    rw [Finset.sum_eq_zero]
    · have hlt : n < b ^ i := Nat.lt_pow_of_log_lt hb (by omega)
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finsupp.single_eq_of_ne (by omega)

/-- Every digit of `canonical hb n` is strictly less than `b`. -/
theorem canonical_lt {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) : canonical hb n i < b := by
  rw [canonical_apply]
  exact Nat.mod_lt _ (by omega)

/-- Uniqueness of the canonical base-`b` partition: if `p i < b` for all `i`, then
`p = canonical hb n`. -/
theorem eq_canonical_of_forall_lt {b n : ℕ} (hb : 2 ≤ b) {p : BaryPartition b n}
    (hp : ∀ i, p i < b) : p = canonical hb n := by
  have hmod : ∀ K : ℕ, (∑ i ∈ range K, p i * b ^ i) < b ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hlt : p K + 1 ≤ b := hp K
      calc ∑ i ∈ range K, p i * b ^ i + p K * b ^ K
          < b ^ K + p K * b ^ K := Nat.add_lt_add_right ih _
        _ = (p K + 1) * b ^ K := by ring
        _ ≤ b * b ^ K := Nat.mul_le_mul_right _ hlt
  have hdiv_all : ∀ K : ℕ,
      n / b ^ K = ∑ j ∈ range (Nat.log b n + 1), p (K + j) * b ^ j := by
    intro K
    set L := Nat.log b n + 1
    have hn : ∑ i ∈ range (K + L), p i * b ^ i = n := by
      have hvp := p.val_eq
      calc ∑ i ∈ range (K + L), p i * b ^ i
          = val b p.parts := (val_eq_sum_range b fun i hi ↦ by
              have hne : p i ≠ 0 := Finsupp.mem_support_iff.mp hi
              have hle : i ≤ Nat.log b n := by
                by_contra h
                exact hne (p.eq_zero_of_log_lt hb (Nat.lt_of_not_le h))
              omega).symm
        _ = n := hvp
    calc n / b ^ K = (∑ i ∈ range (K + L), p i * b ^ i) / b ^ K := by rw [hn]
      _ = (∑ i ∈ range K, p i * b ^ i +
            b ^ K * ∑ x ∈ range L, p (K + x) * b ^ x) / b ^ K := by
          rw [Finset.sum_range_add, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pow_add]; ring
      _ = ∑ x ∈ range L, p (K + x) * b ^ x := by
          rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) K),
            Nat.div_eq_of_lt (hmod K), Nat.zero_add]
  ext i
  change p i = canonical hb n i
  rw [canonical_apply, hdiv_all i]
  rw [Finset.sum_range_succ' (f := fun j ↦ p (i + j) * b ^ j), Nat.add_zero, pow_zero,
    Nat.mul_one]
  have hdvd : b ∣ ∑ k ∈ range (Nat.log b n), p (i + (k + 1)) * b ^ (k + 1) := by
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [pow_succ]
    exact ⟨p (i + (k + 1)) * b ^ k, by ring⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp i)]

/-! ### Firing Transition, Successors, and Reachability -/

/-- The labelled firing relation $p \xrightarrow{i} q$: $p_i \ge b$, $q_i = p_i - b$,
$q_{i+1} = p_{i+1} + 1$, and $q_j = p_j$ for all $j \notin \{i, i + 1\}$. -/
@[expose] def FiresAt {b n : ℕ} (i : ℕ) (p q : BaryPartition b n) : Prop :=
  b ≤ p i ∧ q.parts = fireFun b p.parts i

/-- Definitional unfolding of `BaryPartition.FiresAt`. -/
theorem firesAt_def {b n : ℕ} (i : ℕ) (p q : BaryPartition b n) :
    FiresAt i p q = (b ≤ p i ∧ q.parts = fireFun b p.parts i) := rfl

@[grind =]
theorem firesAt_iff {b n : ℕ} (i : ℕ) (p q : BaryPartition b n) :
    FiresAt i p q ↔
      b ≤ p i ∧ q i = p i - b ∧ q (i + 1) = p (i + 1) + 1 ∧
        ∀ j, j ≠ i → j ≠ i + 1 → q j = p j := by
  rw [firesAt_def]
  constructor
  · rintro ⟨hle, hq⟩
    refine ⟨hle, ?_, ?_, fun j h1 h2 ↦ ?_⟩
    · simp [hq]
    · simp [hq]
    · simp [hq, fireFun_apply_of_ne b p.parts h1 h2]
  · rintro ⟨hle, h1, h2, h3⟩
    refine ⟨hle, ?_⟩
    ext j
    by_cases hj1 : j = i
    · subst hj1; simpa using h1
    · by_cases hj2 : j = i + 1
      · subst hj2; simpa using h2
      · simpa [fireFun_apply_of_ne b p.parts hj1 hj2] using h3 j hj1 hj2

/-- Construct the successor of `p` obtained by firing index `i` when `b ≤ p i`. -/
@[expose] noncomputable def fire {b n : ℕ} (p : BaryPartition b n) (i : ℕ) (h : b ≤ p i) :
    BaryPartition b n where
  parts := fireFun b p.parts i
  val_eq := by rw [val_fireFun b h, p.val_eq]

@[simp, grind =]
theorem fire_parts {b n : ℕ} (p : BaryPartition b n) (i : ℕ) (h : b ≤ p i) :
    (p.fire i h).parts = fireFun b p.parts i := rfl

/-- Firing `p` at `i` satisfies `FiresAt i p (p.fire i h)`. -/
theorem firesAt_fire {b n : ℕ} (p : BaryPartition b n) (i : ℕ) (h : b ≤ p i) :
    FiresAt i p (p.fire i h) := ⟨h, rfl⟩

/-- Construct the predecessor of `p` obtained by reverse-firing index `i + 1` when
`1 ≤ p (i + 1)`. -/
@[expose] noncomputable def unfire {b n : ℕ} (p : BaryPartition b n) (i : ℕ) (h : 1 ≤ p (i + 1)) :
    BaryPartition b n where
  parts := unfireFun b p.parts i
  val_eq := by rw [val_unfireFun b h, p.val_eq]

@[simp, grind =]
theorem unfire_parts {b n : ℕ} (p : BaryPartition b n) (i : ℕ) (h : 1 ≤ p (i + 1)) :
    (p.unfire i h).parts = unfireFun b p.parts i := rfl

/-- Reverse-firing `p` at `i + 1` produces a predecessor firing at `i` to `p`. -/
theorem firesAt_unfire {b n : ℕ} (p : BaryPartition b n) (i : ℕ) (h : 1 ≤ p (i + 1)) :
    FiresAt i (p.unfire i h) p := by
  refine ⟨by simp [unfire], ?_⟩
  exact (fireFun_unfireFun b h).symm

/-- The unlabelled successor relation $p \to q$: $q$ is obtained from $p$ by firing some index `i`.
-/
@[expose] def Step {b n : ℕ} (p q : BaryPartition b n) : Prop :=
  ∃ i, FiresAt i p q

/-- Definitional unfolding of `BaryPartition.Step`. -/
theorem step_def {b n : ℕ} (p q : BaryPartition b n) :
    Step p q = ∃ i, FiresAt i p q := rfl

@[simp, grind =]
theorem step_iff {b n : ℕ} (p q : BaryPartition b n) :
    Step p q ↔ ∃ i, FiresAt i p q := Iff.rfl

/-- The set $Succ_b(p)$ of all immediate successors of `p`. -/
@[expose] def succSet {b n : ℕ} (p : BaryPartition b n) : Set (BaryPartition b n) :=
  {q | Step p q}

@[simp, grind =]
theorem mem_succSet_iff {b n : ℕ} (p q : BaryPartition b n) :
    q ∈ succSet p ↔ Step p q := Iff.rfl

/-- Reachability $p \to^* q$: the reflexive and transitive closure of `Step`. -/
@[expose] def Reachable {b n : ℕ} (p q : BaryPartition b n) : Prop :=
  Relation.ReflTransGen Step p q

/-- Definitional unfolding of `BaryPartition.Reachable`. -/
theorem reachable_def {b n : ℕ} (p q : BaryPartition b n) :
    Reachable p q = Relation.ReflTransGen Step p q := rfl

/-- Reflexivity of `Reachable`. -/
theorem Reachable.refl {b n : ℕ} (p : BaryPartition b n) : Reachable p p :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion into `Reachable`. -/
theorem Reachable.single {b n : ℕ} {p q : BaryPartition b n} (h : Step p q) : Reachable p q :=
  Relation.ReflTransGen.single h

/-- Transitivity of `Reachable`. -/
theorem Reachable.trans {b n : ℕ} {p q r : BaryPartition b n}
    (h1 : Reachable p q) (h2 : Reachable q r) : Reachable p r :=
  Relation.ReflTransGen.trans h1 h2

end BaryPartition

end Combinatorics
