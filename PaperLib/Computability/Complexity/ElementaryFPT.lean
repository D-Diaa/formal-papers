module

public import CslibFrontier.Computability.Complexity.Parameterized

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

/-!
# Exponential Towers and Elementary Fixed-Parameter Tractability

This module develops iterated base-`2` exponential towers `expTower`, Kalmár elementary growth
bounds `IsElementaryBounded`, unary tower padding on deterministic multi-tape Turing machines,
and the parameterized complexity class `ElementaryFPT` of decision problems solvable in time
`O(f(κ(a)) · (|enc(a)| + 1)^c)` for an elementary function `f`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.expTower`: iterated base-`2` exponential tower `expTower 0 n = n`,
  `expTower (i + 1) n = 2 ^ expTower i n`.
* `PaperLib.Complexity.IsElementaryBounded`: predicate asserting that `f : ℕ → ℕ` is bounded
  above by `expTower i` for some fixed height `i : ℕ`.
* `PaperLib.Complexity.ElementaryFPT`: fixed-parameter tractable decision problems whose
  parameter dependence is bounded by an elementary function.

## Main results

* `PaperLib.Complexity.expTower_add`: composition identity
  `expTower i (expTower j n) = expTower (i + j) n`.
* `PaperLib.Complexity.IsElementaryBounded.add`, `PaperLib.Complexity.IsElementaryBounded.mul`,
  `PaperLib.Complexity.IsElementaryBounded.pow_const`,
  `PaperLib.Complexity.IsElementaryBounded.two_pow`,
  `PaperLib.Complexity.IsElementaryBounded.self_pow`,
  `PaperLib.Complexity.IsElementaryBounded.factorial`,
  `PaperLib.Complexity.IsElementaryBounded.comp`,
  `PaperLib.Complexity.IsElementaryBounded.sum_range`: closure laws for elementary bounds.
* `PaperLib.Complexity.computableInO_unary_expTower`: multi-tape Turing machine computing
  `expTower i` in unary within time and space `O(expTower (i + 1) n)`.
* `PaperLib.Complexity.exists_computableInO_expTower_pad`: polynomial-time computation on inputs
  padded in unary by `expTower i (ν a)` runs in elementary FPT time and space.
* `PaperLib.Complexity.elementaryFPT_subset_FPT`, `PaperLib.Complexity.P_subset_elementaryFPT`,
  `PaperLib.Complexity.elementaryFPT_subset_of_elementary_le`,
  `PaperLib.Complexity.mem_elementaryFPT_of_computableInPolyTime_expTower_pad`: structural
  inclusions, parameter change, Boolean closure, and tower-padding criterion for `ElementaryFPT`.

## References

* J. Flum and M. Grohe, *Parameterized Complexity Theory*, Texts in Theoretical Computer Science,
  Springer, 2006, ISBN 978-3-540-29952-3, doi:10.1007/3-540-29953-X.
* M. Frick and M. Grohe, *The complexity of first-order and monadic second-order logic revisited*,
  Ann. Pure Appl. Logic 130 (2004), no. 1–3, 3–31, doi:10.1016/j.apal.2004.01.007.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, ISBN 978-3-319-21274-6,
  doi:10.1007/978-3-319-21275-3.

## Tags

parameterized complexity, elementary functions, exponential tower, fixed-parameter tractability
-/

public section

namespace PaperLib.Complexity

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Iterated base-`2` exponential towers -/

/-- Iterated base-`2` exponential tower: `expTower 0 n = n` and
`expTower (i + 1) n = 2 ^ expTower i n`. -/
@[expose]
def expTower : ℕ → ℕ → ℕ
  | 0, n => n
  | i + 1, n => 2 ^ expTower i n

@[simp]
theorem expTower_zero (n : ℕ) : expTower 0 n = n := rfl

@[simp]
theorem expTower_succ (i n : ℕ) : expTower (i + 1) n = 2 ^ expTower i n := rfl

/-- Adding one level to `expTower` strictly increases its value. -/
theorem lt_expTower_succ (i n : ℕ) : expTower i n < expTower (i + 1) n :=
  Nat.lt_two_pow_self

/-- Every tower of positive height is strictly positive. -/
theorem expTower_succ_pos (i n : ℕ) : 0 < expTower (i + 1) n :=
  Nat.two_pow_pos _

/-- The argument `n` is at most `expTower i n` for every height `i`. -/
theorem le_expTower (i n : ℕ) : n ≤ expTower i n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (lt_expTower_succ i n).le

/-- The height `i` is at most `expTower i n` for every argument `n`. -/
theorem height_le_expTower (i n : ℕ) : i ≤ expTower i n := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (lt_expTower_succ i n))

/-- `expTower i n` is strictly increasing in the height `i`. -/
theorem expTower_strictMono_left (n : ℕ) : StrictMono fun i ↦ expTower i n :=
  strictMono_nat_of_lt_succ fun i ↦ lt_expTower_succ i n

/-- `expTower i n` is monotone in the height `i`. -/
@[gcongr]
theorem expTower_mono_left {i j : ℕ} (hij : i ≤ j) (n : ℕ) : expTower i n ≤ expTower j n :=
  (expTower_strictMono_left n).monotone hij

/-- `expTower i n` is strictly increasing in the argument `n`. -/
theorem expTower_strictMono_right (i : ℕ) : StrictMono (expTower i) := by
  induction i with
  | zero => exact fun _ _ h ↦ h
  | succ i ih => exact fun _ _ h ↦ Nat.pow_lt_pow_right (by norm_num) (ih h)

/-- `expTower i n` is monotone in the argument `n`. -/
@[gcongr]
theorem expTower_mono_right (i : ℕ) {m n : ℕ} (hmn : m ≤ n) : expTower i m ≤ expTower i n :=
  (expTower_strictMono_right i).monotone hmn

/-- Joint monotonicity of `expTower` in both arguments. -/
theorem expTower_mono {i j m n : ℕ} (hij : i ≤ j) (hmn : m ≤ n) :
    expTower i m ≤ expTower j n :=
  (expTower_mono_left hij m).trans (expTower_mono_right j hmn)

/-- Composing two exponential towers adds their heights. -/
theorem expTower_add (i j n : ℕ) : expTower (i + j) n = expTower i (expTower j n) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- For every `n : ℕ`, `2 * n ≤ 2 ^ n`. -/
private lemma two_mul_le_two_pow_of_two_le : ∀ {n : ℕ}, 2 ≤ n → 2 * n ≤ 2 ^ n
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := two_mul_le_two_pow_of_two_le (n := n + 2) (by omega)
    rw [Nat.pow_succ]
    omega

/-- For every `n : ℕ`, `n + n ≤ expTower 2 n`. -/
theorem add_self_le_expTower_two (n : ℕ) : n + n ≤ expTower 2 n := by
  rcases n with _ | _ | n
  · decide
  · decide
  · change (n + 2) + (n + 2) ≤ 2 ^ 2 ^ (n + 2)
    have h1 : 2 * (n + 2) ≤ 2 ^ (n + 2) := two_mul_le_two_pow_of_two_le (by omega)
    have h2 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ (n + 2) := (Nat.lt_two_pow_self (n := 2 ^ (n + 2))).le
    omega

/-- For every `n : ℕ`, `n + 1 ≤ expTower 2 n`. -/
theorem succ_le_expTower_two (n : ℕ) : n + 1 ≤ expTower 2 n := by
  cases n with
  | zero => decide
  | succ n => exact (by omega : n + 2 ≤ (n + 1) + (n + 1)).trans (add_self_le_expTower_two _)

/-- For every `n : ℕ`, `n * n ≤ expTower 2 n`. -/
theorem mul_self_le_expTower_two (n : ℕ) : n * n ≤ expTower 2 n := by
  rcases n with _ | _ | n
  · decide
  · decide
  · simp only [expTower_succ, expTower_zero]
    have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
    have h2 : 2 * (n + 2) ≤ 2 ^ (n + 2) := two_mul_le_two_pow_of_two_le (by omega)
    calc (n + 2) * (n + 2)
        ≤ 2 ^ (n + 2) * 2 ^ (n + 2) := Nat.mul_le_mul h1 h1
      _ = 2 ^ (2 * (n + 2)) := by rw [← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) h2

/-- For every `n : ℕ`, `n ^ n ≤ expTower 3 n`. -/
theorem self_pow_le_expTower_three (n : ℕ) : n ^ n ≤ expTower 3 n := by
  rcases n with _ | _ | n
  · decide
  · decide
  · simp only [expTower_succ, expTower_zero]
    have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
    have h2 : (n + 2) * 2 ^ (n + 2) ≤ 2 ^ 2 ^ (n + 2) := by
      have hmul : (n + 2) * 2 ^ (n + 2) ≤ 2 ^ (2 * (n + 2)) :=
        calc (n + 2) * 2 ^ (n + 2)
            ≤ 2 ^ (n + 2) * 2 ^ (n + 2) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (2 * (n + 2)) := by rw [← Nat.pow_add]; ring_nf
      exact hmul.trans (Nat.pow_le_pow_right (by norm_num)
        (two_mul_le_two_pow_of_two_le (by omega)))
    calc (n + 2) ^ (n + 2)
        ≤ (2 ^ (n + 2)) ^ (n + 2) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((n + 2) * (n + 2)) := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ ((n + 2) * 2 ^ (n + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h1)
      _ ≤ 2 ^ 2 ^ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) h2

/-- For every `n : ℕ`, `n.factorial ≤ expTower 3 n`. -/
theorem factorial_le_expTower_three (n : ℕ) : n.factorial ≤ expTower 3 n :=
  (Nat.factorial_le_pow n).trans (self_pow_le_expTower_three n)

/-- Auxiliary bound `(m + 3) * 2 ^ m ≤ 2 * 2 ^ (2 ^ m)` for unary tower complexity. -/
private lemma add_three_mul_two_pow_le (m : ℕ) : (m + 3) * 2 ^ m ≤ 2 * 2 ^ 2 ^ m := by
  rcases m with _ | _ | _ | m
  · decide
  · decide
  · decide
  · have h1 : m + 6 ≤ 2 ^ (m + 3) := by
      induction m with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ]; omega
    have h2 : 2 * (m + 3) ≤ 2 ^ (m + 3) := two_mul_le_two_pow_of_two_le (by omega)
    calc (m + 3 + 3) * 2 ^ (m + 3)
        ≤ 2 ^ (m + 3) * 2 ^ (m + 3) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * (m + 3)) := by rw [← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) h2
      _ ≤ 2 * 2 ^ 2 ^ (m + 3) := Nat.le_mul_of_pos_left _ (by norm_num)

/-! ### Elementary growth bounds -/

/-- A function `f : ℕ → ℕ` is *elementarily bounded* (in the Kalmár hierarchy sense) if it is
bounded above pointwise by an exponential tower `expTower i` of some fixed height `i`. -/
def IsElementaryBounded (f : ℕ → ℕ) : Prop :=
  ∃ i : ℕ, ∀ n : ℕ, f n ≤ expTower i n

/-- Characterization of `IsElementaryBounded`. -/
theorem isElementaryBounded_iff {f : ℕ → ℕ} :
    IsElementaryBounded f ↔ ∃ i : ℕ, ∀ n : ℕ, f n ≤ expTower i n := Iff.rfl

/-- The identity function is elementarily bounded (at height `0`). -/
theorem IsElementaryBounded.id : IsElementaryBounded fun n ↦ n :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- Every exponential tower of fixed height `i` is elementarily bounded. -/
theorem isElementaryBounded_expTower (i : ℕ) : IsElementaryBounded (expTower i) :=
  ⟨i, fun _ ↦ le_rfl⟩

/-- Every constant function is elementarily bounded. -/
theorem IsElementaryBounded.const (c : ℕ) : IsElementaryBounded fun _ ↦ c :=
  ⟨c, fun n ↦ height_le_expTower c n⟩

/-- Pointwise domination preserves elementary boundedness. -/
theorem IsElementaryBounded.of_le {f g : ℕ → ℕ} (hg : IsElementaryBounded g)
    (hfg : ∀ n, f n ≤ g n) : IsElementaryBounded f :=
  let ⟨i, hi⟩ := hg
  ⟨i, fun n ↦ (hfg n).trans (hi n)⟩

/-- Elementary bounds are closed under pointwise addition. -/
theorem IsElementaryBounded.add {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f n + g n := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨2 + max i j, fun n ↦ ?_⟩
  rw [expTower_add]
  have hfi : f n ≤ expTower (max i j) n := (hi n).trans (expTower_mono_left (le_max_left i j) n)
  have hgj : g n ≤ expTower (max i j) n := (hj n).trans (expTower_mono_left (le_max_right i j) n)
  exact (Nat.add_le_add hfi hgj).trans (add_self_le_expTower_two _)

/-- Elementary bounds are closed under pointwise maximum. -/
theorem IsElementaryBounded.max {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ Max.max (f n) (g n) :=
  (hf.add hg).of_le fun _ ↦ max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Elementary bounds are closed under pointwise multiplication. -/
theorem IsElementaryBounded.mul {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f n * g n := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨2 + Max.max i j, fun n ↦ ?_⟩
  rw [expTower_add]
  have hfi : f n ≤ expTower (Max.max i j) n := (hi n).trans (expTower_mono_left (le_max_left i j) n)
  have hgj : g n ≤ expTower (Max.max i j) n :=
    (hj n).trans (expTower_mono_left (le_max_right i j) n)
  exact (Nat.mul_le_mul hfi hgj).trans (mul_self_le_expTower_two _)

/-- Elementary bounds are closed under raising to a fixed natural exponent. -/
theorem IsElementaryBounded.pow_const {f : ℕ → ℕ} (hf : IsElementaryBounded f) (d : ℕ) :
    IsElementaryBounded fun n ↦ f n ^ d := by
  induction d with
  | zero => exact .const 1
  | succ d ih => simpa only [Nat.pow_succ] using ih.mul hf

/-- Elementary bounds are closed under base-`2` exponentiation. -/
theorem IsElementaryBounded.two_pow {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    IsElementaryBounded fun n ↦ 2 ^ f n := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i + 1, fun n ↦ Nat.pow_le_pow_right (by norm_num) (hi n)⟩

/-- Elementary bounds are closed under composition. -/
theorem IsElementaryBounded.comp {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f (g n) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨i + j, fun n ↦ ?_⟩
  rw [expTower_add]
  exact (hi (g n)).trans (expTower_mono_right i (hj n))

/-- Elementary bounds are closed under `n ↦ f n ^ g n`. -/
theorem IsElementaryBounded.pow {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) : IsElementaryBounded fun n ↦ f n ^ g n := by
  have hm := hf.max hg
  exact ((isElementaryBounded_expTower 3).comp hm).of_le fun n ↦ by
    set M := Max.max (f n) (g n)
    rcases eq_or_ne M 0 with hM | hM
    · have hf0 : f n = 0 := Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hM.le)
      have hg0 : g n = 0 := Nat.eq_zero_of_le_zero ((le_max_right _ _).trans hM.le)
      simp [hf0, hg0, hM, expTower]
    · calc f n ^ g n
          ≤ M ^ g n := Nat.pow_le_pow_left (le_max_left _ _) _
        _ ≤ M ^ M := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (le_max_right _ _)
        _ ≤ expTower 3 M := self_pow_le_expTower_three M

/-- Elementary bounds are closed under `n ↦ f n ^ f n`. -/
theorem IsElementaryBounded.self_pow {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    IsElementaryBounded fun n ↦ f n ^ f n :=
  hf.pow hf

/-- Elementary bounds are closed under factorial composition `n ↦ (f n).factorial`. -/
theorem IsElementaryBounded.factorial {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    IsElementaryBounded fun n ↦ (f n).factorial :=
  ((isElementaryBounded_expTower 3).comp hf).of_le fun n ↦ factorial_le_expTower_three (f n)

/-- Elementary bounds are closed under prefix summation `n ↦ ∑ j ∈ range (g n + 1), f j`. -/
theorem IsElementaryBounded.sum_range {f g : ℕ → ℕ} (hf : IsElementaryBounded f)
    (hg : IsElementaryBounded g) :
    IsElementaryBounded fun n ↦ ∑ j ∈ Finset.range (g n + 1), f j := by
  obtain ⟨i, hi⟩ := hf
  have hbound : IsElementaryBounded fun n ↦ (g n + 1) * expTower i (g n) :=
    (hg.add (.const 1)).mul ((isElementaryBounded_expTower i).comp hg)
  refine hbound.of_le fun n ↦ ?_
  calc ∑ j ∈ Finset.range (g n + 1), f j
      ≤ ∑ _j ∈ Finset.range (g n + 1), expTower i (g n) :=
        Finset.sum_le_sum fun j hj ↦
          (hi j).trans (expTower_mono_right i (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = (g n + 1) * expTower i (g n) := by simp

/-! ### Unary exponential tower padding on multi-tape Turing machines -/

/-- For every fixed height `i`, a deterministic multi-tape Turing machine computes `expTower i`
from unary to unary within time and space `O(2 * expTower (i + 1) n)`. -/
theorem computableInO_unary_expTower (i : ℕ) :
    ComputableInO (expTower i) encUnary encUnary
      (fun n ↦ 2 * expTower (i + 1) n) (fun n ↦ 2 * expTower (i + 1) n) := by
  induction i with
  | zero =>
    have hid : ComputableInO (expTower 0) encUnary encUnary
        (fun n ↦ (encUnary n).length) (fun n ↦ (encUnary n).length) :=
      ComputableInO.of_eq fun _ ↦ rfl
    refine hid.mono_le (fun n ↦ ?_) fun n ↦ ?_
    all_goals
      simp only [encUnary_apply, List.length_replicate, expTower_succ, expTower_zero]
      exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  | succ i ih =>
    have hcomp : ComputableInO (expTower (i + 1)) encUnary encUnary
        (fun n ↦ 2 * expTower (i + 1) n + (expTower i n + 1) * 2 ^ expTower i n)
        (fun n ↦ 2 * expTower (i + 1) n + 2 ^ expTower i n) :=
      ComputableInO.unary_two_pow.comp ih
    refine hcomp.mono_le (fun n ↦ ?_) fun n ↦ ?_
    · have h := add_three_mul_two_pow_le (expTower i n)
      simp only [expTower_succ] at h ⊢
      linarith
    · have h := add_three_mul_two_pow_le (expTower i n)
      have h0 : 0 ≤ expTower i n * 2 ^ expTower i n := Nat.zero_le _
      simp only [expTower_succ] at h ⊢
      linarith

/-- If `f` is computable in polynomial time on inputs `(a, N)` with `N` encoded in unary and
`ν : α → ℕ` is computable in polynomial time in unary, then for every fixed height `i : ℕ` the
tower-padded function `a ↦ f (a, expTower i (ν a))` is computable on a multi-tape Turing machine
within time and space `O(g (ν a) * (|encIn a| + 1) ^ D)` for an elementarily bounded `g` and
constant `D`. -/
theorem exists_computableInO_expTower_pad {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encOut)
    (hν : ComputableInPolyTime ν encIn encUnary) (i : ℕ) :
    ∃ (g : ℕ → ℕ) (D : ℕ), IsElementaryBounded g ∧
      ComputableInO (fun a ↦ f (a, expTower i (ν a))) encIn encOut
        (fun a ↦ g (ν a) * ((encIn a).length + 1) ^ D)
        (fun a ↦ g (ν a) * ((encIn a).length + 1) ^ D) := by
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTν.exists_le
  obtain ⟨c₁', d₁', h₁'⟩ := hSν.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hTf.exists_le
  obtain ⟨c₂', d₂', h₂'⟩ := hSf.exists_le
  have hpad := (ComputableInO.of_eq (f := fun a : α ↦ a) (encMid := encIn) fun _ ↦ rfl).prod
    ((computableInO_unary_expTower i).comp hνO)
  have hcomp := hfO.comp hpad
  let D : ℕ := d₁ + d₁' + d₂ + d₂' + 1
  let C : ℕ := 1 + c₁ + c₁' + 2 + (c₂ + c₂') * 4 ^ D
  let g : ℕ → ℕ := fun n ↦ C * (expTower (i + 1) n + 1) ^ D
  have hg : IsElementaryBounded g :=
    (IsElementaryBounded.const C).mul
      (((isElementaryBounded_expTower (i + 1)).add (.const 1)).pow_const D)
  have hbound (L n t₁ t₂ cA dA cB dB : ℕ)
      (ht₁ : t₁ ≤ cA * (L + 1) ^ dA)
      (ht₂ : t₂ ≤ cB * (2 * L + 1 + expTower i n + 1) ^ dB)
      (hcA : cA ≤ c₁ + c₁') (hcB : cB ≤ c₂ + c₂')
      (hdA : dA ≤ D) (hdB : dB ≤ D) :
      L + (t₁ + 2 * expTower (i + 1) n) + t₂ ≤ g n * (L + 1) ^ D := by
    set E := expTower (i + 1) n + 1
    set P := E * (L + 1)
    have hE1 : 1 ≤ E := Nat.succ_pos _
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos _
    have hP1 : 1 ≤ P := Nat.mul_pos hE1 hL1
    have hD1 : 1 ≤ D := by omega
    have hPD_eq : E ^ D * (L + 1) ^ D = P ^ D := (Nat.mul_pow E (L + 1) D).symm
    have hLP : L + 1 ≤ P := Nat.le_mul_of_pos_left _ hE1
    have hEP : E ≤ P := Nat.le_mul_of_pos_right _ hL1
    have hL_le : L ≤ P ^ D := (Nat.le_succ L).trans (hLP.trans (Nat.le_self_pow (by omega) P))
    have ht₁_le : t₁ ≤ (c₁ + c₁') * P ^ D :=
      ht₁.trans (Nat.mul_le_mul hcA
        ((Nat.pow_le_pow_left hLP dA).trans (Nat.pow_le_pow_right hP1 hdA)))
    have he_le : 2 * expTower (i + 1) n ≤ 2 * P ^ D :=
      Nat.mul_le_mul_left 2
        ((Nat.le_succ _).trans (hEP.trans (Nat.le_self_pow (by omega) P)))
    have hpad_le : 2 * L + 1 + expTower i n + 1 ≤ 4 * P := by
      have hi_le : expTower i n ≤ expTower (i + 1) n := (lt_expTower_succ i n).le
      have hEL : E + (L + 1) ≤ 2 * P := by nlinarith
      omega
    have ht₂_le : t₂ ≤ (c₂ + c₂') * 4 ^ D * P ^ D := by
      calc t₂ ≤ cB * (4 * P) ^ dB := ht₂.trans (Nat.mul_le_mul_left cB
              (Nat.pow_le_pow_left hpad_le dB))
        _ ≤ (c₂ + c₂') * (4 * P) ^ D :=
            Nat.mul_le_mul hcB (Nat.pow_le_pow_right (by omega) hdB)
        _ = (c₂ + c₂') * 4 ^ D * P ^ D := by rw [Nat.mul_pow, Nat.mul_assoc]
    change L + (t₁ + 2 * expTower (i + 1) n) + t₂ ≤ C * E ^ D * (L + 1) ^ D
    rw [Nat.mul_assoc C, hPD_eq]
    have hC : C * P ^ D = (1 + (c₁ + c₁') + 2 + (c₂ + c₂') * 4 ^ D) * P ^ D := by
      simp only [C, Nat.add_assoc]
    rw [hC]
    nlinarith
  have hlen (a : α) : (encPair encIn encUnary (a, expTower i (ν a))).length + 1 =
      2 * (encIn a).length + 1 + expTower i (ν a) + 1 := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
  refine ⟨g, D, hg, hcomp.mono_le (fun a ↦ ?_) fun a ↦ ?_⟩
  · exact hbound (encIn a).length (ν a) (Tν a) (Tf (a, expTower i (ν a))) c₁ d₁ c₂ d₂
      (h₁ a) (hlen a ▸ h₂ (a, expTower i (ν a))) (by omega) (by omega) (by omega) (by omega)
  · exact hbound (encIn a).length (ν a) (Sν a) (Sf (a, expTower i (ν a))) c₁' d₁' c₂' d₂'
      (h₁' a) (hlen a ▸ h₂' (a, expTower i (ν a))) (by omega) (by omega) (by omega) (by omega)

/-! ### Elementary fixed-parameter tractability -/

section Class

variable {α : Type*}

/-- **Elementary fixed-parameter tractability**: `A ∈ ElementaryFPT enc κ` when `A` is decidable
on a deterministic multi-tape Turing machine within time `O(f (κ a) * (|enc a| + 1) ^ c)` for
some elementarily bounded function `f : ℕ → ℕ` and constant `c : ℕ`. -/
def ElementaryFPT (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (f : ℕ → ℕ) (c : ℕ), IsElementaryBounded f ∧
    DecidableInTimeO A enc fun a ↦ f (κ a) * ((enc a).length + 1) ^ c}

variable {enc : α ↪ List Bool} {κ κ' : α → ℕ} {A B : Set α}

/-- Membership characterization for `ElementaryFPT`. -/
theorem mem_elementaryFPT_iff :
    A ∈ ElementaryFPT enc κ ↔ ∃ (f : ℕ → ℕ) (c : ℕ), IsElementaryBounded f ∧
      DecidableInTimeO A enc fun a ↦ f (κ a) * ((enc a).length + 1) ^ c := Iff.rfl

/-- Equivalent characterization directly in terms of a fixed tower height `i : ℕ`. -/
theorem mem_elementaryFPT_iff_exists_expTower :
    A ∈ ElementaryFPT enc κ ↔ ∃ (i c : ℕ),
      DecidableInTimeO A enc fun a ↦ expTower i (κ a) * ((enc a).length + 1) ^ c := by
  constructor
  · rintro ⟨f, c, ⟨i, hi⟩, hA⟩
    refine ⟨i, c, hA.mono 1 (fun a ↦ ?_) fun _ ↦ by positivity⟩
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (hi (κ a)))
      (by positivity : (0 : ℝ) ≤ ((enc a).length + 1 : ℝ) ^ c)
    push_cast
    linarith
  · rintro ⟨i, c, hA⟩
    exact ⟨expTower i, c, isElementaryBounded_expTower i, hA⟩

/-- Every elementarily FPT problem is in `FPT`. -/
theorem elementaryFPT_subset_FPT : ElementaryFPT enc κ ⊆ FPT enc κ :=
  fun _ ⟨f, c, _, hA⟩ ↦ ⟨f, c, hA⟩

/-- Every polynomial-time problem is in `ElementaryFPT` for every parameterization. -/
theorem P_subset_elementaryFPT : P enc ⊆ ElementaryFPT enc κ := fun _ hA ↦ by
  obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hA
  refine ⟨fun _ ↦ 1, k, .const 1,
    (mem_DTIME_iff_decidableInTimeO.mp hk).mono 1 (fun a ↦ ?_) fun _ ↦ by positivity⟩
  have hpow := pow_le_pow_left₀ (b := ((enc a).length : ℝ) + 1)
    (Nat.cast_nonneg _) (by linarith) k
  push_cast
  linarith

/-- If `κ a ≤ h (κ' a)` for an elementarily bounded function `h`, then
`ElementaryFPT enc κ ⊆ ElementaryFPT enc κ'`. -/
theorem elementaryFPT_subset_of_elementary_le {h : ℕ → ℕ} (hh : IsElementaryBounded h)
    (hκ : ∀ a, κ a ≤ h (κ' a)) : ElementaryFPT enc κ ⊆ ElementaryFPT enc κ' := by
  intro A hA
  obtain ⟨i, c, hdec⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
  refine ⟨fun k ↦ expTower i (h k), c, (isElementaryBounded_expTower i).comp hh,
    hdec.mono 1 (fun a ↦ ?_) fun _ ↦ by positivity⟩
  have hle : expTower i (κ a) ≤ expTower i (h (κ' a)) := expTower_mono_right i (hκ a)
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hle)
    (by positivity : (0 : ℝ) ≤ ((enc a).length + 1 : ℝ) ^ c)
  push_cast
  linarith

/-- The parameter-dependence function in `ElementaryFPT` can always be chosen monotone. -/
theorem mem_elementaryFPT_iff_exists_monotone :
    A ∈ ElementaryFPT enc κ ↔ ∃ f : ℕ → ℕ, Monotone f ∧ IsElementaryBounded f ∧
      ∃ c : ℕ, DecidableInTimeO A enc fun a ↦ f (κ a) * ((enc a).length + 1) ^ c := by
  constructor
  · intro hA
    obtain ⟨i, c, hdec⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
    exact ⟨expTower i, (expTower_strictMono_right i).monotone,
      isElementaryBounded_expTower i, c, hdec⟩
  · rintro ⟨f, _, hf, c, hdec⟩
    exact ⟨f, c, hf, hdec⟩

/-- Single-exponential parameterized time `2 ^ (δ · κ a) · poly(|enc a|)` belongs to
`ElementaryFPT`. -/
theorem mem_elementaryFPT_of_decidableInExpTime {δ : ℝ} (h : DecidableInExpTime A enc κ δ) :
    A ∈ ElementaryFPT enc κ := by
  obtain ⟨e, hdec⟩ := h
  set b : ℕ := ⌈(2 : ℝ) ^ δ⌉₊
  have hfb : IsElementaryBounded fun k ↦ b ^ k :=
    (IsElementaryBounded.const b).pow .id
  refine ⟨fun k ↦ b ^ k, e, hfb, hdec.mono 1 (fun a ↦ ?_) fun _ ↦ by positivity⟩
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ δ) (Nat.le_ceil _) (κ a))
    (by positivity : (0 : ℝ) ≤ ((enc a).length + 1 : ℝ) ^ e)
  push_cast
  linarith

end Class

section BooleanAndPadding

variable {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A B : Set α}

/-- `ElementaryFPT` is closed under complementation. -/
theorem compl_mem_elementaryFPT (hA : A ∈ ElementaryFPT enc κ) :
    Aᶜ ∈ ElementaryFPT enc κ := by
  obtain ⟨i, c, hdec⟩ := mem_elementaryFPT_iff_exists_expTower.mp hA
  obtain ⟨g, t, d, hg, hgA, ht⟩ := hdec.exists_computableInO
  obtain ⟨tN, sN, htN, hsN, hnotO⟩ := ComputableInPolyTime.bool_not.exists_computableInO
  obtain ⟨cN, dN, hcN⟩ := htN.exists_le
  have hM : ∀ b : Bool, tN b ≤ cN * 2 ^ dN := fun b ↦
    (hcN b).trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by cases b <;> decide) dN))
  have hcomp : ComputableInO (Bool.not ∘ g) enc encBool
      (fun a ↦ t a + cN * 2 ^ dN) (fun a ↦ t a + max (sN false) (sN true)) :=
    (hnotO.comp hg).mono_le (fun a ↦ Nat.add_le_add_left (hM _) _)
      fun a ↦ Nat.add_le_add_left (by cases g a <;> simp) _
  refine mem_elementaryFPT_iff_exists_expTower.mpr ⟨i, c,
    (DecidableInTimeO.of_computableInO hcomp (fun a ↦ by simp [hgA a])
      fun _ ↦ le_rfl).mono (d + cN * 2 ^ dN) (fun a ↦ ?_) fun _ ↦ by positivity⟩
  have hta := ht a
  have hcn : (0 : ℝ) ≤ ↑(cN * 2 ^ dN) * (↑(expTower i (κ a)) * (↑(enc a).length + 1) ^ c) :=
    by positivity
  push_cast at hcn ⊢
  linarith

/-- **Elementary FPT via unary tower padding**: if `Ψ : α × ℕ → Bool` is computable in
polynomial time with its second component encoded in unary, `ν : α → ℕ` is computable in
polynomial time in unary with `ν a ≤ h (κ a)` for an elementarily bounded `h`, and `Ψ` decides `A`
when given budget `expTower i (ν a)`, then `A ∈ ElementaryFPT enc κ`. -/
theorem mem_elementaryFPT_of_computableInPolyTime_expTower_pad
    {ν : α → ℕ} {h : ℕ → ℕ} {Ψ : α × ℕ → Bool} (i : ℕ)
    (hΨ : ComputableInPolyTime Ψ (encPair enc encUnary) encBool)
    (hν : ComputableInPolyTime ν enc encUnary)
    (hh : IsElementaryBounded h) (hνκ : ∀ a, ν a ≤ h (κ a))
    (hA : ∀ a, a ∈ A ↔ Ψ (a, expTower i (ν a)) = true) :
    A ∈ ElementaryFPT enc κ := by
  obtain ⟨g, D, hg, hO⟩ := exists_computableInO_expTower_pad hΨ hν i
  have hmemν : A ∈ ElementaryFPT enc ν :=
    ⟨g, D, hg, DecidableInTimeO.of_computableInO hO hA fun a ↦ by push_cast; exact le_rfl⟩
  exact elementaryFPT_subset_of_elementary_le hh hνκ hmemν

end BooleanAndPadding

-- Sanity check: `SAT` belongs to `ElementaryFPT` parameterized by variable count.
private theorem sat_mem_elementaryFPT :
    SAT ∈ ElementaryFPT encCNF Cslib.Logic.PL.CNF.numVars :=
  mem_elementaryFPT_of_decidableInExpTime SAT_decidableInExpTime_one

end PaperLib.Complexity
