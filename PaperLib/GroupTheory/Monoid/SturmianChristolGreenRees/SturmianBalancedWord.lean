module

public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.Period
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.Basic

/-!
# Fine–Wilf Periodicity, Morse–Hedlund Theorem, and Sturmian Balanced Words

Self-contained development of finite/infinite Fine–Wilf periodicity, biconditional
Morse–Hedlund, floor/ceiling letter counts for mechanical codings, irrational orbit density
in `AddCircle 1`, Sturmian Rauzy-graph balance, and `morseHedlund_sturmian_balanced_iff`
under standard Lean axioms.

Note: `wordSlice`, `wordFactorsOfLength`, `wordComplexity`, `IsEventuallyPeriodicWord`,
`IsBalancedWord`, and `IsSturmianWord` are defined locally rather than importing
`PaperLib.Combinatorics.Words.{InfiniteWord,AbelianBalance,SturmianWords}` or
`PaperLib.Dynamics.SymbolicDynamics.Sturmian`: all four transitively import
`PaperLib.GroupTheory.ArithmeticLattice.Arithmetic` (broken on `main` at line 147,
`RingHom.mapMatrix` rewrite mismatch; outside add-only scope).
-/

public section

open Filter
open scoped Topology

namespace Dynamics.SoficSturmianGarside

/-! ## Section 1: Fine–Wilf, Morse–Hedlund, and Sturmian Words -/

section FineWilfMorseHedlundSturmian

/-- Length-$n$ factor of a one-sided infinite word `w : ℕ → α` starting at `i`. -/
def wordSlice {α : Type*} (w : ℕ → α) (i n : ℕ) : List α := List.ofFn fun k : Fin n ↦ w (i + k.1)

theorem wordSlice_def {α : Type*} (w : ℕ → α) (i n : ℕ) :
    wordSlice w i n = List.ofFn (fun k : Fin n ↦ w (i + k.1)) := by rfl

@[simp, grind =] theorem length_wordSlice {α : Type*} (w : ℕ → α) (i n : ℕ) :
    (wordSlice w i n).length = n := by simp [wordSlice]

@[simp, grind =] theorem wordSlice_zero {α : Type*} (w : ℕ → α) (i : ℕ) :
    wordSlice w i 0 = [] := by simp [wordSlice]

@[simp, grind =] theorem wordSlice_one {α : Type*} (w : ℕ → α) (i : ℕ) :
    wordSlice w i 1 = [w i] := by simp [wordSlice]

@[simp, grind =] theorem getElem_wordSlice {α : Type*} (w : ℕ → α) (i n k : ℕ)
    (hk : k < (wordSlice w i n).length) : (wordSlice w i n)[k] = w (i + k) := by simp [wordSlice]

theorem wordSlice_add {α : Type*} (w : ℕ → α) (i m n : ℕ) :
    wordSlice w i (m + n) = wordSlice w i m ++ wordSlice w (i + m) n :=
  List.ext_getElem (by simp) fun k hk _ ↦ by
    rw [length_wordSlice] at hk; rw [getElem_wordSlice, List.getElem_append]
    split_ifs with h
    · rw [getElem_wordSlice]
    · simp only [length_wordSlice] at h ⊢; rw [getElem_wordSlice]; congr 1; omega

theorem wordSlice_take {α : Type*} (w : ℕ → α) (i m n : ℕ) :
    (wordSlice w i n).take m = wordSlice w i (min m n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [List.getElem_take, getElem_wordSlice, getElem_wordSlice]

theorem wordSlice_drop {α : Type*} (w : ℕ → α) (i m n : ℕ) :
    (wordSlice w i n).drop m = wordSlice w (i + m) (n - m) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [List.getElem_drop, getElem_wordSlice, getElem_wordSlice]; congr 1; omega

/-- Set of length-$n$ factors of `w : ℕ → α`. -/
def wordFactorsOfLength {α : Type*} (w : ℕ → α) (n : ℕ) : Set (List α) :=
  Set.range fun i : ℕ ↦ wordSlice w i n

theorem wordFactorsOfLength_def {α : Type*} (w : ℕ → α) (n : ℕ) :
    wordFactorsOfLength w n = Set.range (fun i : ℕ ↦ wordSlice w i n) := by rfl

@[simp, grind =] theorem mem_wordFactorsOfLength_iff {α : Type*} {w : ℕ → α} {n : ℕ}
    {u : List α} : u ∈ wordFactorsOfLength w n ↔ ∃ i : ℕ, wordSlice w i n = u := by rfl

theorem wordFactorsOfLength_finite {α : Type*} [Finite α] (w : ℕ → α) (n : ℕ) :
    (wordFactorsOfLength w n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun _ ⟨i, hi⟩ ↦
    ⟨fun k : Fin n ↦ w (i + k.1), hi⟩

/-- Subword complexity $p_w(n)$ of `w : ℕ → α`. -/
noncomputable def wordComplexity {α : Type*} (w : ℕ → α) (n : ℕ) : ℕ :=
  (wordFactorsOfLength w n).ncard

theorem wordComplexity_def {α : Type*} (w : ℕ → α) (n : ℕ) :
    wordComplexity w n = (wordFactorsOfLength w n).ncard := by rfl

@[simp, grind =] theorem wordComplexity_zero {α : Type*} (w : ℕ → α) : wordComplexity w 0 = 1 := by
  have h : wordFactorsOfLength w 0 = {[]} := by ext u; simp [eq_comm]
  rw [wordComplexity, h, Set.ncard_singleton]

private lemma take_image_wordFactors {α : Type*} (w : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    List.take m '' wordFactorsOfLength w n = wordFactorsOfLength w m := by
  ext u; refine ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, by rw [← h, wordSlice_take, Nat.min_eq_left hmn]⟩,
    fun ⟨i, hi⟩ ↦ ⟨wordSlice w i n, ⟨i, rfl⟩, by
      dsimp only at hi; rw [wordSlice_take, Nat.min_eq_left hmn, hi]⟩⟩

theorem wordComplexity_mono {α : Type*} [Finite α] (w : ℕ → α) : Monotone (wordComplexity w) :=
  fun _ _ hmn ↦ by
    rw [wordComplexity, wordComplexity, ← take_image_wordFactors w hmn]
    exact Set.ncard_image_le (wordFactorsOfLength_finite w _)

/-- Eventual periodicity of a one-sided word `w : ℕ → α`. -/
def IsEventuallyPeriodicWord {α : Type*} (w : ℕ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i

theorem isEventuallyPeriodicWord_def {α : Type*} (w : ℕ → α) :
    IsEventuallyPeriodicWord w = (∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i) := by rfl

@[simp, grind =] theorem isEventuallyPeriodicWord_iff {α : Type*} {w : ℕ → α} :
    IsEventuallyPeriodicWord w ↔ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i := by rfl

/-- Prefix Fine–Wilf lemma for one-sided infinite words. -/
theorem fineWilf_oneSided_prefix {α : Type*} {w : ℕ → α} {p q L : ℕ}
    (hp0 : 1 ≤ p) (hq0 : 1 ≤ q) (hL : p + q - Nat.gcd p q ≤ L)
    (hp : ∀ i, i + p < L → w i = w (i + p)) (hq : ∀ i, i + q < L → w i = w (i + q)) :
    ∀ i, i + Nat.gcd p q < L → w i = w (i + Nat.gcd p q) := by
  have := Nat.gcd_le_left q (by omega : 0 < p); have := Nat.gcd_le_right p (by omega : 0 < q)
  have mkP : ∀ {r}, 1 ≤ r → r ≤ L → (∀ i, i + r < L → w i = w (i + r)) →
      List.HasBoundedPeriod (wordSlice w 0 L) r := fun hr1 hrL hr ↦
    List.hasBoundedPeriod_iff_getElem.mpr ⟨hr1, by rw [length_wordSlice]; exact hrL, fun i hi ↦ by
      rw [length_wordSlice] at hi; simpa only [getElem_wordSlice, Nat.zero_add] using hr i hi⟩
  have hbg := List.hasBoundedPeriod_iff_getElem.mp (List.HasBoundedPeriod.gcd
    (mkP hp0 (by omega) hp) (mkP hq0 (by omega) hq) (by rw [length_wordSlice]; exact hL))
  intro i hi; have h := hbg.2.2 i (by rw [length_wordSlice]; exact hi)
  rwa [getElem_wordSlice, getElem_wordSlice, Nat.zero_add, Nat.zero_add] at h

/-- Infinite-word Fine–Wilf theorem for strictly periodic one-sided words. -/
theorem fineWilf_oneSided {α : Type*} {w : ℕ → α} {p q : ℕ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hp : ∀ i, w (i + p) = w i) (hq : ∀ i, w (i + q) = w i) :
    0 < Nat.gcd p q ∧ ∀ i, w (i + Nat.gcd p q) = w i :=
  ⟨Nat.gcd_pos_of_pos_left q hp0, fun i ↦ by
    have := Nat.gcd_le_left q hp0
    exact (fineWilf_oneSided_prefix (w := w) (p := p) (q := q) (L := i + p + q)
      (by omega) (by omega) (by omega) (fun j _ ↦ (hp j).symm) (fun j _ ↦ (hq j).symm) i
      (by omega)).symm⟩

/-- Eventually periodic Fine–Wilf theorem: two eventual periods yield eventual period `gcd p q`. -/
theorem fineWilf_eventuallyPeriodic {α : Type*} {w : ℕ → α} {p q N₁ N₂ : ℕ}
    (hp0 : 0 < p) (hq0 : 0 < q)
    (hp : ∀ i ≥ N₁, w (i + p) = w i) (hq : ∀ i ≥ N₂, w (i + q) = w i) :
    0 < Nat.gcd p q ∧ ∀ i ≥ max N₁ N₂, w (i + Nat.gcd p q) = w i := by
  let M := max N₁ N₂; have hs := fineWilf_oneSided (w := fun k ↦ w (M + k)) hp0 hq0
    (fun k ↦ by rw [show M + (k + p) = M + k + p by omega]; exact hp _ (by omega))
    (fun k ↦ by rw [show M + (k + q) = M + k + q by omega]; exact hq _ (by omega))
  exact ⟨hs.1, fun i hi ↦ by
    have h1 := hs.2 (i - M); rwa [show M + (i - M) = i by omega,
      show M + (i - M + Nat.gcd p q) = i + Nat.gcd p q by omega] at h1⟩

private lemma periodic_tail_add_mul {α : Type*} {w : ℕ → α} {p N : ℕ}
    (hper : ∀ i ≥ N, w (i + p) = w i) : ∀ k i, N ≤ i → w (i + k * p) = w i := fun k ↦ by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi; rw [show i + (k + 1) * p = i + k * p + p by ring, hper _ (by omega), ih i hi]

/-- Any eventually periodic one-sided word has subword complexity uniformly bounded by `N + p`. -/
theorem wordComplexity_le_of_eventuallyPeriodic {α : Type*} {w : ℕ → α} {p N : ℕ}
    (hp : 0 < p) (hper : ∀ i ≥ N, w (i + p) = w i) (m : ℕ) : wordComplexity w m ≤ N + p := by
  rw [wordComplexity_def]; have hsub : wordFactorsOfLength w m ⊆
      (fun j : Fin (N + p) ↦ wordSlice w j.1 m) '' Set.univ := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i < N
    · exact ⟨⟨i, by omega⟩, Set.mem_univ _, rfl⟩
    · refine ⟨⟨N + (i - N) % p, by have := Nat.mod_lt (i - N) hp; omega⟩, Set.mem_univ _,
        List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
      rw [length_wordSlice] at hk; rw [getElem_wordSlice, getElem_wordSlice]
      have hdiv : i + k = (N + (i - N) % p + k) + ((i - N) / p) * p := by
        have := Nat.div_add_mod (i - N) p; have := Nat.mul_comm p ((i - N) / p); omega
      rw [hdiv, periodic_tail_add_mul hper ((i - N) / p) _ (by omega)]
  calc (wordFactorsOfLength w m).ncard
      ≤ ((fun j : Fin (N + p) ↦ wordSlice w j.1 m) '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (Fin (N + p))).ncard := Set.ncard_image_le Set.finite_univ
    _ = N + p := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma morseHedlund_eventuallyPeriodic_of_le {α : Type*} [Finite α] (w : ℕ → α)
    {n : ℕ} (hn : wordComplexity w n ≤ n) : IsEventuallyPeriodicWord w := by
  have hex : ∃ k < n, wordComplexity w (k + 1) = wordComplexity w k := by
    by_contra h; have hge : ∀ k ≤ n, k + 1 ≤ wordComplexity w k := fun k ↦ by
      induction k with
      | zero => intro _; rw [wordComplexity_zero]
      | succ k ih =>
        intro hk; have h1 := ih (by omega)
        have h2 : wordComplexity w k ≤ wordComplexity w (k + 1) :=
          wordComplexity_mono w (Nat.le_succ k)
        have h3 : wordComplexity w (k + 1) ≠ wordComplexity w k := fun heq ↦ h ⟨k, by omega, heq⟩
        omega
    have := hge n le_rfl; omega
  obtain ⟨k, _, hk⟩ := hex; have hinj := Set.injOn_of_ncard_image_eq
    (by rw [take_image_wordFactors w (Nat.le_succ k)]; exact hk.symm)
    (wordFactorsOfLength_finite w (k + 1))
  have hdet : ∀ a b, wordSlice w a k = wordSlice w b k →
      wordSlice w a (k + 1) = wordSlice w b (k + 1) := fun a b hab ↦
    hinj ⟨a, rfl⟩ ⟨b, rfl⟩ (by rw [wordSlice_take, wordSlice_take, Nat.min_eq_left (by omega), hab])
  have htail : ∀ {a b}, wordSlice w a k = wordSlice w b k → ∀ d, w (a + d) = w (b + d) := by
    intro a b hab d; have hstep : ∀ d, wordSlice w (a + d) k = wordSlice w (b + d) k := fun d ↦ by
      induction d with
      | zero => simpa using hab
      | succ d ih =>
        simpa only [wordSlice_drop, Nat.add_sub_cancel, Nat.add_assoc] using
          congrArg (List.drop 1) (hdet (a + d) (b + d) ih)
    have h1 := congrArg (fun l : List α ↦ l[0]?) (hdet (a + d) (b + d) (hstep d))
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      getElem_wordSlice, getElem_wordSlice, Nat.add_zero, Nat.add_zero] at h1
    exact Option.some.inj h1
  have : Finite (wordFactorsOfLength w k) := (wordFactorsOfLength_finite w k).to_subtype
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ ↦ (⟨wordSlice w i k, i, rfl⟩ : wordFactorsOfLength w k))
  wlog hlt : a < b generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm (by omega)
  refine ⟨b - a, by omega, a, fun i hi ↦ ?_⟩; have h := htail (congrArg Subtype.val hab_eq) (i - a)
  rw [show a + (i - a) = i by omega, show b + (i - a) = i + (b - a) by omega] at h; exact h.symm

/-- **Full biconditional Morse–Hedlund theorem (threshold form)**. -/
theorem morseHedlund_oneSided_iff_exists_le {α : Type*} [Finite α] (w : ℕ → α) :
    IsEventuallyPeriodicWord w ↔ ∃ n : ℕ, wordComplexity w n ≤ n :=
  ⟨fun ⟨p, hp, N, hper⟩ ↦ ⟨N + p, wordComplexity_le_of_eventuallyPeriodic hp hper (N + p)⟩,
    fun ⟨_, hn⟩ ↦ morseHedlund_eventuallyPeriodic_of_le w hn⟩

/-- **Full biconditional Morse–Hedlund theorem (bounded complexity form)**. -/
theorem morseHedlund_oneSided_iff_bounded {α : Type*} [Finite α] (w : ℕ → α) :
    IsEventuallyPeriodicWord w ↔ ∃ B : ℕ, ∀ m : ℕ, wordComplexity w m ≤ B :=
  ⟨fun ⟨p, hp, N, hper⟩ ↦ ⟨N + p, wordComplexity_le_of_eventuallyPeriodic hp hper⟩,
    fun ⟨B, hB⟩ ↦ (morseHedlund_oneSided_iff_exists_le w).mpr ⟨B, hB B⟩⟩

/-- Global `C`-balance of a one-sided word `w : ℕ → α`. -/
def IsBalancedWord {α : Type*} [DecidableEq α] (w : ℕ → α) (C : ℕ) : Prop :=
  ∀ (a : α) (n i j : ℕ), ((wordSlice w i n).count a : ℤ) - ((wordSlice w j n).count a : ℤ) ≤ C

theorem isBalancedWord_def {α : Type*} [DecidableEq α] (w : ℕ → α) (C : ℕ) :
    IsBalancedWord w C = ∀ (a : α) (n i j : ℕ),
      ((wordSlice w i n).count a : ℤ) - ((wordSlice w j n).count a : ℤ) ≤ C := by rfl

@[simp, grind =] theorem isBalancedWord_iff {α : Type*} [DecidableEq α] {w : ℕ → α} {C : ℕ} :
    IsBalancedWord w C ↔ ∀ (a : α) (n i j : ℕ),
      ((wordSlice w i n).count a : ℤ) - ((wordSlice w j n).count a : ℤ) ≤ C := by rfl

/-- Sturmian one-sided word predicate `p_w(n) = n + 1`. -/
def IsSturmianWord {α : Type*} (w : ℕ → α) : Prop := ∀ n : ℕ, wordComplexity w n = n + 1

theorem isSturmianWord_def {α : Type*} (w : ℕ → α) :
    IsSturmianWord w = (∀ n : ℕ, wordComplexity w n = n + 1) := by rfl

@[simp, grind =] theorem isSturmianWord_iff {α : Type*} {w : ℕ → α} :
    IsSturmianWord w ↔ ∀ n : ℕ, wordComplexity w n = n + 1 := by rfl

/-- Lower mechanical circle-rotation coding on `{a, b}` (`a ≠ b`). -/
def IsLowerMechanicalWord {α : Type*} (w : ℕ → α) (a b : α) (x α₀ : ℝ) : Prop :=
  a ≠ b ∧ ∀ n : ℕ, (w n = a ↔ Int.fract (x + (n : ℝ) * α₀) < 1 - α₀) ∧
    (w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀))

theorem isLowerMechanicalWord_def {α : Type*} (w : ℕ → α) (a b : α) (x α₀ : ℝ) :
    IsLowerMechanicalWord w a b x α₀ = (a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ Int.fract (x + (n : ℝ) * α₀) < 1 - α₀) ∧
      (w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀))) := by rfl

@[simp, grind =] theorem isLowerMechanicalWord_iff {α : Type*} {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} : IsLowerMechanicalWord w a b x α₀ ↔ a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ Int.fract (x + (n : ℝ) * α₀) < 1 - α₀) ∧
      (w n = b ↔ 1 - α₀ ≤ Int.fract (x + (n : ℝ) * α₀)) := by rfl

/-- Upper mechanical circle-rotation coding on `{a, b}` (`a ≠ b`). -/
def IsUpperMechanicalWord {α : Type*} (w : ℕ → α) (a b : α) (x α₀ : ℝ) : Prop :=
  a ≠ b ∧ ∀ n : ℕ,
    (w n = a ↔ 0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ∧
    (w n = b ↔ Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀))

theorem isUpperMechanicalWord_def {α : Type*} (w : ℕ → α) (a b : α) (x α₀ : ℝ) :
    IsUpperMechanicalWord w a b x α₀ = (a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ 0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ∧
      (w n = b ↔ Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀))) := by
  rfl

@[simp, grind =] theorem isUpperMechanicalWord_iff {α : Type*} {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} : IsUpperMechanicalWord w a b x α₀ ↔ a ≠ b ∧ ∀ n : ℕ,
      (w n = a ↔ 0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ∧
      (w n = b ↔ Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀)) := by
  rfl

private lemma floor_add_step {u α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) :
    ⌊u + α₀⌋ - ⌊u⌋ = if 1 - α₀ ≤ Int.fract u then 1 else 0 := by
  have hf0 := Int.fract_nonneg u; have hf1 := Int.fract_lt_one u; have hu := Int.floor_add_fract u
  split_ifs with h
  · have : ⌊u + α₀⌋ = ⌊u⌋ + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  · push Not at h; have : ⌊u + α₀⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩; omega

private lemma count_wordSlice_succ {α : Type*} [DecidableEq α] (w : ℕ → α) (b : α) (i n : ℕ) :
    (wordSlice w i (n + 1)).count b =
      (wordSlice w i n).count b + if w (i + n) = b then 1 else 0 := by
  rw [wordSlice_add, wordSlice_one, List.count_append, List.count_singleton]; simp [beq_iff_eq]

/-- Telescoping floor formula for letter-$b$ counts in a lower mechanical word. -/
theorem count_wordSlice_lower {α : Type*} [DecidableEq α] {w : ℕ → α} {a b : α} {x α₀ : ℝ}
    (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hw : IsLowerMechanicalWord w a b x α₀) (i n : ℕ) :
    ((wordSlice w i n).count b : ℤ) = ⌊x + ((i + n : ℕ) : ℝ) * α₀⌋ - ⌊x + (i : ℝ) * α₀⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_wordSlice_succ, Nat.cast_add, ih, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      show x + ((i + (n + 1) : ℕ) : ℝ) * α₀ = (x + ((i + n : ℕ) : ℝ) * α₀) + α₀ by push_cast; ring]
    have hstep := floor_add_step (u := x + ((i + n : ℕ) : ℝ) * α₀) hα0 hα1
    have hiff := ((isLowerMechanicalWord_iff.mp hw).2 (i + n)).2
    have hcast : (if w (i + n) = b then (1 : ℤ) else 0) =
        if 1 - α₀ ≤ Int.fract (x + ((i + n : ℕ) : ℝ) * α₀) then 1 else 0 := by
      split_ifs with hb h1 h2 <;>
        first | rfl | exact absurd (hiff.mp hb) h1 | exact absurd (hiff.mpr h2) hb
    rw [hcast, ← hstep]; ring

/-- Mirror duality between upper and lower mechanical codings. -/
theorem isUpperMechanicalWord_iff_isLowerMechanicalWord {α : Type*} {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) :
    IsUpperMechanicalWord w a b x α₀ ↔ IsLowerMechanicalWord w b a (-x) (1 - α₀) := by
  rw [isUpperMechanicalWord_iff, isLowerMechanicalWord_iff]
  have hpt : ∀ n : ℕ, ((0 < Int.fract (x + (n : ℝ) * α₀) ∧ Int.fract (x + (n : ℝ) * α₀) ≤ 1 - α₀) ↔
      1 - (1 - α₀) ≤ Int.fract (-x + (n : ℝ) * (1 - α₀))) ∧
      ((Int.fract (x + (n : ℝ) * α₀) = 0 ∨ 1 - α₀ < Int.fract (x + (n : ℝ) * α₀)) ↔
      Int.fract (-x + (n : ℝ) * (1 - α₀)) < 1 - (1 - α₀)) := fun n ↦ by
    have hf0 := Int.fract_nonneg (x + (n : ℝ) * α₀); have hf1 := Int.fract_lt_one (x + (n : ℝ) * α₀)
    have hsh : Int.fract (-x + (n : ℝ) * (1 - α₀)) = Int.fract (-(x + (n : ℝ) * α₀)) := by
      rw [show -x + (n : ℝ) * (1 - α₀) = -(x + (n : ℝ) * α₀) + ((n : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast]
    rw [hsh]; by_cases h0 : Int.fract (x + (n : ℝ) * α₀) = 0
    · rw [Int.fract_neg_eq_zero.mpr h0]
      exact ⟨⟨fun h ↦ absurd h0 h.1.ne', fun h ↦ by linarith⟩,
        ⟨fun _ ↦ by linarith, fun _ ↦ Or.inl h0⟩⟩
    · rw [Int.fract_neg h0]
      have hpos : 0 < Int.fract (x + (n : ℝ) * α₀) := lt_of_le_of_ne hf0 (Ne.symm h0)
      exact ⟨⟨fun h ↦ by linarith, fun h ↦ ⟨hpos, by linarith⟩⟩,
        ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1 h0) (fun h2 ↦ by linarith),
          fun h ↦ Or.inr (by linarith)⟩⟩
  exact ⟨fun ⟨hab, h⟩ ↦ ⟨hab.symm, fun n ↦ ⟨(h n).2.trans (hpt n).2, (h n).1.trans (hpt n).1⟩⟩,
    fun ⟨hba, h⟩ ↦ ⟨hba.symm, fun n ↦ ⟨(h n).2.trans (hpt n).1.symm, (h n).1.trans (hpt n).2.symm⟩⟩⟩

private lemma count_add_count_of_binary {α : Type*} [DecidableEq α] {w : ℕ → α} {a b : α}
    (hab : a ≠ b) (hrange : ∀ n, w n = a ∨ w n = b) (i n : ℕ) :
    (wordSlice w i n).count a + (wordSlice w i n).count b = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [count_wordSlice_succ, count_wordSlice_succ]
    rcases hrange (i + n) with ha | hb'
    · simp [ha, hab]; omega
    · simp [hb', hab.symm]; omega

/-- Telescoping ceiling formula for letter-$b$ counts in an upper mechanical word. -/
theorem count_wordSlice_upper {α : Type*} [DecidableEq α] {w : ℕ → α} {a b : α} {x α₀ : ℝ}
    (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hw : IsUpperMechanicalWord w a b x α₀) (i n : ℕ) :
    ((wordSlice w i n).count b : ℤ) = ⌈x + ((i + n : ℕ) : ℝ) * α₀⌉ - ⌈x + (i : ℝ) * α₀⌉ := by
  have hlow := (isUpperMechanicalWord_iff_isLowerMechanicalWord hα0).mp hw
  have hca := count_wordSlice_lower (by linarith) (by linarith) hlow i n
  have hrg : ∀ k, w k = a ∨ w k = b := fun k ↦
    if h : Int.fract (-x + (k : ℝ) * (1 - α₀)) < 1 - (1 - α₀)
    then Or.inr (((isLowerMechanicalWord_iff.mp hlow).2 k).1.mpr h)
    else Or.inl (((isLowerMechanicalWord_iff.mp hlow).2 k).2.mpr (not_lt.mp h))
  have hsum := count_add_count_of_binary (isUpperMechanicalWord_iff.mp hw).1 hrg i n
  have hfl : ∀ k : ℕ, ⌊-x + (k : ℝ) * (1 - α₀)⌋ = (k : ℤ) - ⌈x + (k : ℝ) * α₀⌉ := fun k ↦ by
    rw [show -x + (k : ℝ) * (1 - α₀) = -(x + (k : ℝ) * α₀) + ((k : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast, Int.floor_neg]; ring
  rw [hfl (i + n), hfl i] at hca; omega

private lemma isBalancedWord_of_binary_b {α : Type*} [DecidableEq α] {w : ℕ → α} {a b : α}
    (hab : a ≠ b) (hrange : ∀ n, w n = a ∨ w n = b)
    (hb : ∀ n i j, ((wordSlice w i n).count b : ℤ) - ((wordSlice w j n).count b : ℤ) ≤ 1) :
    IsBalancedWord w 1 := fun c n i j ↦ by
  by_cases hcb : c = b
  · exact hcb ▸ hb n i j
  · by_cases hca : c = a
    · subst hca; have := count_add_count_of_binary hab hrange i n
      have := count_add_count_of_binary hab hrange j n; have := hb n j i; omega
    · have hz : ∀ k, (wordSlice w k n).count c = 0 := fun k ↦
        List.count_eq_zero.mpr fun hc ↦ by
          obtain ⟨idx, _, hval⟩ := List.mem_iff_getElem.mp hc; rw [getElem_wordSlice] at hval
          exact (hrange (k + idx)).elim (fun ha ↦ hca (hval.symm.trans ha))
            (fun hb' ↦ hcb (hval.symm.trans hb'))
      simp [hz]

/-- Every lower mechanical word with slope $\alpha_0 \in (0, 1)$ is $1$-balanced. -/
theorem isBalancedWord_of_lowerMechanical {α : Type*} [DecidableEq α] {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hw : IsLowerMechanicalWord w a b x α₀) :
    IsBalancedWord w 1 := by
  have hlow := isLowerMechanicalWord_iff.mp hw
  refine isBalancedWord_of_binary_b hlow.1 (fun n ↦
    if h : Int.fract (x + (n : ℝ) * α₀) < 1 - α₀ then Or.inl ((hlow.2 n).1.mpr h)
    else Or.inr ((hlow.2 n).2.mpr (not_lt.mp h))) fun n i j ↦ ?_
  rw [count_wordSlice_lower hα0 hα1 hw i n, count_wordSlice_lower hα0 hα1 hw j n]
  have hbd : ∀ k : ℕ, (n : ℝ) * α₀ - 1 < (⌊x + ((k + n : ℕ) : ℝ) * α₀⌋ : ℝ) - ⌊x + (k : ℝ) * α₀⌋ ∧
      (⌊x + ((k + n : ℕ) : ℝ) * α₀⌋ : ℝ) - ⌊x + (k : ℝ) * α₀⌋ < (n : ℝ) * α₀ + 1 := fun k ↦ by
    have : x + ((k + n : ℕ) : ℝ) * α₀ = x + (k : ℝ) * α₀ + (n : ℝ) * α₀ := by push_cast; ring
    have h1 := Int.floor_le (x + (k : ℝ) * α₀); have h2 := Int.lt_floor_add_one (x + (k : ℝ) * α₀)
    have h3 := Int.floor_le (x + ((k + n : ℕ) : ℝ) * α₀)
    have h4 := Int.lt_floor_add_one (x + ((k + n : ℕ) : ℝ) * α₀); exact ⟨by linarith, by linarith⟩
  have hlt : ((⌊x + ((i + n : ℕ) : ℝ) * α₀⌋ - ⌊x + (i : ℝ) * α₀⌋ -
      (⌊x + ((j + n : ℕ) : ℝ) * α₀⌋ - ⌊x + (j : ℝ) * α₀⌋) : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
    simp only [Int.cast_sub, Int.cast_ofNat]; linarith [(hbd i).2, (hbd j).1]
  have := Int.cast_lt (R := ℝ).mp hlt; omega

/-- Every upper mechanical word with slope $\alpha_0 \in (0, 1)$ is $1$-balanced. -/
theorem isBalancedWord_of_upperMechanical {α : Type*} [DecidableEq α] {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hw : IsUpperMechanicalWord w a b x α₀) :
    IsBalancedWord w 1 :=
  isBalancedWord_of_lowerMechanical (by linarith) (by linarith)
    ((isUpperMechanicalWord_iff_isLowerMechanicalWord hα0).mp hw)

private lemma addCircle_natCast_mul (α₀ : ℝ) (k : ℕ) :
    (((k : ℝ) * α₀ : ℝ) : AddCircle (1 : ℝ)) = k • (α₀ : AddCircle (1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, QuotientAddGroup.mk_add, ih, add_nsmul, one_nsmul]

/-- Irrational circle-rotation forward orbit density in `AddCircle (1 : ℝ)`. -/
theorem dense_addCircle_orbit_of_irrational {α₀ : ℝ} (hirr : Irrational α₀) (x : ℝ) :
    Dense (Set.range fun n : ℕ ↦
      ((x : AddCircle (1 : ℝ)) + n • (α₀ : AddCircle (1 : ℝ)))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; let α : AddCircle (1 : ℝ) := (α₀ : AddCircle (1 : ℝ))
  have hdenseZ : DenseRange (fun k : ℤ ↦ k • α) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa only [div_one] using hirr)
  let S : Set (AddCircle (1 : ℝ)) := Set.range fun n : ℕ ↦ n • α
  let K : Set (AddCircle (1 : ℝ)) := closure S
  have haddK : ∀ y ∈ K, ∀ z ∈ K, y + z ∈ K := fun y hy z hz ↦ by
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_add
      ⟨(y, z), by rw [closure_prod_eq]; exact ⟨hy, hz⟩, rfl⟩)
    rintro _ ⟨⟨_, _⟩, ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, rfl⟩; exact ⟨m + n, add_nsmul α m n⟩
  have hcoe_int : ∀ m : ℤ, ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := fun m ↦ by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩
  have hneg : -α ∈ K := by
    rw [mem_closure_iff]; intro U hU hmemU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_quotient_mk') (-α₀)
      (by change ((-α₀ : ℝ) : AddCircle (1 : ℝ)) ∈ U; rwa [QuotientAddGroup.mk_neg])
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); have hNpos : 0 < N := by
      have hpos : (0 : ℝ) < 1 / ε := by positivity
      exact_mod_cast lt_trans hpos hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos; let bucket : Fin (N + 1) → Fin N := fun k ↦
      ⟨⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * α₀)⌋.toNat, by
        have hfl : ⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * α₀)⌋ < N :=
          Int.floor_lt.mpr (by
            simp only [Int.cast_natCast]; nlinarith [Int.fract_lt_one ((k.1 : ℝ) * α₀)])
        have hnn : 0 ≤ ⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * α₀)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hN0.le (Int.fract_nonneg _))
        omega⟩
    obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hbeq.symm (by have := Fin.val_ne_of_ne hij; omega)
    have hfeq : ⌊(N : ℝ) * Int.fract ((i.1 : ℝ) * α₀)⌋ =
        ⌊(N : ℝ) * Int.fract ((j.1 : ℝ) * α₀)⌋ := by
      have h1 := Int.floor_nonneg.mpr (mul_nonneg hN0.le (Int.fract_nonneg ((i.1 : ℝ) * α₀)))
      have h2 := Int.floor_nonneg.mpr (mul_nonneg hN0.le (Int.fract_nonneg ((j.1 : ℝ) * α₀)))
      have h3 := congrArg Fin.val hbeq; dsimp only [bucket] at h3; omega
    let r : ℝ := Int.fract ((j.1 : ℝ) * α₀) - Int.fract ((i.1 : ℝ) * α₀)
    have hr_abs : |r| < ε := by
      have hi1 := Int.floor_le ((N : ℝ) * Int.fract ((i.1 : ℝ) * α₀))
      have hi2 := Int.lt_floor_add_one ((N : ℝ) * Int.fract ((i.1 : ℝ) * α₀))
      have hj1 := Int.floor_le ((N : ℝ) * Int.fract ((j.1 : ℝ) * α₀))
      have hj2 := Int.lt_floor_add_one ((N : ℝ) * Int.fract ((j.1 : ℝ) * α₀))
      rw [← hfeq] at hj1 hj2; have hNr : (N : ℝ) * |r| < 1 := by
        rw [← abs_of_pos hN0, ← abs_mul, abs_lt]; exact ⟨by nlinarith, by nlinarith⟩
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN; nlinarith
    have hcoe_eq : ((r - α₀ : ℝ) : AddCircle (1 : ℝ)) = (j.1 - i.1 - 1) • α := by
      have hfr_coe : ∀ u : ℝ, ((Int.fract u : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) :=
        fun u ↦ by rw [Int.fract, QuotientAddGroup.mk_sub, hcoe_int, sub_zero]
      have hstep : ((r - α₀ : ℝ) : AddCircle (1 : ℝ)) = j.1 • α - i.1 • α - α := by
        simp only [r, QuotientAddGroup.mk_sub, hfr_coe, addCircle_natCast_mul, α]
      have hji : (j.1 - i.1 - 1) • α + α + i.1 • α = j.1 • α := by
        calc (j.1 - i.1 - 1) • α + α + i.1 • α
            = (j.1 - i.1 - 1) • α + 1 • α + i.1 • α := by rw [one_nsmul]
          _ = (j.1 - i.1 - 1 + 1 + i.1) • α := by rw [add_nsmul, add_nsmul]
          _ = j.1 • α := by congr 1; omega
      rw [hstep, ← hji]; abel
    exact ⟨(j.1 - i.1 - 1) • α,
      hcoe_eq ▸ hball (by simpa [Real.dist_eq, sub_neg_eq_add] using hr_abs),
      ⟨j.1 - i.1 - 1, rfl⟩⟩
  have hZ : Set.range (fun k : ℤ ↦ k • α) ⊆ K := by
    rintro _ ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact subset_closure ⟨0, by simp⟩
    | succ n ih =>
      dsimp only at ih ⊢; rw [add_zsmul, one_zsmul]
      exact haddK _ ih α (subset_closure ⟨1, by simp⟩)
    | pred n ih =>
      dsimp only at ih ⊢; rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul]; exact haddK _ ih (-α) hneg
  have heq : (Set.range fun n : ℕ ↦ ((x : AddCircle (1 : ℝ)) + n • α)) =
      (Homeomorph.addLeft (x : AddCircle (1 : ℝ))) '' S := by
    ext y; simp only [Set.mem_range, Set.mem_image, S]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n • α, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩
  rw [heq]; exact (Homeomorph.addLeft (x : AddCircle (1 : ℝ))).surjective.denseRange.dense_image
    (Homeomorph.addLeft (x : AddCircle (1 : ℝ))).continuous
    (fun y ↦ closure_minimal hZ isClosed_closure (hdenseZ y))

/-- Lower mechanical words with irrational slope $\alpha_0 \in (0, 1)$ are aperiodic. -/
theorem not_isEventuallyPeriodicWord_of_lowerMechanical {α : Type*} {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hirr : Irrational α₀)
    (hw : IsLowerMechanicalWord w a b x α₀) : ¬ IsEventuallyPeriodicWord w := by
  rintro ⟨p, hp, N, hper⟩; have hlow := isLowerMechanicalWord_iff.mp hw
  have hirr_p : Irrational ((p : ℝ) * α₀) := fun ⟨q, hq⟩ ↦
    hirr ⟨q / p, by push_cast; field_simp [(Nat.cast_pos.mpr hp).ne']; linarith⟩
  have hdense := dense_addCircle_orbit_of_irrational hirr_p (x + (N : ℝ) * α₀)
  have hhit : ∀ {c₁ c₂ : ℝ}, 0 ≤ c₁ → c₁ < c₂ → c₂ ≤ 1 →
      ∃ k : ℕ, c₁ < Int.fract (x + ((N + k * p : ℕ) : ℝ) * α₀) ∧
        Int.fract (x + ((N + k * p : ℕ) : ℝ) * α₀) < c₂ := by
    intro c₁ c₂ hc1 hlt hc2; let V : Set (AddCircle (1 : ℝ)) :=
      { z | ∀ r : ℝ, (r : AddCircle (1 : ℝ)) = z → c₁ < Int.fract r ∧ Int.fract r < c₂ }
    have hfr_eq : ∀ {r₁ r₂ : ℝ}, (r₁ : AddCircle (1 : ℝ)) = (r₂ : AddCircle (1 : ℝ)) →
        Int.fract r₁ = Int.fract r₂ := fun {r₁ r₂} h ↦ by
      obtain ⟨m, hm⟩ := QuotientAddGroup.eq.mp h
      have : r₂ = r₁ + (m : ℤ) := by simp only [zsmul_eq_mul, mul_one] at hm; linarith
      rw [this, Int.fract_add_intCast]
    have hVopen : IsOpen V := by
      rw [isOpen_coinduced, Metric.isOpen_iff]; intro r hr; have hmem := hr r rfl
      refine ⟨min (Int.fract r - c₁) (c₂ - Int.fract r), lt_min (by linarith) (by linarith),
        fun t ht r' hr' ↦ ?_⟩
      rw [hfr_eq hr']; have hdist : |t - r| < min (Int.fract r - c₁) (c₂ - Int.fract r) := by
        simpa [Real.dist_eq] using ht
      have hd1 := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
      have hd2 := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2
      have hfl : ⌊t⌋ = ⌊r⌋ := Int.floor_eq_iff.mpr
        ⟨by linarith [Int.floor_add_fract r], by linarith [Int.floor_add_fract r]⟩
      have hft : Int.fract t = Int.fract r + (t - r) := by simp only [Int.fract, hfl]; ring
      rw [hft]; exact ⟨by linarith, by linarith⟩
    have hVne : V.Nonempty := ⟨(((c₁ + c₂) / 2 : ℝ) : AddCircle (1 : ℝ)), fun r hr ↦ by
      rw [hfr_eq hr, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨by linarith, by linarith⟩⟩
    obtain ⟨_, hmemV, k, hk⟩ := hdense.inter_open_nonempty V hVopen hVne
    refine ⟨k, hmemV (x + ((N + k * p : ℕ) : ℝ) * α₀) ?_⟩
    rw [← hk, show x + ((N + k * p : ℕ) : ℝ) * α₀ = (x + (N : ℝ) * α₀) + (k : ℝ) * ((p : ℝ) * α₀) by
      push_cast; ring, QuotientAddGroup.mk_add, addCircle_natCast_mul]
  obtain ⟨k₁, _, hk1⟩ := hhit le_rfl (by linarith : (0 : ℝ) < 1 - α₀) (by linarith)
  obtain ⟨k₂, hk2, _⟩ := hhit (by linarith : 0 ≤ 1 - α₀) (by linarith : 1 - α₀ < 1) le_rfl
  exact hlow.1
    (((periodic_tail_add_mul hper k₁ N le_rfl).symm.trans ((hlow.2 _).1.mpr hk1)).symm.trans
    ((periodic_tail_add_mul hper k₂ N le_rfl).symm.trans ((hlow.2 _).2.mpr hk2.le)))

/-- Upper mechanical words with irrational slope $\alpha_0 \in (0, 1)$ are aperiodic. -/
theorem not_isEventuallyPeriodicWord_of_upperMechanical {α : Type*} {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hirr : Irrational α₀)
    (hw : IsUpperMechanicalWord w a b x α₀) : ¬ IsEventuallyPeriodicWord w :=
  not_isEventuallyPeriodicWord_of_lowerMechanical (by linarith) (by linarith)
    (by have := hirr.neg.ratCast_add (1 : ℚ); simpa [sub_eq_add_neg] using this)
    ((isUpperMechanicalWord_iff_isLowerMechanicalWord hα0).mp hw)

private lemma wordComplexity_le_add_one_of_lowerMechanical {α : Type*} {w : ℕ → α} {a b : α}
    {x α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hw : IsLowerMechanicalWord w a b x α₀) (n : ℕ) :
    wordComplexity w n ≤ n + 1 := by
  classical
  have hlow := isLowerMechanicalWord_iff.mp hw
  let F : ℝ → Finset (Fin n) := fun y ↦
    Finset.univ.filter fun m : Fin n ↦ 1 - Int.fract (((m.1 + 1 : ℕ) : ℝ) * α₀) ≤ y
  let idx : ℕ → Fin (n + 1) := fun i ↦
    ⟨(F (Int.fract (x + (i : ℝ) * α₀))).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Finset.card_fin n))⟩
  have hdet : ∀ i j, idx i = idx j → wordSlice w i n = wordSlice w j n := fun i j h ↦ by
    have hcard : (F (Int.fract (x + (i : ℝ) * α₀))).card =
        (F (Int.fract (x + (j : ℝ) * α₀))).card := congrArg Fin.val h
    have hsubF : ∀ {y₁ y₂}, y₁ ≤ y₂ → F y₁ ⊆ F y₂ := fun hle m hm ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm.trans hle
    have hFeq : F (Int.fract (x + (i : ℝ) * α₀)) = F (Int.fract (x + (j : ℝ) * α₀)) :=
      (le_total _ _).elim (fun hle ↦ Finset.eq_of_subset_of_card_le (hsubF hle) hcard.ge)
        (fun hle ↦ (Finset.eq_of_subset_of_card_le (hsubF hle) hcard.le).symm)
    have hfl : ∀ k ≤ n, ⌊Int.fract (x + (i : ℝ) * α₀) + (k : ℝ) * α₀⌋ =
        ⌊Int.fract (x + (j : ℝ) * α₀) + (k : ℝ) * α₀⌋ := fun k hk ↦ by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
      | succ m =>
        have hmem : (1 - Int.fract (((m + 1 : ℕ) : ℝ) * α₀) ≤ Int.fract (x + (i : ℝ) * α₀)) ↔
            (1 - Int.fract (((m + 1 : ℕ) : ℝ) * α₀) ≤ Int.fract (x + (j : ℝ) * α₀)) := by
          simpa [F] using Finset.ext_iff.mp hFeq ⟨m, by omega⟩
        have hv : ∀ y : ℝ, 0 ≤ y → y < 1 → ⌊y + ((m + 1 : ℕ) : ℝ) * α₀⌋ =
            ⌊((m + 1 : ℕ) : ℝ) * α₀⌋ +
              if 1 - Int.fract (((m + 1 : ℕ) : ℝ) * α₀) ≤ y then 1 else 0 := fun y hy0 hy1 ↦ by
          have hf0 := Int.fract_nonneg (((m + 1 : ℕ) : ℝ) * α₀)
          have hf1 := Int.fract_lt_one (((m + 1 : ℕ) : ℝ) * α₀)
          have huf := Int.floor_add_fract (((m + 1 : ℕ) : ℝ) * α₀)
          split_ifs with hlt
          · exact Int.floor_eq_iff.mpr ⟨by simp only [Int.cast_add, Int.cast_one]; linarith,
              by simp only [Int.cast_add, Int.cast_one]; linarith⟩
          · push Not at hlt; rw [add_zero]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        rw [hv _ (Int.fract_nonneg _) (Int.fract_lt_one _),
          hv _ (Int.fract_nonneg _) (Int.fract_lt_one _)]; simp only [hmem]
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    rw [length_wordSlice] at hk; rw [getElem_wordSlice, getElem_wordSlice]
    have hcnt : ∀ r, (if w (r + k) = b then (1 : ℤ) else 0) =
        ⌊Int.fract (x + (r : ℝ) * α₀) + ((k + 1 : ℕ) : ℝ) * α₀⌋ -
          ⌊Int.fract (x + (r : ℝ) * α₀) + (k : ℝ) * α₀⌋ := fun r ↦ by
      have h1 := count_wordSlice_lower hα0 hα1 hw r (k + 1)
      have h2 := count_wordSlice_lower hα0 hα1 hw r k
      rw [count_wordSlice_succ, Nat.cast_add, h2, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h1
      have hsh : ∀ m : ℕ, ⌊x + ((r + m : ℕ) : ℝ) * α₀⌋ =
          ⌊Int.fract (x + (r : ℝ) * α₀) + (m : ℝ) * α₀⌋ + ⌊x + (r : ℝ) * α₀⌋ := fun m ↦ by
        rw [show x + ((r + m : ℕ) : ℝ) * α₀ =
          (Int.fract (x + (r : ℝ) * α₀) + (m : ℝ) * α₀) + (⌊x + (r : ℝ) * α₀⌋ : ℝ) by
            have := Int.floor_add_fract (x + (r : ℝ) * α₀); push_cast; linarith,
          Int.floor_add_intCast]
      rw [hsh (k + 1), hsh k] at h1; simp only [add_sub_cancel_right] at h1
      exact eq_sub_of_add_eq' h1
    have hbeq : w (i + k) = b ↔ w (j + k) = b := by
      have hi1 := hcnt i; rw [hfl (k + 1) (by omega), hfl k (by omega), ← hcnt j] at hi1
      by_cases h1 : w (i + k) = b <;> by_cases h2 : w (j + k) = b <;> simp [h1, h2] at hi1 ⊢
    have hrg : ∀ r, w r = a ∨ w r = b := fun r ↦
      if hc : Int.fract (x + (r : ℝ) * α₀) < 1 - α₀ then Or.inl ((hlow.2 r).1.mpr hc)
      else Or.inr ((hlow.2 r).2.mpr (not_lt.mp hc))
    rcases hrg (i + k) with h1 | h1 <;> rcases hrg (j + k) with h2 | h2
    · rw [h1, h2]
    · exact absurd (hbeq.mpr h2) (by rw [h1]; exact hlow.1)
    · exact absurd (hbeq.mp h1) (by rw [h2]; exact hlow.1)
    · rw [h1, h2]
  rw [wordComplexity_def]; let g : Fin (n + 1) → List α := fun c ↦
    if h : ∃ i : ℕ, idx i = c then wordSlice w h.choose n else []
  have hsub : wordFactorsOfLength w n ⊆ g '' Set.univ := by
    rintro _ ⟨i, rfl⟩; refine ⟨idx i, Set.mem_univ _, ?_⟩
    dsimp only [g]; split_ifs with hex
    · exact hdet hex.choose i hex.choose_spec
    · exact absurd ⟨i, rfl⟩ hex
  calc (wordFactorsOfLength w n).ncard
      ≤ (g '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (Fin (n + 1))).ncard := Set.ncard_image_le Set.finite_univ
    _ = n + 1 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Converse Sturmian rotation-coding theorem**: every lower or upper mechanical word with
irrational slope $\alpha_0 \in (0, 1)$ over a finite alphabet is Sturmian. -/
theorem isSturmianWord_of_mechanical {α : Type*} [Finite α] {w : ℕ → α} {a b : α} {x α₀ : ℝ}
    (hα0 : 0 < α₀) (hα1 : α₀ < 1) (hirr : Irrational α₀)
    (hw : IsLowerMechanicalWord w a b x α₀ ∨ IsUpperMechanicalWord w a b x α₀) :
    IsSturmianWord w := fun n ↦ by
  have hnot_ep : ¬ IsEventuallyPeriodicWord w := hw.elim
    (not_isEventuallyPeriodicWord_of_lowerMechanical hα0 hα1 hirr)
    (not_isEventuallyPeriodicWord_of_upperMechanical hα0 hα1 hirr)
  have hlo : n + 1 ≤ wordComplexity w n := by
    by_contra! hlt; exact hnot_ep (morseHedlund_eventuallyPeriodic_of_le w (Nat.le_of_lt_succ hlt))
  have hhi : wordComplexity w n ≤ n + 1 := hw.elim
    (fun hl ↦ wordComplexity_le_add_one_of_lowerMechanical hα0 hα1 hl n)
    (fun hu ↦ wordComplexity_le_add_one_of_lowerMechanical (by linarith) (by linarith)
      ((isUpperMechanicalWord_iff_isLowerMechanicalWord hα0).mp hu) n)
  exact le_antisymm hhi hlo

/-- Every binary, $1$-balanced, aperiodic one-sided word over `{a, b}` (`a ≠ b`) is a lower or
upper mechanical coding with an irrational slope $\alpha_0 \in (0, 1)$. -/
theorem exists_mechanical_of_balanced_aperiodic {α : Type*} [DecidableEq α] {w : ℕ → α}
    {a b : α} (hab : a ≠ b) (hrg : ∀ n, w n = a ∨ w n = b)
    (hbal : IsBalancedWord w 1) (hnot_ep : ¬ IsEventuallyPeriodicWord w) :
    ∃ (x α₀ : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ Irrational α₀ ∧
      (IsLowerMechanicalWord w a b x α₀ ∨ IsUpperMechanicalWord w a b x α₀) := by
  classical
  let c : ℕ → ℕ → ℕ := fun i n ↦ (wordSlice w i n).count b
  have hc_add : ∀ i m n, c i (m + n) = c i m + c (i + m) n := fun i m n ↦ by
    simp only [c, wordSlice_add, List.count_append]
  have hc_one : ∀ i, c i 1 = if w i = b then 1 else 0 := fun i ↦ by
    simp only [c, wordSlice_one, List.count_singleton, beq_iff_eq]
  have hc_bal : ∀ n i j, c i n ≤ c j n + 1 := fun n i j ↦ by
    have := (isBalancedWord_iff.mp hbal) b n i j; dsimp only [c]; omega
  let lo : ℕ → ℕ := fun n ↦ Nat.find (⟨c 0 n, 0, rfl⟩ : ∃ k, ∃ i, c i n = k)
  have hlo_bd : ∀ n i, lo n ≤ c i n ∧ c i n ≤ lo n + 1 := fun n i ↦ by
    obtain ⟨j, hj⟩ := Nat.find_spec (⟨c 0 n, 0, rfl⟩ : ∃ k, ∃ i, c i n = k)
    have h1 : lo n ≤ c i n := Nat.find_min' (⟨c 0 n, 0, rfl⟩ : ∃ k, ∃ i, c i n = k) ⟨i, rfl⟩
    have h2 : c i n ≤ c j n + 1 := hc_bal n i j; have h3 : c j n = lo n := hj; omega
  have hc_mul : ∀ i n k, k * lo n ≤ c i (k * n) ∧ c i (k * n) ≤ k * (lo n + 1) := fun i n k ↦ by
    induction k generalizing i with
    | zero => simp [c]
    | succ k ih =>
      rw [show (k + 1) * n = n + k * n by ring, hc_add]
      have h1 := hlo_bd n i; have h2 := ih (i + n); exact ⟨by nlinarith, by nlinarith⟩
  let L : Set ℝ := { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = (lo n : ℝ) / n }
  have hL_bdd : ∀ {m : ℕ}, 0 < m → (lo m + 1 : ℝ) / m ∈ upperBounds L := by
    rintro m hm _ ⟨n, hn, rfl⟩; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)]
    have h1 := (hc_mul 0 n m).1; have h2 := (hc_mul 0 m n).2; rw [Nat.mul_comm n m] at h2
    exact_mod_cast (by linarith [le_trans h1 h2] : lo n * m ≤ (lo m + 1) * n)
  let α₀ : ℝ := sSup L
  have hα_bd : ∀ {n : ℕ}, 0 < n → (lo n : ℝ) ≤ (n : ℝ) * α₀ ∧ (n : ℝ) * α₀ ≤ lo n + 1 := by
    intro n hn; have hlo' : (lo n : ℝ) / n ≤ α₀ := le_csSup ⟨_, hL_bdd Nat.one_pos⟩ ⟨n, hn, rfl⟩
    have hhi' : α₀ ≤ (lo n + 1 : ℝ) / n :=
      csSup_le ⟨(lo 1 : ℝ) / (1 : ℕ), 1, Nat.one_pos, rfl⟩ (hL_bdd hn)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨((div_le_iff₀ hnR).mp hlo').trans_eq (mul_comm _ _),
      (mul_comm _ _).trans_le ((le_div_iff₀ hnR).mp hhi')⟩
  have hα0_le : 0 ≤ α₀ := by
    have := (hα_bd Nat.one_pos).1; simp only [Nat.cast_one, one_mul] at this
    exact le_trans (Nat.cast_nonneg _) this
  have hα1_le : α₀ ≤ 1 := by
    by_cases hlo1 : lo 1 = 0
    · simpa [hlo1] using (hα_bd Nat.one_pos).2
    · exfalso; apply hnot_ep
      refine isEventuallyPeriodicWord_iff.mpr ⟨1, Nat.one_pos, 0, fun n _ ↦ ?_⟩
      have hwb : ∀ k, w k = b := fun k ↦ by
        have hk := (hlo_bd 1 k).1; rw [hc_one] at hk; by_contra hne; simp [hne] at hk; omega
      rw [hwb (n + 1), hwb n]
  have hirr : Irrational α₀ := by
    rintro ⟨q, hq⟩; have hq0 : 0 ≤ q := by exact_mod_cast hq.symm ▸ hα0_le
    let p : ℕ := q.num.toNat; let d : ℕ := q.den; have hd : 0 < d := q.den_pos
    have hαeq : α₀ = (p : ℝ) / d := by
      rw [← hq, Rat.cast_def, show ((p : ℕ) : ℝ) = (q.num : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)]
    have hKd : ∀ r₀ K : ℕ, 0 < K → |(c r₀ (K * d) : ℤ) - (K * p : ℕ)| ≤ 1 := fun r₀ K hK ↦ by
      have hbd := hα_bd (Nat.mul_pos hK hd); rw [show ((K * d : ℕ) : ℝ) * α₀ = ((K * p : ℕ) : ℝ) by
        rw [hαeq]; push_cast; field_simp] at hbd
      have h1 : lo (K * d) ≤ K * p := by exact_mod_cast hbd.1
      have h2 : K * p ≤ lo (K * d) + 1 := by exact_mod_cast hbd.2
      have h3 := hlo_bd (K * d) r₀; rw [abs_le]; omega
    have hsum : ∀ r₀ K : ℕ, c r₀ (K * d) = ∑ k ∈ Finset.range K, c (r₀ + k * d) d := fun r₀ K ↦ by
      induction K with
      | zero => simp [c]
      | succ K ih => rw [Nat.add_mul, Nat.one_mul, hc_add, ih, Finset.sum_range_succ]
    have hmono : (∀ i, p ≤ c i d) ∨ (∀ i, c i d ≤ p) := by
      have hd1 := hα_bd hd; rw [show (d : ℝ) * α₀ = (p : ℝ) by rw [hαeq]; field_simp] at hd1
      have h1 : lo d ≤ p := by exact_mod_cast hd1.1
      have h2 : p ≤ lo d + 1 := by exact_mod_cast hd1.2
      exact (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl fun i ↦ h ▸ (hlo_bd d i).1)
        (fun h ↦ Or.inr fun i ↦ (hlo_bd d i).2.trans (by omega))
    have hres : ∀ r₀ : ℕ, ∃ M, ∀ k ≥ M, c (r₀ + k * d) d = p := fun r₀ ↦ by
      by_cases hex : ∃ k₁, c (r₀ + k₁ * d) d ≠ p
      · obtain ⟨k₁, hk₁⟩ := hex; refine ⟨k₁ + 1, fun k hk ↦ ?_⟩; by_contra hne
        have hK := hKd r₀ (k + 1) (Nat.succ_pos _); rw [hsum] at hK
        have hpair : ({k₁, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have h2 : (2 : ℤ) ≤ ∑ j ∈ Finset.range (k + 1), if j = k₁ ∨ j = k then 1 else 0 :=
          calc (2 : ℤ) = ∑ j ∈ ({k₁, k} : Finset ℕ), if j = k₁ ∨ j = k then 1 else 0 := by
                rw [Finset.sum_pair (by omega)]; simp
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦ by
                split_ifs <;> norm_num
        have hdiff : ∑ j ∈ Finset.range (k + 1), ((c (r₀ + j * d) d : ℤ) - p) =
            (∑ j ∈ Finset.range (k + 1), c (r₀ + j * d) d : ℕ) - ((k + 1) * p : ℕ) := by
          push_cast; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]; simp
        rcases hmono with hge | hle
        · have hlb : ∑ j ∈ Finset.range (k + 1), (if j = k₁ ∨ j = k then (1 : ℤ) else 0) ≤
              ∑ j ∈ Finset.range (k + 1), ((c (r₀ + j * d) d : ℤ) - p) :=
            Finset.sum_le_sum fun j _ ↦ by
              have := hge (r₀ + j * d); split_ifs with h
              · rcases h with rfl | rfl <;> omega
              · omega
          rw [abs_le] at hK; omega
        · have hub : ∑ j ∈ Finset.range (k + 1), (if j = k₁ ∨ j = k then (1 : ℤ) else 0) ≤
              ∑ j ∈ Finset.range (k + 1), ((p : ℤ) - c (r₀ + j * d) d) :=
            Finset.sum_le_sum fun j _ ↦ by
              have := hle (r₀ + j * d); split_ifs with h
              · rcases h with rfl | rfl <;> omega
              · omega
          have hneg : ∑ j ∈ Finset.range (k + 1), ((p : ℤ) - c (r₀ + j * d) d) =
              -(∑ j ∈ Finset.range (k + 1), ((c (r₀ + j * d) d : ℤ) - p)) := by
            rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring
          rw [abs_le] at hK; omega
      · push Not at hex; exact ⟨0, fun k _ ↦ hex k⟩
    choose M hM using hres; let B := (Finset.range d).sup M
    apply hnot_ep; refine isEventuallyPeriodicWord_iff.mpr ⟨d, hd, d * B, fun i hi ↦ ?_⟩
    have hci : ∀ j ≥ d * B, c j d = p := fun j hj ↦ by
      have hleM : M (j % d) ≤ j / d :=
        (Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt j hd))).trans
          ((Nat.le_div_iff_mul_le hd).mpr (by linarith))
      simpa [show j % d + j / d * d = j by linarith [Nat.div_add_mod j d]] using
        hM (j % d) (j / d) hleM
    have h1 := hc_add i 1 d; have h2 := hc_add i d 1; rw [Nat.add_comm 1 d] at h1
    have hc1 : c (i + d) 1 = c i 1 := by
      have ha1 := hci i hi; have ha2 := hci (i + 1) (by omega); omega
    rw [hc_one, hc_one] at hc1
    rcases hrg (i + d) with h1' | h1' <;> rcases hrg i with h2' | h2'
    · rw [h1', h2']
    · simp [h1', h2', hab] at hc1
    · simp [h1', h2', hab] at hc1
    · rw [h1', h2']
  have hα0 : 0 < α₀ := lt_of_le_of_ne hα0_le fun h ↦ hirr ⟨0, by simp [← h]⟩
  have hα1 : α₀ < 1 := lt_of_le_of_ne hα1_le fun h ↦ hirr ⟨1, by simp [h]⟩
  have hstrict : ∀ i n : ℕ, |(c i n : ℝ) - (n : ℝ) * α₀| < 1 := fun i n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c]
    · have hbd := hα_bd (Nat.pos_of_ne_zero hn)
      have hlt1 : (lo n : ℝ) < (n : ℝ) * α₀ := lt_of_le_of_ne hbd.1 fun h ↦
        hirr ⟨(lo n : ℚ) / n, by push_cast; field_simp [hn]; linarith⟩
      have hlt2 : (n : ℝ) * α₀ < lo n + 1 := lt_of_le_of_ne hbd.2 fun h ↦
        hirr ⟨((lo n : ℚ) + 1) / n, by push_cast; field_simp [hn]; linarith⟩
      have hci1 : (lo n : ℝ) ≤ c i n := by exact_mod_cast (hlo_bd n i).1
      have hci2 : (c i n : ℝ) ≤ lo n + 1 := by exact_mod_cast (hlo_bd n i).2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let d : ℕ → ℝ := fun k ↦ (c 0 k : ℝ) - (k : ℝ) * α₀
  have hdiff : ∀ i j : ℕ, d i - d j < 1 := fun i j ↦ by
    rcases le_total i j with hij | hji
    · have hadd := hc_add 0 i (j - i); rw [Nat.zero_add, Nat.add_sub_of_le hij] at hadd
      have hcast : (c 0 j : ℝ) = (c 0 i : ℝ) + (c i (j - i) : ℝ) := by exact_mod_cast hadd
      have hsub : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
      have := (abs_lt.mp (hstrict i (j - i))).1; dsimp only [d]; rw [hcast, hsub] at *; linarith
    · have hadd := hc_add 0 j (i - j); rw [Nat.zero_add, Nat.add_sub_of_le hji] at hadd
      have hcast : (c 0 i : ℝ) = (c 0 j : ℝ) + (c j (i - j) : ℝ) := by exact_mod_cast hadd
      have hsub : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hji
      have := (abs_lt.mp (hstrict j (i - j))).2; dsimp only [d]; rw [hcast, hsub] at *; linarith
  have hbdd : BddAbove (Set.range d) := ⟨1, by
    rintro _ ⟨i, rfl⟩; have h1 := hdiff i 0; have hd0 : d 0 = 0 := by simp [d, c]
    linarith⟩
  let M : ℝ := sSup (Set.range d)
  have hM_ge : ∀ k, (c 0 k : ℝ) - (k : ℝ) * α₀ ≤ M := fun k ↦ le_csSup hbdd ⟨k, rfl⟩
  have hM_le : ∀ k, M ≤ (c 0 k : ℝ) - (k : ℝ) * α₀ + 1 := fun k ↦
    csSup_le (Set.range_nonempty d) fun _ ⟨j, hj⟩ ↦ by rw [← hj]; linarith [hdiff j k]
  have hlow_of : ∀ {x β : ℝ} {u v : α}, 0 < β → β < 1 → u ≠ v → (∀ k, w k = u ∨ w k = v) →
      (∀ k : ℕ, ⌊x + ((k + 1 : ℕ) : ℝ) * β⌋ - ⌊x + (k : ℝ) * β⌋ = if w k = v then 1 else 0) →
      IsLowerMechanicalWord w u v x β := by
    intro x β u v hβ0 hβ1 huv hrg' hstep; rw [isLowerMechanicalWord_iff]; refine ⟨huv, fun k ↦ ?_⟩
    have hs := hstep k; rw [show x + ((k + 1 : ℕ) : ℝ) * β = x + (k : ℝ) * β + β by push_cast; ring,
      floor_add_step hβ0 hβ1] at hs
    have hiff : w k = v ↔ 1 - β ≤ Int.fract (x + (k : ℝ) * β) := by
      by_cases h1 : 1 - β ≤ Int.fract (x + (k : ℝ) * β) <;>
        by_cases h2 : w k = v <;> simp [h1, h2] at hs ⊢
    exact ⟨⟨fun hu ↦ by by_contra h; exact huv (hu.symm.trans (hiff.mpr (not_lt.mp h))),
      fun hlt ↦ (hrg' k).resolve_right fun hv ↦ not_le.mpr hlt (hiff.mp hv)⟩, hiff⟩
  refine ⟨M, α₀, hα0, hα1, hirr, ?_⟩
  by_cases hhit : ∃ k₀, d k₀ = M - 1
  · right; rw [isUpperMechanicalWord_iff_isLowerMechanicalWord hα0]
    obtain ⟨k₀, hk₀⟩ := hhit
    have hfl : ∀ n : ℕ, ⌊-M + (n : ℝ) * (1 - α₀)⌋ = (n : ℤ) - (c 0 n : ℤ) - 1 := fun n ↦
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hM_le n],
        by push_cast; have := hdiff n k₀; dsimp only [d] at this; linarith⟩
    refine hlow_of (by linarith) (by linarith) hab.symm (fun k ↦ (hrg k).symm) fun k ↦ ?_
    rw [hfl (k + 1), hfl k]; have hadd := hc_add 0 k 1; rw [Nat.zero_add, hc_one] at hadd
    rcases hrg k with ha | hb
    · simp [hadd, ha, hab]
    · simp [hadd, hb, hab.symm]
  · left; push Not at hhit
    have hfl : ∀ n : ℕ, ⌊M + (n : ℝ) * α₀⌋ = (c 0 n : ℤ) := fun n ↦
      Int.floor_eq_iff.mpr ⟨by simp only [Int.cast_natCast]; linarith [hM_ge n],
        by simp only [Int.cast_natCast]
           have h1 : M < (c 0 n : ℝ) - (n : ℝ) * α₀ + 1 :=
             lt_of_le_of_ne (hM_le n) fun h ↦ hhit n (by dsimp only [d]; linarith)
           linarith⟩
    refine hlow_of hα0 hα1 hab hrg fun k ↦ ?_
    rw [hfl (k + 1), hfl k]; have hadd := hc_add 0 k 1; rw [Nat.zero_add, hc_one] at hadd
    rw [hadd]; split_ifs <;> push_cast <;> ring

private lemma exists_binary_of_isSturmianWord {α : Type*} {w : ℕ → α}
    (hS : IsSturmianWord w) : ∃ a b : α, a ≠ b ∧ ∀ n, w n = a ∨ w n = b := by
  classical
  obtain ⟨u, v, huv, hpair⟩ := Set.ncard_eq_two.mp (hS 1)
  obtain ⟨i, hi⟩ := mem_wordFactorsOfLength_iff.mp (hpair ▸ Set.mem_insert u {v})
  obtain ⟨j, hj⟩ := mem_wordFactorsOfLength_iff.mp
    (hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton v))
  rw [wordSlice_one] at hi hj
  refine ⟨w i, w j, fun heq ↦ huv (hi.symm.trans (by rw [heq]; exact hj)), fun n ↦ ?_⟩
  rcases (show [w n] ∈ ({u, v} : Set (List α)) by rw [← hpair, ← wordSlice_one w n]; exact ⟨n, rfl⟩)
    with h1 | h2
  · exact Or.inl (List.singleton_injective (h1.trans hi.symm))
  · exact Or.inr (List.singleton_injective (h2.trans hj.symm))

private lemma rauzy_shift_contradiction {α : Type*} {a b : α} (hab : a ≠ b) {s : List α}
    {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hlen : s.length = A + B - 2)
    (hperA : ∀ k (hk : k + A < s.length), s[k + A] = s[k]'(by omega))
    (hperB : ∀ k (hk : k + B < s.length), s[k + B] = s[k]'(by omega))
    (hAa : s[A - 1]'(by omega) = a) (hAa' : s[A - 2]'(by omega) = a)
    (hBb : s[B - 2]'(by omega) = b) : False := by
  classical
  let t : ℕ → ℕ := Nat.rec (B - 2) fun _ x ↦
    if x < A - 2 then x + B else if A ≤ x then x - A else x
  have ht_lt : ∀ k, t k < s.length := fun k ↦ by
    induction k with
    | zero => change B - 2 < s.length; omega
    | succ k ih =>
      change (if t k < A - 2 then t k + B else if A ≤ t k then t k - A else t k) < s.length
      split_ifs <;> omega
  have ht_val : ∀ k, s[t k]'(ht_lt k) = b := fun k ↦ by
    induction k with
    | zero => exact hBb
    | succ k ih =>
      have hk := ht_lt k
      change s[if t k < A - 2 then t k + B else if A ≤ t k then t k - A else t k]'_ = b
      split_ifs with h1 h2
      · rw [hperB (t k) (by omega)]; exact ih
      · have h3 := hperA (t k - A) (by omega)
        have h4 : s[t k - A + A]'(by omega) = s[t k]'hk := by congr 1; omega
        rw [← h3, h4, ih]
      · exact ih
  rcases Classical.em (∃ k, t k = A - 2 ∨ t k = A - 1) with hhit | hhit
  · obtain ⟨k, h1 | h2⟩ := hhit
    · have hv := ht_val k; simp only [h1] at hv; exact hab (hAa'.symm.trans hv)
    · have hv := ht_val k; simp only [h2] at hv; exact hab (hAa.symm.trans hv)
  · have hno : ∀ k, t k ≠ A - 2 ∧ t k ≠ A - 1 := fun k ↦ not_or.mp (not_exists.mp hhit k)
    have hstep_lt : ∀ k, t k < A - 2 → t (k + 1) = t k + B := fun k hlt ↦ by
      change (if t k < A - 2 then t k + B else if A ≤ t k then t k - A else t k) = _
      simp only [hlt, ↓reduceIte]
    have hstep_ge : ∀ k, ¬ t k < A - 2 → t (k + 1) = t k - A := fun k hge ↦ by
      have := hno k
      change (if t k < A - 2 then t k + B else if A ≤ t k then t k - A else t k) = _
      split_ifs <;> omega
    have hne0 : ∀ k, t (k + 1) ≠ B - 2 := fun k ↦ by
      have := ht_lt k; have := hno k
      by_cases h1 : t k < A - 2
      · rw [hstep_lt k h1]; omega
      · rw [hstep_ge k h1]; omega
    have hinj : ∀ k₁ k₂, t (k₁ + 1) = t (k₂ + 1) → t k₁ = t k₂ := fun k₁ k₂ heq ↦ by
      have := ht_lt k₁; have := ht_lt k₂; have := hno k₁; have := hno k₂
      by_cases h1 : t k₁ < A - 2 <;> by_cases h2 : t k₂ < A - 2
      · rw [hstep_lt k₁ h1, hstep_lt k₂ h2] at heq; omega
      · rw [hstep_lt k₁ h1, hstep_ge k₂ h2] at heq; omega
      · rw [hstep_ge k₁ h1, hstep_lt k₂ h2] at heq; omega
      · rw [hstep_ge k₁ h1, hstep_ge k₂ h2] at heq; omega
    obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (s.length + 1) ↦ (⟨t k.1, ht_lt k.1⟩ : Fin s.length)) (by simp)
    have hex : ∃ i : ℕ, ∃ j : ℕ, i < j ∧ t i = t j :=
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
        (fun h ↦ ⟨k₁.1, k₂.1, h, congrArg Fin.val hfeq⟩)
        (fun h ↦ ⟨k₂.1, k₁.1, h, (congrArg Fin.val hfeq).symm⟩)
    let : DecidablePred (fun i : ℕ ↦ ∃ j : ℕ, i < j ∧ t i = t j) := Classical.decPred _
    set i₀ := Nat.find hex
    obtain ⟨j₀, hij, hteq⟩ : ∃ j : ℕ, i₀ < j ∧ t i₀ = t j := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos i₀ with h0 | hpos
    · rw [h0] at hteq; exact hne0 (j₀ - 1) (by rw [Nat.sub_add_cancel (by omega)]; exact hteq.symm)
    · exact Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos) ⟨j₀ - 1, by omega,
        hinj (i₀ - 1) (j₀ - 1)
          (by rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel (by omega)]; exact hteq)⟩

private lemma existsUnique_rightSpecial_of_sturmian {α : Type*} [Finite α]
    {w : ℕ → α} {a b : α} (hab : a ≠ b) (hrg : ∀ n, w n = a ∨ w n = b)
    (hS : IsSturmianWord w) (L : ℕ) :
    ∃! u, u ∈ wordFactorsOfLength w L ∧
      u ++ [a] ∈ wordFactorsOfLength w (L + 1) ∧ u ++ [b] ∈ wordFactorsOfLength w (L + 1) := by
  classical
  let F1 := (wordFactorsOfLength_finite w L).toFinset
  let F2 := (wordFactorsOfLength_finite w (L + 1)).toFinset; have hc1 : F1.card = L + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ (wordFactorsOfLength_finite w L), ← wordComplexity_def]
    exact hS L
  have hc2 : F2.card = L + 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (wordFactorsOfLength_finite w (L + 1)), ← wordComplexity_def]
    exact hS (L + 1)
  let fib : List α → Finset (List α) := fun u ↦ F2.filter fun x ↦ x.take L = u
  have hsum : F2.card = ∑ u ∈ F1, (fib u).card := by
    rw [← Finset.card_biUnion (fun x _ y _ hxy ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hxy (h1.symm.trans h2))]
    congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]; exact ⟨fun hx ↦ ⟨x.take L, by
        obtain ⟨t, rfl⟩ := (wordFactorsOfLength_finite w (L + 1)).mem_toFinset.mp hx
        exact (wordFactorsOfLength_finite w L).mem_toFinset.mpr
          ⟨t, by simp [wordSlice_take]⟩, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hfib_bd : ∀ u ∈ F1, 1 ≤ (fib u).card ∧ (fib u).card ≤ 2 ∧
      ((fib u).card = 2 ↔ u ++ [a] ∈ wordFactorsOfLength w (L + 1) ∧
        u ++ [b] ∈ wordFactorsOfLength w (L + 1)) := fun u hu ↦ by
    obtain ⟨t, ht⟩ := (wordFactorsOfLength_finite w L).mem_toFinset.mp hu
    have hlu : u.length = L := by rw [← ht, length_wordSlice]
    have hsub : fib u ⊆ {u ++ [a], u ++ [b]} := fun x hx ↦ by
      obtain ⟨hx2, htk⟩ := Finset.mem_filter.mp hx
      obtain ⟨r, rfl⟩ := (wordFactorsOfLength_finite w (L + 1)).mem_toFinset.mp hx2
      dsimp only at htk ⊢; have htk' : wordSlice w r L = u := by simpa [wordSlice_take] using htk
      have hws : wordSlice w r (L + 1) = u ++ [w (r + L)] := by
        rw [wordSlice_add, wordSlice_one, htk']
      rw [hws]; rcases hrg (r + L) with ha | hb
      · simp [ha]
      · simp [hb]
    have h1 : 1 ≤ (fib u).card := Finset.card_pos.mpr ⟨wordSlice w t (L + 1),
      Finset.mem_filter.mpr ⟨(wordFactorsOfLength_finite w (L + 1)).mem_toFinset.mpr ⟨t, rfl⟩,
        by simp [wordSlice_take, ht]⟩⟩
    have hne : u ++ [a] ≠ u ++ [b] :=
      fun h ↦ hab (List.singleton_injective (List.append_cancel_left h))
    have h2 : (fib u).card ≤ 2 := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hne])
    refine ⟨h1, h2, ⟨fun hc ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩⟩
    · have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hc])
      exact ⟨(wordFactorsOfLength_finite w _).mem_toFinset.mp
          (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self _ _)).1,
        (wordFactorsOfLength_finite w _).mem_toFinset.mp
          (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
    · have hsup : ({u ++ [a], u ++ [b]} : Finset (List α)) ⊆ fib u := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨(wordFactorsOfLength_finite w _).mem_toFinset.mpr ha, by simp [hlu]⟩
        · exact Finset.mem_filter.mpr
            ⟨(wordFactorsOfLength_finite w _).mem_toFinset.mpr hb, by simp [hlu]⟩
      exact le_antisymm h2 (by rw [← Finset.card_pair hne]; exact Finset.card_le_card hsup)
  have hsum1 : ∑ u ∈ F1, ((fib u).card - 1) = 1 := by
    have h := Finset.sum_add_distrib (s := F1) (f := fun u ↦ (fib u).card - 1) (g := fun _ ↦ 1)
    have heq : ∑ u ∈ F1, ((fib u).card - 1 + 1) = ∑ u ∈ F1, (fib u).card :=
      Finset.sum_congr rfl fun u hu ↦ Nat.sub_add_cancel (hfib_bd u hu).1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; omega
  obtain ⟨u, huF, hu2⟩ : ∃ u ∈ F1, (fib u).card = 2 := by
    by_contra hall; push Not at hall
    have : ∑ u ∈ F1, ((fib u).card - 1) = 0 := Finset.sum_eq_zero fun u hu ↦ by
      have := (hfib_bd u hu).1; have := (hfib_bd u hu).2.1; have := hall u hu; omega
    omega
  refine ⟨u, ⟨(wordFactorsOfLength_finite w L).mem_toFinset.mp huF, (hfib_bd u huF).2.2.mp hu2⟩,
    fun v ⟨hv, hva, hvb⟩ ↦ ?_⟩
  by_contra hne; have hvF := (wordFactorsOfLength_finite w L).mem_toFinset.mpr hv
  have hv2 := (hfib_bd v hvF).2.2.mpr ⟨hva, hvb⟩; have hge : 2 ≤ ∑ x ∈ F1, ((fib x).card - 1) :=
    calc 2 = ∑ x ∈ ({u, v} : Finset (List α)), ((fib x).card - 1) := by
            rw [Finset.sum_pair (Ne.symm hne), hu2, hv2]
      _ ≤ _ := Finset.sum_le_sum_of_subset fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
  omega

private lemma not_both_asa_bsb_of_sturmian {α : Type*} [Finite α] {w : ℕ → α}
    {a b : α} (hab : a ≠ b) (hrg : ∀ n, w n = a ∨ w n = b) (hS : IsSturmianWord w)
    {s : List α} {p q : ℕ} (hasa : wordSlice w p (s.length + 2) = a :: s ++ [a])
    (hbsb : wordSlice w q (s.length + 2) = b :: s ++ [b])
    (hRs : (a :: s) ++ [a] ∈ wordFactorsOfLength w (s.length + 2) ∧
      (a :: s) ++ [b] ∈ wordFactorsOfLength w (s.length + 2)) : False := by
  classical
  let n₀ := s.length; let V := wordFactorsOfLength w (n₀ + 1)
  have hVfin := wordFactorsOfLength_finite w (n₀ + 1); have hVcard : V.ncard = n₀ + 2 := hS (n₀ + 1)
  have hnot_ep : ¬ IsEventuallyPeriodicWord w := fun h ↦ by
    obtain ⟨n, hn⟩ := (morseHedlund_oneSided_iff_exists_le w).mp h; have := hS n; omega
  let v : ℕ → List α := fun t ↦ wordSlice w t (n₀ + 1)
  let R : List α := a :: s; let L : List α := s ++ [b]; have hRL : R ≠ L := fun heq ↦ by
    have hall : ∀ k (hk : k ≤ s.length),
        R[k]'(by simp only [R, List.length_cons]; omega) = a := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h2 : L[k]'(by simp only [L, List.length_append, List.length_singleton]; omega) =
            s[k]'(by omega) := List.getElem_append_left (by omega)
        have h3 : R[k]'(by simp only [R, List.length_cons]; omega) =
            L[k]'(by simp only [L, List.length_append, List.length_singleton]; omega) := by
          simp [heq]
        exact (show R[k + 1]'(by simp only [R, List.length_cons]; omega) =
          s[k]'(by omega) from rfl).trans (h2.symm.trans (h3.symm.trans (ih (by omega))))
    have h1 := hall s.length le_rfl
    have h2 : R[s.length]'(by simp only [R, List.length_cons]; omega) =
        L[s.length]'(by simp only [L, List.length_append, List.length_singleton]; omega) := by
      simp [heq]
    rw [h2] at h1; simp only [L] at h1
    rw [List.getElem_append_right (le_refl s.length)] at h1; simp at h1; exact hab h1.symm
  have hlate : ∀ u ∈ V, ∀ N, ∃ t ≥ N, v t = u := fun u hu N ↦ by
    let w' : ℕ → α := fun k ↦ w (N + k); have hsub : wordFactorsOfLength w' (n₀ + 1) ⊆ V := by
      rintro _ ⟨k, rfl⟩; exact ⟨N + k, List.ext_getElem (by simp) fun r hr _ ↦ by
        rw [length_wordSlice] at hr; simp [w', Nat.add_assoc]⟩
    have hnot' : ¬ IsEventuallyPeriodicWord w' := fun ⟨per, hp', pre, hper⟩ ↦
      hnot_ep ⟨per, hp', N + pre, fun k hk ↦ by
        simpa [w', show N + (k - N + per) = k + per by omega,
          show N + (k - N) = k by omega] using hper (k - N) (by omega)⟩
    have hge : n₀ + 2 ≤ (wordFactorsOfLength w' (n₀ + 1)).ncard := by
      by_contra hlt; exact hnot' (morseHedlund_eventuallyPeriodic_of_le w' (n := n₀ + 1)
        (by rw [wordComplexity_def]; omega))
    have heqV : wordFactorsOfLength w' (n₀ + 1) = V :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hVcard]; exact hge) hVfin
    obtain ⟨k, hk⟩ := heqV ▸ hu; dsimp only at hk; exact ⟨N + k, Nat.le_add_right N k, by
      rw [← hk]; exact List.ext_getElem (by simp [v]) fun r hr _ ↦ by
        simp only [v, length_wordSlice] at hr; simp only [v, getElem_wordSlice, w', Nat.add_assoc]⟩
  obtain ⟨R', _, hR'uniq⟩ := existsUnique_rightSpecial_of_sturmian hab hrg hS (n₀ + 1)
  have hvp : v p = R := by
    have := congrArg (List.take (n₀ + 1)) hasa; rw [wordSlice_take] at this
    simpa [v, R, n₀, List.take_append_of_le_length] using this
  have hvp1 : v (p + 1) = s ++ [a] := by
    have := congrArg (List.drop 1) hasa; rw [wordSlice_drop] at this; simpa [v, n₀] using this
  have hvq : v q = b :: s := by
    have := congrArg (List.take (n₀ + 1)) hbsb; rw [wordSlice_take] at this
    simpa [v, n₀, List.take_append_of_le_length] using this
  have hvq1 : v (q + 1) = L := by
    have := congrArg (List.drop 1) hbsb; rw [wordSlice_drop] at this; simpa [v, L, n₀] using this
  have hReq : R = R' := hR'uniq R ⟨⟨p, hvp⟩, hRs⟩
  have hget : ∀ {t} {u : List α} (h : v t = u) (k : ℕ) (hk : k < n₀ + 1),
      w (t + k) = u[k]'(by rw [← h, length_wordSlice]; exact hk) := fun {t u} h k hk ↦ by
    have h1 := congrArg (fun l : List α ↦ l[k]?) h
    rw [List.getElem?_eq_getElem (by rw [length_wordSlice]; exact hk), getElem_wordSlice,
      List.getElem?_eq_getElem (by rw [← h, length_wordSlice]; exact hk)] at h1
    exact Option.some.inj h1
  have hsucc : ∀ {i j}, v i ≠ R → v i = v j → v (i + 1) = v (j + 1) := fun {i j} hne hij ↦ by
    by_contra hne'; have hwne : w (i + (n₀ + 1)) ≠ w (j + (n₀ + 1)) :=
      fun hw ↦ hne' (List.ext_getElem (by simp [v])
      fun k hk _ ↦ by
        rw [length_wordSlice] at hk; rw [getElem_wordSlice, getElem_wordSlice]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · have h1 := hget hij (k + 1) (by omega)
          rw [show (v j)[k + 1]'(by rw [length_wordSlice]; omega) = w (j + (k + 1)) by
            exact getElem_wordSlice w j (n₀ + 1) (k + 1) _] at h1
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1
        · simpa [Nat.add_assoc, Nat.add_comm 1 n₀] using hw)
    have h1 : v i ++ [w (i + (n₀ + 1))] ∈ wordFactorsOfLength w (n₀ + 2) :=
      ⟨i, by dsimp only; rw [show n₀ + 2 = (n₀ + 1) + 1 from rfl, wordSlice_add, wordSlice_one]⟩
    have h2 : v i ++ [w (j + (n₀ + 1))] ∈ wordFactorsOfLength w (n₀ + 2) :=
      ⟨j, by
        dsimp only; rw [show n₀ + 2 = (n₀ + 1) + 1 from rfl, wordSlice_add, wordSlice_one]
        exact congrArg (· ++ _) hij.symm⟩
    have hpair : v i ++ [a] ∈ wordFactorsOfLength w (n₀ + 2) ∧
        v i ++ [b] ∈ wordFactorsOfLength w (n₀ + 2) := by
      rcases hrg (i + (n₀ + 1)) with ha1 | hb1 <;> rcases hrg (j + (n₀ + 1)) with ha2 | hb2
      · exact absurd (ha1.trans ha2.symm) hwne
      · exact ⟨ha1 ▸ h1, hb2 ▸ h2⟩
      · exact ⟨ha2 ▸ h2, hb1 ▸ h1⟩
      · exact absurd (hb1.trans hb2.symm) hwne
    exact hne ((hR'uniq (v i) ⟨⟨i, rfl⟩, hpair⟩).trans hReq.symm)
  have hb_succ : ∀ t, v t = b :: s → v (t + 1) = L := fun t ht ↦
    (hsucc (ht ▸ fun h ↦ hab (List.cons.inj h).1.symm) (ht.trans hvq.symm)).trans hvq1
  have hR_succ : ∀ t, v t = R → v (t + 1) = s ++ [a] ∨ v (t + 1) = L := fun t ht ↦ by
    have h1 : v (t + 1) = (v t).drop 1 ++ [w (t + (n₀ + 1))] :=
      List.ext_getElem (by simp [v]) fun k hk _ ↦ by
        rw [length_wordSlice] at hk; rw [getElem_wordSlice]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · rw [List.getElem_append_left (by simp [v]; omega), List.getElem_drop, getElem_wordSlice]
          congr 1; omega
        · rw [List.getElem_append_right (by simp [v])]; simp [v, Nat.add_assoc, Nat.add_comm 1 n₀]
    rw [ht] at h1
    rcases hrg (t + (n₀ + 1)) with ha | hb
    · left; simpa [R, ha] using h1
    · right; simpa [R, L, hb] using h1
  have hno_rep : ∀ st len, (∀ r < len, v (st + r) ≠ R) → (∀ r < len, v (st + r) ≠ v (st + len)) →
      ∀ r₁ < len, ∀ r₂ < len, v (st + r₁) = v (st + r₂) → r₁ = r₂ := by
    intro st len hnoR hnoEnd r₁ hr₁ r₂ hr₂ heq
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim Eq.symm fun hgt ↦
        (this r₂ hr₂ r₁ hr₁ heq.symm hgt).symm
    exfalso; have hper : ∀ k, v (st + r₁ + k) = v (st + r₁ + k % (r₂ - r₁)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hmodlt : k % (r₂ - r₁) < r₂ - r₁ := Nat.mod_lt k (by omega)
        have hstep := hsucc (ih ▸ by rw [Nat.add_assoc]; exact hnoR _ (by omega)) ih
        rw [Nat.add_assoc] at hstep ⊢
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmodlt) with hwrap | hinc
        · have hmod0 : (k + 1) % (r₂ - r₁) = 0 := by
            have := Nat.div_add_mod k (r₂ - r₁)
            rw [show k + 1 = (r₂ - r₁) * (k / (r₂ - r₁) + 1) by nlinarith, Nat.mul_mod_right]
          rw [hmod0, Nat.add_zero]; have heq1 : st + r₁ + k % (r₂ - r₁) + 1 = st + r₂ := by omega
          rw [heq1, ← heq] at hstep; simpa [Nat.add_assoc] using hstep
        · have hmod1 : (k + 1) % (r₂ - r₁) = k % (r₂ - r₁) + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r₂ - r₁), Nat.mod_eq_of_lt hinc]
          simpa [hmod1, Nat.add_assoc] using hstep
    have hlen_eq := hper (len - r₁)
    rw [show st + r₁ + (len - r₁) = st + len by omega, Nat.add_assoc] at hlen_eq
    exact hnoEnd (r₁ + (len - r₁) % (r₂ - r₁))
      (by have := Nat.mod_lt (len - r₁) (by omega : 0 < r₂ - r₁); omega) hlen_eq.symm
  let i₀ := q + 1; have hex_e : ∃ e, 0 < e ∧ v (i₀ + e) = R := by
    obtain ⟨t, ht, hvt⟩ := hlate R ⟨p, hvp⟩ (i₀ + 1)
    exact ⟨t - i₀, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
  set e := Nat.find hex_e; obtain ⟨he0, hve⟩ : 0 < e ∧ v (i₀ + e) = R := Nat.find_spec hex_e
  have hP_noR : ∀ r < e, v (i₀ + r) ≠ R := fun r hr ↦
    (Nat.eq_zero_or_pos r).elim (fun h ↦ by rw [h, Nat.add_zero, hvq1]; exact hRL.symm)
      (fun hpos h ↦ Nat.find_min hex_e hr ⟨hpos, h⟩)
  have hP_inj : ∀ r₁ ≤ e, ∀ r₂ ≤ e, v (i₀ + r₁) = v (i₀ + r₂) → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ heq ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | h1 <;> rcases eq_or_lt_of_le hr₂ with rfl | h2
    · rfl
    · exact absurd heq.symm (hve ▸ hP_noR r₂ h2)
    · exact absurd heq (hve ▸ hP_noR r₁ h1)
    · exact hno_rep i₀ e hP_noR (fun r hr ↦ hve ▸ hP_noR r hr) r₁ h1 r₂ h2 heq
  have hex_d : ∃ d, 0 < d ∧ (v (p + d) = L ∨ v (p + d) = R) := by
    obtain ⟨t, ht, hvt⟩ := hlate L ⟨i₀, hvq1⟩ (p + 1)
    exact ⟨t - p, by omega, Or.inl (by rwa [Nat.add_sub_of_le (by omega)])⟩
  set d := Nat.find hex_d
  obtain ⟨hd0, hvd⟩ : 0 < d ∧ (v (p + d) = L ∨ v (p + d) = R) := Nat.find_spec hex_d
  have hQ_no : ∀ r, 0 < r → r < d → v (p + r) ≠ L ∧ v (p + r) ≠ R := fun r hr0 hrd ↦
    not_or.mp fun h ↦ Nat.find_min hex_d hrd ⟨hr0, h⟩
  let P : Finset (List α) := (Finset.range (e + 1)).image fun r ↦ v (i₀ + r)
  let Q : Finset (List α) := (Finset.Ico 1 d).image fun r ↦ v (p + r)
  have hmemP : ∀ r ≤ e, v (i₀ + r) ∈ P ∪ Q := fun r hr ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩)
  have hmemQ : ∀ r, 1 ≤ r → r < d → v (p + r) ∈ P ∪ Q := fun r h1 h2 ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩)
  have hclosed : ∀ k, v (p + k) ∈ P ∪ Q := fun k ↦ by
    induction k with
    | zero => rw [Nat.add_zero, hvp, ← hve]; exact hmemP e le_rfl
    | succ k ih =>
      by_cases hR' : v (p + k) = R
      · rcases hR_succ (p + k) hR' with ha | hb
        · rcases eq_or_lt_of_le (show 1 ≤ d by omega) with hd1 | hd2
          · rcases hvd with hL' | hR''
            · rw [← hd1] at hL'; rw [← Nat.add_assoc, ha, ← hvp1, hL', ← hvq1]
              exact hmemP 0 (Nat.zero_le e)
            · rw [← hd1] at hR''; rw [← Nat.add_assoc, ha, ← hvp1, hR'', ← hve]
              exact hmemP e le_rfl
          · rw [← Nat.add_assoc, ha, ← hvp1]; exact hmemQ 1 le_rfl hd2
        · rw [← Nat.add_assoc, hb, ← hvq1]; exact hmemP 0 (Nat.zero_le e)
      · rcases Finset.mem_union.mp ih with hP | hQ
        · obtain ⟨r, hr, hvr⟩ := Finset.mem_image.mp hP
          have hre : r < e := (eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).elim
            (fun h ↦ absurd (by rw [← hvr, h, hve]) hR') id
          rw [← Nat.add_assoc, hsucc hR' hvr.symm, Nat.add_assoc]; exact hmemP (r + 1) (by omega)
        · obtain ⟨r, hr, hvr⟩ := Finset.mem_image.mp hQ; obtain ⟨hr1, hrd⟩ := Finset.mem_Ico.mp hr
          have hstep := hsucc hR' hvr.symm
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrd) with hlast | hlt
          · rw [show p + r + 1 = p + d by omega] at hstep
            rcases hvd with hL' | hR''
            · rw [← Nat.add_assoc, hstep, hL', ← hvq1]; exact hmemP 0 (Nat.zero_le e)
            · rw [← Nat.add_assoc, hstep, hR'', ← hve]; exact hmemP e le_rfl
          · rw [← Nat.add_assoc, hstep, Nat.add_assoc]; exact hmemQ (r + 1) (by omega) hlt
  have hv_all : ∀ u ∈ V, u ∈ P ∪ Q := fun u hu ↦ by
    obtain ⟨t, ht, rfl⟩ := hlate u hu p; have := hclosed (t - p); rwa [Nat.add_sub_of_le ht] at this
  have hvdL : v (p + d) = L := by
    rcases hvd with hL' | hR''
    · exact hL'
    · exfalso; rcases Finset.mem_union.mp (hv_all (b :: s) ⟨q, hvq⟩) with hP | hQ
      · obtain ⟨r, hr, hvr⟩ := Finset.mem_image.mp hP
        have hre : r < e := (eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).elim
          (fun h ↦ absurd (by rw [← hvr, h, hve]) fun h' ↦ hab (List.cons.inj h').1.symm) id
        have := hP_inj (r + 1) (by omega) 0 (by omega)
          (by rw [← Nat.add_assoc, hb_succ (i₀ + r) hvr, Nat.add_zero, hvq1]); omega
      · obtain ⟨r, hr, hvr⟩ := Finset.mem_image.mp hQ; obtain ⟨hr1, hrd⟩ := Finset.mem_Ico.mp hr
        have h1 : v (p + (r + 1)) = L := by rw [← Nat.add_assoc]; exact hb_succ (p + r) hvr
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrd) with hlast | hlt
        · rw [show r + 1 = d by omega] at h1; exact hRL (hR''.symm.trans h1)
        · exact (hQ_no (r + 1) (by omega) hlt).1 h1
  have hd2 : 2 ≤ d := by
    by_contra hlt; have hd1 : d = 1 := by omega
    rw [hd1, hvp1] at hvdL; exact hab (List.singleton_injective (List.append_cancel_left hvdL))
  have hPcard : P.card = e + 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦
      hP_inj x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
      y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) hxy), Finset.card_range]
  have hQcard : Q.card = d - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]; intro x hx y hy hxy
    obtain ⟨hx1, hxd⟩ := Finset.mem_Ico.mp hx; obtain ⟨hy1, hyd⟩ := Finset.mem_Ico.mp hy
    have := hno_rep (p + 1) (d - 1)
      (fun r hr ↦ by
        rw [show p + 1 + r = p + (r + 1) by omega]; exact (hQ_no (r + 1) (by omega) (by omega)).2)
      (fun r hr ↦ by
        rw [show p + 1 + r = p + (r + 1) by omega, show p + 1 + (d - 1) = p + d by omega, hvdL]
        exact (hQ_no (r + 1) (by omega) (by omega)).1)
      (x - 1) (by omega) (y - 1) (by omega)
      (by simpa [show p + 1 + (x - 1) = p + x by omega,
        show p + 1 + (y - 1) = p + y by omega] using hxy)
    omega
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun u huP huQ ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp huP
    obtain ⟨t, ht, hvt⟩ := Finset.mem_image.mp huQ; obtain ⟨ht1, htd⟩ := Finset.mem_Ico.mp ht
    have hre : r < e := (eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).elim
      (fun h ↦ absurd (by rw [hvt, h, hve]) (hQ_no t ht1 htd).2) id
    have hr0 : 0 < r := (Nat.eq_zero_or_pos r).elim
      (fun h ↦ absurd (by rw [hvt, h, Nat.add_zero, hvq1]) (hQ_no t ht1 htd).1) id
    have hwalk : ∀ k ≤ min (d - t) (e - r), v (p + t + k) = v (i₀ + r + k) := fun k hk ↦ by
      induction k with
      | zero => simpa using hvt
      | succ k ih =>
        have hk' := ih (by omega)
        exact hsucc (hk' ▸ by rw [Nat.add_assoc]; exact hP_noR (r + k) (by omega)) hk'
    rcases le_total (e - r) (d - t) with hle | hle
    · have hw := hwalk (e - r) (le_min hle le_rfl)
      rw [show i₀ + r + (e - r) = i₀ + e by omega, hve, Nat.add_assoc] at hw
      exact (eq_or_lt_of_le (show t + (e - r) ≤ d by omega)).elim
        (fun hEq ↦ hRL (hw.symm.trans (by rw [hEq, hvdL])))
        (fun hLt ↦ (hQ_no (t + (e - r)) (by omega) hLt).2 hw)
    · have hw := hwalk (d - t) (le_min le_rfl hle)
      rw [show p + t + (d - t) = p + d by omega, hvdL, Nat.add_assoc] at hw
      have := hP_inj (r + (d - t)) (by omega) 0 (by omega)
        (hw.symm.trans (by simpa using hvq1.symm)); omega
  have hPQeq : P ∪ Q = hVfin.toFinset := Finset.Subset.antisymm
    (fun u hu ↦ hVfin.mem_toFinset.mpr ((Finset.mem_union.mp hu).elim
      (fun hP ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hP; exact ⟨i₀ + r, rfl⟩)
      (fun hQ ↦ by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨p + r, rfl⟩)))
    (fun u hu ↦ hv_all u (hVfin.mem_toFinset.mp hu))
  have hed : e + d = n₀ + 2 := by
    have h1 := congrArg Finset.card hPQeq
    rw [Finset.card_union_of_disjoint hdisj, hPcard, hQcard, ← Set.ncard_eq_toFinset_card V hVfin,
      hVcard] at h1; omega
  have hwL : ∀ {t}, v t = L → (∀ k (hk : k < n₀), w (t + k) = s[k]'hk) ∧ w (t + n₀) = b :=
    fun ht ↦ ⟨fun k hk ↦ by rw [hget ht k (by omega)]; exact List.getElem_append_left hk,
      by rw [hget ht n₀ (by omega)]; simp only [L]
         rw [List.getElem_append_right (le_refl s.length)]; simp⟩
  have hwR : ∀ {t}, v t = R → w t = a ∧ ∀ k (hk : k < n₀), w (t + 1 + k) = s[k]'hk :=
    fun ht ↦ ⟨by simpa [R] using hget ht 0 (by omega), fun k hk ↦ by
      have h1 := hget ht (k + 1) (by omega); simpa [R, Nat.add_assoc, Nat.add_comm 1 k] using h1⟩
  have he_lt : e < n₀ := (eq_or_lt_of_le (show e ≤ n₀ by omega)).elim
    (fun heq ↦ absurd
      (by have h1 := (hwR hve).1; rw [heq] at h1; exact h1.symm.trans (hwL hvq1).2) hab) id
  have hw_p_end : w (p + (n₀ + 1)) = a := by
    have h1 := congrArg (fun l : List α ↦ l[n₀ + 1]?) hasa
    rw [List.getElem?_eq_getElem (by simp [n₀]), getElem_wordSlice,
      List.getElem?_eq_getElem (by simp [n₀])] at h1
    have hl : (a :: s ++ [a])[n₀ + 1]'(by simp [n₀]) = a := by
      change (s ++ [a])[n₀]'(by simp [n₀]) = a
      rw [List.getElem_append_right (le_refl s.length)]; simp
    exact Option.some.inj (h1.trans (congrArg some hl))
  exact rauzy_shift_contradiction (s := s) hab (A := e + 1) (B := d - 1)
    (by omega) (by omega) (by omega)
    (fun k hk ↦ by rw [← (hwL hvq1).1 (k + (e + 1)) hk,
      show i₀ + (k + (e + 1)) = i₀ + e + 1 + k by omega, (hwR hve).2 k (by omega)])
    (fun k hk ↦ by rw [← (hwR hvp).2 (k + (d - 1)) hk,
      show p + 1 + (k + (d - 1)) = p + d + k by omega, (hwL hvdL).1 k (by omega)])
    (by have hidx : s[e + 1 - 1]'(by omega) = s[e]'he_lt := by congr 1
        rw [hidx, ← (hwL hvq1).1 e he_lt, (hwR hve).1])
    (by have hidx : s[e + 1 - 2]'(by omega) = s[e - 1]'(by omega) := by congr 1
        rw [hidx, ← (hwL hvdL).1 (e - 1) (by omega),
          show p + d + (e - 1) = p + (n₀ + 1) by omega, hw_p_end])
    (by have hidx : s[d - 1 - 2]'(by omega) = s[n₀ - e - 1]'(by omega) := by congr 1; omega
        rw [hidx, ← (hwR hve).2 (n₀ - e - 1) (by omega),
          show i₀ + e + 1 + (n₀ - e - 1) = i₀ + n₀ by omega, (hwL hvq1).2])

private lemma isBalancedWord_of_isSturmianWord {α : Type*} [Finite α] [DecidableEq α] {w : ℕ → α}
    (hS : IsSturmianWord w) : IsBalancedWord w 1 := by
  classical
  obtain ⟨a, b, hab, hrg⟩ := exists_binary_of_isSturmianWord hS
  refine isBalancedWord_of_binary_b hab hrg fun n i j ↦ ?_
  by_contra hbad
  have hex_unb : ∃ m : ℕ, ∃ p q, (wordSlice w p m).count b + 2 ≤ (wordSlice w q m).count b :=
    ⟨n, j, i, by omega⟩
  set m := Nat.find hex_unb
  obtain ⟨p, q, hpq⟩ : ∃ p q, (wordSlice w p m).count b + 2 ≤ (wordSlice w q m).count b :=
    Nat.find_spec hex_unb
  have hmin : ∀ m' < m, ∀ i' j', (wordSlice w i' m').count b ≤ (wordSlice w j' m').count b + 1 :=
    fun m' hm' i' j' ↦ by by_contra h; exact Nat.find_min hex_unb hm' ⟨j', i', by omega⟩
  have hc_add : ∀ k r₁ r₂, (wordSlice w k (r₁ + r₂)).count b =
      (wordSlice w k r₁).count b + (wordSlice w (k + r₁) r₂).count b := fun k r₁ r₂ ↦ by
    rw [wordSlice_add, List.count_append]
  have hc_one : ∀ k, (wordSlice w k 1).count b = if w k = b then 1 else 0 := fun k ↦ by
    by_cases h : w k = b <;> simp [wordSlice_one, h]
  have hm2 : 2 ≤ m := by
    by_contra hlt
    rcases (show m = 0 ∨ m = 1 by omega) with hm | hm
    · rw [hm] at hpq; simp at hpq
    · rw [hm, hc_one, hc_one] at hpq; split_ifs at hpq <;> omega
  have hwpq : w p = a ∧ w q = b := by
    have h1 := hc_add p 1 (m - 1); have h2 := hc_add q 1 (m - 1)
    rw [Nat.add_sub_of_le (by omega : 1 ≤ m), hc_one] at h1 h2
    have h3 := hmin (m - 1) (by omega) (q + 1) (p + 1)
    rcases hrg p with hp1 | hp1 <;> rcases hrg q with hq1 | hq1
    · rw [hp1] at h1; rw [hq1] at h2; simp [hab] at h1 h2; omega
    · exact ⟨hp1, hq1⟩
    · rw [hp1] at h1; rw [hq1] at h2; simp [hab] at h1 h2; omega
    · rw [hp1] at h1; rw [hq1] at h2; simp at h1 h2; omega
  have hwpeq : w (p + (m - 1)) = a ∧ w (q + (m - 1)) = b := by
    have h1 := hc_add p (m - 1) 1; have h2 := hc_add q (m - 1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hc_one] at h1 h2
    have h3 := hmin (m - 1) (by omega) q p
    rcases hrg (p + (m - 1)) with hp1 | hp1 <;> rcases hrg (q + (m - 1)) with hq1 | hq1
    · rw [hp1] at h1; rw [hq1] at h2; simp [hab] at h1 h2; omega
    · exact ⟨hp1, hq1⟩
    · rw [hp1] at h1; rw [hq1] at h2; simp [hab] at h1 h2; omega
    · rw [hp1] at h1; rw [hq1] at h2; simp at h1 h2; omega
  let n₀ := m - 2; have hmid : wordSlice w (p + 1) n₀ = wordSlice w (q + 1) n₀ := by
    by_contra hne; have hexk : ∃ k < n₀, w (p + 1 + k) ≠ w (q + 1 + k) := by
      by_contra hall; push Not at hall; exact hne (List.ext_getElem (by simp) fun k hk _ ↦ by
        rw [length_wordSlice] at hk; rw [getElem_wordSlice, getElem_wordSlice]; exact hall k hk)
    set k := Nat.find hexk
    obtain ⟨hk, hkne⟩ : k < n₀ ∧ w (p + 1 + k) ≠ w (q + 1 + k) := Nat.find_spec hexk
    have hpre : wordSlice w (p + 1) k = wordSlice w (q + 1) k :=
      List.ext_getElem (by simp) fun t ht _ ↦ by
        rw [length_wordSlice] at ht; rw [getElem_wordSlice, getElem_wordSlice]
        by_contra h; exact Nat.find_min hexk ht ⟨by omega, h⟩
    have hc1 : (wordSlice w p (1 + k + 1)).count b =
        (wordSlice w (q + 1) k).count b + if w (p + 1 + k) = b then 1 else 0 := by
      rw [hc_add p (1 + k) 1, hc_add p 1 k, hc_one, hc_one, hwpq.1, hpre,
        show p + (1 + k) = p + 1 + k by omega]; simp [hab]
    have hc2 : (wordSlice w q (1 + k + 1)).count b =
        1 + (wordSlice w (q + 1) k).count b + if w (q + 1 + k) = b then 1 else 0 := by
      rw [hc_add q (1 + k) 1, hc_add q 1 k, hc_one, hc_one, hwpq.2,
        show q + (1 + k) = q + 1 + k by omega]; simp
    rcases hrg (p + 1 + k) with h1 | h1 <;> rcases hrg (q + 1 + k) with h2 | h2
    · exact hkne (h1.trans h2.symm)
    · have h3 := hmin (1 + k + 1) (by omega) q p; rw [hc1, hc2, h1, h2] at h3; simp [hab] at h3
    · have hc3 := hc_add p (1 + k + 1) (m - (1 + k + 1))
      have hc4 := hc_add q (1 + k + 1) (m - (1 + k + 1))
      rw [Nat.add_sub_of_le (by omega)] at hc3 hc4
      have h3 := hmin (m - (1 + k + 1)) (by omega) (q + (1 + k + 1)) (p + (1 + k + 1))
      rw [h1] at hc1; rw [h2] at hc2; simp [hab] at hc1 hc2; omega
    · exact hkne (h1.trans h2.symm)
  let s : List α := wordSlice w (p + 1) n₀
  have hslen : s.length = n₀ := length_wordSlice w (p + 1) n₀
  have hasa : wordSlice w p (s.length + 2) = a :: s ++ [a] := by
    rw [hslen, show n₀ + 2 = 1 + n₀ + 1 by omega, wordSlice_add, wordSlice_add, wordSlice_one,
      wordSlice_one, hwpq.1, show p + (1 + n₀) = p + (m - 1) by omega, hwpeq.1]; rfl
  have hbsb : wordSlice w q (s.length + 2) = b :: s ++ [b] := by
    rw [hslen, show n₀ + 2 = 1 + n₀ + 1 by omega, wordSlice_add, wordSlice_add, wordSlice_one,
      wordSlice_one, hwpq.2, ← hmid, show q + (1 + n₀) = q + (m - 1) by omega, hwpeq.2]; rfl
  obtain ⟨R, ⟨hRv, hRa, hRb⟩, _⟩ := existsUnique_rightSpecial_of_sturmian hab hrg hS (n₀ + 1)
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_rightSpecial_of_sturmian hab hrg hS n₀
  have hdrop : R.drop 1 = s := by
    have hRs_len : R.length = n₀ + 1 := by obtain ⟨t, rfl⟩ := hRv; simp
    have hRs_mem : R.drop 1 ∈ wordFactorsOfLength w n₀ := by
      obtain ⟨t, rfl⟩ := hRv; exact ⟨t + 1, by simp [wordSlice_drop]⟩
    have hRda : R.drop 1 ++ [a] ∈ wordFactorsOfLength w (n₀ + 1) := by
      obtain ⟨t, ht⟩ := hRa; exact ⟨t + 1, by
        have h1 := congrArg (List.drop 1) ht; rw [wordSlice_drop] at h1
        simpa [List.drop_append_of_le_length (by omega : 1 ≤ R.length)] using h1⟩
    have hRdb : R.drop 1 ++ [b] ∈ wordFactorsOfLength w (n₀ + 1) := by
      obtain ⟨t, ht⟩ := hRb; exact ⟨t + 1, by
        have h1 := congrArg (List.drop 1) ht; rw [wordSlice_drop] at h1
        simpa [List.drop_append_of_le_length (by omega : 1 ≤ R.length)] using h1⟩
    have hsa : s ++ [a] ∈ wordFactorsOfLength w (n₀ + 1) := by
      have := congrArg (List.drop 1) hasa; rw [wordSlice_drop, hslen] at this; exact ⟨p + 1, this⟩
    have hsb : s ++ [b] ∈ wordFactorsOfLength w (n₀ + 1) := by
      have := congrArg (List.drop 1) hbsb; rw [wordSlice_drop, hslen] at this; exact ⟨q + 1, this⟩
    exact (hu_uniq (R.drop 1) ⟨hRs_mem, hRda, hRdb⟩).trans
      (hu_uniq s ⟨⟨p + 1, rfl⟩, hsa, hsb⟩).symm
  obtain ⟨t, ht⟩ := hRv; dsimp only at ht; have hRform : R = w t :: s := by
    rw [← hdrop, ← ht, show n₀ + 1 = 1 + n₀ by omega, wordSlice_add, wordSlice_one]; simp
  rcases hrg t with hta | htb
  · rw [hta] at hRform; rw [hRform] at hRa hRb
    exact not_both_asa_bsb_of_sturmian hab hrg hS hasa hbsb ⟨hslen ▸ hRa, hslen ▸ hRb⟩
  · rw [htb] at hRform; rw [hRform] at hRa hRb
    exact not_both_asa_bsb_of_sturmian hab.symm (fun k ↦ (hrg k).symm) hS hbsb hasa
      ⟨hslen ▸ hRb, hslen ▸ hRa⟩

/-- **Morse–Hedlund–Sturmian characterization**: over a finite alphabet, `IsSturmianWord w`, being
binary, $1$-balanced, and aperiodic, and being an irrational mechanical coding are equivalent. -/
theorem morseHedlund_sturmian_balanced_iff {α : Type*} [Finite α] [DecidableEq α] (w : ℕ → α) :
    (IsSturmianWord w ↔
        ((∃ a b : α, a ≠ b ∧ ∀ n, w n = a ∨ w n = b) ∧
          IsBalancedWord w 1 ∧ ¬ IsEventuallyPeriodicWord w)) ∧
      (((∃ a b : α, a ≠ b ∧ ∀ n, w n = a ∨ w n = b) ∧
          IsBalancedWord w 1 ∧ ¬ IsEventuallyPeriodicWord w) ↔
        (∃ (a b : α) (x α₀ : ℝ), a ≠ b ∧ 0 < α₀ ∧ α₀ < 1 ∧ Irrational α₀ ∧
          (IsLowerMechanicalWord w a b x α₀ ∨ IsUpperMechanicalWord w a b x α₀))) := by
  refine ⟨⟨fun hS ↦ ⟨exists_binary_of_isSturmianWord hS, isBalancedWord_of_isSturmianWord hS,
      fun h ↦ by
        obtain ⟨n, hn⟩ := (morseHedlund_oneSided_iff_exists_le w).mp h; have := hS n; omega⟩,
      fun ⟨⟨_, _, hab, hrg⟩, hbal, hnot_ep⟩ ↦
        let ⟨_, _, hα0, hα1, hirr, hm⟩ :=
          exists_mechanical_of_balanced_aperiodic hab hrg hbal hnot_ep
        isSturmianWord_of_mechanical hα0 hα1 hirr hm⟩,
    ⟨fun ⟨⟨a, b, hab, hrg⟩, hbal, hnot_ep⟩ ↦
      let ⟨x, α₀, h⟩ := exists_mechanical_of_balanced_aperiodic hab hrg hbal hnot_ep
      ⟨a, b, x, α₀, hab, h⟩,
    fun ⟨a, b, x, α₀, hab, hα0, hα1, hirr, hm⟩ ↦ ⟨⟨a, b, hab, fun n ↦ hm.elim
      (fun hl ↦ (lt_or_ge _ _).elim (fun h ↦ Or.inl ((hl.2 n).1.mpr h))
        (fun h ↦ Or.inr ((hl.2 n).2.mpr h)))
      (fun hu ↦ let hlo := (isUpperMechanicalWord_iff_isLowerMechanicalWord hα0).mp hu
        (lt_or_ge _ _).elim (fun h ↦ Or.inr ((hlo.2 n).1.mpr h))
          (fun h ↦ Or.inl ((hlo.2 n).2.mpr h)))⟩,
      hm.elim (isBalancedWord_of_lowerMechanical hα0 hα1)
        (isBalancedWord_of_upperMechanical hα0 hα1),
      hm.elim (not_isEventuallyPeriodicWord_of_lowerMechanical hα0 hα1 hirr)
        (not_isEventuallyPeriodicWord_of_upperMechanical hα0 hα1 hirr)⟩⟩⟩

/-- Positive witness: the lower mechanical coding of slope $1 - \varphi^{-1} \in (0, 1)$ is
Sturmian, binary $1$-balanced, and aperiodic, alongside aperiodicity of `List.fibonacciWord`. -/
theorem sturmian_golden_mechanical_and_fibonacci_witness :
    let α₀ : ℝ := 1 - Real.goldenRatio⁻¹
    let w : ℕ → Bool := fun n ↦ decide (1 - α₀ ≤ Int.fract ((n : ℝ) * α₀))
    IsLowerMechanicalWord w false true 0 α₀ ∧ IsSturmianWord w ∧ IsBalancedWord w 1 ∧
      ¬ IsEventuallyPeriodicWord w ∧ ¬ IsEventuallyPeriodicWord List.fibonacciWord := by
  intro α₀ w
  have hα0 : 0 < α₀ := sub_pos.mpr (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  have hα1 : α₀ < 1 := sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans Real.one_lt_goldenRatio))
  have hirr : Irrational α₀ := by simpa only [one_div] using List.irrational_one_sub_inv_goldenRatio
  have hlow : IsLowerMechanicalWord w false true 0 α₀ := ⟨by decide, fun n ↦ by
    simp only [zero_add, w, decide_eq_false_iff_not, decide_eq_true_eq]; exact ⟨not_le, trivial⟩⟩
  exact ⟨hlow, isSturmianWord_of_mechanical hα0 hα1 hirr (Or.inl hlow),
    isBalancedWord_of_lowerMechanical hα0 hα1 hlow,
    not_isEventuallyPeriodicWord_of_lowerMechanical hα0 hα1 hirr hlow,
    fun ⟨p, hp, N, hper⟩ ↦ List.fibonacciWord_not_eventually_periodic p hp N hper⟩

/-- Negative sharpness witness: the alternating binary word `n ↦ n % 2 = 1` is eventually periodic
and hence not Sturmian. -/
theorem periodic_alternating_not_sturmian_witness :
    let w : ℕ → Bool := fun n ↦ decide (n % 2 = 1)
    IsEventuallyPeriodicWord w ∧ ¬ IsSturmianWord w := by
  intro w; have hep : IsEventuallyPeriodicWord w := ⟨2, by omega, 0, fun n _ ↦ by simp [w]⟩
  exact ⟨hep, fun hS ↦ by
    obtain ⟨n, hn⟩ := (morseHedlund_oneSided_iff_exists_le w).mp hep; have := hS n; omega⟩

end FineWilfMorseHedlundSturmian

end Dynamics.SoficSturmianGarside
