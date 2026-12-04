module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.SupersequenceCount

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic and Explicit Binary List-Decodable Deletion Codes

This module establishes the random-coding union bound and existence theorems for binary
list-decodable deletion codes:

1. **Tuple and subset list-decodability predicates (`TauCeti.IsTupleListDeletionCode`,
   `TauCeti.instDecidablePredIsTupleListDeletionCode`,
   `TauCeti.instDecidablePredFinsetIsListDeletionCode`,
   `TauCeti.isListDeletionCode_image_of_isTupleListDeletionCode`)**: relates indexed $M$-codeword
   tuples `Fin M → Fin m → α` to subset codes `Finset (Fin m → α)` and provides constructive
   decidability instances via canonical length-$\lceil(1 - \delta)m\rceil$ witnesses.
2. **Probabilistic random list-decodability bounds (`TauCeti.card_isTupleListDeletionCode_ge`,
   `TauCeti.card_powersetCard_isListDeletionCode_ge`)**: proves that for all `1 ≤ m`,
   `δ ∈ (0, 1 / 2]`, `1 ≤ L`, and `M ≤ 2 ^ ((1 - h(δ) - 3 / L) * m)`, at least a `1 - 2 ^ (-m)`
   fraction of both uniform $M$-tuples and uniform $M$-subsets (`powersetCard M univ`) are
   `(δ, L)` list-decodable from deletions.
3. **Near-$1/2$ binary list-decodable codes (`TauCeti.exists_binary_listDeletionCode_half_sub`)**:
   proves $1 - h(1 / 2 - \epsilon) \ge (2 / \ln 2) \epsilon^2$ via convexity and constructs binary
   $(1 / 2 - \epsilon, \lceil 6 / \epsilon^2 \rceil)$ list-decodable deletion codes of rate at
   least $\epsilon^2 / 4$.

## Main declarations

- `TauCeti.IsTupleListDeletionCode`, `TauCeti.isTupleListDeletionCode_def`,
  `TauCeti.instDecidablePredIsTupleListDeletionCode`,
  `TauCeti.instDecidablePredFinsetIsListDeletionCode`,
  `TauCeti.isListDeletionCode_image_of_isTupleListDeletionCode`
- `TauCeti.card_isTupleListDeletionCode_ge`, `TauCeti.card_powersetCard_isListDeletionCode_ge`
- `TauCeti.exists_binary_listDeletionCode_half_sub`
-/

@[expose] public section

open Finset Function Set
open scoped List

namespace TauCeti

/-! ### Tuple and subset list-decodability predicates -/

section BinaryListExistence

/-- An indexed tuple of codewords `F : Fin M → Fin m → α` is `(δ, L)` list-decodable from
deletions (with multiplicity) if every word `y : List α` of length at least `(1 - δ) * m` is a
subsequence of `F i` for at most `L` indices `i : Fin M`. -/
def IsTupleListDeletionCode {α : Type*} [DecidableEq α] {m M : ℕ} (δ : ℝ) (L : ℕ)
    (F : Fin M → Fin m → α) : Prop :=
  ∀ y : List α, (1 - δ) * (m : ℝ) ≤ (y.length : ℝ) →
    (Finset.univ.filter fun i : Fin M ↦ y <+ List.ofFn (F i)).card ≤ L

/-- Definitional unfolding of `TauCeti.IsTupleListDeletionCode`. -/
theorem isTupleListDeletionCode_def {α : Type*} [DecidableEq α] {m M : ℕ} (δ : ℝ) (L : ℕ)
    (F : Fin M → Fin m → α) :
    IsTupleListDeletionCode δ L F ↔
      ∀ y : List α, (1 - δ) * (m : ℝ) ≤ (y.length : ℝ) →
        (Finset.univ.filter fun i : Fin M ↦ y <+ List.ofFn (F i)).card ≤ L := Iff.rfl

/-- Decidability of `TauCeti.IsTupleListDeletionCode` over any finite alphabet. -/
noncomputable instance instDecidablePredIsTupleListDeletionCode {α : Type*} [Fintype α]
    [DecidableEq α] {m M : ℕ} (δ : ℝ) (L : ℕ) :
    DecidablePred (IsTupleListDeletionCode (α := α) (m := m) (M := M) δ L) := by
  intro F
  by_cases hδ : δ ≤ 1
  · set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    refine decidable_of_iff
      (∀ s : Fin ℓ → α,
        (Finset.univ.filter fun i : Fin M ↦ List.ofFn s <+ List.ofFn (F i)).card ≤ L) ?_
    rw [isTupleListDeletionCode_def]
    constructor
    · intro hs y hy
      have hℓ_le : ℓ ≤ y.length := Nat.ceil_le.mpr hy
      have hlen : (y.take ℓ).length = ℓ := by rw [List.length_take, Nat.min_eq_left hℓ_le]
      let s : Fin ℓ → α := wordOfList (y.take ℓ) hlen
      refine (Finset.card_le_card fun i hi ↦ ?_).trans (hs s)
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by rw [ofFn_wordOfList]; exact (List.take_sublist ℓ y).trans hi.2⟩
    · intro hF s
      apply hF (List.ofFn s)
      rw [List.length_ofFn]
      exact Nat.le_ceil _
  · push Not at hδ
    refine decidable_of_iff
      ((Finset.univ.filter fun i : Fin M ↦ ([] : List α) <+ List.ofFn (F i)).card ≤ L) ?_
    rw [isTupleListDeletionCode_def]
    constructor
    · intro hnil y _
      refine (Finset.card_le_card fun i hi ↦ ?_).trans hnil
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, List.nil_sublist _⟩
    · intro hF
      apply hF []
      simp only [List.length_nil, Nat.cast_zero]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith

/-- Decidability of `TauCeti.IsListDeletionCode δ L (C : Set (Fin m → α))` for finite codes `C`. -/
noncomputable instance instDecidablePredFinsetIsListDeletionCode {α : Type*} [Fintype α]
    [DecidableEq α] {m : ℕ} (δ : ℝ) (L : ℕ) :
    DecidablePred (fun C : Finset (Fin m → α) ↦ IsListDeletionCode δ L (C : Set (Fin m → α))) := by
  intro C
  by_cases hδ : δ ≤ 1
  · set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    refine decidable_of_iff
      (∀ s : Fin ℓ → α, (listDecodeDeletion C (List.ofFn s)).card ≤ L) ?_
    dsimp only
    rw [isListDeletionCode_iff_forall_length_eq_ceil hδ]
    constructor
    · intro hs y hy
      let s : Fin ℓ → α := wordOfList y hy
      have hset : {u ∈ (C : Set (Fin m → α)) | y <+ List.ofFn u} =
          ((listDecodeDeletion C (List.ofFn s) : Finset (Fin m → α)) : Set (Fin m → α)) := by
        ext u; simp [s, ofFn_wordOfList]
      rw [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact hs s
    · intro hC s
      have h := hC (List.ofFn s) List.length_ofFn
      have hset : {u ∈ (C : Set (Fin m → α)) | List.ofFn s <+ List.ofFn u} =
          ((listDecodeDeletion C (List.ofFn s) : Finset (Fin m → α)) : Set (Fin m → α)) := by
        ext u; simp
      rwa [hset, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h
  · push Not at hδ
    refine decidable_of_iff (C.card ≤ L) ?_
    dsimp only
    rw [isListDeletionCode_coe_iff]
    constructor
    · intro hle y _
      exact (Finset.card_filter_le C _).trans hle
    · intro hC
      have h0 : (1 - δ) * (m : ℝ) ≤ (([] : List α).length : ℝ) := by
        simp only [List.length_nil, Nat.cast_zero]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have h := hC [] h0
      have hall : listDecodeDeletion C [] = C := by
        ext u; simp
      rwa [hall] at h

/-- Every `(δ, L)` list-decodable codeword tuple `F` induces a `(δ, L)` list-decodable subset code
`Finset.univ.image F`. -/
theorem isListDeletionCode_image_of_isTupleListDeletionCode {α : Type*} [DecidableEq α]
    {m M : ℕ} {δ : ℝ} {L : ℕ} {F : Fin M → Fin m → α}
    (hF : IsTupleListDeletionCode δ L F) :
    IsListDeletionCode δ L ((Finset.univ.image F : Finset (Fin m → α)) : Set (Fin m → α)) := by
  rw [isListDeletionCode_coe_iff]
  intro y hy
  have hsub : listDecodeDeletion (Finset.univ.image F) y ⊆
      (Finset.univ.filter fun i : Fin M ↦ y <+ List.ofFn (F i)).image F := by
    intro u hu
    rw [mem_listDecodeDeletion_iff, Finset.mem_image] at hu
    rcases hu with ⟨⟨i, -, rfl⟩, hyu⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyu⟩, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hF y hy)

private lemma factorial_mul_choose_le_pow (n k : ℕ) :
    k.factorial * n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hch : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
        linarith [Nat.add_one_mul_choose_eq n k]
      calc
        (k + 1).factorial * (n + 1).choose (k + 1)
            = k.factorial * ((k + 1) * (n + 1).choose (k + 1)) := by
              rw [Nat.factorial_succ]; ring
        _ = k.factorial * ((n + 1) * n.choose k) := by rw [hch]
        _ = (n + 1) * (k.factorial * n.choose k) := by ring
        _ ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left _ (ih n)
        _ ≤ (n + 1) * (n + 1) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
        _ = (n + 1) ^ (k + 1) := by rw [pow_succ']

private lemma choose_mul_pow_le_choose_mul_pow (s N k : ℕ) (hs : s ≤ N) :
    s.choose k * N ^ k ≤ N.choose k * s ^ k := by
  suffices ∀ (j a b : ℕ), a ≤ b →
      j.factorial * (a.choose j * b ^ j) ≤ j.factorial * (b.choose j * a ^ j) from
    Nat.le_of_mul_le_mul_left (this k s N hs) (Nat.factorial_pos k)
  intro j
  induction j with
  | zero => intro a b _; simp
  | succ j ih =>
    intro a b hle
    cases a with
    | zero => simp
    | succ s' =>
      cases b with
      | zero => omega
      | succ N' =>
        have hs' : s' ≤ N' := by omega
        have hcs : (j + 1) * (s' + 1).choose (j + 1) = (s' + 1) * s'.choose j := by
          linarith [Nat.add_one_mul_choose_eq s' j]
        have hcN : (j + 1) * (N' + 1).choose (j + 1) = (N' + 1) * N'.choose j := by
          linarith [Nat.add_one_mul_choose_eq N' j]
        have hcross : s' * (N' + 1) ≤ N' * (s' + 1) := by nlinarith
        have hpow_cross : s' ^ j * (N' + 1) ^ j ≤ N' ^ j * (s' + 1) ^ j := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left hcross j
        have hih := ih s' N' hs'
        have hstep : j.factorial * s'.choose j * (N' + 1) ^ j ≤
            j.factorial * N'.choose j * (s' + 1) ^ j := by
          by_cases hN0 : N' = 0
          · subst hN0
            have hs0 : s' = 0 := by omega
            subst hs0; simp
          · have hN_pow_pos : 0 < N' ^ j := Nat.pow_pos (by omega)
            refine Nat.le_of_mul_le_mul_left ?_ hN_pow_pos
            calc
              N' ^ j * (j.factorial * s'.choose j * (N' + 1) ^ j)
                  = (j.factorial * (s'.choose j * N' ^ j)) * (N' + 1) ^ j := by ring
              _ ≤ (j.factorial * (N'.choose j * s' ^ j)) * (N' + 1) ^ j :=
                Nat.mul_le_mul_right _ hih
              _ = (j.factorial * N'.choose j) * (s' ^ j * (N' + 1) ^ j) := by ring
              _ ≤ (j.factorial * N'.choose j) * (N' ^ j * (s' + 1) ^ j) :=
                Nat.mul_le_mul_left _ hpow_cross
              _ = N' ^ j * (j.factorial * N'.choose j * (s' + 1) ^ j) := by ring
        calc
          (j + 1).factorial * ((s' + 1).choose (j + 1) * (N' + 1) ^ (j + 1))
              = j.factorial * (((j + 1) * (s' + 1).choose (j + 1)) * (N' + 1) ^ (j + 1)) := by
                rw [Nat.factorial_succ]; ring
          _ = j.factorial * (((s' + 1) * s'.choose j) * ((N' + 1) * (N' + 1) ^ j)) := by
                rw [hcs, pow_succ']
          _ = (s' + 1) * (N' + 1) * (j.factorial * s'.choose j * (N' + 1) ^ j) := by ring
          _ ≤ (s' + 1) * (N' + 1) * (j.factorial * N'.choose j * (s' + 1) ^ j) :=
                Nat.mul_le_mul_left _ hstep
          _ = j.factorial * (((N' + 1) * N'.choose j) * ((s' + 1) * (s' + 1) ^ j)) := by ring
          _ = j.factorial * (((j + 1) * (N' + 1).choose (j + 1)) * (s' + 1) ^ (j + 1)) := by
                rw [← hcN, pow_succ']
          _ = (j + 1).factorial * ((N' + 1).choose (j + 1) * (s' + 1) ^ (j + 1)) := by
                rw [Nat.factorial_succ]; ring

private lemma small_m_impossible_of_rate_bound {m L M : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4)
    (hL : 1 ≤ L) (hML : L + 1 ≤ M)
    (hM_ub : (M : ℝ) ≤ (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ))) :
    False := by
  have h1 : ((L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ)) :=
    (show ((L + 1 : ℕ) : ℝ) ≤ (M : ℝ) by exact_mod_cast hML).trans hM_ub
  by_cases hL3 : L ≤ 3
  · have hexp_nonpos : (1 - 3 / (L : ℝ)) * (m : ℝ) ≤ 0 := by
      have hdiv : 1 ≤ 3 / (L : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hL3)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hle1 : (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_nonpos
    have : ((L + 1 : ℕ) : ℝ) ≤ 1 := h1.trans hle1
    have hn : L + 1 ≤ 1 := by exact_mod_cast this
    omega
  · push Not at hL3
    by_cases hL16 : 16 ≤ L
    · have hexp_lt4 : (1 - 3 / (L : ℝ)) * (m : ℝ) < 4 := by
        have hlt1 : 1 - 3 / (L : ℝ) < 1 := by
          have : 0 < 3 / (L : ℝ) := by positivity
          linarith
        have hm_le4 : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
        nlinarith [show (0 : ℝ) < m by exact_mod_cast hm1]
      have hlt16 : (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ)) < 16 := by
        calc
          (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ)) < (2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt4
          _ = 16 := by norm_num
      have hge17 : (17 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 17 ≤ L + 1)
      linarith
    · have hmono : (1 - 3 / (L : ℝ)) * (m : ℝ) ≤ (1 - 3 / (L : ℝ)) * 4 := by
        have hpos : 0 ≤ 1 - 3 / (L : ℝ) := by
          have : 3 / (L : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
            (by exact_mod_cast (by omega : 3 ≤ L))
          linarith
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm4) hpos
      have h2le : ((L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * 4) :=
        h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmono)
      have hpow_r : (((L + 1 : ℕ) : ℝ)) ^ L ≤ ((2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * 4)) ^ L :=
        pow_le_pow_left₀ (by positivity) h2le L
      have hrhs_eq : ((2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * 4)) ^ L =
          ((2 ^ (4 * (L - 3)) : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hL0 : (L : ℝ) ≠ 0 := by positivity
        have hexp : (1 - 3 / (L : ℝ)) * 4 * (L : ℝ) = ((4 * (L - 3) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ L)]
          push_cast; field_simp [hL0]
        rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rw [hrhs_eq] at hpow_r
      have hnat : (L + 1) ^ L ≤ 2 ^ (4 * (L - 3)) := by exact_mod_cast hpow_r
      have hL_ge : 4 ≤ L := by omega
      have hL_lt : L < 16 := by omega
      interval_cases L <;> norm_num at hnat

private lemma list_failure_analytic_bound {m L M : ℕ} {δ : ℝ} (hm5 : 5 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hL : 1 ≤ L)
    (hM_ub : (M : ℝ) ≤
      (2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ))) :
    let ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    ((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) * (2 : ℝ) ^ ℓ *
      (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1) ≤
      (2 : ℝ) ^ (-(m : ℝ)) := by
  intro ℓ
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) ≤ m by positivity])
  have hch := choose_ceil_one_sub_le_two_rpow m hδ0 hδ1.le
  have hsub_le : ((m - ℓ + 1 : ℕ) : ℝ) ≤ δ * (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hℓm, Nat.cast_one]
    have : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
    linarith
  have h2ℓ_le : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((1 - δ) * (m : ℝ) + 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hnn : 0 ≤ (1 - δ) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg m)
    have : (ℓ : ℝ) < (1 - δ) * (m : ℝ) + 1 := Nat.ceil_lt_add_one hnn
    linarith
  have hfact_exp : (δ * (m : ℝ) + 1) ^ (L + 1) / ((L + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ ((δ * (m : ℝ) + 1) / Real.log 2) := by
    have hexp := Real.pow_div_factorial_le_exp (δ * (m : ℝ) + 1) (by positivity) (L + 1)
    have hrew : Real.exp (δ * (m : ℝ) + 1) = (2 : ℝ) ^ ((δ * (m : ℝ) + 1) / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    exact hexp.trans_eq hrew
  have hterm_ratio : (M : ℝ) * (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ≤
      (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (-(3 / (L : ℝ)) * (m : ℝ)) := by
    calc
      (M : ℝ) * (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m)
          ≤ (2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ)) *
              (((δ * (m : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ)) /
                (2 : ℝ) ^ m) := by
            apply mul_le_mul hM_ub
            · exact div_le_div_of_nonneg_right
                (mul_le_mul hsub_le hch (by positivity) (by positivity)) (by positivity)
            · positivity
            · positivity
      _ = (δ * (m : ℝ) + 1) *
            ((2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ)) *
              (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 δ) / (2 : ℝ) ^ (m : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (δ * (m : ℝ) + 1) * (2 : ℝ) ^ (-(3 / (L : ℝ)) * (m : ℝ)) := by
            congr 1
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
  have hpow_L1 : ((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) *
      (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1) ≤
      (2 : ℝ) ^ ((δ * (m : ℝ) + 1) / Real.log 2 +
        (-(3 / (L : ℝ)) * (m : ℝ)) * ((L + 1 : ℕ) : ℝ)) := by
    calc
      ((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) *
          (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1)
          = ((M : ℝ) * (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m)) ^ (L + 1) /
              ((L + 1).factorial : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]
      _ ≤ ((δ * (m : ℝ) + 1) * (2 : ℝ) ^ (-(3 / (L : ℝ)) * (m : ℝ))) ^ (L + 1) /
            ((L + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hterm_ratio (L + 1))
            (by positivity)
      _ = ((δ * (m : ℝ) + 1) ^ (L + 1) / ((L + 1).factorial : ℝ)) *
            ((2 : ℝ) ^ (-(3 / (L : ℝ)) * (m : ℝ))) ^ (L + 1) := by
          rw [mul_pow, mul_div_right_comm]
      _ ≤ (2 : ℝ) ^ ((δ * (m : ℝ) + 1) / Real.log 2) *
            (2 : ℝ) ^ ((-(3 / (L : ℝ)) * (m : ℝ)) * ((L + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_right hfact_exp (by positivity)
      _ = (2 : ℝ) ^ ((δ * (m : ℝ) + 1) / Real.log 2 +
            (-(3 / (L : ℝ)) * (m : ℝ)) * ((L + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    ((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) * (2 : ℝ) ^ ℓ *
        (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1)
        = (2 : ℝ) ^ ℓ * (((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) *
            (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1)) := by ring
    _ ≤ (2 : ℝ) ^ ((1 - δ) * (m : ℝ) + 1) *
          (2 : ℝ) ^ ((δ * (m : ℝ) + 1) / Real.log 2 +
            (-(3 / (L : ℝ)) * (m : ℝ)) * ((L + 1 : ℕ) : ℝ)) :=
        mul_le_mul h2ℓ_le hpow_L1 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (((1 - δ) * (m : ℝ) + 1) +
          ((δ * (m : ℝ) + 1) / Real.log 2 +
            (-(3 / (L : ℝ)) * (m : ℝ)) * ((L + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv_le : (δ * (m : ℝ) + 1) / Real.log 2 ≤ (δ * (m : ℝ) + 1) / 0.693 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2.le
        have h3L : (-(3 / (L : ℝ)) * (m : ℝ)) * ((L + 1 : ℕ) : ℝ) ≤ -3 * (m : ℝ) := by
          push_cast
          have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
          have heq : (-(3 / (L : ℝ)) * (m : ℝ)) * ((L : ℝ) + 1) =
              -3 * (m : ℝ) - 3 * (m : ℝ) / (L : ℝ) := by field_simp [hL0.ne']; ring
          have hnn : 0 ≤ 3 * (m : ℝ) / (L : ℝ) := by positivity
          linarith
        have hm5_r : (5 : ℝ) ≤ m := by exact_mod_cast hm5
        have hδm : δ * (m : ℝ) ≤ (m : ℝ) / 2 := by nlinarith
        have hdiv2 : (δ * (m : ℝ) + 1) / 0.693 ≤ 1.45 * (δ * (m : ℝ) + 1) := by
          rw [div_le_iff₀ (by norm_num)]
          linarith
        linarith

private lemma card_tuple_superseq_fiber_eq {m M k ℓ : ℕ} (S : Finset (Fin M)) (hScard : S.card = k)
    (s : Fin ℓ → Bool) :
    (Finset.univ.filter fun F : Fin M → Fin m → Bool ↦
      ∀ i ∈ S, List.ofFn s <+ List.ofFn (F i)).card =
      (superseqFinset m s).card ^ k * (2 ^ m) ^ (M - k) := by
  let eSplit : (Fin M → Fin m → Bool) ≃
      ((↥S → Fin m → Bool) × (↥Sᶜ → Fin m → Bool)) :=
    { toFun := fun F ↦ (fun i ↦ F i.1, fun i ↦ F i.1)
      invFun := fun p i ↦ if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun F ↦ by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨G, H⟩ ↦ by
        ext ⟨i, hi⟩
        · dsimp only; simp [hi]
        · have hnot : i ∉ S := Finset.mem_compl.mp hi
          dsimp only; simp [hnot] }
  have hbij : (Finset.univ.filter fun F : Fin M → Fin m → Bool ↦
      ∀ i ∈ S, List.ofFn s <+ List.ofFn (F i)).card =
      (((Finset.univ : Finset (↥S → Fin m → Bool)).filter
        fun G ↦ ∀ j : ↥S, G j ∈ superseqFinset m s) ×ˢ
        (Finset.univ : Finset (↥Sᶜ → Fin m → Bool))).card := by
    refine Finset.card_bij (fun F _ ↦ eSplit F) ?_ ?_ ?_
    · intro F hF
      rw [Finset.mem_filter] at hF
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩, Finset.mem_univ _⟩
      rw [mem_superseqFinset_iff]
      exact hF.2 j.1 j.2
    · intro F₁ _ F₂ _ h; exact eSplit.injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨eSplit.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩,
        eSplit.apply_symm_apply p⟩
      have h1 := hp.1.2 ⟨i, hi⟩
      rw [mem_superseqFinset_iff] at h1
      simpa [eSplit, hi] using h1
  rw [hbij, Finset.card_product]
  have hG : ((Finset.univ : Finset (↥S → Fin m → Bool)).filter
      fun G ↦ ∀ j : ↥S, G j ∈ superseqFinset m s).card =
      (superseqFinset m s).card ^ k := by
    have heq_pi : ((Finset.univ : Finset (↥S → Fin m → Bool)).filter
        fun G ↦ ∀ j : ↥S, G j ∈ superseqFinset m s) =
        Fintype.piFinset (fun _ : ↥S ↦ superseqFinset m s) := by
      ext G; simp [Fintype.mem_piFinset]
    rw [heq_pi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hScard]
  have hH : (Finset.univ : Finset (↥Sᶜ → Fin m → Bool)).card =
      (2 ^ m) ^ (M - k) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hScard]
  rw [hG, hH]

private lemma card_badTuples_le {m M L : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    let ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    ((Finset.univ : Finset (Fin M → Fin m → Bool)).filter
      fun F ↦ ¬ IsTupleListDeletionCode δ L F).card ≤
      M.choose (L + 1) * (2 ^ ℓ * (((m - ℓ + 1) * m.choose ℓ) ^ (L + 1) *
        (2 ^ m) ^ (M - (L + 1)))) := by
  intro ℓ
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by nlinarith [show (0 : ℝ) < m by exact_mod_cast hm])
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) ≤ m by positivity])
  have h2ℓ : m + 1 ≤ 2 * ℓ := by
    have hlt_r : (m : ℝ) < 2 * (ℓ : ℝ) := by
      have : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      nlinarith [show (0 : ℝ) < m by exact_mod_cast hm]
    have hlt_n : m < 2 * ℓ := by exact_mod_cast hlt_r
    omega
  have hbad_cov : ((Finset.univ : Finset (Fin M → Fin m → Bool)).filter
        fun F ↦ ¬ IsTupleListDeletionCode δ L F) ⊆
      ((Finset.univ : Finset (Fin M)).powersetCard (L + 1)).biUnion fun S ↦
        (Finset.univ : Finset (Fin ℓ → Bool)).biUnion fun s ↦
          Finset.univ.filter fun F : Fin M → Fin m → Bool ↦
            ∀ i ∈ S, List.ofFn s <+ List.ofFn (F i) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    have hnot := hF.2
    rw [isTupleListDeletionCode_def] at hnot
    push Not at hnot
    rcases hnot with ⟨y, hy_len, hy_gt⟩
    have hℓ_le_y : ℓ ≤ y.length := Nat.ceil_le.mpr hy_len
    have htake_len : (y.take ℓ).length = ℓ := by rw [List.length_take, Nat.min_eq_left hℓ_le_y]
    let s : Fin ℓ → Bool := wordOfList (y.take ℓ) htake_len
    have hsub_idx : (Finset.univ.filter fun i : Fin M ↦ y <+ List.ofFn (F i)) ⊆
        (Finset.univ.filter fun i : Fin M ↦ List.ofFn s <+ List.ofFn (F i)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      rw [ofFn_wordOfList]
      exact (List.take_sublist ℓ y).trans hi.2
    have hcard_ge : L + 1 ≤
        (Finset.univ.filter fun i : Fin M ↦ List.ofFn s <+ List.ofFn (F i)).card :=
      (Nat.succ_le_of_lt hy_gt).trans (Finset.card_le_card hsub_idx)
    rcases Finset.exists_subset_card_eq hcard_ge with ⟨S, hS_sub, hS_card⟩
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ F, fun i hi ↦ ?_⟩⟩
    exact (Finset.mem_filter.mp (hS_sub hi)).2
  calc
    ((Finset.univ : Finset (Fin M → Fin m → Bool)).filter
        fun F ↦ ¬ IsTupleListDeletionCode δ L F).card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard (L + 1),
            ((Finset.univ : Finset (Fin ℓ → Bool)).biUnion fun s ↦
              Finset.univ.filter fun F : Fin M → Fin m → Bool ↦
                ∀ i ∈ S, List.ofFn s <+ List.ofFn (F i)).card :=
      (Finset.card_le_card hbad_cov).trans Finset.card_biUnion_le
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard (L + 1),
          ∑ s : Fin ℓ → Bool,
            (Finset.univ.filter fun F : Fin M → Fin m → Bool ↦
              ∀ i ∈ S, List.ofFn s <+ List.ofFn (F i)).card :=
      Finset.sum_le_sum fun S _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin M)).powersetCard (L + 1),
          ∑ _ : Fin ℓ → Bool,
            (((m - ℓ + 1) * m.choose ℓ) ^ (L + 1) * (2 ^ m) ^ (M - (L + 1))) := by
      refine Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun s _ ↦ ?_
      rw [card_tuple_superseq_fiber_eq S (Finset.mem_powersetCard.mp hS).2 s]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left
          (card_superseqFinset_two_le_mul_choose Fintype.card_bool hℓ_pos hℓm h2ℓ s) (L + 1))
    _ = M.choose (L + 1) * (2 ^ ℓ * (((m - ℓ + 1) * m.choose ℓ) ^ (L + 1) *
          (2 ^ m) ^ (M - (L + 1)))) := by
      simp [Finset.card_powersetCard, Fintype.card_fin]

/-- **Probabilistic random tuple list-decodability bound**: for `1 ≤ m`, `δ ∈ (0, 1 / 2]`,
`1 ≤ L`, and `(M : ℝ) ≤ 2 ^ ((1 - h(δ) - 3 / L) * m)`, at least a `1 - 2 ^ (-m)` fraction of all
`M`-codeword tuples `F : Fin M → Fin m → Bool` are `(δ, L)` list-decodable from deletions. -/
theorem card_isTupleListDeletionCode_ge {m M L : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hL : 1 ≤ L)
    (hM_ub : (M : ℝ) ≤
      (2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ))) :
    (1 - (2 : ℝ) ^ (-(m : ℝ))) * (((2 ^ m) ^ M : ℕ) : ℝ) ≤
      (((Finset.univ : Finset (Fin M → Fin m → Bool)).filter
        (IsTupleListDeletionCode δ L)).card : ℝ) := by
  have huniv_card : (Finset.univ : Finset (Fin M → Fin m → Bool)).card = (2 ^ m) ^ M := by
    simp [Fintype.card_fin]
  by_cases hML : M ≤ L
  · have hall : (Finset.univ : Finset (Fin M → Fin m → Bool)).filter
        (IsTupleListDeletionCode δ L) = Finset.univ := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        isTupleListDeletionCode_def]
      intro y _
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hML)
    rw [hall, huniv_card]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    nlinarith [show (0 : ℝ) ≤ (((2 ^ m) ^ M : ℕ) : ℝ) by positivity]
  · push Not at hML
    have hδ_lt : δ < 1 / 2 := by
      rcases eq_or_lt_of_le hδ1 with rfl | hlt
      · rw [Real.qaryEntropyBase_two_half] at hM_ub
        have hexp_neg : (1 - 1 - 3 / (L : ℝ)) * (m : ℝ) < 0 := by
          have : 0 < 3 / (L : ℝ) := by positivity
          have : (0 : ℝ) < m := by exact_mod_cast hm
          nlinarith
        have hlt1 : (2 : ℝ) ^ ((1 - 1 - 3 / (L : ℝ)) * (m : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
        have hge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
        linarith
      · exact hlt
    have hm5 : 5 ≤ m := by
      by_contra hm_lt5
      have hm4 : m ≤ 4 := by omega
      have hM_ub' : (M : ℝ) ≤ (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ)) := by
        refine hM_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hent_nn := Real.qaryEntropyBase_nonneg 2 hδ0.le (by linarith)
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      exact small_m_impossible_of_rate_bound hm hm4 hL hML hM_ub'
    set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    let badTuples := (Finset.univ : Finset (Fin M → Fin m → Bool)).filter
      fun F ↦ ¬ IsTupleListDeletionCode δ L F
    have hsum_compl : badTuples.card +
        ((Finset.univ : Finset (Fin M → Fin m → Bool)).filter
          (IsTupleListDeletionCode δ L)).card = (2 ^ m) ^ M := by
      rw [add_comm, Finset.card_filter_add_card_filter_not, huniv_card]
    have hbad_nat := card_badTuples_le (M := M) (L := L) hm hδ0 hδ_lt
    have hbad_r : (badTuples.card : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) * (((2 ^ m) ^ M : ℕ) : ℝ) := by
      have h1 : (badTuples.card : ℝ) ≤
          (M.choose (L + 1) : ℝ) *
            ((2 : ℝ) ^ ℓ * ((((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ)) ^ (L + 1) *
              ((2 : ℝ) ^ m) ^ (M - (L + 1)))) := by
        exact_mod_cast hbad_nat
      have hch_fact : (M.choose (L + 1) : ℝ) ≤
          (M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast factorial_mul_choose_le_pow M (L + 1)
      have hpow_split : (((2 ^ m) ^ M : ℕ) : ℝ) =
          ((2 : ℝ) ^ m) ^ (L + 1) * ((2 : ℝ) ^ m) ^ (M - (L + 1)) := by
        push_cast
        rw [← pow_add, Nat.add_sub_of_le hML]
      have han := list_failure_analytic_bound hm5 hδ0 hδ_lt hL hM_ub
      calc
        (badTuples.card : ℝ)
            ≤ ((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) *
                ((2 : ℝ) ^ ℓ * ((((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ)) ^ (L + 1) *
                  ((2 : ℝ) ^ m) ^ (M - (L + 1)))) :=
          h1.trans (mul_le_mul_of_nonneg_right hch_fact (by positivity))
        _ = (((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) * (2 : ℝ) ^ ℓ *
              (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1)) *
              (((2 : ℝ) ^ m) ^ (L + 1) * ((2 : ℝ) ^ m) ^ (M - (L + 1))) := by
          rw [div_pow]
          field_simp [pow_ne_zero (L + 1) (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0))]
        _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * (((2 ^ m) ^ M : ℕ) : ℝ) := by
          rw [← hpow_split]
          exact mul_le_mul_of_nonneg_right han (by positivity)
    have hsum_r : (badTuples.card : ℝ) +
        (((Finset.univ : Finset (Fin M → Fin m → Bool)).filter
          (IsTupleListDeletionCode δ L)).card : ℝ) = (((2 ^ m) ^ M : ℕ) : ℝ) := by
      exact_mod_cast hsum_compl
    linarith

private lemma card_powersetCard_superset_eq {m M k : ℕ} (hMk : k ≤ M)
    (T : Finset (Fin m → Bool)) (hTcard : T.card = k) :
    (((Finset.univ : Finset (Fin m → Bool)).powersetCard M).filter fun C ↦ T ⊆ C).card =
      (2 ^ m - k).choose (M - k) := by
  have hc_univ : ((Finset.univ : Finset (Fin m → Bool)) \ T).card = 2 ^ m - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hTcard]
  rw [← hc_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun C _ ↦ C \ T) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ C) Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hC.2, hC.1.2, hTcard]
  · intro C₁ hC₁ C₂ hC₂ heq
    rw [Finset.mem_filter] at hC₁ hC₂
    rw [← Finset.sdiff_union_of_subset hC₁.2, ← Finset.sdiff_union_of_subset hC₂.2, heq]
  · intro D hD
    rw [Finset.mem_powersetCard] at hD
    have hdisj : Disjoint D T :=
      Finset.disjoint_left.mpr fun u huD huT ↦ (Finset.mem_sdiff.mp (hD.1 huD)).2 huT
    refine ⟨D ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      ?_⟩, Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hD.2, hTcard, Nat.sub_add_cancel hMk]

private lemma card_badSubsets_scaled_le {m M L : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2) (hML : L + 1 ≤ M) (hM_le_2m : M ≤ 2 ^ m) :
    let Ω := (Finset.univ : Finset (Fin m → Bool)).powersetCard M
    let ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    (2 ^ m) ^ (L + 1) *
      (Ω.filter fun C : Finset (Fin m → Bool) ↦
        ¬ IsListDeletionCode δ L (C : Set (Fin m → Bool))).card ≤
      Ω.card * M.choose (L + 1) * (2 ^ ℓ * ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1)) := by
  intro Ω ℓ
  have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by nlinarith [show (0 : ℝ) < m by exact_mod_cast hm])
  have hℓm : ℓ ≤ m := Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) ≤ m by positivity])
  have h2ℓ : m + 1 ≤ 2 * ℓ := by
    have hlt_r : (m : ℝ) < 2 * (ℓ : ℝ) := by
      have : (1 - δ) * (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
      nlinarith [show (0 : ℝ) < m by exact_mod_cast hm]
    have hlt_n : m < 2 * ℓ := by exact_mod_cast hlt_r
    omega
  let badSubsets := Ω.filter fun C : Finset (Fin m → Bool) ↦
    ¬ IsListDeletionCode δ L (C : Set (Fin m → Bool))
  have hΩ_card : Ω.card = (2 ^ m).choose M := by
    simp [Ω, Finset.card_powersetCard, Fintype.card_fin]
  have hbad_cov : badSubsets ⊆
      (Finset.univ : Finset (Fin ℓ → Bool)).biUnion fun s ↦
        ((superseqFinset m s).powersetCard (L + 1)).biUnion fun T ↦
          Ω.filter fun C : Finset (Fin m → Bool) ↦ T ⊆ C := by
    intro C hC
    rw [Finset.mem_filter] at hC
    rcases hC with ⟨hCΩ, hnot⟩
    rw [isListDeletionCode_iff_forall_length_eq_ceil (by linarith)] at hnot
    push Not at hnot
    rcases hnot with ⟨y, hy_len, hy_gt⟩
    let s : Fin ℓ → Bool := wordOfList y hy_len
    have hset_eq : {u ∈ (C : Set (Fin m → Bool)) | y <+ List.ofFn u} =
        (((C.filter fun u ↦ u ∈ superseqFinset m s) : Finset (Fin m → Bool)) :
          Set (Fin m → Bool)) := by
      ext u; simp [s, ofFn_wordOfList]
    rw [hset_eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hy_gt
    rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hy_gt) with ⟨T, hT_sub, hT_card⟩
    have hTC : T ⊆ C := fun u hu ↦ (Finset.mem_filter.mp (hT_sub hu)).1
    have hTsup : T ⊆ superseqFinset m s := fun u hu ↦ (Finset.mem_filter.mp (hT_sub hu)).2
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_univ s, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsup, hT_card⟩,
      Finset.mem_filter.mpr ⟨hCΩ, hTC⟩⟩
  have h1 : badSubsets.card ≤
      ∑ s : Fin ℓ → Bool,
        (superseqFinset m s).card.choose (L + 1) * (2 ^ m - (L + 1)).choose (M - (L + 1)) := by
    calc
      badSubsets.card ≤ ∑ s : Fin ℓ → Bool,
          (((superseqFinset m s).powersetCard (L + 1)).biUnion
            fun T ↦ Ω.filter fun C : Finset (Fin m → Bool) ↦ T ⊆ C).card :=
        (Finset.card_le_card hbad_cov).trans Finset.card_biUnion_le
      _ ≤ ∑ s : Fin ℓ → Bool,
            ∑ T ∈ (superseqFinset m s).powersetCard (L + 1),
              (Ω.filter fun C : Finset (Fin m → Bool) ↦ T ⊆ C).card :=
        Finset.sum_le_sum fun s _ ↦ Finset.card_biUnion_le
      _ = ∑ s : Fin ℓ → Bool,
            (superseqFinset m s).card.choose (L + 1) *
              (2 ^ m - (L + 1)).choose (M - (L + 1)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hc : ∀ T ∈ (superseqFinset m s).powersetCard (L + 1),
            (Ω.filter fun C : Finset (Fin m → Bool) ↦ T ⊆ C).card =
              (2 ^ m - (L + 1)).choose (M - (L + 1)) :=
          fun T hT ↦ card_powersetCard_superset_eq hML T (Finset.mem_powersetCard.mp hT).2
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hbinom_id : (2 ^ m).choose (L + 1) * (2 ^ m - (L + 1)).choose (M - (L + 1)) =
      (2 ^ m).choose M * M.choose (L + 1) :=
    (Nat.choose_mul (n := 2 ^ m) hML).symm
  have hch_pos : 0 < (2 ^ m).choose (L + 1) := Nat.choose_pos (hML.trans hM_le_2m)
  have hscaled : ((2 ^ m).choose (L + 1) * (2 ^ m) ^ (L + 1)) * badSubsets.card ≤
      (2 ^ m).choose (L + 1) * (Ω.card * M.choose (L + 1) *
        (2 ^ ℓ * ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1))) := by
    calc
      ((2 ^ m).choose (L + 1) * (2 ^ m) ^ (L + 1)) * badSubsets.card
          ≤ ∑ s : Fin ℓ → Bool,
              ((2 ^ m).choose (L + 1) * (2 ^ m) ^ (L + 1)) *
                ((superseqFinset m s).card.choose (L + 1) *
                  (2 ^ m - (L + 1)).choose (M - (L + 1))) := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h1
      _ ≤ ∑ _ : Fin ℓ → Bool,
            ((2 ^ m).choose (L + 1) * (2 ^ m - (L + 1)).choose (M - (L + 1))) *
              ((2 ^ m).choose (L + 1) * ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1)) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hs_le_2m : (superseqFinset m s).card ≤ 2 ^ m :=
              ((superseqFinset m s).card_le_univ).trans_eq
                (by simp [Fintype.card_fin])
            have hhyp := choose_mul_pow_le_choose_mul_pow
              (superseqFinset m s).card (2 ^ m) (L + 1) hs_le_2m
            have hsup_ub := card_superseqFinset_two_le_mul_choose
              Fintype.card_bool hℓ_pos hℓm h2ℓ s
            have hpow_ub : (superseqFinset m s).card ^ (L + 1) ≤
                ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1) :=
              Nat.pow_le_pow_left hsup_ub (L + 1)
            calc
              ((2 ^ m).choose (L + 1) * (2 ^ m) ^ (L + 1)) *
                  ((superseqFinset m s).card.choose (L + 1) *
                    (2 ^ m - (L + 1)).choose (M - (L + 1)))
                  = ((2 ^ m).choose (L + 1) * (2 ^ m - (L + 1)).choose (M - (L + 1))) *
                      ((superseqFinset m s).card.choose (L + 1) * (2 ^ m) ^ (L + 1)) := by ring
              _ ≤ ((2 ^ m).choose (L + 1) * (2 ^ m - (L + 1)).choose (M - (L + 1))) *
                    ((2 ^ m).choose (L + 1) * (superseqFinset m s).card ^ (L + 1)) :=
                  Nat.mul_le_mul_left _ hhyp
              _ ≤ ((2 ^ m).choose (L + 1) * (2 ^ m - (L + 1)).choose (M - (L + 1))) *
                    ((2 ^ m).choose (L + 1) * ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_ub)
      _ = (2 ^ m).choose (L + 1) * (Ω.card * M.choose (L + 1) *
            (2 ^ ℓ * ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, smul_eq_mul, hbinom_id, hΩ_card]
            ring
  exact Nat.le_of_mul_le_mul_left (by
    calc
      (2 ^ m).choose (L + 1) * ((2 ^ m) ^ (L + 1) * badSubsets.card)
          = ((2 ^ m).choose (L + 1) * (2 ^ m) ^ (L + 1)) * badSubsets.card := by ring
      _ ≤ (2 ^ m).choose (L + 1) * (Ω.card * M.choose (L + 1) *
            (2 ^ ℓ * ((m - ℓ + 1) * m.choose ℓ) ^ (L + 1))) := hscaled) hch_pos

/-- **Probabilistic uniform `M`-subset list-decodability bound**: for `1 ≤ m`, `δ ∈ (0, 1 / 2]`,
`1 ≤ L`, and `(M : ℝ) ≤ 2 ^ ((1 - h(δ) - 3 / L) * m)`, at least a `1 - 2 ^ (-m)` fraction of all
`M`-element codes `C ∈ powersetCard M univ` are `(δ, L)` list-decodable from deletions. -/
theorem card_powersetCard_isListDeletionCode_ge {m M L : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hL : 1 ≤ L)
    (hM_ub : (M : ℝ) ≤
      (2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ))) :
    let Ω := (Finset.univ : Finset (Fin m → Bool)).powersetCard M
    (1 - (2 : ℝ) ^ (-(m : ℝ))) * (Ω.card : ℝ) ≤
      ((Ω.filter fun C : Finset (Fin m → Bool) ↦
        IsListDeletionCode δ L (C : Set (Fin m → Bool))).card : ℝ) := by
  intro Ω
  have hM_le_2m : M ≤ 2 ^ m := by
    have hexp_le : (1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ) ≤ (m : ℝ) := by
      have hent := Real.qaryEntropyBase_nonneg 2 hδ0.le (by linarith)
      have h3L : 0 ≤ 3 / (L : ℝ) := by positivity
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have h1 : (M : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      calc
        (M : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) :=
          hM_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
        _ = ((2 ^ m : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast h1
  by_cases hML : M ≤ L
  · have hall : (Ω.filter fun C : Finset (Fin m → Bool) ↦
        IsListDeletionCode δ L (C : Set (Fin m → Bool))) = Ω := by
      ext C
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hC
      rw [isListDeletionCode_coe_iff]
      intro y _
      exact (Finset.card_filter_le C _).trans ((Finset.mem_powersetCard.mp hC).2.le.trans hML)
    rw [hall]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by positivity
    nlinarith [show (0 : ℝ) ≤ (Ω.card : ℝ) by positivity]
  · push Not at hML
    have hδ_lt : δ < 1 / 2 := by
      rcases eq_or_lt_of_le hδ1 with rfl | hlt
      · rw [Real.qaryEntropyBase_two_half] at hM_ub
        have hexp_neg : (1 - 1 - 3 / (L : ℝ)) * (m : ℝ) < 0 := by
          have : 0 < 3 / (L : ℝ) := by positivity
          have : (0 : ℝ) < m := by exact_mod_cast hm
          nlinarith
        have hlt1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hexp_neg
        have hge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
        linarith
      · exact hlt
    have hm5 : 5 ≤ m := by
      by_contra hm_lt5
      have hm4 : m ≤ 4 := by omega
      have hM_ub' : (M : ℝ) ≤ (2 : ℝ) ^ ((1 - 3 / (L : ℝ)) * (m : ℝ)) := by
        refine hM_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hent_nn := Real.qaryEntropyBase_nonneg 2 hδ0.le (by linarith)
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      exact small_m_impossible_of_rate_bound hm hm4 hL hML hM_ub'
    set ℓ := ⌈(1 - δ) * (m : ℝ)⌉₊
    let badSubsets := Ω.filter fun C : Finset (Fin m → Bool) ↦
      ¬ IsListDeletionCode δ L (C : Set (Fin m → Bool))
    have hsum_compl : badSubsets.card +
        (Ω.filter fun C : Finset (Fin m → Bool) ↦
          IsListDeletionCode δ L (C : Set (Fin m → Bool))).card = Ω.card := by
      rw [add_comm, Finset.card_filter_add_card_filter_not]
    have hcancel := card_badSubsets_scaled_le hm hδ0 hδ_lt hML hM_le_2m
    have hcancel_r : (((2 : ℝ) ^ m) ^ (L + 1)) * (badSubsets.card : ℝ) ≤
        (Ω.card : ℝ) * (M.choose (L + 1) : ℝ) *
          ((2 : ℝ) ^ ℓ * (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ)) ^ (L + 1)) := by
      exact_mod_cast hcancel
    have hch_fact : (M.choose (L + 1) : ℝ) ≤
        (M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast factorial_mul_choose_le_pow M (L + 1)
    have han := list_failure_analytic_bound hm5 hδ0 hδ_lt hL hM_ub
    rw [← le_div_iff₀' (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (L + 1))] at hcancel_r
    have hbad_r : (badSubsets.card : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) * (Ω.card : ℝ) := by
      calc
        (badSubsets.card : ℝ)
            ≤ ((Ω.card : ℝ) * ((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) *
                ((2 : ℝ) ^ ℓ * (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ)) ^ (L + 1))) /
                ((2 : ℝ) ^ m) ^ (L + 1) := by
              refine hcancel_r.trans (div_le_div_of_nonneg_right ?_ (by positivity))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hch_fact (by positivity)) (by positivity)
        _ = (((M : ℝ) ^ (L + 1) / ((L + 1).factorial : ℝ)) * (2 : ℝ) ^ ℓ *
              (((m - ℓ + 1 : ℕ) * m.choose ℓ : ℝ) / (2 : ℝ) ^ m) ^ (L + 1)) *
              (Ω.card : ℝ) := by
              rw [div_pow]; ring
        _ ≤ (2 : ℝ) ^ (-(m : ℝ)) * (Ω.card : ℝ) :=
              mul_le_mul_of_nonneg_right han (by positivity)
    have hsum_r : (badSubsets.card : ℝ) +
        ((Ω.filter fun C : Finset (Fin m → Bool) ↦
          IsListDeletionCode δ L (C : Set (Fin m → Bool))).card : ℝ) =
        (Ω.card : ℝ) := by exact_mod_cast hsum_compl
    linarith

private lemma one_sub_qaryEntropyBase_two_half_sub_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    (2 / Real.log 2) * ε ^ 2 ≤ 1 - Real.qaryEntropyBase 2 (1 / 2 - ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : ℝ → ℝ := fun x ↦
    (1 / 2 + x) * Real.log (1 + 2 * x) + (1 / 2 - x) * Real.log (1 - 2 * x) - 2 * x ^ 2
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
      HasDerivAt g (Real.log (1 + 2 * x) - Real.log (1 - 2 * x) - 4 * x) x := by
    intro x ⟨hx0, hx1⟩
    have hp1 : 0 < 1 + 2 * x := by linarith
    have hm1 : 0 < 1 - 2 * x := by linarith
    have hd1 : HasDerivAt (fun y ↦ (1 / 2 + y) * Real.log (1 + 2 * y))
        (1 * Real.log (1 + 2 * x) + (1 / 2 + x) * (2 / (1 + 2 * x))) x := by
      refine ((hasDerivAt_id x).const_add (1 / 2)).mul ?_
      have hlin : HasDerivAt (fun y ↦ 1 + 2 * y) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
      simpa [div_eq_inv_mul, mul_comm] using hlin.log hp1.ne'
    have hd2 : HasDerivAt (fun y ↦ (1 / 2 - y) * Real.log (1 - 2 * y))
        ((-1) * Real.log (1 - 2 * x) + (1 / 2 - x) * (-2 / (1 - 2 * x))) x := by
      have hl : HasDerivAt (fun y ↦ 1 / 2 - y) (-1) x := by
        convert (hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x) using 1
        · funext y; simp
        · norm_num
      refine hl.mul ?_
      have hlin : HasDerivAt (fun y ↦ 1 - 2 * y) (-2) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2) using 1
        · funext y; simp
        · norm_num
      simpa [div_eq_inv_mul, mul_comm] using hlin.log hm1.ne'
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      convert h using 1
      ring
    convert (hd1.add hd2).sub hd3 using 1
    field_simp [hp1.ne', hm1.ne']
    ring
  have hderiv2 : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
      0 ≤ Real.log (1 + 2 * x) - Real.log (1 - 2 * x) - 4 * x := by
    let φ : ℝ → ℝ := fun x ↦ Real.log (1 + 2 * x) - Real.log (1 - 2 * x) - 4 * x
    have hφ_deriv : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
        HasDerivAt φ (16 * x ^ 2 / (1 - 4 * x ^ 2)) x := by
      intro x ⟨_, hx1⟩
      have hp1 : 0 < 1 + 2 * x := by linarith
      have hm1 : 0 < 1 - 2 * x := by linarith
      have hd1 : HasDerivAt (fun y ↦ Real.log (1 + 2 * y)) (2 / (1 + 2 * x)) x := by
        have hlin : HasDerivAt (fun y ↦ 1 + 2 * y) 2 x := by
          convert ((hasDerivAt_id x).const_mul 2).const_add 1 using 1
          · funext y; simp
          · norm_num
        simpa [div_eq_mul_inv] using hlin.log hp1.ne'
      have hd2 : HasDerivAt (fun y ↦ Real.log (1 - 2 * y)) (-2 / (1 - 2 * x)) x := by
        have hlin : HasDerivAt (fun y ↦ 1 - 2 * y) (-2) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2) using 1
          · funext y; simp
          · norm_num
        simpa [div_eq_mul_inv] using hlin.log hm1.ne'
      have hd3 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      convert (hd1.sub hd2).sub hd3 using 1
      have h14 : 1 - 4 * x ^ 2 ≠ 0 := by nlinarith
      symm
      rw [eq_div_iff h14]
      have h1 : 2 / (1 + 2 * x) * (1 - 4 * x ^ 2) = 2 * (1 - 2 * x) := by
        rw [show 1 - 4 * x ^ 2 = (1 - 2 * x) * (1 + 2 * x) by ring, div_mul_eq_mul_div,
          mul_div_assoc, mul_div_cancel_right₀ _ hp1.ne']
      have h2 : (-2 / (1 - 2 * x)) * (1 - 4 * x ^ 2) = -2 * (1 + 2 * x) := by
        rw [show 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) by ring, div_mul_eq_mul_div,
          mul_div_assoc, mul_div_cancel_right₀ _ hm1.ne']
      linarith
    intro x hx
    have hmono_x : MonotoneOn φ (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro y hy
        exact (hφ_deriv y ⟨hy.1, hy.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact (hφ_deriv y ⟨hy.1.le, hy.2.trans hx.2⟩).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hφ_deriv y ⟨hy.1.le, hy.2.trans hx.2⟩).deriv]
        have : 0 < 1 - 4 * y ^ 2 := by nlinarith [hy.1, hy.2, hx.2]
        positivity
    simpa [φ] using hmono_x ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  have hg_mono : MonotoneOn g (Set.Icc 0 ε) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    · intro x hx
      exact (hderiv x ⟨hx.1, hx.2.trans_lt hε1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.trans hε1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.trans hε1⟩).deriv]
      exact hderiv2 x ⟨hx.1.le, hx.2.trans hε1⟩
  have hgε : 0 ≤ g ε := by
    have := hg_mono ⟨le_rfl, hε0⟩ ⟨hε0, le_rfl⟩ hε0
    simpa [g] using this
  have hid : 1 - Real.qaryEntropyBase 2 (1 / 2 - ε) - (2 / Real.log 2) * ε ^ 2 =
      g ε / Real.log 2 := by
    rw [Real.qaryEntropyBase_eq_logb]
    simp only [Nat.cast_ofNat]
    have h21 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
    rw [h21]
    have hp : 1 / 2 - ε = (1 - 2 * ε) / 2 := by ring
    have hm : 1 - (1 / 2 - ε) = (1 + 2 * ε) / 2 := by ring
    rw [hm, hp]
    simp only [Real.logb, g]
    rw [Real.log_div (by linarith : 1 - 2 * ε ≠ 0) (by norm_num),
      Real.log_div (by linarith : 1 + 2 * ε ≠ 0) (by norm_num)]
    field_simp [hlog2_pos.ne']
    ring
  have hdiv_nn : 0 ≤ g ε / Real.log 2 := div_nonneg hgε hlog2_pos.le
  linarith

/-- **Explicit near-$1/2$ binary list-decodable deletion code**: for every `ε ∈ (0, 1 / 2)` and
`1 ≤ m`, there exists a finite binary code `C : Finset (Fin m → Bool)` achieving rate at least
`ε ^ 2 / 4` that is `(1 / 2 - ε, ⌈6 / ε ^ 2⌉₊)` list-decodable from deletions. -/
theorem exists_binary_listDeletionCode_half_sub {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C : Finset (Fin m → Bool),
      C.Nonempty ∧
      IsListDeletionCode (1 / 2 - ε) ⌈6 / ε ^ 2⌉₊ (C : Set (Fin m → Bool)) ∧
      ε ^ 2 / 4 ≤ blockCodeRate C := by
  let δ := 1 / 2 - ε
  have hδ_eq : δ = 1 / 2 - ε := rfl
  set L := ⌈6 / ε ^ 2⌉₊
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have h3L : 3 / (L : ℝ) ≤ ε ^ 2 / 2 := by
    have hge : 6 / ε ^ 2 ≤ (L : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ ε ^ 2 / 2 by positivity)
    have h6 : (ε ^ 2 / 2) * (6 / ε ^ 2) = 3 := by field_simp [hε0.ne']; ring
    linarith
  have hent := one_sub_qaryEntropyBase_two_half_sub_ge hε0.le hε1
  have h2ln2 : (2 : ℝ) ≤ 2 / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_two_lt_d9]
  have hgap : ε ^ 2 ≤ 1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ) := by
    have h1 : 2 * ε ^ 2 ≤ (2 / Real.log 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right h2ln2 (by positivity)
    rw [hδ_eq]
    linarith [sq_nonneg ε]
  by_cases hsmall : ε ^ 2 * (m : ℝ) < 4
  · have hL24 : 24 ≤ L := by
      have : (24 : ℝ) < 6 / ε ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hle : (24 : ℝ) ≤ (L : ℝ) := this.le.trans (Nat.le_ceil _)
      exact_mod_cast hle
    have hceil_le2 : ⌈(2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ))⌉₊ ≤ 2 := by
      apply Nat.ceil_le.mpr
      have hexp_lt1 : (ε ^ 2 / 4) * (m : ℝ) < 1 := by linarith
      calc
        (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_lt1.le
        _ = ((2 : ℕ) : ℝ) := by norm_num
    set M := ⌈(2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ))⌉₊
    have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
    have hM_le_2m : M ≤ 2 ^ m := hceil_le2.trans (Nat.le_self_pow (by omega) 2)
    have hcard_univ : M ≤ (Finset.univ : Finset (Fin m → Bool)).card := by
      simpa [Fintype.card_fin] using hM_le_2m
    rcases Finset.exists_subset_card_eq hcard_univ with ⟨C, -, hCcard⟩
    refine ⟨C, Finset.card_pos.mp (hCcard ▸ hM_pos), ?_, ?_⟩
    · rw [isListDeletionCode_coe_iff]
      intro y _
      exact (Finset.card_filter_le C _).trans (by omega)
    · rw [blockCodeRate_of_card_two Fintype.card_bool, le_div_iff₀ (by exact_mod_cast hm)]
      have hge : (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ)) ≤ (C.card : ℝ) := by
        rw [hCcard]; exact Nat.le_ceil _
      have hlg := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hge
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlg
  · push Not at hsmall
    set M := ⌈(2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ))⌉₊
    have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
    have hM_ub : (M : ℝ) ≤
        (2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ)) := by
      have hlt : (M : ℝ) < (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      calc
        (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ)) := by linarith
        _ = (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
        _ ≤ (2 : ℝ) ^ (ε ^ 2 * (m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
        _ ≤ (2 : ℝ) ^ ((1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hgap (by positivity))
    have hprob := card_powersetCard_isListDeletionCode_ge hm
      (by rw [hδ_eq]; linarith) (by rw [hδ_eq]; linarith) hL_pos hM_ub
    dsimp only at hprob
    have hM_le_2m : M ≤ 2 ^ m := by
      have hexp_le : (1 - Real.qaryEntropyBase 2 δ - 3 / (L : ℝ)) * (m : ℝ) ≤ (m : ℝ) := by
        have hent0 := Real.qaryEntropyBase_nonneg (x := δ) 2
          (by rw [hδ_eq]; linarith) (by rw [hδ_eq]; linarith)
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h3L0 : 0 ≤ 3 / (L : ℝ) := by positivity
        nlinarith
      have h1 : (M : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        calc
          (M : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) :=
            hM_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
          _ = ((2 ^ m : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact_mod_cast h1
    have hΩ_pos : 0 < ((Finset.univ : Finset (Fin m → Bool)).powersetCard M).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.choose_pos hM_le_2m
    have h1m2 : 0 < 1 - (2 : ℝ) ^ (-(m : ℝ)) := by
      have hlt1 : (2 : ℝ) ^ (-(m : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (neg_neg_of_pos (by exact_mod_cast hm))
      linarith
    have hflt_pos : 0 < (((Finset.univ : Finset (Fin m → Bool)).powersetCard M).filter
        fun C : Finset (Fin m → Bool) ↦
          IsListDeletionCode δ L (C : Set (Fin m → Bool))).card := by
      have hr : (0 : ℝ) < ((((Finset.univ : Finset (Fin m → Bool)).powersetCard M).filter
          fun C : Finset (Fin m → Bool) ↦
            IsListDeletionCode δ L (C : Set (Fin m → Bool))).card : ℝ) :=
        lt_of_lt_of_le (mul_pos h1m2 (by exact_mod_cast hΩ_pos)) hprob
      exact_mod_cast hr
    rcases Finset.card_pos.mp hflt_pos with ⟨C, hC⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
    refine ⟨C, Finset.card_pos.mp (hC.1.2 ▸ hM_pos), hC.2, ?_⟩
    rw [blockCodeRate_of_card_two Fintype.card_bool, le_div_iff₀ (by exact_mod_cast hm)]
    have hge : (2 : ℝ) ^ ((ε ^ 2 / 4) * (m : ℝ)) ≤ (C.card : ℝ) := by
      rw [hC.1.2]; exact Nat.le_ceil _
    have hlg := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hge
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlg

end BinaryListExistence

end TauCeti
