module

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.Oracle
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

public section

namespace PaperLib.Computability.Complexity.RandomizedReductions

/-!
# Randomized coRP Many-One and Zero-Error ZPP Turing Reductions with Downward Self-Reduction

This module formalizes:
1. Promise problems (`Cslib.Complexity.PromiseProblem`), `PromiseNP` (`IsPromiseNP`), and
   deterministic polynomial-time many-one reductions (`PolyManyOneReduction`).
2. Finite-coin probability spaces (`coinProb`) with union bounds and independent block products.
3. Probabilistic oracle machines (`ProbOracleMachine`) built on adaptive oracle programs
   (`OracleProg`) and certified via `Cslib.Probability.IsOraclePPTOn`, together with
   geometric-repetition amplification for Las Vegas machines.
4. One-sided error `coRP` many-one reductions (`CoRPManyOneReduction`,
   `InvPolyErrCoRPManyOneReduction`) and zero-error `ZPP` Turing reductions
   (`ZPPTuringReduction`).
5. 3-SAT (`ThreeCNF`), binary encoding (`encThreeCNF`), variable restriction, and
   amplification arithmetic (`amp_error_bound`, `ampQueryProg`).

## References

* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press (2009), ISBN `978-0-521-42426-4`, DOI `10.1017/CBO9780511804090`, Zbl `1193.68112`.
-/

/-! ### Section 1: Promise Problems and Consistent Oracles -/

/-- A promise problem over an instance type `α` consists of disjoint sets of YES and NO
instances (reusing `Cslib.Complexity.PromiseProblem`). -/
abbrev PromiseProblem (α : Type*) : Type _ :=
  Cslib.Complexity.PromiseProblem α

/-- Any decision language `L : Set α` induces a promise problem with `yes = L` and `no = Lᶜ`. -/
abbrev PromiseProblem.ofLanguage {α : Type*} (L : Set α) : PromiseProblem α :=
  Cslib.Complexity.PromiseProblem.ofSet L

/-- An oracle `O : β → Bool` is consistent with a promise problem `Q` if it answers `true` on
all YES instances and `false` on all NO instances (and arbitrarily outside the promise). -/
abbrev PromiseProblem.IsConsistentOracle {β : Type*} (Q : PromiseProblem β) (O : β → Bool) :
    Prop :=
  Q.SolvedBy O

/-- A promise problem `P` belongs to `PromiseNP` (with respect to binary encoding `enc`) if there
are a polynomial witness length bound `p` and a polynomial-time computable boolean verifier `V`
accepting at least one `p(|enc x|)`-bit witness for every YES instance and rejecting all
`p(|enc x|)`-bit witnesses for every NO instance. Coincides with `Cslib.Complexity.PromiseNP enc`.
-/
def IsPromiseNP {α : Type} (enc : α ↪ List Bool) (P : PromiseProblem α) : Prop :=
  P ∈ Cslib.Complexity.PromiseNP enc

/-- Characterization of `IsPromiseNP` in terms of an explicit polynomial-time Turing machine
verifier and polynomial witness length bound. -/
theorem isPromiseNP_iff {α : Type} {enc : α ↪ List Bool} {P : PromiseProblem α} :
    IsPromiseNP enc P ↔
      ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
        Turing.MultiTapeTM.ComputableInPolyTime V
          (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBool ∧
        (∀ x ∈ P.yes, ∃ w : List Bool, w.length = p.eval (enc x).length ∧ V (x, w) = true) ∧
        ∀ x ∈ P.no, ∀ w : List Bool, w.length = p.eval (enc x).length → V (x, w) = false :=
  Cslib.Complexity.mem_PromiseNP_iff

/-- A deterministic polynomial-time many-one reduction between promise problems with respect to
binary encodings `encA` and `encB`. -/
structure PolyManyOneReduction {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) where
  /-- The reduction map. -/
  map : α → β
  /-- `map` is computable in polynomial time relative to `(encA, encB)`. -/
  computable : Turing.MultiTapeTM.ComputableInPolyTime map encA encB
  /-- YES instances map to YES instances. -/
  map_yes : ∀ x ∈ P.yes, map x ∈ Q.yes
  /-- NO instances map to NO instances. -/
  map_no : ∀ x ∈ P.no, map x ∈ Q.no

/-- Every `PolyManyOneReduction` has polynomially bounded encoded output length. -/
theorem PolyManyOneReduction.exists_sizePoly {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {P : PromiseProblem α} {Q : PromiseProblem β}
    (R : PolyManyOneReduction encA encB P Q) :
    ∃ sizePoly : Polynomial ℕ, ∀ x, (encB (R.map x)).length ≤ sizePoly.eval (encA x).length :=
  R.computable.polyBounded_length.exists_polynomial

/-- Existence of a deterministic polynomial-time many-one reduction from `P` to `Q`. -/
@[expose] def PolyManyOneReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) : Prop :=
  Nonempty (PolyManyOneReduction encA encB P Q)

/-- Equivalence between `PolyManyOneReducible` and
`Cslib.Complexity.PromiseProblem.PolyTimeReducible`. -/
theorem polyManyOneReducible_iff_cslib {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {P : PromiseProblem α} {Q : PromiseProblem β} :
    PolyManyOneReducible encA encB P Q ↔
      Cslib.Complexity.PromiseProblem.PolyTimeReducible encA encB P Q :=
  ⟨fun ⟨R⟩ => ⟨R.map, R.computable, R.map_yes, R.map_no⟩,
   fun ⟨f, hf, hy, hn⟩ => ⟨⟨f, hf, hy, hn⟩⟩⟩

/-- Evaluation of a polynomial with natural-number coefficients is monotone on `ℕ`. -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### Section 2: Finite-Coin Probability Space -/

/-- Uniform probability of an event `E` over `m` independent fair coin flips. -/
noncomputable def coinProb {m : ℕ} (E : (Fin m → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ m

lemma coinProb_nonneg {m : ℕ} (E : (Fin m → Bool) → Prop) :
    0 ≤ coinProb E := by
  unfold coinProb
  positivity

lemma coinProb_le_one {m : ℕ} (E : (Fin m → Bool) → Prop) :
    coinProb E ≤ 1 := by
  unfold coinProb
  let := Classical.decPred E
  rw [div_le_one (by positivity)]
  have hcard : (Finset.univ.filter E).card ≤ 2 ^ m := by
    calc (Finset.univ.filter E).card
      _ ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ m := by simp
  exact_mod_cast hcard

lemma coinProb_of_forall {m : ℕ} {E : (Fin m → Bool) → Prop} (h : ∀ r, E r) :
    coinProb E = 1 := by
  unfold coinProb
  let := Classical.decPred E
  rw [Finset.filter_true_of_mem (fun r _ => h r), Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

lemma coinProb_eq_zero_of_forall_not {m : ℕ} {E : (Fin m → Bool) → Prop} (h : ∀ r, ¬ E r) :
    coinProb E = 0 := by
  unfold coinProb
  classical
  simp [Finset.filter_eq_empty_iff.mpr fun r _ => h r]

lemma coinProb_mono {m : ℕ} {E F : (Fin m → Bool) → Prop} (h : ∀ r, E r → F r) :
    coinProb E ≤ coinProb F := by
  classical
  unfold coinProb
  gcongr
  exact h _

lemma coinProb_not {m : ℕ} (E : (Fin m → Bool) → Prop) :
    coinProb (fun r => ¬ E r) = 1 - coinProb E := by
  unfold coinProb
  have h1 :
      (@Finset.filter _ (fun r => ¬ E r) (Classical.decPred _) Finset.univ).card +
      (@Finset.filter _ E (Classical.decPred _) Finset.univ).card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion :
          @Finset.filter _ (fun r => ¬ E r) (Classical.decPred _) Finset.univ ∪
          @Finset.filter _ E (Classical.decPred _) Finset.univ = Finset.univ := by
        ext r
        simp
        tauto
      rw [hunion]
      simp
    · rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      exact hr1 hr2
  have h2 :
      ((@Finset.filter _ (fun r => ¬ E r) (Classical.decPred _) Finset.univ).card : ℝ) +
      ((@Finset.filter _ E (Classical.decPred _) Finset.univ).card : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast h1
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, h2, div_self hne]

/-- A single fair coin flip yields any Boolean outcome with probability `1 / 2`. -/
lemma coinProb_single_eq (b : Bool) :
    coinProb (fun r : Fin 1 → Bool => r 0 = b) = 1 / 2 := by
  have hc : (Finset.univ.filter (fun r : Fin 1 → Bool => r 0 = b)).card = 1 := by
    cases b <;> decide
  unfold coinProb
  rw [show (@Finset.filter (Fin 1 → Bool) (fun r => r 0 = b) (Classical.decPred _)
      Finset.univ) = Finset.univ.filter (fun r : Fin 1 → Bool => r 0 = b) from
    Finset.filter_congr_decidable .., hc]
  norm_num

lemma coinProb_or_le {m : ℕ} (E F : (Fin m → Bool) → Prop) :
    coinProb (fun r => E r ∨ F r) ≤ coinProb E + coinProb F := by
  unfold coinProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ?_
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hr ⊢
  exact hr

/-- Finite union bound over `Fin k` in the uniform coin-flip space. -/
lemma coinProb_exists_le {m k : ℕ} (E : Fin k → (Fin m → Bool) → Prop) :
    coinProb (fun r => ∃ i : Fin k, E i r) ≤ ∑ i : Fin k, coinProb (E i) := by
  induction k with
  | zero =>
    rw [coinProb_eq_zero_of_forall_not (fun _ ⟨i, _⟩ => Fin.elim0 i)]
    simp
  | succ k ih =>
    calc
      coinProb (fun r => ∃ i : Fin (k + 1), E i r)
          ≤ coinProb (fun r => E 0 r ∨ ∃ i : Fin k, E i.succ r) :=
            coinProb_mono (fun _ h => Fin.exists_fin_succ.mp h)
      _ ≤ coinProb (E 0) + coinProb (fun r => ∃ i : Fin k, E i.succ r) :=
            coinProb_or_le _ _
      _ ≤ coinProb (E 0) + ∑ i : Fin k, coinProb (E i.succ) :=
            add_le_add le_rfl (ih (fun i => E i.succ))
      _ = ∑ i : Fin (k + 1), coinProb (E i) :=
            (Fin.sum_univ_succ (fun i => coinProb (E i))).symm

/-- Extract the first `m` coins from a tape of length `M ≥ m`. -/
@[expose] def takeCoins {m M : ℕ} (h : m ≤ M) (r : Fin M → Bool) : Fin m → Bool :=
  fun j => r ⟨j.1, lt_of_lt_of_le j.2 h⟩

/-- Taking a prefix of a uniform coin tape preserves event probabilities. -/
lemma coinProb_takeCoins {m M : ℕ} (h : m ≤ M) (E : (Fin m → Bool) → Prop) :
    coinProb (fun r : Fin M → Bool => E (takeCoins h r)) = coinProb E := by
  unfold coinProb
  classical
  have hcard : (Finset.univ.filter (fun r : Fin M → Bool => E (takeCoins h r))).card =
      (Finset.univ.filter E).card * 2 ^ (M - m) := by
    have hprod : ((Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Fin (M - m) → Bool))).card =
        (Finset.univ.filter E).card * 2 ^ (M - m) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij
      (fun r _ => (takeCoins h r, fun j : Fin (M - m) => r ⟨m + j.1, by omega⟩)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ heq
      simp only [Prod.mk.injEq] at heq
      funext k
      by_cases hk : k.1 < m
      · have h1 := congrFun heq.1 ⟨k.1, hk⟩
        simpa [takeCoins] using h1
      · have h2 := congrFun heq.2 ⟨k.1 - m, by omega⟩
        have hk' : (⟨m + (k.1 - m), by omega⟩ : Fin M) = k := by
          ext
          dsimp
          omega
        simpa [hk'] using h2
    · rintro ⟨r₁, r₂⟩ hb
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hb
      refine ⟨fun k => if hk : k.1 < m then r₁ ⟨k.1, hk⟩ else r₂ ⟨k.1 - m, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : takeCoins h (fun k => if hk : k.1 < m then r₁ ⟨k.1, hk⟩ else
            r₂ ⟨k.1 - m, by omega⟩) = r₁ := by
          funext j
          simp [takeCoins, j.2]
        rwa [ht]
      · refine Prod.ext ?_ ?_
        · funext j
          simp [takeCoins, j.2]
        · funext j
          have hj : ¬ (m + j.1 < m) := by omega
          simp only [hj, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega
  rw [hcard]
  push_cast
  have hM : (2 : ℝ) ^ M = (2 : ℝ) ^ m * (2 : ℝ) ^ (M - m) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [hM, mul_div_mul_right _ _ (by positivity)]

/-- Split a coin tape of length `k * m` into `k` disjoint blocks of length `m`. -/
@[expose] def splitBlock (k m : ℕ) (r : Fin (k * m) → Bool) (i : Fin k) : Fin m → Bool :=
  fun j => r ⟨i.1 * m + j.1, by
    calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * m := by rw [Nat.succ_mul]
      _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)⟩

/-- Each individual block of `splitBlock` is uniformly distributed. -/
lemma coinProb_splitBlock {k m : ℕ} (i : Fin k) (E : (Fin m → Bool) → Prop) :
    coinProb (fun r : Fin (k * m) → Bool => E (splitBlock k m r i)) = coinProb E := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hm : m ≤ k * m := Nat.le_mul_of_pos_left m hk
  by_cases hi0 : i.1 = 0
  · rw [← coinProb_takeCoins hm E]
    congr 1
    funext r
    congr 1
    funext j
    simp only [splitBlock, takeCoins, hi0, zero_mul, zero_add]
  · let swapBlock : Fin (k * m) → Fin (k * m) := fun x =>
      if h1 : x.1 < m then
        ⟨i.1 * m + x.1, by
          calc i.1 * m + x.1 < i.1 * m + m := Nat.add_lt_add_left h1 _
            _ = (i.1 + 1) * m := by rw [Nat.succ_mul]
            _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)⟩
      else if h2 : i.1 * m ≤ x.1 ∧ x.1 < (i.1 + 1) * m then
        ⟨x.1 - i.1 * m, by
          have : x.1 - i.1 * m < m := by
            rw [Nat.succ_mul] at h2
            omega
          exact lt_of_lt_of_le this hm⟩
      else x
    have h_inv : ∀ x, swapBlock (swapBlock x) = x := by
      intro x
      by_cases h1 : x.1 < m
      · have hge : m ≤ i.1 * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hi0)
        have hnot : ¬ (i.1 * m + x.1 < m) := by omega
        have hin : i.1 * m ≤ i.1 * m + x.1 ∧ i.1 * m + x.1 < (i.1 + 1) * m := by
          rw [Nat.succ_mul]
          omega
        ext
        simp only [swapBlock, h1, ↓reduceDIte, hnot, hin, and_self]
        omega
      · by_cases h2 : i.1 * m ≤ x.1 ∧ x.1 < (i.1 + 1) * m
        · have hlt : x.1 - i.1 * m < m := by
            rw [Nat.succ_mul] at h2
            omega
          ext
          simp only [swapBlock, h1, h2, and_self, ↓reduceDIte, hlt]
          omega
        · simp only [swapBlock, h1, h2, ↓reduceDIte]
    rw [← coinProb_takeCoins hm E]
    unfold coinProb
    congr 1
    norm_cast
    refine Finset.card_bij (fun r _ => r ∘ swapBlock) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      convert hr using 1
      funext j
      simp only [takeCoins, splitBlock, Function.comp_apply, swapBlock, j.2, ↓reduceDIte]
    · intro r₁ _ r₂ _ h
      funext x
      have hx := congr_fun h (swapBlock x)
      simp only [Function.comp_apply, h_inv] at hx
      exact hx
    · intro r hr
      refine ⟨r ∘ swapBlock, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        convert hr using 1
        funext j
        simp only [takeCoins, splitBlock, Function.comp_apply]
        have hjs : swapBlock ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = ⟨i.1 * m + j.1, by
          calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
            _ = (i.1 + 1) * m := by rw [Nat.succ_mul]
            _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)⟩ := by
          ext
          simp only [swapBlock, j.2, ↓reduceDIte]
        rw [← hjs, h_inv]
      · funext x
        simp only [Function.comp_apply, h_inv]

/-- Pointwise evaluation of `takeCoins`. -/
@[simp] lemma takeCoins_apply {m M : ℕ} (h : m ≤ M) (r : Fin M → Bool) (j : Fin m) :
    takeCoins h r j = r ⟨j.1, lt_of_lt_of_le j.2 h⟩ := rfl

/-- Converting `takeCoins` to a bit list takes the `m`-element prefix of `List.ofFn r`. -/
lemma list_ofFn_takeCoins {m M : ℕ} (h : m ≤ M) (r : Fin M → Bool) :
    List.ofFn (takeCoins h r) = (List.ofFn r).take m := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp [h]
  · simp [takeCoins]

/-- Pointwise evaluation of `splitBlock`. -/
@[simp] lemma splitBlock_apply (k m : ℕ) (r : Fin (k * m) → Bool) (i : Fin k) (j : Fin m) :
    splitBlock k m r i j = r ⟨i.1 * m + j.1, by
      calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * m := by rw [Nat.succ_mul]
        _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)⟩ := rfl

/-- Converting `splitBlock` to a bit list drops `i.1 * m` bits and takes `m` bits. -/
lemma list_ofFn_splitBlock (k m : ℕ) (r : Fin (k * m) → Bool) (i : Fin k) :
    List.ofFn (splitBlock k m r i) = ((List.ofFn r).drop (i.1 * m)).take m := by
  refine List.ext_getElem ?_ fun t ht1 ht2 => ?_
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    have hle : i.1 * m + m ≤ k * m := by
      calc i.1 * m + m = (i.1 + 1) * m := by rw [Nat.succ_mul]
        _ ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
    omega
  · simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, splitBlock_apply]

/-- The probability that an event holds simultaneously on all `k` independent blocks equals the
`k`-th power of the single-block probability. -/
lemma coinProb_splitBlock_forall {k m : ℕ} (E : (Fin m → Bool) → Prop) :
    coinProb (fun r : Fin (k * m) → Bool => ∀ i : Fin k, E (splitBlock k m r i)) =
      (coinProb E) ^ k := by
  let e : (Fin (k * m) → Bool) ≃ (Fin k → Fin m → Bool) :=
    { toFun := splitBlock k m
      invFun := fun f t =>
        have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at t
          exact Fin.elim0 t
        f ⟨t.1 / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 (mul_comm k m))⟩
          ⟨t.1 % m, Nat.mod_lt _ hm⟩
      left_inv := fun r => by
        funext t
        have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at t
          exact Fin.elim0 t
        simp only [splitBlock]
        congr 1
        ext
        exact Nat.div_add_mod' t.1 m
      right_inv := fun f => by
        funext i j
        have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
          rw [h] at j
          exact Fin.elim0 j
        simp only [splitBlock]
        congr 1
        · ext
          dsimp only
          rw [mul_comm i.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, add_zero]
        · ext
          dsimp only
          rw [mul_comm i.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2] }
  unfold coinProb
  simp only [div_pow, ← pow_mul, mul_comm m k]
  congr 1
  norm_cast
  let := Classical.decPred E
  let := Classical.decPred (fun r : Fin (k * m) → Bool => ∀ i : Fin k, E (splitBlock k m r i))
  let S : Finset (Fin m → Bool) := Finset.univ.filter E
  trans (Fintype.piFinset (fun _ : Fin k => S)).card
  · refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Fintype.mem_piFinset]
      intro i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr i
    · intro r₁ _ r₂ _ h
      exact e.injective h
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hi := hf i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      change E (e (e.symm f) i)
      rw [e.apply_symm_apply]
      exact hi
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Section 3: Probabilistic Oracle Machines and Geometric Repetition -/

/-- A finite adaptive oracle program making queries to an oracle of type `β → Bool` and returning
a value of type `γ`. -/
inductive OracleProg (β γ : Type*) where
  | halt (out : γ) : OracleProg β γ
  | query (q : β) (cont : Bool → OracleProg β γ) : OracleProg β γ

/-- Execute an adaptive oracle program against an oracle `O : β → Bool`. -/
@[expose] def OracleProg.eval {β γ : Type*} (O : β → Bool) : OracleProg β γ → γ
  | .halt out => out
  | .query q cont => (cont (O q)).eval O

@[simp] lemma OracleProg.eval_halt {β γ : Type*} (O : β → Bool) (out : γ) :
    (OracleProg.halt out : OracleProg β γ).eval O = out := rfl

@[simp] lemma OracleProg.eval_query {β γ : Type*} (O : β → Bool) (q : β)
    (cont : Bool → OracleProg β γ) :
    (OracleProg.query q cont).eval O = (cont (O q)).eval O := rfl

/-- Worst-case number of adaptive queries made by an `OracleProg`. -/
@[expose] def OracleProg.queryDepth {β γ : Type*} : OracleProg β γ → ℕ
  | .halt _ => 0
  | .query _ cont => 1 + max (cont false).queryDepth (cont true).queryDepth

@[simp] lemma OracleProg.queryDepth_halt {β γ : Type*} (out : γ) :
    (OracleProg.halt out : OracleProg β γ).queryDepth = 0 := rfl

/-- Functorial map on the output of an `OracleProg`. -/
def OracleProg.map {β γ δ : Type*} (f : γ → δ) : OracleProg β γ → OracleProg β δ
  | .halt out => .halt (f out)
  | .query q cont => .query q (fun b => (cont b).map f)

/-- Monadic sequential composition of adaptive oracle programs. -/
def OracleProg.bind {β γ δ : Type*} :
    OracleProg β γ → (γ → OracleProg β δ) → OracleProg β δ
  | .halt out, f => f out
  | .query q cont, f => .query q (fun b => (cont b).bind f)

@[simp] lemma OracleProg.eval_map {β γ δ : Type*} (O : β → Bool) (f : γ → δ)
    (p : OracleProg β γ) : (p.map f).eval O = f (p.eval O) := by
  induction p with
  | halt out => rfl
  | query q cont ih => exact ih (O q)

@[simp] lemma OracleProg.eval_bind {β γ δ : Type*} (O : β → Bool)
    (p : OracleProg β γ) (f : γ → OracleProg β δ) :
    (p.bind f).eval O = (f (p.eval O)).eval O := by
  induction p with
  | halt out => rfl
  | query q cont ih => exact ih (O q)

@[simp] lemma OracleProg.queryDepth_map {β γ δ : Type*} (f : γ → δ) (p : OracleProg β γ) :
    (p.map f).queryDepth = p.queryDepth := by
  induction p with
  | halt out => rfl
  | query q cont ih => simp [OracleProg.map, OracleProg.queryDepth, ih]

lemma OracleProg.queryDepth_bind_le {β γ δ : Type*} (p : OracleProg β γ)
    (f : γ → OracleProg β δ) (d : ℕ) (hf : ∀ y, (f y).queryDepth ≤ d) :
    (p.bind f).queryDepth ≤ p.queryDepth + d := by
  induction p with
  | halt out =>
    simpa [OracleProg.bind, OracleProg.queryDepth] using hf out
  | query q cont ih =>
    simp only [OracleProg.bind, OracleProg.queryDepth]
    have h0 := ih false
    have h1 := ih true
    omega

/-- Compile an `OracleProg β γ` into a `Cslib.Complexity.WordQueryComp Unit γ` over an
injective query encoding `encB : β ↪ List Bool`, taking a 1-bit reply prefix at each query. -/
def OracleProg.toWordQueryComp {β γ : Type} (encB : β ↪ List Bool) :
    OracleProg β γ → Cslib.Complexity.WordQueryComp Unit γ
  | .halt out => pure out
  | .query q cont => do
    let reply ← List.take 1 <$>
      Cslib.OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encB q)
    (cont (reply == [true])).toWordQueryComp encB

/-- Interpreting `p.toWordQueryComp encB` against the encoded language oracle for `O : β → Bool`
agrees with `p.eval O`. -/
theorem OracleProg.eval_toWordQueryComp {β γ : Type} (encB : β ↪ List Bool) (O : β → Bool)
    (p : OracleProg β γ) :
    Cslib.OracleComp.interpret (m := Id)
        (Cslib.Complexity.languageOracle (encB '' {b | O b = true}))
        (p.toWordQueryComp encB) = p.eval O := by
  classical
  induction p with
  | halt out => rfl
  | query q cont ih =>
    simp only [OracleProg.toWordQueryComp, OracleProg.eval_query,
      Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_map,
      Cslib.OracleComp.interpret_query, Cslib.Complexity.languageOracle_apply]
    have hmem : encB q ∈ encB '' {b | O b = true} ↔ O q = true := by
      constructor
      · rintro ⟨b, hb, heq⟩
        rw [← encB.injective heq]
        exact hb
      · intro h
        exact ⟨q, h, rfl⟩
    have hbool :
        (List.take 1 [decide (encB q ∈ encB '' {b | O b = true})] == [true]) = O q := by
      cases hO : O q <;> simp [hmem, hO]
    change Cslib.OracleComp.interpret _ (OracleProg.toWordQueryComp encB
      (cont (List.take 1 [decide (encB q ∈ encB '' {b | O b = true})] == [true]))) = _
    rw [hbool]
    exact ih (O q)

/-- A probabilistic oracle machine taking input `x : α`, flipping `coinCount x` fair coins, and
running an adaptive oracle program whose query depth is bounded by `timeBound x`. -/
structure ProbOracleMachine (α β γ : Type*) where
  /-- Number of random coin flips on input `x`. -/
  coinCount : α → ℕ
  /-- Per-pass deterministic runtime bound on input `x`. -/
  timeBound : α → ℕ
  /-- Adaptive oracle program executed on input `x` and coin tape `r`. -/
  prog : (x : α) → (Fin (coinCount x) → Bool) → OracleProg β γ
  /-- Worst-case query depth is bounded by `timeBound x`. -/
  queryDepth_le : ∀ x r, (prog x r).queryDepth ≤ timeBound x

/-- A probabilistic oracle machine runs in polynomial time with respect to encodings
`(encA, encB, encC)` if:
1. its coin count is polynomial-time computable in unary;
2. its `timeBound` and `coinCount` are polynomially bounded in `(encA x).length`;
3. there is a `WordQueryComp` program agreeing with `M.prog x r` against every encoded oracle
   `O : β → Bool` and realized by a finite-control `MultiTapePTM` (`IsOraclePPTOn`) whose step
   clock on every `(x, List.ofFn r)` is bounded by `M.timeBound x`. -/
@[expose] def ProbOracleMachine.IsPolyTime {α β γ : Type} (M : ProbOracleMachine α β γ)
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) (encC : γ ↪ List Bool) : Prop :=
  Turing.MultiTapeTM.ComputableInPolyTime M.coinCount encA Turing.MultiTapeTM.encUnary ∧
  (∃ p : Polynomial ℕ, ∀ x,
    M.timeBound x ≤ p.eval (encA x).length ∧ M.coinCount x ≤ p.eval (encA x).length) ∧
  ∃ (wordProg : α × List Bool → Cslib.Complexity.WordQueryComp Unit γ)
    (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ),
    (∀ x (r : Fin (M.coinCount x) → Bool) (O : β → Bool),
      Cslib.OracleComp.interpret (m := Id)
        (Cslib.Complexity.languageOracle (encB '' {b | O b = true}))
        (wordProg (x, List.ofFn r)) = (M.prog x r).eval O) ∧
    (∀ (p : α × List Bool) (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
      Cslib.ProbOracleComp.runWith oracle
        (encC <$> Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (wordProg p)) s =
      Cslib.ProbOracleComp.runWith oracle
        (machine.runOracle
          (c * ((Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits p).length + 1) ^ d)
          (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits p)) s) ∧
    (∀ x (r : Fin (M.coinCount x) → Bool),
      c * ((Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits
        (x, List.ofFn r)).length + 1) ^ d ≤ M.timeBound x)

/-- Probability that the output of `M` on input `x` with oracle `O` satisfies `E`. -/
@[expose] noncomputable def ProbOracleMachine.eventProb {α β γ : Type*}
    (M : ProbOracleMachine α β γ) (O : β → Bool) (x : α) (E : γ → Prop) : ℝ :=
  coinProb (fun r => E ((M.prog x r).eval O))

/-- Per-pass failure probability (`⊥`, encoded as `none`) of a Las Vegas oracle machine. -/
@[expose] noncomputable def ProbOracleMachine.failProb {α β : Type*}
    (M : ProbOracleMachine α β (Option Bool)) (O : β → Bool) (x : α) : ℝ :=
  M.eventProb O x (· = none)

/-- Definitional unfolding of `ProbOracleMachine.failProb`. -/
lemma ProbOracleMachine.failProb_eq {α β : Type*}
    (M : ProbOracleMachine α β (Option Bool)) (O : β → Bool) (x : α) :
    M.failProb O x = coinProb (fun r => (M.prog x r).eval O = none) := rfl

lemma ProbOracleMachine.failProb_nonneg {α β : Type*}
    (M : ProbOracleMachine α β (Option Bool)) (O : β → Bool) (x : α) :
    0 ≤ M.failProb O x :=
  coinProb_nonneg _

lemma ProbOracleMachine.failProb_le_one {α β : Type*}
    (M : ProbOracleMachine α β (Option Bool)) (O : β → Bool) (x : α) :
    M.failProb O x ≤ 1 :=
  coinProb_le_one _

/-- A Las Vegas oracle machine is zero-error for a promise problem `P` with oracle `O` if it
never outputs `some false` on a YES instance and never outputs `some true` on a NO instance. -/
@[expose] def ProbOracleMachine.IsZeroError {α β : Type*}
    (M : ProbOracleMachine α β (Option Bool)) (P : PromiseProblem α) (O : β → Bool) : Prop :=
  (∀ x ∈ P.yes, ∀ r, (M.prog x r).eval O ≠ some false) ∧
  (∀ x ∈ P.no, ∀ r, (M.prog x r).eval O ≠ some true)

/-- Probability of halting on pass `k + 1` under independent geometric repetition with per-pass
failure probability `p`. -/
def geomPassWeight (p : ℝ) (k : ℕ) : ℝ :=
  p ^ k * (1 - p)

/-- Expected runtime of independent geometric repetition of a pass with runtime `T` and per-pass
failure probability `p`. -/
noncomputable def geomExpectedTime (T p : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ) * T) * geomPassWeight p k

lemma sum_range_geomPassWeight_mul (p : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * geomPassWeight p k) =
      (∑ k ∈ Finset.range N, p ^ k) - (N : ℝ) * p ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [geomPassWeight, Nat.cast_succ, pow_succ]
    ring

lemma tendsto_nat_mul_pow_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) * p ^ N) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp [zero_pow]
  · set δ : ℝ := p⁻¹ - 1
    have hδ : 0 < δ := by
      dsimp [δ]
      have : 1 < p⁻¹ := by nlinarith [mul_inv_cancel₀ hp0'.ne']
      linarith
    have hp_eq : p = (1 + δ)⁻¹ := by
      dsimp [δ]
      rw [show 1 + (p⁻¹ - 1) = p⁻¹ by ring, inv_inv]
    have hpow : ∀ n : ℕ,
        1 + ((n : ℝ) + 1) * δ + ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        simp
      | succ n ih =>
        have hnonneg : 0 ≤ ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
        have hEq :
            (1 + ((n : ℝ) + 1) * δ + ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ ^ 2) * (1 + δ) =
              1 + (((n : ℝ) + 1) + 1) * δ + (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) / 2) * δ ^ 2 +
                ((n : ℝ) * ((n : ℝ) + 1) / 2) * δ ^ 3 := by
          ring
        rw [pow_succ (1 + δ)]
        push_cast
        linarith
    rw [← Filter.tendsto_add_atTop_iff_nat 2]
    refine squeeze_zero (g := fun n : ℕ => (2 / δ ^ 2) / ((n : ℝ) + 1))
      (fun n => by positivity) (fun n => ?_)
      ((tendsto_const_nhds (x := 2 / δ ^ 2)).div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    have hle : (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) * δ ^ 2 ≤ (1 + δ) ^ (n + 2) := by
      have h1 := hpow (n + 1)
      push_cast at h1
      have hpos : 0 ≤ 1 + ((n : ℝ) + 2) * δ := by positivity
      linarith
    rw [hp_eq, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (2 / δ ^ 2) * ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) * δ ^ 2) ≤
        (2 / δ ^ 2) * (1 + δ) ^ (n + 2) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h3 : (2 / δ ^ 2) * ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) * δ ^ 2) =
        ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
      push_cast
      field_simp
    linarith

lemma hasSum_geomPassWeight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (geomPassWeight p) 1 := by
  unfold geomPassWeight
  have h := (hasSum_geometric_of_lt_one hp0 hp1).mul_right (1 - p)
  rwa [inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hp1))] at h

/-- Under geometric repetition with per-pass failure probability `p ∈ [0, 1)`, the halting
probabilities sum to `1`. -/
theorem tsum_geomPassWeight_eq_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∑' k : ℕ, geomPassWeight p k = 1 :=
  (hasSum_geomPassWeight p hp0 hp1).tsum_eq

lemma hasSum_geomExpectedTime (T p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℝ) * T) * geomPassWeight p k) (T / (1 - p)) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (k + 1 : ℝ) * geomPassWeight p k := by
    intro k
    unfold geomPassWeight
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  have htend :
      Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((k + 1 : ℝ) * geomPassWeight p k))
        Filter.atTop (nhds (1 - p)⁻¹) := by
    have hgeom := (hasSum_geometric_of_lt_one hp0 hp1).tendsto_sum_nat
    have hsub := hgeom.sub (tendsto_nat_mul_pow_zero p hp0 hp1)
    simpa [sum_range_geomPassWeight_mul] using hsub
  have hbase : HasSum (fun k : ℕ => (k + 1 : ℝ) * geomPassWeight p k) (1 - p)⁻¹ :=
    (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2 htend
  have hmul := hbase.mul_left T
  convert hmul using 1
  · funext k
    ring
  · rw [div_eq_mul_inv]

/-- Geometric-repetition expected runtime identity: repeating a pass of cost `T` with per-pass
failure probability `p ∈ [0, 1)` has exact expected runtime `T / (1 - p)`. -/
theorem geomExpectedTime_eq (T p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    geomExpectedTime T p = T / (1 - p) :=
  (hasSum_geomExpectedTime T p hp0 hp1).tsum_eq

/-- Geometric-repetition amplification bound: when the per-pass failure probability is at most
`1 / 4`, the expected runtime of geometric repetition is at most `(4 / 3) * T`. -/
theorem geomExpectedTime_le_four_thirds (T p : ℝ) (hT : 0 ≤ T) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 4) :
    geomExpectedTime T p ≤ (4 / 3) * T := by
  rw [geomExpectedTime_eq T p hp0 (by linarith)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- A zero-error Las Vegas `ZPP` Turing reduction from promise problem `P` to promise problem `Q`
that succeeds against every oracle consistent with `Q`. -/
structure ZPPTuringReduction {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) where
  /-- Underlying single-pass Las Vegas oracle machine (repeated geometrically until halting). -/
  machine : ProbOracleMachine α β (Option Bool)
  /-- Each pass runs in polynomial time in `(encA x).length`. -/
  polyTime : machine.IsPolyTime encA encB
    (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool)
  /-- Polynomial upper bound on expected runtime under geometric repetition. -/
  expectedTimePoly : Polynomial ℕ
  /-- Zero-error correctness against every consistent oracle. -/
  zeroError : ∀ O, Q.IsConsistentOracle O → machine.IsZeroError P O
  /-- Halting probability `1` (per-pass failure probability strictly below `1`) on the promise. -/
  failProb_lt_one : ∀ O, Q.IsConsistentOracle O →
    ∀ x, x ∈ P.yes ∨ x ∈ P.no → machine.failProb O x < 1
  /-- Expected runtime under geometric repetition is bounded by `expectedTimePoly |encA x|`. -/
  expectedTime_le : ∀ O, Q.IsConsistentOracle O →
    ∀ x, x ∈ P.yes ∨ x ∈ P.no →
      geomExpectedTime (machine.timeBound x : ℝ) (machine.failProb O x) ≤
        ((expectedTimePoly.eval (encA x).length : ℕ) : ℝ)

/-- Existence of a zero-error `ZPP` Turing reduction from `P` to `Q` against every consistent
oracle. -/
@[expose] def ZPPTuringReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) : Prop :=
  Nonempty (ZPPTuringReduction encA encB P Q)

/-- Any polynomial-time zero-error Las Vegas oracle machine with per-pass failure probability at
most `1 / 4` against every consistent oracle yields a `ZPP` Turing reduction (with expected
runtime at most `(4 / 3) * T ≤ 2 * T`). -/
theorem zppTuringReduction_of_quarter_fail {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (P : PromiseProblem α) (Q : PromiseProblem β)
    (M : ProbOracleMachine α β (Option Bool))
    (hpoly : M.IsPolyTime encA encB (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool))
    (hzero : ∀ O, Q.IsConsistentOracle O → M.IsZeroError P O)
    (hfail : ∀ O, Q.IsConsistentOracle O →
      ∀ x, x ∈ P.yes ∨ x ∈ P.no → M.failProb O x ≤ 1 / 4) :
    ∃ R : ZPPTuringReduction encA encB P Q, R.machine = M := by
  rcases hpoly.2.1 with ⟨p, hp⟩
  refine ⟨{
    machine := M
    polyTime := hpoly
    expectedTimePoly := Polynomial.C 2 * p
    zeroError := hzero
    failProb_lt_one := fun O hO x hx => by
      linarith [hfail O hO x hx]
    expectedTime_le := fun O hO x hx => by
      have h0 : (0 : ℝ) ≤ M.timeBound x := Nat.cast_nonneg _
      have h1 : geomExpectedTime (M.timeBound x : ℝ) (M.failProb O x) ≤
          (4 / 3) * (M.timeBound x : ℝ) :=
        geomExpectedTime_le_four_thirds _ _ h0
          (M.failProb_nonneg O x) (hfail O hO x hx)
      have h2 : (M.timeBound x : ℝ) ≤ ((p.eval (encA x).length : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hp x).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul, Nat.cast_ofNat]
      linarith
  }, rfl⟩

/-! ### Section 4: One-Sided Error coRP Many-One Reductions -/

/-- A one-sided error `coRP` many-one reduction from `P` to `Q` with respect to binary encodings
`encA` and `encB`: `coinCount` and `map` are polynomial-time computable, `timeBound x` bounds
`coinCount x` and the TM step and space complexity of `map` on all `coinCount x`-bit coin tapes
and is polynomially bounded in `(encA x).length`, YES instances always map into `Q.yes`, and NO
instances map into `Q.no` with at least inverse-polynomial probability. -/
structure CoRPManyOneReduction {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) where
  /-- Number of random coins used on input `x`. -/
  coinCount : α → ℕ
  /-- `coinCount` is computable in unary in polynomial time. -/
  coinCount_computable : Turing.MultiTapeTM.ComputableInPolyTime coinCount encA
    Turing.MultiTapeTM.encUnary
  /-- Deterministic runtime bound on input `x` (bounding TM steps, space, and coin count). -/
  timeBound : α → ℕ
  /-- Randomized reduction map taking `(x, coins)`. -/
  map : α × List Bool → β
  /-- `map` is computable in polynomial time, and `timeBound x` bounds its TM step/space cost on
  all `coinCount x`-bit coin tapes as well as `coinCount x`, while remaining polynomially bounded
  in `(encA x).length`. -/
  computable :
    Turing.MultiTapeTM.ComputableInPolyTime map
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB ∧
    ∃ (t s : ℕ → ℕ) (p : Polynomial ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength map
        (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB t s ∧
      (∀ x, coinCount x ≤ timeBound x ∧ timeBound x ≤ p.eval (encA x).length ∧
        ∀ r : List Bool, r.length = coinCount x →
          t (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
            timeBound x ∧
          s (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
            timeBound x)
  /-- Zero error on YES instances: every `coinCount x`-bit coin tape maps `P.yes` into `Q.yes`. -/
  completeness : ∀ x ∈ P.yes, ∀ r : Fin (coinCount x) → Bool, map (x, List.ofFn r) ∈ Q.yes
  /-- Inverse-polynomial soundness on NO instances. -/
  soundness : ∃ q : Polynomial ℕ, (∀ n, 1 ≤ q.eval n) ∧
    ∀ x ∈ P.no, 1 / ((q.eval (encA x).length : ℕ) : ℝ) ≤
      coinProb (fun r : Fin (coinCount x) → Bool => map (x, List.ofFn r) ∈ Q.no)

/-- The polynomial-time computability certificate for `R.map`. -/
lemma CoRPManyOneReduction.map_computable {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {P : PromiseProblem α} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encA encB P Q) :
    Turing.MultiTapeTM.ComputableInPolyTime R.map
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB :=
  R.computable.1

/-- `R.timeBound` and `R.coinCount` are polynomially bounded in `(encA x).length`. -/
lemma CoRPManyOneReduction.polyBound {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {P : PromiseProblem α} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encA encB P Q) :
    ∃ p : Polynomial ℕ, ∀ x,
      R.timeBound x ≤ p.eval (encA x).length ∧ R.coinCount x ≤ p.eval (encA x).length := by
  rcases R.computable.2 with ⟨_, _, p, _, hp⟩
  exact ⟨p, fun x => ⟨(hp x).2.1, (hp x).1.trans (hp x).2.1⟩⟩

/-- For every `x` and `coinCount x`-bit coin tape `r`, the encoded output length of `R.map` is
bounded by `R.timeBound x`. -/
lemma CoRPManyOneReduction.output_length_le {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {P : PromiseProblem α} {Q : PromiseProblem β}
    (R : CoRPManyOneReduction encA encB P Q) (x : α) (r : Fin (R.coinCount x) → Bool) :
    (encB (R.map (x, List.ofFn r))).length ≤ R.timeBound x := by
  rcases R.computable.2 with ⟨t, s, p, hts, hp⟩
  have hlen : (List.ofFn r).length = R.coinCount x := List.length_ofFn
  exact (hts.length_le (x, List.ofFn r)).trans ((hp x).2.2 _ hlen).1

/-- Construct a polynomial bound and linked `timeBound` from `ComputableInPolyTime` certificates
for `coinCount` and `map`. -/
lemma computable_timeBound_of_computableInPolyTime {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) {coinCount : α → ℕ} {map : α × List Bool → β}
    (hcoin : Turing.MultiTapeTM.ComputableInPolyTime coinCount encA
      Turing.MultiTapeTM.encUnary)
    (hmap : Turing.MultiTapeTM.ComputableInPolyTime map
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB) :
    ∃ (timeBound : α → ℕ) (t s : ℕ → ℕ) (p : Polynomial ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength map
        (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB t s ∧
      (∀ x, coinCount x ≤ timeBound x ∧ timeBound x ≤ p.eval (encA x).length ∧
        ∀ r : List Bool, r.length = coinCount x →
          t (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
            timeBound x ∧
          s (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
            timeBound x) := by
  rcases hmap with ⟨t, s, ht, hs, hts⟩
  rcases Cslib.polynomiallyBounded_iff_le.mp ht with ⟨ct, dt, hct⟩
  rcases Cslib.polynomiallyBounded_iff_le.mp hs with ⟨cs, ds, hcs⟩
  rcases hcoin.polyBounded_length.exists_polynomial with ⟨pc, hpc⟩
  let pt : Polynomial ℕ := Polynomial.C ct * (Polynomial.X + Polynomial.C 1) ^ dt
  let ps : Polynomial ℕ := Polynomial.C cs * (Polynomial.X + Polynomial.C 1) ^ ds
  let inBound : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + pc
  let p : Polynomial ℕ := pc + pt.comp inBound + ps.comp inBound
  refine ⟨fun x => p.eval (encA x).length, t, s, p, hts, fun x => ?_⟩
  have hcx0 : coinCount x ≤ pc.eval (encA x).length := by
    have h1 := hpc x
    rwa [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] at h1
  have hcx : coinCount x ≤ p.eval (encA x).length := by
    simp only [p, Polynomial.eval_add]
    omega
  refine ⟨hcx, le_rfl, fun r hr => ?_⟩
  have hin : (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
      inBound.eval (encA x).length := by
    rw [Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.encBits_apply, hr]
    simp only [inBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  constructor
  · have h1 : t (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
        pt.eval ((Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length) := by
      simpa [pt] using hct _
    have h2 := h1.trans (poly_eval_mono pt hin)
    rw [← Polynomial.eval_comp] at h2
    simp only [p, Polynomial.eval_add]
    omega
  · have h1 : s (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
        ps.eval ((Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length) := by
      simpa [ps] using hcs _
    have h2 := h1.trans (poly_eval_mono ps hin)
    rw [← Polynomial.eval_comp] at h2
    simp only [p, Polynomial.eval_add]
    omega

/-- Existence of a one-sided error `coRP` many-one reduction from `P` to `Q`. -/
@[expose] def CoRPManyOneReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (P : PromiseProblem α) (Q : PromiseProblem β) : Prop :=
  Nonempty (CoRPManyOneReduction encA encB P Q)

/-- A `coRP` many-one reduction stated with inverse-polynomial soundness error: NO instances fail
to land in `Q.no` with probability at most `1 / p(|encA x|)` (where `p(n) ≥ 2`). -/
structure InvPolyErrCoRPManyOneReduction {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (P : PromiseProblem α) (Q : PromiseProblem β) where
  /-- Number of random coins used on input `x`. -/
  coinCount : α → ℕ
  /-- `coinCount` is computable in unary in polynomial time. -/
  coinCount_computable : Turing.MultiTapeTM.ComputableInPolyTime coinCount encA
    Turing.MultiTapeTM.encUnary
  /-- Deterministic runtime bound on input `x` (bounding TM steps, space, and coin count). -/
  timeBound : α → ℕ
  /-- Randomized reduction map taking `(x, coins)`. -/
  map : α × List Bool → β
  /-- `map` is computable in polynomial time, and `timeBound x` bounds its TM step/space cost on
  all `coinCount x`-bit coin tapes as well as `coinCount x`, while remaining polynomially bounded
  in `(encA x).length`. -/
  computable :
    Turing.MultiTapeTM.ComputableInPolyTime map
      (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB ∧
    ∃ (t s : ℕ → ℕ) (p : Polynomial ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength map
        (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits) encB t s ∧
      (∀ x, coinCount x ≤ timeBound x ∧ timeBound x ≤ p.eval (encA x).length ∧
        ∀ r : List Bool, r.length = coinCount x →
          t (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
            timeBound x ∧
          s (Turing.MultiTapeTM.encPair encA Turing.MultiTapeTM.encBits (x, r)).length ≤
            timeBound x)
  /-- Zero error on YES instances. -/
  completeness : ∀ x ∈ P.yes, ∀ r : Fin (coinCount x) → Bool, map (x, List.ofFn r) ∈ Q.yes
  /-- Inverse-polynomial error on NO instances. -/
  invPolyErr : ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧
    ∀ x ∈ P.no,
      coinProb (fun r : Fin (coinCount x) → Bool => map (x, List.ofFn r) ∉ Q.no) ≤
        1 / ((p.eval (encA x).length : ℕ) : ℝ)

lemma InvPolyErrCoRPManyOneReduction.soundness_of_invPolyErr {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : PromiseProblem α} {Q : PromiseProblem β}
    (R : InvPolyErrCoRPManyOneReduction encA encB P Q) :
    ∃ q : Polynomial ℕ, (∀ n, 1 ≤ q.eval n) ∧
      ∀ x ∈ P.no, 1 / ((q.eval (encA x).length : ℕ) : ℝ) ≤
        coinProb (fun r : Fin (R.coinCount x) → Bool => R.map (x, List.ofFn r) ∈ Q.no) := by
  rcases R.invPolyErr with ⟨p, hp, herr⟩
  refine ⟨Polynomial.C 2, fun n => by simp, fun x hx => ?_⟩
  have hnot := coinProb_not (fun r : Fin (R.coinCount x) → Bool => R.map (x, List.ofFn r) ∈ Q.no)
  have h2 : (2 : ℝ) ≤ ((p.eval (encA x).length : ℕ) : ℝ) := by
    exact_mod_cast hp (encA x).length
  have hdiv : 1 / ((p.eval (encA x).length : ℕ) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2
  have hle := herr x hx
  simp only [Polynomial.eval_C, Nat.cast_ofNat]
  linarith

/-- Every inverse-polynomial-error `coRP` many-one reduction is in particular a
`CoRPManyOneReduction`. -/
def InvPolyErrCoRPManyOneReduction.toCoRPManyOneReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : PromiseProblem α} {Q : PromiseProblem β}
    (R : InvPolyErrCoRPManyOneReduction encA encB P Q) :
    CoRPManyOneReduction encA encB P Q :=
  { coinCount := R.coinCount
    coinCount_computable := R.coinCount_computable
    timeBound := R.timeBound
    map := R.map
    computable := R.computable
    completeness := R.completeness
    soundness := R.soundness_of_invPolyErr }

/-! ### Section 5: 3-SAT and Downward Self-Reduction -/

/-- A 3-CNF Boolean formula with `numVars` variables and clauses of width at most `3`. Each
literal `(i, b)` evaluates to `true` under assignment `τ` iff `τ i = b`. -/
structure ThreeCNF where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- List of clauses, each a list of at most `3` literals. -/
  clauses : List (List (Fin numVars × Bool))
  /-- Every clause has width at most `3`. -/
  width_le : ∀ c ∈ clauses, c.length ≤ 3

/-- Instance size of a 3-CNF formula. -/
def ThreeCNF.size (φ : ThreeCNF) : ℕ :=
  φ.numVars + φ.clauses.length

/-- Unpack a `ThreeCNF` into a raw `(numVars, clauses)` pair with natural-number variable
indices. -/
@[expose] def rawThreeCNF (φ : ThreeCNF) : ℕ × List (List (ℕ × Bool)) :=
  (φ.numVars, φ.clauses.map (List.map fun l => (l.1.1, l.2)))

lemma rawThreeCNF_eq (φ : ThreeCNF) :
    rawThreeCNF φ = (φ.numVars, φ.clauses.map (List.map fun l => (l.1.1, l.2))) := rfl

lemma rawThreeCNF_injective : Function.Injective rawThreeCNF := by
  rintro ⟨n₁, cs₁, hw₁⟩ ⟨n₂, cs₂, hw₂⟩ h
  simp only [rawThreeCNF, Prod.mk.injEq] at h
  rcases h with ⟨hn, hcs⟩
  subst hn
  congr 1
  have hinner : ∀ c₁ c₂ : List (Fin n₁ × Bool),
      c₁.map (fun l => (l.1.1, l.2)) = c₂.map (fun l => (l.1.1, l.2)) → c₁ = c₂ := by
    intro c₁ c₂ hc
    exact List.map_injective_iff.mpr (fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Fin.ext hab.1) hab.2) hc
  exact List.map_injective_iff.mpr hinner hcs

/-- Canonical binary encoding of `ThreeCNF` using unary variable count and unary variable indices
within framed clause lists. -/
@[expose] def encThreeCNF : ThreeCNF ↪ List Bool :=
  ⟨fun φ =>
    Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBool)))
      (rawThreeCNF φ),
   fun _ _ h => rawThreeCNF_injective
    ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
          Turing.MultiTapeTM.encBool)))).injective
      h)⟩

lemma encThreeCNF_apply (φ : ThreeCNF) :
    encThreeCNF φ =
      Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBool)))
        (rawThreeCNF φ) := rfl

/-- Evaluate a clause under a Boolean assignment `τ`. -/
@[expose] def evalClause {n : ℕ} (τ : Fin n → Bool) (c : List (Fin n × Bool)) : Bool :=
  c.any (fun l => τ l.1 == l.2)

lemma evalClause_def {n : ℕ} (τ : Fin n → Bool) (c : List (Fin n × Bool)) :
    evalClause τ c = c.any (fun l => τ l.1 == l.2) := rfl

/-- Evaluate a 3-CNF formula under a Boolean assignment `τ`. -/
@[expose] def ThreeCNF.eval (φ : ThreeCNF) (τ : Fin φ.numVars → Bool) : Bool :=
  φ.clauses.all (evalClause τ)

lemma ThreeCNF.eval_def (φ : ThreeCNF) (τ : Fin φ.numVars → Bool) :
    φ.eval τ = φ.clauses.all (evalClause τ) := rfl

/-- A 3-CNF formula is satisfiable if some Boolean assignment satisfies all of its clauses. -/
@[expose] def ThreeCNF.IsSatisfiable (φ : ThreeCNF) : Prop :=
  ∃ τ : Fin φ.numVars → Bool, φ.eval τ = true

lemma ThreeCNF.isSatisfiable_iff (φ : ThreeCNF) :
    φ.IsSatisfiable ↔ ∃ τ : Fin φ.numVars → Bool, φ.eval τ = true := Iff.rfl

/-- The 3-SAT decision problem as a promise problem. -/
@[expose] def threeSATProblem : PromiseProblem ThreeCNF :=
  PromiseProblem.ofLanguage {φ : ThreeCNF | φ.IsSatisfiable}

lemma threeSATProblem_yes_iff (φ : ThreeCNF) :
    φ ∈ threeSATProblem.yes ↔ φ.IsSatisfiable := Iff.rfl

lemma threeSATProblem_no_iff (φ : ThreeCNF) :
    φ ∈ threeSATProblem.no ↔ ¬ φ.IsSatisfiable := Iff.rfl

/-- Transport a Boolean assignment across an equality of variable counts. -/
@[expose] def castAssign {n m : ℕ} (h : n = m) (τ : Fin n → Bool) : Fin m → Bool :=
  fun i => τ (i.cast h.symm)

/-- Restrict a clause on `n + 1` variables by fixing variable `0` to `b : Bool`. Returns `none`
if the clause is satisfied, and `some c'` with the simplified clause on `n` variables otherwise. -/
@[expose] def restrictClause {n : ℕ} (b : Bool) (c : List (Fin (n + 1) × Bool)) :
    Option (List (Fin n × Bool)) :=
  if c.any (fun l => decide (l.1 = 0 ∧ l.2 = b)) then
    none
  else
    some (c.filterMap fun l => l.1.cases none (fun j => some (j, l.2)))

lemma restrictClause_def {n : ℕ} (b : Bool) (c : List (Fin (n + 1) × Bool)) :
    restrictClause b c =
      if c.any (fun l => decide (l.1 = 0 ∧ l.2 = b)) then
        none
      else
        some (c.filterMap fun l => l.1.cases none (fun j => some (j, l.2))) := rfl

lemma restrictClause_length_le {n : ℕ} (b : Bool) (c : List (Fin (n + 1) × Bool))
    {c' : List (Fin n × Bool)} (h : restrictClause b c = some c') :
    c'.length ≤ c.length := by
  unfold restrictClause at h
  split_ifs at h
  cases h
  exact List.length_filterMap_le _ _

lemma evalClause_restrictClause_none {n : ℕ} (b : Bool) (c : List (Fin (n + 1) × Bool))
    (τ : Fin n → Bool) (h : restrictClause b c = none) :
    evalClause (Fin.cons b τ) c = true := by
  unfold restrictClause at h
  split_ifs at h with h1
  simp only [evalClause, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 ⊢
  rcases h1 with ⟨l, hl, h0, hb⟩
  exact ⟨l, hl, by simp [h0, hb]⟩

lemma evalClause_restrictClause_some {n : ℕ} (b : Bool) (c : List (Fin (n + 1) × Bool))
    {c' : List (Fin n × Bool)} (τ : Fin n → Bool) (h : restrictClause b c = some c') :
    evalClause τ c' = evalClause (Fin.cons b τ) c := by
  unfold restrictClause at h
  split_ifs at h with hany
  simp only [Option.some.injEq] at h
  subst h
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause, List.any_eq_true, beq_iff_eq, List.mem_filterMap]
  constructor
  · rintro ⟨l', ⟨l, hl, hcase⟩, hev⟩
    refine ⟨l, hl, ?_⟩
    rcases Fin.eq_zero_or_eq_succ l.1 with h0 | ⟨j, hj⟩
    · simp [h0] at hcase
    · rw [hj] at hcase ⊢
      simp only [Fin.cases_succ, Option.some.injEq] at hcase
      subst hcase
      simpa using hev
  · rintro ⟨l, hl, hev⟩
    rcases Fin.eq_zero_or_eq_succ l.1 with h0 | ⟨j, hj⟩
    · exfalso
      rw [h0, Fin.cons_zero] at hev
      exact hany (List.any_eq_true.mpr ⟨l, hl, by simp [h0, hev]⟩)
    · refine ⟨(j, l.2), ⟨l, hl, ?_⟩, ?_⟩
      · simp [hj]
      · simpa [hj] using hev

/-- Restrict a 3-CNF formula by fixing variable `0` to `b : Bool` (leaving formulas with `0`
variables unchanged). -/
@[expose] def ThreeCNF.restrict (φ : ThreeCNF) (b : Bool) : ThreeCNF :=
  match φ with
  | ⟨0, cs, hw⟩ => ⟨0, cs, hw⟩
  | ⟨n + 1, cs, hw⟩ =>
    { numVars := n
      clauses := cs.filterMap (restrictClause b)
      width_le := by
        intro c' hc'
        rcases List.mem_filterMap.mp hc' with ⟨c, hc, hrc⟩
        exact le_trans (restrictClause_length_le b c hrc) (hw c hc) }

lemma ThreeCNF.restrict_zero (cs : List (List (Fin 0 × Bool))) (hw : ∀ c ∈ cs, c.length ≤ 3)
    (b : Bool) :
    (⟨0, cs, hw⟩ : ThreeCNF).restrict b = ⟨0, cs, hw⟩ := rfl

lemma ThreeCNF.restrict_succ_clauses {n : ℕ} (cs : List (List (Fin (n + 1) × Bool)))
    (hw : ∀ c ∈ cs, c.length ≤ 3) (b : Bool) :
    ((⟨n + 1, cs, hw⟩ : ThreeCNF).restrict b).clauses = cs.filterMap (restrictClause b) := rfl

lemma rawThreeCNF_restrict_succ {n : ℕ} (cs : List (List (Fin (n + 1) × Bool)))
    (hw : ∀ c ∈ cs, c.length ≤ 3) (b : Bool) :
    rawThreeCNF ((⟨n + 1, cs, hw⟩ : ThreeCNF).restrict b) =
      (n, (cs.filterMap (restrictClause b)).map (List.map fun l => (l.1.1, l.2))) := rfl

lemma ThreeCNF.restrict_numVars (φ : ThreeCNF) (b : Bool) :
    (φ.restrict b).numVars = φ.numVars - 1 := by
  cases φ with
  | mk n cs hw =>
    cases n <;> rfl

lemma ThreeCNF.restrict_clauses_length_le (φ : ThreeCNF) (b : Bool) :
    (φ.restrict b).clauses.length ≤ φ.clauses.length := by
  cases φ with
  | mk n cs hw =>
    cases n with
    | zero => exact le_refl _
    | succ n => exact List.length_filterMap_le _ _

lemma ThreeCNF.restrict_size_le (φ : ThreeCNF) (b : Bool) :
    (φ.restrict b).size ≤ φ.size := by
  unfold ThreeCNF.size
  have h1 : (φ.restrict b).numVars = φ.numVars - 1 := φ.restrict_numVars b
  have h2 : (φ.restrict b).clauses.length ≤ φ.clauses.length := φ.restrict_clauses_length_le b
  omega

lemma ThreeCNF.eval_restrict (φ : ThreeCNF) {n : ℕ} (h : φ.numVars = n + 1) (b : Bool)
    (τ : Fin n → Bool) :
    (φ.restrict b).eval (castAssign (by rw [φ.restrict_numVars, h]; rfl) τ) =
      φ.eval (castAssign h.symm (Fin.cons b τ)) := by
  rcases φ with ⟨m, cs, hw⟩
  dsimp only at h
  subst h
  simp only [ThreeCNF.restrict, ThreeCNF.eval]
  change (List.filterMap (restrictClause b) cs).all (evalClause τ)
      = cs.all (evalClause (Fin.cons b τ))
  clear hw
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.filterMap_cons, List.all_cons]
    cases hrc : restrictClause b c with
    | none =>
      simp only [evalClause_restrictClause_none b c τ hrc, Bool.true_and, ih]
    | some c' =>
      simp only [List.all_cons, evalClause_restrictClause_some b c τ hrc, ih]

lemma ThreeCNF.isSatisfiable_iff_restrict (φ : ThreeCNF) (h : 0 < φ.numVars) :
    φ.IsSatisfiable ↔ (φ.restrict false).IsSatisfiable ∨ (φ.restrict true).IsSatisfiable := by
  rcases φ with ⟨n, cs, hw⟩
  cases n with
  | zero =>
    dsimp at h
    omega
  | succ n =>
    constructor
    · rintro ⟨τ, hτ⟩
      have hcons : Fin.cons (τ 0) (fun i : Fin n => τ i.succ) = τ := by
        funext i
        cases i using Fin.cases <;> rfl
      cases hb : τ 0
      · left
        refine ⟨fun i => τ i.succ, ?_⟩
        have hev := ThreeCNF.eval_restrict ⟨n + 1, cs, hw⟩ rfl false (fun i => τ i.succ)
        rw [← hcons, hb] at hτ
        exact hev.trans hτ
      · right
        refine ⟨fun i => τ i.succ, ?_⟩
        have hev := ThreeCNF.eval_restrict ⟨n + 1, cs, hw⟩ rfl true (fun i => τ i.succ)
        rw [← hcons, hb] at hτ
        exact hev.trans hτ
    · rintro (⟨τ, hτ⟩ | ⟨τ, hτ⟩)
      · refine ⟨Fin.cons false τ, ?_⟩
        have hev := ThreeCNF.eval_restrict ⟨n + 1, cs, hw⟩ rfl false τ
        exact hev.symm.trans hτ
      · refine ⟨Fin.cons true τ, ?_⟩
        have hev := ThreeCNF.eval_restrict ⟨n + 1, cs, hw⟩ rfl true τ
        exact hev.symm.trans hτ

lemma ThreeCNF.isSatisfiable_zero_iff (φ : ThreeCNF) (h : φ.numVars = 0) :
    φ.IsSatisfiable ↔ φ.eval (castAssign h.symm Fin.elim0) = true := by
  constructor
  · rintro ⟨τ, hτ⟩
    have heq : τ = castAssign h.symm Fin.elim0 := by
      funext i
      exact Fin.elim0 (i.cast h)
    rwa [← heq]
  · intro hτ
    exact ⟨castAssign h.symm Fin.elim0, hτ⟩

/-- Canonical downward self-reduction bit at the current formula: `false` if setting variable `0`
to `false` preserves satisfiability, and `true` otherwise. -/
noncomputable def canonBit (ψ : ThreeCNF) : Bool := by
  classical
  exact if (ψ.restrict false).IsSatisfiable then false else true

@[simp] lemma canonBit_eq_false_iff (ψ : ThreeCNF) :
    canonBit ψ = false ↔ (ψ.restrict false).IsSatisfiable := by
  unfold canonBit
  split_ifs with h <;> simp [h]

@[simp] lemma canonBit_eq_true_iff (ψ : ThreeCNF) :
    canonBit ψ = true ↔ ¬ (ψ.restrict false).IsSatisfiable := by
  unfold canonBit
  split_ifs with h <;> simp [h]

/-- Canonical sequence of restricted formulas obtained by following `canonBit` for `i` steps. -/
noncomputable def canonFormula (φ : ThreeCNF) : ℕ → ThreeCNF
  | 0 => φ
  | i + 1 =>
    let ψ := canonFormula φ i
    ψ.restrict (canonBit ψ)

lemma canonFormula_zero (φ : ThreeCNF) : canonFormula φ 0 = φ := by
  unfold canonFormula; rfl

lemma canonFormula_succ (φ : ThreeCNF) (i : ℕ) :
    canonFormula φ (i + 1) = (canonFormula φ i).restrict (canonBit (canonFormula φ i)) := by
  conv_lhs => unfold canonFormula

lemma canonFormula_succ_eq (φ : ThreeCNF) (i : ℕ) :
    canonFormula (φ.restrict (canonBit φ)) i = canonFormula φ (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [canonFormula, ih]

lemma canonFormula_numVars (φ : ThreeCNF) (i : ℕ) :
    (canonFormula φ i).numVars = φ.numVars - i := by
  induction i with
  | zero => simp [canonFormula]
  | succ i ih =>
    simp only [canonFormula, ThreeCNF.restrict_numVars, ih]
    omega

lemma canonFormula_size_le (φ : ThreeCNF) (i : ℕ) :
    (canonFormula φ i).size ≤ φ.size := by
  induction i with
  | zero => exact le_refl _
  | succ i ih => exact le_trans (ThreeCNF.restrict_size_le _ _) ih

lemma canonFormula_isSatisfiable {φ : ThreeCNF} (hsat : φ.IsSatisfiable) :
    ∀ i ≤ φ.numVars, (canonFormula φ i).IsSatisfiable := by
  intro i hi
  induction i with
  | zero => exact hsat
  | succ i ih =>
    have hsat_i : (canonFormula φ i).IsSatisfiable := ih (by omega)
    have hpos : 0 < (canonFormula φ i).numVars := by
      rw [canonFormula_numVars]
      omega
    simp only [canonFormula, canonBit]
    split_ifs with h
    · exact h
    · exact ((ThreeCNF.isSatisfiable_iff_restrict _ hpos).mp hsat_i).resolve_left h

/-! ### Amplification Arithmetic and Downward Self-Reduction Machine -/

lemma one_sub_inv_pow_le_half (q : ℕ) (hq : 1 ≤ q) :
    (1 - 1 / (q : ℝ)) ^ q ≤ 1 / 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have h_inv_nonneg : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have h_inv_le : 1 / (q : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hq) (le_of_lt hq_pos)
  have h_sub_nonneg : 0 ≤ 1 - 1 / (q : ℝ) := by linarith
  have h_bern : (2 : ℝ) ≤ (1 + 1 / (q : ℝ)) ^ q := by
    have h := one_add_mul_le_pow (a := 1 / (q : ℝ)) (by linarith) q
    have h2 : (1 : ℝ) + (q : ℝ) * (1 / (q : ℝ)) = 2 := by
      field_simp
      ring
    linarith
  have h_prod_nonneg : 0 ≤ (1 - 1 / (q : ℝ)) * (1 + 1 / (q : ℝ)) := by positivity
  have h_prod_le : (1 - 1 / (q : ℝ)) * (1 + 1 / (q : ℝ)) ≤ 1 := by
    have hsq : 0 ≤ (1 / (q : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have h_mul : (1 - 1 / (q : ℝ)) ^ q * 2 ≤ 1 := by
    calc (1 - 1 / (q : ℝ)) ^ q * 2
        ≤ (1 - 1 / (q : ℝ)) ^ q * (1 + 1 / (q : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_left h_bern (pow_nonneg h_sub_nonneg q)
      _ = ((1 - 1 / (q : ℝ)) * (1 + 1 / (q : ℝ))) ^ q := (mul_pow _ _ _).symm
      _ ≤ 1 ^ q := pow_le_pow_left₀ h_prod_nonneg h_prod_le q
      _ = 1 := one_pow q
  linarith

lemma amp_error_bound (q n : ℕ) (hq : 1 ≤ q) :
    (1 - 1 / (q : ℝ)) ^ (q * (n + 2)) ≤ 1 / (4 * ((n + 1 : ℕ) : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsub : 0 ≤ 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by positivity)
    linarith
  have hpow : (1 - 1 / (q : ℝ)) ^ (q * (n + 2)) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hsub q) (one_sub_inv_pow_le_half q hq) (n + 2)
  have h2n : 4 * (n + 1) ≤ 2 ^ (n + 2) := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have h2r : 4 * ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
    exact_mod_cast h2n
  calc
    (1 - 1 / (q : ℝ)) ^ (q * (n + 2)) ≤ (1 / 2 : ℝ) ^ (n + 2) := hpow
    _ = 1 / (2 : ℝ) ^ (n + 2) := by rw [one_div_pow]
    _ ≤ 1 / (4 * ((n + 1 : ℕ) : ℝ)) := one_div_le_one_div_of_le (by positivity) h2r

/-- Repeated AND-amplification oracle program: queries `q 0, ..., q (reps - 1)` and returns `true`
iff every query returns `true`. -/
@[expose] def ampQueryProg {β : Type*} (q : ℕ → β) : ℕ → OracleProg β Bool
  | 0 => .halt true
  | r + 1 => .query (q r) fun b => if b then ampQueryProg q r else .halt false

@[simp] lemma ampQueryProg_zero {β : Type*} (q : ℕ → β) :
    ampQueryProg q 0 = .halt true := rfl

@[simp] lemma ampQueryProg_succ {β : Type*} (q : ℕ → β) (r : ℕ) :
    ampQueryProg q (r + 1) =
      .query (q r) fun b => if b then ampQueryProg q r else .halt false := rfl

lemma ampQueryProg_eval_eq_true {β : Type*} (O : β → Bool) (q : ℕ → β) (reps : ℕ) :
    (ampQueryProg q reps).eval O = true ↔ ∀ i : Fin reps, O (q i.1) = true := by
  induction reps with
  | zero =>
    simp only [ampQueryProg, OracleProg.eval, true_iff]
    exact fun i => Fin.elim0 i
  | succ r ih =>
    simp only [ampQueryProg, OracleProg.eval]
    cases h : O (q r) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, OracleProg.eval, false_iff, not_forall]
      exact ⟨Fin.last r, by simp [h]⟩
    | true =>
      simp only [↓reduceIte, ih]
      constructor
      · intro h1 i
        refine Fin.lastCases ?_ ?_ i
        · simpa using h
        · intro j
          exact h1 j
      · intro h2 i
        exact h2 i.castSucc

lemma ampQueryProg_queryDepth_le {β : Type*} (q : ℕ → β) (reps : ℕ) :
    (ampQueryProg q reps).queryDepth ≤ reps := by
  induction reps with
  | zero =>
    simp
  | succ r ih =>
    simp [ampQueryProg, OracleProg.queryDepth]
    omega
end PaperLib.Computability.Complexity.RandomizedReductions
