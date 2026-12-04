module

public import PaperLib.Logic.ReverseMathematics.Defs
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion

import Mathlib.Tactic.Positivity

/-!
# Enumerable and Countable Sets of Reals, Binary Expansions, and Cantor's Theorem

This module formalizes third-order notions of enumerability and countability for sets of real
numbers, binary and ternary Cantor-space representations of the unit interval $[0, 1]$, Cantor's
uncountability theorem, and rational density and continuous-function separation principles in
higher-order Reverse Mathematics ($\mathcal{L}_\omega$):
- third-order enumerable (`IsRMEnumerable`) and third-order countable (`IsRMCountable`) subsets of
  $\mathbb{R}$, their monotonicity, classical equivalence (`IsRMEnumerable.isRMCountable`,
  `IsRMCountable.isRMEnumerable`, `isRMEnumerable_iff_isRMCountable`, `isRMEnumerable_tfae`), and
  closure under finite sets, sequence ranges, binary unions, and countable unions;
- the ternary Cantor embedding `cantorToIcc` from Cantor space $\mathbb{N} \to \mathrm{Bool}$ into
  $[0, 1]$, its connection to `Real.ofDigits` (`cantorToIcc_eq_ofDigits`), and its injectivity
  (`injective_cantorToIcc`, `cantorToIcc_inj`);
- injectivity on $[0, 1]$ (`injOn_realToCantor_Icc`) and digit-floor properties of the canonical
  binary digit representation `MeasureTheory.realToCantor` from $\mathbb{R}$ to
  $\mathbb{N} \to \mathrm{Bool}$;
- Cantor's uncountability theorem on Cantor space (`not_exists_injective_cantor`), the equivalence
  between $\mathsf{NIN}_{[0, 1]}$ and $\mathsf{NIN}_{2^{\mathbb{N}}}$
  (`not_exists_injOn_Icc_iff_not_exists_injective_cantor`), the uncountability and
  non-enumerability ($\mathsf{NBI}$) of $[0, 1]$ (`not_isRMCountable_Icc_zero_one`,
  `not_isRMEnumerable_Icc_zero_one`, `exists_mem_Icc_zero_one_notMem_range`), and nontrivial
  positive and negative witnesses (`exists_nontrivial_isRMEnumerable`,
  `exists_nontrivial_not_isRMEnumerable`, `exists_nontrivial_isRMCountable`,
  `exists_nontrivial_not_isRMCountable`);
- the canonical retraction pair (`seqToCantor`, `cantorToSeq`) between Baire space
  $\mathbb{N} \to \mathbb{N}$ and Cantor space $\mathbb{N} \to \mathrm{Bool}$, its bridge to
  Kleene's quantifier (`IsKleeneExists2.apply_cantorToSeq_eq_zero_iff`), series expansion and
  surjectivity properties of the binary evaluation map `MeasureTheory.binaryCantorToReal` onto
  $[0, 1]$ (`binaryCantorToReal_eq_tsum`, `leftInvOn_binaryCantorToReal_realToCantor`,
  `surjOn_binaryCantorToReal_Icc`, `range_binaryCantorToReal`,
  `exists_binaryCantorToReal_seqToCantor_eq`);
- rational density in $[0, 1]$ (`exists_rat_mem_Icc_zero_one_abs_sub_lt`) and equality of
  continuous functions into Hausdorff spaces agreeing on $\mathbb{Q}$
  (`Continuous.eq_of_forall_rat_eq`).

## Main declarations

- `IsRMEnumerable`, `isRMEnumerable_iff`, `IsRMCountable`, `isRMCountable_iff`,
  `IsRMEnumerable.mono`, `IsRMCountable.mono`, `IsRMEnumerable.isRMCountable`,
  `IsRMCountable.isRMEnumerable`, `isRMEnumerable_iff_isRMCountable`,
  `isRMCountable_iff_countable`, `isRMEnumerable_iff_countable`, `isRMEnumerable_tfae`,
  `Set.Finite.isRMEnumerable`, `Set.Finite.isRMCountable`, `IsRMEnumerable.union`,
  `IsRMCountable.union`, `isRMEnumerable_iUnion`, `isRMCountable_iUnion`: third-order enumerability
  and countability of sets of real numbers.
- `cantorToIcc`, `cantorToIcc_def`, `cantorToIcc_eq_ofDigits`, `cantorToIcc_nonneg`,
  `cantorToIcc_le_half`, `cantorToIcc_mem_Icc`, `injective_cantorToIcc`, `cantorToIcc_inj`:
  ternary Cantor embedding of $\mathbb{N} \to \mathrm{Bool}$ into $[0, 1]$.
- `natFloor_two_pow_mul_eq_of_realToCantor_eq`, `exists_realToCantor_eq_false_of_lt_one`,
  `injOn_realToCantor_Icc`: digit-floor properties and injectivity on $[0, 1]$ of
  `MeasureTheory.realToCantor`.
- `not_exists_injective_cantor`, `not_exists_injOn_Icc_iff_not_exists_injective_cantor`,
  `not_isRMCountable_Icc_zero_one`, `not_isRMEnumerable_Icc_zero_one`,
  `exists_mem_Icc_zero_one_notMem_range`, `exists_nontrivial_isRMEnumerable`,
  `exists_nontrivial_not_isRMEnumerable`, `exists_nontrivial_isRMCountable`,
  `exists_nontrivial_not_isRMCountable`: Cantor's theorem ($\mathsf{NIN}$ and $\mathsf{NBI}$) on
  Cantor space and $[0, 1]$, together with nontrivial positive and negative witnesses.
- `seqToCantor`, `seqToCantor_apply`, `cantorToSeq`, `cantorToSeq_apply`,
  `seqToCantor_cantorToSeq`, `injective_cantorToSeq`, `surjective_seqToCantor`,
  `IsKleeneExists2.apply_cantorToSeq_eq_zero_iff`, `summable_binaryCantorToReal_term`,
  `binaryCantorToReal_eq_tsum`, `sum_binaryCantorToReal_realToCantor`,
  `leftInvOn_binaryCantorToReal_realToCantor`, `surjOn_binaryCantorToReal_Icc`,
  `range_binaryCantorToReal`, `exists_binaryCantorToReal_seqToCantor_eq`: Baire--Cantor retraction
  and series/surjectivity properties of `MeasureTheory.binaryCantorToReal` onto $[0, 1]$.
- `exists_rat_mem_Icc_zero_one_abs_sub_lt`, `Continuous.eq_of_forall_rat_eq`: rational
  approximation in $[0, 1]$ and separation of continuous functions on $\mathbb{R}$.
-/

@[expose] public section

section CountableAndEnumerableSets

/-- A set of real numbers $A \subseteq \mathbb{R}$ is RM-enumerable (`IsRMEnumerable`) if there
is a sequence $x : \mathbb{N} \to \mathbb{R}$ whose range contains all elements of $A$. -/
def IsRMEnumerable (A : Set ℝ) : Prop :=
  ∃ x : ℕ → ℝ, ∀ a ∈ A, ∃ n : ℕ, x n = a

/-- Definitional characterization of `IsRMEnumerable`. -/
@[grind =]
lemma isRMEnumerable_iff {A : Set ℝ} :
    IsRMEnumerable A ↔ ∃ x : ℕ → ℝ, ∀ a ∈ A, ∃ n : ℕ, x n = a :=
  Iff.rfl

/-- A set of real numbers $A \subseteq \mathbb{R}$ is RM-countable (`IsRMCountable`) if there is
a function $Y : \mathbb{R} \to \mathbb{N}$ that is injective on $A$. -/
def IsRMCountable (A : Set ℝ) : Prop :=
  ∃ Y : ℝ → ℕ, Set.InjOn Y A

/-- Definitional characterization of `IsRMCountable`. -/
@[grind =]
lemma isRMCountable_iff {A : Set ℝ} :
    IsRMCountable A ↔ ∃ Y : ℝ → ℕ, Set.InjOn Y A :=
  Iff.rfl

/-- If $A \subseteq B \subseteq \mathbb{R}$ and $B$ is RM-enumerable, then $A$ is RM-enumerable. -/
lemma IsRMEnumerable.mono {A B : Set ℝ} (hAB : A ⊆ B) (hB : IsRMEnumerable B) :
    IsRMEnumerable A := by
  rcases hB with ⟨x, hx⟩
  exact ⟨x, fun a ha ↦ hx a (hAB ha)⟩

/-- If $A \subseteq B \subseteq \mathbb{R}$ and $B$ is RM-countable, then $A$ is RM-countable. -/
lemma IsRMCountable.mono {A B : Set ℝ} (hAB : A ⊆ B) (hB : IsRMCountable B) :
    IsRMCountable A := by
  rcases hB with ⟨Y, hY⟩
  exact ⟨Y, hY.mono hAB⟩

/-- Every RM-enumerable set of real numbers is RM-countable. -/
theorem IsRMEnumerable.isRMCountable {A : Set ℝ} (hA : IsRMEnumerable A) :
    IsRMCountable A := by
  classical
  rcases hA with ⟨x, hx⟩
  refine ⟨fun a ↦ if ha : a ∈ A then Nat.find (hx a ha) else 0, fun a ha b hb hab ↦ ?_⟩
  simp only [ha, hb, ↓reduceDIte] at hab
  have ha_eq : x (Nat.find (hx a ha)) = a := Nat.find_spec (hx a ha)
  have hb_eq : x (Nat.find (hx b hb)) = b := Nat.find_spec (hx b hb)
  rw [← ha_eq, ← hb_eq, hab]

/-- A set $A \subseteq \mathbb{R}$ is RM-countable if and only if $A$ is countable in the standard
sense (`Set.Countable`). -/
theorem isRMCountable_iff_countable {A : Set ℝ} :
    IsRMCountable A ↔ A.Countable := by
  classical
  rw [Set.countable_iff_exists_injOn]
  exact ⟨fun ⟨Y, hY⟩ ↦ ⟨Y, hY⟩, fun ⟨Y, hY⟩ ↦ ⟨Y, hY⟩⟩

/-- A set $A \subseteq \mathbb{R}$ is RM-enumerable if and only if $A$ is countable in the standard
sense (`Set.Countable`). -/
theorem isRMEnumerable_iff_countable {A : Set ℝ} :
    IsRMEnumerable A ↔ A.Countable := by
  classical
  constructor
  · intro hA
    exact isRMCountable_iff_countable.1 hA.isRMCountable
  · intro hA
    rcases isRMCountable_iff_countable.2 hA with ⟨Y, hY⟩
    refine ⟨fun n ↦ if h : ∃ a ∈ A, Y a = n then Classical.choose h else 0, fun a ha ↦ ?_⟩
    refine ⟨Y a, ?_⟩
    have hex : ∃ b ∈ A, Y b = Y a := ⟨a, ha, rfl⟩
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hbA, hbY⟩
    exact hY hbA ha hbY

/-- Classically, every RM-countable set of real numbers is RM-enumerable. -/
theorem IsRMCountable.isRMEnumerable {A : Set ℝ} (hA : IsRMCountable A) :
    IsRMEnumerable A :=
  isRMEnumerable_iff_countable.2 (isRMCountable_iff_countable.1 hA)

/-- Classically, a subset $A \subseteq \mathbb{R}$ is RM-enumerable if and only if it is
RM-countable. -/
theorem isRMEnumerable_iff_isRMCountable {A : Set ℝ} :
    IsRMEnumerable A ↔ IsRMCountable A :=
  ⟨IsRMEnumerable.isRMCountable, IsRMCountable.isRMEnumerable⟩

/-- For any subset $A \subseteq \mathbb{R}$, the following are equivalent:
(1) `IsRMEnumerable` on $A$; (2) `IsRMCountable` on $A$; (3) `Set.Countable` on $A$. -/
theorem isRMEnumerable_tfae (A : Set ℝ) :
    List.TFAE [IsRMEnumerable A, IsRMCountable A, A.Countable] := by
  tfae_have 1 → 2 := IsRMEnumerable.isRMCountable
  tfae_have 2 → 3 := isRMCountable_iff_countable.1
  tfae_have 3 → 1 := isRMEnumerable_iff_countable.2
  tfae_finish

/-- Every finite set of real numbers is RM-enumerable. -/
lemma _root_.Set.Finite.isRMEnumerable {A : Set ℝ} (hA : A.Finite) :
    IsRMEnumerable A :=
  isRMEnumerable_iff_countable.2 hA.countable

/-- Every finite set of real numbers is RM-countable. -/
lemma _root_.Set.Finite.isRMCountable {A : Set ℝ} (hA : A.Finite) :
    IsRMCountable A :=
  isRMCountable_iff_countable.2 hA.countable

/-- The empty set of real numbers is RM-enumerable. -/
@[simp]
lemma isRMEnumerable_empty : IsRMEnumerable (∅ : Set ℝ) :=
  Set.finite_empty.isRMEnumerable

/-- The empty set of real numbers is RM-countable. -/
@[simp]
lemma isRMCountable_empty : IsRMCountable (∅ : Set ℝ) :=
  Set.finite_empty.isRMCountable

/-- Every singleton subset $\{a\} \subseteq \mathbb{R}$ is RM-enumerable. -/
@[simp]
lemma isRMEnumerable_singleton (a : ℝ) : IsRMEnumerable ({a} : Set ℝ) :=
  (Set.finite_singleton a).isRMEnumerable

/-- Every singleton subset $\{a\} \subseteq \mathbb{R}$ is RM-countable. -/
@[simp]
lemma isRMCountable_singleton (a : ℝ) : IsRMCountable ({a} : Set ℝ) :=
  (Set.finite_singleton a).isRMCountable

/-- The range of any sequence $x : \mathbb{N} \to \mathbb{R}$ is RM-enumerable. -/
lemma isRMEnumerable_range (x : ℕ → ℝ) : IsRMEnumerable (Set.range x) :=
  ⟨x, fun _ ⟨n, hn⟩ ↦ ⟨n, hn⟩⟩

/-- The range of any sequence $x : \mathbb{N} \to \mathbb{R}$ is RM-countable. -/
lemma isRMCountable_range (x : ℕ → ℝ) : IsRMCountable (Set.range x) :=
  (isRMEnumerable_range x).isRMCountable

/-- The set of natural numbers $\mathrm{range}(\mathrm{Nat.cast}) \subseteq \mathbb{R}$ is
RM-enumerable. -/
lemma isRMEnumerable_range_natCast : IsRMEnumerable (Set.range (Nat.cast : ℕ → ℝ)) :=
  isRMEnumerable_range Nat.cast

/-- The set of natural numbers $\mathrm{range}(\mathrm{Nat.cast}) \subseteq \mathbb{R}$ is
RM-countable. -/
lemma isRMCountable_range_natCast : IsRMCountable (Set.range (Nat.cast : ℕ → ℝ)) :=
  isRMCountable_range Nat.cast

/-- The union of two RM-enumerable subsets of $\mathbb{R}$ is RM-enumerable. -/
lemma IsRMEnumerable.union {A B : Set ℝ} (hA : IsRMEnumerable A) (hB : IsRMEnumerable B) :
    IsRMEnumerable (A ∪ B) :=
  isRMEnumerable_iff_countable.2
    ((isRMEnumerable_iff_countable.1 hA).union (isRMEnumerable_iff_countable.1 hB))

/-- The union of two RM-countable subsets of $\mathbb{R}$ is RM-countable. -/
lemma IsRMCountable.union {A B : Set ℝ} (hA : IsRMCountable A) (hB : IsRMCountable B) :
    IsRMCountable (A ∪ B) :=
  isRMCountable_iff_countable.2
    ((isRMCountable_iff_countable.1 hA).union (isRMCountable_iff_countable.1 hB))

/-- A countable union of RM-enumerable subsets of $\mathbb{R}$ is RM-enumerable. -/
lemma isRMEnumerable_iUnion {A : ℕ → Set ℝ} (hA : ∀ n : ℕ, IsRMEnumerable (A n)) :
    IsRMEnumerable (⋃ n : ℕ, A n) :=
  isRMEnumerable_iff_countable.2
    (Set.countable_iUnion fun n ↦ isRMEnumerable_iff_countable.1 (hA n))

/-- A countable union of RM-countable subsets of $\mathbb{R}$ is RM-countable. -/
lemma isRMCountable_iUnion {A : ℕ → Set ℝ} (hA : ∀ n : ℕ, IsRMCountable (A n)) :
    IsRMCountable (⋃ n : ℕ, A n) :=
  isRMCountable_iff_countable.2
    (Set.countable_iUnion fun n ↦ isRMCountable_iff_countable.1 (hA n))

end CountableAndEnumerableSets

section TernaryCantorEmbedding

/-- The ternary Cantor embedding
$\mathrm{cantorToIcc} : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ defined by
$\alpha \mapsto \sum_{n=0}^{\infty} \frac{\mathbf{1}_{\alpha(n) = \mathrm{true}}}{3^{n+1}}$. -/
noncomputable def cantorToIcc (α : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if α n then (1 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)

/-- Definitional expansion of `cantorToIcc` at $\alpha$. -/
lemma cantorToIcc_def (α : ℕ → Bool) :
    cantorToIcc α = ∑' n : ℕ, (if α n then (1 : ℝ) else 0) / (3 : ℝ) ^ (n + 1) :=
  rfl

private lemma cantorToIcc_term_eq_ofDigitsTerm (α : ℕ → Bool) (n : ℕ) :
    (if α n then (1 : ℝ) else 0) / (3 : ℝ) ^ (n + 1) =
      Real.ofDigitsTerm (b := 3) (fun n ↦ if α n then (1 : Fin 3) else 0) n := by
  cases h : α n <;> simp [Real.ofDigitsTerm, h, div_eq_mul_inv]

/-- The ternary Cantor embedding `cantorToIcc` at $\alpha$ coincides with Mathlib's base-$3$ digit
evaluation `Real.ofDigits` on the digit sequence
$n \mapsto \text{if } \alpha(n) \text{ then } 1 \text{ else } 0$. -/
lemma cantorToIcc_eq_ofDigits (α : ℕ → Bool) :
    cantorToIcc α = Real.ofDigits (b := 3) (fun n ↦ if α n then (1 : Fin 3) else 0) := by
  rw [cantorToIcc_def, Real.ofDigits]
  exact tsum_congr (cantorToIcc_term_eq_ofDigitsTerm α)

/-- Summability of the series defining `cantorToIcc` at $\alpha$ for any $\alpha : \mathbb{N} \to
\mathrm{Bool}$. -/
lemma summable_cantorToIcc_term (α : ℕ → Bool) :
    Summable (fun n : ℕ ↦ (if α n then (1 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)) := by
  simpa only [cantorToIcc_term_eq_ofDigitsTerm] using
    Real.summable_ofDigitsTerm (b := 3) (digits := fun n ↦ if α n then (1 : Fin 3) else 0)

private lemma two_mul_cantorToIcc_eq_ofDigits (α : ℕ → Bool) :
    2 * cantorToIcc α = Real.ofDigits (b := 3) (fun n ↦ if α n then (2 : Fin 3) else 0) := by
  rw [cantorToIcc_def, Real.ofDigits, ← (summable_cantorToIcc_term α).tsum_mul_left 2]
  refine tsum_congr fun n ↦ ?_
  cases h : α n <;> simp [Real.ofDigitsTerm, h, div_eq_mul_inv]

/-- For every $\alpha : \mathbb{N} \to \mathrm{Bool}$, the ternary Cantor evaluation `cantorToIcc`
at $\alpha$ is non-negative. -/
lemma cantorToIcc_nonneg (α : ℕ → Bool) : 0 ≤ cantorToIcc α := by
  rw [cantorToIcc_eq_ofDigits]
  exact Real.ofDigits_nonneg _

/-- For every $\alpha : \mathbb{N} \to \mathrm{Bool}$, the ternary Cantor evaluation `cantorToIcc`
at $\alpha$ is at most $1 / 2$. -/
lemma cantorToIcc_le_half (α : ℕ → Bool) : cantorToIcc α ≤ 1 / 2 := by
  have h := Real.ofDigits_le_one (b := 3) (fun n ↦ if α n then (2 : Fin 3) else 0)
  rw [← two_mul_cantorToIcc_eq_ofDigits] at h
  linarith

/-- Every sequence $\alpha : \mathbb{N} \to \mathrm{Bool}$ is mapped by `cantorToIcc` into the
unit interval $[0, 1]$. -/
theorem cantorToIcc_mem_Icc (α : ℕ → Bool) :
    cantorToIcc α ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cantorToIcc_nonneg α, (cantorToIcc_le_half α).trans (by norm_num)⟩

/-- The ternary Cantor embedding `cantorToIcc` maps the constant-`false` sequence to $0$. -/
@[simp, grind =]
lemma cantorToIcc_const_false : cantorToIcc (fun _ ↦ false) = 0 := by
  simp only [cantorToIcc_eq_ofDigits, Bool.false_eq_true, ↓reduceIte, Real.ofDigits_const_zero]

/-- The ternary Cantor embedding `cantorToIcc` maps the constant-`true` sequence to $1 / 2$. -/
@[simp, grind =]
lemma cantorToIcc_const_true : cantorToIcc (fun _ ↦ true) = 1 / 2 := by
  have h := two_mul_cantorToIcc_eq_ofDigits (fun _ ↦ true)
  have h1 : Real.ofDigits (b := 3) (fun _ ↦ (2 : Fin 3)) = 1 :=
    Real.ofDigits_const_last_eq_one 2
  simp only [↓reduceIte, h1] at h
  linarith

/-- If $\alpha, \beta : \mathbb{N} \to \mathrm{Bool}$ agree on all indices $i < k$ and satisfy
$\beta(k) = \mathrm{false}$ and $\alpha(k) = \mathrm{true}$, then
$\mathrm{cantorToIcc}(\beta) < \mathrm{cantorToIcc}(\alpha)$. -/
lemma cantorToIcc_lt_of_first_diff {α β : ℕ → Bool} {k : ℕ}
    (hpre : ∀ i < k, α i = β i) (hβ : β k = false) (hα : α k = true) :
    cantorToIcc β < cantorToIcc α := by
  have hlt : Real.ofDigits (b := 3) (fun n ↦ if β n then (2 : Fin 3) else 0) <
      Real.ofDigits (b := 3) (fun n ↦ if α n then (2 : Fin 3) else 0) :=
    Real.ofDigits_lt_ofDigits_of_add_one_lt (n := k)
      (fun i hi ↦ by simp [hpre i hi]) (by simp [hα, hβ])
  rw [← two_mul_cantorToIcc_eq_ofDigits, ← two_mul_cantorToIcc_eq_ofDigits] at hlt
  linarith

/-- The ternary Cantor embedding `cantorToIcc` is injective on Cantor space
$\mathbb{N} \to \mathrm{Bool}$. -/
theorem injective_cantorToIcc : Function.Injective cantorToIcc := by
  classical
  intro α β heq
  by_contra hne
  have hex : ∃ n : ℕ, α n ≠ β n := Function.ne_iff.1 hne
  let k := Nat.find hex
  have hk_ne : α k ≠ β k := Nat.find_spec hex
  have hpre : ∀ i < k, α i = β i := fun i hi ↦ not_ne_iff.1 (Nat.find_min hex hi)
  cases hα : α k <;> cases hβ : β k
  · exact hk_ne (hα.trans hβ.symm)
  · exact ne_of_lt (cantorToIcc_lt_of_first_diff (fun i hi ↦ (hpre i hi).symm) hα hβ) heq
  · exact ne_of_gt (cantorToIcc_lt_of_first_diff hpre hβ hα) heq
  · exact hk_ne (hα.trans hβ.symm)

/-- Injectivity equivalence for the ternary Cantor embedding `cantorToIcc`. -/
@[simp, grind =]
lemma cantorToIcc_inj {α β : ℕ → Bool} :
    cantorToIcc α = cantorToIcc β ↔ α = β :=
  injective_cantorToIcc.eq_iff

end TernaryCantorEmbedding

section BinaryDigitRepresentation

private lemma natFloor_two_pow_succ_mul_div_two (k : ℕ) (x : ℝ) :
    ⌊(2 : ℝ) ^ (k + 1) * x⌋₊ / 2 = ⌊(2 : ℝ) ^ k * x⌋₊ := by
  rw [pow_succ', mul_assoc]
  simpa using Nat.cast_mul_floor_div_cancel (n := 2) two_ne_zero ((2 : ℝ) ^ k * x)

/-- If $x, y \in [0, 1)$ have the same binary digit sequence under `MeasureTheory.realToCantor`,
then $\lfloor 2^k x \rfloor_+ = \lfloor 2^k y \rfloor_+$ for all $k \in \mathbb{N}$. -/
lemma natFloor_two_pow_mul_eq_of_realToCantor_eq {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (heq : MeasureTheory.realToCantor x = MeasureTheory.realToCantor y) :
    ∀ k : ℕ, ⌊(2 : ℝ) ^ k * x⌋₊ = ⌊(2 : ℝ) ^ k * y⌋₊
  | 0 => by
    have hfx : ⌊(1 : ℝ) * x⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    have hfy : ⌊(1 : ℝ) * y⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    simpa using hfx.trans hfy.symm
  | k + 1 => by
    have ih := natFloor_two_pow_mul_eq_of_realToCantor_eq hx0 hx1 hy0 hy1 heq k
    have hdiv_x := natFloor_two_pow_succ_mul_div_two k x
    have hdiv_y := natFloor_two_pow_succ_mul_div_two k y
    have hbit := congr_fun heq k
    rw [MeasureTheory.realToCantor_of_mem_Ico hx0 hx1 k,
      MeasureTheory.realToCantor_of_mem_Ico hy0 hy1 k, decide_eq_decide] at hbit
    omega

/-- Every real number $x \in [0, 1)$ has at least one binary digit equal to `false` under
`MeasureTheory.realToCantor` at $x$. -/
lemma exists_realToCantor_eq_false_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ n : ℕ, MeasureTheory.realToCantor x n = false := by
  by_contra! hall
  have hpow : ∀ k : ℕ, ⌊(2 : ℝ) ^ k * x⌋₊ = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero =>
      have hfx : ⌊(1 : ℝ) * x⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
      simpa using hfx
    | succ k ih =>
      have hdiv := natFloor_two_pow_succ_mul_div_two k x
      have hbit := hall k
      rw [MeasureTheory.realToCantor_of_mem_Ico hx0 hx1 k] at hbit
      have hmod : ⌊(2 : ℝ) ^ (k + 1) * x⌋₊ % 2 = 1 :=
        of_decide_eq_true (Bool.eq_true_of_ne_false hbit)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - x))
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hle := Nat.floor_le (a := (2 : ℝ) ^ k * x) (mul_nonneg (by positivity) hx0)
  rw [hpow k] at hle
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hle
  have hsub : 0 < 1 - x := by linarith
  have h1 : (2 : ℝ) ^ k * (1 - x) ≤ 1 := by linarith
  have h2 : 1 < (2 : ℝ) ^ k * (1 - x) := by
    calc
      1 = (1 / (1 - x)) * (1 - x) := by field_simp
      _ < (k : ℝ) * (1 - x) := by gcongr
      _ < (2 : ℝ) ^ k * (1 - x) := by gcongr
  linarith

/-- The binary digit representation map `MeasureTheory.realToCantor` is injective on the unit
interval $[0, 1]$. -/
theorem injOn_realToCantor_Icc :
    Set.InjOn MeasureTheory.realToCantor (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy heq
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rfl
    · obtain ⟨n, hn⟩ := exists_realToCantor_eq_false_of_lt_one hy.1 hy1
      have h1 : MeasureTheory.realToCantor 1 n = true :=
        MeasureTheory.realToCantor_of_one_le le_rfl n
      rw [heq, hn] at h1
      exact absurd h1 Bool.false_ne_true
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · obtain ⟨n, hn⟩ := exists_realToCantor_eq_false_of_lt_one hx.1 hx1
      have h1 : MeasureTheory.realToCantor 1 n = true :=
        MeasureTheory.realToCantor_of_one_le le_rfl n
      rw [← heq, hn] at h1
      exact absurd h1 Bool.false_ne_true
    · by_contra hne
      have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / |x - y|)
      have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      have hfeq := natFloor_two_pow_mul_eq_of_realToCantor_eq hx.1 hx1 hy.1 hy1 heq k
      have hxl := Nat.floor_le (a := (2 : ℝ) ^ k * x) (mul_nonneg (by positivity) hx.1)
      have hxu := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
      have hyl := Nat.floor_le (a := (2 : ℝ) ^ k * y) (mul_nonneg (by positivity) hy.1)
      have hyu := Nat.lt_floor_add_one ((2 : ℝ) ^ k * y)
      rw [hfeq] at hxl hxu
      have habs : (2 : ℝ) ^ k * |x - y| < 1 := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), ← abs_mul, mul_sub,
          abs_lt]
        constructor <;> linarith
      have hgt : 1 < (2 : ℝ) ^ k * |x - y| := by
        calc
          1 = (1 / |x - y|) * |x - y| := by field_simp
          _ < (k : ℝ) * |x - y| := by gcongr
          _ < (2 : ℝ) ^ k * |x - y| := by gcongr
      linarith

end BinaryDigitRepresentation

section CantorUncountability

/-- There is no injection from Cantor space $\mathbb{N} \to \mathrm{Bool}$ to $\mathbb{N}$. -/
theorem not_exists_injective_cantor :
    ¬ ∃ Z : (ℕ → Bool) → ℕ, Function.Injective Z := by
  rintro ⟨Z, hZ⟩
  classical
  refine Function.cantor_injective (fun S : Set ℕ ↦ Z (fun n ↦ decide (n ∈ S))) ?_
  intro S T hST
  ext n
  have hfun := congr_fun (hZ hST) n
  simpa only [decide_eq_decide] using hfun

/-- Equivalence between the uncountability principle $\mathsf{NIN}_{[0, 1]}$ on $[0, 1]$ and
$\mathsf{NIN}_{2^{\mathbb{N}}}$ on Cantor space $\mathbb{N} \to \mathrm{Bool}$. -/
theorem not_exists_injOn_Icc_iff_not_exists_injective_cantor :
    (¬ ∃ Y : ℝ → ℕ, Set.InjOn Y (Set.Icc (0 : ℝ) 1)) ↔
      ¬ ∃ Z : (ℕ → Bool) → ℕ, Function.Injective Z := by
  constructor
  · intro hnin ⟨Z, hZ⟩
    refine hnin ⟨fun x ↦ Z (MeasureTheory.realToCantor x), ?_⟩
    intro x hx y hy hxy
    exact injOn_realToCantor_Icc hx hy (hZ hxy)
  · intro hcantor ⟨Y, hY⟩
    refine hcantor ⟨fun α ↦ Y (cantorToIcc α), ?_⟩
    intro α β hαβ
    exact injective_cantorToIcc (hY (cantorToIcc_mem_Icc α) (cantorToIcc_mem_Icc β) hαβ)

/-- Cantor's theorem: the unit interval $[0, 1] \subseteq \mathbb{R}$ is not RM-countable. -/
theorem not_isRMCountable_Icc_zero_one :
    ¬ IsRMCountable (Set.Icc (0 : ℝ) 1) :=
  not_exists_injOn_Icc_iff_not_exists_injective_cantor.2 not_exists_injective_cantor

/-- Cantor's theorem: the unit interval $[0, 1] \subseteq \mathbb{R}$ is not RM-enumerable. -/
theorem not_isRMEnumerable_Icc_zero_one :
    ¬ IsRMEnumerable (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isRMCountable_Icc_zero_one h.isRMCountable

/-- Cantor's non-enumeration property ($\mathsf{NBI}$) on $[0, 1]$: for every sequence
$x : \mathbb{N} \to \mathbb{R}$, there exists $y \in [0, 1]$ such that $x_n \ne y$ for all
$n \in \mathbb{N}$. -/
theorem exists_mem_Icc_zero_one_notMem_range (x : ℕ → ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ, x n ≠ y := by
  by_contra h
  push Not at h
  exact not_isRMEnumerable_Icc_zero_one ⟨x, h⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is RM-enumerable, witnessed by
$\mathrm{range}(\mathrm{Nat.cast}) \subseteq \mathbb{R}$. -/
lemma exists_nontrivial_isRMEnumerable :
    ∃ A : Set ℝ, Nontrivial A ∧ IsRMEnumerable A :=
  ⟨Set.range (Nat.cast : ℕ → ℝ),
    ⟨⟨0, ⟨0, Nat.cast_zero⟩⟩, ⟨1, ⟨1, Nat.cast_one⟩⟩, Subtype.coe_ne_coe.1 zero_ne_one⟩,
    isRMEnumerable_range_natCast⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is not RM-enumerable, witnessed by the
closed unit interval $[0, 1] \subseteq \mathbb{R}$. -/
lemma exists_nontrivial_not_isRMEnumerable :
    ∃ A : Set ℝ, Nontrivial A ∧ ¬ IsRMEnumerable A :=
  ⟨Set.Icc (0 : ℝ) 1,
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩, Subtype.coe_ne_coe.1 zero_ne_one⟩,
    not_isRMEnumerable_Icc_zero_one⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is RM-countable, witnessed by
$\mathrm{range}(\mathrm{Nat.cast}) \subseteq \mathbb{R}$. -/
lemma exists_nontrivial_isRMCountable :
    ∃ A : Set ℝ, Nontrivial A ∧ IsRMCountable A :=
  ⟨Set.range (Nat.cast : ℕ → ℝ),
    ⟨⟨0, ⟨0, Nat.cast_zero⟩⟩, ⟨1, ⟨1, Nat.cast_one⟩⟩, Subtype.coe_ne_coe.1 zero_ne_one⟩,
    isRMCountable_range_natCast⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is not RM-countable, witnessed by the
closed unit interval $[0, 1] \subseteq \mathbb{R}$. -/
lemma exists_nontrivial_not_isRMCountable :
    ∃ A : Set ℝ, Nontrivial A ∧ ¬ IsRMCountable A :=
  ⟨Set.Icc (0 : ℝ) 1,
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩, Subtype.coe_ne_coe.1 zero_ne_one⟩,
    not_isRMCountable_Icc_zero_one⟩

end CantorUncountability

section BaireCantorRetractionAndBinaryEvaluation

/-- Canonical projection from Baire space $\mathbb{N} \to \mathbb{N}$ to Cantor space
$\mathbb{N} \to \mathrm{Bool}$ mapping $f$ to $\lambda k.\; \mathrm{decide}(f(k) = 0)$. -/
def seqToCantor (f : ℕ → ℕ) (k : ℕ) : Bool :=
  decide (f k = 0)

/-- Pointwise evaluation of the Baire-to-Cantor projection `seqToCantor`. -/
@[grind =]
lemma seqToCantor_apply (f : ℕ → ℕ) (k : ℕ) :
    seqToCantor f k = decide (f k = 0) :=
  rfl

/-- Canonical right-inverse embedding from Cantor space $\mathbb{N} \to \mathrm{Bool}$ into Baire
space $\mathbb{N} \to \mathbb{N}$ mapping $\alpha$ to
$\lambda k.\; \text{if } \alpha(k) \text{ then } 0 \text{ else } 1$. -/
def cantorToSeq (α : ℕ → Bool) (k : ℕ) : ℕ :=
  if α k then 0 else 1

/-- Pointwise evaluation of the Cantor-to-Baire embedding `cantorToSeq`. -/
@[grind =]
lemma cantorToSeq_apply (α : ℕ → Bool) (k : ℕ) :
    cantorToSeq α k = if α k then 0 else 1 :=
  rfl

/-- Every coordinate of `cantorToSeq` at $\alpha$ is at most $1$. -/
lemma cantorToSeq_le_one (α : ℕ → Bool) (k : ℕ) :
    cantorToSeq α k ≤ 1 := by
  simp only [cantorToSeq_apply]
  split_ifs <;> omega

/-- Retraction identity: applying `seqToCantor` to `cantorToSeq` of $\alpha$ recovers $\alpha$ for
every $\alpha : \mathbb{N} \to \mathrm{Bool}$. -/
@[simp, grind =]
lemma seqToCantor_cantorToSeq (α : ℕ → Bool) :
    seqToCantor (cantorToSeq α) = α := by
  ext k
  cases h : α k <;> simp [seqToCantor_apply, cantorToSeq_apply, h]

/-- Pointwise retraction identity: evaluating `seqToCantor` on `cantorToSeq` of $\alpha$ at $k$
recovers $\alpha(k)$ for every $\alpha : \mathbb{N} \to \mathrm{Bool}$ and $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma seqToCantor_cantorToSeq_apply (α : ℕ → Bool) (k : ℕ) :
    seqToCantor (cantorToSeq α) k = α k :=
  congr_fun (seqToCantor_cantorToSeq α) k

/-- The Cantor-to-Baire embedding `cantorToSeq` is injective. -/
lemma injective_cantorToSeq :
    Function.Injective cantorToSeq :=
  Function.LeftInverse.injective seqToCantor_cantorToSeq

/-- Injectivity equivalence for the Cantor-to-Baire embedding `cantorToSeq`. -/
@[simp, grind =]
lemma cantorToSeq_inj {α β : ℕ → Bool} :
    cantorToSeq α = cantorToSeq β ↔ α = β :=
  injective_cantorToSeq.eq_iff

/-- The Baire-to-Cantor projection `seqToCantor` is surjective. -/
lemma surjective_seqToCantor :
    Function.Surjective seqToCantor :=
  Function.LeftInverse.surjective seqToCantor_cantorToSeq

/-- For any functional $E : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ satisfying
`IsKleeneExists2` and any $\alpha : \mathbb{N} \to \mathrm{Bool}$,
$E(\mathrm{cantorToSeq}(\alpha)) = 0$ if and only if $\exists n \in \mathbb{N},\;
\alpha(n) = \mathrm{true}$. -/
lemma IsKleeneExists2.apply_cantorToSeq_eq_zero_iff {E : (ℕ → ℕ) → ℕ}
    (hE : IsKleeneExists2 E) (α : ℕ → Bool) :
    E (cantorToSeq α) = 0 ↔ ∃ n : ℕ, α n = true := by
  rw [hE.apply_eq_zero_iff]
  simp [cantorToSeq_apply]

private lemma binaryCantorToReal_term_eq_ofDigitsTerm (α : ℕ → Bool) (n : ℕ) :
    (if α n then (1 : ℝ) else 0) / (2 : ℝ) ^ (n + 1) =
      Real.ofDigitsTerm (b := 2) (fun n ↦ if α n then (1 : Fin 2) else 0) n := by
  cases h : α n <;> simp [Real.ofDigitsTerm, h, div_eq_mul_inv]

/-- Summability of the binary series for `MeasureTheory.binaryCantorToReal` at $\alpha$. -/
lemma summable_binaryCantorToReal_term (α : ℕ → Bool) :
    Summable (fun n : ℕ ↦ (if α n then (1 : ℝ) else 0) / (2 : ℝ) ^ (n + 1)) := by
  simpa only [binaryCantorToReal_term_eq_ofDigitsTerm] using
    Real.summable_ofDigitsTerm (b := 2) (digits := fun n ↦ if α n then (1 : Fin 2) else 0)

/-- Series expansion of `MeasureTheory.binaryCantorToReal` at $\alpha$ as
$\sum_{n=0}^{\infty} \frac{\mathbf{1}_{\alpha(n) = \mathrm{true}}}{2^{n+1}}$. -/
lemma binaryCantorToReal_eq_tsum (α : ℕ → Bool) :
    MeasureTheory.binaryCantorToReal α =
      ∑' n : ℕ, (if α n then (1 : ℝ) else 0) / (2 : ℝ) ^ (n + 1) := by
  rw [MeasureTheory.binaryCantorToReal_apply, Real.ofDigits]
  exact tsum_congr fun n ↦ (binaryCantorToReal_term_eq_ofDigitsTerm α n).symm

private lemma realToCantor_digits_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (fun n ↦ if MeasureTheory.realToCantor t n then (1 : Fin 2) else 0) = Real.digits t 2 := by
  ext n
  rw [MeasureTheory.realToCantor_of_mem_Ico ht0 ht1 n, Real.digits, Fin.val_ofNat, mul_comm t]
  rcases Nat.mod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ with hmod | hmod <;> simp [hmod]

/-- Partial-sum identity for the binary expansion given by `MeasureTheory.realToCantor` at
$t \in [0, 1)$. -/
lemma sum_binaryCantorToReal_realToCantor {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ k : ℕ,
      (∑ n ∈ Finset.range k,
        (if MeasureTheory.realToCantor t n then (1 : ℝ) else 0) / (2 : ℝ) ^ (n + 1)) =
      (⌊(2 : ℝ) ^ k * t⌋₊ : ℝ) / (2 : ℝ) ^ k := fun k ↦ by
  have h := Real.ofDigits_digits_sum_eq (b := 2) ⟨ht0, ht1⟩ k
  push_cast at h
  simp_rw [binaryCantorToReal_term_eq_ofDigitsTerm, realToCantor_digits_eq ht0 ht1]
  rw [eq_div_iff (by positivity), mul_comm]
  exact h

/-- On the unit interval $[0, 1]$, `MeasureTheory.binaryCantorToReal` is a left inverse of
`MeasureTheory.realToCantor`. -/
lemma leftInvOn_binaryCantorToReal_realToCantor :
    Set.LeftInvOn MeasureTheory.binaryCantorToReal MeasureTheory.realToCantor (Set.Icc (0 : ℝ) 1) :=
  fun _ ht ↦ MeasureTheory.binaryCantorToReal_realToCantor ht

/-- The binary evaluation map `MeasureTheory.binaryCantorToReal` is surjective onto $[0, 1]$. -/
lemma surjOn_binaryCantorToReal_Icc :
    Set.SurjOn MeasureTheory.binaryCantorToReal Set.univ (Set.Icc (0 : ℝ) 1) :=
  fun t ht ↦
    ⟨MeasureTheory.realToCantor t, Set.mem_univ _, leftInvOn_binaryCantorToReal_realToCantor ht⟩

/-- The range of `MeasureTheory.binaryCantorToReal` is the closed unit interval $[0, 1]$. -/
@[simp, grind =]
theorem range_binaryCantorToReal :
    Set.range MeasureTheory.binaryCantorToReal = Set.Icc (0 : ℝ) 1 :=
  Set.Subset.antisymm (Set.range_subset_iff.2 MeasureTheory.binaryCantorToReal_mem_Icc)
    (fun _ ht ↦ let ⟨α, _, hα⟩ := surjOn_binaryCantorToReal_Icc ht; ⟨α, hα⟩)

/-- Every real number $t \in [0, 1]$ equals `MeasureTheory.binaryCantorToReal` applied to
`seqToCantor` of $f$ for some sequence $f : \mathbb{N} \to \mathbb{N}$. -/
theorem exists_binaryCantorToReal_seqToCantor_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ f : ℕ → ℕ, MeasureTheory.binaryCantorToReal (seqToCantor f) = t :=
  ⟨cantorToSeq (MeasureTheory.realToCantor t), by
    rw [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor ht]⟩

end BaireCantorRetractionAndBinaryEvaluation

section RationalDensityAndSeparation

/-- For any real number $t \in [0, 1]$ and $\varepsilon > 0$, there exists a rational number
$q \in \mathbb{Q}$ with $(q : \mathbb{R}) \in [0, 1]$ and $|(q : \mathbb{R}) - t| <
\varepsilon$. -/
lemma exists_rat_mem_Icc_zero_one_abs_sub_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ |(q : ℝ) - t| < ε := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨1, by norm_num, ?_⟩
    simpa using hε
  · have hlt : t < min 1 (t + ε) := lt_min ht1 (by linarith)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans ht.1 hq_gt.le
    have hq1 : (q : ℝ) ≤ 1 := (lt_min_iff.mp hq_lt).1.le
    have hq_eps : (q : ℝ) < t + ε := (lt_min_iff.mp hq_lt).2
    refine ⟨q, ⟨hq0, hq1⟩, ?_⟩
    rw [abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩

/-- Two continuous functions $g_1, g_2 : \mathbb{R} \to \alpha$ into a Hausdorff space $\alpha$
that agree on all rational numbers are equal everywhere. -/
lemma Continuous.eq_of_forall_rat_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    {g₁ g₂ : ℝ → α} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ q : ℚ, g₁ q = g₂ q) :
    g₁ = g₂ :=
  DenseRange.equalizer Rat.denseRange_cast hg₁ hg₂ (funext h)

end RationalDensityAndSeparation
