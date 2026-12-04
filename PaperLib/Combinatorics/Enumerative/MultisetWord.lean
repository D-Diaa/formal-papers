module

public import Mathlib.Data.Fintype.List
public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Multiset Words, Palindromes, and Reversal Equivalence Classes

This module develops the combinatorics of words induced by a finite multiset `m : Multiset α`
over an arbitrary carrier with decidable equality `[DecidableEq α]` (without `[Fintype α]`):

1. **Multiset words (`PaperLib.Multiset.words`)**: the finite set of lists `w : List α` whose
   underlying multiset `(w : Multiset α)` equals `m`, together with its exact cardinality formula
   `(words m).card = m.countPerms` and multinomial evaluation
   `(words m).card = Nat.multinomial s k = (∑ i ∈ s, k i)! / ∏ i ∈ s, (k i)!` when
   `m = ∑ i ∈ s, k i • {a i}` for an injective family `a : s → α`.
2. **Multiset palindromes (`PaperLib.Multiset.palindromes`, `PaperLib.Multiset.half`,
   `PaperLib.Multiset.oddCount`)**: the palindromic words in `words m`, vanishing whenever at least
   two elements occur with odd multiplicity (`2 ≤ oddCount m → (palindromes m).card = 0`),
   equinumerous with `words (half m)` (`(half m).countPerms`) whenever `oddCount m ≤ 1`, and
   satisfying the explicit three-branch piecewise multinomial formula for
   `m = ∑ i ∈ s, k i • {a i}`.
3. **Reversal equivalence classes (`PaperLib.Multiset.reversalSetoid`)**: the equivalence relation
   on `words m` identifying each word with itself and its reversal, proving exact parity
   `2 ∣ (words m).card + (palindromes m).card` and the quotient cardinality formula
   `Nat.card (Quotient (reversalSetoid m)) = ((words m).card + (palindromes m).card) / 2`.
4. **Concrete examples**: exact evaluations on the natural-number multisets `{2, 2, 2, 3, 7}`,
   `{2, 2, 2, 3, 3, 5}`, `{2, 2, 3}`, and `{2, 2, 3, 3}`.

All results in this module are proved `sorry`-free under standard Lean axioms.

## Main declarations

- `PaperLib.Multiset.words`, `PaperLib.Multiset.words_def`, `PaperLib.Multiset.mem_words`,
  `PaperLib.Multiset.card_words`, `PaperLib.Multiset.card_words_eq_factorial_div`,
  `PaperLib.Multiset.card_words_sum_nsmul`,
  `PaperLib.Multiset.card_words_sum_nsmul_eq_factorial_div`: multiset word finset and cardinality
  formulas.
- `PaperLib.Multiset.palindromes`, `PaperLib.Multiset.palindromes_def`,
  `PaperLib.Multiset.mem_palindromes`, `PaperLib.Multiset.mem_palindromes_iff_reverse_eq`,
  `PaperLib.Multiset.half`, `PaperLib.Multiset.oddCount`,
  `PaperLib.Multiset.card_palindromes_eq_zero_of_two_le_oddCount`,
  `PaperLib.Multiset.card_palindromes_of_oddCount_le_one`,
  `PaperLib.Multiset.card_palindromes_sum_nsmul`,
  `PaperLib.Multiset.card_palindromes_sum_nsmul_of_forall_even`,
  `PaperLib.Multiset.card_palindromes_sum_nsmul_of_unique_odd`,
  `PaperLib.Multiset.card_palindromes_sum_nsmul_of_two_le_odd`: palindrome subset, half-multiset,
  odd-multiplicity count, and palindrome counting formulas.
- `PaperLib.Multiset.reversalSetoid`, `PaperLib.Multiset.reversalSetoid_iff`,
  `PaperLib.Multiset.two_mul_card_reversalQuotient`,
  `PaperLib.Multiset.two_dvd_card_words_add_card_palindromes`,
  `PaperLib.Multiset.card_reversalQuotient_eq`: reversal equivalence setoid and quotient
  cardinality.

## References

- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002),
  DOI: `10.1017/cbo9781107326019`.
- M. Lothaire, *Applied Combinatorics on Words*, Cambridge University Press (2005),
  DOI: `10.1017/cbo9781107341005`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2011),
  DOI: `10.1017/cbo9781139058520`.
- L. Comtet, *Advanced Combinatorics*, Springer (1974),
  DOI: `10.1007/978-94-010-2196-8`.
- M. Bóna, *Combinatorics of Permutations*, 3rd ed., Chapman and Hall/CRC (2022),
  DOI: `10.1201/9780429274107`.
-/

public section

open scoped Nat

namespace PaperLib.Multiset

open _root_.Multiset

section Words

variable {α : Type*} [DecidableEq α]

/-- The finite set of all finite words (`List α`) whose underlying multiset equals `m`. -/
@[expose]
def words (m : Multiset α) : Finset (List α) :=
  m.lists.toFinset

/-- Definitional unfolding identity for `PaperLib.Multiset.words`. -/
theorem words_def (m : Multiset α) : words m = m.lists.toFinset :=
  rfl

/-- Membership characterization for `PaperLib.Multiset.words`: `w ∈ words m` iff
`(w : Multiset α) = m`. -/
@[simp, grind =]
theorem mem_words {m : Multiset α} {w : List α} : w ∈ words m ↔ (w : Multiset α) = m := by
  simp [words, mem_lists_iff, eq_comm]

/-- The unique word realizing the empty multiset is the empty list `[]`. -/
@[simp, grind =]
theorem words_zero : words (0 : Multiset α) = {[]} := by
  ext w
  simp [_root_.Multiset.coe_eq_zero]

/-- Every word realizing `m` has length equal to `m.card`. -/
theorem length_eq_card_of_mem_words {m : Multiset α} {w : List α} (hw : w ∈ words m) :
    w.length = m.card := by
  rw [← coe_card, (mem_words.mp hw)]

/-- Every word realizing `m` counts each element `a` exactly `m.count a` times. -/
theorem count_eq_of_mem_words {m : Multiset α} {w : List α} (hw : w ∈ words m) (a : α) :
    w.count a = m.count a := by
  rw [← coe_count, mem_words.mp hw]

/-- List reversal preserves membership in `words m`. -/
theorem mem_words_reverse {m : Multiset α} {w : List α} :
    w.reverse ∈ words m ↔ w ∈ words m := by
  simp [mem_words, coe_reverse]

private theorem words_eq_biUnion_erase {m : Multiset α} (hm : m ≠ 0) :
    words m = m.toFinset.biUnion fun a ↦ (words (m.erase a)).image (a :: ·) := by
  ext w
  simp only [mem_words, Finset.mem_biUnion, mem_toFinset, Finset.mem_image]
  constructor
  · intro hw
    rcases w with _ | ⟨a, w'⟩
    · exact absurd hw.symm (by simpa using hm)
    · have ha : a ∈ m := hw ▸ mem_coe.mpr List.mem_cons_self
      refine ⟨a, ha, w', ?_, rfl⟩
      have hcons : (w' : Multiset α) = ((a :: w' : List α) : Multiset α).erase a :=
        (erase_cons_head a _).symm
      rw [hcons, hw]
  · rintro ⟨a, ha, w', hw', rfl⟩
    change a ::ₘ (w' : Multiset α) = m
    rw [hw', cons_erase ha]

private theorem countPerms_eq_multinomial_of_subset (m : Multiset α) {s : Finset α}
    (hs : m.toFinset ⊆ s) : m.countPerms = Nat.multinomial s m.count := by
  have hsupp : m.toFinsupp.support ⊆ s := by
    intro x hx
    rw [Finsupp.mem_support_iff, toFinsupp_apply] at hx
    exact hs (mem_toFinset.mpr (count_pos.mp (Nat.pos_of_ne_zero hx)))
  rw [countPerms, ← Finsupp.multinomial_of_support_subset hsupp]
  exact Nat.multinomial_congr fun x _ ↦ (toFinsupp_apply m x).symm

/-- Factorial clearing identity for `Multiset.countPerms`:
`(∏ x ∈ m.toFinset, (m.count x)!) * m.countPerms = m.card !`. -/
theorem prod_factorial_mul_countPerms (m : Multiset α) :
    (∏ x ∈ m.toFinset, (m.count x)!) * m.countPerms = m.card ! := by
  rw [countPerms_eq_multinomial_of_subset m Finset.Subset.rfl]
  simpa [toFinset_sum_count_eq] using Nat.multinomial_spec m.toFinset m.count

/-- Explicit factorial quotient formula for `Multiset.countPerms`. -/
theorem countPerms_eq_factorial_div (m : Multiset α) :
    m.countPerms = m.card ! / ∏ x ∈ m.toFinset, (m.count x)! := by
  have hpos : 0 < ∏ x ∈ m.toFinset, (m.count x)! :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  rw [← prod_factorial_mul_countPerms m, Nat.mul_div_cancel_left _ hpos]

private theorem prod_factorial_eq_count_mul_erase {m : Multiset α} {a : α} (ha : a ∈ m) :
    ∏ x ∈ m.toFinset, (m.count x)! = m.count a * ∏ x ∈ m.toFinset, ((m.erase a).count x)! := by
  have ha_mem : a ∈ m.toFinset := mem_toFinset.mpr ha
  rw [← Finset.mul_prod_erase m.toFinset (fun x ↦ (m.count x)!) ha_mem,
    ← Finset.mul_prod_erase m.toFinset (fun x ↦ ((m.erase a).count x)!) ha_mem]
  have hcount_a : m.count a = (m.erase a).count a + 1 := by
    rw [count_erase_self, Nat.sub_add_cancel (count_pos.mpr ha)]
  have hfac_a : (m.count a)! = m.count a * ((m.erase a).count a)! := by
    conv_lhs => rw [hcount_a, Nat.factorial_succ, ← hcount_a]
  have hrest :
      ∏ x ∈ m.toFinset.erase a, (m.count x)! = ∏ x ∈ m.toFinset.erase a, ((m.erase a).count x)! :=
    Finset.prod_congr rfl fun x hx ↦ by
      rw [count_erase_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hfac_a, hrest, mul_assoc]

/-- The number of words realizing `m` equals `m.countPerms`. -/
theorem card_words (m : Multiset α) : (words m).card = m.countPerms := by
  induction hn : m.card using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hcard_pos : 0 < m.card := card_pos.mpr hm
      have hcard_eq : (words m).card = ∑ a ∈ m.toFinset, (words (m.erase a)).card := by
        rw [words_eq_biUnion_erase hm, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)
        · intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          rintro w hw1 hw2
          simp only [Finset.mem_image] at hw1 hw2
          rcases hw1 with ⟨u, _, rfl⟩
          rcases hw2 with ⟨v, _, hv⟩
          exact hab ((List.cons.inj hv).1.symm)
      have hsub : ∀ a ∈ m.toFinset, (words (m.erase a)).card = (m.erase a).countPerms := by
        intro a ha
        have hlt : (m.erase a).card < n := by
          rw [card_erase_of_mem (mem_toFinset.mp ha), ← hn]
          exact Nat.sub_lt hcard_pos Nat.one_pos
        exact ih _ hlt (m.erase a) rfl
      have hprod_pos : 0 < ∏ x ∈ m.toFinset, (m.count x)! :=
        Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_left hprod_pos
      rw [prod_factorial_mul_countPerms m, hcard_eq, Finset.mul_sum]
      have hterm :
          ∑ a ∈ m.toFinset, (∏ x ∈ m.toFinset, (m.count x)!) * (words (m.erase a)).card =
            ∑ a ∈ m.toFinset, m.count a * (m.card - 1)! := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_m : a ∈ m := mem_toFinset.mp ha
        rw [hsub a ha, prod_factorial_eq_count_mul_erase ha_m, mul_assoc]
        have hsub_to : (m.erase a).toFinset ⊆ m.toFinset := by
          intro x hx
          exact mem_toFinset.mpr (mem_of_le (erase_le a m) (mem_toFinset.mp hx))
        have h_erase_mul :
            (∏ x ∈ m.toFinset, ((m.erase a).count x)!) * (m.erase a).countPerms =
              (m.erase a).card ! := by
          rw [countPerms_eq_multinomial_of_subset _ hsub_to]
          have hsum_er : ∑ x ∈ m.toFinset, (m.erase a).count x = (m.erase a).card :=
            sum_count_eq_card fun x hx ↦ hsub_to (mem_toFinset.mpr hx)
          simpa [hsum_er] using Nat.multinomial_spec m.toFinset (m.erase a).count
        rw [h_erase_mul, card_erase_of_mem ha_m, Nat.pred_eq_sub_one]
      rw [hterm, ← Finset.sum_mul, toFinset_sum_count_eq, Nat.mul_factorial_pred hcard_pos.ne']

/-- Explicit factorial quotient formula for `(words m).card`. -/
theorem card_words_eq_factorial_div (m : Multiset α) :
    (words m).card = m.card ! / ∏ x ∈ m.toFinset, (m.count x)! := by
  rw [card_words, countPerms_eq_factorial_div]

private theorem count_sum_nsmul_of_mem {ι : Type*} {s : Finset ι} (k : ι → ℕ) {a : ι → α}
    (ha : Set.InjOn a s) {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, k j • ({a j} : Multiset α)).count (a i) = k i := by
  rw [count_sum', Finset.sum_eq_single i]
  · simp [count_nsmul]
  · intro j hj hji
    have hne : a j ≠ a i := fun heq ↦ hji (ha hj hi heq)
    simp [hne.symm]
  · intro hi'
    exact absurd hi hi'

private theorem count_sum_nsmul_of_notMem {ι : Type*} {s : Finset ι} (k : ι → ℕ) {a : ι → α}
    {x : α} (hx : ∀ i ∈ s, a i ≠ x) :
    (∑ j ∈ s, k j • ({a j} : Multiset α)).count x = 0 := by
  rw [count_sum']
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp [(hx i hi).symm]

omit [DecidableEq α] in
private theorem card_sum_nsmul {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α) :
    (∑ i ∈ s, k i • ({a i} : Multiset α)).card = ∑ i ∈ s, k i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [Finset.sum_cons, ih]

/-- For a multiset `m = ∑ i ∈ s, k i • {a i}` with `a` injective on `s`, the number of words
realizing `m` equals `Nat.multinomial s k`. -/
theorem card_words_sum_nsmul {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α)
    (ha : Set.InjOn a s) {m : Multiset α} (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α)) :
    (words m).card = Nat.multinomial s k := by
  rw [card_words]
  have hsub : m.toFinset ⊆ s.image a := by
    intro x hx
    by_contra hnx
    simp only [Finset.mem_image, not_exists, not_and] at hnx
    have h0 : m.count x = 0 := by
      rw [hm]
      exact count_sum_nsmul_of_notMem k hnx
    exact (count_pos.mpr (mem_toFinset.mp hx)).ne' h0
  rw [countPerms_eq_multinomial_of_subset m hsub]
  simp only [Nat.multinomial]
  have hsum : ∑ x ∈ s.image a, m.count x = ∑ i ∈ s, k i := by
    rw [Finset.sum_image ha]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hm, count_sum_nsmul_of_mem k ha hi]
  have hprod : ∏ x ∈ s.image a, (m.count x)! = ∏ i ∈ s, (k i)! := by
    rw [Finset.prod_image ha]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hm, count_sum_nsmul_of_mem k ha hi]
  rw [hsum, hprod]

/-- Explicit factorial quotient formula for `(words m).card` when `m = ∑ i ∈ s, k i • {a i}` with
`a` injective on `s`. -/
theorem card_words_sum_nsmul_eq_factorial_div {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α)
    (ha : Set.InjOn a s) {m : Multiset α} (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α)) :
    (words m).card = (∑ i ∈ s, k i)! / ∏ i ∈ s, (k i)! :=
  card_words_sum_nsmul s k a ha hm

end Words

section Palindromes

variable {α : Type*} [DecidableEq α]

/-- The finite set of palindromic words realizing a multiset `m`. -/
@[expose]
def palindromes (m : Multiset α) : Finset (List α) :=
  (words m).filter List.Palindrome

/-- Definitional unfolding identity for `PaperLib.Multiset.palindromes`. -/
theorem palindromes_def (m : Multiset α) : palindromes m = (words m).filter List.Palindrome :=
  rfl

/-- Membership characterization for `PaperLib.Multiset.palindromes`. -/
@[simp, grind =]
theorem mem_palindromes {m : Multiset α} {w : List α} :
    w ∈ palindromes m ↔ (w : Multiset α) = m ∧ w.Palindrome := by
  simp [palindromes]

/-- Membership in `palindromes m` characterized by `(w : Multiset α) = m` and `w.reverse = w`. -/
theorem mem_palindromes_iff_reverse_eq {m : Multiset α} {w : List α} :
    w ∈ palindromes m ↔ (w : Multiset α) = m ∧ w.reverse = w := by
  simp [List.Palindrome.iff_reverse_eq]

/-- Every palindrome realizing `m` lies in `words m`. -/
theorem palindromes_subset_words (m : Multiset α) : palindromes m ⊆ words m :=
  Finset.filter_subset _ _

/-- The number of palindromic words of `m` is at most the total number of words of `m`. -/
theorem card_palindromes_le_card_words (m : Multiset α) :
    (palindromes m).card ≤ (words m).card :=
  Finset.card_le_card (palindromes_subset_words m)

/-- The unique palindrome realizing the empty multiset is `[]`. -/
@[simp, grind =]
theorem palindromes_zero : palindromes (0 : Multiset α) = {[]} := by
  ext w
  simp only [mem_palindromes, _root_.Multiset.coe_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ List.Palindrome.nil⟩⟩

/-- The half-multiset `half m` whose multiplicity at `x` is `m.count x / 2`. -/
@[expose]
def half (m : Multiset α) : Multiset α :=
  m.toFinset.sum fun x ↦ (m.count x / 2) • ({x} : Multiset α)

/-- Definitional unfolding identity for `PaperLib.Multiset.half`. -/
theorem half_def (m : Multiset α) :
    half m = m.toFinset.sum fun x ↦ (m.count x / 2) • ({x} : Multiset α) :=
  rfl

/-- Multiplicity of `x` in `half m` is `m.count x / 2`. -/
@[simp, grind =]
theorem count_half (m : Multiset α) (x : α) : (half m).count x = m.count x / 2 := by
  rw [half, count_sum']
  by_cases hx : x ∈ m.toFinset
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [hyx.symm]
    · intro hnx
      exact absurd hx hnx
  · have hx0 : m.count x = 0 := count_eq_zero.mpr (by simpa [mem_toFinset] using hx)
    rw [hx0, Nat.zero_div]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
    simp [hyx.symm]

/-- The half-multiset of `0` is `0`. -/
@[simp, grind =]
theorem half_zero : half (0 : Multiset α) = 0 := by
  ext x
  simp

/-- The finite set of elements occurring with odd multiplicity in `m`. -/
private def oddSupport (m : Multiset α) : Finset α :=
  m.toFinset.filter fun x ↦ Odd (m.count x)

/-- An element `x` belongs to `oddSupport m` if and only if `Odd (m.count x)`. -/
private lemma mem_oddSupport {m : Multiset α} {x : α} : x ∈ oddSupport m ↔ Odd (m.count x) := by
  simp only [oddSupport, Finset.mem_filter, mem_toFinset, and_iff_right_iff_imp]
  intro hodd
  exact count_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd)

/-- The number of distinct elements occurring with odd multiplicity in `m`. -/
@[expose]
def oddCount (m : Multiset α) : ℕ :=
  (m.toFinset.filter fun x ↦ Odd (m.count x)).card

/-- Definitional unfolding identity for `PaperLib.Multiset.oddCount`. -/
theorem oddCount_def (m : Multiset α) :
    oddCount m = (m.toFinset.filter fun x ↦ Odd (m.count x)).card :=
  rfl

/-- The empty multiset has zero odd-multiplicity elements. -/
@[simp, grind =]
theorem oddCount_zero : oddCount (0 : Multiset α) = 0 := by
  simp [oddCount]

/-- `oddCount m = 0` if and only if every element occurs with even multiplicity in `m`. -/
theorem oddCount_eq_zero_iff {m : Multiset α} : oddCount m = 0 ↔ ∀ x, Even (m.count x) := by
  change (oddSupport m).card = 0 ↔ _
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [mem_oddSupport, Nat.not_odd_iff_even]

/-- `oddCount m = 1` if and only if there is a unique element with odd multiplicity in `m`. -/
theorem oddCount_eq_one_iff {m : Multiset α} : oddCount m = 1 ↔ ∃! x, Odd (m.count x) := by
  change (oddSupport m).card = 1 ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, mem_oddSupport.mp (hr ▸ Finset.mem_singleton_self r), fun y hy ↦ ?_⟩
    exact Finset.mem_singleton.mp (hr ▸ mem_oddSupport.mpr hy)
  · rintro ⟨r, hr, huniq⟩
    refine ⟨r, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_oddSupport.mpr hr, fun y hy ↦ ?_⟩⟩
    exact huniq y (mem_oddSupport.mp hy)

/-- `oddCount m ≤ 1` if and only if at most one element has odd multiplicity in `m`. -/
theorem oddCount_le_one_iff {m : Multiset α} :
    oddCount m ≤ 1 ↔ ∀ x y, Odd (m.count x) → Odd (m.count y) → x = y := by
  change (oddSupport m).card ≤ 1 ↔ _
  rw [Finset.card_le_one]
  simp only [mem_oddSupport]
  exact ⟨fun h x y hx hy ↦ h x hx y hy, fun h x hx y hy ↦ h x y hx hy⟩

/-- `2 ≤ oddCount m` if and only if there exist two distinct elements with odd multiplicity. -/
theorem two_le_oddCount_iff {m : Multiset α} :
    2 ≤ oddCount m ↔ ∃ x y, x ≠ y ∧ Odd (m.count x) ∧ Odd (m.count y) := by
  change 2 ≤ (oddSupport m).card ↔ _
  rw [show (2 : ℕ) ≤ (oddSupport m).card ↔ 1 < (oddSupport m).card by omega,
    Finset.one_lt_card_iff]
  simp only [mem_oddSupport]
  constructor
  · rintro ⟨x, y, hx, hy, hne⟩
    exact ⟨x, y, hne, hx, hy⟩
  · rintro ⟨x, y, hne, hx, hy⟩
    exact ⟨x, y, hx, hy, hne⟩

/-- When `oddCount m ≤ 1`, the cardinality of `half m` equals `m.card / 2`. -/
theorem card_half_of_oddCount_le_one {m : Multiset α} (h : oddCount m ≤ 1) :
    (half m).card = m.card / 2 := by
  have hsub : (half m).toFinset ⊆ m.toFinset := by
    intro x hx
    rw [mem_toFinset] at hx ⊢
    exact count_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      have hcnt := count_pos.mpr hx
      rw [count_half, h0] at hcnt
      omega)
  have hhalf_card : (half m).card = ∑ x ∈ m.toFinset, m.count x / 2 := by
    rw [← sum_count_eq_card fun x hx ↦ hsub (mem_toFinset.mpr hx)]
    exact Finset.sum_congr rfl fun x _ ↦ count_half m x
  have hcard_eq : m.card = ∑ x ∈ m.toFinset, m.count x := (toFinset_sum_count_eq m).symm
  rw [hhalf_card, hcard_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have hev := oddCount_eq_zero_iff.mp h0
    have hmul : ∑ x ∈ m.toFinset, m.count x = 2 * ∑ x ∈ m.toFinset, m.count x / 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      obtain ⟨k, hk⟩ := hev x
      omega
    omega
  · obtain ⟨r, hr, huniq⟩ := oddCount_eq_one_iff.mp h1
    have hr_mem : r ∈ m.toFinset :=
      mem_toFinset.mpr (count_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr))
    have hmul : ∑ x ∈ m.toFinset, m.count x = 2 * (∑ x ∈ m.toFinset, m.count x / 2) + 1 := by
      rw [← Finset.add_sum_erase m.toFinset _ hr_mem,
        ← Finset.add_sum_erase m.toFinset (fun x ↦ m.count x / 2) hr_mem]
      have hrest :
          ∑ x ∈ m.toFinset.erase r, m.count x =
            2 * ∑ x ∈ m.toFinset.erase r, m.count x / 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ r := Finset.ne_of_mem_erase hx
        have hev : Even (m.count x) := Nat.not_odd_iff_even.mp fun hodd ↦ hne (huniq x hodd)
        obtain ⟨k, hk⟩ := hev
        omega
      obtain ⟨k, hk⟩ := hr
      omega
    omega

omit [DecidableEq α] in
private theorem palindrome_half_decomp {w : List α} (hw : w.Palindrome) :
    (w = w.take (w.length / 2) ++ (w.take (w.length / 2)).reverse) ∨
      (∃ r, w = w.take (w.length / 2) ++ r :: (w.take (w.length / 2)).reverse) := by
  induction hw with
  | nil => left; simp
  | singleton r => right; exact ⟨r, by simp⟩
  | @cons_concat x l _ ih =>
    have hlen : (x :: (l ++ [x])).length / 2 = l.length / 2 + 1 := by simp; omega
    have htake : (x :: (l ++ [x])).take ((x :: (l ++ [x])).length / 2) =
        x :: l.take (l.length / 2) := by
      rw [hlen, List.take_succ_cons, List.take_append_of_le_length (Nat.div_le_self _ _)]
    rw [htake]
    rcases ih with heq | ⟨r, heq⟩
    · left
      conv_lhs => rw [heq]
      simp [List.append_assoc]
    · right
      refine ⟨r, ?_⟩
      conv_lhs => rw [heq]
      simp [List.append_assoc]

private theorem count_append_reverse (u : List α) (x : α) :
    ((u ++ u.reverse : List α) : Multiset α).count x = 2 * (u : Multiset α).count x := by
  rw [coe_count, List.count_append, List.count_reverse, coe_count, two_mul]

private theorem count_append_cons_reverse (u : List α) (r x : α) :
    ((u ++ r :: u.reverse : List α) : Multiset α).count x =
      2 * (u : Multiset α).count x + if r = x then 1 else 0 := by
  rw [coe_count, List.count_append, List.count_cons, List.count_reverse, coe_count]
  simp only [beq_iff_eq]
  omega

/-- If `m` admits at least one palindrome word, then at most one element has odd multiplicity. -/
theorem oddCount_le_one_of_mem_palindromes {m : Multiset α} {w : List α} (hw : w ∈ palindromes m) :
    oddCount m ≤ 1 := by
  rw [mem_palindromes] at hw
  rw [oddCount_le_one_iff]
  intro x y hx hy
  have hcnt : ∀ z, m.count z = (w : Multiset α).count z := fun z ↦ by rw [hw.1]
  rcases palindrome_half_decomp hw.2 with heq | ⟨r, heq⟩
  · have hx' : m.count x = 2 * ((w.take (w.length / 2) : List α) : Multiset α).count x := by
      rw [hcnt x]
      conv_lhs => rw [heq]
      rw [count_append_reverse]
    exact absurd hx (Nat.not_odd_iff_even.mpr (by rw [hx']; exact even_two_mul _))
  · have hcx :
        m.count x = 2 * ((w.take (w.length / 2) : List α) : Multiset α).count x +
          if r = x then 1 else 0 := by
      rw [hcnt x]
      conv_lhs => rw [heq]
      rw [count_append_cons_reverse]
    have hcy :
        m.count y = 2 * ((w.take (w.length / 2) : List α) : Multiset α).count y +
          if r = y then 1 else 0 := by
      rw [hcnt y]
      conv_lhs => rw [heq]
      rw [count_append_cons_reverse]
    by_cases hrx : r = x <;> by_cases hry : r = y
    · exact hrx.symm.trans hry
    · have hye : Even (m.count y) := by rw [hcy]; simp [hry]
      exact absurd hy (Nat.not_odd_iff_even.mpr hye)
    · have hxe : Even (m.count x) := by rw [hcx]; simp [hrx]
      exact absurd hx (Nat.not_odd_iff_even.mpr hxe)
    · have hxe : Even (m.count x) := by rw [hcx]; simp [hrx]
      exact absurd hx (Nat.not_odd_iff_even.mpr hxe)

/-- If at least two distinct elements occur with odd multiplicity in `m`,
`palindromes m = ∅`. -/
theorem palindromes_eq_empty_of_two_le_oddCount {m : Multiset α} (h : 2 ≤ oddCount m) :
    palindromes m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have h1 := oddCount_le_one_of_mem_palindromes hw
  omega

/-- If at least two distinct elements occur with odd multiplicity in `m`,
`(palindromes m).card = 0`. -/
theorem card_palindromes_eq_zero_of_two_le_oddCount {m : Multiset α} (h : 2 ≤ oddCount m) :
    (palindromes m).card = 0 := by
  rw [palindromes_eq_empty_of_two_le_oddCount h, Finset.card_empty]

/-- When all multiplicities in `m` are even, `u ↦ u ++ u.reverse` gives an equivalence
`words (half m) ≃ palindromes m`. -/
@[expose]
def palindromesEquivOfEven {m : Multiset α} (heven : ∀ x, Even (m.count x)) :
    words (half m) ≃ palindromes m where
  toFun u := ⟨u.1 ++ u.1.reverse, by
    rw [mem_palindromes]
    refine ⟨?_, List.Palindrome.append_reverse u.1⟩
    ext x
    have hu : (u.1 : Multiset α) = half m := mem_words.mp u.2
    rw [count_append_reverse, hu, count_half]
    obtain ⟨k, hk⟩ := heven x
    omega⟩
  invFun w := ⟨w.1.take (w.1.length / 2), by
    have hw := mem_palindromes.mp w.2
    have hcnt : ∀ z, m.count z = (w.1 : Multiset α).count z := fun z ↦ by rw [hw.1]
    rw [mem_words]
    rcases palindrome_half_decomp hw.2 with heq | ⟨r, heq⟩
    · ext x
      have hx : m.count x = 2 * ((w.1.take (w.1.length / 2) : List α) : Multiset α).count x := by
        rw [hcnt x, congrArg (fun l : List α ↦ (l : Multiset α).count x) heq, count_append_reverse]
      rw [count_half, hx]
      omega
    · have hr : Odd (m.count r) := by
        rw [hcnt r, congrArg (fun l : List α ↦ (l : Multiset α).count r) heq,
          count_append_cons_reverse]
        simp
      exact absurd (heven r) (Nat.not_even_iff_odd.mpr hr)⟩
  left_inv u := by
    ext1
    dsimp
    have hlen : (u.1 ++ u.1.reverse).length / 2 = u.1.length := by simp; omega
    rw [hlen, List.take_left]
  right_inv w := by
    ext1
    dsimp
    have hw := mem_palindromes.mp w.2
    have hcnt : ∀ z, m.count z = (w.1 : Multiset α).count z := fun z ↦ by rw [hw.1]
    rcases palindrome_half_decomp hw.2 with heq | ⟨r, heq⟩
    · exact heq.symm
    · have hr : Odd (m.count r) := by
        rw [hcnt r, congrArg (fun l : List α ↦ (l : Multiset α).count r) heq,
          count_append_cons_reverse]
        simp
      exact absurd (heven r) (Nat.not_even_iff_odd.mpr hr)

/-- Forward evaluation of `PaperLib.Multiset.palindromesEquivOfEven`. -/
@[simp]
theorem palindromesEquivOfEven_apply {m : Multiset α} (heven : ∀ x, Even (m.count x))
    (u : words (half m)) : (palindromesEquivOfEven heven u).1 = u.1 ++ u.1.reverse :=
  rfl

/-- Inverse evaluation of `PaperLib.Multiset.palindromesEquivOfEven`. -/
@[simp]
theorem palindromesEquivOfEven_symm_apply {m : Multiset α} (heven : ∀ x, Even (m.count x))
    (w : palindromes m) :
    ((palindromesEquivOfEven heven).symm w).1 = w.1.take (w.1.length / 2) :=
  rfl

/-- When `r` is the unique element with odd multiplicity in `m`, `u ↦ u ++ r :: u.reverse` gives an
equivalence `words (half m) ≃ palindromes m`. -/
@[expose]
def palindromesEquivOfUniqueOdd {m : Multiset α} {r : α} (hr : Odd (m.count r))
    (hother : ∀ x, x ≠ r → Even (m.count x)) : words (half m) ≃ palindromes m where
  toFun u := ⟨u.1 ++ r :: u.1.reverse, by
    rw [mem_palindromes]
    refine ⟨?_, ?_⟩
    · ext x
      have hu : (u.1 : Multiset α) = half m := mem_words.mp u.2
      rw [count_append_cons_reverse, hu, count_half]
      by_cases hrx : r = x
      · subst hrx
        obtain ⟨k, hk⟩ := hr
        simp only [ite_true]
        omega
      · obtain ⟨k, hk⟩ := hother x (Ne.symm hrx)
        simp only [hrx, ite_false]
        omega
    · exact List.Palindrome.of_reverse_eq (by simp [List.reverse_append])⟩
  invFun w := ⟨w.1.take (w.1.length / 2), by
    have hw := mem_palindromes.mp w.2
    have hcnt : ∀ z, m.count z = (w.1 : Multiset α).count z := fun z ↦ by rw [hw.1]
    rw [mem_words]
    rcases palindrome_half_decomp hw.2 with heq | ⟨c, heq⟩
    · have hre : Even (m.count r) := by
        rw [hcnt r, congrArg (fun l : List α ↦ (l : Multiset α).count r) heq,
          count_append_reverse]
        exact even_two_mul _
      exact absurd hr (Nat.not_odd_iff_even.mpr hre)
    · ext x
      have hx : m.count x = 2 * ((w.1.take (w.1.length / 2) : List α) : Multiset α).count x +
          if c = x then 1 else 0 := by
        rw [hcnt x, congrArg (fun l : List α ↦ (l : Multiset α).count x) heq,
          count_append_cons_reverse]
      rw [count_half, hx]
      split_ifs <;> omega⟩
  left_inv u := by
    ext1
    dsimp
    have hlen : (u.1 ++ r :: u.1.reverse).length / 2 = u.1.length := by simp; omega
    rw [hlen, List.take_append_of_le_length (le_refl _), List.take_length]
  right_inv w := by
    ext1
    dsimp
    have hw := mem_palindromes.mp w.2
    have hcnt : ∀ z, m.count z = (w.1 : Multiset α).count z := fun z ↦ by rw [hw.1]
    rcases palindrome_half_decomp hw.2 with heq | ⟨c, heq⟩
    · have hre : Even (m.count r) := by
        rw [hcnt r, congrArg (fun l : List α ↦ (l : Multiset α).count r) heq,
          count_append_reverse]
        exact even_two_mul _
      exact absurd hr (Nat.not_odd_iff_even.mpr hre)
    · have hcr : c = r := by
        by_contra hne
        have hce : Even (m.count c) := hother c hne
        have hco : Odd (m.count c) := by
          rw [hcnt c, congrArg (fun l : List α ↦ (l : Multiset α).count c) heq,
            count_append_cons_reverse]
          simp
        exact absurd hco (Nat.not_odd_iff_even.mpr hce)
      subst hcr
      exact heq.symm

/-- Forward evaluation of `PaperLib.Multiset.palindromesEquivOfUniqueOdd`. -/
@[simp]
theorem palindromesEquivOfUniqueOdd_apply {m : Multiset α} {r : α} (hr : Odd (m.count r))
    (hother : ∀ x, x ≠ r → Even (m.count x)) (u : words (half m)) :
    (palindromesEquivOfUniqueOdd hr hother u).1 = u.1 ++ r :: u.1.reverse :=
  rfl

/-- Inverse evaluation of `PaperLib.Multiset.palindromesEquivOfUniqueOdd`. -/
@[simp]
theorem palindromesEquivOfUniqueOdd_symm_apply {m : Multiset α} {r : α} (hr : Odd (m.count r))
    (hother : ∀ x, x ≠ r → Even (m.count x)) (w : palindromes m) :
    ((palindromesEquivOfUniqueOdd hr hother).symm w).1 = w.1.take (w.1.length / 2) :=
  rfl

/-- When `oddCount m ≤ 1`, the number of palindromes realizing `m` equals `(half m).countPerms`. -/
theorem card_palindromes_of_oddCount_le_one {m : Multiset α} (h : oddCount m ≤ 1) :
    (palindromes m).card = (half m).countPerms := by
  rw [← card_words (half m)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have heven := oddCount_eq_zero_iff.mp h0
    simpa [Fintype.card_coe] using (Fintype.card_congr (palindromesEquivOfEven heven)).symm
  · obtain ⟨r, hr, huniq⟩ := oddCount_eq_one_iff.mp h1
    have hother : ∀ x, x ≠ r → Even (m.count x) := fun x hne ↦
      Nat.not_odd_iff_even.mp fun hodd ↦ hne (huniq x hodd)
    simpa [Fintype.card_coe] using
      (Fintype.card_congr (palindromesEquivOfUniqueOdd hr hother)).symm

/-- When `oddCount m ≤ 1`,
`(palindromes m).card = (m.card / 2)! / ∏ x ∈ m.toFinset, (m.count x / 2)!`. -/
theorem card_palindromes_eq_factorial_div_of_oddCount_le_one {m : Multiset α}
    (h : oddCount m ≤ 1) :
    (palindromes m).card = (m.card / 2)! / ∏ x ∈ m.toFinset, (m.count x / 2)! := by
  rw [card_palindromes_of_oddCount_le_one h, ← card_words, card_words_eq_factorial_div,
    card_half_of_oddCount_le_one h]
  have hsub : (half m).toFinset ⊆ m.toFinset := by
    intro x hx
    rw [mem_toFinset] at hx ⊢
    exact count_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      have hcnt := count_pos.mpr hx
      rw [count_half, h0] at hcnt
      omega)
  have hprod :
      ∏ x ∈ (half m).toFinset, ((half m).count x)! = ∏ x ∈ m.toFinset, (m.count x / 2)! := by
    rw [← Finset.prod_subset hsub]
    · exact Finset.prod_congr rfl fun x _ ↦ by rw [count_half]
    · intro x _ hx
      have h0 : (half m).count x = 0 := count_eq_zero.mpr (by simpa [mem_toFinset] using hx)
      rw [count_half] at h0
      rw [h0, Nat.factorial_zero]
  rw [hprod]

/-- The half-multiset of `∑ i ∈ s, k i • {a i}` for an injective family `a : s → α`. -/
theorem half_sum_nsmul {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α)
    (ha : Set.InjOn a s) :
    half (∑ i ∈ s, k i • ({a i} : Multiset α)) = ∑ i ∈ s, (k i / 2) • ({a i} : Multiset α) := by
  ext x
  rw [count_half]
  by_cases hx : ∃ i ∈ s, a i = x
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [count_sum_nsmul_of_mem k ha hi, count_sum_nsmul_of_mem (fun j ↦ k j / 2) ha hi]
  · simp only [not_exists, not_and] at hx
    rw [count_sum_nsmul_of_notMem k hx, count_sum_nsmul_of_notMem (fun j ↦ k j / 2) hx,
      Nat.zero_div]

/-- For `m = ∑ i ∈ s, k i • {a i}` with `a` injective on `s`, `oddCount m` equals the number of
indices `i ∈ s` with odd multiplicity `k i`. -/
theorem oddCount_sum_nsmul {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α)
    (ha : Set.InjOn a s) :
    oddCount (∑ i ∈ s, k i • ({a i} : Multiset α)) = (s.filter fun i ↦ Odd (k i)).card := by
  change (oddSupport _).card = _
  refine (Finset.card_bij (fun i _ ↦ a i) ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_filter] at hi
    rw [mem_oddSupport, count_sum_nsmul_of_mem k ha hi.1]
    exact hi.2
  · intro i hi j hj heq
    simp only [Finset.mem_filter] at hi hj
    exact ha hi.1 hj.1 heq
  · intro x hx
    rw [mem_oddSupport] at hx
    by_cases hmem : ∃ i ∈ s, a i = x
    · obtain ⟨i, hi, rfl⟩ := hmem
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
      rwa [← count_sum_nsmul_of_mem k ha hi]
    · simp only [not_exists, not_and] at hmem
      rw [count_sum_nsmul_of_notMem k hmem] at hx
      simp at hx

/-- Unified palindrome count formula for `m = ∑ i ∈ s, k i • {a i}` when at most one `k i` is
odd. -/
theorem card_palindromes_sum_nsmul_of_le_one {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α)
    (ha : Set.InjOn a s) {m : Multiset α} (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α))
    (hodd : (s.filter fun i ↦ Odd (k i)).card ≤ 1) :
    (palindromes m).card = ((∑ i ∈ s, k i) / 2)! / ∏ i ∈ s, (k i / 2)! := by
  have hodd' : oddCount m ≤ 1 := by
    rw [hm, oddCount_sum_nsmul s k a ha]
    exact hodd
  have hhalf : half m = ∑ i ∈ s, (k i / 2) • ({a i} : Multiset α) := by
    rw [hm, half_sum_nsmul s k a ha]
  rw [card_palindromes_of_oddCount_le_one hodd', ← card_words (half m),
    card_words_sum_nsmul_eq_factorial_div s (fun i ↦ k i / 2) a ha hhalf]
  have hsum_half : ∑ i ∈ s, k i / 2 = (∑ i ∈ s, k i) / 2 := by
    rw [← card_sum_nsmul s (fun i ↦ k i / 2) a, ← hhalf,
      card_half_of_oddCount_le_one hodd', hm, card_sum_nsmul]
  rw [hsum_half]

/-- Palindrome count formula when all multiplicities `k i` (`i ∈ s`) are even. -/
theorem card_palindromes_sum_nsmul_of_forall_even {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (a : ι → α) (ha : Set.InjOn a s) {m : Multiset α}
    (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α)) (heven : ∀ i ∈ s, Even (k i)) :
    (palindromes m).card = ((∑ i ∈ s, k i) / 2)! / ∏ i ∈ s, (k i / 2)! := by
  refine card_palindromes_sum_nsmul_of_le_one s k a ha hm ?_
  have hzero : (s.filter fun i ↦ Odd (k i)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact (Nat.not_odd_iff_even.mpr (heven i hi.1)) hi.2
  omega

/-- Palindrome count formula when a unique index `r ∈ s` has odd multiplicity `k r`. -/
theorem card_palindromes_sum_nsmul_of_unique_odd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ℕ) (a : ι → α) (ha : Set.InjOn a s) {m : Multiset α}
    (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α)) {r : ι} (hr : r ∈ s) (hk : Odd (k r))
    (hother : ∀ i ∈ s, i ≠ r → Even (k i)) :
    (palindromes m).card =
      ((∑ i ∈ s, k i - 1) / 2)! / (((k r - 1) / 2)! * ∏ i ∈ s.erase r, (k i / 2)!) := by
  have hfilt : s.filter (fun i ↦ Odd (k i)) = {r} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hr, hk⟩, fun i hi ↦ ?_⟩
    simp only [Finset.mem_filter] at hi
    by_contra hne
    exact (Nat.not_odd_iff_even.mpr (hother i hi.1 hne)) hi.2
  have hodd : (s.filter fun i ↦ Odd (k i)).card ≤ 1 := by rw [hfilt, Finset.card_singleton]
  rw [card_palindromes_sum_nsmul_of_le_one s k a ha hm hodd]
  have hsum_odd : Odd (∑ i ∈ s, k i) := by
    rw [← Finset.add_sum_erase s k hr]
    refine hk.add_even (Finset.even_sum k fun i hi ↦ ?_)
    exact hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have hsum_div : (∑ i ∈ s, k i) / 2 = (∑ i ∈ s, k i - 1) / 2 := by
    obtain ⟨t, ht⟩ := hsum_odd
    omega
  have hr_div : k r / 2 = (k r - 1) / 2 := by
    obtain ⟨t, ht⟩ := hk
    omega
  have hprod :
      ∏ i ∈ s, (k i / 2)! = ((k r - 1) / 2)! * ∏ i ∈ s.erase r, (k i / 2)! := by
    rw [← Finset.mul_prod_erase s (fun i ↦ (k i / 2)!) hr, hr_div]
  rw [hsum_div, hprod]

/-- Vanishing of `(palindromes m).card` when at least two indices in `s` have odd multiplicity. -/
theorem card_palindromes_sum_nsmul_of_two_le_odd {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (a : ι → α) (ha : Set.InjOn a s) {m : Multiset α}
    (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α))
    (hodd : 2 ≤ (s.filter fun i ↦ Odd (k i)).card) :
    (palindromes m).card = 0 := by
  refine card_palindromes_eq_zero_of_two_le_oddCount ?_
  rw [hm, oddCount_sum_nsmul s k a ha]
  exact hodd

/-- Complete three-branch piecewise palindrome count formula for `m = ∑ i ∈ s, k i • {a i}` with
`a` injective on `s`: all-even multiplicities, unique odd multiplicity, and at least two odd
multiplicities (`0`). -/
theorem card_palindromes_sum_nsmul {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → α)
    (ha : Set.InjOn a s) {m : Multiset α} (hm : m = ∑ i ∈ s, k i • ({a i} : Multiset α)) :
    (palindromes m).card =
      if (s.filter fun i ↦ Odd (k i)).card = 0 then
        ((∑ i ∈ s, k i) / 2)! / ∏ i ∈ s, (k i / 2)!
      else if (s.filter fun i ↦ Odd (k i)).card = 1 then
        ((∑ i ∈ s, k i - 1) / 2)! / ∏ i ∈ s, (k i / 2)!
      else 0 := by
  classical
  split_ifs with h0 h1
  · have heven : ∀ i ∈ s, Even (k i) := by
      intro i hi
      by_contra hno
      have hi_mem : i ∈ s.filter (fun j ↦ Odd (k j)) :=
        Finset.mem_filter.mpr ⟨hi, Nat.not_even_iff_odd.mp hno⟩
      have hpos : 0 < (s.filter fun i ↦ Odd (k i)).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
      omega
    exact card_palindromes_sum_nsmul_of_forall_even s k a ha hm heven
  · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
    have hr_mem_filt : r ∈ s.filter (fun j ↦ Odd (k j)) := hr_eq.symm ▸ Finset.mem_singleton_self r
    have hr_mem : r ∈ s := (Finset.mem_filter.mp hr_mem_filt).1
    have hk_odd : Odd (k r) := (Finset.mem_filter.mp hr_mem_filt).2
    have hother : ∀ i ∈ s, i ≠ r → Even (k i) := fun i hi hne ↦ by
      by_contra hno
      have hi_mem : i ∈ s.filter (fun j ↦ Odd (k j)) :=
        Finset.mem_filter.mpr ⟨hi, Nat.not_even_iff_odd.mp hno⟩
      rw [hr_eq, Finset.mem_singleton] at hi_mem
      exact hne hi_mem
    have hres := card_palindromes_sum_nsmul_of_unique_odd s k a ha hm hr_mem hk_odd hother
    have hk_div : k r / 2 = (k r - 1) / 2 := by
      obtain ⟨t, ht⟩ := hk_odd
      omega
    have hprod :
        ∏ i ∈ s, (k i / 2)! = ((k r - 1) / 2)! * ∏ i ∈ s.erase r, (k i / 2)! := by
      rw [← Finset.mul_prod_erase s (fun i ↦ (k i / 2)!) hr_mem, hk_div]
    rw [hres, hprod]
  · exact card_palindromes_sum_nsmul_of_two_le_odd s k a ha hm (by omega)

end Palindromes

section ReversalQuotient

variable {α : Type*} [DecidableEq α]

/-- Reversal equivalence relation on `words m`: two words are equivalent if and only if they are
equal or mutual reversals. -/
@[expose]
def reversalSetoid (m : Multiset α) : Setoid (words m) where
  r w₁ w₂ := w₁.1 = w₂.1 ∨ w₂.1 = w₁.1.reverse
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by
        rintro w₁ w₂ (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, List.reverse_reverse])
      trans := by
        rintro w₁ w₂ w₃ (h12 | h12) (h23 | h23)
        · exact Or.inl (h12.trans h23)
        · exact Or.inr (h12 ▸ h23)
        · exact Or.inr (h23 ▸ h12)
        · exact Or.inl (by rw [h23, h12, List.reverse_reverse]) }

/-- Characterization of `PaperLib.Multiset.reversalSetoid`. -/
theorem reversalSetoid_iff {m : Multiset α} {w₁ w₂ : words m} :
    (reversalSetoid m).r w₁ w₂ ↔ w₁.1 = w₂.1 ∨ w₂.1 = w₁.1.reverse :=
  Iff.rfl

/-- Decidability of the reversal equivalence relation on `words m`. -/
instance instDecidableRelReversalSetoid (m : Multiset α) :
    DecidableRel (reversalSetoid m).r :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.1 = w₂.1 ∨ w₂.1 = w₁.1.reverse) reversalSetoid_iff.symm

/-- Two words in `words m` represent the same class in `Quotient (reversalSetoid m)` if and only if
they are equal or mutual reversals. -/
theorem quotient_mk_reversalSetoid_eq_iff {m : Multiset α} {w₁ w₂ : words m} :
    Quotient.mk (reversalSetoid m) w₁ = Quotient.mk (reversalSetoid m) w₂ ↔
      w₁.1 = w₂.1 ∨ w₂.1 = w₁.1.reverse :=
  Quotient.eq (r := reversalSetoid m)

private def isPalClass {m : Multiset α} : Quotient (reversalSetoid m) → Prop :=
  Quotient.lift (fun w : words m ↦ w.1.Palindrome) fun w₁ w₂ h ↦ by
    rcases reversalSetoid_iff.mp h with heq | hrev
    · rw [heq]
    · apply propext
      rw [hrev, List.Palindrome.iff_reverse_eq, List.Palindrome.iff_reverse_eq,
        List.reverse_reverse, eq_comm]

private theorem isPalClass_mk {m : Multiset α} (w : words m) :
    isPalClass (Quotient.mk (reversalSetoid m) w) ↔ w.1.Palindrome :=
  Iff.rfl

/-- Doubling identity for reversal equivalence classes:
`2 * Nat.card (Quotient (reversalSetoid m)) = (words m).card + (palindromes m).card`. -/
theorem two_mul_card_reversalQuotient (m : Multiset α) :
    2 * Nat.card (Quotient (reversalSetoid m)) = (words m).card + (palindromes m).card := by
  classical
  let π : words m → Quotient (reversalSetoid m) := Quotient.mk (reversalSetoid m)
  let fiber : Quotient (reversalSetoid m) → Finset (words m) :=
    fun q ↦ Finset.univ.filter fun w ↦ π w = q
  have hwords : (words m).card = ∑ q : Quotient (reversalSetoid m), (fiber q).card := by
    rw [← Fintype.card_coe (words m), ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun w _ ↦ Finset.mem_univ (π w)
  have hpals :
      (palindromes m).card =
        ∑ q : Quotient (reversalSetoid m), if isPalClass q then 1 else 0 := by
    have hsum_ite :
        (∑ q : Quotient (reversalSetoid m), if isPalClass q then (1 : ℕ) else 0) =
          (Finset.univ.filter (isPalClass (m := m))).card := by
      simp
    rw [hsum_ite]
    refine Finset.card_bij (fun w hw ↦ π ⟨w, palindromes_subset_words m hw⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_palindromes.mp hw).2
    · intro w₁ hw₁ w₂ hw₂ heq
      have hrel := quotient_mk_reversalSetoid_eq_iff.mp heq
      have hrev : w₁.reverse = w₁ := (mem_palindromes_iff_reverse_eq.mp hw₁).2
      rcases hrel with h | h
      · exact h
      · exact (h.trans hrev).symm
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hpal : q.out.1.Palindrome := (isPalClass_mk q.out).mp (by rwa [q.out_eq])
      refine ⟨q.out.1, mem_palindromes.mpr ⟨mem_words.mp q.out.2, hpal⟩, ?_⟩
      exact q.out_eq
  have hqcard :
      2 * Nat.card (Quotient (reversalSetoid m)) =
        ∑ _q : Quotient (reversalSetoid m), 2 := by
    rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hqcard, hwords, hpals, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let w : words m := q.out
  let wRev : words m := ⟨w.1.reverse, mem_words_reverse.mpr w.2⟩
  have hw_eq : π w = q := q.out_eq
  have hfiber : fiber q = {w, wRev} := by
    ext u
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← hw_eq, quotient_mk_reversalSetoid_eq_iff]
    constructor
    · rintro (h | h)
      · left; exact Subtype.ext h
      · right; exact Subtype.ext (by change u.1 = w.1.reverse; rw [h, List.reverse_reverse])
    · rintro (rfl | rfl)
      · left; rfl
      · right; change w.1 = w.1.reverse.reverse; exact (List.reverse_reverse _).symm
  rw [hfiber]
  by_cases hq : isPalClass q
  · have hpal : w.1.Palindrome := (isPalClass_mk w).mp (by change isPalClass (π w); rwa [hw_eq])
    have heq_rev : wRev = w := Subtype.ext (List.Palindrome.reverse_eq hpal)
    rw [heq_rev, Finset.pair_eq_singleton, Finset.card_singleton]
    simp [hq]
  · have hnpal : ¬ w.1.Palindrome := fun h ↦
      hq ((hw_eq ▸ (isPalClass_mk w).mpr h) : isPalClass q)
    have hne_rev : w ≠ wRev := fun heq ↦
      hnpal (List.Palindrome.of_reverse_eq (congrArg Subtype.val heq).symm)
    rw [Finset.card_pair hne_rev]
    simp [hq]

/-- `2` always divides `(words m).card + (palindromes m).card`. -/
theorem two_dvd_card_words_add_card_palindromes (m : Multiset α) :
    2 ∣ (words m).card + (palindromes m).card :=
  ⟨Nat.card (Quotient (reversalSetoid m)), (two_mul_card_reversalQuotient m).symm⟩

/-- Exact cardinality of the quotient of `words m` by reversal equivalence:
`Nat.card (Quotient (reversalSetoid m)) = ((words m).card + (palindromes m).card) / 2`. -/
theorem card_reversalQuotient_eq (m : Multiset α) :
    Nat.card (Quotient (reversalSetoid m)) = ((words m).card + (palindromes m).card) / 2 := by
  have h := two_mul_card_reversalQuotient m
  omega

end ReversalQuotient

section Witnesses

private theorem multiset_two_two_two_three_seven_eq :
    ({2, 2, 2, 3, 7} : Multiset ℕ) =
      ∑ i ∈ ({2, 3, 7} : Finset ℕ), (fun n ↦ if n = 2 then 3 else 1) i • ({i} : Multiset ℕ) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ext x
  simp only [insert_eq_cons, count_add, count_nsmul, count_cons, count_singleton]
  split_ifs <;> omega

/- Concrete example on `{2, 2, 2, 3, 7}`: `20` words, `0` palindromes, and `10` reversal classes. -/
example :
    let m : Multiset ℕ := {2, 2, 2, 3, 7}
    (words m).card = 20 ∧ (palindromes m).card = 0 ∧
      Nat.card (Quotient (reversalSetoid m)) = 10 := by
  intro m
  let s : Finset ℕ := {2, 3, 7}
  let k : ℕ → ℕ := fun n ↦ if n = 2 then 3 else 1
  have hm : m = ∑ i ∈ s, k i • ({i} : Multiset ℕ) := multiset_two_two_two_three_seven_eq
  have hw : (words m).card = 20 := by
    rw [card_words_sum_nsmul_eq_factorial_div s k id (Set.injOn_id _) hm]
    decide
  have hp : (palindromes m).card = 0 := by
    rw [card_palindromes_sum_nsmul_of_two_le_odd s k id (Set.injOn_id _) hm (by decide)]
  have hq : Nat.card (Quotient (reversalSetoid m)) = 10 := by
    rw [card_reversalQuotient_eq, hw, hp]
  exact ⟨hw, hp, hq⟩

private theorem multiset_two_two_two_three_three_five_eq :
    ({2, 2, 2, 3, 3, 5} : Multiset ℕ) =
      ∑ i ∈ ({2, 3, 5} : Finset ℕ),
        (fun n ↦ if n = 2 then 3 else if n = 3 then 2 else 1) i • ({i} : Multiset ℕ) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ext x
  simp only [insert_eq_cons, count_add, count_nsmul, count_cons, count_singleton]
  split_ifs <;> omega

/- Concrete example on `{2, 2, 2, 3, 3, 5}`: `60` words, `0` palindromes, and `30` reversal
classes. -/
example :
    let m : Multiset ℕ := {2, 2, 2, 3, 3, 5}
    (words m).card = 60 ∧ (palindromes m).card = 0 ∧
      Nat.card (Quotient (reversalSetoid m)) = 30 := by
  intro m
  let s : Finset ℕ := {2, 3, 5}
  let k : ℕ → ℕ := fun n ↦ if n = 2 then 3 else if n = 3 then 2 else 1
  have hm : m = ∑ i ∈ s, k i • ({i} : Multiset ℕ) := multiset_two_two_two_three_three_five_eq
  have hw : (words m).card = 60 := by
    rw [card_words_sum_nsmul_eq_factorial_div s k id (Set.injOn_id _) hm]
    decide
  have hp : (palindromes m).card = 0 := by
    rw [card_palindromes_sum_nsmul_of_two_le_odd s k id (Set.injOn_id _) hm (by decide)]
  have hq : Nat.card (Quotient (reversalSetoid m)) = 30 := by
    rw [card_reversalQuotient_eq, hw, hp]
  exact ⟨hw, hp, hq⟩

private theorem multiset_two_two_three_eq :
    ({2, 2, 3} : Multiset ℕ) =
      ∑ i ∈ ({2, 3} : Finset ℕ), (fun n ↦ if n = 2 then 2 else 1) i • ({i} : Multiset ℕ) := by
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  ext x
  simp only [insert_eq_cons, count_add, count_nsmul, count_cons, count_singleton]
  split_ifs <;> omega

/- Concrete example on `{2, 2, 3}`: `3` words, `1` palindrome, and `2` reversal classes. -/
example :
    let m : Multiset ℕ := {2, 2, 3}
    (words m).card = 3 ∧ (palindromes m).card = 1 ∧
      Nat.card (Quotient (reversalSetoid m)) = 2 := by
  intro m
  let s : Finset ℕ := {2, 3}
  let k : ℕ → ℕ := fun n ↦ if n = 2 then 2 else 1
  have hm : m = ∑ i ∈ s, k i • ({i} : Multiset ℕ) := multiset_two_two_three_eq
  have hw : (words m).card = 3 := by
    rw [card_words_sum_nsmul_eq_factorial_div s k id (Set.injOn_id _) hm]
    decide
  have hp : (palindromes m).card = 1 := by
    rw [card_palindromes_sum_nsmul_of_unique_odd s k id (Set.injOn_id _) hm (r := 3)
      (by decide) (by decide) (by decide)]
    decide
  have hq : Nat.card (Quotient (reversalSetoid m)) = 2 := by
    rw [card_reversalQuotient_eq, hw, hp]
  exact ⟨hw, hp, hq⟩

private theorem multiset_two_two_three_three_eq :
    ({2, 2, 3, 3} : Multiset ℕ) =
      ∑ i ∈ ({2, 3} : Finset ℕ), (fun _ ↦ 2) i • ({i} : Multiset ℕ) := by
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  ext x
  simp only [insert_eq_cons, count_add, count_nsmul, count_cons, count_singleton]
  split_ifs <;> omega

/- Concrete example on `{2, 2, 3, 3}`: `6` words, `2` palindromes, and `4` reversal classes. -/
example :
    let m : Multiset ℕ := {2, 2, 3, 3}
    (words m).card = 6 ∧ (palindromes m).card = 2 ∧
      Nat.card (Quotient (reversalSetoid m)) = 4 := by
  intro m
  let s : Finset ℕ := {2, 3}
  let k : ℕ → ℕ := fun _ ↦ 2
  have hm : m = ∑ i ∈ s, k i • ({i} : Multiset ℕ) := multiset_two_two_three_three_eq
  have hw : (words m).card = 6 := by
    rw [card_words_sum_nsmul_eq_factorial_div s k id (Set.injOn_id _) hm]
    decide
  have hp : (palindromes m).card = 2 := by
    rw [card_palindromes_sum_nsmul_of_forall_even s k id (Set.injOn_id _) hm (by decide)]
    decide
  have hq : Nat.card (Quotient (reversalSetoid m)) = 4 := by
    rw [card_reversalQuotient_eq, hw, hp]
  exact ⟨hw, hp, hq⟩

end Witnesses

end PaperLib.Multiset
