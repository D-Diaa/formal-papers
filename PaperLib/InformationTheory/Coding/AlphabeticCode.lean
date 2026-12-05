module

public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.List.Lex

import Mathlib.Data.Finset.Max
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Alphabetic Codes, Dyadic Intervals, and Leaf-Labeled Binary Trees

Canonical theory of binary alphabetic (order-preserving prefix-free) codes `c : X → List Bool` on a
totally ordered source `X`, their characterization via ordered disjoint dyadic subintervals of
$[0, 1)$, realization of monotone Kraft-feasible length profiles, full leaf-labeled binary code
trees `LeafBinaryTree`, tree contraction (bounding maximum codeword depth by $|X| - 1$), and
existence of minimum expected-length alphabetic codes `IsOptimalAlphabeticCode`.

## Main declarations

* `InformationTheory.IsAlphabeticCode`, `InformationTheory.isAlphabeticCode_def`,
  `InformationTheory.isAlphabeticCode_iff`: binary alphabetic codes into nonempty bit lists.
* `InformationTheory.dyadicStart`, `InformationTheory.dyadicWidth`,
  `InformationTheory.isAlphabeticCode_iff_dyadic`,
  `InformationTheory.isAlphabeticCode_binWord_of_intervals`: exact correspondence between
  alphabetic codes and ordered disjoint dyadic subintervals of $[0, 1)$.
* `InformationTheory.exists_isAlphabeticCode_of_monotone_sum_le_one`,
  `InformationTheory.exists_isAlphabeticCode_of_antitone_sum_le_one`: realization of monotone or
  antitone Kraft-feasible length profiles as alphabetic codes.
* `InformationTheory.LeafBinaryTree`, `InformationTheory.LeafBinaryTree.toCode`,
  `InformationTheory.exists_leafBinaryTree_le_length`,
  `InformationTheory.exists_isAlphabeticCode_length_le_min`: full leaf-labeled binary trees,
  their induced alphabetic codes, and length-nonincreasing tree contraction of arbitrary alphabetic
  codes.
* `InformationTheory.IsOptimalAlphabeticCode`, `InformationTheory.exists_isOptimalAlphabeticCode`:
  optimal alphabetic codes minimizing `expectedCodeLength` and their existence on `Fin L`.
-/

public section

noncomputable section

open scoped BigOperators

namespace InformationTheory

/-! ### Binary alphabetic codes -/

section AlphabeticPred

variable {X Y : Type*}

/-- A binary code `c : X → List Bool` on a linearly ordered source `X` is *alphabetic* if every
codeword is nonempty, `c` strictly preserves order with respect to the standard lexicographic
order on `List Bool` (`false < true`), and `c` is an injective prefix-free code. -/
def IsAlphabeticCode [LinearOrder X] (c : X → List Bool) : Prop :=
  (∀ x : X, c x ≠ []) ∧ StrictMono c ∧ IsPrefixFreeCode c

/-- Definitional unfolding of `IsAlphabeticCode`. -/
lemma isAlphabeticCode_def [LinearOrder X] (c : X → List Bool) :
    IsAlphabeticCode c = ((∀ x : X, c x ≠ []) ∧ StrictMono c ∧ IsPrefixFreeCode c) := (rfl)

/-- Equivalence characterization of `IsAlphabeticCode`. -/
@[simp, grind =] lemma isAlphabeticCode_iff [LinearOrder X] {c : X → List Bool} :
    IsAlphabeticCode c ↔ (∀ x : X, c x ≠ []) ∧ StrictMono c ∧ IsPrefixFreeCode c := Iff.rfl

/-- Every codeword of an alphabetic code is nonempty. -/
lemma IsAlphabeticCode.ne_nil [LinearOrder X] {c : X → List Bool} (hc : IsAlphabeticCode c)
    (x : X) : c x ≠ [] := hc.1 x

/-- An alphabetic code strictly preserves the source order into lexicographic `List Bool` order. -/
lemma IsAlphabeticCode.strictMono [LinearOrder X] {c : X → List Bool} (hc : IsAlphabeticCode c) :
    StrictMono c := hc.2.1

/-- Every alphabetic code is an injective prefix-free code. -/
lemma IsAlphabeticCode.isPrefixFreeCode [LinearOrder X] {c : X → List Bool}
    (hc : IsAlphabeticCode c) : IsPrefixFreeCode c := hc.2.2

/-- Every alphabetic code is injective. -/
lemma IsAlphabeticCode.injective [LinearOrder X] {c : X → List Bool} (hc : IsAlphabeticCode c) :
    Function.Injective c := hc.2.1.injective

/-- Direct characterization of `IsAlphabeticCode` without bundling `IsPrefixFreeCode`. -/
theorem isAlphabeticCode_iff_forall_prefix [LinearOrder X] {c : X → List Bool} :
    IsAlphabeticCode c ↔
      (∀ x : X, c x ≠ []) ∧ StrictMono c ∧ ∀ x₁ x₂ : X, c x₁ <+: c x₂ → x₁ = x₂ := by
  simp only [isAlphabeticCode_iff, isPrefixFreeCode_iff_forall_prefix]

/-- Precomposing an alphabetic code with an order isomorphism yields an alphabetic code. -/
lemma IsAlphabeticCode.comp_orderIso [LinearOrder X] [LinearOrder Y] {c : X → List Bool}
    (hc : IsAlphabeticCode c) (e : Y ≃o X) : IsAlphabeticCode (c ∘ e) :=
  ⟨fun y ↦ hc.ne_nil (e y), hc.strictMono.comp e.strictMono,
    hc.isPrefixFreeCode.comp_equiv e.toEquiv⟩

private lemma list_lex_map_not_of_not_prefix :
    ∀ {u v : List Bool}, ¬ (u <+: v) → ¬ (v <+: u) → u < v → v.map Bool.not < u.map Bool.not
  | [], _, h1, _, _ => absurd List.nil_prefix h1
  | _ :: _, [], _, h2, _ => absurd List.nil_prefix h2
  | a :: u', b :: v', h1, h2, huv => by
    have hlex : List.Lex (· < ·) (a :: u') (b :: v') := huv
    change List.Lex (· < ·) (Bool.not b :: v'.map Bool.not) (Bool.not a :: u'.map Bool.not)
    cases a <;> cases b
    · have h1' : ¬ (u' <+: v') := fun ⟨t, ht⟩ ↦ h1 ⟨t, by simpa using congrArg (false :: ·) ht⟩
      have h2' : ¬ (v' <+: u') := fun ⟨t, ht⟩ ↦ h2 ⟨t, by simpa using congrArg (false :: ·) ht⟩
      exact List.Lex.cons (list_lex_map_not_of_not_prefix h1' h2' (List.lex_cons_iff.mp hlex))
    · exact List.Lex.rel (by decide)
    · cases hlex with
      | rel h => cases h
    · have h1' : ¬ (u' <+: v') := fun ⟨t, ht⟩ ↦ h1 ⟨t, by simpa using congrArg (true :: ·) ht⟩
      have h2' : ¬ (v' <+: u') := fun ⟨t, ht⟩ ↦ h2 ⟨t, by simpa using congrArg (true :: ·) ht⟩
      exact List.Lex.cons (list_lex_map_not_of_not_prefix h1' h2' (List.lex_cons_iff.mp hlex))

/-- Reversing indices on `Fin n` and flipping every bit (`false ↔ true`). -/
def IsAlphabeticCode.reverseNot {n : ℕ} (c : Fin n → List Bool) (i : Fin n) : List Bool :=
  (c ⟨n - 1 - i.val, by omega⟩).map Bool.not

/-- Definitional unfolding of `IsAlphabeticCode.reverseNot`. -/
lemma IsAlphabeticCode.reverseNot_def {n : ℕ} (c : Fin n → List Bool) :
    IsAlphabeticCode.reverseNot c = fun i : Fin n ↦
      (c ⟨n - 1 - i.val, by omega⟩).map Bool.not := (rfl)

/-- Pointwise evaluation of `IsAlphabeticCode.reverseNot`. -/
@[simp, grind =] lemma IsAlphabeticCode.reverseNot_apply {n : ℕ} (c : Fin n → List Bool)
    (i : Fin n) :
    IsAlphabeticCode.reverseNot c i = (c ⟨n - 1 - i.val, by omega⟩).map Bool.not := (rfl)

/-- Codeword length is preserved under index reversal and bit complementation. -/
lemma IsAlphabeticCode.length_reverseNot {n : ℕ} (c : Fin n → List Bool) (i : Fin n) :
    (IsAlphabeticCode.reverseNot c i).length = (c ⟨n - 1 - i.val, by omega⟩).length := by
  simp [IsAlphabeticCode.reverseNot_apply]

/-- If `c : Fin n → List Bool` is alphabetic, then `IsAlphabeticCode.reverseNot c` is also
alphabetic. -/
theorem IsAlphabeticCode.isAlphabeticCode_reverseNot {n : ℕ} {c : Fin n → List Bool}
    (hc : IsAlphabeticCode c) : IsAlphabeticCode (IsAlphabeticCode.reverseNot c) := by
  rw [isAlphabeticCode_iff_forall_prefix]
  have hnot_inj : Function.Injective Bool.not := fun a b h ↦ by
    cases a <;> cases b <;> simp_all
  refine ⟨fun i ↦ by simpa using hc.ne_nil _, fun i j hij ↦ ?_, fun i j ⟨t, ht⟩ ↦ ?_⟩
  · let i' : Fin n := ⟨n - 1 - i.val, by omega⟩
    let j' : Fin n := ⟨n - 1 - j.val, by omega⟩
    have hj'i' : j' < i' := by simp only [Fin.lt_def, j', i']; omega
    have hnp1 : ¬ (c j' <+: c i') := fun h ↦ by
      have heq := (isAlphabeticCode_iff_forall_prefix.mp hc).2.2 _ _ h
      exact hj'i'.ne heq
    have hnp2 : ¬ (c i' <+: c j') := fun h ↦ by
      have heq := (isAlphabeticCode_iff_forall_prefix.mp hc).2.2 _ _ h
      exact hj'i'.ne heq.symm
    exact list_lex_map_not_of_not_prefix hnp1 hnp2 (hc.strictMono hj'i')
  · have ht' : t = (t.map Bool.not).map Bool.not := by
      simp [List.map_map, Function.comp_def]
    rw [IsAlphabeticCode.reverseNot_apply, IsAlphabeticCode.reverseNot_apply, ht',
      ← List.map_append] at ht
    have hpre : c ⟨n - 1 - i.val, by omega⟩ <+: c ⟨n - 1 - j.val, by omega⟩ :=
      ⟨t.map Bool.not, List.map_injective_iff.mpr hnot_inj ht⟩
    have heq := (isAlphabeticCode_iff_forall_prefix.mp hc).2.2 _ _ hpre
    ext
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega

end AlphabeticPred

/-! ### Dyadic interval representation of binary words -/

section DyadicIntervals

variable {X : Type*}

/-- Left endpoint $\mathrm{val}(w) / 2^{|w|} \in [0, 1)$ of the dyadic interval associated to
a binary word `w : List Bool`. -/
def dyadicStart (w : List Bool) : ℝ :=
  (PaperLib.Nat.ofBinWord w : ℝ) / (2 : ℝ) ^ w.length

/-- Width $2^{-|w|} > 0$ of the dyadic interval associated to a binary word `w : List Bool`. -/
def dyadicWidth (w : List Bool) : ℝ :=
  (1 / (2 : ℝ)) ^ w.length

/-- Definitional unfolding of `dyadicStart`. -/
lemma dyadicStart_def (w : List Bool) :
    dyadicStart w = (PaperLib.Nat.ofBinWord w : ℝ) / (2 : ℝ) ^ w.length := (rfl)

/-- Definitional unfolding of `dyadicWidth`. -/
lemma dyadicWidth_def (w : List Bool) :
    dyadicWidth w = (1 / (2 : ℝ)) ^ w.length := (rfl)

/-- The empty word starts at `0`. -/
@[simp, grind =] lemma dyadicStart_nil : dyadicStart [] = 0 := by
  simp [dyadicStart_def]

/-- The empty word has dyadic width `1`. -/
@[simp, grind =] lemma dyadicWidth_nil : dyadicWidth [] = 1 := by
  simp [dyadicWidth_def]

/-- Dyadic width is always strictly positive. -/
lemma dyadicWidth_pos (w : List Bool) : 0 < dyadicWidth w := by
  rw [dyadicWidth_def]
  positivity

/-- Dyadic width splits multiplicatively under concatenation. -/
@[simp, grind =] lemma dyadicWidth_append (u v : List Bool) :
    dyadicWidth (u ++ v) = dyadicWidth u * dyadicWidth v := by
  simp [dyadicWidth_def, pow_add]

/-- Dyadic left endpoint is always nonnegative. -/
lemma dyadicStart_nonneg (w : List Bool) : 0 ≤ dyadicStart w := by
  rw [dyadicStart_def]
  positivity

/-- Every binary word's dyadic interval lies inside `[0, 1]`. -/
lemma dyadicStart_add_width_le_one (w : List Bool) :
    dyadicStart w + dyadicWidth w ≤ 1 := by
  rw [dyadicStart_def, dyadicWidth_def, one_div_pow, ← add_div, div_le_one (by positivity)]
  have hlt : PaperLib.Nat.ofBinWord w < 2 ^ w.length := PaperLib.Nat.ofBinWord_lt_two_pow w
  exact_mod_cast (Nat.succ_le_of_lt hlt)

/-- Concatenation formula for `dyadicStart`. -/
@[simp, grind =] lemma dyadicStart_append (u v : List Bool) :
    dyadicStart (u ++ v) = dyadicStart u + dyadicWidth u * dyadicStart v := by
  rw [dyadicStart_def, dyadicStart_def, dyadicStart_def, dyadicWidth_def, List.length_append,
    PaperLib.Nat.ofBinWord_append]
  push_cast
  have h1 : (2 : ℝ) ^ u.length ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ v.length ≠ 0 := by positivity
  rw [pow_add, one_div_pow]
  field_simp [h1, h2]

/-- Cons formula for `dyadicStart`. -/
@[simp] lemma dyadicStart_cons (b : Bool) (w : List Bool) :
    dyadicStart (b :: w) = (if b then (1 / 2 : ℝ) else 0) + dyadicStart w / 2 := by
  rw [← List.singleton_append, dyadicStart_append]
  have h0 : dyadicStart [b] = if b then 1 / 2 else 0 := by
    cases b <;> simp [dyadicStart_def]
  have hw : dyadicWidth [b] = 1 / 2 := by simp [dyadicWidth_def]
  rw [h0, hw]
  ring

/-- Cons formula for `dyadicWidth`. -/
@[simp] lemma dyadicWidth_cons (b : Bool) (w : List Bool) :
    dyadicWidth (b :: w) = dyadicWidth w / 2 := by
  simp only [dyadicWidth_def, List.length_cons, pow_succ]
  ring

/-- For a big-endian fixed-width binary word `PaperLib.Nat.binWord m k` with `k < 2 ^ m`, the
dyadic start is `(k : ℝ) / 2 ^ m`. -/
lemma dyadicStart_binWord {m k : ℕ} (hk : k < 2 ^ m) :
    dyadicStart (PaperLib.Nat.binWord m k) = (k : ℝ) / (2 : ℝ) ^ m := by
  rw [dyadicStart_def, PaperLib.Nat.length_binWord, PaperLib.Nat.ofBinWord_binWord hk]

/-- Width of `PaperLib.Nat.binWord m k` equals `(1 / 2) ^ m`. -/
@[simp] lemma dyadicWidth_binWord (m k : ℕ) :
    dyadicWidth (PaperLib.Nat.binWord m k) = (1 / (2 : ℝ)) ^ m := by
  simp [dyadicWidth_def]

/-- Prefix inclusion characterizes dyadic interval nesting:
`u <+: v` iff `dyadicStart u ≤ dyadicStart v` and
`dyadicStart v + dyadicWidth v ≤ dyadicStart u + dyadicWidth u`. -/
theorem prefix_iff_dyadic_subset (u v : List Bool) :
    u <+: v ↔
      dyadicStart u ≤ dyadicStart v ∧
        dyadicStart v + dyadicWidth v ≤ dyadicStart u + dyadicWidth u := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [dyadicStart_append, dyadicWidth_append]
    have hw : 0 ≤ dyadicWidth u := (dyadicWidth_pos u).le
    have h0 : 0 ≤ dyadicStart t := dyadicStart_nonneg t
    have h1 : dyadicStart t + dyadicWidth t ≤ 1 := dyadicStart_add_width_le_one t
    refine ⟨le_add_of_nonneg_right (mul_nonneg hw h0), ?_⟩
    nlinarith
  · induction u generalizing v with
    | nil => intro _; exact List.nil_prefix
    | cons a u' ih =>
      intro ⟨hlo, hhi⟩
      cases v with
      | nil =>
        simp only [dyadicStart_nil, dyadicWidth_nil, dyadicStart_cons, dyadicWidth_cons] at hlo hhi
        have hua : 0 ≤ dyadicStart u' := dyadicStart_nonneg u'
        have hw : 0 < dyadicWidth u' := dyadicWidth_pos u'
        have hu1 : dyadicStart u' + dyadicWidth u' ≤ 1 := dyadicStart_add_width_le_one u'
        cases a <;> simp at hlo hhi <;> linarith
      | cons b v' =>
        simp only [dyadicStart_cons, dyadicWidth_cons] at hlo hhi
        have hua : 0 ≤ dyadicStart u' := dyadicStart_nonneg u'
        have hva : 0 ≤ dyadicStart v' := dyadicStart_nonneg v'
        have hwu : 0 < dyadicWidth u' := dyadicWidth_pos u'
        have hwv : 0 < dyadicWidth v' := dyadicWidth_pos v'
        have hu1 : dyadicStart u' + dyadicWidth u' ≤ 1 := dyadicStart_add_width_le_one u'
        have hv1 : dyadicStart v' + dyadicWidth v' ≤ 1 := dyadicStart_add_width_le_one v'
        cases a <;> cases b
        · have ih' := ih v' ⟨by linarith, by linarith⟩
          exact List.cons_prefix_cons.mpr ⟨rfl, ih'⟩
        · simp at hlo hhi
          linarith
        · simp at hlo hhi
          linarith
        · simp at hlo hhi
          have ih' := ih v' ⟨by linarith, by linarith⟩
          exact List.cons_prefix_cons.mpr ⟨rfl, ih'⟩

private lemma dyadic_le_of_not_prefix_lt :
    ∀ {u v : List Bool}, ¬ (u <+: v) → ¬ (v <+: u) → u < v →
      dyadicStart u + dyadicWidth u ≤ dyadicStart v
  | [], _, h1, _, _ => absurd List.nil_prefix h1
  | _ :: _, [], _, h2, _ => absurd List.nil_prefix h2
  | a :: u', b :: v', h1, h2, huv => by
    have hlex : List.Lex (· < ·) (a :: u') (b :: v') := huv
    cases a <;> cases b
    · have h1' : ¬ (u' <+: v') := fun ⟨t, ht⟩ ↦ h1 ⟨t, by simpa using congrArg (false :: ·) ht⟩
      have h2' : ¬ (v' <+: u') := fun ⟨t, ht⟩ ↦ h2 ⟨t, by simpa using congrArg (false :: ·) ht⟩
      have ih := dyadic_le_of_not_prefix_lt h1' h2' (List.lex_cons_iff.mp hlex)
      simp only [dyadicStart_cons, dyadicWidth_cons]
      linarith
    · simp only [dyadicStart_cons, dyadicWidth_cons, ↓reduceIte, Bool.false_eq_true]
      have hu1 : dyadicStart u' + dyadicWidth u' ≤ 1 := dyadicStart_add_width_le_one u'
      have hv0 : 0 ≤ dyadicStart v' := dyadicStart_nonneg v'
      linarith
    · cases hlex with
      | rel h => cases h
    · have h1' : ¬ (u' <+: v') := fun ⟨t, ht⟩ ↦ h1 ⟨t, by simpa using congrArg (true :: ·) ht⟩
      have h2' : ¬ (v' <+: u') := fun ⟨t, ht⟩ ↦ h2 ⟨t, by simpa using congrArg (true :: ·) ht⟩
      have ih := dyadic_le_of_not_prefix_lt h1' h2' (List.lex_cons_iff.mp hlex)
      simp only [dyadicStart_cons, dyadicWidth_cons]
      linarith

/-- On prefix-incomparable words, lexicographic order is equivalent to dyadic interval ordering. -/
theorem not_prefix_lt_iff_dyadic_le {u v : List Bool} (h1 : ¬ (u <+: v)) (h2 : ¬ (v <+: u)) :
    u < v ↔ dyadicStart u + dyadicWidth u ≤ dyadicStart v := by
  refine ⟨dyadic_le_of_not_prefix_lt h1 h2, fun hle ↦ ?_⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact huv
  · linarith [dyadicWidth_pos u]
  · have hvu' := dyadic_le_of_not_prefix_lt h2 h1 hvu
    linarith [dyadicWidth_pos u, dyadicWidth_pos v]

/-- A nonempty binary code `c : X → List Bool` is alphabetic if and only if its dyadic intervals
are strictly ordered from left to right. -/
theorem isAlphabeticCode_iff_dyadic [LinearOrder X] {c : X → List Bool} :
    IsAlphabeticCode c ↔
      (∀ x : X, c x ≠ []) ∧
        ∀ ⦃x₁ x₂ : X⦄, x₁ < x₂ → dyadicStart (c x₁) + dyadicWidth (c x₁) ≤ dyadicStart (c x₂) := by
  rw [isAlphabeticCode_iff_forall_prefix]
  constructor
  · rintro ⟨hne, hmono, hpf⟩
    refine ⟨hne, fun x₁ x₂ hlt ↦ ?_⟩
    have h1 : ¬ (c x₁ <+: c x₂) := fun hp ↦ hlt.ne (hpf x₁ x₂ hp)
    have h2 : ¬ (c x₂ <+: c x₁) := fun hp ↦ hlt.ne (hpf x₂ x₁ hp).symm
    exact (not_prefix_lt_iff_dyadic_le h1 h2).mp (hmono hlt)
  · rintro ⟨hne, hdy⟩
    have hnot_pre : ∀ x₁ x₂ : X, x₁ < x₂ → ¬ (c x₁ <+: c x₂) ∧ ¬ (c x₂ <+: c x₁) := by
      intro x₁ x₂ hlt
      have h12 := hdy hlt
      have hw₁ := dyadicWidth_pos (c x₁)
      have hw₂ := dyadicWidth_pos (c x₂)
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨_, hhi⟩ := (prefix_iff_dyadic_subset (c x₁) (c x₂)).mp hp
        linarith
      · obtain ⟨hlo, _⟩ := (prefix_iff_dyadic_subset (c x₂) (c x₁)).mp hp
        linarith
    refine ⟨hne, fun x₁ x₂ hlt ↦ ?_, fun x₁ x₂ hp ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hnot_pre x₁ x₂ hlt
      exact (not_prefix_lt_iff_dyadic_le h1 h2).mpr (hdy hlt)
    · rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
      · exact absurd hp (hnot_pre x₁ x₂ hlt).1
      · rfl
      · exact absurd hp (hnot_pre x₂ x₁ hgt).2

/-- Realization of ordered disjoint dyadic intervals of widths $2^{-\ell_i}$ by big-endian binary
words `PaperLib.Nat.binWord (ℓ i) (k i)` forming an alphabetic code. -/
theorem isAlphabeticCode_binWord_of_intervals {n : ℕ} (ℓ k : Fin n → ℕ)
    (hpos : ∀ i : Fin n, 1 ≤ ℓ i) (hlt : ∀ i : Fin n, k i < 2 ^ ℓ i)
    (hord : ∀ ⦃i j : Fin n⦄, i < j →
      ((k i : ℝ) + 1) / (2 : ℝ) ^ ℓ i ≤ (k j : ℝ) / (2 : ℝ) ^ ℓ j) :
    IsAlphabeticCode (fun i : Fin n ↦ PaperLib.Nat.binWord (ℓ i) (k i)) ∧
      ∀ i : Fin n, (PaperLib.Nat.binWord (ℓ i) (k i)).length = ℓ i := by
  refine ⟨isAlphabeticCode_iff_dyadic.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun i ↦ PaperLib.Nat.length_binWord _ _⟩
  · intro heq
    have hlen := congrArg List.length heq
    rw [PaperLib.Nat.length_binWord, List.length_nil] at hlen
    have := hpos i
    omega
  · rw [dyadicStart_binWord (hlt i), dyadicWidth_binWord, dyadicStart_binWord (hlt j),
      one_div_pow, ← add_div]
    exact hord hij

end DyadicIntervals

/-! ### Monotone Kraft-feasible length profiles -/

section MonotoneLengths

private theorem exists_isAlphabeticCode_of_monotone_aux {n : ℕ} (ℓ : Fin n → ℕ)
    (hmono : Monotone ℓ) (hpos : ∀ i : Fin n, 1 ≤ ℓ i)
    (hKraft : ∑ i : Fin n, (1 / (2 : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : Fin n → List Bool, IsAlphabeticCode c ∧ ∀ i : Fin n, (c i).length = ℓ i := by
  let Lmax : ℕ := Finset.univ.sup ℓ
  have hLmax : ∀ i : Fin n, ℓ i ≤ Lmax := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hsum_nat : ∑ i : Fin n, 2 ^ (Lmax - ℓ i) ≤ 2 ^ Lmax := by
    have hmul := mul_le_mul_of_nonneg_left hKraft (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) Lmax)
    rw [mul_one, Finset.mul_sum] at hmul
    have hterm : ∀ i : Fin n, (2 : ℝ) ^ Lmax * (1 / (2 : ℝ)) ^ ℓ i =
        ((2 ^ (Lmax - ℓ i) : ℕ) : ℝ) := fun i ↦ by
      rw [Nat.cast_pow, Nat.cast_ofNat,
        show Lmax = Lmax - ℓ i + ℓ i from (Nat.sub_add_cancel (hLmax i)).symm,
        pow_add, mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
        one_pow, mul_one, Nat.add_sub_cancel]
    simp_rw [hterm] at hmul
    exact_mod_cast hmul
  let N : Fin n → ℕ := fun i ↦ ∑ j ∈ Finset.Iio i, 2 ^ (ℓ i - ℓ j)
  have hN_scale : ∀ (i : Fin n) (M : ℕ), ℓ i ≤ M →
      (N i + 1) * 2 ^ (M - ℓ i) = ∑ j ∈ Finset.Iic i, 2 ^ (M - ℓ j) := by
    intro i M hiM
    have hins : insert i (Finset.Iio i) = Finset.Iic i := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_Iic, le_iff_eq_or_lt]
    rw [add_mul, one_mul, Finset.sum_mul, ← hins, Finset.sum_insert (by simp), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : ℓ j ≤ ℓ i := hmono (Finset.mem_Iio.mp hj).le
    rw [← pow_add, show ℓ i - ℓ j + (M - ℓ i) = M - ℓ j by omega]
  have hN_lt : ∀ i : Fin n, N i < 2 ^ ℓ i := fun i ↦ by
    have hle1 : (N i + 1) * 2 ^ (Lmax - ℓ i) ≤ 2 ^ Lmax :=
      (hN_scale i Lmax (hLmax i)).trans_le <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hsum_nat
    have hle2 : (N i + 1) * 2 ^ (Lmax - ℓ i) ≤ 2 ^ ℓ i * 2 ^ (Lmax - ℓ i) := by
      simpa [← pow_add, Nat.add_sub_of_le (hLmax i)] using hle1
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hle2 (pow_pos (by omega) _))
  have hord : ∀ ⦃i j : Fin n⦄, i < j →
      ((N i : ℝ) + 1) / (2 : ℝ) ^ ℓ i ≤ (N j : ℝ) / (2 : ℝ) ^ ℓ j := by
    intro i j hij
    have hsub : Finset.Iic i ⊆ Finset.Iio j := fun x hx ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hx).trans_lt hij)
    have hle_nat : (N i + 1) * 2 ^ (ℓ j - ℓ i) ≤ N j :=
      (hN_scale i (ℓ j) (hmono hij.le)).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    have hle_real : ((N i : ℝ) + 1) * (2 : ℝ) ^ (ℓ j - ℓ i) ≤ (N j : ℝ) := by
      exact_mod_cast hle_nat
    have hsplit : (2 : ℝ) ^ ℓ j = (2 : ℝ) ^ (ℓ j - ℓ i) * (2 : ℝ) ^ ℓ i := by
      rw [← pow_add, Nat.sub_add_cancel (hmono hij.le)]
    rw [div_le_div_iff₀ (by positivity) (by positivity), hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle_real (by positivity)
  exact ⟨fun i ↦ PaperLib.Nat.binWord (ℓ i) (N i),
    isAlphabeticCode_binWord_of_intervals ℓ N hpos hN_lt hord⟩

/-- Any nondecreasing positive codeword-length profile on `Fin n` satisfying Kraft's inequality is
realizable by an alphabetic binary code. -/
theorem exists_isAlphabeticCode_of_monotone_sum_le_one {n : ℕ} {ℓ : Fin n → ℕ}
    (hmono : Monotone ℓ) (hpos : ∀ i : Fin n, 1 ≤ ℓ i)
    (hKraft : ∑ i : Fin n, (1 / (2 : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : Fin n → List Bool, IsAlphabeticCode c ∧ ∀ i : Fin n, (c i).length = ℓ i :=
  exists_isAlphabeticCode_of_monotone_aux ℓ hmono hpos hKraft

/-- Any nonincreasing positive codeword-length profile on `Fin n` satisfying Kraft's inequality is
realizable by an alphabetic binary code. -/
theorem exists_isAlphabeticCode_of_antitone_sum_le_one {n : ℕ} {ℓ : Fin n → ℕ}
    (hanti : Antitone ℓ) (hpos : ∀ i : Fin n, 1 ≤ ℓ i)
    (hKraft : ∑ i : Fin n, (1 / (2 : ℝ)) ^ ℓ i ≤ 1) :
    ∃ c : Fin n → List Bool, IsAlphabeticCode c ∧ ∀ i : Fin n, (c i).length = ℓ i := by
  let rev : Fin n ≃ Fin n :=
    { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  let ℓ' : Fin n → ℕ := ℓ ∘ rev
  have hmono' : Monotone ℓ' := fun i j hij ↦ hanti (show rev j ≤ rev i by
    simp only [Fin.le_def, rev, Equiv.coe_fn_mk] at hij ⊢; omega)
  have hpos' : ∀ i : Fin n, 1 ≤ ℓ' i := fun i ↦ hpos (rev i)
  have hKraft' : ∑ i : Fin n, (1 / (2 : ℝ)) ^ ℓ' i ≤ 1 := by
    dsimp only [ℓ', Function.comp_def]
    rwa [rev.sum_comp (fun j ↦ (1 / (2 : ℝ)) ^ ℓ j)]
  obtain ⟨c', hc', hlen'⟩ := exists_isAlphabeticCode_of_monotone_aux ℓ' hmono' hpos' hKraft'
  refine ⟨IsAlphabeticCode.reverseNot c', hc'.isAlphabeticCode_reverseNot, fun i ↦ ?_⟩
  rw [IsAlphabeticCode.length_reverseNot, hlen']
  simp [ℓ', rev, Nat.sub_sub_self (by omega : i.val ≤ n - 1)]

end MonotoneLengths

/-! ### Full leaf-labeled binary trees and contraction -/

section LeafBinaryTrees

/-- A full binary tree storing labels of type `α` at its leaves. -/
inductive LeafBinaryTree (α : Type*)
  | leaf (val : α) : LeafBinaryTree α
  | node (left right : LeafBinaryTree α) : LeafBinaryTree α
  deriving DecidableEq, Repr

namespace LeafBinaryTree

variable {α : Type*}

/-- Left-to-right list of leaf labels in a `LeafBinaryTree α`. -/
def leaves : LeafBinaryTree α → List α
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-- Leaves of a singleton tree. -/
@[simp, grind =] lemma leaves_leaf (a : α) : (leaf a).leaves = [a] := (rfl)

/-- Leaves of a branch node. -/
@[simp, grind =] lemma leaves_node (l r : LeafBinaryTree α) :
    (node l r).leaves = l.leaves ++ r.leaves := (rfl)

/-- The leaf list of any `LeafBinaryTree` is nonempty. -/
lemma leaves_ne_nil : ∀ t : LeafBinaryTree α, t.leaves ≠ []
  | leaf _ => List.cons_ne_nil _ _
  | node l _ => by simp [leaves_ne_nil l]

/-- Every `LeafBinaryTree` has at least one leaf. -/
lemma zero_lt_leaves_length (t : LeafBinaryTree α) : 0 < t.leaves.length :=
  List.length_pos_of_ne_nil t.leaves_ne_nil

/-- Left-to-right list of `(leaf label, binary path)` pairs in a `LeafBinaryTree α`, encoding
left edges by `false` and right edges by `true`. -/
def codePairs : LeafBinaryTree α → List (α × List Bool)
  | leaf a => [(a, [])]
  | node l r =>
    l.codePairs.map (fun p ↦ (p.1, false :: p.2)) ++
      r.codePairs.map (fun p ↦ (p.1, true :: p.2))

/-- Code pairs of a leaf. -/
@[simp, grind =] lemma codePairs_leaf (a : α) : (leaf a).codePairs = [(a, [])] := (rfl)

/-- Code pairs of an internal node. -/
@[simp, grind =] lemma codePairs_node (l r : LeafBinaryTree α) :
    (node l r).codePairs =
      l.codePairs.map (fun p ↦ (p.1, false :: p.2)) ++
        r.codePairs.map (fun p ↦ (p.1, true :: p.2)) := (rfl)

/-- Projecting `codePairs` onto the first coordinate recovers `leaves`. -/
@[simp] lemma map_fst_codePairs (t : LeafBinaryTree α) :
    t.codePairs.map Prod.fst = t.leaves := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp [codePairs_node, leaves_node, List.map_map, Function.comp_def, ihl, ihr]

/-- Total leaf weight $\sum_{a \in \text{leaves}(t)} w(a)$ of a `LeafBinaryTree α`. -/
def weightSum (w : α → ℝ) : LeafBinaryTree α → ℝ
  | leaf a => w a
  | node l r => l.weightSum w + r.weightSum w

/-- Weight sum of a leaf. -/
@[simp, grind =] lemma weightSum_leaf (w : α → ℝ) (a : α) : (leaf a).weightSum w = w a := (rfl)

/-- Weight sum of an internal node. -/
@[simp, grind =] lemma weightSum_node (w : α → ℝ) (l r : LeafBinaryTree α) :
    (node l r).weightSum w = l.weightSum w + r.weightSum w := (rfl)

/-- Weight sum equals the list sum of `w` over `t.leaves`. -/
lemma weightSum_eq_sum_leaves (w : α → ℝ) (t : LeafBinaryTree α) :
    t.weightSum w = (t.leaves.map w).sum := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr => simp [ihl, ihr]

/-- Weighted external path length $\sum_{a} w(a) \cdot \mathrm{depth}(a)$ of a `LeafBinaryTree α`.
-/
def weightedPathLength (w : α → ℝ) : LeafBinaryTree α → ℝ
  | leaf _ => 0
  | node l r => l.weightSum w + r.weightSum w + l.weightedPathLength w + r.weightedPathLength w

/-- Weighted path length of a leaf is zero. -/
@[simp, grind =] lemma weightedPathLength_leaf (w : α → ℝ) (a : α) :
    (leaf a).weightedPathLength w = 0 := (rfl)

/-- Weighted path length of an internal node. -/
@[simp, grind =] lemma weightedPathLength_node (w : α → ℝ) (l r : LeafBinaryTree α) :
    (node l r).weightedPathLength w =
      l.weightSum w + r.weightSum w + l.weightedPathLength w + r.weightedPathLength w := (rfl)

/-- Weighted path length equals the sum of `w a * path.length` over `t.codePairs`. -/
theorem weightedPathLength_eq_sum_codePairs (w : α → ℝ) (t : LeafBinaryTree α) :
    t.weightedPathLength w = (t.codePairs.map fun p ↦ w p.1 * (p.2.length : ℝ)).sum := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    have hmap : ∀ (s : LeafBinaryTree α) (b : Bool),
        ((s.codePairs.map fun p ↦ (p.1, b :: p.2)).map fun p ↦ w p.1 * (p.2.length : ℝ)).sum =
          (s.codePairs.map fun p ↦ w p.1).sum +
            (s.codePairs.map fun p ↦ w p.1 * (p.2.length : ℝ)).sum := by
      intro s b
      simp only [List.map_map, Function.comp_def, List.length_cons, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one]
      clear ihl ihr
      induction s.codePairs with
      | nil => simp
      | cons hd tl iht => simp [iht]; ring
    have hsum_fst : ∀ s : LeafBinaryTree α, (s.codePairs.map fun p ↦ w p.1).sum = s.weightSum w :=
      fun s ↦ by
        rw [weightSum_eq_sum_leaves, ← map_fst_codePairs s, List.map_map]
        rfl
    rw [weightedPathLength_node, codePairs_node, List.map_append, List.sum_append,
      hmap l false, hmap r true, hsum_fst l, hsum_fst r, ihl, ihr]
    ring

/-- Every binary path recorded in `t.codePairs` has length at most `t.leaves.length - 1`. -/
theorem length_le_leaves_length_sub_one :
    ∀ (t : LeafBinaryTree α) {a : α} {w : List Bool},
      (a, w) ∈ t.codePairs → w.length ≤ t.leaves.length - 1
  | leaf x, a, w, h => by
    simp only [codePairs_leaf, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | node l r, a, w, h => by
    simp only [codePairs_node, List.mem_append, List.mem_map, Prod.exists] at h
    have hl := l.zero_lt_leaves_length
    have hr := r.zero_lt_leaves_length
    rcases h with ⟨x, u, hu, hEq⟩ | ⟨x, u, hu, hEq⟩
    · have hlen := congrArg Prod.snd hEq
      dsimp at hlen
      have ih := length_le_leaves_length_sub_one l hu
      rw [leaves_node, List.length_append, ← hlen, List.length_cons]
      omega
    · have hlen := congrArg Prod.snd hEq
      dsimp at hlen
      have ih := length_le_leaves_length_sub_one r hu
      rw [leaves_node, List.length_append, ← hlen, List.length_cons]
      omega

/-- Codeword assigned to `a : α` by looking up `a` in `t.codePairs` (defaulting to `[]` if `a` is
not a leaf of `t`). -/
def toCode [DecidableEq α] (t : LeafBinaryTree α) (a : α) : List Bool :=
  match t.codePairs.find? fun p ↦ p.1 == a with
  | some p => p.2
  | none => []

/-- Definitional unfolding of `LeafBinaryTree.toCode`. -/
lemma toCode_def [DecidableEq α] (t : LeafBinaryTree α) (a : α) :
    t.toCode a =
      match t.codePairs.find? fun p ↦ p.1 == a with
      | some p => p.2
      | none => [] := (rfl)

private lemma codePairs_pairwise_lex_and_prefix :
    ∀ t : LeafBinaryTree α,
      t.codePairs.Pairwise fun p q ↦ p.2 < q.2 ∧ ¬ (p.2 <+: q.2) ∧ ¬ (q.2 <+: p.2)
  | leaf _ => by simp [codePairs_leaf]
  | node l r => by
    have ihl := codePairs_pairwise_lex_and_prefix l
    have ihr := codePairs_pairwise_lex_and_prefix r
    rw [codePairs_node, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine ihl.map _ fun p q ⟨hlt, hp1, hp2⟩ ↦ ⟨?_, ?_, ?_⟩
      · exact List.Lex.cons (by exact hlt)
      · intro ⟨s, hs⟩
        exact hp1 ⟨s, by simpa using hs⟩
      · intro ⟨s, hs⟩
        exact hp2 ⟨s, by simpa using hs⟩
    · refine ihr.map _ fun p q ⟨hlt, hp1, hp2⟩ ↦ ⟨?_, ?_, ?_⟩
      · exact List.Lex.cons (by exact hlt)
      · intro ⟨s, hs⟩
        exact hp1 ⟨s, by simpa using hs⟩
      · intro ⟨s, hs⟩
        exact hp2 ⟨s, by simpa using hs⟩
    · intro p hp q hq
      simp only [List.mem_map] at hp hq
      rcases hp with ⟨p', _, rfl⟩
      rcases hq with ⟨q', _, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · exact List.Lex.rel (by decide)
      · intro ⟨s, hs⟩
        simp at hs
      · intro ⟨s, hs⟩
        simp at hs

private lemma nodup_map_fst_eq {β : Type*} :
    ∀ {l : List (α × β)} {p q : α × β}, (l.map Prod.fst).Nodup → p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => by simp at hp
  | hd :: tl, p, q, hnd, hp, hq, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exfalso; exact hnd.1 (heq ▸ List.mem_map_of_mem hq')
    · exfalso; exact hnd.1 (heq.symm ▸ List.mem_map_of_mem hp')
    · exact nodup_map_fst_eq hnd.2 hp' hq' heq

/-- If `t.leaves` has no duplicates and `(a, w) ∈ t.codePairs`, then `t.toCode a = w`. -/
lemma toCode_eq_of_mem_codePairs [DecidableEq α] {t : LeafBinaryTree α}
    (hnodup : t.leaves.Nodup) {a : α} {w : List Bool} (hmem : (a, w) ∈ t.codePairs) :
    t.toCode a = w := by
  have hnd : (t.codePairs.map Prod.fst).Nodup := by simpa [map_fst_codePairs] using hnodup
  rw [toCode_def]
  cases hfind : t.codePairs.find? (fun p ↦ p.1 == a) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind (a, w) hmem
    simp at hnone
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_pred := List.find?_some hfind
    have hpa : p.1 = a := by simpa using hp_pred
    have heq := nodup_map_fst_eq hnd hp_mem hmem hpa
    rw [heq]

/-- For every `a ∈ t.leaves`, `(a, t.toCode a) ∈ t.codePairs`. -/
lemma toCode_mem_codePairs [DecidableEq α] {t : LeafBinaryTree α} {a : α}
    (ha : a ∈ t.leaves) : (a, t.toCode a) ∈ t.codePairs := by
  rw [← map_fst_codePairs] at ha
  obtain ⟨⟨b, w⟩, hbw, hba⟩ := List.mem_map.mp ha
  dsimp at hba
  subst hba
  rw [toCode_def]
  cases hfind : t.codePairs.find? (fun p ↦ p.1 == b) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind (b, w) hbw
    simp at hnone
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hpb : p.1 = b := by simpa using List.find?_some hfind
    rwa [← hpb]

private lemma codePairs_length_of_finRange {n : ℕ} {t : LeafBinaryTree (Fin n)}
    (ht : t.leaves = List.finRange n) : t.codePairs.length = n := by
  rw [← List.length_map (f := Prod.fst), t.map_fst_codePairs, ht, List.length_finRange]

/-- When `t : LeafBinaryTree (Fin n)` has leaves `List.finRange n`, `t.codePairs` at index
`k : Fin n` equals `(k, t.toCode k)`. -/
lemma codePairs_getElem_eq_toCode {n : ℕ} {t : LeafBinaryTree (Fin n)}
    (ht : t.leaves = List.finRange n) (k : Fin n)
    (hk : k.val < t.codePairs.length := by
      rw [codePairs_length_of_finRange ht]; exact k.isLt) :
    t.codePairs[k.val] = (k, t.toCode k) := by
  have hfst : (t.codePairs[k.val]).1 = k := by
    have hmap := congrArg (fun l : List (Fin n) ↦ l[k.val]?) (t.map_fst_codePairs.trans ht)
    have h1 : (t.codePairs.map Prod.fst)[k.val]? = some (t.codePairs[k.val]).1 := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
    have h2 : (List.finRange n)[k.val]? = some k := by
      rw [List.getElem?_eq_getElem (by simp : k.val < (List.finRange n).length)]
      simp
    rw [h1, h2] at hmap
    exact Option.some.inj hmap
  have hmem : t.codePairs[k.val] ∈ t.codePairs := List.getElem_mem hk
  have hpair : t.codePairs[k.val] = (k, (t.codePairs[k.val]).2) := Prod.ext hfst rfl
  have hmem' : (k, (t.codePairs[k.val]).2) ∈ t.codePairs := hpair ▸ hmem
  have hnodup : t.leaves.Nodup := ht ▸ List.nodup_finRange n
  have hval := toCode_eq_of_mem_codePairs hnodup hmem'
  exact Prod.ext hfst hval.symm

/-- If `t : LeafBinaryTree (Fin n)` has `t.leaves = List.finRange n` and `2 ≤ n`, then `t.toCode`
is an alphabetic code. -/
theorem isAlphabeticCode_toCode {n : ℕ} (hn : 2 ≤ n) {t : LeafBinaryTree (Fin n)}
    (ht : t.leaves = List.finRange n) : IsAlphabeticCode t.toCode := by
  have hlen : t.codePairs.length = n := codePairs_length_of_finRange ht
  have hnodup : t.leaves.Nodup := ht ▸ List.nodup_finRange n
  have hne : ∀ i : Fin n, t.toCode i ≠ [] := by
    intro i heq
    cases t with
    | leaf a =>
      have hl := congrArg List.length ht
      simp only [leaves_leaf, List.length_singleton, List.length_finRange] at hl
      omega
    | node l r =>
      have hm := toCode_mem_codePairs (ht ▸ List.mem_finRange i)
      rw [heq, codePairs_node] at hm
      simp at hm
  have hpw := List.pairwise_iff_getElem.mp (codePairs_pairwise_lex_and_prefix t)
  rw [isAlphabeticCode_iff_forall_prefix]
  refine ⟨hne, fun i j hij ↦ ?_, fun i j hpre ↦ ?_⟩
  · have hi_lt : i.val < t.codePairs.length := by omega
    have hj_lt : j.val < t.codePairs.length := by omega
    have hrel := hpw i.val j.val hi_lt hj_lt hij
    rw [codePairs_getElem_eq_toCode ht i hi_lt, codePairs_getElem_eq_toCode ht j hj_lt] at hrel
    exact hrel.1
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_lt : i.val < t.codePairs.length := by omega
      have hj_lt : j.val < t.codePairs.length := by omega
      have hrel := hpw i.val j.val hi_lt hj_lt hij
      rw [codePairs_getElem_eq_toCode ht i hi_lt, codePairs_getElem_eq_toCode ht j hj_lt] at hrel
      exact absurd hpre hrel.2.1
    · rfl
    · have hi_lt : i.val < t.codePairs.length := by omega
      have hj_lt : j.val < t.codePairs.length := by omega
      have hrel := hpw j.val i.val hj_lt hi_lt hji
      rw [codePairs_getElem_eq_toCode ht j hj_lt, codePairs_getElem_eq_toCode ht i hi_lt] at hrel
      exact absurd hpre hrel.2.2

/-- Every codeword length of `t.toCode` is at most `n - 1`. -/
theorem length_toCode_le_pred {n : ℕ} {t : LeafBinaryTree (Fin n)}
    (ht : t.leaves = List.finRange n) (i : Fin n) :
    (t.toCode i).length ≤ n - 1 := by
  have hmem : (i, t.toCode i) ∈ t.codePairs := toCode_mem_codePairs (ht ▸ List.mem_finRange i)
  have hle := length_le_leaves_length_sub_one t hmem
  rwa [ht, List.length_finRange] at hle

/-- Expected codeword length of `t.toCode` under `p : PMF (Fin n)` equals
`t.weightedPathLength (fun i ↦ (p i).toReal)`. -/
theorem expectedCodeLength_toCode {n : ℕ} (p : PMF (Fin n)) {t : LeafBinaryTree (Fin n)}
    (ht : t.leaves = List.finRange n) :
    expectedCodeLength p (fun i ↦ (t.toCode i).length) =
      t.weightedPathLength (fun i ↦ (p i).toReal) := by
  rw [expectedCodeLength_def, weightedPathLength_eq_sum_codePairs]
  have hlen : t.codePairs.length = n := codePairs_length_of_finRange ht
  let f : Fin n → ℝ := fun i ↦ (p i).toReal * ((t.toCode i).length : ℝ)
  have hmap : (t.codePairs.map fun q ↦ (p q.1).toReal * (q.2.length : ℝ)) = List.ofFn f := by
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
    have hk_n : k < n := by simpa using hk2
    have hget := codePairs_getElem_eq_toCode ht ⟨k, hk_n⟩ (by omega)
    simp [f, hget]
  rw [hmap, List.sum_ofFn]

end LeafBinaryTree

private theorem exists_leafBinaryTree_of_dyadic_aux :
    ∀ (S : ℕ) (len : ℕ), 1 ≤ len → ∀ (α : Type*) (off : Fin len → α) (w : Fin len → List Bool),
      (∑ i : Fin len, (w i).length) = S →
      (∀ ⦃i j : Fin len⦄, i < j → dyadicStart (w i) + dyadicWidth (w i) ≤ dyadicStart (w j)) →
      ∃ t : LeafBinaryTree α, t.leaves = List.ofFn off ∧
        ∀ i : Fin len, ∃ u : List Bool, (off i, u) ∈ t.codePairs ∧ u.length ≤ (w i).length := by
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro len hlen α off w hS hdy
    rcases Nat.eq_or_lt_of_le hlen with rfl | hlen2
    · refine ⟨LeafBinaryTree.leaf (off 0), by simp, fun i ↦ ⟨[], ?_, Nat.zero_le _⟩⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp
    · have hne : ∀ i : Fin len, w i ≠ [] := by
        intro i heq
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq] at heq
          have hlt : (⟨0, by omega⟩ : Fin len) < ⟨1, by omega⟩ := by simp
          have h12 := hdy hlt
          have h0w : dyadicStart (w ⟨0, by omega⟩) + dyadicWidth (w ⟨0, by omega⟩) = 1 := by
            simp [heq]
          have hhi := dyadicStart_add_width_le_one (w ⟨1, by omega⟩)
          have hw := dyadicWidth_pos (w ⟨1, by omega⟩)
          linarith
        · have h0lt : (⟨0, by omega⟩ : Fin len) < i := by
            simp only [Fin.lt_def]; omega
          have h12 := hdy h0lt
          have h0nn := dyadicStart_nonneg (w ⟨0, by omega⟩)
          have hw0 := dyadicWidth_pos (w ⟨0, by omega⟩)
          simp [heq] at h12
          linarith
      have hhead : ∀ i : Fin len, ∃ b u, w i = b :: u := fun i ↦
        List.exists_cons_of_ne_nil (hne i)
      let headB : Fin len → Bool := fun i ↦ (w i).head (hne i)
      have hmonoB : Monotone headB := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have h12 := hdy hlt
          obtain ⟨b₁, u₁, hw₁⟩ := hhead i
          obtain ⟨b₂, u₂, hw₂⟩ := hhead j
          have hb₁ : headB i = b₁ := by simp [headB, hw₁]
          have hb₂ : headB j = b₂ := by simp [headB, hw₂]
          rw [hb₁, hb₂]
          cases b₁ <;> cases b₂
          · exact le_rfl
          · decide
          · rw [hw₁, hw₂] at h12
            simp only [dyadicStart_cons, dyadicWidth_cons, ↓reduceIte, Bool.false_eq_true] at h12
            have hu₁ : 0 ≤ dyadicStart u₁ := dyadicStart_nonneg u₁
            have hw₁p : 0 < dyadicWidth u₁ := dyadicWidth_pos u₁
            have hu₂ : dyadicStart u₂ + dyadicWidth u₂ ≤ 1 := dyadicStart_add_width_le_one u₂
            have hw₂p : 0 < dyadicWidth u₂ := dyadicWidth_pos u₂
            linarith
          · exact le_rfl
      have htail_dy : ∀ ⦃i j : Fin len⦄, i < j → headB i = headB j →
          dyadicStart (w i).tail + dyadicWidth (w i).tail ≤ dyadicStart (w j).tail := by
        intro i j hij heq
        have h12 := hdy hij
        obtain ⟨b₁, u₁, hw₁⟩ := hhead i
        obtain ⟨b₂, u₂, hw₂⟩ := hhead j
        have hb : b₁ = b₂ := by
          have := heq
          simpa [headB, hw₁, hw₂] using this
        subst hb
        rw [hw₁, hw₂] at h12 ⊢
        simp only [List.tail_cons, dyadicStart_cons, dyadicWidth_cons] at h12 ⊢
        linarith
      have hS_pos : len ≤ S := by
        rw [← hS]
        have h1 : ∀ i : Fin len, 1 ≤ (w i).length := fun i ↦
          List.length_pos_of_ne_nil (hne i)
        calc
          len = ∑ _i : Fin len, 1 := by simp
          _ ≤ ∑ i : Fin len, (w i).length := Finset.sum_le_sum fun i _ ↦ h1 i
      by_cases hall : ∀ i j : Fin len, headB i = headB j
      · let w' : Fin len → List Bool := fun i ↦ (w i).tail
        let S' := ∑ i : Fin len, (w' i).length
        have hS'_lt : S' < S := by
          have hlen_tail : ∀ i : Fin len, (w' i).length + 1 = (w i).length := fun i ↦ by
            obtain ⟨b, u, hw⟩ := hhead i
            simp [w', hw]
          have hsum : S' + len = S := by
            calc
              S' + len = (∑ i : Fin len, (w' i).length) + ∑ _i : Fin len, 1 := by simp [S']
              _ = ∑ i : Fin len, ((w' i).length + 1) := by rw [Finset.sum_add_distrib]
              _ = ∑ i : Fin len, (w i).length := Finset.sum_congr rfl fun i _ ↦ hlen_tail i
              _ = S := hS
          omega
        obtain ⟨t, ht_l, ht_c⟩ := ih S' hS'_lt len hlen α off w' rfl
          (fun i j hij ↦ htail_dy hij (hall i j))
        refine ⟨t, ht_l, fun i ↦ ?_⟩
        obtain ⟨u, hu, hlu⟩ := ht_c i
        have htail_le : (w' i).length ≤ (w i).length := by
          obtain ⟨b, u', hw⟩ := hhead i
          simp [w', hw]
        exact ⟨u, hu, hlu.trans htail_le⟩
      · push Not at hall
        obtain ⟨i₀, j₀, hne_b⟩ := hall
        have hex_true : ∃ i : Fin len, headB i = true := by
          by_cases hi0 : headB i₀ = true
          · exact ⟨i₀, hi0⟩
          · by_cases hj0 : headB j₀ = true
            · exact ⟨j₀, hj0⟩
            · have hiF : headB i₀ = false := Bool.eq_false_iff.mpr hi0
              have hjF : headB j₀ = false := Bool.eq_false_iff.mpr hj0
              exact False.elim (hne_b (hiF.trans hjF.symm))
        have hex_false : ∃ i : Fin len, headB i = false := by
          by_cases hi0 : headB i₀ = false
          · exact ⟨i₀, hi0⟩
          · by_cases hj0 : headB j₀ = false
            · exact ⟨j₀, hj0⟩
            · have hiT : headB i₀ = true := Bool.eq_true_of_not_eq_false hi0
              have hjT : headB j₀ = true := Bool.eq_true_of_not_eq_false hj0
              exact False.elim (hne_b (hiT.trans hjT.symm))
        let k : ℕ := (Finset.univ.filter fun i : Fin len ↦ headB i = false).card
        have hk_pos : 1 ≤ k := by
          obtain ⟨iF, hiF⟩ := hex_false
          exact Finset.card_pos.mpr ⟨iF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiF⟩⟩
        have hk_lt : k < len := by
          obtain ⟨iT, hiT⟩ := hex_true
          have hnot : iT ∉ Finset.univ.filter (fun i : Fin len ↦ headB i = false) := by
            simp [hiT]
          have hsub : Finset.univ.filter (fun i : Fin len ↦ headB i = false) ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun heq ↦ hnot (heq.symm ▸ Finset.mem_univ iT)⟩
          exact (Finset.card_lt_card hsub).trans_eq (Finset.card_fin len)
        have hsplitB : ∀ i : Fin len, headB i = false ↔ i.val < k := by
          let F := Finset.univ.filter (fun i : Fin len ↦ headB i = false)
          have hFk : F.card = k := rfl
          have hF_down : ∀ {a b : Fin len}, a ≤ b → b ∈ F → a ∈ F := by
            intro a b hab hb
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            exact le_antisymm (hb ▸ hmonoB hab) (Bool.false_le _)
          have hF_eq : ∀ i : Fin len, i ∈ F ↔ i.val < k := by
            intro i
            constructor
            · intro hi
              have hsub : Finset.Iic i ⊆ F := fun x hx ↦ hF_down (Finset.mem_Iic.mp hx) hi
              have hcard := Finset.card_le_card hsub
              have hIic : (Finset.Iic i).card = i.val + 1 := by
                have hfin : Finset.Iic i = (Finset.range (i.val + 1)).attachFin
                    (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) := by
                  ext x
                  simp only [Finset.mem_Iic, Finset.mem_attachFin, Finset.mem_range, Fin.le_def]
                  omega
                rw [hfin, Finset.card_attachFin, Finset.card_range]
              omega
            · intro hik
              by_contra hiF
              have hF_sub : F ⊆ Finset.Iio i := by
                intro x hx
                rw [Finset.mem_Iio]
                by_contra hix
                exact hiF (hF_down (not_lt.mp hix) hx)
              have hcard := Finset.card_le_card hF_sub
              have hIio : (Finset.Iio i).card = i.val := by
                have hfin : Finset.Iio i = (Finset.range i.val).attachFin
                    (fun m hm ↦ by rw [Finset.mem_range] at hm; omega) := by
                  ext x
                  simp only [Finset.mem_Iio, Finset.mem_attachFin, Finset.mem_range, Fin.lt_def]
                rw [hfin, Finset.card_attachFin, Finset.card_range]
              omega
          intro i
          simpa [F] using hF_eq i
        let offL : Fin k → α := fun i ↦ off ⟨i.val, by omega⟩
        let offR : Fin (len - k) → α := fun j ↦ off ⟨k + j.val, by omega⟩
        let wL : Fin k → List Bool := fun i ↦ (w ⟨i.val, by omega⟩).tail
        let wR : Fin (len - k) → List Bool := fun j ↦ (w ⟨k + j.val, by omega⟩).tail
        let SL := ∑ i : Fin k, (wL i).length
        let SR := ∑ j : Fin (len - k), (wR j).length
        have htail_le_self : ∀ u : List Bool, u.tail.length ≤ u.length := fun u ↦ by
          cases u <;> simp
        have hSL_lt : SL < S := by
          have h0_lt : (wL ⟨0, by omega⟩).length < (w ⟨0, by omega⟩).length := by
            obtain ⟨b, u, hw⟩ := hhead ⟨0, by omega⟩
            simp [wL, hw]
          let fL : Fin k → Fin len := fun i ↦ ⟨i.val, by omega⟩
          have hinj : Function.Injective fL := fun a b h ↦ by
            ext; exact congrArg (Fin.val : Fin len → ℕ) h
          have hlt1 : SL < ∑ i : Fin k, (w (fL i)).length :=
            Finset.sum_lt_sum (fun i _ ↦ htail_le_self _)
              ⟨⟨0, by omega⟩, Finset.mem_univ _, h0_lt⟩
          have hle2 : ∑ i : Fin k, (w (fL i)).length ≤ ∑ i : Fin len, (w i).length := by
            rw [← Finset.sum_image (f := fun i : Fin len ↦ (w i).length)
              (fun a _ b _ h ↦ hinj h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.zero_le _
          omega
        have hSR_lt : SR < S := by
          let fR : Fin (len - k) → Fin len := fun j ↦ ⟨k + j.val, by omega⟩
          have hinj : Function.Injective fR := fun a b h ↦ by
            ext; have := congrArg (Fin.val : Fin len → ℕ) h; dsimp [fR] at this; omega
          have h0_lt : (wR ⟨0, by omega⟩).length < (w (fR ⟨0, by omega⟩)).length := by
            obtain ⟨b, u, hw⟩ := hhead (fR ⟨0, by omega⟩)
            have hw' : wR ⟨0, by omega⟩ = u := by
              change (w ⟨k + 0, by omega⟩).tail = u
              have hfin : (⟨k + 0, by omega⟩ : Fin len) = fR ⟨0, by omega⟩ := rfl
              rw [hfin, hw]
              rfl
            rw [hw', hw]
            simp
          have hlt1 : SR < ∑ j : Fin (len - k), (w (fR j)).length :=
            Finset.sum_lt_sum (fun j _ ↦ htail_le_self _)
              ⟨⟨0, by omega⟩, Finset.mem_univ _, h0_lt⟩
          have hle2 : ∑ j : Fin (len - k), (w (fR j)).length ≤ ∑ i : Fin len, (w i).length := by
            rw [← Finset.sum_image (f := fun i : Fin len ↦ (w i).length)
              (fun a _ b _ h ↦ hinj h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.zero_le _
          omega
        obtain ⟨tL, htL_l, htL_c⟩ := ih SL hSL_lt k hk_pos α offL wL rfl fun i j hij ↦ by
          have hiF : headB ⟨i.val, by omega⟩ = false := (hsplitB _).mpr i.isLt
          have hjF : headB ⟨j.val, by omega⟩ = false := (hsplitB _).mpr j.isLt
          exact htail_dy (by simp only [Fin.lt_def]; exact hij) (hiF.trans hjF.symm)
        obtain ⟨tR, htR_l, htR_c⟩ :=
            ih SR hSR_lt (len - k) (by omega) α offR wR rfl fun i j hij ↦ by
          have hiT : headB ⟨k + i.val, by omega⟩ = true := by
            by_cases h : headB ⟨k + i.val, by omega⟩ = false
            · exfalso; have := (hsplitB _).mp h; dsimp at this; omega
            · exact Bool.eq_true_of_not_eq_false h
          have hjT : headB ⟨k + j.val, by omega⟩ = true := by
            by_cases h : headB ⟨k + j.val, by omega⟩ = false
            · exfalso; have := (hsplitB _).mp h; dsimp at this; omega
            · exact Bool.eq_true_of_not_eq_false h
          exact htail_dy (by simp only [Fin.lt_def]; omega) (hiT.trans hjT.symm)
        refine ⟨LeafBinaryTree.node tL tR, ?_, fun i ↦ ?_⟩
        · rw [LeafBinaryTree.leaves_node, htL_l, htR_l]
          refine List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ ?_
          rw [List.getElem_append]
          split_ifs with hm
          · simp only [List.length_ofFn] at hm
            simp only [List.getElem_ofFn, offL]
          · simp only [List.length_ofFn, not_lt] at hm
            simp only [List.length_ofFn, List.getElem_ofFn, offR]
            congr 1
            ext
            dsimp
            omega
        · by_cases hik : i.val < k
          · obtain ⟨u, hu, hlu⟩ := htL_c ⟨i.val, hik⟩
            refine ⟨false :: u, ?_, ?_⟩
            · rw [LeafBinaryTree.codePairs_node, List.mem_append]
              left
              exact List.mem_map.mpr ⟨(offL ⟨i.val, hik⟩, u), hu, rfl⟩
            · obtain ⟨b, u', hw⟩ := hhead i
              simp only [List.length_cons]
              have hw' : (wL ⟨i.val, hik⟩).length + 1 = (w i).length := by
                have hfin : (⟨i.val, by omega⟩ : Fin len) = i := Fin.ext rfl
                simp [wL, hfin, hw]
              omega
          · have hik' : k ≤ i.val := Nat.le_of_not_lt hik
            obtain ⟨u, hu, hlu⟩ := htR_c ⟨i.val - k, by omega⟩
            refine ⟨true :: u, ?_, ?_⟩
            · rw [LeafBinaryTree.codePairs_node, List.mem_append]
              right
              refine List.mem_map.mpr ⟨(offR ⟨i.val - k, by omega⟩, u), hu, ?_⟩
              simp [offR, Nat.add_sub_of_le hik']
            · obtain ⟨b, u', hw⟩ := hhead i
              simp only [List.length_cons]
              have hw' : (wR ⟨i.val - k, by omega⟩).length + 1 = (w i).length := by
                have hfin : (⟨k + (i.val - k), by omega⟩ : Fin len) = i := by
                  ext; dsimp; omega
                simp [wR, hfin, hw]
              omega

/-- **Alphabetic tree contraction**: every binary alphabetic code `c : Fin n → List Bool`
(`2 ≤ n`) is dominated in codeword lengths by the code extracted from a full leaf-labeled binary
tree `t : LeafBinaryTree (Fin n)` with `t.leaves = List.finRange n`. -/
theorem exists_leafBinaryTree_le_length {n : ℕ} (hn : 2 ≤ n) {c : Fin n → List Bool}
    (hc : IsAlphabeticCode c) :
    ∃ t : LeafBinaryTree (Fin n), t.leaves = List.finRange n ∧
      ∀ i : Fin n, (t.toCode i).length ≤ (c i).length := by
  have hdy := (isAlphabeticCode_iff_dyadic.mp hc).2
  obtain ⟨t, ht_l, ht_c⟩ := exists_leafBinaryTree_of_dyadic_aux
    (∑ i : Fin n, (c i).length) n (by omega) (Fin n) id c rfl hdy
  have ht_fin : t.leaves = List.finRange n := by
    simpa [List.ofFn_id] using ht_l
  refine ⟨t, ht_fin, fun i ↦ ?_⟩
  obtain ⟨u, hu, hlu⟩ := ht_c i
  dsimp at hu
  have hnodup : t.leaves.Nodup := ht_fin ▸ List.nodup_finRange n
  rw [LeafBinaryTree.toCode_eq_of_mem_codePairs hnodup hu]
  exact hlu

/-- Any alphabetic code `c : Fin n → List Bool` (`2 ≤ n`) can be contracted into an alphabetic
code `c'` with `(c' i).length ≤ min (c i).length (n - 1)` for every `i : Fin n`. -/
theorem exists_isAlphabeticCode_length_le_min {n : ℕ} (hn : 2 ≤ n) {c : Fin n → List Bool}
    (hc : IsAlphabeticCode c) :
    ∃ c' : Fin n → List Bool, IsAlphabeticCode c' ∧
      ∀ i : Fin n, (c' i).length ≤ min (c i).length (n - 1) := by
  obtain ⟨t, ht_l, ht_len⟩ := exists_leafBinaryTree_le_length hn hc
  exact ⟨t.toCode, LeafBinaryTree.isAlphabeticCode_toCode hn ht_l,
    fun i ↦ le_min (ht_len i) (LeafBinaryTree.length_toCode_le_pred ht_l i)⟩

end LeafBinaryTrees

/-! ### Optimal alphabetic codes -/

section OptimalAlphabetic

/-- Predicate asserting that `c : Fin L → List Bool` is an optimal binary alphabetic code for
`p : PMF (Fin L)` (achieving minimum expected codeword length among all alphabetic codes on
`Fin L`). -/
def IsOptimalAlphabeticCode {L : ℕ} (p : PMF (Fin L)) (c : Fin L → List Bool) : Prop :=
  IsAlphabeticCode c ∧
    ∀ c' : Fin L → List Bool, IsAlphabeticCode c' →
      expectedCodeLength p (fun i ↦ (c i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length)

/-- Definitional unfolding of `IsOptimalAlphabeticCode`. -/
lemma isOptimalAlphabeticCode_def {L : ℕ} (p : PMF (Fin L)) (c : Fin L → List Bool) :
    IsOptimalAlphabeticCode p c =
      (IsAlphabeticCode c ∧
        ∀ c' : Fin L → List Bool, IsAlphabeticCode c' →
          expectedCodeLength p (fun i ↦ (c i).length) ≤
            expectedCodeLength p (fun i ↦ (c' i).length)) := (rfl)

/-- Equivalence characterization of `IsOptimalAlphabeticCode`. -/
@[simp, grind =] lemma isOptimalAlphabeticCode_iff {L : ℕ} {p : PMF (Fin L)}
    {c : Fin L → List Bool} :
    IsOptimalAlphabeticCode p c ↔
      IsAlphabeticCode c ∧
        ∀ c' : Fin L → List Bool, IsAlphabeticCode c' →
          expectedCodeLength p (fun i ↦ (c i).length) ≤
            expectedCodeLength p (fun i ↦ (c' i).length) := Iff.rfl

/-- Shannon entropy converse lower bound for any optimal alphabetic code: $H_2(p) \le L(p, |c|)$.
-/
theorem IsOptimalAlphabeticCode.entropy_le_expectedCodeLength {L : ℕ} {p : PMF (Fin L)}
    {c : Fin L → List Bool} (hc : IsOptimalAlphabeticCode p c) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun i ↦ (c i).length) := by
  simpa [Fintype.card_bool] using
    hc.1.isPrefixFreeCode.pmfEntropyBase_le_expectedCodeLength
      (by simp : 2 ≤ Fintype.card Bool) p

private def boundedWord (m : ℕ) : Type := {w : List Bool // w.length ≤ m}

private noncomputable instance instFiniteBoundedWord (m : ℕ) : Finite (boundedWord m) := by
  let f : boundedWord m → (Fin (m + 1) → Option Bool) :=
    fun ⟨w, _⟩ i ↦ w[i.val]?
  refine Finite.of_injective f ?_
  rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
  apply Subtype.ext
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < m + 1
  · exact congrFun h ⟨i, hi⟩
  · have h1 : w₁[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : w₂[i]? = none := List.getElem?_eq_none (by omega)
    exact h1.trans h2.symm

private lemma le_two_pow_pred {L : ℕ} (hL : 2 ≤ L) : L ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    calc
      k + 1 ≤ 2 ^ (k - 1) + 2 ^ (k - 1) := by omega
      _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ]; ring
      _ = 2 ^ (k + 1 - 1) := by congr 1; omega

/-- Existence of an optimal binary alphabetic code on `Fin L` for every `p : PMF (Fin L)`. -/
theorem exists_isOptimalAlphabeticCode {L : ℕ} (p : PMF (Fin L)) :
    ∃ c : Fin L → List Bool, IsOptimalAlphabeticCode p c := by
  classical
  rcases Nat.lt_trichotomy L 1 with hL0 | rfl | hL2
  · have hL : L = 0 := by omega
    subst hL
    refine ⟨Fin.elim0, ?_, fun c' _ ↦ by simp [expectedCodeLength_def]⟩
    rw [isAlphabeticCode_iff_forall_prefix]
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · refine ⟨fun _ ↦ [false], ?_, fun c' hc' ↦ ?_⟩
    · rw [isAlphabeticCode_iff_forall_prefix]
      refine ⟨fun _ ↦ List.cons_ne_nil _ _, fun i j hij ↦ ?_,
        fun i j _ ↦ Subsingleton.elim i j⟩
      exact absurd hij (by simp)
    · rw [expectedCodeLength_def, expectedCodeLength_def]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast List.length_pos_of_ne_nil (hc'.ne_nil i)
  · have hL : 2 ≤ L := hL2
    let instFin : Fintype (boundedWord (L - 1)) := Fintype.ofFinite _
    let C : Finset (Fin L → boundedWord (L - 1)) :=
      Finset.univ.filter fun g ↦ IsAlphabeticCode (fun i ↦ (g i).1)
    have hC_ne : C.Nonempty := by
      let ℓ₀ : Fin L → ℕ := fun _ ↦ L - 1
      have hKraft : ∑ i : Fin L, (1 / (2 : ℝ)) ^ ℓ₀ i ≤ 1 := by
        simp only [ℓ₀, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div_pow]
        rw [one_div, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L - 1)), one_mul]
        exact_mod_cast le_two_pow_pred hL
      have hlen_pos : ∀ i : Fin L, 1 ≤ ℓ₀ i := fun _ ↦ by dsimp [ℓ₀]; omega
      obtain ⟨c₀, hc₀, hlen₀⟩ := exists_isAlphabeticCode_of_monotone_sum_le_one
        (fun _ _ _ ↦ le_rfl) hlen_pos hKraft
      refine ⟨fun i ↦ ⟨c₀ i, (hlen₀ i).le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
    obtain ⟨gmin, hgmin_C, hgmin_le⟩ :=
      Finset.exists_min_image C (fun g ↦ expectedCodeLength p (fun i ↦ (g i).1.length)) hC_ne
    have hcmin : IsAlphabeticCode (fun i ↦ (gmin i).1) := (Finset.mem_filter.mp hgmin_C).2
    refine ⟨fun i ↦ (gmin i).1, hcmin, fun c' hc' ↦ ?_⟩
    obtain ⟨c'', hc'', hlen''⟩ := exists_isAlphabeticCode_length_le_min hL hc'
    let g'' : Fin L → boundedWord (L - 1) :=
      fun i ↦ ⟨c'' i, (hlen'' i).trans (min_le_right _ _)⟩
    have hg''_C : g'' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc''⟩
    have hmin_le : expectedCodeLength p (fun i ↦ (gmin i).1.length) ≤
        expectedCodeLength p (fun i ↦ (c'' i).length) := hgmin_le g'' hg''_C
    have hcon_le : expectedCodeLength p (fun i ↦ (c'' i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length) := by
      rw [expectedCodeLength_def, expectedCodeLength_def]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact_mod_cast (hlen'' i).trans (min_le_left _ _)
    exact hmin_le.trans hcon_le

end OptimalAlphabetic

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `([false], [true, false], [true, true])` is an alphabetic code.
-/
theorem exists_fin_three_isAlphabeticCode :
    ∃ c : Fin 3 → List Bool, IsAlphabeticCode c := by
  let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
  refine ⟨c, isAlphabeticCode_iff_forall_prefix.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp [c]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact List.Lex.rel (by decide)
    · exact List.Lex.rel (by decide)
    · exact List.Lex.cons (List.Lex.rel (by decide))
  · intro i j ⟨t, ht⟩
    fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢

/-- Separating witness on `Fin 2`: `([true], [false])` is an injective prefix-free code that is
not alphabetic (`¬ IsAlphabeticCode`). -/
theorem exists_fin_two_isPrefixFreeCode_not_isAlphabeticCode :
    ∃ c : Fin 2 → List Bool, IsPrefixFreeCode c ∧ ¬ IsAlphabeticCode c := by
  let c : Fin 2 → List Bool := ![[true], [false]]
  refine ⟨c, isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ ?_, fun hc ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
  · have hlt := hc.strictMono (by decide : (0 : Fin 2) < 1)
    have hlex : List.Lex (· < ·) [true] [false] := hlt
    cases hlex with
    | rel h => cases h

end Witnesses

end InformationTheory

end
