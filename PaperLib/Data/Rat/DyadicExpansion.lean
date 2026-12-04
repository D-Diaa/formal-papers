module

public import PaperLib.Data.Rat.DyadicUnit
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Sequential Dyadic Exponent and Finitely Supported Binary Digit Expansions

This module develops the canonical sequential exponent expansion and finitely supported binary
digit representation of dyadic rational numbers in the open unit interval `Rat.dyadicUnitOpen`:

1. **Canonical sequential dyadic expansions**: existence and uniqueness of a dyadic exponent list
   evaluating to any `r ∈ Rat.dyadicUnitOpen` (`Rat.existsUnique_isDyadicSeq_dyadicSeqEval_eq`),
   the totalized canonical expansion `Rat.dyadicSeq`, the explicit equivalence `Rat.dyadicSeqEquiv`
   between `Rat.dyadicUnitOpen` and `{s : List ℕ // Rat.IsDyadicSeq s}`, and exact formulas on
   reciprocal powers `1 / 2 ^ n` and dyadic halving `r / 2`.
2. **Leading exponents and structural operations**: the leading dyadic exponent `Rat.dyadicLeadExp`,
   head-tail decomposition, prefix subtraction under list concatenation, peeling the leading
   reciprocal power from expansions of length at least `2`, prepending smaller positive exponents,
   and order reversal `y.dyadicLeadExp ≤ x.dyadicLeadExp` for `x ≤ y` in `Rat.dyadicUnitOpen`.
3. **Finitely supported binary digit sequences**: the `Prop`-valued mixin class
   `Rat.IsDyadicBinSeq` of `{0, 1}`-valued sequences vanishing at `0` with nonempty finite unit
   support, the indicator sequence `Rat.dyadicBinSeq`, `[Nontrivial]` positive and negative
   witnesses, and the last unit index `Rat.dyadicLastIdx`.
4. **Finite binary sums and unconditional real series**: evaluation of `Rat.dyadicSeqEval` as a
   `Finset` sum on duplicate-free lists, support-cardinality identities, finite binary sum over
   `Finset.Icc 1 r.dyadicLastIdx`, unique unconditional real `HasSum` representation, and the
   explicit equivalence `Rat.dyadicBinSeqEquiv` between `Rat.dyadicUnitOpen` and
   `{b : ℕ → ℕ // Rat.IsDyadicBinSeq b}`.

## Main declarations

- `Rat.existsUnique_isDyadicSeq_dyadicSeqEval_eq`, `Rat.dyadicSeq`, `Rat.dyadicSeq_eq_iff`,
  `Rat.IsDyadicSeq.dyadicSeq_dyadicSeqEval`, `Rat.dyadicSeqEquiv`, `Rat.dyadicSeq_one_div_two_pow`,
  `Rat.dyadicSeq_div_two`: canonical sequential dyadic expansion and bijection with
  `Rat.IsDyadicSeq`.
- `Rat.dyadicLeadExp`, `Rat.dyadicSeq_eq_cons_tail`, `Rat.sub_dyadicSeqEval_of_dyadicSeq_eq_append`,
  `Rat.dyadicSeq_sub_one_div_two_pow_of_dyadicSeq_eq`, `Rat.one_div_two_pow_dyadicLeadExp_le`,
  `Rat.dyadicSeq_one_div_two_pow_add`, `Rat.dyadicLeadExp_le_dyadicLeadExp`: leading exponent,
  prefix peeling, prepending, and order reversal.
- `Rat.IsDyadicBinSeq`, `Rat.dyadicBinSeq`, `Rat.instNontrivialSubtypeIsDyadicBinSeq`,
  `Rat.dyadicLastIdx`: dyadic binary digit sequences, indicator construction, non-vacuity
  witnesses, and last unit index.
- `Rat.sum_toFinset_one_div_two_pow_eq_dyadicSeqEval`, `Rat.eq_sum_Icc_dyadicBinSeq_div_two_pow`,
  `Rat.hasSum_dyadicBinSeq_div_two_pow`, `Rat.existsUnique_isDyadicBinSeq_hasSum`,
  `Rat.tsum_dyadicBinSeq_div_two_pow`, `Rat.dyadicBinSeqEquiv`: finite binary sums, unique
  convergent real binary series, and bijection with `Rat.IsDyadicBinSeq`.
-/

@[expose] public section

/-! ### Canonical Sequential Dyadic Expansions -/

section SequentialExpansion

namespace Rat

private lemma exists_isDyadicSeq_of_lt_two_pow :
    ∀ {n k : ℕ}, 0 < k → k < 2 ^ n →
      ∃ s : List ℕ, IsDyadicSeq s ∧ dyadicSeqEval s = (k : ℚ) / (2 : ℚ) ^ n
  | 0, k, hk, hkn => by omega
  | n + 1, k, hk, hkn => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases lt_trichotomy k (2 ^ n) with hlt | rfl | hgt
    · obtain ⟨s, hs, heval⟩ := exists_isDyadicSeq_of_lt_two_pow hk hlt
      refine ⟨s.map (· + 1), hs.map_succ, ?_⟩
      rw [dyadicSeqEval_map_succ, heval, pow_succ]
      ring
    · refine ⟨[1], isDyadicSeq_singleton Nat.one_pos, ?_⟩
      rw [dyadicSeqEval_cons, dyadicSeqEval_nil, add_zero, pow_one, pow_succ]
      have h2n : ((2 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp [h2n]
    · have hm_pos : 0 < k - 2 ^ n := Nat.sub_pos_of_lt hgt
      have hm_lt : k - 2 ^ n < 2 ^ n := by omega
      obtain ⟨s, hs, heval⟩ := exists_isDyadicSeq_of_lt_two_pow hm_pos hm_lt
      refine ⟨1 :: s.map (· + 1), ?_, ?_⟩
      · refine IsDyadicSeq.cons Nat.one_pos hs.map_succ fun j hj ↦ ?_
        rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
        have hi_pos : 0 < i := hs.pos hi
        omega
      · rw [dyadicSeqEval_cons, dyadicSeqEval_map_succ, heval, Nat.cast_sub hgt.le, pow_one,
          pow_succ]
        have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
        push_cast
        field_simp [h2n]
        ring

/-- Every dyadic rational $r$ in `Rat.dyadicUnitOpen` admits a unique dyadic exponent sequence $s$
satisfying `Rat.IsDyadicSeq` whose rational evaluation `Rat.dyadicSeqEval` equals $r$. -/
theorem existsUnique_isDyadicSeq_dyadicSeqEval_eq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    ∃! s : List ℕ, IsDyadicSeq s ∧ dyadicSeqEval s = r := by
  rcases mem_dyadicUnitOpen.mp hr with ⟨k, n, hk, hkn, rfl⟩
  obtain ⟨s, hs, heval⟩ := exists_isDyadicSeq_of_lt_two_pow hk hkn
  refine ⟨s, ⟨hs, heval⟩, fun t ⟨ht, ht_eval⟩ ↦ ?_⟩
  exact dyadicSeqEval_injective_of_pairwise ht.pairwise_lt hs.pairwise_lt (ht_eval.trans heval.symm)

/-- Canonical sequential dyadic exponent expansion $\uparrow r$ of $r \in \mathbb{Q}$, equal to the
unique dyadic exponent sequence evaluating to $r$ when $r \in$ `Rat.dyadicUnitOpen` and `[]`
otherwise. -/
noncomputable def dyadicSeq (r : ℚ) : List ℕ :=
  @dite (List ℕ) (r ∈ dyadicUnitOpen) (Classical.propDecidable _)
    (fun hr ↦ (existsUnique_isDyadicSeq_dyadicSeqEval_eq hr).choose)
    (fun _ ↦ [])

/-- Explicit `dite` definition of `Rat.dyadicSeq`. -/
lemma dyadicSeq_def (r : ℚ) :
    r.dyadicSeq =
      @dite (List ℕ) (r ∈ dyadicUnitOpen) (Classical.propDecidable _)
        (fun hr ↦ (existsUnique_isDyadicSeq_dyadicSeqEval_eq hr).choose)
        (fun _ ↦ []) :=
  rfl

/-- For every rational $r \notin$ `Rat.dyadicUnitOpen`, `r.dyadicSeq` is the empty list `[]`. -/
theorem dyadicSeq_of_notMem {r : ℚ} (hr : r ∉ dyadicUnitOpen) :
    r.dyadicSeq = [] := by
  rw [dyadicSeq_def]
  simp [hr]

/-- The sequential dyadic expansion of $0$ is `[]`. -/
@[simp, grind =]
theorem dyadicSeq_zero :
    (0 : ℚ).dyadicSeq = [] :=
  dyadicSeq_of_notMem notMem_dyadicUnitOpen_zero

/-- The sequential dyadic expansion of $1$ is `[]`. -/
@[simp, grind =]
theorem dyadicSeq_one :
    (1 : ℚ).dyadicSeq = [] :=
  dyadicSeq_of_notMem notMem_dyadicUnitOpen_one

/-- For every $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicSeq` is a dyadic exponent sequence
(`Rat.IsDyadicSeq`). -/
theorem isDyadicSeq_dyadicSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    IsDyadicSeq r.dyadicSeq := by
  rw [dyadicSeq_def]
  simp only [hr, ↓reduceDIte]
  exact (existsUnique_isDyadicSeq_dyadicSeqEval_eq hr).choose_spec.1.1

/-- Evaluating `Rat.dyadicSeqEval` on `r.dyadicSeq` recovers $r$ for every
$r \in$ `Rat.dyadicUnitOpen`. -/
@[simp]
theorem dyadicSeqEval_dyadicSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    dyadicSeqEval r.dyadicSeq = r := by
  rw [dyadicSeq_def]
  simp only [hr, ↓reduceDIte]
  exact (existsUnique_isDyadicSeq_dyadicSeqEval_eq hr).choose_spec.1.2

/-- For $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicSeq` equals $s$ if and only if $s$ satisfies
`Rat.IsDyadicSeq` and `Rat.dyadicSeqEval s = r`. -/
theorem dyadicSeq_eq_iff {r : ℚ} (hr : r ∈ dyadicUnitOpen) {s : List ℕ} :
    r.dyadicSeq = s ↔ IsDyadicSeq s ∧ dyadicSeqEval s = r := by
  constructor
  · rintro rfl
    exact ⟨isDyadicSeq_dyadicSeq hr, dyadicSeqEval_dyadicSeq hr⟩
  · rintro ⟨hs, heval⟩
    exact (existsUnique_isDyadicSeq_dyadicSeqEval_eq hr).unique
      ⟨isDyadicSeq_dyadicSeq hr, dyadicSeqEval_dyadicSeq hr⟩ ⟨hs, heval⟩

/-- Taking `Rat.dyadicSeq` of `Rat.dyadicSeqEval s` recovers any dyadic exponent sequence $s$. -/
theorem IsDyadicSeq.dyadicSeq_dyadicSeqEval {s : List ℕ} (hs : IsDyadicSeq s) :
    (dyadicSeqEval s).dyadicSeq = s :=
  (dyadicSeq_eq_iff hs.dyadicSeqEval_mem_dyadicUnitOpen).mpr ⟨hs, rfl⟩

/-- Canonical equivalence between `Rat.dyadicUnitOpen` and the subtype of dyadic exponent sequences
`{s : List ℕ // Rat.IsDyadicSeq s}`, given by `Rat.dyadicSeq` and `Rat.dyadicSeqEval`. -/
noncomputable def dyadicSeqEquiv :
    dyadicUnitOpen ≃ {s : List ℕ // IsDyadicSeq s} where
  toFun r := ⟨r.1.dyadicSeq, isDyadicSeq_dyadicSeq r.2⟩
  invFun s := ⟨dyadicSeqEval s.1, s.2.dyadicSeqEval_mem_dyadicUnitOpen⟩
  left_inv r := Subtype.ext (dyadicSeqEval_dyadicSeq r.2)
  right_inv s := Subtype.ext s.2.dyadicSeq_dyadicSeqEval

/-- Explicit bundled definition of `Rat.dyadicSeqEquiv`. -/
lemma dyadicSeqEquiv_def :
    dyadicSeqEquiv =
      { toFun := fun r ↦ ⟨r.1.dyadicSeq, isDyadicSeq_dyadicSeq r.2⟩
        invFun := fun s ↦ ⟨dyadicSeqEval s.1, s.2.dyadicSeqEval_mem_dyadicUnitOpen⟩
        left_inv := fun r ↦ Subtype.ext (dyadicSeqEval_dyadicSeq r.2)
        right_inv := fun s ↦ Subtype.ext s.2.dyadicSeq_dyadicSeqEval } :=
  rfl

/-- Applying `Rat.dyadicSeqEquiv` extracts `r.1.dyadicSeq`. -/
@[simp, grind =]
lemma dyadicSeqEquiv_apply (r : dyadicUnitOpen) :
    dyadicSeqEquiv r = ⟨r.1.dyadicSeq, isDyadicSeq_dyadicSeq r.2⟩ :=
  rfl

/-- Applying `Rat.dyadicSeqEquiv.symm` evaluates `Rat.dyadicSeqEval s.1`. -/
@[simp, grind =]
lemma dyadicSeqEquiv_symm_apply (s : {s : List ℕ // IsDyadicSeq s}) :
    dyadicSeqEquiv.symm s = ⟨dyadicSeqEval s.1, s.2.dyadicSeqEval_mem_dyadicUnitOpen⟩ :=
  rfl

/-- For every positive integer $n$, the sequential dyadic expansion of $1 / 2^n$ is the singleton
list $[n]$. -/
theorem dyadicSeq_one_div_two_pow {n : ℕ} (hn : 0 < n) :
    ((1 : ℚ) / (2 : ℚ) ^ n).dyadicSeq = [n] := by
  have heval : dyadicSeqEval [n] = (1 : ℚ) / (2 : ℚ) ^ n := by
    rw [dyadicSeqEval_cons, dyadicSeqEval_nil, add_zero]
  rw [← heval]
  exact (isDyadicSeq_singleton hn).dyadicSeq_dyadicSeqEval

/-- Halving a dyadic rational $r \in$ `Rat.dyadicUnitOpen` increments every exponent in
`r.dyadicSeq` by $1$. -/
theorem dyadicSeq_div_two {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    (r / 2).dyadicSeq = r.dyadicSeq.map (· + 1) := by
  refine (dyadicSeq_eq_iff (div_two_mem_dyadicUnitOpen hr)).mpr
    ⟨(isDyadicSeq_dyadicSeq hr).map_succ, ?_⟩
  rw [dyadicSeqEval_map_succ, dyadicSeqEval_dyadicSeq hr]

end Rat

end SequentialExpansion

/-! ### Leading Exponents, Prefix Peeling, Prepending, and Order Reversal -/

section SequentialStructure

namespace Rat

/-- Leading dyadic exponent $(\uparrow r)_1$ of $r \in \mathbb{Q}$, equal to the first entry of
`r.dyadicSeq` when $r \in$ `Rat.dyadicUnitOpen` and $0$ otherwise. -/
noncomputable def dyadicLeadExp (r : ℚ) : ℕ :=
  r.dyadicSeq.headD 0

/-- Explicit `List.headD 0` definition of `Rat.dyadicLeadExp`. -/
lemma dyadicLeadExp_def (r : ℚ) :
    r.dyadicLeadExp = r.dyadicSeq.headD 0 :=
  rfl

/-- For every rational $r \notin$ `Rat.dyadicUnitOpen`, `r.dyadicLeadExp` equals $0$. -/
theorem dyadicLeadExp_of_notMem {r : ℚ} (hr : r ∉ dyadicUnitOpen) :
    r.dyadicLeadExp = 0 := by
  rw [dyadicLeadExp_def, dyadicSeq_of_notMem hr]
  rfl

/-- The leading dyadic exponent of $0$ is $0$. -/
@[simp, grind =]
theorem dyadicLeadExp_zero :
    (0 : ℚ).dyadicLeadExp = 0 :=
  dyadicLeadExp_of_notMem notMem_dyadicUnitOpen_zero

/-- The leading dyadic exponent of $1$ is $0$. -/
@[simp, grind =]
theorem dyadicLeadExp_one :
    (1 : ℚ).dyadicLeadExp = 0 :=
  dyadicLeadExp_of_notMem notMem_dyadicUnitOpen_one

/-- For every $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicSeq` is nonempty. -/
theorem dyadicSeq_ne_nil {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r.dyadicSeq ≠ [] :=
  (isDyadicSeq_dyadicSeq hr).ne_nil

/-- For every $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicLeadExp` equals `List.head` of
`r.dyadicSeq`. -/
theorem dyadicLeadExp_eq_head {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r.dyadicLeadExp = r.dyadicSeq.head (isDyadicSeq_dyadicSeq hr).ne_nil := by
  rw [dyadicLeadExp_def, List.headD_eq_head?_getD,
    List.head?_eq_some_head (isDyadicSeq_dyadicSeq hr).ne_nil, Option.getD_some]

/-- Every $r \in$ `Rat.dyadicUnitOpen` decomposes `r.dyadicSeq` into `r.dyadicLeadExp` followed by
`r.dyadicSeq.tail`. -/
theorem dyadicSeq_eq_cons_tail {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r.dyadicSeq = r.dyadicLeadExp :: r.dyadicSeq.tail := by
  rw [dyadicLeadExp_eq_head hr, List.cons_head_tail]

/-- Whenever `r.dyadicSeq = s₁ ++ s₂` for $r \in$ `Rat.dyadicUnitOpen`, subtracting the evaluation
of the prefix $s_1$ from $r$ leaves the evaluation of the suffix $s_2$. -/
theorem sub_dyadicSeqEval_of_dyadicSeq_eq_append {r : ℚ} (hr : r ∈ dyadicUnitOpen)
    {s₁ s₂ : List ℕ} (hs : r.dyadicSeq = s₁ ++ s₂) :
    r - dyadicSeqEval s₁ = dyadicSeqEval s₂ := by
  have heval : r = dyadicSeqEval s₁ + dyadicSeqEval s₂ := by
    rw [← dyadicSeqEval_dyadicSeq hr, hs, dyadicSeqEval_append]
  linarith

private lemma sub_one_div_two_pow_eq_eval_of_dyadicSeq_eq_cons {r : ℚ} {n : ℕ} {s : List ℕ}
    (hr : r ∈ dyadicUnitOpen) (hs : r.dyadicSeq = n :: s) :
    r - (1 : ℚ) / (2 : ℚ) ^ n = dyadicSeqEval s := by
  have happ : r.dyadicSeq = [n] ++ s := hs
  have hsub := sub_dyadicSeqEval_of_dyadicSeq_eq_append hr happ
  rwa [dyadicSeqEval_cons, dyadicSeqEval_nil, add_zero] at hsub

/-- If $r \in$ `Rat.dyadicUnitOpen` has sequential dyadic expansion `n :: m :: s'` of length at
least $2$, then peeling off the leading term $1 / 2^n$ stays in `Rat.dyadicUnitOpen`. -/
theorem sub_one_div_two_pow_mem_dyadicUnitOpen_of_dyadicSeq_eq {r : ℚ} {n m : ℕ} {s' : List ℕ}
    (hr : r ∈ dyadicUnitOpen) (hs : r.dyadicSeq = n :: m :: s') :
    r - (1 : ℚ) / (2 : ℚ) ^ n ∈ dyadicUnitOpen := by
  have hseq : IsDyadicSeq (n :: m :: s') := hs ▸ isDyadicSeq_dyadicSeq hr
  have htail : IsDyadicSeq (m :: s') := hseq.of_cons (List.cons_ne_nil m s')
  rw [sub_one_div_two_pow_eq_eval_of_dyadicSeq_eq_cons hr hs]
  exact htail.dyadicSeqEval_mem_dyadicUnitOpen

/-- If $r \in$ `Rat.dyadicUnitOpen` has sequential dyadic expansion `n :: m :: s'` of length at
least $2$, then the sequential dyadic expansion of $r - 1 / 2^n$ is `m :: s'`. -/
theorem dyadicSeq_sub_one_div_two_pow_of_dyadicSeq_eq {r : ℚ} {n m : ℕ} {s' : List ℕ}
    (hr : r ∈ dyadicUnitOpen) (hs : r.dyadicSeq = n :: m :: s') :
    (r - (1 : ℚ) / (2 : ℚ) ^ n).dyadicSeq = m :: s' := by
  have hseq : IsDyadicSeq (n :: m :: s') := hs ▸ isDyadicSeq_dyadicSeq hr
  have htail : IsDyadicSeq (m :: s') := hseq.of_cons (List.cons_ne_nil m s')
  rw [sub_one_div_two_pow_eq_eval_of_dyadicSeq_eq_cons hr hs]
  exact htail.dyadicSeq_dyadicSeqEval

/-- For every $x \in$ `Rat.dyadicUnitOpen`, its leading dyadic exponent satisfies
$1 \le$ `x.dyadicLeadExp`. -/
theorem one_le_dyadicLeadExp {x : ℚ} (hx : x ∈ dyadicUnitOpen) :
    1 ≤ x.dyadicLeadExp := by
  rw [dyadicLeadExp_eq_head hx]
  exact (isDyadicSeq_dyadicSeq hx).pos (List.head_mem _)

/-- Every $x \in$ `Rat.dyadicUnitOpen` is bounded below by its leading reciprocal power
$1 / 2^{\mathrm{dyadicLeadExp}(x)}$. -/
theorem one_div_two_pow_dyadicLeadExp_le {x : ℚ} (hx : x ∈ dyadicUnitOpen) :
    (1 : ℚ) / (2 : ℚ) ^ x.dyadicLeadExp ≤ x := by
  have hx_eq : x = (1 : ℚ) / (2 : ℚ) ^ x.dyadicLeadExp + dyadicSeqEval x.dyadicSeq.tail := by
    conv_lhs => rw [← dyadicSeqEval_dyadicSeq hx, dyadicSeq_eq_cons_tail hx, dyadicSeqEval_cons]
  linarith [dyadicSeqEval_nonneg x.dyadicSeq.tail]

/-- If $x \in$ `Rat.dyadicUnitOpen` has singleton sequential expansion `[n]`, then
$x = 1 / 2^n$. -/
theorem eq_one_div_two_pow_of_dyadicSeq_eq_singleton {x : ℚ} {n : ℕ} (hx : x ∈ dyadicUnitOpen)
    (hs : x.dyadicSeq = [n]) :
    x = (1 : ℚ) / (2 : ℚ) ^ n := by
  rw [← dyadicSeqEval_dyadicSeq hx, hs, dyadicSeqEval_cons, dyadicSeqEval_nil, add_zero]

/-- If $z \in$ `Rat.dyadicUnitOpen` has leading exponent $n$ and strictly exceeds $1 / 2^n$, then
`z.dyadicSeq` has length at least $2$. -/
theorem two_le_length_dyadicSeq_of_one_div_two_pow_lt {z : ℚ} {n : ℕ} (hz : z ∈ dyadicUnitOpen)
    (hn : z.dyadicLeadExp = n) (hlt : (1 : ℚ) / (2 : ℚ) ^ n < z) :
    2 ≤ z.dyadicSeq.length := by
  have hcons : z.dyadicSeq = n :: z.dyadicSeq.tail := hn ▸ dyadicSeq_eq_cons_tail hz
  rcases ht : z.dyadicSeq.tail with _ | ⟨m, ms⟩
  · rw [ht] at hcons
    have heq := eq_one_div_two_pow_of_dyadicSeq_eq_singleton hz hcons
    exact absurd (heq ▸ hlt) (lt_irrefl _)
  · rw [hcons, ht]
    simp

/-- Every entry $m$ of `r.dyadicSeq` for $r \in$ `Rat.dyadicUnitOpen` is at least
`r.dyadicLeadExp`. -/
theorem dyadicLeadExp_le_of_mem_dyadicSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) {m : ℕ}
    (hm : m ∈ r.dyadicSeq) :
    r.dyadicLeadExp ≤ m := by
  rw [dyadicLeadExp_eq_head hr]
  exact ((isDyadicSeq_dyadicSeq hr).pairwise_lt.imp le_of_lt).rel_head hm

/-- Adding a reciprocal power $1 / 2^n$ ($0 < n$) to $y \in$ `Rat.dyadicUnitOpen` with
$1 / 2^n + y < 1$ stays in `Rat.dyadicUnitOpen`. -/
theorem one_div_two_pow_add_mem_dyadicUnitOpen {n : ℕ} {y : ℚ} (hn : 0 < n)
    (hy : y ∈ dyadicUnitOpen) (hlt1 : (1 : ℚ) / (2 : ℚ) ^ n + y < 1) :
    (1 : ℚ) / (2 : ℚ) ^ n + y ∈ dyadicUnitOpen :=
  add_mem_dyadicUnitOpen (one_div_two_pow_mem_dyadicUnitOpen hn) hy hlt1

/-- Prepending a positive exponent $n$ strictly smaller than `y.dyadicLeadExp` when
$1 / 2^n + y < 1$ prepends $n$ to `y.dyadicSeq`. -/
theorem dyadicSeq_one_div_two_pow_add {n : ℕ} {y : ℚ} (hn : 0 < n) (hy : y ∈ dyadicUnitOpen)
    (hny : n < y.dyadicLeadExp) (hlt1 : (1 : ℚ) / (2 : ℚ) ^ n + y < 1) :
    ((1 : ℚ) / (2 : ℚ) ^ n + y).dyadicSeq = n :: y.dyadicSeq := by
  have hmem := one_div_two_pow_add_mem_dyadicUnitOpen hn hy hlt1
  refine (dyadicSeq_eq_iff hmem).mpr ⟨?_, ?_⟩
  · exact IsDyadicSeq.cons hn (isDyadicSeq_dyadicSeq hy) fun m hm ↦
      lt_of_lt_of_le hny (dyadicLeadExp_le_of_mem_dyadicSeq hy hm)
  · rw [dyadicSeqEval_cons, dyadicSeqEval_dyadicSeq hy]

/-- Order reversal of leading dyadic exponents: if $x, y \in$ `Rat.dyadicUnitOpen` satisfy
$x \le y$, then `y.dyadicLeadExp ≤ x.dyadicLeadExp`. -/
theorem dyadicLeadExp_le_dyadicLeadExp {x y : ℚ} (hx : x ∈ dyadicUnitOpen)
    (hy : y ∈ dyadicUnitOpen) (hxy : x ≤ y) :
    y.dyadicLeadExp ≤ x.dyadicLeadExp := by
  by_contra! hlt
  have hy_lt : dyadicSeqEval y.dyadicSeq < (1 : ℚ) / (2 : ℚ) ^ x.dyadicLeadExp :=
    dyadicSeqEval_lt_one_div_two_pow (isDyadicSeq_dyadicSeq hy).pairwise_lt fun m hm ↦
      lt_of_lt_of_le hlt (dyadicLeadExp_le_of_mem_dyadicSeq hy hm)
  rw [dyadicSeqEval_dyadicSeq hy] at hy_lt
  linarith [one_div_two_pow_dyadicLeadExp_le hx]

end Rat

end SequentialStructure

/-! ### Dyadic Binary Digit Sequences and Last Unit Index -/

section BinaryExpansionDefs

namespace Rat

/-- A sequence $b : \mathbb{N} \to \mathbb{N}$ is a dyadic binary digit sequence
(`Rat.IsDyadicBinSeq`) if $b(0) = 0$, every value $b(n)$ belongs to $\{0, 1\}$, and its unit
support $\{n \in \mathbb{N} \mid b(n) = 1\}$ is nonempty and finite. -/
class IsDyadicBinSeq (b : ℕ → ℕ) : Prop where
  /-- Normalization at index $0$: $b(0) = 0$. -/
  apply_zero : b 0 = 0
  /-- Every digit $b(n)$ equals $0$ or $1$. -/
  apply_eq_zero_or_one (n : ℕ) : b n = 0 ∨ b n = 1
  /-- The unit support $\{n \in \mathbb{N} \mid b(n) = 1\}$ is nonempty. -/
  nonempty_unitSupport : {n : ℕ | b n = 1}.Nonempty
  /-- The unit support $\{n \in \mathbb{N} \mid b(n) = 1\}$ is finite. -/
  finite_unitSupport : {n : ℕ | b n = 1}.Finite

/-- Explicit characterization of `Rat.IsDyadicBinSeq` via vanishing at $0$, $\{0, 1\}$-valued
digits, and nonempty finite unit support. -/
@[grind =]
lemma isDyadicBinSeq_iff {b : ℕ → ℕ} :
    IsDyadicBinSeq b ↔
      b 0 = 0 ∧ (∀ n : ℕ, b n = 0 ∨ b n = 1) ∧
        {n : ℕ | b n = 1}.Nonempty ∧ {n : ℕ | b n = 1}.Finite :=
  ⟨fun h ↦ ⟨h.apply_zero, h.apply_eq_zero_or_one, h.nonempty_unitSupport, h.finite_unitSupport⟩,
    fun ⟨h0, h01, hne, hfin⟩ ↦ ⟨h0, h01, hne, hfin⟩⟩

/-- Binary digit sequence $\vec{r} : \mathbb{N} \to \mathbb{N}$ associated with $r \in \mathbb{Q}$,
taking value $1$ at entries of `r.dyadicSeq` and $0$ elsewhere. -/
noncomputable def dyadicBinSeq (r : ℚ) (n : ℕ) : ℕ :=
  if n ∈ r.dyadicSeq then 1 else 0

/-- Explicit function definition of `Rat.dyadicBinSeq`. -/
lemma dyadicBinSeq_def (r : ℚ) :
    r.dyadicBinSeq = fun n ↦ if n ∈ r.dyadicSeq then 1 else 0 :=
  rfl

/-- Evaluation of `Rat.dyadicBinSeq` at $n \in \mathbb{N}$ ($1$ on `r.dyadicSeq`, $0$ otherwise). -/
@[simp, grind =]
lemma dyadicBinSeq_apply (r : ℚ) (n : ℕ) :
    r.dyadicBinSeq n = if n ∈ r.dyadicSeq then 1 else 0 :=
  rfl

/-- The unit support $\{n \in \mathbb{N} \mid \vec{r}_n = 1\}$ of `r.dyadicBinSeq` coincides with
the set of entries of `r.dyadicSeq`. -/
theorem setOf_dyadicBinSeq_eq_one (r : ℚ) :
    {n : ℕ | r.dyadicBinSeq n = 1} = (r.dyadicSeq.toFinset : Set ℕ) := by
  ext n
  simp

/-- For every $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicBinSeq` is a dyadic binary digit sequence
(`Rat.IsDyadicBinSeq`). -/
theorem isDyadicBinSeq_dyadicBinSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    IsDyadicBinSeq r.dyadicBinSeq where
  apply_zero := by
    have h0 : 0 ∉ r.dyadicSeq := fun h0 ↦ Nat.lt_irrefl 0 ((isDyadicSeq_dyadicSeq hr).pos h0)
    simp [h0]
  apply_eq_zero_or_one n := by
    rw [dyadicBinSeq_apply]
    split_ifs with hn
    · exact Or.inr rfl
    · exact Or.inl rfl
  nonempty_unitSupport := by
    rw [setOf_dyadicBinSeq_eq_one]
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil r.dyadicSeq (dyadicSeq_ne_nil hr)
    exact ⟨m, List.mem_toFinset.mpr hm⟩
  finite_unitSupport := by
    rw [setOf_dyadicBinSeq_eq_one]
    exact r.dyadicSeq.toFinset.finite_toSet

/-- The dyadic binary digit sequences of $1 / 2$ and $1 / 4$ are distinct. -/
theorem dyadicBinSeq_one_half_ne_one_quarter :
    (1 / 2 : ℚ).dyadicBinSeq ≠ (1 / 4 : ℚ).dyadicBinSeq := by
  intro h
  have h1 : (1 / 2 : ℚ).dyadicBinSeq 1 = (1 / 4 : ℚ).dyadicBinSeq 1 := congr_fun h 1
  have hseq2 : (1 / 2 : ℚ).dyadicSeq = [1] := by
    simpa using dyadicSeq_one_div_two_pow Nat.one_pos
  have hseq4 : (1 / 4 : ℚ).dyadicSeq = [2] := by
    have h4 : (1 / 4 : ℚ) = (1 : ℚ) / (2 : ℚ) ^ 2 := by norm_num
    rw [h4]
    exact dyadicSeq_one_div_two_pow (by decide)
  rw [dyadicBinSeq_apply, dyadicBinSeq_apply, hseq2, hseq4] at h1
  simp at h1

/-- The subtype of dyadic binary digit sequences (`Rat.IsDyadicBinSeq`) is nontrivial. -/
instance instNontrivialSubtypeIsDyadicBinSeq :
    Nontrivial {b : ℕ → ℕ // IsDyadicBinSeq b} := by
  have h2 : (1 / 2 : ℚ) ∈ dyadicUnitOpen := by
    simpa using one_div_two_pow_mem_dyadicUnitOpen Nat.one_pos
  have h4 : (1 / 4 : ℚ) ∈ dyadicUnitOpen := by
    have h4_eq : (1 / 4 : ℚ) = (1 : ℚ) / (2 : ℚ) ^ 2 := by norm_num
    rw [h4_eq]
    exact one_div_two_pow_mem_dyadicUnitOpen (by decide)
  exact ⟨⟨(1 / 2 : ℚ).dyadicBinSeq, isDyadicBinSeq_dyadicBinSeq h2⟩,
    ⟨(1 / 4 : ℚ).dyadicBinSeq, isDyadicBinSeq_dyadicBinSeq h4⟩,
    fun h ↦ dyadicBinSeq_one_half_ne_one_quarter (congr_arg Subtype.val h)⟩

/-- There exists a sequence $b : \mathbb{N} \to \mathbb{N}$ satisfying `Rat.IsDyadicBinSeq`. -/
theorem exists_isDyadicBinSeq :
    ∃ b : ℕ → ℕ, IsDyadicBinSeq b := by
  have h2 : (1 / 2 : ℚ) ∈ dyadicUnitOpen := by
    simpa using one_div_two_pow_mem_dyadicUnitOpen Nat.one_pos
  exact ⟨(1 / 2 : ℚ).dyadicBinSeq, isDyadicBinSeq_dyadicBinSeq h2⟩

/-- The identically zero sequence $0 : \mathbb{N} \to \mathbb{N}$ does not satisfy
`Rat.IsDyadicBinSeq`. -/
@[simp]
theorem not_isDyadicBinSeq_zero :
    ¬ IsDyadicBinSeq (0 : ℕ → ℕ) := by
  intro h
  obtain ⟨n, hn⟩ := h.nonempty_unitSupport
  simp at hn

/-- The parity sequence $n \mapsto n \bmod 2$ does not satisfy `Rat.IsDyadicBinSeq` because its
unit support is infinite. -/
theorem not_isDyadicBinSeq_mod_two :
    ¬ IsDyadicBinSeq (· % 2) := by
  intro h
  let S : Finset ℕ := h.finite_unitSupport.toFinset
  let m : ℕ := 2 * (∑ k ∈ S, k) + 1
  have hm_mem : m ∈ S := by
    rw [Set.Finite.mem_toFinset]
    change m % 2 = 1
    dsimp [m]
    omega
  have hm_le : m ≤ ∑ k ∈ S, k := Finset.single_le_sum (fun k _ ↦ Nat.zero_le k) hm_mem
  dsimp [m] at hm_le
  omega

/-- There exists a sequence $b : \mathbb{N} \to \mathbb{N}$ that does not satisfy
`Rat.IsDyadicBinSeq`. -/
theorem exists_not_isDyadicBinSeq :
    ∃ b : ℕ → ℕ, ¬ IsDyadicBinSeq b :=
  ⟨0, not_isDyadicBinSeq_zero⟩

/-- Last unit index $l_r \in \mathbb{N}$ of $r \in \mathbb{Q}$, equal to the last entry of
`r.dyadicSeq` when $r \in$ `Rat.dyadicUnitOpen` and $0$ otherwise. -/
noncomputable def dyadicLastIdx (r : ℚ) : ℕ :=
  r.dyadicSeq.getLastD 0

/-- Explicit `List.getLastD 0` definition of `Rat.dyadicLastIdx`. -/
lemma dyadicLastIdx_def (r : ℚ) :
    r.dyadicLastIdx = r.dyadicSeq.getLastD 0 :=
  rfl

/-- For every rational $r \notin$ `Rat.dyadicUnitOpen`, `r.dyadicLastIdx` equals $0$. -/
theorem dyadicLastIdx_of_notMem {r : ℚ} (hr : r ∉ dyadicUnitOpen) :
    r.dyadicLastIdx = 0 := by
  rw [dyadicLastIdx_def, dyadicSeq_of_notMem hr]
  rfl

/-- The last unit index of $0$ is $0$. -/
@[simp, grind =]
theorem dyadicLastIdx_zero :
    (0 : ℚ).dyadicLastIdx = 0 :=
  dyadicLastIdx_of_notMem notMem_dyadicUnitOpen_zero

/-- The last unit index of $1$ is $0$. -/
@[simp, grind =]
theorem dyadicLastIdx_one :
    (1 : ℚ).dyadicLastIdx = 0 :=
  dyadicLastIdx_of_notMem notMem_dyadicUnitOpen_one

/-- For every $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicLastIdx` equals `List.getLast` of
`r.dyadicSeq`. -/
theorem dyadicLastIdx_eq_getLast {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r.dyadicLastIdx = r.dyadicSeq.getLast (isDyadicSeq_dyadicSeq hr).ne_nil := by
  rw [dyadicLastIdx_def, List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast (isDyadicSeq_dyadicSeq hr).ne_nil, Option.getD_some]

end Rat

end BinaryExpansionDefs

/-! ### Support Cardinality, Finite Binary Sums, and Unique Infinite Binary Series -/

section BinarySeriesAndBijection

namespace Rat

/-- For any duplicate-free list $s$ of natural numbers, summing $1 / 2^i$ over `s.toFinset` equals
`Rat.dyadicSeqEval s`. -/
theorem sum_toFinset_one_div_two_pow_eq_dyadicSeqEval {s : List ℕ} (hs : s.Nodup) :
    ∑ i ∈ s.toFinset, (1 : ℚ) / (2 : ℚ) ^ i = dyadicSeqEval s := by
  rw [List.sum_toFinset _ hs, dyadicSeqEval_eq_sum_zpow]
  simp only [zpow_neg, zpow_natCast, one_div]

/-- For every $r \in$ `Rat.dyadicUnitOpen`, the cardinality of `r.dyadicSeq.toFinset` equals the
length of `r.dyadicSeq`. -/
theorem card_toFinset_dyadicSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r.dyadicSeq.toFinset.card = r.dyadicSeq.length :=
  List.toFinset_card_of_nodup (isDyadicSeq_dyadicSeq hr).nodup

/-- For every $r \in$ `Rat.dyadicUnitOpen`, the finite unit support of `r.dyadicBinSeq` as a
`Finset` coincides with `r.dyadicSeq.toFinset`. -/
theorem toFinset_unitSupport_dyadicBinSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    (isDyadicBinSeq_dyadicBinSeq hr).finite_unitSupport.toFinset = r.dyadicSeq.toFinset := by
  ext n
  simp [Set.Finite.mem_toFinset]

/-- For every $r \in$ `Rat.dyadicUnitOpen`, the unit support of `r.dyadicBinSeq` has cardinality
equal to `r.dyadicSeq.length`. -/
theorem card_unitSupport_dyadicBinSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    (isDyadicBinSeq_dyadicBinSeq hr).finite_unitSupport.toFinset.card = r.dyadicSeq.length := by
  rw [toFinset_unitSupport_dyadicBinSeq hr, card_toFinset_dyadicSeq hr]

/-- For every $r \in$ `Rat.dyadicUnitOpen`, `r.dyadicBinSeq` takes value $1$ at
`r.dyadicLastIdx`. -/
theorem dyadicBinSeq_dyadicLastIdx {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r.dyadicBinSeq r.dyadicLastIdx = 1 := by
  rw [dyadicBinSeq_apply, dyadicLastIdx_eq_getLast hr]
  simp [List.getLast_mem]

/-- Every index $n$ at which `r.dyadicBinSeq n = 1` for $r \in$ `Rat.dyadicUnitOpen` satisfies
$n \le$ `r.dyadicLastIdx`. -/
theorem le_dyadicLastIdx_of_dyadicBinSeq_eq_one {r : ℚ} (hr : r ∈ dyadicUnitOpen) {n : ℕ}
    (hn : r.dyadicBinSeq n = 1) :
    n ≤ r.dyadicLastIdx := by
  have hmem : n ∈ r.dyadicSeq := by
    by_contra hnot
    simp [hnot] at hn
  rw [dyadicLastIdx_eq_getLast hr]
  exact ((isDyadicSeq_dyadicSeq hr).pairwise_lt.imp le_of_lt).rel_getLast hmem

/-- Every $r \in$ `Rat.dyadicUnitOpen` equals the finite binary sum
$\sum_{i=1}^{l_r} r_i / 2^i$ over `Finset.Icc 1 r.dyadicLastIdx`. -/
theorem eq_sum_Icc_dyadicBinSeq_div_two_pow {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    r = ∑ i ∈ Finset.Icc 1 r.dyadicLastIdx, (r.dyadicBinSeq i : ℚ) / (2 : ℚ) ^ i := by
  have hsub : r.dyadicSeq.toFinset ⊆ Finset.Icc 1 r.dyadicLastIdx := by
    intro i hi
    have hi_mem : i ∈ r.dyadicSeq := List.mem_toFinset.mp hi
    have hi_one : r.dyadicBinSeq i = 1 := by simp [hi_mem]
    exact Finset.mem_Icc.mpr
      ⟨(isDyadicSeq_dyadicSeq hr).pos hi_mem, le_dyadicLastIdx_of_dyadicBinSeq_eq_one hr hi_one⟩
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 r.dyadicLastIdx, (r.dyadicBinSeq i : ℚ) / (2 : ℚ) ^ i =
        ∑ i ∈ r.dyadicSeq.toFinset, (r.dyadicBinSeq i : ℚ) / (2 : ℚ) ^ i := by
    refine (Finset.sum_subset hsub fun i _ hi_not ↦ ?_).symm
    have hnot : i ∉ r.dyadicSeq := mt List.mem_toFinset.mpr hi_not
    simp [hnot]
  have hsum_one :
      ∑ i ∈ r.dyadicSeq.toFinset, (r.dyadicBinSeq i : ℚ) / (2 : ℚ) ^ i =
        ∑ i ∈ r.dyadicSeq.toFinset, (1 : ℚ) / (2 : ℚ) ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem : i ∈ r.dyadicSeq := List.mem_toFinset.mp hi
    simp [hi_mem]
  rw [hsum_eq, hsum_one, sum_toFinset_one_div_two_pow_eq_dyadicSeqEval
    (isDyadicSeq_dyadicSeq hr).nodup, dyadicSeqEval_dyadicSeq hr]

private lemma isDyadicSeq_sort_unitSupport {b : ℕ → ℕ} (hb : IsDyadicBinSeq b) :
    IsDyadicSeq (Finset.sort hb.finite_unitSupport.toFinset) where
  ne_nil h := by
    obtain ⟨n, hn⟩ := hb.nonempty_unitSupport
    have hmem : n ∈ Finset.sort hb.finite_unitSupport.toFinset :=
      (Finset.mem_sort (· ≤ ·)).mpr (hb.finite_unitSupport.mem_toFinset.mpr hn)
    rw [h] at hmem
    exact List.not_mem_nil hmem
  pos {n} hn := by
    have hn_supp : b n = 1 :=
      hb.finite_unitSupport.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hn)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [hb.apply_zero] at hn_supp
      exact absurd hn_supp zero_ne_one
    · exact hpos
  pairwise_lt := (Finset.sortedLT_sort hb.finite_unitSupport.toFinset).pairwise

private lemma sum_unitSupport_eq_dyadicSeqEval_sort {b : ℕ → ℕ} (hb : IsDyadicBinSeq b) :
    ∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n =
      dyadicSeqEval (Finset.sort hb.finite_unitSupport.toFinset) := by
  rw [← sum_toFinset_one_div_two_pow_eq_dyadicSeqEval
    (Finset.sort_nodup hb.finite_unitSupport.toFinset (· ≤ ·)), Finset.sort_toFinset]

/-- For every dyadic binary digit sequence $b$, summing $1 / 2^n$ over its finite unit support
yields an element of `Rat.dyadicUnitOpen`. -/
theorem IsDyadicBinSeq.sum_unitSupport_mem_dyadicUnitOpen {b : ℕ → ℕ} (hb : IsDyadicBinSeq b) :
    (∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n) ∈ dyadicUnitOpen := by
  rw [sum_unitSupport_eq_dyadicSeqEval_sort hb]
  exact (isDyadicSeq_sort_unitSupport hb).dyadicSeqEval_mem_dyadicUnitOpen

/-- Taking `Rat.dyadicBinSeq` of the unit-support sum $\sum_{b(n)=1} 1 / 2^n$ recovers any dyadic
binary digit sequence $b$. -/
theorem IsDyadicBinSeq.dyadicBinSeq_sum_unitSupport {b : ℕ → ℕ} (hb : IsDyadicBinSeq b) :
    (∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n).dyadicBinSeq = b := by
  have hseq :
      (∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n).dyadicSeq =
        Finset.sort hb.finite_unitSupport.toFinset := by
    rw [sum_unitSupport_eq_dyadicSeqEval_sort hb]
    exact (isDyadicSeq_sort_unitSupport hb).dyadicSeq_dyadicSeqEval
  ext n
  rw [dyadicBinSeq_apply]
  split_ifs with hm
  · rw [hseq, Finset.mem_sort, Set.Finite.mem_toFinset] at hm
    exact hm.symm
  · rw [hseq, Finset.mem_sort, Set.Finite.mem_toFinset] at hm
    rcases hb.apply_eq_zero_or_one n with hn0 | hn1
    · exact hn0.symm
    · exact absurd hn1 hm

/-- For every $r \in$ `Rat.dyadicUnitOpen`, summing $1 / 2^n$ over the unit support of
`r.dyadicBinSeq` recovers $r$. -/
theorem sum_unitSupport_dyadicBinSeq {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    ∑ n ∈ (isDyadicBinSeq_dyadicBinSeq hr).finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n =
      r := by
  rw [toFinset_unitSupport_dyadicBinSeq hr,
    sum_toFinset_one_div_two_pow_eq_dyadicSeqEval (isDyadicSeq_dyadicSeq hr).nodup,
    dyadicSeqEval_dyadicSeq hr]

/-- For every dyadic binary digit sequence $b$, the infinite real series $\sum_{n=0}^\infty b(n) /
2^n$ converges unconditionally (`HasSum`) to the real cast of $\sum_{b(n)=1} 1 / 2^n$. -/
theorem IsDyadicBinSeq.hasSum_div_two_pow {b : ℕ → ℕ} (hb : IsDyadicBinSeq b) :
    HasSum (fun n : ℕ ↦ (b n : ℝ) / (2 : ℝ) ^ n)
      (((∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n) : ℚ) : ℝ) := by
  have hsum_zero : ∀ n ∉ hb.finite_unitSupport.toFinset, (b n : ℝ) / (2 : ℝ) ^ n = 0 := by
    intro n hn
    have hnot1 : b n ≠ 1 := fun h1 ↦ hn (hb.finite_unitSupport.mem_toFinset.mpr h1)
    rcases hb.apply_eq_zero_or_one n with h0 | h1
    · rw [h0, Nat.cast_zero, zero_div]
    · exact absurd h1 hnot1
  have hcast :
      (((∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n) : ℚ) : ℝ) =
        ∑ n ∈ hb.finite_unitSupport.toFinset, (b n : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have h1 : b n = 1 := hb.finite_unitSupport.mem_toFinset.mp hn
    rw [h1, Nat.cast_one]
  rw [hcast]
  exact hasSum_sum_of_ne_finset_zero hsum_zero

/-- For every $r \in$ `Rat.dyadicUnitOpen`, the infinite real binary series
$\sum_{n=0}^\infty r_n / 2^n$ converges unconditionally (`HasSum`) to $(r : \mathbb{R})$. -/
theorem hasSum_dyadicBinSeq_div_two_pow {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    HasSum (fun n : ℕ ↦ (r.dyadicBinSeq n : ℝ) / (2 : ℝ) ^ n) (r : ℝ) := by
  have h := (isDyadicBinSeq_dyadicBinSeq hr).hasSum_div_two_pow
  rwa [sum_unitSupport_dyadicBinSeq hr] at h

/-- Every $r \in$ `Rat.dyadicUnitOpen` admits a unique dyadic binary digit sequence
$b : \mathbb{N} \to \mathbb{N}$ whose infinite real series $\sum_{n=0}^\infty b(n) / 2^n$
converges to $(r : \mathbb{R})$, namely `r.dyadicBinSeq`. -/
theorem existsUnique_isDyadicBinSeq_hasSum {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    ∃! b : ℕ → ℕ,
      IsDyadicBinSeq b ∧ HasSum (fun n : ℕ ↦ (b n : ℝ) / (2 : ℝ) ^ n) (r : ℝ) := by
  refine ⟨r.dyadicBinSeq,
    ⟨isDyadicBinSeq_dyadicBinSeq hr, hasSum_dyadicBinSeq_div_two_pow hr⟩, ?_⟩
  rintro b ⟨hb, hsum⟩
  have hcast_eq :
      (((∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n) : ℚ) : ℝ) = (r : ℝ) :=
    hb.hasSum_div_two_pow.unique hsum
  have hrat_eq : ∑ n ∈ hb.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n = r :=
    Rat.cast_injective hcast_eq
  rw [← hrat_eq]
  exact hb.dyadicBinSeq_sum_unitSupport.symm

/-- For every $r \in$ `Rat.dyadicUnitOpen`, the real series $n \mapsto r_n / 2^n$ is
unconditionally `Summable`. -/
theorem summable_dyadicBinSeq_div_two_pow {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    Summable (fun n : ℕ ↦ (r.dyadicBinSeq n : ℝ) / (2 : ℝ) ^ n) :=
  (hasSum_dyadicBinSeq_div_two_pow hr).summable

/-- For every $r \in$ `Rat.dyadicUnitOpen`, the topological sum
$\sum'_{n : \mathbb{N}} r_n / 2^n$ in $\mathbb{R}$ equals $(r : \mathbb{R})$. -/
theorem tsum_dyadicBinSeq_div_two_pow {r : ℚ} (hr : r ∈ dyadicUnitOpen) :
    (∑' n : ℕ, (r.dyadicBinSeq n : ℝ) / (2 : ℝ) ^ n) = (r : ℝ) :=
  (hasSum_dyadicBinSeq_div_two_pow hr).tsum_eq

/-- Canonical equivalence between `Rat.dyadicUnitOpen` and the subtype of dyadic binary digit
sequences `{b : ℕ → ℕ // Rat.IsDyadicBinSeq b}`, sending $r$ to `r.1.dyadicBinSeq` and $b$ to
$\sum_{b(n)=1} 1 / 2^n$. -/
noncomputable def dyadicBinSeqEquiv :
    dyadicUnitOpen ≃ {b : ℕ → ℕ // IsDyadicBinSeq b} where
  toFun r := ⟨r.1.dyadicBinSeq, isDyadicBinSeq_dyadicBinSeq r.2⟩
  invFun b :=
    ⟨∑ n ∈ b.2.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n,
      b.2.sum_unitSupport_mem_dyadicUnitOpen⟩
  left_inv r := Subtype.ext (sum_unitSupport_dyadicBinSeq r.2)
  right_inv b := Subtype.ext b.2.dyadicBinSeq_sum_unitSupport

/-- Explicit bundled definition of `Rat.dyadicBinSeqEquiv`. -/
lemma dyadicBinSeqEquiv_def :
    dyadicBinSeqEquiv =
      { toFun := fun r ↦ ⟨r.1.dyadicBinSeq, isDyadicBinSeq_dyadicBinSeq r.2⟩
        invFun := fun b ↦
          ⟨∑ n ∈ b.2.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n,
            b.2.sum_unitSupport_mem_dyadicUnitOpen⟩
        left_inv := fun r ↦ Subtype.ext (sum_unitSupport_dyadicBinSeq r.2)
        right_inv := fun b ↦ Subtype.ext b.2.dyadicBinSeq_sum_unitSupport } :=
  rfl

/-- Applying `Rat.dyadicBinSeqEquiv` extracts `r.1.dyadicBinSeq`. -/
@[simp, grind =]
lemma dyadicBinSeqEquiv_apply (r : dyadicUnitOpen) :
    dyadicBinSeqEquiv r = ⟨r.1.dyadicBinSeq, isDyadicBinSeq_dyadicBinSeq r.2⟩ :=
  rfl

/-- Applying `Rat.dyadicBinSeqEquiv.symm` sums $1 / 2^n$ over the unit support of $b$. -/
@[simp, grind =]
lemma dyadicBinSeqEquiv_symm_apply (b : {b : ℕ → ℕ // IsDyadicBinSeq b}) :
    dyadicBinSeqEquiv.symm b =
      ⟨∑ n ∈ b.2.finite_unitSupport.toFinset, (1 : ℚ) / (2 : ℚ) ^ n,
        b.2.sum_unitSupport_mem_dyadicUnitOpen⟩ :=
  rfl

end Rat

end BinarySeriesAndBijection

end
