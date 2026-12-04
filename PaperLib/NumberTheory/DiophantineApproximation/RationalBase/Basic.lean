module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Rational-Base Numeration Systems

This module develops arithmetic, canonical representation, admissibility, and logarithmic length
asymptotics for numeration in rational base $p / q$ ($0 < q < p$) over `{0, ..., p - 1}` in
most-significant-element-first (MSE-first) word order `w : List (Fin p)`.

## Main declarations

* `PaperLib.RationalBase.eval`, `PaperLib.RationalBase.scaledEval`: Horner evaluation in `ℚ`,
  cleared-denominator sum in `ℕ`, MSE/LSE expansions (`scaledEval_eq_sum`,
  `scaledEval_eq_sum_reverse`), and bridge identities (`cast_scaledEval_eq_pow_mul_eval`,
  `eval_eq_div_pow`).
* `PaperLib.RationalBase.trimZeros`, `PaperLib.RationalBase.IsCanonical`: leading-zero stripping,
  canonical word predicate, idempotence, evaluation invariance, and prefix closure.
* `PaperLib.RationalBase.rep`: recursive division representation `rep p q n : List (Fin p)` for
  $0 < q < p$, with canonicality, evaluation, injectivity, uniqueness under `Nat.Coprime p q`,
  length monotonicity, and length surjectivity.
* `PaperLib.RationalBase.IsCanonicalAdmissible`, `PaperLib.RationalBase.IsAdmissible`: admissible
  languages, integer-evaluation equivalence, prefix closure, right-extension divisibility criteria,
  and right recurrence (`rep_right_recurrence`).
* `PaperLib.RationalBase.eval_ge_of_isCanonical`, `PaperLib.RationalBase.eval_lt_of_length`,
  `PaperLib.RationalBase.abs_rep_length_sub_logb_le`,
  `PaperLib.RationalBase.isBigO_rep_length_sub_logb`,
  `PaperLib.RationalBase.tendsto_rep_length_div_logb`: exponential value bounds and length
  asymptotic $|\langle n \rangle| = \log_{p/q}(n) + O(1)$.
* Concrete witnesses: base-$3/2$ values (`rep_three_two_one`–`rep_three_two_four`), non-uniqueness
  in non-coprime base $(4, 2)$, and admissibility separation witnesses.

## References

* S. Akiyama, C. Frougny, and J. Sakarovitch, *Powers of rationals modulo 1 and rational base
  number systems*, Israel J. Math. **168** (2008), 53–91, `doi:10.1007/s11856-008-1056-4`.
-/

public section

namespace PaperLib.RationalBase

section Eval

/-- Rational-base Horner evaluation of an MSE-first digit word `w : List (Fin p)` in base
`p / q`, equal to $q^{-1} \sum_{i=0}^{k} a_i (p/q)^i$ for $w = [a_k, \dots, a_0]$ and $q > 0$,
and defaulting to `0` at `q = 0`. -/
@[expose]
def eval (p q : ℕ) (w : List (Fin p)) : ℚ :=
  w.foldl (fun acc d ↦ ((p : ℚ) / q) * acc + (d.val : ℚ) / q) 0

/-- Definitional unfolding of `PaperLib.RationalBase.eval`. -/
lemma eval_def (p q : ℕ) (w : List (Fin p)) :
    eval p q w = w.foldl (fun acc d ↦ ((p : ℚ) / q) * acc + (d.val : ℚ) / q) 0 := rfl

@[simp, grind =]
theorem eval_nil (p q : ℕ) : eval p q [] = 0 := rfl

@[simp, grind =]
theorem eval_singleton (p q : ℕ) (d : Fin p) : eval p q [d] = (d.val : ℚ) / q := by
  simp [eval]

/-- Right-append recurrence for `PaperLib.RationalBase.eval`. -/
@[simp, grind =]
theorem eval_append_singleton (p q : ℕ) (w : List (Fin p)) (d : Fin p) :
    eval p q (w ++ [d]) = ((p : ℚ) / q) * eval p q w + (d.val : ℚ) / q := by
  simp [eval]

/-- Left-cons decomposition for `PaperLib.RationalBase.eval`. -/
theorem eval_cons (p q : ℕ) (d : Fin p) (w : List (Fin p)) :
    eval p q (d :: w) = (d.val : ℚ) / q * ((p : ℚ) / q) ^ w.length + eval p q w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u e ih =>
    rw [← List.cons_append, eval_append_singleton, eval_append_singleton, ih]
    simp only [List.length_append, List.length_singleton, pow_succ']
    ring

/-- Prepending a zero digit leaves `PaperLib.RationalBase.eval` unchanged. -/
@[simp, grind =]
theorem eval_zero_cons (p q : ℕ) (d : Fin p) (hd : d.val = 0) (w : List (Fin p)) :
    eval p q (d :: w) = eval p q w := by
  rw [eval_cons, hd]; simp

/-- Rational-base evaluation is always nonnegative. -/
theorem eval_nonneg (p q : ℕ) (w : List (Fin p)) : 0 ≤ eval p q w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih => rw [eval_append_singleton]; positivity

/-- Cleared-denominator natural-number evaluation of an MSE-first word `w : List (Fin p)`,
satisfying `scaledEval p q w = q ^ w.length * eval p q w` whenever `0 < q`. -/
@[expose]
def scaledEval (p q : ℕ) : List (Fin p) → ℕ
  | [] => 0
  | d :: w => d.val * p ^ w.length + q * scaledEval p q w

@[simp, grind =]
theorem scaledEval_nil (p q : ℕ) : scaledEval p q [] = 0 := rfl

@[simp, grind =]
theorem scaledEval_singleton (p q : ℕ) (d : Fin p) : scaledEval p q [d] = d.val := by
  simp [scaledEval]

/-- Left-cons equation for `PaperLib.RationalBase.scaledEval`. -/
theorem scaledEval_cons (p q : ℕ) (d : Fin p) (w : List (Fin p)) :
    scaledEval p q (d :: w) = d.val * p ^ w.length + q * scaledEval p q w := rfl

@[simp, grind =]
theorem scaledEval_zero_cons (p q : ℕ) (d : Fin p) (hd : d.val = 0) (w : List (Fin p)) :
    scaledEval p q (d :: w) = q * scaledEval p q w := by
  simp [scaledEval_cons, hd]

/-- Right-append recurrence for `PaperLib.RationalBase.scaledEval`. -/
theorem scaledEval_append_singleton (p q : ℕ) (w : List (Fin p)) (d : Fin p) :
    scaledEval p q (w ++ [d]) = p * scaledEval p q w + d.val * q ^ w.length := by
  induction w with
  | nil => simp
  | cons e u ih =>
    rw [List.cons_append, scaledEval_cons, ih, scaledEval_cons, List.length_append,
      List.length_singleton, List.length_cons, pow_succ', pow_succ']
    ring

/-- MSE-first finite-sum formula for `PaperLib.RationalBase.scaledEval`. -/
theorem scaledEval_eq_sum (p q : ℕ) (w : List (Fin p)) :
    scaledEval p q w =
      ∑ i : Fin w.length, q ^ i.val * p ^ (w.length - 1 - i.val) * w[i].val := by
  induction w with
  | nil => simp
  | cons d u ih =>
    rw [scaledEval_cons, ih]
    change d.val * p ^ u.length +
        q * ∑ i : Fin u.length, q ^ i.val * p ^ (u.length - 1 - i.val) * u[i].val =
      ∑ i : Fin (u.length + 1),
        q ^ i.val * p ^ (u.length + 1 - 1 - i.val) * (d :: u)[i].val
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero,
      Fin.val_succ, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [mul_comm d.val (p ^ u.length)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : u.length - (i.val + 1) = u.length - 1 - i.val := by omega
    rw [hsub, pow_succ']; ring

/-- LSE-first finite-sum formula for `PaperLib.RationalBase.scaledEval`, matching
$\sum_{i=0}^{k} q^{k-i} p^i a_i$ without partial indexing. -/
theorem scaledEval_eq_sum_reverse (p q : ℕ) (w : List (Fin p)) :
    scaledEval p q w =
      ∑ i : Fin w.length,
        q ^ (w.length - 1 - i.val) * p ^ i.val * (w.reverse[i.val]'(by simp)).val := by
  rw [scaledEval_eq_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hi : (Fin.revPerm i).val = w.length - 1 - i.val := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hsub : w.length - 1 - (w.length - 1 - i.val) = i.val := by omega
  simp only [List.getElem_reverse, hi, hsub, Fin.getElem_fin]

/-- Cleared-denominator identity relating `scaledEval` and `eval` for positive `q`. -/
theorem cast_scaledEval_eq_pow_mul_eval (p : ℕ) {q : ℕ} (hq : 0 < q) (w : List (Fin p)) :
    (scaledEval p q w : ℚ) = (q : ℚ) ^ w.length * eval p q w := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    rw [scaledEval_append_singleton, eval_append_singleton, List.length_append,
      List.length_singleton]
    push_cast; rw [ih]; field_simp; ring

/-- Rational-base evaluation expressed as `scaledEval` divided by `q ^ w.length` for `0 < q`. -/
theorem eval_eq_div_pow (p : ℕ) {q : ℕ} (hq : 0 < q) (w : List (Fin p)) :
    eval p q w = (scaledEval p q w : ℚ) / (q : ℚ) ^ w.length := by
  have hpow : (q : ℚ) ^ w.length ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  exact eq_div_of_mul_eq hpow
    ((mul_comm _ _).trans (cast_scaledEval_eq_pow_mul_eval p hq w).symm)

end Eval

section Canonical

/-- Strip all leading zero digits from an MSE-first digit word `w : List (Fin p)`. -/
@[expose]
def trimZeros {p : ℕ} : List (Fin p) → List (Fin p)
  | [] => []
  | d :: w => if d.val = 0 then trimZeros w else d :: w

@[simp, grind =]
theorem trimZeros_nil (p : ℕ) : trimZeros ([] : List (Fin p)) = [] := rfl

/-- Step equation for `PaperLib.RationalBase.trimZeros`. -/
theorem trimZeros_cons {p : ℕ} (d : Fin p) (w : List (Fin p)) :
    trimZeros (d :: w) = if d.val = 0 then trimZeros w else d :: w := rfl

@[simp, grind =]
theorem trimZeros_cons_zero {p : ℕ} (d : Fin p) (hd : d.val = 0) (w : List (Fin p)) :
    trimZeros (d :: w) = trimZeros w := by simp [trimZeros_cons, hd]

@[simp, grind =]
theorem trimZeros_cons_of_ne_zero {p : ℕ} (d : Fin p) (hd : d.val ≠ 0) (w : List (Fin p)) :
    trimZeros (d :: w) = d :: w := by simp [trimZeros_cons, hd]

/-- Trimming leading zeros never increases word length. -/
theorem length_trimZeros_le {p : ℕ} (w : List (Fin p)) : (trimZeros w).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons d u ih =>
    by_cases hd : d.val = 0
    · rw [trimZeros_cons_zero d hd u, List.length_cons]; omega
    · rw [trimZeros_cons_of_ne_zero d hd u]

/-- A digit word `w : List (Fin p)` is *canonical* if it has no leading zero digit, i.e.,
every head element of `w` is nonzero. -/
def IsCanonical {p : ℕ} (w : List (Fin p)) : Prop :=
  ∀ d ∈ w.head?, d.val ≠ 0

/-- Definitional unfolding of `PaperLib.RationalBase.IsCanonical`. -/
lemma isCanonical_def {p : ℕ} (w : List (Fin p)) :
    IsCanonical w = (∀ d ∈ w.head?, d.val ≠ 0) := by rfl

/-- Unfolding equivalence for `PaperLib.RationalBase.IsCanonical`. -/
theorem isCanonical_iff {p : ℕ} {w : List (Fin p)} :
    IsCanonical w ↔ ∀ d ∈ w.head?, d.val ≠ 0 := Iff.rfl

@[simp]
theorem isCanonical_nil (p : ℕ) : IsCanonical ([] : List (Fin p)) := by simp [isCanonical_def]

@[simp, grind =]
theorem isCanonical_cons {p : ℕ} (d : Fin p) (w : List (Fin p)) :
    IsCanonical (d :: w) ↔ d.val ≠ 0 := by simp [isCanonical_def]

/-- Characterization of `IsCanonical` on a nonempty word via its head digit. -/
theorem isCanonical_ne_nil_iff {p : ℕ} {w : List (Fin p)} (hw : w ≠ []) :
    IsCanonical w ↔ (w.head hw).val ≠ 0 := by
  cases w with
  | nil => contradiction
  | cons d u => simp

/-- Trimming leading zeros always produces a canonical word. -/
@[simp]
theorem isCanonical_trimZeros {p : ℕ} (w : List (Fin p)) : IsCanonical (trimZeros w) := by
  induction w with
  | nil => simp
  | cons d u ih =>
    by_cases hd : d.val = 0
    · rwa [trimZeros_cons_zero d hd u]
    · rwa [trimZeros_cons_of_ne_zero d hd u, isCanonical_cons]

/-- A word is unchanged by `trimZeros` if and only if it is canonical. -/
@[simp]
theorem trimZeros_eq_self_iff {p : ℕ} {w : List (Fin p)} : trimZeros w = w ↔ IsCanonical w := by
  constructor
  · intro hw
    cases w with
    | nil => simp
    | cons d u =>
      by_cases hd : d.val = 0
      · rw [trimZeros_cons_zero d hd u] at hw
        have hlen := length_trimZeros_le u
        rw [hw, List.length_cons] at hlen; omega
      · rwa [isCanonical_cons]
  · intro hc
    cases w with
    | nil => simp
    | cons d u => exact trimZeros_cons_of_ne_zero d ((isCanonical_cons d u).mp hc) u

/-- Leading-zero trimming is idempotent. -/
@[simp, grind =]
theorem trimZeros_idem {p : ℕ} (w : List (Fin p)) : trimZeros (trimZeros w) = trimZeros w :=
  trimZeros_eq_self_iff.mpr (isCanonical_trimZeros w)

/-- Trimming leading zeros preserves `PaperLib.RationalBase.eval`. -/
@[simp, grind =]
theorem eval_trimZeros (p q : ℕ) (w : List (Fin p)) :
    eval p q (trimZeros w) = eval p q w := by
  induction w with
  | nil => simp
  | cons d u ih =>
    by_cases hd : d.val = 0
    · rw [trimZeros_cons_zero d hd u, eval_zero_cons p q d hd u, ih]
    · rw [trimZeros_cons_of_ne_zero d hd u]

/-- Canonicality is preserved under taking prefixes. -/
theorem IsCanonical.prefix {p : ℕ} {u v : List (Fin p)} (h : IsCanonical (u ++ v)) :
    IsCanonical u := by
  cases u with
  | nil => simp
  | cons d u' => rw [List.cons_append, isCanonical_cons] at h; exact (isCanonical_cons d u').mpr h

/-- Appending any suffix to a nonempty canonical word is fixed by `trimZeros`. -/
theorem trimZeros_append_of_ne_zero {p : ℕ} {u : List (Fin p)} (hu : u ≠ [])
    (hc : IsCanonical u) (v : List (Fin p)) : trimZeros (u ++ v) = u ++ v := by
  cases u with
  | nil => contradiction
  | cons d u' => rw [List.cons_append, trimZeros_cons_of_ne_zero d ((isCanonical_cons d u').mp hc)]

/-- Appending a single digit to a nonempty canonical word is fixed by `trimZeros`. -/
theorem trimZeros_append_singleton_of_ne_zero {p : ℕ} {w : List (Fin p)} (hw : w ≠ [])
    (hc : IsCanonical w) (d : Fin p) : trimZeros (w ++ [d]) = w ++ [d] :=
  trimZeros_append_of_ne_zero hw hc [d]

/-- Characterization of words that trim to the empty word. -/
theorem trimZeros_eq_nil_iff {p : ℕ} {w : List (Fin p)} :
    trimZeros w = [] ↔ ∀ d ∈ w, d.val = 0 := by
  induction w with
  | nil => simp
  | cons d u ih =>
    by_cases hd : d.val = 0
    · simp [trimZeros_cons_zero d hd u, hd, ih]
    · simp [trimZeros_cons_of_ne_zero d hd u, hd]

private theorem trimZeros_append_singleton_of_eq_nil {p : ℕ} {w : List (Fin p)}
    (hw : trimZeros w = []) (d : Fin p) : trimZeros (w ++ [d]) = trimZeros [d] := by
  induction w with
  | nil => simp
  | cons e u ih =>
    by_cases he : e.val = 0
    · rw [trimZeros_cons_zero e he] at hw; rw [List.cons_append, trimZeros_cons_zero e he, ih hw]
    · rw [trimZeros_cons_of_ne_zero e he] at hw; exact False.elim (List.cons_ne_nil _ _ hw)

private theorem trimZeros_append_singleton_of_ne_nil {p : ℕ} {w : List (Fin p)}
    (hw : trimZeros w ≠ []) (d : Fin p) : trimZeros (w ++ [d]) = trimZeros w ++ [d] := by
  induction w with
  | nil => contradiction
  | cons e u ih =>
    by_cases he : e.val = 0
    · rw [trimZeros_cons_zero e he] at hw ⊢; rw [List.cons_append, trimZeros_cons_zero e he, ih hw]
    · rw [trimZeros_cons_of_ne_zero e he] at hw ⊢
      rw [List.cons_append, trimZeros_cons_of_ne_zero e he]

end Canonical

section Representation

/-- Canonical rational-base-$p/q$ representation `rep p q n : List (Fin p)` of a natural number
`n` when `0 < q < p` (and `[]` otherwise), constructed MSE-first via recursive division
`n ↦ (q * n) / p` with trailing digit `(q * n) % p`. -/
@[expose]
def rep (p q n : ℕ) : List (Fin p) :=
  if h : 0 < n ∧ 0 < q ∧ q < p then
    rep p q ((q * n) / p) ++ [⟨(q * n) % p, Nat.mod_lt _ (by omega)⟩]
  else
    []
termination_by n
decreasing_by
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right h.2.2 h.1)

@[simp, grind =]
theorem rep_zero (p q : ℕ) : rep p q 0 = [] := by simp [rep]

/-- Recursive equation for `PaperLib.RationalBase.rep` at positive `n` with `0 < q < p`. -/
theorem rep_pos_rec {p q n : ℕ} (hn : 0 < n) (hq : 0 < q) (hpq : q < p) :
    rep p q n = rep p q ((q * n) / p) ++ [⟨(q * n) % p, Nat.mod_lt _ (by omega)⟩] := by
  rw [rep]; simp [hn, hq, hpq]

private theorem rep_eq_nil_of_not_cond {p q n : ℕ} (h : ¬ (0 < n ∧ 0 < q ∧ q < p)) :
    rep p q n = [] := by rw [rep]; simp [h]

/-- Every canonical representation `rep p q n` has no leading zero digit. -/
@[simp]
theorem isCanonical_rep (p q n : ℕ) : IsCanonical (rep p q n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 0 < n ∧ 0 < q ∧ q < p
    · rcases h with ⟨hn, hq, hpq⟩
      rw [rep_pos_rec hn hq hpq]
      set n₁ := (q * n) / p
      have hn₁_lt : n₁ < n := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hpq hn)
      rcases Nat.eq_zero_or_pos n₁ with h0 | hpos
      · have hqn_lt : q * n < p := (Nat.div_eq_zero_iff.mp h0).resolve_left (by omega)
        rw [h0, rep_zero, List.nil_append, isCanonical_cons]
        simpa [Nat.mod_eq_of_lt hqn_lt] using (Nat.mul_pos hq hn).ne'
      · have hne₁ : rep p q n₁ ≠ [] := by
          rw [rep_pos_rec hpos hq hpq]
          exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        rw [← trimZeros_eq_self_iff, trimZeros_append_singleton_of_ne_zero hne₁ (ih n₁ hn₁_lt)]
    · rw [rep_eq_nil_of_not_cond h]; simp

/-- For `0 < q < p`, `rep p q n` is empty if and only if `n = 0`. -/
theorem rep_eq_nil_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p) {n : ℕ} :
    rep p q n = [] ↔ n = 0 := by
  constructor
  · intro hnil; by_contra hn0
    rw [rep_pos_rec (Nat.pos_of_ne_zero hn0) hq hpq] at hnil
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hnil
  · rintro rfl; exact rep_zero p q

/-- Rational-base evaluation of `rep p q n` equals `n` whenever `0 < q < p`. -/
theorem eval_rep {p q : ℕ} (hq : 0 < q) (hpq : q < p) (n : ℕ) :
    eval p q (rep p q n) = (n : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt : (q * n) / p < n := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hpq hn)
      rw [rep_pos_rec hn hq hpq, eval_append_singleton, ih _ hlt]
      have hdivQ : (p : ℚ) * (((q * n) / p : ℕ) : ℚ) + (((q * n) % p : ℕ) : ℚ) =
          (q : ℚ) * (n : ℚ) := by exact_mod_cast Nat.div_add_mod (q * n) p
      calc ((p : ℚ) / q) * (((q * n) / p : ℕ) : ℚ) + (((q * n) % p : ℕ) : ℚ) / q
          = ((p : ℚ) * (((q * n) / p : ℕ) : ℚ) + (((q * n) % p : ℕ) : ℚ)) / q := by ring
        _ = ((q : ℚ) * (n : ℚ)) / q := by rw [hdivQ]
        _ = (n : ℚ) := by field_simp

/-- Cleared-denominator value of `rep p q n` for `0 < q < p`. -/
theorem scaledEval_rep {p q : ℕ} (hq : 0 < q) (hpq : q < p) (n : ℕ) :
    scaledEval p q (rep p q n) = q ^ (rep p q n).length * n := by
  exact_mod_cast (by
    rw [cast_scaledEval_eq_pow_mul_eval p hq, eval_rep hq hpq]; push_cast; rfl :
      (scaledEval p q (rep p q n) : ℚ) = ((q ^ (rep p q n).length * n : ℕ) : ℚ))

/-- The canonical representation map `rep p q` is injective whenever `0 < q < p`. -/
theorem rep_injective {p q : ℕ} (hq : 0 < q) (hpq : q < p) : Function.Injective (rep p q) := by
  intro m n hmn
  have hev : eval p q (rep p q m) = eval p q (rep p q n) := congrArg (eval p q) hmn
  rw [eval_rep hq hpq m, eval_rep hq hpq n] at hev
  exact_mod_cast hev

/-- **Uniqueness under coprimality (canonical words)**: if `0 < q < p` and `Nat.Coprime p q`,
any canonical word `w` evaluating to `n : ℕ` equals `rep p q n`. -/
theorem eq_rep_of_isCanonical_of_eval_eq {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {w : List (Fin p)} (hc : IsCanonical w)
    (hw : eval p q w = (n : ℚ)) : w = rep p q n := by
  induction w using List.reverseRecOn generalizing n with
  | nil =>
    simp only [eval_nil] at hw
    have hn0 : n = 0 := by exact_mod_cast hw.symm
    subst hn0; simp
  | append_singleton u d ih =>
    have hse : scaledEval p q (u ++ [d]) = q ^ (u.length + 1) * n := by
      exact_mod_cast (by
        rw [cast_scaledEval_eq_pow_mul_eval p hq, hw, List.length_append, List.length_singleton]
        push_cast; rfl : (scaledEval p q (u ++ [d]) : ℚ) = ((q ^ (u.length + 1) * n : ℕ) : ℚ))
    rw [scaledEval_append_singleton, pow_succ] at hse
    have hdvd_mul : q ^ u.length ∣ p * scaledEval p q u :=
      (Nat.dvd_add_left (dvd_mul_left (q ^ u.length) d.val)).mp ⟨q * n, by linarith⟩
    rcases (hcop.symm.pow_left u.length).dvd_of_dvd_mul_left hdvd_mul with ⟨m, hm⟩
    have hev_u : eval p q u = (m : ℚ) := by
      rw [eval_eq_div_pow p hq, hm]; push_cast
      have hpow0 : (q : ℚ) ^ u.length ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
      field_simp
    have hu_eq : u = rep p q m := ih hc.prefix hev_u
    have hrel : p * m + d.val = q * n := Nat.eq_of_mul_eq_mul_left (pow_pos hq u.length) (by
      calc q ^ u.length * (p * m + d.val)
          = p * (q ^ u.length * m) + d.val * q ^ u.length := by ring
        _ = p * scaledEval p q u + d.val * q ^ u.length := by rw [hm]
        _ = q ^ u.length * (q * n) := by linarith)
    have hm_div : m = (q * n) / p := by
      rw [← hrel, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt d.isLt, add_zero]
    have hd_mod : d.val = (q * n) % p := by
      rw [← hrel, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      rw [hn_eq, mul_zero] at hrel
      have hm0 : m = 0 := (Nat.mul_eq_zero.mp (by omega : p * m = 0)).resolve_left (by omega)
      have hu_nil : u = [] := by rw [hu_eq, hm0, rep_zero]
      rw [hu_nil, List.nil_append, isCanonical_cons] at hc
      exact hc (by omega)
    rw [rep_pos_rec hn_pos hq hpq, hu_eq, hm_div]
    congr 2; exact Fin.ext hd_mod

/-- **Uniqueness under coprimality**: if `0 < q < p` and `Nat.Coprime p q`, any word `w`
evaluating to `n : ℕ` trims to `rep p q n`. -/
theorem trimZeros_eq_rep_of_eval_eq {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {w : List (Fin p)} (hw : eval p q w = (n : ℚ)) :
    trimZeros w = rep p q n :=
  eq_rep_of_isCanonical_of_eval_eq hq hpq hcop (isCanonical_trimZeros w)
    (by rwa [eval_trimZeros])

/-- Word length of `rep p q n` is monotone in `n`. -/
theorem monotone_length_rep (p q : ℕ) : Monotone (fun n ↦ (rep p q n).length) := by
  intro m n hmn; dsimp only
  by_cases hcond : 0 < q ∧ q < p
  · rcases hcond with ⟨hq, hpq⟩
    induction n using Nat.strong_induction_on generalizing m with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hmn
        have hlt : (q * n) / p < n :=
          Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hpq hn_pos)
        rw [rep_pos_rec hm_pos hq hpq, rep_pos_rec hn_pos hq hpq, List.length_append,
          List.length_append, List.length_singleton, List.length_singleton]
        exact Nat.add_le_add_right
          (ih _ hlt (Nat.div_le_div_right (Nat.mul_le_mul_left q hmn))) 1
  · rw [rep_eq_nil_of_not_cond (fun h ↦ hcond h.2), rep_eq_nil_of_not_cond (fun h ↦ hcond h.2)]

/-- For `0 < q < p`, every word length `k : ℕ` is attained by `rep p q n` for some `n`. -/
theorem exists_rep_length_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p) (k : ℕ) :
    ∃ n : ℕ, (rep p q n).length = k := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    let n : ℕ := (p * m) / q + 1
    have hqn : q * n = q * ((p * m) / q) + q := by dsimp [n]; ring
    have hdiv_add := Nat.div_add_mod (p * m) q
    have hmod_lt : (p * m) % q < q := Nat.mod_lt _ hq
    have hlow : m * p ≤ q * n := by
      have _hmul : p * m < q * n := by omega
      rw [mul_comm]
      omega
    have hhigh : q * n < (m + 1) * p := by
      have hle : q * ((p * m) / q) ≤ p * m := Nat.mul_div_le (p * m) q
      nlinarith
    exact ⟨n, by rw [rep_pos_rec (Nat.succ_pos _) hq hpq, List.length_append,
      List.length_singleton, Nat.div_eq_of_lt_le hlow hhigh, hm]⟩

end Representation

section Admissible

/-- A digit word `w : List (Fin p)` is *canonically admissible* in base `p / q` if it equals
`rep p q n` for some `n : ℕ`. -/
def IsCanonicalAdmissible (p q : ℕ) (w : List (Fin p)) : Prop := ∃ n : ℕ, w = rep p q n

/-- Definitional unfolding of `PaperLib.RationalBase.IsCanonicalAdmissible`. -/
lemma isCanonicalAdmissible_def (p q : ℕ) (w : List (Fin p)) :
    IsCanonicalAdmissible p q w = (∃ n : ℕ, w = rep p q n) := by rfl

/-- Unfolding characterization of `PaperLib.RationalBase.IsCanonicalAdmissible`. -/
@[grind =]
theorem isCanonicalAdmissible_iff {p q : ℕ} {w : List (Fin p)} :
    IsCanonicalAdmissible p q w ↔ ∃ n : ℕ, w = rep p q n := Iff.rfl

/-- A digit word `w : List (Fin p)` is *admissible* in base `p / q` if stripping leading zeros
yields `rep p q n` for some `n : ℕ`. -/
def IsAdmissible (p q : ℕ) (w : List (Fin p)) : Prop := ∃ n : ℕ, trimZeros w = rep p q n

/-- Definitional unfolding of `PaperLib.RationalBase.IsAdmissible`. -/
lemma isAdmissible_def (p q : ℕ) (w : List (Fin p)) :
    IsAdmissible p q w = (∃ n : ℕ, trimZeros w = rep p q n) := by rfl

/-- Unfolding characterization of `PaperLib.RationalBase.IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff {p q : ℕ} {w : List (Fin p)} :
    IsAdmissible p q w ↔ ∃ n : ℕ, trimZeros w = rep p q n := Iff.rfl

/-- Under `0 < q < p` and coprimality, admissibility is equivalent to evaluating to a natural
number. -/
theorem isAdmissible_iff_exists_eval_nat {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {w : List (Fin p)} :
    IsAdmissible p q w ↔ ∃ n : ℕ, eval p q w = (n : ℚ) := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← eval_trimZeros, hn, eval_rep hq hpq]⟩
  · rintro ⟨n, hn⟩; exact ⟨n, trimZeros_eq_rep_of_eval_eq hq hpq hcop hn⟩

/-- Canonical admissibility is equivalent to admissibility together with canonicality. -/
theorem isCanonicalAdmissible_iff_isAdmissible_and_isCanonical (p q : ℕ) (w : List (Fin p)) :
    IsCanonicalAdmissible p q w ↔ IsAdmissible p q w ∧ IsCanonical w := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, trimZeros_eq_self_iff.mpr (isCanonical_rep p q n)⟩, isCanonical_rep p q n⟩
  · rintro ⟨⟨n, hn⟩, hc⟩; exact ⟨n, by rwa [← trimZeros_eq_self_iff.mpr hc]⟩

private theorem rep_append_singleton_of_dvd {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {n : ℕ} {d : Fin p} (hdvd : q ∣ p * n + d.val) (hpos : 0 < p * n + d.val) :
    ∃ m : ℕ, rep p q n ++ [d] = rep p q m := by
  rcases hdvd with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    rw [hm_eq, mul_zero] at hm; omega
  have hdiv : (q * m) / p = n := by
    rw [← hm, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt d.isLt, add_zero]
  have hmod : (q * m) % p = d.val := by
    rw [← hm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
  refine ⟨m, ?_⟩
  rw [rep_pos_rec hm_pos hq hpq, hdiv]; congr 2; exact Fin.ext hmod.symm

/-- Right-extension divisibility criterion for `IsCanonicalAdmissible` when `0 < q < p`. -/
theorem isCanonicalAdmissible_append_singleton_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {w : List (Fin p)} {d : Fin p} :
    IsCanonicalAdmissible p q (w ++ [d]) ↔
      ∃ n : ℕ, w = rep p q n ∧ q ∣ p * n + d.val ∧ (n = 0 → d.val ≠ 0) := by
  constructor
  · rintro ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_contra hm0; have hm_eq : m = 0 := by omega
      rw [hm_eq, rep_zero] at hm
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hm
    rw [rep_pos_rec hm_pos hq hpq] at hm
    obtain ⟨hw_eq, hd_eq⟩ := List.append_inj' hm (by simp)
    injection hd_eq with hd_eq'
    have hmul : p * ((q * m) / p) + d.val = q * m := by
      rw [congrArg Fin.val hd_eq']; exact Nat.div_add_mod (q * m) p
    refine ⟨(q * m) / p, hw_eq, ⟨m, hmul⟩, fun hn0 ↦ ?_⟩
    have hqm : 0 < q * m := Nat.mul_pos hq hm_pos
    rw [hn0, mul_zero, zero_add] at hmul; omega
  · rintro ⟨n, rfl, hdvd, hnz⟩
    have hpos : 0 < p * n + d.val := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact Nat.pos_of_ne_zero (by simpa using hnz rfl)
      · exact Nat.add_pos_left (Nat.mul_pos (by omega) hn_pos) _
    exact rep_append_singleton_of_dvd hq hpq hdvd hpos

/-- Right-extension divisibility criterion for `IsAdmissible` when `0 < q < p`. -/
theorem isAdmissible_append_singleton_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {w : List (Fin p)} {d : Fin p} :
    IsAdmissible p q (w ++ [d]) ↔
      ∃ n : ℕ, trimZeros w = rep p q n ∧ q ∣ p * n + d.val := by
  constructor
  · rintro ⟨m, hm⟩
    by_cases htw : trimZeros w = []
    · refine ⟨0, by simp [htw], ?_⟩
      rw [trimZeros_append_singleton_of_eq_nil htw d] at hm
      by_cases hd0 : d.val = 0
      · simp [hd0]
      · rw [trimZeros_cons_of_ne_zero d hd0 [], ← List.nil_append [d]] at hm
        obtain ⟨n, hnil, hdvd, -⟩ :=
          (isCanonicalAdmissible_append_singleton_iff hq hpq).mp ⟨m, hm⟩
        simpa [(rep_eq_nil_iff hq hpq).mp hnil.symm] using hdvd
    · rw [trimZeros_append_singleton_of_ne_nil htw d] at hm
      obtain ⟨n, htw_eq, hdvd, _⟩ :=
        (isCanonicalAdmissible_append_singleton_iff hq hpq).mp ⟨m, hm⟩
      exact ⟨n, htw_eq, hdvd⟩
  · rintro ⟨n, htw, hdvd⟩
    by_cases hzero : p * n + d.val = 0
    · have hn0 : n = 0 := by
        by_contra hn_ne
        have := Nat.mul_pos (by omega : 0 < p) (Nat.pos_of_ne_zero hn_ne); omega
      have htw_nil : trimZeros w = [] := by rw [htw, hn0, rep_zero]
      exact ⟨0, by rw [trimZeros_append_singleton_of_eq_nil htw_nil d,
        trimZeros_cons_zero d (by omega), trimZeros_nil, rep_zero]⟩
    · obtain ⟨m, hm⟩ := rep_append_singleton_of_dvd hq hpq hdvd (Nat.pos_of_ne_zero hzero)
      refine ⟨m, ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have htw_nil : trimZeros w = [] := by simpa using htw
        rw [trimZeros_append_singleton_of_eq_nil htw_nil d,
          trimZeros_cons_of_ne_zero d (by omega) []]
        simpa using hm
      · have htw_ne : trimZeros w ≠ [] := by
          rw [htw]; intro hnil; have := (rep_eq_nil_iff hq hpq).mp hnil; omega
        rw [trimZeros_append_singleton_of_ne_nil htw_ne d, htw, hm]

/-- Right-extension criterion for `IsCanonicalAdmissible` starting from `rep p q n`. -/
theorem isCanonicalAdmissible_rep_append_singleton_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (n : ℕ) (d : Fin p) :
    IsCanonicalAdmissible p q (rep p q n ++ [d]) ↔ q ∣ p * n + d.val ∧ (n = 0 → d.val ≠ 0) := by
  rw [isCanonicalAdmissible_append_singleton_iff hq hpq]
  exact ⟨fun ⟨m, hm, hdvd, hnz⟩ ↦ rep_injective hq hpq hm ▸ ⟨hdvd, hnz⟩,
    fun ⟨hdvd, hnz⟩ ↦ ⟨n, rfl, hdvd, hnz⟩⟩

/-- Right-extension divisibility criterion for `IsAdmissible` starting from `rep p q n`. -/
theorem isAdmissible_rep_append_singleton_iff {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (n : ℕ) (d : Fin p) :
    IsAdmissible p q (rep p q n ++ [d]) ↔ q ∣ p * n + d.val := by
  rw [isAdmissible_append_singleton_iff hq hpq]
  constructor
  · rintro ⟨m, hm, hdvd⟩
    rw [trimZeros_eq_self_iff.mpr (isCanonical_rep p q n)] at hm
    obtain rfl := rep_injective hq hpq hm; exact hdvd
  · intro hdvd; exact ⟨n, trimZeros_eq_self_iff.mpr (isCanonical_rep p q n), hdvd⟩

/-- Canonical admissibility is prefix-closed. -/
theorem IsCanonicalAdmissible.prefix {p q : ℕ} {u v : List (Fin p)}
    (h : IsCanonicalAdmissible p q (u ++ v)) : IsCanonicalAdmissible p q u := by
  by_cases hcond : 0 < q ∧ q < p
  · rcases hcond with ⟨hq, hpq⟩
    induction v using List.reverseRecOn generalizing u with
    | nil => simpa using h
    | append_singleton v' d ih =>
      rw [← List.append_assoc] at h
      obtain ⟨n, hEq, -⟩ := (isCanonicalAdmissible_append_singleton_iff hq hpq).mp h
      exact ih ⟨n, hEq⟩
  · rcases h with ⟨n, hn⟩
    rw [rep_eq_nil_of_not_cond (fun hc ↦ hcond hc.2)] at hn
    exact ⟨0, by rw [(List.append_eq_nil_iff.mp hn).1, rep_zero]⟩

/-- Admissibility is prefix-closed. -/
theorem IsAdmissible.prefix {p q : ℕ} {u v : List (Fin p)}
    (h : IsAdmissible p q (u ++ v)) : IsAdmissible p q u := by
  by_cases hcond : 0 < q ∧ q < p
  · rcases hcond with ⟨hq, hpq⟩
    induction v using List.reverseRecOn generalizing u with
    | nil => simpa using h
    | append_singleton v' d ih =>
      rw [← List.append_assoc] at h
      obtain ⟨n, hEq, -⟩ := (isAdmissible_append_singleton_iff hq hpq).mp h
      exact ih ⟨n, hEq⟩
  · rcases h with ⟨n, hn⟩
    rw [rep_eq_nil_of_not_cond (fun hc ↦ hcond hc.2), trimZeros_eq_nil_iff] at hn
    exact ⟨0, by
      rw [rep_zero, trimZeros_eq_nil_iff]
      exact fun d hd ↦ hn d (List.mem_append_left v hd)⟩

/-- Right-recurrence equations for `rep p q n` at positive `n` with `0 < q < p`. -/
theorem rep_right_recurrence {p q n : ℕ} (hn : 0 < n) (hq : 0 < q) (hpq : q < p) :
    let n₁ := (q * n) / p
    let a₀ : Fin p := ⟨(q * n) % p, Nat.mod_lt _ (by omega)⟩
    a₀.val = (q * n) % p ∧ rep p q n = rep p q n₁ ++ [a₀] ∧
      q * n = p * n₁ + a₀.val ∧ (p * n₁ + a₀.val) % q = 0 := by
  refine ⟨rfl, rep_pos_rec hn hq hpq, (Nat.div_add_mod (q * n) p).symm, ?_⟩
  dsimp only; rw [Nat.div_add_mod (q * n) p, Nat.mul_mod_right]

end Admissible

section Asymptotics

/-- Lower bound on `eval p q w` for any nonempty canonical word `w` with `0 < q`. -/
theorem eval_ge_of_isCanonical {p q : ℕ} (hq : 0 < q) {w : List (Fin p)} (hw : w ≠ [])
    (hc : IsCanonical w) :
    (1 / (q : ℚ)) * ((p : ℚ) / q) ^ (w.length - 1) ≤ eval p q w := by
  cases w with
  | nil => contradiction
  | cons d u =>
    rw [isCanonical_cons] at hc
    have hd_ge : (1 : ℚ) ≤ (d.val : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hc)
    have hdiv_ge : (1 : ℚ) / q ≤ (d.val : ℚ) / q :=
      div_le_div_of_nonneg_right hd_ge (Nat.cast_pos.mpr hq).le
    have hlead : (1 / (q : ℚ)) * ((p : ℚ) / q) ^ u.length ≤
        (d.val : ℚ) / q * ((p : ℚ) / q) ^ u.length :=
      mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
    rw [List.length_cons, Nat.add_sub_cancel, eval_cons]
    exact le_add_of_le_of_nonneg hlead (eval_nonneg p q u)

private theorem eval_le_geom_bound {p q : ℕ} (hq : 0 < q) (hpq : q < p) (w : List (Fin p)) :
    eval p q w ≤ (((p : ℚ) - 1) / ((p : ℚ) - q)) * (((p : ℚ) / q) ^ w.length - 1) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpq0 : (p : ℚ) - q ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hpq)).ne'
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    rw [eval_append_singleton, List.length_append, List.length_singleton]
    have hd_le : (d.val : ℚ) ≤ (p : ℚ) - 1 := by
      have : (d.val : ℚ) + 1 ≤ p := by exact_mod_cast d.isLt
      linarith
    have hdig : (d.val : ℚ) / q ≤ ((p : ℚ) - 1) / q :=
      div_le_div_of_nonneg_right hd_le (Nat.cast_pos.mpr hq).le
    have hstep : ((p : ℚ) / q) * eval p q u + (d.val : ℚ) / q ≤
        ((p : ℚ) / q) *
          ((((p : ℚ) - 1) / ((p : ℚ) - q)) * (((p : ℚ) / q) ^ u.length - 1)) +
          ((p : ℚ) - 1) / q :=
      add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) hdig
    have hid :
        ((p : ℚ) / q) * ((((p : ℚ) - 1) / ((p : ℚ) - q)) * (((p : ℚ) / q) ^ u.length - 1)) +
          ((p : ℚ) - 1) / q =
        (((p : ℚ) - 1) / ((p : ℚ) - q)) * (((p : ℚ) / q) ^ (u.length + 1) - 1) := by
      rw [pow_succ']; field_simp; ring
    exact hstep.trans_eq hid

/-- Upper bound on `eval p q w` in terms of `w.length` for nonempty words when `0 < q < p`. -/
theorem eval_lt_of_length {p q : ℕ} (hq : 0 < q) (hpq : q < p) {w : List (Fin p)}
    (hw : w ≠ []) :
    eval p q w <
      ((p : ℚ) * ((p : ℚ) - 1)) / ((q : ℚ) * ((p : ℚ) - q)) * ((p : ℚ) / q) ^ (w.length - 1) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hp_gt_one : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have hpq_pos : (0 : ℚ) < (p : ℚ) - q := sub_pos.mpr (Nat.cast_lt.mpr hpq)
  have hcoeff_pos : 0 < ((p : ℚ) - 1) / ((p : ℚ) - q) := div_pos (by linarith) hpq_pos
  have hlen : w.length = (w.length - 1) + 1 := by
    have := List.length_pos_of_ne_nil hw; omega
  have hstrict : (((p : ℚ) - 1) / ((p : ℚ) - q)) * (((p : ℚ) / q) ^ w.length - 1) <
      (((p : ℚ) - 1) / ((p : ℚ) - q)) * ((p : ℚ) / q) ^ w.length :=
    mul_lt_mul_of_pos_left (by linarith) hcoeff_pos
  have heq : (((p : ℚ) - 1) / ((p : ℚ) - q)) * ((p : ℚ) / q) ^ w.length =
      ((p : ℚ) * ((p : ℚ) - 1)) / ((q : ℚ) * ((p : ℚ) - q)) *
        ((p : ℚ) / q) ^ (w.length - 1) := by
    conv_lhs => rw [hlen, pow_succ']
    field_simp
  exact ((eval_le_geom_bound hq hpq w).trans_lt hstrict).trans_eq heq

/-- Bounded logarithmic error for word length: `|(rep p q n).length - logb (p/q) n| ≤ C`
for all `n ≥ 1` whenever `0 < q < p`. -/
theorem abs_rep_length_sub_logb_le {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |((rep p q n).length : ℝ) - Real.logb ((p : ℝ) / q) n| ≤ C := by
  let b : ℝ := (p : ℝ) / q
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hb_gt : 1 < b := (one_lt_div hqR).mpr (Nat.cast_lt.mpr hpq)
  let M : ℝ := ((p : ℝ) * ((p : ℝ) - 1)) / ((q : ℝ) * ((p : ℝ) - q))
  have hp1R : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hM_pos : 0 < M :=
    div_pos (mul_pos hpR hp1R) (mul_pos hqR (sub_pos.mpr (Nat.cast_lt.mpr hpq)))
  refine ⟨1 + |Real.logb b q| + |Real.logb b M|, fun n hn ↦ ?_⟩
  have hne : rep p q n ≠ [] := fun hnil ↦
    (Nat.pos_of_ne_zero (by omega)).ne' ((rep_eq_nil_iff hq hpq).mp hnil)
  have hk_pos : 1 ≤ (rep p q n).length := List.length_pos_of_ne_nil hne
  have hev_eq : eval p q (rep p q n) = (n : ℚ) := eval_rep hq hpq n
  have hlowQ := eval_ge_of_isCanonical hq hne (isCanonical_rep p q n)
  have hhighQ := eval_lt_of_length hq hpq hne
  rw [hev_eq] at hlowQ hhighQ
  have hlowR : (1 / (q : ℝ)) * b ^ ((rep p q n).length - 1) ≤ (n : ℝ) := by
    simpa [b] using Rat.cast_le (K := ℝ).mpr hlowQ
  have hhighR : (n : ℝ) < M * b ^ ((rep p q n).length - 1) := by
    simpa [b, M] using Rat.cast_lt (K := ℝ).mpr hhighQ
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < b ^ ((rep p q n).length - 1) := pow_pos (zero_lt_one.trans hb_gt) _
  have hpow_logb : Real.logb b (b ^ ((rep p q n).length - 1)) =
      ((rep p q n).length : ℝ) - 1 := by
    rw [Real.logb_pow, Real.logb_self_eq_one hb_gt, mul_one, Nat.cast_sub hk_pos, Nat.cast_one]
  have hlow_mul : b ^ ((rep p q n).length - 1) ≤ (q : ℝ) * n := by
    calc b ^ ((rep p q n).length - 1)
        = (q : ℝ) * ((1 / (q : ℝ)) * b ^ ((rep p q n).length - 1)) := by field_simp
      _ ≤ (q : ℝ) * n := mul_le_mul_of_nonneg_left hlowR hqR.le
  have hlog_low : ((rep p q n).length : ℝ) - 1 ≤ Real.logb b q + Real.logb b n := by
    have h1 := Real.logb_le_logb_of_le hb_gt hpow_pos hlow_mul
    rwa [hpow_logb, Real.logb_mul hqR.ne' hnR_pos.ne'] at h1
  have hlog_high : Real.logb b n < Real.logb b M + (((rep p q n).length : ℝ) - 1) := by
    have h1 := Real.logb_lt_logb hb_gt hnR_pos hhighR
    rwa [Real.logb_mul hM_pos.ne' hpow_pos.ne', hpow_logb] at h1
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [le_abs_self (Real.logb b M), abs_nonneg (Real.logb b q)]
  · linarith [le_abs_self (Real.logb b q), abs_nonneg (Real.logb b M)]

/-- Big-$O$ length asymptotic: `|(rep p q n).length - logb (p/q) n| = O(1)` as `n → ∞`. -/
theorem isBigO_rep_length_sub_logb {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((rep p q n).length : ℝ) - Real.logb ((p : ℝ) / q) n)
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := abs_rep_length_sub_logb_le hq hpq
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simpa [Real.norm_eq_abs] using hC n hn

/-- First-order ratio asymptotic: `(rep p q n).length / logb (p/q) n → 1` as `n → ∞`. -/
theorem tendsto_rep_length_div_logb {p q : ℕ} (hq : 0 < q) (hpq : q < p) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((rep p q n).length : ℝ) / Real.logb ((p : ℝ) / q) n)
      Filter.atTop (nhds 1) := by
  let b : ℝ := (p : ℝ) / q
  have hb_gt : 1 < b := (one_lt_div (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr hpq)
  obtain ⟨C, hC⟩ := abs_rep_length_sub_logb_le hq hpq
  have hC_div : Filter.Tendsto (fun n : ℕ ↦ C / Real.logb b n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_logb_atTop hb_gt).comp tendsto_natCast_atTop_atTop)
  have hdiff : Filter.Tendsto
      (fun n : ℕ ↦ (((rep p q n).length : ℝ) / Real.logb b n) - 1) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hC_div
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.logb b n :=
      Real.logb_pos hb_gt (by exact_mod_cast (by omega : 1 < n))
    have hrew : (((rep p q n).length : ℝ) / Real.logb b n) - 1 =
        (((rep p q n).length : ℝ) - Real.logb b n) / Real.logb b n := by
      field_simp [hlog_pos.ne']
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (hC n (by omega)) hlog_pos.le
  simpa using hdiff.add_const (1 : ℝ)

end Asymptotics

section Witnesses

/-- Base-$3/2$ witness: `rep 3 2 1 = [2]`. -/
theorem rep_three_two_one : rep 3 2 1 = [⟨2, by omega⟩] := by
  rw [rep_pos_rec (by omega) (by omega) (by omega)]; simp

/-- Base-$3/2$ witness: `rep 3 2 2 = [2, 1]`. -/
theorem rep_three_two_two : rep 3 2 2 = [⟨2, by omega⟩, ⟨1, by omega⟩] := by
  rw [rep_pos_rec (by omega) (by omega) (by omega)]
  have hdiv : (2 * 2) / 3 = 1 := rfl
  rw [hdiv, rep_three_two_one]; rfl

/-- Base-$3/2$ witness: `rep 3 2 3 = [2, 1, 0]`. -/
theorem rep_three_two_three :
    rep 3 2 3 = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] := by
  rw [rep_pos_rec (by omega) (by omega) (by omega)]
  have hdiv : (2 * 3) / 3 = 2 := rfl
  rw [hdiv, rep_three_two_two]; rfl

/-- Base-$3/2$ witness: `rep 3 2 4 = [2, 1, 2]`. -/
theorem rep_three_two_four :
    rep 3 2 4 = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by
  rw [rep_pos_rec (by omega) (by omega) (by omega)]
  have hdiv : (2 * 4) / 3 = 2 := rfl
  rw [hdiv, rep_three_two_two]; rfl

/-- Non-coprime base-$(4, 2)$ representation of `1` is `[2]`. -/
theorem rep_four_two_one : rep 4 2 1 = [⟨2, by omega⟩] := by
  rw [rep_pos_rec (by omega) (by omega) (by omega)]; simp

/-- Non-coprime counterexample left word `[1, 0]` evaluates to `1` in base `4/2`. -/
theorem eval_four_two_witness_left :
    eval 4 2 [⟨1, by omega⟩, ⟨0, by omega⟩] = 1 := by
  rw [eval_cons]; norm_num

/-- Non-coprime counterexample right word `[2]` evaluates to `1` in base `4/2`. -/
theorem eval_four_two_witness_right : eval 4 2 [⟨2, by omega⟩] = 1 := by
  rw [eval_singleton]; norm_num

/-- Sharpness of coprimality in `trimZeros_eq_rep_of_eval_eq`: in non-coprime base `(4, 2)`,
`[1, 0]` is canonical and evaluates to `1`, yet `trimZeros [1, 0] ≠ rep 4 2 1`. -/
theorem trimZeros_four_two_witness_ne_rep :
    trimZeros [⟨1, by omega⟩, ⟨0, by omega⟩] ≠ rep 4 2 1 := by
  rw [trimZeros_cons_of_ne_zero _ (by simp), rep_four_two_one]; decide

/-- Negative admissibility witness in base `3/2`: `[1]` is not admissible. -/
theorem not_isAdmissible_three_two_singleton_one : ¬ IsAdmissible 3 2 [⟨1, by omega⟩] := by
  intro hadm
  obtain ⟨n, hn⟩ := (isAdmissible_iff_exists_eval_nat (by omega) (by omega) (by decide)).mp hadm
  rw [eval_singleton] at hn
  have h2N : 1 = 2 * n := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (n : ℚ))
  omega

/-- Separation witness between `IsAdmissible` and `IsCanonicalAdmissible`: `[0, 2]` is
admissible in base `3/2` (`trimZeros [0, 2] = rep 3 2 1`) but not canonically admissible. -/
theorem isAdmissible_three_two_zero_two :
    IsAdmissible 3 2 [⟨0, by omega⟩, ⟨2, by omega⟩] ∧
      ¬ IsCanonicalAdmissible 3 2 [⟨0, by omega⟩, ⟨2, by omega⟩] := by
  refine ⟨⟨1, ?_⟩, fun hcan ↦ ?_⟩
  · rw [trimZeros_cons_zero _ rfl, trimZeros_cons_of_ne_zero _ (by decide), rep_three_two_one]
  · obtain ⟨-, hc⟩ := (isCanonicalAdmissible_iff_isAdmissible_and_isCanonical 3 2 _).mp hcan
    rw [isCanonical_cons] at hc; exact hc rfl

end Witnesses

end PaperLib.RationalBase
