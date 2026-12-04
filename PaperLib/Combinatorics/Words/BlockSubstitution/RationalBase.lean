module

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import TauCeti.Data.Nat.Digits

/-!
# Rational Base Numeration Systems, Akiyama–Frougny–Sakarovitch Expansions, and Sesquinary Parity

For integers $1 \le q < p$, every natural number $n \in \mathbb{N}$ admits a canonical finite
expansion in rational base $p / q$ produced by iterating the step map
$n \mapsto q \lfloor n / p \rfloor$ (`PaperLib.Nat.ratBaseStep`) and recording remainders
$n \bmod p$ over the digit alphabet $\{0, 1, \dots, p - 1\}$ (`PaperLib.Nat.ratBaseDigits` least
significant digit first, `PaperLib.Nat.ratBaseWord` most significant digit first). When
$\gcd(p, q) = 1$, this expansion is the unique representation of $n$ as a finite or summable power
series $\sum_{i \ge 0} d_i (p / q)^i$ with digits $d_i \in \{0, \dots, p - 1\}$ (up to leading
zeros in most-significant-first words or vanishing high-order series terms).

Multiplying the input by $q$ and scaling weights by $1 / q$ yields the
Akiyama–Frougny–Sakarovitch $\frac{1}{q} \cdot \frac{p}{q}$ numeration system
(`PaperLib.Nat.afsRatBaseDigits`, `PaperLib.Nat.afsRatBaseWord`, `PaperLib.Nat.afsRatBaseEval`),
whose evaluation and uniqueness properties follow directly from those of base $p / q$.

We also study the rational-base digit sum (`PaperLib.Nat.ratBaseDigitSum`), prove the iterated
shift additivity law `ratBaseDigitSum p q (p ^ k * m + r) = ratBaseDigitSum p q (q ^ k * m) +
ratBaseDigitSum p q r` whenever `(ratBaseStep p q)^[k] r = 0`, define the base-$p / q$ Thue–Morse
sequence (`PaperLib.Nat.ratBaseThueMorse`), and establish in the sesquinary case $(p, q) = (3, 2)$
that every dyadic coset $2^k \mathbb{N}$ contains an element of odd sesquinary digit sum.

## Main declarations

- **Step map, canonical digits, words, and rational evaluation**:
  `PaperLib.Nat.ratBaseStep`, `PaperLib.Nat.ratBaseStep_lt`,
  `PaperLib.Nat.iterate_ratBaseStep_eq_zero_of_le`, `PaperLib.Nat.ratBaseDigits`,
  `PaperLib.Nat.ratBaseDigits_of_pos`, `PaperLib.Nat.ratBaseDigits_mul_add`,
  `PaperLib.Nat.lt_of_mem_ratBaseDigits`, `PaperLib.Nat.getLast?_ratBaseDigits_ne_zero`,
  `PaperLib.Nat.ratBaseDigits_one_right`, `PaperLib.Nat.ratBaseWord`,
  `PaperLib.Nat.head?_ratBaseWord_ne_zero`, `PaperLib.Nat.ratBaseEval`,
  `PaperLib.Nat.ratBaseEval_append`, `PaperLib.Nat.ratBaseEval_eq_sum`,
  `PaperLib.Nat.ratBaseWordEval`, `PaperLib.Nat.ratBaseWordEval_dropWhile_zero`,
  `PaperLib.Nat.ratBaseWordEval_eq_sum`.
- **Existence, real series form, coprime uniqueness, and AFS expansions**:
  `PaperLib.Nat.ratBaseEval_ratBaseDigits`, `PaperLib.Nat.ratBaseWordEval_ratBaseWord`,
  `PaperLib.Nat.ratBaseCoeff`, `PaperLib.Nat.summable_ratBaseCoeff`,
  `PaperLib.Nat.tsum_ratBaseCoeff`, `PaperLib.Nat.eq_ratBaseDigits_of_ratBaseEval_eq`,
  `PaperLib.Nat.dropWhile_eq_ratBaseWord_of_ratBaseWordEval_eq`,
  `PaperLib.Nat.eq_ratBaseCoeff_of_tsum_eq`,
  `PaperLib.Nat.exists_ne_ratBaseDigits_of_not_coprime_four_two`, `PaperLib.Nat.afsRatBaseDigits`,
  `PaperLib.Nat.afsRatBaseWord`, `PaperLib.Nat.afsRatBaseEval`, `PaperLib.Nat.afsRatBaseWordEval`,
  `PaperLib.Nat.afsRatBaseCoeff`, `PaperLib.Nat.afsRatBaseEval_afsRatBaseDigits`,
  `PaperLib.Nat.afsRatBaseWordEval_afsRatBaseWord`, `PaperLib.Nat.afsRatBaseEval_eq_sum`,
  `PaperLib.Nat.summable_afsRatBaseCoeff`, `PaperLib.Nat.tsum_afsRatBaseCoeff`,
  `PaperLib.Nat.eq_afsRatBaseDigits_of_afsRatBaseEval_eq`,
  `PaperLib.Nat.dropWhile_eq_afsRatBaseWord_of_afsRatBaseWordEval_eq`,
  `PaperLib.Nat.eq_afsRatBaseCoeff_of_tsum_eq`.
- **Digit sums, shift identity, Thue–Morse parity, and sesquinary dyadic witnesses**:
  `PaperLib.Nat.ratBaseDigitSum`, `PaperLib.Nat.ratBaseDigitSum_mul_add`,
  `PaperLib.Nat.ratBaseDigitSum_one_right`, `PaperLib.Nat.ratBaseDigitSum_pow_mul_add`,
  `PaperLib.Nat.ratBaseThueMorse`, `PaperLib.Nat.ratBaseThueMorse_mul_add`,
  `PaperLib.Nat.ratBaseThueMorse_two_one`, `PaperLib.Nat.sesquinaryDigits`,
  `PaperLib.Nat.sesquinaryWord`, `PaperLib.Nat.sesquinaryDigitSum`,
  `PaperLib.Nat.sesquinaryThueMorse`, `PaperLib.Nat.afsSesquinaryDigits`,
  `PaperLib.Nat.afsSesquinaryWord`, `PaperLib.Nat.afsSesquinaryDigitSum`,
  `PaperLib.Nat.afsSesquinaryThueMorse`, `PaperLib.Nat.exists_sesquinaryDigitSum_two_pow_mul_odd`,
  `PaperLib.Nat.exists_sesquinaryThueMorse_two_pow_mul_true`.

## References

- S. Akiyama, C. Frougny, J. Sakarovitch, *Powers of rationals modulo 1 and rational base number
  systems*, Israel Journal of Mathematics **168** (2008), 53–91. DOI: 10.1007/s11856-008-1056-4.
- F. M. Dekking, *Recurrent sets*, Advances in Mathematics **44** (1982), 78–104.
  DOI: 10.1016/0001-8708(82)90066-4.
- V. Berthé, S. Ferenczi, C. Mauduit, A. Siegel, *Substitutions in Dynamics, Arithmetics and
  Combinatorics*, Lecture Notes in Mathematics **1794**, Springer, Berlin, 2002.
  DOI: 10.1007/b13861.
- J.-P. Allouche, J. Shallit, *Automatic Sequences*, Cambridge University Press, Cambridge, 2003.
  DOI: 10.1017/cbo9780511546563.
- J. Shallit, *The Logical Approach to Automatic Sequences*, Cambridge University Press, Cambridge,
  2022. DOI: 10.1017/9781108775267.
-/

public section

namespace PaperLib.Nat

/-! ### Step function, canonical digits, words, and rational evaluation -/

/-- One Euclidean reduction step in rational base `p / q`, sending `n` to `q * (n / p)`. -/
def ratBaseStep (p q n : ℕ) : ℕ := q * (n / p)

/-- Explicit formula for `ratBaseStep`. -/
theorem ratBaseStep_def (p q n : ℕ) : ratBaseStep p q n = q * (n / p) := by rfl

/-- `ratBaseStep` maps `0` to `0`. -/
@[simp, grind =]
theorem ratBaseStep_zero (p q : ℕ) : ratBaseStep p q 0 = 0 := by simp [ratBaseStep]

/-- For `0 < q < p` and `0 < n`, the rational-base quotient step `q * (n / p)` is strictly smaller
than `n`. -/
theorem ratBaseStep_lt {p q n : ℕ} (hq : 0 < q) (hqp : q < p) (hn : 0 < n) :
    q * (n / p) < n :=
  (Nat.mul_div_le_mul_div_assoc q n p).trans_lt <|
    (Nat.div_lt_iff_lt_mul (hq.trans hqp)).mpr <| by
      simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hqp hn

/-- Iterating `ratBaseStep p q` at least `n` times from `n` reaches `0` whenever `0 < q < p`. -/
theorem iterate_ratBaseStep_eq_zero_of_le {p q k n : ℕ} (hq : 0 < q) (hqp : q < p)
    (hnk : n ≤ k) :
    (ratBaseStep p q)^[k] n = 0 := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnk
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases eq_zero_or_pos n with rfl | hn
    · rw [ratBaseStep_zero]
      exact ih (Nat.zero_le k)
    · have hlt : ratBaseStep p q n < n := ratBaseStep_lt hq hqp hn
      exact ih (Nat.le_of_lt_succ (hlt.trans_le hnk))

/-- Canonical least-significant-digit-first expansion of `n : ℕ` in rational base `p / q` for
`0 < q < p`, emitting `n % p` followed recursively by the digits of `q * (n / p)`. Returns `[]`
when `n = 0` or outside the valid parameter range `0 < q < p`. -/
def ratBaseDigits (p q n : ℕ) : List ℕ :=
  if 0 < q ∧ q < p ∧ 0 < n then (n % p) :: ratBaseDigits p q (q * (n / p)) else []
termination_by n
decreasing_by
  rename_i h
  exact ratBaseStep_lt h.1 h.2.1 h.2.2

/-- Conditional unfolding equation for `ratBaseDigits`. -/
theorem ratBaseDigits_def (p q n : ℕ) :
    ratBaseDigits p q n =
      if 0 < q ∧ q < p ∧ 0 < n then (n % p) :: ratBaseDigits p q (q * (n / p)) else [] := by
  rw [ratBaseDigits]

/-- The canonical base-`p / q` digit list of `0` is empty. -/
@[simp, grind =]
theorem ratBaseDigits_zero (p q : ℕ) : ratBaseDigits p q 0 = [] := by
  rw [ratBaseDigits_def]
  simp

/-- Recursive step for `ratBaseDigits` on positive `n` when `0 < q < p`. -/
theorem ratBaseDigits_of_pos {p q n : ℕ} (hq : 0 < q) (hqp : q < p) (hn : 0 < n) :
    ratBaseDigits p q n = (n % p) :: ratBaseDigits p q (q * (n / p)) := by
  rw [ratBaseDigits_def]
  simp [hq, hqp, hn]

/-- For `0 < q < p`, `ratBaseDigits p q n` is empty if and only if `n = 0`. -/
theorem ratBaseDigits_eq_nil_iff {p q n : ℕ} (hq : 0 < q) (hqp : q < p) :
    ratBaseDigits p q n = [] ↔ n = 0 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ratBaseDigits_of_pos hq hqp hn]
    simp [hn.ne']

/-- A positive single digit `0 < n < p` has canonical base-`p / q` digit list `[n]`. -/
theorem ratBaseDigits_of_lt {p q n : ℕ} (hq : 0 < q) (hqp : q < p) (hn : 0 < n) (hnp : n < p) :
    ratBaseDigits p q n = [n] := by
  rw [ratBaseDigits_of_pos hq hqp hn, Nat.mod_eq_of_lt hnp, Nat.div_eq_of_lt hnp, mul_zero,
    ratBaseDigits_zero]

/-- Appending a least significant digit `r < p` to `n` in rational base `p / q` prepends `r` to
the digit list of `q * n`, provided `0 < p * n + r`. -/
theorem ratBaseDigits_mul_add {p q n r : ℕ} (hq : 0 < q) (hqp : q < p) (hr : r < p)
    (hpos : 0 < p * n + r) :
    ratBaseDigits p q (p * n + r) = r :: ratBaseDigits p q (q * n) := by
  have hp : 0 < p := hq.trans hqp
  rw [ratBaseDigits_of_pos hq hqp hpos]
  have hmod : (p * n + r) % p = r := by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  have hdiv : (p * n + r) / p = n := by
    rw [mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  rw [hmod, hdiv]

/-- Every digit in `ratBaseDigits p q n` is strictly less than `p` when `0 < q < p`. -/
theorem lt_of_mem_ratBaseDigits {p q n d : ℕ} (hq : 0 < q) (hqp : q < p)
    (hd : d ∈ ratBaseDigits p q n) :
    d < p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp at hd
    · rw [ratBaseDigits_of_pos hq hqp hn, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt n (hq.trans hqp)
      · exact ih (q * (n / p)) (ratBaseStep_lt hq hqp hn) hd

/-- The most significant digit of `ratBaseDigits p q n` (when nonempty) is never `0`. -/
theorem getLast?_ratBaseDigits_ne_zero (p q n : ℕ) :
    (ratBaseDigits p q n).getLast? ≠ some 0 := by
  by_cases hparam : 0 < q ∧ q < p
  · rcases hparam with ⟨hq, hqp⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_zero_or_pos n with rfl | hn
      · simp
      · rw [ratBaseDigits_of_pos hq hqp hn]
        rcases eq_zero_or_pos (n / p) with hdiv | hdiv
        · have hnp : n < p := (Nat.div_eq_zero_iff_lt (hq.trans hqp)).mp hdiv
          rw [hdiv, mul_zero, ratBaseDigits_zero, Nat.mod_eq_of_lt hnp]
          simp [hn.ne']
        · have hstep_pos : 0 < q * (n / p) := Nat.mul_pos hq hdiv
          have hne : ratBaseDigits p q (q * (n / p)) ≠ [] :=
            mt (ratBaseDigits_eq_nil_iff hq hqp).mp hstep_pos.ne'
          rw [List.getLast?_cons_of_ne_nil hne]
          exact ih (q * (n / p)) (ratBaseStep_lt hq hqp hn)
  · have hcond : ¬(0 < q ∧ q < p ∧ 0 < n) := fun h ↦ hparam ⟨h.1, h.2.1⟩
    rw [ratBaseDigits_def]
    simp [hcond]

/-- For integer bases (`q = 1`, `2 ≤ p`), `ratBaseDigits p 1 n` coincides with `Nat.digits p n`. -/
theorem ratBaseDigits_one_right {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ratBaseDigits p 1 n = Nat.digits p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ratBaseDigits_of_pos zero_lt_one (by omega) hn, one_mul,
        Nat.digits_of_two_le_of_pos hp hn, ih (n / p) (Nat.div_lt_self hn (by omega))]

/-- Canonical most-significant-digit-first word of `n : ℕ` in rational base `p / q`, defined as the
reversal of `ratBaseDigits p q n`. -/
def ratBaseWord (p q n : ℕ) : List ℕ := (ratBaseDigits p q n).reverse

/-- Explicit reversal formula for `ratBaseWord`. -/
theorem ratBaseWord_def (p q n : ℕ) : ratBaseWord p q n = (ratBaseDigits p q n).reverse := by rfl

/-- The canonical base-`p / q` word of `0` is empty. -/
@[simp, grind =]
theorem ratBaseWord_zero (p q : ℕ) : ratBaseWord p q 0 = [] := by simp [ratBaseWord]

/-- `ratBaseWord p q n` never begins with a leading `0`. -/
theorem head?_ratBaseWord_ne_zero (p q n : ℕ) : (ratBaseWord p q n).head? ≠ some 0 := by
  rw [ratBaseWord_def, List.head?_reverse]
  exact getLast?_ratBaseDigits_ne_zero p q n

/-- Every digit in `ratBaseWord p q n` is strictly less than `p` when `0 < q < p`. -/
theorem lt_of_mem_ratBaseWord {p q n d : ℕ} (hq : 0 < q) (hqp : q < p)
    (hd : d ∈ ratBaseWord p q n) :
    d < p := by
  rw [ratBaseWord_def, List.mem_reverse] at hd
  exact lt_of_mem_ratBaseDigits hq hqp hd

/-- Rational evaluation of a least-significant-digit-first digit list `ds` in base `p / q`. -/
def ratBaseEval (p q : ℕ) : List ℕ → ℚ
  | [] => 0
  | d :: ds => (d : ℚ) + ((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds

/-- Structural recursion formula for `ratBaseEval`. -/
theorem ratBaseEval_def (p q : ℕ) (ds : List ℕ) :
    ratBaseEval p q ds =
      match ds with
      | [] => 0
      | d :: ds' => (d : ℚ) + ((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds' := by
  cases ds <;> rfl

/-- Evaluating the empty digit list in base `p / q` yields `0`. -/
@[simp, grind =]
theorem ratBaseEval_nil (p q : ℕ) : ratBaseEval p q [] = 0 := by rfl

/-- Evaluating `d :: ds` in base `p / q` yields `d + (p / q) * ratBaseEval p q ds`. -/
@[simp, grind =]
theorem ratBaseEval_cons (p q d : ℕ) (ds : List ℕ) :
    ratBaseEval p q (d :: ds) = (d : ℚ) + ((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds := by rfl

private lemma ratBaseEval_nonneg (p q : ℕ) (ds : List ℕ) : 0 ≤ ratBaseEval p q ds := by
  induction ds with
  | nil => simp
  | cons d ds ih => rw [ratBaseEval_cons]; positivity

/-- Concatenation law for least-significant-first rational-base evaluation. -/
theorem ratBaseEval_append (p q : ℕ) (ds₁ ds₂ : List ℕ) :
    ratBaseEval p q (ds₁ ++ ds₂) =
      ratBaseEval p q ds₁ + ((p : ℚ) / (q : ℚ)) ^ ds₁.length * ratBaseEval p q ds₂ := by
  induction ds₁ with
  | nil => simp
  | cons d tl ih =>
    rw [List.cons_append, ratBaseEval_cons, ratBaseEval_cons, ih, List.length_cons]
    ring

/-- Positional sum representation of `ratBaseEval p q ds` over `Fin ds.length`. -/
theorem ratBaseEval_eq_sum (p q : ℕ) (ds : List ℕ) :
    ratBaseEval p q ds =
      ∑ i : Fin ds.length, (ds[i] : ℚ) * ((p : ℚ) / (q : ℚ)) ^ (i : ℕ) := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    rw [ratBaseEval_cons, ih]
    change (d : ℚ) + (p : ℚ) / (q : ℚ) *
        ∑ i : Fin tl.length, (tl[i] : ℚ) * ((p : ℚ) / (q : ℚ)) ^ (i : ℕ) =
      ∑ i : Fin (tl.length + 1), ((d :: tl)[(i : ℕ)] : ℚ) * ((p : ℚ) / (q : ℚ)) ^ (i : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, pow_zero, mul_one, Fin.val_succ,
      List.getElem_cons_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show tl[j] = tl[(j : ℕ)] from rfl]
    ring

/-- Rational evaluation of a most-significant-digit-first word `w` in base `p / q`. -/
def ratBaseWordEval (p q : ℕ) (w : List ℕ) : ℚ := ratBaseEval p q w.reverse

/-- Explicit reversal formula for `ratBaseWordEval`. -/
theorem ratBaseWordEval_def (p q : ℕ) (w : List ℕ) :
    ratBaseWordEval p q w = ratBaseEval p q w.reverse := by rfl

/-- Evaluating the empty word in base `p / q` yields `0`. -/
@[simp, grind =]
theorem ratBaseWordEval_nil (p q : ℕ) : ratBaseWordEval p q [] = 0 := by rfl

/-- Prepending a leading `0` to a most-significant-first word preserves `ratBaseWordEval`. -/
@[simp, grind =]
theorem ratBaseWordEval_zero_cons (p q : ℕ) (w : List ℕ) :
    ratBaseWordEval p q (0 :: w) = ratBaseWordEval p q w := by
  rw [ratBaseWordEval_def, List.reverse_cons, ratBaseEval_append]
  simp [ratBaseWordEval_def]

/-- Stripping leading zeros from `w` preserves `ratBaseWordEval`. -/
@[simp, grind =]
theorem ratBaseWordEval_dropWhile_zero (p q : ℕ) (w : List ℕ) :
    ratBaseWordEval p q (w.dropWhile (· == 0)) = ratBaseWordEval p q w := by
  induction w with
  | nil => rfl
  | cons d tl ih =>
    rw [List.dropWhile_cons]
    split_ifs with h
    · obtain rfl : d = 0 := beq_iff_eq.mp h
      rw [ih, ratBaseWordEval_zero_cons]
    · rfl

/-- Positional sum representation of `ratBaseWordEval p q w` in most-significant-first order. -/
theorem ratBaseWordEval_eq_sum (p q : ℕ) (w : List ℕ) :
    ratBaseWordEval p q w =
      ∑ i : Fin w.length, (w[i] : ℚ) * ((p : ℚ) / (q : ℚ)) ^ (w.length - 1 - (i : ℕ)) := by
  rw [ratBaseWordEval_def, ratBaseEval_eq_sum]
  let e : Fin w.reverse.length ≃ Fin w.length :=
    (Fin.castOrderIso (List.length_reverse)).toEquiv.trans Fin.revPerm
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : ((e.symm i : Fin w.reverse.length) : ℕ) = w.length - 1 - (i : ℕ) := by
    change (i.rev : ℕ) = w.length - 1 - (i : ℕ)
    rw [Fin.val_rev]
    omega
  have hget : w.reverse[(e.symm i : Fin w.reverse.length)] = w[i] := by
    change w.reverse[((e.symm i : Fin w.reverse.length) : ℕ)] = w[(i : ℕ)]
    rw [List.getElem_reverse]
    congr 1
    rw [hval]
    omega
  rw [hget, hval]

/-! ### Existence, real series form, coprime uniqueness, and AFS expansions -/

/-- Evaluating `ratBaseDigits p q n` in rational base `p / q` recovers `n` whenever `0 < q < p`. -/
theorem ratBaseEval_ratBaseDigits {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n : ℕ) :
    ratBaseEval p q (ratBaseDigits p q n) = (n : ℚ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ratBaseDigits_of_pos hq hqp hn, ratBaseEval_cons,
        ih (q * (n / p)) (ratBaseStep_lt hq hqp hn)]
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hdiv : n % p + p * (n / p) = n := Nat.mod_add_div n p
      calc
        ((n % p : ℕ) : ℚ) + (p : ℚ) / (q : ℚ) * ((q * (n / p) : ℕ) : ℚ)
          = ((n % p : ℕ) : ℚ) + (p : ℚ) * ((n / p : ℕ) : ℚ) := by push_cast; field_simp [hq0]
        _ = ((n % p + p * (n / p) : ℕ) : ℚ) := by push_cast; ring
        _ = (n : ℚ) := by rw [hdiv]

/-- Evaluating `ratBaseWord p q n` in rational base `p / q` recovers `n` whenever `0 < q < p`. -/
theorem ratBaseWordEval_ratBaseWord {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n : ℕ) :
    ratBaseWordEval p q (ratBaseWord p q n) = (n : ℚ) := by
  rw [ratBaseWordEval_def, ratBaseWord_def, List.reverse_reverse,
    ratBaseEval_ratBaseDigits hq hqp n]

/-- The `i`-th coefficient of the canonical rational-base `p / q` expansion of `n`, padded by `0`
for indices `i ≥ (ratBaseDigits p q n).length`. -/
def ratBaseCoeff (p q n i : ℕ) : ℕ := (ratBaseDigits p q n)[i]?.getD 0

/-- Explicit formula for `ratBaseCoeff`. -/
theorem ratBaseCoeff_def (p q n i : ℕ) :
    ratBaseCoeff p q n i = (ratBaseDigits p q n)[i]?.getD 0 := by rfl

private lemma ratBaseCoeff_eq_zero_of_le {p q n i : ℕ} (hi : (ratBaseDigits p q n).length ≤ i) :
    ratBaseCoeff p q n i = 0 := by
  rw [ratBaseCoeff_def, List.getElem?_eq_none hi, Option.getD_none]

private lemma ratBaseCoeff_eq_getElem {p q n i : ℕ} (hi : i < (ratBaseDigits p q n).length) :
    ratBaseCoeff p q n i = (ratBaseDigits p q n)[i] := by
  rw [ratBaseCoeff_def, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Every canonical rational-base coefficient `ratBaseCoeff p q n i` is strictly less than `p` when
`0 < q < p`. -/
theorem ratBaseCoeff_lt {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n i : ℕ) :
    ratBaseCoeff p q n i < p := by
  by_cases hi : i < (ratBaseDigits p q n).length
  · rw [ratBaseCoeff_eq_getElem hi]
    exact lt_of_mem_ratBaseDigits hq hqp (List.getElem_mem hi)
  · rw [ratBaseCoeff_eq_zero_of_le (not_lt.mp hi)]
    exact hq.trans hqp

/-- The real power series associated to `ratBaseCoeff p q n` is summable (with finitely many
nonzero terms). -/
theorem summable_ratBaseCoeff (p q n : ℕ) :
    Summable (fun i : ℕ ↦ (ratBaseCoeff p q n i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) := by
  refine summable_of_ne_finset_zero (s := Finset.range (ratBaseDigits p q n).length) fun i hi ↦ ?_
  have hle : (ratBaseDigits p q n).length ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
  simp [ratBaseCoeff_eq_zero_of_le hle]

private lemma ratCast_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ((∑ i ∈ s, f i : ℚ) : ℝ) = ∑ i ∈ s, ((f i : ℚ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Rat.cast_add, ih]

/-- In `ℝ`, the infinite series `∑' i, ratBaseCoeff p q n i * (p / q) ^ i` sums to `n` whenever
`0 < q < p`. -/
theorem tsum_ratBaseCoeff {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n : ℕ) :
    (∑' i : ℕ, (ratBaseCoeff p q n i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) = (n : ℝ) := by
  let L := ratBaseDigits p q n
  rw [tsum_eq_sum (s := Finset.range L.length) fun i hi ↦ by
    have hle : L.length ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    simp [ratBaseCoeff_eq_zero_of_le hle]]
  rw [Finset.sum_range]
  have hsum_eq :
      (∑ i : Fin L.length, (ratBaseCoeff p q n i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (i : ℕ)) =
        ((ratBaseEval p q L : ℚ) : ℝ) := by
    rw [ratBaseEval_eq_sum, ratCast_sum_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ratBaseCoeff_eq_getElem i.isLt]
    push_cast
    rfl
  rw [hsum_eq, ratBaseEval_ratBaseDigits hq hqp n, Rat.cast_natCast]

/-- Natural-number numerator obtained after multiplying `ratBaseEval p q ds` by `q ^ ds.length`. -/
private def ratBaseClearDenom (p q : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => q ^ (ds.length + 1) * d + p * ratBaseClearDenom p q ds

private lemma mul_ratBaseEval_eq_clearDenom {p q : ℕ} (hq : 0 < q) (ds : List ℕ) :
    (q : ℚ) ^ ds.length * ratBaseEval p q ds = (ratBaseClearDenom p q ds : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction ds with
  | nil => simp [ratBaseClearDenom]
  | cons d tl ih =>
    rw [List.length_cons, ratBaseEval_cons, mul_add]
    have hterm :
        (q : ℚ) ^ (tl.length + 1) * ((p : ℚ) / (q : ℚ) * ratBaseEval p q tl) =
          (p : ℚ) * ((q : ℚ) ^ tl.length * ratBaseEval p q tl) := by
      field_simp [hq0]
      ring
    rw [hterm, ih, ratBaseClearDenom]
    push_cast
    ring

private lemma eq_mod_and_ratBaseEval_of_cons_eq {p q n d : ℕ} {ds : List ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q) (hd : d < p)
    (heval : ratBaseEval p q (d :: ds) = (n : ℚ)) :
    d = n % p ∧ ratBaseEval p q ds = ((q * (n / p) : ℕ) : ℚ) := by
  have hp : 0 < p := hq.trans hqp
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [ratBaseEval_cons] at heval
  have hdn_rat : (d : ℚ) ≤ (n : ℚ) := by
    rw [← heval]
    have hnonneg : 0 ≤ ((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds :=
      mul_nonneg (by positivity) (ratBaseEval_nonneg p q ds)
    linarith
  have hdn : d ≤ n := Nat.cast_le.mp hdn_rat
  have hclear_rat :
      ((q ^ (ds.length + 1) * (n - d) : ℕ) : ℚ) =
        ((p * ratBaseClearDenom p q ds : ℕ) : ℚ) := by
    push_cast [hdn]
    rw [← mul_ratBaseEval_eq_clearDenom hq ds]
    have hsub : (n : ℚ) - (d : ℚ) = ((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds := by linarith
    rw [hsub]
    field_simp [hq0]
    ring
  have hdvd_mul : p ∣ q ^ (ds.length + 1) * (n - d) :=
    ⟨ratBaseClearDenom p q ds, Nat.cast_injective hclear_rat⟩
  obtain ⟨k, hk⟩ := (hcop.pow_right (ds.length + 1)).dvd_of_dvd_mul_left hdvd_mul
  have hnk : n = p * k + d := by omega
  have hd_mod : d = n % p := by rw [hnk, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd]
  have hk_div : k = n / p := by
    rw [hnk, mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd, zero_add]
  refine ⟨hd_mod, ?_⟩
  have hsub : ((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds = (p : ℚ) * (k : ℚ) := by
    have hn_rat : (n : ℚ) = (p : ℚ) * (k : ℚ) + (d : ℚ) := by exact_mod_cast hnk
    linarith
  rw [← hk_div]
  push_cast
  calc
    ratBaseEval p q ds = ((q : ℚ) / (p : ℚ)) * (((p : ℚ) / (q : ℚ)) * ratBaseEval p q ds) := by
      field_simp [hq0, hp0]
    _ = ((q : ℚ) / (p : ℚ)) * ((p : ℚ) * (k : ℚ)) := by rw [hsub]
    _ = (q : ℚ) * (k : ℚ) := by field_simp [hp0]

/-- **Uniqueness of canonical rational-base digit lists**: for coprime `0 < q < p`, any list `ds`
of digits `< p` without a trailing `0` whose base-`p / q` evaluation equals `n` must be
`ratBaseDigits p q n`. -/
theorem eq_ratBaseDigits_of_ratBaseEval_eq {p q n : ℕ} {ds : List ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hds : ∀ d ∈ ds, d < p) (hlast : ds.getLast? ≠ some 0)
    (heval : ratBaseEval p q ds = (n : ℚ)) :
    ds = ratBaseDigits p q n := by
  induction ds generalizing n with
  | nil =>
    simp only [ratBaseEval_nil] at heval
    obtain rfl : n = 0 := Nat.cast_eq_zero.mp heval.symm
    simp
  | cons d tl ih =>
    have hd_lt : d < p := hds d List.mem_cons_self
    have htl_lt : ∀ x ∈ tl, x < p := fun x hx ↦ hds x (List.mem_cons_of_mem d hx)
    have htl_last : tl.getLast? ≠ some 0 := by
      rcases eq_or_ne tl [] with rfl | hne
      · simp
      · rwa [List.getLast?_cons_of_ne_nil hne] at hlast
    rcases eq_zero_or_pos n with rfl | hn
    · exfalso
      rw [ratBaseEval_cons, Nat.cast_zero] at heval
      have hpq_pos : 0 < (p : ℚ) / (q : ℚ) := by have := hq.trans hqp; positivity
      have htl_nonneg : 0 ≤ ratBaseEval p q tl := ratBaseEval_nonneg p q tl
      have : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
      have hprod_zero : ((p : ℚ) / (q : ℚ)) * ratBaseEval p q tl = 0 := by nlinarith
      rcases _root_.mul_eq_zero.mp hprod_zero with hbad | htl0
      · exact hpq_pos.ne' hbad
      have htl_eval : ratBaseEval p q tl = ((0 : ℕ) : ℚ) := by simpa using htl0
      have htl_eq : tl = [] := by simpa using ih htl_lt htl_last htl_eval
      subst htl_eq
      have hd_zero : d = 0 := by simpa using heval
      exact hlast (by simp [hd_zero])
    · obtain ⟨hd_eq, htl_eval⟩ := eq_mod_and_ratBaseEval_of_cons_eq hq hqp hcop hd_lt heval
      rw [ratBaseDigits_of_pos hq hqp hn, hd_eq, ih htl_lt htl_last htl_eval]

/-- Sharpness of `p.Coprime q` in `eq_ratBaseDigits_of_ratBaseEval_eq`: in non-coprime base `4 / 2`,
the digit list `[0, 1]` has digits `< 4`, nonzero last digit, and evaluates to `2`, yet differs
from `ratBaseDigits 4 2 2 = [2]`. -/
theorem exists_ne_ratBaseDigits_of_not_coprime_four_two :
    (∀ d ∈ ([0, 1] : List ℕ), d < 4) ∧ ([0, 1] : List ℕ).getLast? ≠ some 0 ∧
      ratBaseEval 4 2 [0, 1] = ((2 : ℕ) : ℚ) ∧ ([0, 1] : List ℕ) ≠ ratBaseDigits 4 2 2 := by
  refine ⟨by decide, by decide, by norm_num [ratBaseEval], ?_⟩
  rw [ratBaseDigits_of_lt (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma mem_of_mem_dropWhile {α : Type*} {pred : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.dropWhile pred) : x ∈ l := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.dropWhile_cons] at hx
    split_ifs at hx with ha
    · exact List.mem_cons_of_mem a (ih hx)
    · exact hx

private lemma head?_dropWhile_beq_zero (w : List ℕ) :
    (w.dropWhile (· == 0)).head? ≠ some 0 := by
  induction w with
  | nil => simp
  | cons d tl ih =>
    rw [List.dropWhile_cons]
    split_ifs with h
    · exact ih
    · simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact beq_eq_false_iff_ne.mp (Bool.eq_false_of_ne_true h)

/-- **Uniqueness of rational-base words up to leading zeros**: for coprime `0 < q < p`, any word
`w` of digits `< p` evaluating to `n` in base `p / q` reduces after stripping leading zeros to
`ratBaseWord p q n`. -/
theorem dropWhile_eq_ratBaseWord_of_ratBaseWordEval_eq {p q n : ℕ} {w : List ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hw : ∀ d ∈ w, d < p) (heval : ratBaseWordEval p q w = (n : ℚ)) :
    w.dropWhile (· == 0) = ratBaseWord p q n := by
  let w' := w.dropWhile (· == 0)
  have hw'_lt : ∀ d ∈ w'.reverse, d < p := fun d hd ↦
    hw d (mem_of_mem_dropWhile (List.mem_reverse.mp hd))
  have hw'_last : w'.reverse.getLast? ≠ some 0 := by
    rw [List.getLast?_reverse]
    exact head?_dropWhile_beq_zero w
  have hw'_eval : ratBaseEval p q w'.reverse = (n : ℚ) := by
    rw [← ratBaseWordEval_def, ratBaseWordEval_dropWhile_zero, heval]
  have hrev := eq_ratBaseDigits_of_ratBaseEval_eq hq hqp hcop hw'_lt hw'_last hw'_eval
  simpa [w', ratBaseWord_def] using congrArg List.reverse hrev

private lemma getD_getElem?_reverse_dropWhile_zero (u : List ℕ) (i : ℕ) :
    (u.dropWhile (· == 0)).reverse[i]?.getD 0 = u.reverse[i]?.getD 0 := by
  induction u with
  | nil => simp
  | cons x tl ih =>
    rw [List.dropWhile_cons]
    split_ifs with hx
    · obtain rfl : x = 0 := beq_iff_eq.mp hx
      rw [ih, List.reverse_cons]
      rcases lt_trichotomy i tl.reverse.length with hlt | rfl | hgt
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none le_rfl, List.getElem?_append_right le_rfl]
        simp
      · have hge : (tl.reverse ++ [0]).length ≤ i := by
          rw [List.length_append, List.length_singleton]
          omega
        rw [List.getElem?_eq_none hgt.le, List.getElem?_eq_none hge]
    · rfl

/-- **Series uniqueness of rational-base expansions**: for coprime `0 < q < p`, if `d : ℕ → ℕ` has
`d i < p` for all `i`, is summable against `(p / q) ^ i` in `ℝ`, and sums to `n`, then `d` has
finite support and agrees pointwise with `ratBaseCoeff p q n`. -/
theorem eq_ratBaseCoeff_of_tsum_eq {p q n : ℕ} {d : ℕ → ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hd : ∀ i, d i < p)
    (hsum : Summable (fun i : ℕ ↦ (d i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i))
    (htsum : (∑' i : ℕ, (d i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) = (n : ℝ)) :
    {i | d i ≠ 0}.Finite ∧ ∀ i, d i = ratBaseCoeff p q n i := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpq_ge_one : (1 : ℝ) ≤ (p : ℝ) / (q : ℝ) :=
    (one_le_div hq_pos).mpr (Nat.cast_le.mpr hqp.le)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp <|
    hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)
  have hd_zero : ∀ i, R ≤ i → d i = 0 := fun i hi ↦ by
    by_contra hdi
    have hd1 : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hdi
    have hpow1 : (1 : ℝ) ≤ ((p : ℝ) / (q : ℝ)) ^ i := one_le_pow₀ hpq_ge_one
    linarith [show (1 : ℝ) ≤ (d i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i by nlinarith, hR i hi]
  have hfin : {i | d i ≠ 0}.Finite :=
    (Set.finite_lt_nat R).subset fun i hi ↦ not_le.mp fun hle ↦ hi (hd_zero i hle)
  refine ⟨hfin, ?_⟩
  let ds₀ : List ℕ := List.ofFn (fun j : Fin R ↦ d j)
  let w : List ℕ := ds₀.reverse
  have hw_lt : ∀ x ∈ w, x < p := by
    intro x hx
    rw [List.mem_reverse, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hd j
  have hw_eval_real : ((ratBaseWordEval p q w : ℚ) : ℝ) = (n : ℝ) := by
    rw [ratBaseWordEval_def, show w.reverse = ds₀ from List.reverse_reverse ds₀,
      ratBaseEval_eq_sum, ratCast_sum_real]
    have hlen : ds₀.length = R := List.length_ofFn
    rw [← htsum, tsum_eq_sum (s := Finset.range R) fun i hi ↦ by
      simp [hd_zero i (not_lt.mp (Finset.mem_range.not.mp hi))]]
    rw [Finset.sum_range]
    let e : Fin ds₀.length ≃ Fin R := (Fin.castOrderIso hlen).toEquiv
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_val : ((e.symm j : Fin ds₀.length) : ℕ) = (j : ℕ) := by rfl
    have hj_get : ds₀[(e.symm j : Fin ds₀.length)] = d j := by
      change (List.ofFn (fun k : Fin R ↦ d k))[((e.symm j : Fin ds₀.length) : ℕ)] = d j
      simp [hj_val]
    rw [hj_get, hj_val]
    push_cast
    rfl
  have hw_eval : ratBaseWordEval p q w = (n : ℚ) :=
    Rat.cast_injective (hw_eval_real.trans (Rat.cast_natCast n).symm)
  have hdrop := dropWhile_eq_ratBaseWord_of_ratBaseWordEval_eq hq hqp hcop hw_lt hw_eval
  intro i
  have hget := getD_getElem?_reverse_dropWhile_zero w i
  rw [hdrop, ratBaseWord_def, List.reverse_reverse] at hget
  have hds₀ : w.reverse[i]?.getD 0 = d i := by
    rw [show w.reverse = ds₀ from List.reverse_reverse ds₀]
    by_cases hi : i < R
    · have hi' : i < ds₀.length := by simpa [ds₀] using hi
      rw [List.getElem?_eq_getElem hi', Option.getD_some]
      simp [ds₀]
    · have hi' : ds₀.length ≤ i := by simpa [ds₀] using not_lt.mp hi
      rw [List.getElem?_eq_none hi', Option.getD_none, hd_zero i (not_lt.mp hi)]
  rw [← ratBaseCoeff_def] at hget
  exact hds₀.symm.trans hget.symm

/-! ### Akiyama–Frougny–Sakarovitch $\frac{1}{q} \cdot \frac{p}{q}$ representation -/

/-- Least-significant-digit-first Akiyama–Frougny–Sakarovitch $\frac{1}{q} \cdot \frac{p}{q}$
digits of `n`, defined as `ratBaseDigits p q (q * n)`. -/
def afsRatBaseDigits (p q n : ℕ) : List ℕ := ratBaseDigits p q (q * n)

/-- Explicit formula for `afsRatBaseDigits`. -/
theorem afsRatBaseDigits_def (p q n : ℕ) : afsRatBaseDigits p q n = ratBaseDigits p q (q * n) := by
  rfl

/-- `afsRatBaseDigits` at `0` is empty. -/
@[simp, grind =]
theorem afsRatBaseDigits_zero (p q : ℕ) : afsRatBaseDigits p q 0 = [] := by simp [afsRatBaseDigits]

/-- Most-significant-digit-first Akiyama–Frougny–Sakarovitch word of `n`, defined as
`ratBaseWord p q (q * n)`. -/
def afsRatBaseWord (p q n : ℕ) : List ℕ := ratBaseWord p q (q * n)

/-- Explicit formula for `afsRatBaseWord`. -/
theorem afsRatBaseWord_def (p q n : ℕ) : afsRatBaseWord p q n = ratBaseWord p q (q * n) := by rfl

/-- `afsRatBaseWord` at `0` is empty. -/
@[simp, grind =]
theorem afsRatBaseWord_zero (p q : ℕ) : afsRatBaseWord p q 0 = [] := by simp [afsRatBaseWord]

/-- Rational evaluation in the Akiyama–Frougny–Sakarovitch system with weights
`(1 / q) * (p / q) ^ i` (least significant digit first). -/
def afsRatBaseEval (p q : ℕ) (ds : List ℕ) : ℚ := (1 / (q : ℚ)) * ratBaseEval p q ds

/-- Explicit formula for `afsRatBaseEval`. -/
theorem afsRatBaseEval_def (p q : ℕ) (ds : List ℕ) :
    afsRatBaseEval p q ds = (1 / (q : ℚ)) * ratBaseEval p q ds := by rfl

/-- Evaluating the empty list under `afsRatBaseEval` gives `0`. -/
@[simp, grind =]
theorem afsRatBaseEval_nil (p q : ℕ) : afsRatBaseEval p q [] = 0 := by simp [afsRatBaseEval]

/-- Positional sum formula for `afsRatBaseEval`: `∑ i, ds[i] * (1 / q) * (p / q) ^ i`. -/
theorem afsRatBaseEval_eq_sum (p q : ℕ) (ds : List ℕ) :
    afsRatBaseEval p q ds =
      ∑ i : Fin ds.length, (ds[i] : ℚ) * (1 / (q : ℚ)) * ((p : ℚ) / (q : ℚ)) ^ (i : ℕ) := by
  rw [afsRatBaseEval_def, ratBaseEval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Most-significant-digit-first evaluation in the Akiyama–Frougny–Sakarovitch system. -/
def afsRatBaseWordEval (p q : ℕ) (w : List ℕ) : ℚ := afsRatBaseEval p q w.reverse

/-- Explicit formula for `afsRatBaseWordEval`. -/
theorem afsRatBaseWordEval_def (p q : ℕ) (w : List ℕ) :
    afsRatBaseWordEval p q w = afsRatBaseEval p q w.reverse := by rfl

/-- Evaluating the empty word under `afsRatBaseWordEval` gives `0`. -/
@[simp, grind =]
theorem afsRatBaseWordEval_nil (p q : ℕ) : afsRatBaseWordEval p q [] = 0 := by
  simp [afsRatBaseWordEval]

/-- Prepending `0` preserves `afsRatBaseWordEval`. -/
@[simp, grind =]
theorem afsRatBaseWordEval_zero_cons (p q : ℕ) (w : List ℕ) :
    afsRatBaseWordEval p q (0 :: w) = afsRatBaseWordEval p q w := by
  rw [afsRatBaseWordEval_def, afsRatBaseEval_def, ← ratBaseWordEval_def, ratBaseWordEval_zero_cons,
    ratBaseWordEval_def, ← afsRatBaseEval_def, ← afsRatBaseWordEval_def]

/-- Stripping leading zeros preserves `afsRatBaseWordEval`. -/
@[simp, grind =]
theorem afsRatBaseWordEval_dropWhile_zero (p q : ℕ) (w : List ℕ) :
    afsRatBaseWordEval p q (w.dropWhile (· == 0)) = afsRatBaseWordEval p q w := by
  rw [afsRatBaseWordEval_def, afsRatBaseEval_def, ← ratBaseWordEval_def,
    ratBaseWordEval_dropWhile_zero, ratBaseWordEval_def, ← afsRatBaseEval_def,
    ← afsRatBaseWordEval_def]

/-- The `i`-th coefficient of the Akiyama–Frougny–Sakarovitch expansion of `n`, padded by `0`. -/
def afsRatBaseCoeff (p q n i : ℕ) : ℕ := (afsRatBaseDigits p q n)[i]?.getD 0

/-- Explicit formula for `afsRatBaseCoeff`. -/
theorem afsRatBaseCoeff_def (p q n i : ℕ) :
    afsRatBaseCoeff p q n i = (afsRatBaseDigits p q n)[i]?.getD 0 := by rfl

private lemma afsRatBaseCoeff_eq_ratBaseCoeff (p q n i : ℕ) :
    afsRatBaseCoeff p q n i = ratBaseCoeff p q (q * n) i := by rfl

/-- Evaluating `afsRatBaseDigits p q n` recovers `n` whenever `0 < q < p`. -/
theorem afsRatBaseEval_afsRatBaseDigits {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n : ℕ) :
    afsRatBaseEval p q (afsRatBaseDigits p q n) = (n : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [afsRatBaseEval_def, afsRatBaseDigits_def, ratBaseEval_ratBaseDigits hq hqp (q * n)]
  push_cast
  field_simp [hq0]

/-- Evaluating `afsRatBaseWord p q n` recovers `n` whenever `0 < q < p`. -/
theorem afsRatBaseWordEval_afsRatBaseWord {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n : ℕ) :
    afsRatBaseWordEval p q (afsRatBaseWord p q n) = (n : ℚ) := by
  rw [afsRatBaseWordEval_def, afsRatBaseWord_def, ratBaseWord_def, List.reverse_reverse,
    ← afsRatBaseDigits_def, afsRatBaseEval_afsRatBaseDigits hq hqp n]

/-- Summability in `ℝ` of the Akiyama–Frougny–Sakarovitch series of `n`. -/
theorem summable_afsRatBaseCoeff (p q n : ℕ) :
    Summable (fun i : ℕ ↦
      (afsRatBaseCoeff p q n i : ℝ) * (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ i) := by
  refine ((summable_ratBaseCoeff p q (q * n)).mul_left (1 / (q : ℝ))).congr fun i ↦ ?_
  rw [afsRatBaseCoeff_eq_ratBaseCoeff]
  ring

/-- In `ℝ`, the Akiyama–Frougny–Sakarovitch series of `n` sums to `n` whenever `0 < q < p`. -/
theorem tsum_afsRatBaseCoeff {p q : ℕ} (hq : 0 < q) (hqp : q < p) (n : ℕ) :
    (∑' i : ℕ,
        (afsRatBaseCoeff p q n i : ℝ) * (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ i) = (n : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcongr :
      (fun i : ℕ ↦ (afsRatBaseCoeff p q n i : ℝ) * (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ i) =
        fun i : ℕ ↦
          (1 / (q : ℝ)) * ((ratBaseCoeff p q (q * n) i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) :=
    funext fun i ↦ by rw [afsRatBaseCoeff_eq_ratBaseCoeff]; ring
  rw [hcongr, tsum_mul_left, tsum_ratBaseCoeff hq hqp (q * n)]
  push_cast
  field_simp [hq0]

/-- **Uniqueness of canonical AFS digit lists**: for coprime `0 < q < p`, any list `ds` of digits
`< p` without a trailing `0` whose AFS evaluation equals `n` must be `afsRatBaseDigits p q n`. -/
theorem eq_afsRatBaseDigits_of_afsRatBaseEval_eq {p q n : ℕ} {ds : List ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hds : ∀ d ∈ ds, d < p) (hlast : ds.getLast? ≠ some 0)
    (heval : afsRatBaseEval p q ds = (n : ℚ)) :
    ds = afsRatBaseDigits p q n := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heval' : ratBaseEval p q ds = ((q * n : ℕ) : ℚ) := by
    rw [afsRatBaseEval_def] at heval
    push_cast
    calc
      ratBaseEval p q ds = (q : ℚ) * ((1 / (q : ℚ)) * ratBaseEval p q ds) := by field_simp [hq0]
      _ = (q : ℚ) * (n : ℚ) := by rw [heval]
  exact eq_ratBaseDigits_of_ratBaseEval_eq hq hqp hcop hds hlast heval'

/-- **Uniqueness of AFS words up to leading zeros**: for coprime `0 < q < p`, any word `w` of
digits `< p` evaluating to `n` under `afsRatBaseWordEval` reduces after stripping leading zeros to
`afsRatBaseWord p q n`. -/
theorem dropWhile_eq_afsRatBaseWord_of_afsRatBaseWordEval_eq {p q n : ℕ} {w : List ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hw : ∀ d ∈ w, d < p) (heval : afsRatBaseWordEval p q w = (n : ℚ)) :
    w.dropWhile (· == 0) = afsRatBaseWord p q n := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have heval' : ratBaseWordEval p q w = ((q * n : ℕ) : ℚ) := by
    rw [afsRatBaseWordEval_def, afsRatBaseEval_def, ← ratBaseWordEval_def] at heval
    push_cast
    calc
      ratBaseWordEval p q w = (q : ℚ) * ((1 / (q : ℚ)) * ratBaseWordEval p q w) := by
        field_simp [hq0]
      _ = (q : ℚ) * (n : ℚ) := by rw [heval]
  exact dropWhile_eq_ratBaseWord_of_ratBaseWordEval_eq hq hqp hcop hw heval'

/-- **Series uniqueness of AFS expansions**: for coprime `0 < q < p`, if `d : ℕ → ℕ` has `d i < p`
for all `i`, is summable against `(1 / q) * (p / q) ^ i` in `ℝ`, and sums to `n`, then `d` has
finite support and agrees pointwise with `afsRatBaseCoeff p q n`. -/
theorem eq_afsRatBaseCoeff_of_tsum_eq {p q n : ℕ} {d : ℕ → ℕ}
    (hq : 0 < q) (hqp : q < p) (hcop : p.Coprime q)
    (hd : ∀ i, d i < p)
    (hsum : Summable (fun i : ℕ ↦ (d i : ℝ) * (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ i))
    (htsum : (∑' i : ℕ, (d i : ℝ) * (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ i) = (n : ℝ)) :
    {i | d i ≠ 0}.Finite ∧ ∀ i, d i = afsRatBaseCoeff p q n i := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcongr :
      (fun i : ℕ ↦ (q : ℝ) * ((d i : ℝ) * (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ i)) =
        fun i : ℕ ↦ (d i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i :=
    funext fun i ↦ by field_simp [hq0]
  have hsum' : Summable (fun i : ℕ ↦ (d i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) :=
    (hsum.mul_left (q : ℝ)).congr fun i ↦ congrFun hcongr i
  have htsum' : (∑' i : ℕ, (d i : ℝ) * ((p : ℝ) / (q : ℝ)) ^ i) = ((q * n : ℕ) : ℝ) := by
    rw [← hcongr, tsum_mul_left, htsum]
    push_cast
    rfl
  exact eq_ratBaseCoeff_of_tsum_eq hq hqp hcop hd hsum' htsum'

/-! ### Digit sums, shift identity, and base-$p / q$ Thue–Morse -/

/-- Sum of the canonical digits of `n` in rational base `p / q`. -/
def ratBaseDigitSum (p q n : ℕ) : ℕ := (ratBaseDigits p q n).sum

/-- Explicit formula for `ratBaseDigitSum`. -/
theorem ratBaseDigitSum_def (p q n : ℕ) : ratBaseDigitSum p q n = (ratBaseDigits p q n).sum := by
  rfl

/-- The rational-base digit sum of `0` is `0`. -/
@[simp, grind =]
theorem ratBaseDigitSum_zero (p q : ℕ) : ratBaseDigitSum p q 0 = 0 := by simp [ratBaseDigitSum]

/-- For `0 < q < p` and `n < p`, `ratBaseDigitSum p q n = n`. -/
theorem ratBaseDigitSum_of_lt {p q n : ℕ} (hq : 0 < q) (hqp : q < p) (hnp : n < p) :
    ratBaseDigitSum p q n = n := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ratBaseDigitSum_def, ratBaseDigits_of_lt hq hqp hn hnp, List.sum_singleton]

/-- Fundamental digit-sum recurrence in rational base `p / q`: for `0 < q < p` and `r < p`,
`ratBaseDigitSum p q (p * n + r) = ratBaseDigitSum p q (q * n) + r`. -/
theorem ratBaseDigitSum_mul_add {p q r : ℕ} (hq : 0 < q) (hqp : q < p) (hr : r < p) (n : ℕ) :
    ratBaseDigitSum p q (p * n + r) = ratBaseDigitSum p q (q * n) + r := by
  rcases eq_zero_or_pos (p * n + r) with hzero | hpos
  · have : 0 < p := hq.trans hqp
    have hn0 : n = 0 := by nlinarith
    have hr0 : r = 0 := by omega
    subst hn0 hr0
    simp
  · rw [ratBaseDigitSum_def, ratBaseDigits_mul_add hq hqp hr hpos, List.sum_cons,
      ← ratBaseDigitSum_def, add_comm]

/-- For integer bases (`q = 1`, `2 ≤ p`), `ratBaseDigitSum p 1 n` equals `(Nat.digits p n).sum`. -/
theorem ratBaseDigitSum_one_right {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ratBaseDigitSum p 1 n = (Nat.digits p n).sum := by
  rw [ratBaseDigitSum_def, ratBaseDigits_one_right hp n]

/-- **Iterated shift identity for rational-base digit sums**: when `0 < q < p` and `r` vanishes
after `k` iterations of `ratBaseStep p q`, shifting `m` by `p ^ k` and adding `r` transforms the
digit sum into `ratBaseDigitSum p q (q ^ k * m) + ratBaseDigitSum p q r`. -/
theorem ratBaseDigitSum_pow_mul_add {p q k r : ℕ} (hq : 0 < q) (hqp : q < p)
    (hr : (ratBaseStep p q)^[k] r = 0) (m : ℕ) :
    ratBaseDigitSum p q (p ^ k * m + r) =
      ratBaseDigitSum p q (q ^ k * m) + ratBaseDigitSum p q r := by
  have hp : 0 < p := hq.trans hqp
  induction k generalizing r m with
  | zero =>
    obtain rfl : r = 0 := hr
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hr
    have hmod_lt : r % p < p := Nat.mod_lt r hp
    have hsplit : p ^ (k + 1) * m + r = p * (p ^ k * m + r / p) + r % p := by
      have hdiv := Nat.div_add_mod r p
      rw [pow_succ']
      linarith
    have hstep_mul : q * (p ^ k * m + r / p) = p ^ k * (q * m) + ratBaseStep p q r := by
      rw [ratBaseStep_def]
      ring
    have hr_decomp : ratBaseDigitSum p q r = ratBaseDigitSum p q (ratBaseStep p q r) + r % p := by
      conv_lhs => rw [← Nat.div_add_mod r p]
      rw [ratBaseDigitSum_mul_add hq hqp hmod_lt (r / p), ← ratBaseStep_def]
    rw [hsplit, ratBaseDigitSum_mul_add hq hqp hmod_lt, hstep_mul, ih hr (q * m), hr_decomp]
    have hqpow : q ^ k * (q * m) = q ^ (k + 1) * m := by rw [pow_succ']; ring
    rw [hqpow, add_assoc]

/-- The rational-base `p / q` Thue–Morse sequence, recording whether `ratBaseDigitSum p q n` is
odd. -/
def ratBaseThueMorse (p q n : ℕ) : Bool := decide (ratBaseDigitSum p q n % 2 = 1)

/-- Explicit parity formula for `ratBaseThueMorse`. -/
theorem ratBaseThueMorse_def (p q n : ℕ) :
    ratBaseThueMorse p q n = decide (ratBaseDigitSum p q n % 2 = 1) := by rfl

/-- `ratBaseThueMorse` evaluates to `false` at `0`. -/
@[simp, grind =]
theorem ratBaseThueMorse_zero (p q : ℕ) : ratBaseThueMorse p q 0 = false := by
  simp [ratBaseThueMorse]

/-- Remainder-step recurrence for `ratBaseThueMorse`: for `0 < q < p` and `r < p`, appending digit
`r` negates `ratBaseThueMorse p q (q * n)` when `r` is odd and preserves it when `r` is even. -/
theorem ratBaseThueMorse_mul_add {p q r : ℕ} (hq : 0 < q) (hqp : q < p) (hr : r < p) (n : ℕ) :
    ratBaseThueMorse p q (p * n + r) =
      if r % 2 = 1 then !ratBaseThueMorse p q (q * n) else ratBaseThueMorse p q (q * n) := by
  rw [ratBaseThueMorse_def, ratBaseThueMorse_def, ratBaseDigitSum_mul_add hq hqp hr n]
  rcases Nat.mod_two_eq_zero_or_one (ratBaseDigitSum p q (q * n)) with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2 <;>
    simp [Nat.add_mod, hs, hr2]

/-- At `(p, q) = (2, 1)`, `ratBaseThueMorse 2 1` agrees with the classical binary Thue–Morse
sequence `TauCeti.thueMorse`. -/
@[simp, grind =]
theorem ratBaseThueMorse_two_one : ratBaseThueMorse 2 1 = TauCeti.thueMorse := by
  funext n
  rw [ratBaseThueMorse_def, ratBaseDigitSum_one_right le_rfl, TauCeti.thueMorse_def]

/-! ### Sesquinary (`p = 3, q = 2`) definitions and parity-shift theorem -/

/-- Canonical least-significant-digit-first sesquinary (`3 / 2`) digits of `n`. -/
def sesquinaryDigits (n : ℕ) : List ℕ := ratBaseDigits 3 2 n

/-- Explicit formula for `sesquinaryDigits`. -/
theorem sesquinaryDigits_def (n : ℕ) : sesquinaryDigits n = ratBaseDigits 3 2 n := by rfl

/-- `sesquinaryDigits 0` is empty. -/
@[simp, grind =]
theorem sesquinaryDigits_zero : sesquinaryDigits 0 = [] := by simp [sesquinaryDigits]

/-- Canonical most-significant-digit-first sesquinary (`3 / 2`) word of `n`. -/
def sesquinaryWord (n : ℕ) : List ℕ := ratBaseWord 3 2 n

/-- Explicit formula for `sesquinaryWord`. -/
theorem sesquinaryWord_def (n : ℕ) : sesquinaryWord n = ratBaseWord 3 2 n := by rfl

/-- `sesquinaryWord 0` is empty. -/
@[simp, grind =]
theorem sesquinaryWord_zero : sesquinaryWord 0 = [] := by simp [sesquinaryWord]

/-- Digit sum of the canonical sesquinary (`3 / 2`) expansion of `n`. -/
def sesquinaryDigitSum (n : ℕ) : ℕ := ratBaseDigitSum 3 2 n

/-- Explicit formula for `sesquinaryDigitSum`. -/
theorem sesquinaryDigitSum_def (n : ℕ) : sesquinaryDigitSum n = ratBaseDigitSum 3 2 n := by rfl

/-- `sesquinaryDigitSum 0 = 0`. -/
@[simp, grind =]
theorem sesquinaryDigitSum_zero : sesquinaryDigitSum 0 = 0 := by simp [sesquinaryDigitSum]

/-- Appending digit `0` in sesquinary preserves the digit sum from `2 * n` to `3 * n`. -/
@[simp, grind =]
theorem sesquinaryDigitSum_three_mul (n : ℕ) :
    sesquinaryDigitSum (3 * n) = sesquinaryDigitSum (2 * n) := by
  simpa [sesquinaryDigitSum_def] using
    ratBaseDigitSum_mul_add (p := 3) (q := 2) (r := 0) (by decide) (by decide) (by decide) n

/-- Appending digit `1` in sesquinary adds `1` to `sesquinaryDigitSum (2 * n)`. -/
@[simp, grind =]
theorem sesquinaryDigitSum_three_mul_add_one (n : ℕ) :
    sesquinaryDigitSum (3 * n + 1) = sesquinaryDigitSum (2 * n) + 1 := by
  simpa [sesquinaryDigitSum_def] using
    ratBaseDigitSum_mul_add (p := 3) (q := 2) (r := 1) (by decide) (by decide) (by decide) n

/-- Appending digit `2` in sesquinary adds `2` to `sesquinaryDigitSum (2 * n)`. -/
@[simp, grind =]
theorem sesquinaryDigitSum_three_mul_add_two (n : ℕ) :
    sesquinaryDigitSum (3 * n + 2) = sesquinaryDigitSum (2 * n) + 2 := by
  simpa [sesquinaryDigitSum_def] using
    ratBaseDigitSum_mul_add (p := 3) (q := 2) (r := 2) (by decide) (by decide) (by decide) n

/-- Sesquinary Thue–Morse parity sequence (`decide (sesquinaryDigitSum n % 2 = 1)`). -/
def sesquinaryThueMorse (n : ℕ) : Bool := ratBaseThueMorse 3 2 n

/-- Explicit formula for `sesquinaryThueMorse`. -/
theorem sesquinaryThueMorse_def (n : ℕ) : sesquinaryThueMorse n = ratBaseThueMorse 3 2 n := by rfl

/-- `sesquinaryThueMorse 0 = false`. -/
@[simp, grind =]
theorem sesquinaryThueMorse_zero : sesquinaryThueMorse 0 = false := by simp [sesquinaryThueMorse]

/-- Appending digit `0` in sesquinary preserves `sesquinaryThueMorse` from `2 * n` to `3 * n`. -/
@[simp, grind =]
theorem sesquinaryThueMorse_three_mul (n : ℕ) :
    sesquinaryThueMorse (3 * n) = sesquinaryThueMorse (2 * n) := by
  simpa [sesquinaryThueMorse_def] using
    ratBaseThueMorse_mul_add (p := 3) (q := 2) (r := 0) (by decide) (by decide) (by decide) n

/-- Appending digit `1` in sesquinary negates `sesquinaryThueMorse (2 * n)`. -/
@[simp, grind =]
theorem sesquinaryThueMorse_three_mul_add_one (n : ℕ) :
    sesquinaryThueMorse (3 * n + 1) = !sesquinaryThueMorse (2 * n) := by
  simpa [sesquinaryThueMorse_def] using
    ratBaseThueMorse_mul_add (p := 3) (q := 2) (r := 1) (by decide) (by decide) (by decide) n

/-- Appending digit `2` in sesquinary preserves `sesquinaryThueMorse (2 * n)`. -/
@[simp, grind =]
theorem sesquinaryThueMorse_three_mul_add_two (n : ℕ) :
    sesquinaryThueMorse (3 * n + 2) = sesquinaryThueMorse (2 * n) := by
  simpa [sesquinaryThueMorse_def] using
    ratBaseThueMorse_mul_add (p := 3) (q := 2) (r := 2) (by decide) (by decide) (by decide) n

/-- Least-significant-digit-first Akiyama–Frougny–Sakarovitch sesquinary (`(1 / 2) * (3 / 2)^i`)
digits of `n`. -/
def afsSesquinaryDigits (n : ℕ) : List ℕ := afsRatBaseDigits 3 2 n

/-- Explicit formula for `afsSesquinaryDigits`. -/
theorem afsSesquinaryDigits_def (n : ℕ) : afsSesquinaryDigits n = afsRatBaseDigits 3 2 n := by rfl

/-- Most-significant-digit-first Akiyama–Frougny–Sakarovitch sesquinary word of `n`. -/
def afsSesquinaryWord (n : ℕ) : List ℕ := afsRatBaseWord 3 2 n

/-- Explicit formula for `afsSesquinaryWord`. -/
theorem afsSesquinaryWord_def (n : ℕ) : afsSesquinaryWord n = afsRatBaseWord 3 2 n := by rfl

/-- Digit sum of the Akiyama–Frougny–Sakarovitch sesquinary expansion of `n`. -/
def afsSesquinaryDigitSum (n : ℕ) : ℕ := (afsSesquinaryDigits n).sum

/-- Explicit formula for `afsSesquinaryDigitSum`. -/
theorem afsSesquinaryDigitSum_def (n : ℕ) :
    afsSesquinaryDigitSum n = (afsSesquinaryDigits n).sum := by rfl

/-- The AFS sesquinary digit sum of `n` equals `sesquinaryDigitSum (2 * n)`. -/
@[simp, grind =]
theorem afsSesquinaryDigitSum_eq (n : ℕ) :
    afsSesquinaryDigitSum n = sesquinaryDigitSum (2 * n) := by rfl

/-- Parity sequence of the Akiyama–Frougny–Sakarovitch sesquinary digit sum. -/
def afsSesquinaryThueMorse (n : ℕ) : Bool := decide (afsSesquinaryDigitSum n % 2 = 1)

/-- Explicit formula for `afsSesquinaryThueMorse`. -/
theorem afsSesquinaryThueMorse_def (n : ℕ) :
    afsSesquinaryThueMorse n = decide (afsSesquinaryDigitSum n % 2 = 1) := by rfl

/-- The AFS sesquinary Thue–Morse sequence at `n` equals `sesquinaryThueMorse (2 * n)`. -/
@[simp, grind =]
theorem afsSesquinaryThueMorse_eq (n : ℕ) :
    afsSesquinaryThueMorse n = sesquinaryThueMorse (2 * n) := by rfl

private lemma exists_odd_mul_add_one_eq_two_pow_mul {a : ℕ} (ha : Odd a) (k : ℕ) :
    ∃ u v : ℕ, a * u + 1 = 2 ^ k * v := by
  obtain ⟨c, rfl⟩ := ha
  induction k with
  | zero => exact ⟨0, 1, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, huv⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv
    · refine ⟨u, v / 2, ?_⟩
      have hv2 : 2 * (v / 2) = v := by omega
      calc
        (2 * c + 1) * u + 1 = 2 ^ k * v := huv
        _ = 2 ^ k * (2 * (v / 2)) := by rw [hv2]
        _ = 2 ^ (k + 1) * (v / 2) := by rw [pow_succ]; ring
    · refine ⟨u + 2 ^ k, (v + (2 * c + 1)) / 2, ?_⟩
      have hv2 : 2 * ((v + (2 * c + 1)) / 2) = v + (2 * c + 1) := by omega
      calc
        (2 * c + 1) * (u + 2 ^ k) + 1 = ((2 * c + 1) * u + 1) + (2 * c + 1) * 2 ^ k := by ring
        _ = 2 ^ k * v + (2 * c + 1) * 2 ^ k := by rw [huv]
        _ = 2 ^ k * (v + (2 * c + 1)) := by ring
        _ = 2 ^ k * (2 * ((v + (2 * c + 1)) / 2)) := by rw [hv2]
        _ = 2 ^ (k + 1) * ((v + (2 * c + 1)) / 2) := by rw [pow_succ]; ring

/-- For every `k : ℕ`, there exists `m : ℕ` such that `sesquinaryDigitSum (2 ^ k * m)` is odd. -/
theorem exists_sesquinaryDigitSum_two_pow_mul_odd (k : ℕ) :
    ∃ m : ℕ, sesquinaryDigitSum (2 ^ k * m) % 2 = 1 := by
  rcases eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ?_⟩
    rw [pow_zero, one_mul, sesquinaryDigitSum_def,
      ratBaseDigitSum_of_lt (by decide) (by decide) (by decide)]
  · have hodd3 : Odd (3 ^ k) := (by decide : Odd 3).pow
    obtain ⟨u, v, huv⟩ := exists_odd_mul_add_one_eq_two_pow_mul hodd3 k
    have hstep1 : (ratBaseStep 3 2)^[k] 1 = 0 :=
      iterate_ratBaseStep_eq_zero_of_le (by decide) (by decide) hk
    have hshift : sesquinaryDigitSum (2 ^ k * v) = sesquinaryDigitSum (2 ^ k * u) + 1 := by
      rw [sesquinaryDigitSum_def, sesquinaryDigitSum_def, ← huv,
        ratBaseDigitSum_pow_mul_add (by decide) (by decide) hstep1 u,
        ratBaseDigitSum_of_lt (n := 1) (by decide) (by decide) (by decide)]
    rcases Nat.mod_two_eq_zero_or_one (sesquinaryDigitSum (2 ^ k * u)) with hu | hu
    · exact ⟨v, by omega⟩
    · exact ⟨u, hu⟩

/-- For every `k : ℕ`, there exists `m : ℕ` such that `sesquinaryThueMorse (2 ^ k * m) = true`. -/
theorem exists_sesquinaryThueMorse_two_pow_mul_true (k : ℕ) :
    ∃ m : ℕ, sesquinaryThueMorse (2 ^ k * m) = true := by
  obtain ⟨m, hm⟩ := exists_sesquinaryDigitSum_two_pow_mul_odd k
  exact ⟨m, by rw [sesquinaryThueMorse_def, ratBaseThueMorse_def, ← sesquinaryDigitSum_def,
    decide_eq_true_eq]; exact hm⟩

end PaperLib.Nat
