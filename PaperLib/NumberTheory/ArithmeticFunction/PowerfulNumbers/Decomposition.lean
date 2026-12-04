module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Pell
public import Mathlib.Order.Bounds.Defs
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Canonical `d`-th Power Decompositions

This module develops the canonical $d$-th power decomposition $n = c_d(n)\,r_d(n)^d$ of a natural
number into its $d$-free core `PaperLib.Nat.powFreeCore d n` and its $d$-th power root part
`PaperLib.Nat.powRootPart d n`, generalizing `Nat.squarefreeCore` and `Nat.squareRootPart` from
$d = 2$ to arbitrary exponents $d \in \mathbb{N}$:
* `PaperLib.Nat.powFreeCore d n` and `PaperLib.Nat.powRootPart d n`: prime-factorization
  definitions taking $0$ at $n = 0$ and $\prod_{p \in n.\mathrm{primeFactors}} p^{v_p(n) \bmod d}$
  and $\prod_{p \in n.\mathrm{primeFactors}} p^{\lfloor v_p(n) / d \rfloor}$ for $n \ne 0$,
  together with boundary `@[simp]` lemmas at $n = 0, 1$ and $d = 0, 1$, strict positivity for
  $n > 0$, prime-factorization formulas, and agreement at $d = 2$ with `Nat.squarefreeCore` and
  `Nat.squareRootPart`;
* canonical reconstruction `powFreeCore d n * (powRootPart d n) ^ d = n`, divisibility laws,
  $d$-freeness of `powFreeCore d n` ($d \ge 1$, $n \ne 0$) and $d$-fullness of
  `(powRootPart d n) ^ d`, uniqueness of $b' \beta^d = n$ with `PaperLib.Nat.IsRFree d b'` and
  $\beta > 0$, divisibility and order maximality of `powRootPart d n` (`isGreatest_powRootPart`),
  $d$-free fixed points, and $d$-th power scaling laws;
* radical divisibility and invariance (`radical (powFreeCore d n * powRootPart d n) = radical n`),
  the divisibility bound `powFreeCore d n ∣ radical n ^ (d - 1)`, the quadratic radical inequality
  `(powFreeCore 2 n * powRootPart 2 n) ^ 2 ≤ n * radical n`, stabilization when $0 < n < 2^d$, and
  concrete evaluations at $n = 72$ and $n = 12$ for $d = 2, 3$.

## Main declarations

- `PaperLib.Nat.powFreeCore`, `PaperLib.Nat.powFreeCore_def`, `PaperLib.Nat.powRootPart`,
  `PaperLib.Nat.powRootPart_def`, `PaperLib.Nat.factorization_powFreeCore`,
  `PaperLib.Nat.factorization_powRootPart`, `PaperLib.Nat.powFreeCore_two_eq_squarefreeCore`,
  `PaperLib.Nat.powRootPart_two_eq_squareRootPart`: $d$-free core and $d$-th power root part,
  valuations, and $d = 2$ bridges
- `PaperLib.Nat.powFreeCore_mul_powRootPart_pow`, `PaperLib.Nat.isRFree_powFreeCore`,
  `PaperLib.Nat.isRFull_pow_powRootPart`,
  `PaperLib.Nat.eq_powFreeCore_and_powRootPart_of_mul_pow_eq`,
  `PaperLib.Nat.dvd_powRootPart_of_pow_dvd`, `PaperLib.Nat.le_powRootPart_of_pow_dvd`,
  `PaperLib.Nat.isGreatest_powRootPart`, `PaperLib.Nat.powFreeCore_eq_self_of_isRFree`,
  `PaperLib.Nat.powRootPart_eq_one_of_isRFree`, `PaperLib.Nat.powFreeCore_pow_mul`,
  `PaperLib.Nat.powRootPart_pow_mul`: decomposition identity, uniqueness, maximality, and $d$-th
  power scaling
- `PaperLib.Nat.radical_dvd_powFreeCore_mul_powRootPart`,
  `PaperLib.Nat.radical_powFreeCore_mul_powRootPart`,
  `PaperLib.Nat.powFreeCore_mul_powRootPart_dvd`, `PaperLib.Nat.powFreeCore_dvd_radical_pow`,
  `PaperLib.Nat.powFreeCore_two_mul_powRootPart_two_sq_dvd`,
  `PaperLib.Nat.powFreeCore_two_mul_powRootPart_two_sq_le`,
  `PaperLib.Nat.powRootPart_eq_one_of_lt_two_pow`,
  `PaperLib.Nat.powFreeCore_eq_self_of_lt_two_pow`: radical invariance, size bounds, and
  large-exponent stabilization
- `PaperLib.Nat.powFreeCore_two_seventyTwo`, `PaperLib.Nat.powRootPart_two_seventyTwo`,
  `PaperLib.Nat.powFreeCore_three_seventyTwo`, `PaperLib.Nat.powRootPart_three_seventyTwo`,
  `PaperLib.Nat.powFreeCore_two_twelve`, `PaperLib.Nat.powRootPart_two_twelve`,
  `PaperLib.Nat.powFreeCore_three_twelve`, `PaperLib.Nat.powRootPart_three_twelve`: concrete
  decomposition witnesses
-/

public section

namespace PaperLib.Nat

/-! ### Definitions, Boundary Values, and Valuations -/

section Definitions

/-- The `d`-*free core* of a natural number `n`, defined as `0` when `n = 0` and as
`∏ p ∈ n.primeFactors, p ^ (n.factorization p % d)` when `n ≠ 0`. -/
@[expose] def powFreeCore (d n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % d)

/-- Explicit definition of `PaperLib.Nat.powFreeCore`. -/
theorem powFreeCore_def (d n : ℕ) :
    powFreeCore d n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % d) :=
  rfl

/-- The `d`-*th power root part* of a natural number `n`, defined as `0` when `n = 0` and as
`∏ p ∈ n.primeFactors, p ^ (n.factorization p / d)` when `n ≠ 0`. -/
@[expose] def powRootPart (d n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / d)

/-- Explicit definition of `PaperLib.Nat.powRootPart`. -/
theorem powRootPart_def (d n : ℕ) :
    powRootPart d n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / d) :=
  rfl

end Definitions

section BasicAPI

/-- The `d`-free core of `0` is `0`. -/
@[simp, grind =]
theorem powFreeCore_zero (d : ℕ) : powFreeCore d 0 = 0 :=
  rfl

/-- The `d`-th power root part of `0` is `0`. -/
@[simp, grind =]
theorem powRootPart_zero (d : ℕ) : powRootPart d 0 = 0 :=
  rfl

/-- The `d`-free core of `1` is `1`. -/
@[simp, grind =]
theorem powFreeCore_one (d : ℕ) : powFreeCore d 1 = 1 := by
  simp [powFreeCore]

/-- The `d`-th power root part of `1` is `1`. -/
@[simp, grind =]
theorem powRootPart_one (d : ℕ) : powRootPart d 1 = 1 := by
  simp [powRootPart]

/-- For every positive natural number `0 < n`, `powFreeCore d n` is strictly positive. -/
theorem powFreeCore_pos {d n : ℕ} (hn : 0 < n) : 0 < powFreeCore d n := by
  rw [powFreeCore, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _

/-- For every positive natural number `0 < n`, `powRootPart d n` is strictly positive. -/
theorem powRootPart_pos {d n : ℕ} (hn : 0 < n) : 0 < powRootPart d n := by
  rw [powRootPart, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _

/-- For `n ≠ 0`, `powFreeCore d n` is nonzero. -/
theorem powFreeCore_ne_zero {d n : ℕ} (hn : n ≠ 0) : powFreeCore d n ≠ 0 :=
  (powFreeCore_pos (Nat.pos_of_ne_zero hn)).ne'

/-- For `n ≠ 0`, `powRootPart d n` is nonzero. -/
theorem powRootPart_ne_zero {d n : ℕ} (hn : n ≠ 0) : powRootPart d n ≠ 0 :=
  (powRootPart_pos (Nat.pos_of_ne_zero hn)).ne'

/-- `powFreeCore d n` vanishes if and only if `n = 0`. -/
@[simp, grind =]
theorem powFreeCore_eq_zero_iff {d n : ℕ} : powFreeCore d n = 0 ↔ n = 0 :=
  ⟨fun h ↦ by_contra fun hn ↦ powFreeCore_ne_zero hn h, fun h ↦ h ▸ powFreeCore_zero d⟩

/-- `powRootPart d n` vanishes if and only if `n = 0`. -/
@[simp, grind =]
theorem powRootPart_eq_zero_iff {d n : ℕ} : powRootPart d n = 0 ↔ n = 0 :=
  ⟨fun h ↦ by_contra fun hn ↦ powRootPart_ne_zero hn h, fun h ↦ h ▸ powRootPart_zero d⟩

/-- At exponent `d = 0`, `powFreeCore 0 n = n` for every `n : ℕ`. -/
@[simp, grind =]
theorem powFreeCore_zero_exp (n : ℕ) : powFreeCore 0 n = n := by
  rw [powFreeCore]
  split_ifs with hn
  · exact hn.symm
  · simp only [Nat.mod_zero]
    exact Nat.prod_factorization_pow_eq_self hn

/-- At exponent `d = 0`, `powRootPart 0 n` equals `0` at `n = 0` and `1` for `n ≠ 0`. -/
@[simp, grind =]
theorem powRootPart_zero_exp (n : ℕ) : powRootPart 0 n = if n = 0 then 0 else 1 := by
  rw [powRootPart]
  split_ifs
  · rfl
  · simp

/-- For `n ≠ 0`, `powRootPart 0 n = 1`. -/
theorem powRootPart_zero_exp_of_ne_zero {n : ℕ} (hn : n ≠ 0) : powRootPart 0 n = 1 := by
  simp [hn]

/-- At exponent `d = 1`, `powFreeCore 1 n` equals `0` at `n = 0` and `1` for `n ≠ 0`. -/
@[simp, grind =]
theorem powFreeCore_one_exp (n : ℕ) : powFreeCore 1 n = if n = 0 then 0 else 1 := by
  rw [powFreeCore]
  split_ifs
  · rfl
  · exact Finset.prod_eq_one fun _ _ ↦ by rw [Nat.mod_one, pow_zero]

/-- For `n ≠ 0`, `powFreeCore 1 n = 1`. -/
theorem powFreeCore_one_exp_of_ne_zero {n : ℕ} (hn : n ≠ 0) : powFreeCore 1 n = 1 := by
  simp [hn]

/-- At exponent `d = 1`, `powRootPart 1 n = n` for every `n : ℕ`. -/
@[simp, grind =]
theorem powRootPart_one_exp (n : ℕ) : powRootPart 1 n = n := by
  rw [powRootPart]
  split_ifs with hn
  · exact hn.symm
  · simp only [Nat.div_one]
    exact Nat.prod_factorization_pow_eq_self hn

private lemma factorization_prod_primeFactors_pow {f : ℕ → ℕ} (hf0 : f 0 = 0) (n p : ℕ) :
    (if n = 0 then 0 else ∏ q ∈ n.primeFactors, q ^ f (n.factorization q)).factorization p =
      f (n.factorization p) := by
  split_ifs with hn
  · simp [hn, hf0]
  · rw [Nat.factorization_prod_apply fun q hq ↦
      pow_ne_zero _ (Nat.pos_of_mem_primeFactors hq).ne']
    have hsum : (∑ q ∈ n.primeFactors, (q ^ f (n.factorization q)).factorization p) =
        ∑ q ∈ n.primeFactors, if q = p then f (n.factorization q) else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization,
        Finsupp.single_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hp
    · rfl
    · have hp0 : n.factorization p = 0 := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
      rw [hp0, hf0]

/-- Prime-factorization formula for `PaperLib.Nat.powFreeCore`: for all `d, n, p : ℕ`,
`(powFreeCore d n).factorization p = n.factorization p % d`. -/
@[simp, grind =]
theorem factorization_powFreeCore (d n p : ℕ) :
    (powFreeCore d n).factorization p = n.factorization p % d := by
  rw [powFreeCore_def]
  exact factorization_prod_primeFactors_pow (f := fun k ↦ k % d) (Nat.zero_mod d) n p

/-- Prime-factorization formula for `PaperLib.Nat.powRootPart`: for all `d, n, p : ℕ`,
`(powRootPart d n).factorization p = n.factorization p / d`. -/
@[simp, grind =]
theorem factorization_powRootPart (d n p : ℕ) :
    (powRootPart d n).factorization p = n.factorization p / d := by
  rw [powRootPart_def]
  exact factorization_prod_primeFactors_pow (f := fun k ↦ k / d) (Nat.zero_div d) n p

/-- At `d = 2`, `powFreeCore 2 n` agrees with `Nat.squarefreeCore n`. -/
theorem powFreeCore_two_eq_squarefreeCore (n : ℕ) :
    powFreeCore 2 n = _root_.Nat.squarefreeCore n := by
  rw [powFreeCore_def, _root_.Nat.squarefreeCore_def]
  split_ifs with hn
  · rfl
  · rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p ↦ n.factorization p % 2 = 1)]
    have h0 : (∏ p ∈ n.primeFactors with ¬n.factorization p % 2 = 1,
        p ^ (n.factorization p % 2)) = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hm : n.factorization p % 2 = 0 := by
          have := (Finset.mem_filter.mp hp).2
          omega
        simp [hm]
    rw [h0, mul_one]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2, pow_one]

/-- At `d = 2`, `powRootPart 2 n` agrees with `Nat.squareRootPart n`. -/
theorem powRootPart_two_eq_squareRootPart (n : ℕ) :
    powRootPart 2 n = _root_.Nat.squareRootPart n := by
  rw [powRootPart_def, _root_.Nat.squareRootPart_def]

end BasicAPI

/-! ### Canonical Decomposition, Uniqueness, Maximality, and Power Scaling -/

section Decomposition

/-- Canonical `d`-th power decomposition identity: every `d, n : ℕ` satisfies
`powFreeCore d n * (powRootPart d n) ^ d = n`. -/
theorem powFreeCore_mul_powRootPart_pow (d n : ℕ) :
    powFreeCore d n * (powRootPart d n) ^ d = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine Nat.eq_of_factorization_eq
      (mul_ne_zero (powFreeCore_ne_zero hn) (pow_ne_zero d (powRootPart_ne_zero hn))) hn fun p ↦ ?_
    rw [Nat.factorization_mul (powFreeCore_ne_zero hn) (pow_ne_zero d (powRootPart_ne_zero hn)),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      factorization_powFreeCore, factorization_powRootPart, Nat.mod_add_div]

/-- For all `d, n : ℕ`, `powFreeCore d n` divides `n`. -/
theorem powFreeCore_dvd (d n : ℕ) : powFreeCore d n ∣ n :=
  ⟨(powRootPart d n) ^ d, (powFreeCore_mul_powRootPart_pow d n).symm⟩

/-- For all `d, n : ℕ`, `(powRootPart d n) ^ d` divides `n`. -/
theorem pow_powRootPart_dvd (d n : ℕ) : (powRootPart d n) ^ d ∣ n :=
  ⟨powFreeCore d n, by rw [mul_comm, powFreeCore_mul_powRootPart_pow]⟩

/-- For `1 ≤ d`, `powRootPart d n` divides `n`. -/
theorem powRootPart_dvd {d n : ℕ} (hd : 1 ≤ d) : powRootPart d n ∣ n :=
  (dvd_pow_self (powRootPart d n) (Nat.ne_of_gt hd)).trans (pow_powRootPart_dvd d n)

/-- For `1 ≤ d` and `n ≠ 0`, `powFreeCore d n` is `d`-free. -/
theorem isRFree_powFreeCore {d n : ℕ} (hd : 1 ≤ d) (hn : n ≠ 0) :
    IsRFree d (powFreeCore d n) := by
  rw [isRFree_iff_factorization_lt (powFreeCore_ne_zero hn)]
  intro p
  rw [factorization_powFreeCore]
  exact Nat.mod_lt _ hd

/-- For all `d, n : ℕ`, `(powRootPart d n) ^ d` is `d`-full. -/
theorem isRFull_pow_powRootPart (d n : ℕ) : IsRFull d ((powRootPart d n) ^ d) := by
  intro p hp hdiv
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdiv) d

/-- Uniqueness of the `d`-free / `d`-th power decomposition: if `1 ≤ d`, `n ≠ 0`, `b'` is
`d`-free, `0 < β`, and `b' * β ^ d = n`, then `b' = powFreeCore d n` and `β = powRootPart d n`. -/
theorem eq_powFreeCore_and_powRootPart_of_mul_pow_eq {d n b' β : ℕ}
    (hd : 1 ≤ d) (hn : n ≠ 0) (hb' : IsRFree d b') (hβ : 0 < β) (h : b' * β ^ d = n) :
    b' = powFreeCore d n ∧ β = powRootPart d n := by
  have hb'0 : b' ≠ 0 := left_ne_zero_of_mul (h ▸ hn)
  have hβ0 : β ≠ 0 := hβ.ne'
  have hfac : ∀ p, n.factorization p = b'.factorization p + d * β.factorization p := by
    intro p
    rw [← h, Nat.factorization_mul hb'0 (pow_ne_zero d hβ0), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hlt : ∀ p, b'.factorization p < d := (isRFree_iff_factorization_lt hb'0).mp hb'
  refine ⟨Nat.eq_of_factorization_eq hb'0 (powFreeCore_ne_zero hn) fun p ↦ ?_,
    Nat.eq_of_factorization_eq hβ0 (powRootPart_ne_zero hn) fun p ↦ ?_⟩
  · rw [factorization_powFreeCore, hfac p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt p)]
  · rw [factorization_powRootPart, hfac p, Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt (hlt p), zero_add]

/-- Divisibility universality of `PaperLib.Nat.powRootPart`: if `1 ≤ d`, `n ≠ 0`, and `β ^ d ∣ n`,
then `β ∣ powRootPart d n`. -/
theorem dvd_powRootPart_of_pow_dvd {d n β : ℕ} (hd : 1 ≤ d) (hn : n ≠ 0) (h : β ^ d ∣ n) :
    β ∣ powRootPart d n := by
  have hβd0 : β ^ d ≠ 0 := fun h0 ↦ hn (zero_dvd_iff.mp (h0 ▸ h))
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hβd0 (zero_pow (Nat.ne_of_gt hd))
  rw [← Nat.factorization_le_iff_dvd hβ0 (powRootPart_ne_zero hn)]
  intro p
  have hp : d * β.factorization p ≤ n.factorization p := by
    have hle := (Nat.factorization_le_iff_dvd hβd0 hn).mpr h p
    rwa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
  rw [factorization_powRootPart, Nat.le_div_iff_mul_le hd, mul_comm]
  exact hp

/-- Order maximality of `PaperLib.Nat.powRootPart`: if `1 ≤ d`, `n ≠ 0`, and `β ^ d ∣ n`, then
`β ≤ powRootPart d n`. -/
theorem le_powRootPart_of_pow_dvd {d n β : ℕ} (hd : 1 ≤ d) (hn : n ≠ 0) (h : β ^ d ∣ n) :
    β ≤ powRootPart d n :=
  Nat.le_of_dvd (powRootPart_pos (Nat.pos_of_ne_zero hn)) (dvd_powRootPart_of_pow_dvd hd hn h)

/-- For `1 ≤ d` and `0 < n`, `powRootPart d n` is the greatest positive integer `β` admitting a
positive cofactor `b'` with `β ^ d * b' = n`. -/
theorem isGreatest_powRootPart {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) :
    IsGreatest {β : ℕ | 0 < β ∧ ∃ b', 0 < b' ∧ β ^ d * b' = n} (powRootPart d n) := by
  refine ⟨⟨powRootPart_pos hn, powFreeCore d n, powFreeCore_pos hn, ?_⟩, ?_⟩
  · rw [mul_comm, powFreeCore_mul_powRootPart_pow]
  · rintro β ⟨-, b', -, hb⟩
    exact le_powRootPart_of_pow_dvd hd hn.ne' ⟨b', hb.symm⟩

/-- Every `r`-free natural number forces `1 ≤ r`. -/
theorem IsRFree.one_le {r n : ℕ} (h : IsRFree r n) : 1 ≤ r :=
  Nat.pos_of_ne_zero fun hr ↦ not_isRFree_zero_exp n (hr ▸ h)

/-- Every `r`-free natural number is nonzero. -/
theorem IsRFree.ne_zero {r n : ℕ} (h : IsRFree r n) : n ≠ 0 :=
  fun hn ↦ not_isRFree_zero h.one_le (hn ▸ h)

/-- Every `r`-free natural number is strictly positive. -/
theorem IsRFree.pos {r n : ℕ} (h : IsRFree r n) : 0 < n :=
  Nat.pos_of_ne_zero h.ne_zero

/-- If `n` is `d`-free, then `powFreeCore d n = n`. -/
theorem powFreeCore_eq_self_of_isRFree {d n : ℕ} (h : IsRFree d n) :
    powFreeCore d n = n :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq h.one_le h.ne_zero h zero_lt_one (by simp)).1).symm

/-- If `n` is `d`-free, then `powRootPart d n = 1`. -/
theorem powRootPart_eq_one_of_isRFree {d n : ℕ} (h : IsRFree d n) :
    powRootPart d n = 1 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq h.one_le h.ne_zero h zero_lt_one (by simp)).2).symm

/-- `d`-th power scaling invariance of `PaperLib.Nat.powFreeCore`: for `1 ≤ d`, `m ≠ 0`, and any
`n : ℕ`, `powFreeCore d (m ^ d * n) = powFreeCore d n`. -/
theorem powFreeCore_pow_mul {d m : ℕ} (hd : 1 ≤ d) (hm : m ≠ 0) (n : ℕ) :
    powFreeCore d (m ^ d * n) = powFreeCore d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmn : m ^ d * n ≠ 0 := mul_ne_zero (pow_ne_zero d hm) hn
    have heq : powFreeCore d n * (m * powRootPart d n) ^ d = m ^ d * n := by
      calc
        powFreeCore d n * (m * powRootPart d n) ^ d
          = m ^ d * (powFreeCore d n * (powRootPart d n) ^ d) := by
              rw [mul_pow, mul_left_comm]
        _ = m ^ d * n := by rw [powFreeCore_mul_powRootPart_pow]
    exact ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq hd hmn (isRFree_powFreeCore hd hn)
      (mul_pos (Nat.pos_of_ne_zero hm) (powRootPart_pos (Nat.pos_of_ne_zero hn))) heq).1).symm

/-- `d`-th power scaling homogeneity of `PaperLib.Nat.powRootPart`: for `1 ≤ d` and all
`m, n : ℕ`, `powRootPart d (m ^ d * n) = m * powRootPart d n`. -/
theorem powRootPart_pow_mul {d : ℕ} (hd : 1 ≤ d) (m n : ℕ) :
    powRootPart d (m ^ d * n) = m * powRootPart d n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_pow (Nat.ne_of_gt hd), zero_mul, zero_mul, powRootPart_zero]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hmn : m ^ d * n ≠ 0 := mul_ne_zero (pow_ne_zero d hm) hn
      have heq : powFreeCore d n * (m * powRootPart d n) ^ d = m ^ d * n := by
        calc
          powFreeCore d n * (m * powRootPart d n) ^ d
            = m ^ d * (powFreeCore d n * (powRootPart d n) ^ d) := by
                rw [mul_pow, mul_left_comm]
          _ = m ^ d * n := by rw [powFreeCore_mul_powRootPart_pow]
      exact ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq hd hmn (isRFree_powFreeCore hd hn)
        (mul_pos (Nat.pos_of_ne_zero hm) (powRootPart_pos (Nat.pos_of_ne_zero hn))) heq).2).symm

end Decomposition

/-! ### Radical Invariance, Size Bounds, and Stabilization -/

section RadicalAndBounds

open UniqueFactorizationMonoid in
/-- For `1 ≤ d`, `UniqueFactorizationMonoid.radical n` divides
`powFreeCore d n * powRootPart d n`. -/
theorem radical_dvd_powFreeCore_mul_powRootPart {d n : ℕ} (hd : 1 ≤ d) :
    radical n ∣ powFreeCore d n * powRootPart d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmul : powFreeCore d n * powRootPart d n ≠ 0 :=
      mul_ne_zero (powFreeCore_ne_zero hn) (powRootPart_ne_zero hn)
    rw [Nat.radical_dvd_iff hmul]
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp ⊢
    rw [Nat.factorization_mul (powFreeCore_ne_zero hn) (powRootPart_ne_zero hn),
      Finsupp.add_apply, factorization_powFreeCore, factorization_powRootPart]
    rcases lt_or_ge (n.factorization p) d with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hp) _)
    · exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.div_pos hge hd))

/-- For `1 ≤ d`, `powFreeCore d n * powRootPart d n` divides `n`. -/
theorem powFreeCore_mul_powRootPart_dvd {d n : ℕ} (hd : 1 ≤ d) :
    powFreeCore d n * powRootPart d n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← Nat.factorization_le_iff_dvd
      (mul_ne_zero (powFreeCore_ne_zero hn) (powRootPart_ne_zero hn)) hn]
    intro p
    rw [Nat.factorization_mul (powFreeCore_ne_zero hn) (powRootPart_ne_zero hn),
      Finsupp.add_apply, factorization_powFreeCore, factorization_powRootPart]
    calc
      n.factorization p % d + n.factorization p / d
        ≤ n.factorization p % d + d * (n.factorization p / d) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hd) _
      _ = n.factorization p := Nat.mod_add_div _ _

open UniqueFactorizationMonoid in
/-- For `1 ≤ d`, the product `powFreeCore d n * powRootPart d n` has the same radical as `n`. -/
theorem radical_powFreeCore_mul_powRootPart {d n : ℕ} (hd : 1 ≤ d) :
    radical (powFreeCore d n * powRootPart d n) = radical n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmul : powFreeCore d n * powRootPart d n ≠ 0 :=
      mul_ne_zero (powFreeCore_ne_zero hn) (powRootPart_ne_zero hn)
    apply Nat.dvd_antisymm
    · exact radical_dvd_radical (powFreeCore_mul_powRootPart_dvd hd) hn
    · exact (dvd_radical_iff isRadical_radical hmul).mpr
        (radical_dvd_powFreeCore_mul_powRootPart hd)

open UniqueFactorizationMonoid in
/-- For `1 ≤ d` and `n ≠ 0`, `powFreeCore d n` divides `(radical n) ^ (d - 1)`. -/
theorem powFreeCore_dvd_radical_pow {d n : ℕ} (hd : 1 ≤ d) (hn : n ≠ 0) :
    powFreeCore d n ∣ (radical n) ^ (d - 1) := by
  have hrad0 : (radical n) ^ (d - 1) ≠ 0 := pow_ne_zero _ radical_ne_zero
  rw [← Nat.factorization_le_iff_dvd (powFreeCore_ne_zero hn) hrad0]
  intro p
  rw [factorization_powFreeCore, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ n.primeFactors
  · have hprad : p ∈ (radical n).primeFactors := by rwa [Nat.primeFactors_radical]
    have hpos : 1 ≤ (radical n).factorization p :=
      Nat.pos_of_ne_zero (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hprad)
    have hmod : n.factorization p % d ≤ d - 1 := by
      have hlt := Nat.mod_lt (n.factorization p) hd
      omega
    exact hmod.trans (Nat.le_mul_of_pos_right (d - 1) hpos)
  · have hp0 : n.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    simp [hp0]

open UniqueFactorizationMonoid in
/-- For `n ≠ 0`, the squarefree core `powFreeCore 2 n` divides `radical n`. -/
theorem powFreeCore_two_dvd_radical {n : ℕ} (hn : n ≠ 0) :
    powFreeCore 2 n ∣ radical n := by
  simpa using powFreeCore_dvd_radical_pow (by decide : 1 ≤ 2) hn

open UniqueFactorizationMonoid in
/-- For every `n : ℕ`, `(powFreeCore 2 n * powRootPart 2 n) ^ 2` divides `n * radical n`. -/
theorem powFreeCore_two_mul_powRootPart_two_sq_dvd (n : ℕ) :
    (powFreeCore 2 n * powRootPart 2 n) ^ 2 ∣ n * radical n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hid : (powFreeCore 2 n * powRootPart 2 n) ^ 2 = n * powFreeCore 2 n := by
      calc
        (powFreeCore 2 n * powRootPart 2 n) ^ 2
          = (powFreeCore 2 n * (powRootPart 2 n) ^ 2) * powFreeCore 2 n := by ring
        _ = n * powFreeCore 2 n := by rw [powFreeCore_mul_powRootPart_pow]
    rw [hid]
    exact mul_dvd_mul_left n (powFreeCore_two_dvd_radical hn)

open UniqueFactorizationMonoid in
/-- Quadratic radical bound: for every `n : ℕ`,
`(powFreeCore 2 n * powRootPart 2 n) ^ 2 ≤ n * radical n`. -/
theorem powFreeCore_two_mul_powRootPart_two_sq_le (n : ℕ) :
    (powFreeCore 2 n * powRootPart 2 n) ^ 2 ≤ n * radical n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero hn) (Nat.radical_pos n))
      (powFreeCore_two_mul_powRootPart_two_sq_dvd n)

/-- Every positive integer `n < 2 ^ d` is `d`-free. -/
theorem isRFree_of_lt_two_pow {d n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ d) :
    IsRFree d n := by
  intro p hp hdiv
  have hle : p ^ d ≤ n := Nat.le_of_dvd hn hdiv
  have h2 : 2 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp.two_le d
  omega

/-- Stabilization of `PaperLib.Nat.powRootPart` for large exponents: if `0 < n < 2 ^ d`, then
`powRootPart d n = 1`. -/
theorem powRootPart_eq_one_of_lt_two_pow {d n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ d) :
    powRootPart d n = 1 :=
  powRootPart_eq_one_of_isRFree (isRFree_of_lt_two_pow hn hlt)

/-- Stabilization of `PaperLib.Nat.powFreeCore` for large exponents: if `0 < n < 2 ^ d`, then
`powFreeCore d n = n`. -/
theorem powFreeCore_eq_self_of_lt_two_pow {d n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ d) :
    powFreeCore d n = n :=
  powFreeCore_eq_self_of_isRFree (isRFree_of_lt_two_pow hn hlt)

end RadicalAndBounds

/-! ### Concrete Witnesses -/

section Witnesses

private lemma isRFree_three_nine : IsRFree 3 9 := by
  intro p hp hd
  have hle : p ^ 3 ≤ 9 := Nat.le_of_dvd (by decide) hd
  have hlt : p < 3 := by
    by_contra! h3
    have hpow : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h3 3
    omega
  have hp2 : p = 2 := by
    have := hp.two_le
    omega
  subst hp2
  exact (by decide : ¬ 2 ^ 3 ∣ 9) hd

/-- Concrete witness: `powFreeCore 2 72 = 2` (`72 = 2 * 6 ^ 2`). -/
theorem powFreeCore_two_seventyTwo : powFreeCore 2 72 = 2 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq (by decide) (by decide)
    (isRFree_prime Nat.prime_two (by decide)) (by decide : 0 < 6) (by decide)).1).symm

/-- Concrete witness: `powRootPart 2 72 = 6` (`72 = 2 * 6 ^ 2`). -/
theorem powRootPart_two_seventyTwo : powRootPart 2 72 = 6 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq (by decide) (by decide)
    (isRFree_prime Nat.prime_two (by decide)) (by decide : 0 < 6) (by decide)).2).symm

/-- Concrete witness: `powFreeCore 3 72 = 9` (`72 = 9 * 2 ^ 3`). -/
theorem powFreeCore_three_seventyTwo : powFreeCore 3 72 = 9 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq (by decide) (by decide)
    isRFree_three_nine (by decide : 0 < 2) (by decide)).1).symm

/-- Concrete witness: `powRootPart 3 72 = 2` (`72 = 9 * 2 ^ 3`). -/
theorem powRootPart_three_seventyTwo : powRootPart 3 72 = 2 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq (by decide) (by decide)
    isRFree_three_nine (by decide : 0 < 2) (by decide)).2).symm

/-- Concrete witness: `powFreeCore 2 12 = 3` (`12 = 3 * 2 ^ 2`). -/
theorem powFreeCore_two_twelve : powFreeCore 2 12 = 3 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq (by decide) (by decide)
    (isRFree_prime Nat.prime_three (by decide)) (by decide : 0 < 2) (by decide)).1).symm

/-- Concrete witness: `powRootPart 2 12 = 2` (`12 = 3 * 2 ^ 2`). -/
theorem powRootPart_two_twelve : powRootPart 2 12 = 2 :=
  ((eq_powFreeCore_and_powRootPart_of_mul_pow_eq (by decide) (by decide)
    (isRFree_prime Nat.prime_three (by decide)) (by decide : 0 < 2) (by decide)).2).symm

/-- Concrete witness: `powFreeCore 3 12 = 12` (`12` is `3`-free). -/
theorem powFreeCore_three_twelve : powFreeCore 3 12 = 12 :=
  powFreeCore_eq_self_of_isRFree isRFree_three_twelve

/-- Concrete witness: `powRootPart 3 12 = 1` (`12` is `3`-free). -/
theorem powRootPart_three_twelve : powRootPart 3 12 = 1 :=
  powRootPart_eq_one_of_isRFree isRFree_three_twelve

end Witnesses

end PaperLib.Nat
