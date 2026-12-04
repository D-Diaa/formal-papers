/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Zassenhaus.IteratedAdjoint

import Mathlib.Data.Nat.Cast.Field

/-!
# The Casas-Murua-Nadinic Lie-Bracket Recursion for Zassenhaus Exponents

This module formalizes the Casas-Murua-Nadinic (2012) pure Lie-bracket recursion (`LieRing.cmnF`
and `LieRing.cmnC`) for the Zassenhaus exponents over any Lie algebra `L` over a commutative
`ℚ`-algebra `R`, derives the explicit low-degree formulas
`C_2 = (-1 / 2) • ⁅x, y⁆` and `C_3 = (1 / 3) • ⁅y, ⁅x, y⁆⁆ + (1 / 6) • ⁅x, ⁅x, y⁆⁆`, and proves
vanishing of all higher exponents in the commuting case (`⁅x, y⁆ = 0`) and in the two-step
nilpotent case (`⁅x, ⁅x, y⁆⁆ = 0` and `⁅y, ⁅x, y⁆⁆ = 0` for `3 ≤ n`). All results are proved under
standard Lean axioms.

## Main definitions

* `LieRing.cmnF`: the Casas-Murua-Nadinic auxiliary two-parameter Lie-bracket array $f_{m,n}$.
* `LieRing.cmnC`: the Casas-Murua-Nadinic Zassenhaus Lie-exponent sequence $C_n$.

## Main results

* `LieRing.cmnF_zero_left`, `LieRing.cmnF_zero_right`, `LieRing.cmnF_one`,
  `LieRing.cmnF_succ_succ`: boundary and recursive row equations for `LieRing.cmnF`.
* `LieRing.cmnC_zero`, `LieRing.cmnC_one`, `LieRing.cmnC_succ`: boundary and defining equations for
  `LieRing.cmnC`.
* `LieRing.cmnC_two`, `LieRing.cmnC_three`: explicit low-degree formulas for $C_2$ and $C_3$.
* `LieRing.cmnF_of_lie_eq_zero`, `LieRing.cmnC_of_lie_eq_zero`, `LieRing.cmnC_of_lie_lie_eq_zero`:
  vanishing of all higher exponents for commuting and two-step nilpotent pairs.

## References

* F. Casas, A. Murua, and M. Nadinic, *Efficient computation of the Zassenhaus formula*, Comput.
  Phys. Commun. **183** (2012), 2386–2391, doi:10.1016/j.cpc.2012.06.006, arXiv:1204.0389.
* D. Scholz and M. Weyrauch, *A note on the Zassenhaus product formula*, J. Math. Phys. **47**
  (2006), 033505, doi:10.1063/1.2178586.
* S. Blanes, F. Casas, J. A. Oteo, and J. Ros, *The Magnus expansion and some of its
  applications*, Phys. Rep. **470** (2009), 151–238, doi:10.1016/j.physrep.2008.11.001.
* C. Reutenauer, *Free Lie Algebras*, Oxford University Press, 1993,
  doi:10.1093/oso/9780198536796.001.0001.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  ISBN 3-540-64242-0.

## Tags

Zassenhaus formula, Lie algebra, Casas-Murua-Nadinic recursion, iterated adjoint, nilpotent
-/

public section

namespace LieRing

section CMNRecursion

variable (R : Type*) {L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]

/-- Auxiliary two-parameter array $f_{m, n}$ ($m, n \ge 1$, zero at $m = 0$ or $n = 0$) in the
Casas-Murua-Nadinic Lie-bracket recursion for Zassenhaus exponents over a commutative
$\mathbb{Q}$-algebra $R$, defined by well-founded lexicographic recursion on $(n, m)$. -/
def cmnF (x y : L) : ℕ → ℕ → L
  | 0, _ => 0
  | _ + 1, 0 => 0
  | 1, n + 1 =>
    ∑ j ∈ Finset.Icc 1 (n + 1),
      algebraMap ℚ R
          ((-1 : ℚ) ^ (n + 1) / ((j.factorial : ℚ) * (((n + 1 - j).factorial : ℚ)))) •
        adIter y (n + 1 - j) (adIter x j y)
  | m + 2, n + 1 =>
    if _hmn : m + 2 ≤ n + 1 then
      let cm :=
        algebraMap ℚ R (1 / ((m + 2 : ℕ) : ℚ)) •
          cmnF x y (max 1 ((m + 1) / 2)) (m + 1)
      ∑ j ∈ Finset.range ((n + 1) / (m + 2)),
        algebraMap ℚ R ((-1 : ℚ) ^ j / (j.factorial : ℚ)) •
          adIter cm j (cmnF x y (m + 1) (n + 1 - (m + 2) * j))
    else 0
termination_by m n => (n, m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · rcases eq_or_ne j 0 with hj0 | hjpos
    · rw [hj0, mul_zero, Nat.sub_zero]
      exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · exact Prod.Lex.left _ _
        (Nat.sub_lt (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hjpos)))

/-- Casas-Murua-Nadinic Zassenhaus Lie-exponent sequence $C_n$ ($n \ge 2$, zero for $n < 2$) over a
commutative $\mathbb{Q}$-algebra $R$, defined by
$C_{n+1} = \frac{1}{n+1} f_{\max(1, \lfloor n / 2 \rfloor),\, n}$ for $n \ge 1$. -/
def cmnC (x y : L) : ℕ → L
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    algebraMap ℚ R (1 / ((n + 2 : ℕ) : ℚ)) • cmnF R x y (max 1 ((n + 1) / 2)) (n + 1)

/-- `cmnF` vanishes when its first index is `0`. -/
@[simp, grind =]
theorem cmnF_zero_left (x y : L) (n : ℕ) : cmnF R x y 0 n = 0 := by
  rw [cmnF]

/-- `cmnF` vanishes when its second index is `0`. -/
@[simp, grind =]
theorem cmnF_zero_right (x y : L) (m : ℕ) : cmnF R x y m 0 = 0 := by
  cases m <;> rw [cmnF]

/-- Base row $m = 1$ of the Casas-Murua-Nadinic recursion:
$f_{1, n} = \sum_{j=1}^n \frac{(-1)^n}{j!(n-j)!} \mathrm{ad}_y^{n-j} \mathrm{ad}_x^j(y)$. -/
theorem cmnF_one (x y : L) (n : ℕ) :
    cmnF R x y 1 n =
      ∑ j ∈ Finset.Icc 1 n,
        algebraMap ℚ R ((-1 : ℚ) ^ n / ((j.factorial : ℚ) * ((n - j).factorial : ℚ))) •
          adIter y (n - j) (adIter x j y) := by
  cases n with
  | zero => simp
  | succ n => rw [cmnF]

/-- `cmnC` vanishes at index `0`. -/
@[simp, grind =]
theorem cmnC_zero (x y : L) : cmnC R x y 0 = 0 := by rfl

/-- `cmnC` vanishes at index `1`. -/
@[simp, grind =]
theorem cmnC_one (x y : L) : cmnC R x y 1 = 0 := by rfl

/-- Defining formula for `cmnC R x y (n + 1)` for `1 ≤ n`. -/
theorem cmnC_succ (x y : L) {n : ℕ} (hn : 1 ≤ n) :
    cmnC R x y (n + 1) =
      algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) • cmnF R x y (max 1 (n / 2)) n := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ k => rfl

/-- Recursive step $m \ge 2$ of the Casas-Murua-Nadinic array:
$f_{m+2, n} = \sum_{j=0}^{\lfloor n / (m+2) \rfloor - 1} \frac{(-1)^j}{j!}
\mathrm{ad}_{C_{m+2}}^j(f_{m+1, n - (m+2)j})$. -/
theorem cmnF_succ_succ (x y : L) (m n : ℕ) :
    cmnF R x y (m + 2) n =
      ∑ j ∈ Finset.range (n / (m + 2)),
        algebraMap ℚ R ((-1 : ℚ) ^ j / (j.factorial : ℚ)) •
          adIter (cmnC R x y (m + 2)) j (cmnF R x y (m + 1) (n - (m + 2) * j)) := by
  cases n with
  | zero => simp
  | succ n =>
    conv_lhs => rw [cmnF]
    split_ifs with hmn
    · rfl
    · rw [Nat.div_eq_of_lt (Nat.lt_of_not_le hmn), Finset.range_zero, Finset.sum_empty]

private lemma cmnF_one_one (x y : L) :
    cmnF R x y 1 1 = algebraMap ℚ R (-1) • ⁅x, y⁆ := by
  rw [cmnF_one, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
  simp only [Nat.sub_self, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
    adIter_zero, adIter_one, div_one]

/-- Explicit degree-$2$ Casas-Murua-Nadinic term: $C_2 = -\frac{1}{2}[x, y]$. -/
theorem cmnC_two (x y : L) :
    cmnC R x y 2 = algebraMap ℚ R (-1 / 2) • ⁅x, y⁆ := by
  rw [cmnC_succ R x y le_rfl]
  have hm : max 1 (1 / 2) = 1 := by decide
  rw [hm, cmnF_one_one, smul_smul, ← map_mul]
  congr 2
  norm_num

/-- Explicit degree-$3$ Casas-Murua-Nadinic term:
$C_3 = \frac{1}{3}[y, [x, y]] + \frac{1}{6}[x, [x, y]]$. -/
theorem cmnC_three (x y : L) :
    cmnC R x y 3 =
      algebraMap ℚ R (1 / 3) • ⁅y, ⁅x, y⁆⁆ + algebraMap ℚ R (1 / 6) • ⁅x, ⁅x, y⁆⁆ := by
  rw [cmnC_succ R x y (by omega : 1 ≤ 2)]
  have hm : max 1 (2 / 2) = 1 := by decide
  have hicc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hm, cmnF_one, hicc, Finset.sum_pair (by decide), smul_add]
  simp only [Nat.add_one_sub_one, Nat.sub_self, Nat.factorial_one, Nat.factorial_two,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat, adIter_zero, adIter_succ, smul_smul,
    ← map_mul]
  congr 1 <;> congr 2 <;> norm_num

private lemma cmnF_add_two_eq_zero_of_forall {x y : L} {m₀ : ℕ}
    (h0 : ∀ k : ℕ, cmnF R x y (m₀ + 1) k = 0) (d k : ℕ) :
    cmnF R x y (m₀ + 1 + d) k = 0 := by
  induction d generalizing k with
  | zero => exact h0 k
  | succ d ih =>
    rw [← Nat.add_assoc, show m₀ + 1 + d + 1 = (m₀ + d) + 2 from by omega, cmnF_succ_succ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show m₀ + d + 1 = m₀ + 1 + d from by omega, ih, adIter_zero_right, smul_zero]

/-- If `⁅x, y⁆ = 0`, every entry `cmnF R x y m n` of the Casas-Murua-Nadinic array vanishes. -/
theorem cmnF_of_lie_eq_zero {x y : L} (hxy : ⁅x, y⁆ = 0) (m n : ℕ) :
    cmnF R x y m n = 0 := by
  cases m with
  | zero => exact cmnF_zero_left R x y n
  | succ m =>
    have hf1 : ∀ k : ℕ, cmnF R x y 1 k = 0 := fun k ↦ by
      rw [cmnF_one]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hj).1
      rw [Nat.add_comm 1 r, adIter_succ', hxy, adIter_zero_right, adIter_zero_right, smul_zero]
    simpa [Nat.zero_add, Nat.add_comm 1 m] using cmnF_add_two_eq_zero_of_forall R (m₀ := 0) hf1 m n

/-- If `⁅x, y⁆ = 0`, every Casas-Murua-Nadinic Zassenhaus exponent `cmnC R x y n` vanishes. -/
theorem cmnC_of_lie_eq_zero {x y : L} (hxy : ⁅x, y⁆ = 0) (n : ℕ) :
    cmnC R x y n = 0 := by
  match n with
  | 0 => exact cmnC_zero R x y
  | 1 => exact cmnC_one R x y
  | k + 2 =>
    rw [cmnC_succ R x y (Nat.succ_le_succ (Nat.zero_le k)), cmnF_of_lie_eq_zero R hxy, smul_zero]

private lemma cmnF_one_of_lie_lie_eq_zero {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) {k : ℕ} (hk : 2 ≤ k) : cmnF R x y 1 k = 0 := by
  rw [cmnF_one]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_of_add_le (by omega : 1 + 1 ≤ k))
    rw [hr, Nat.add_comm 1 r, adIter_one, adIter_succ', hy, adIter_zero_right, smul_zero]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj2
    rw [show 2 + r = r + 1 + 1 from by omega, adIter_succ', adIter_succ', hx,
      adIter_zero_right, adIter_zero_right, smul_zero]

private lemma cmnF_two_of_lie_lie_eq_zero {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) (k : ℕ) : cmnF R x y 2 k = 0 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, cmnF_succ_succ]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j < k / 2 := Finset.mem_range.mp hj
  rcases eq_or_ne j 0 with rfl | hj0
  · have hk2 : 2 ≤ k :=
      (Nat.le_div_iff_mul_le (by decide)).mp hjk |>.trans' (by decide)
    simp only [Nat.zero_add, mul_zero, Nat.sub_zero]
    rw [cmnF_one_of_lie_lie_eq_zero R hx hy hk2, adIter_zero_right, smul_zero]
  · simp only [Nat.zero_add]
    rcases lt_trichotomy (k - 2 * j) 1 with hr0 | hr1 | hr2
    · rw [Nat.lt_one_iff.mp hr0, cmnF_zero_right, adIter_zero_right, smul_zero]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hj0)
      rw [hr1, cmnC_two, cmnF_one_one, Nat.add_comm 1 r, adIter_succ', smul_lie, lie_smul,
        lie_self, smul_zero, smul_zero, adIter_zero_right, smul_zero]
    · rw [cmnF_one_of_lie_lie_eq_zero R hx hy hr2, adIter_zero_right, smul_zero]

/-- Under the two-step nilpotent commutator conditions `⁅x, ⁅x, y⁆⁆ = 0` and `⁅y, ⁅x, y⁆⁆ = 0`,
all Casas-Murua-Nadinic Zassenhaus exponents `cmnC R x y n` of degree `3 ≤ n` vanish. -/
theorem cmnC_of_lie_lie_eq_zero {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0) (hy : ⁅y, ⁅x, y⁆⁆ = 0)
    {n : ℕ} (hn : 3 ≤ n) : cmnC R x y n = 0 := by
  -- Step 1: Extend row-2 vanishing to all rows `m ≥ 2`.
  have hfm : ∀ d k : ℕ, cmnF R x y (d + 2) k = 0 := fun d k ↦ by
    simpa [Nat.add_comm 2 d] using
      cmnF_add_two_eq_zero_of_forall R (m₀ := 1) (cmnF_two_of_lie_lie_eq_zero R hx hy) d k
  -- Step 2: Unfold `cmnC` at `n = (k + 2) + 1` and split on whether `max 1 ((k + 2) / 2)` is `1`.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + k = (k + 2) + 1 from by omega, cmnC_succ R x y (by omega : 1 ≤ k + 2)]
  rcases eq_or_lt_of_le (le_max_left 1 ((k + 2) / 2)) with hm1 | hm2
  · rw [← hm1, cmnF_one_of_lie_lie_eq_zero R hx hy (by omega), smul_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2
    rw [hd, Nat.add_comm 2 d, hfm, smul_zero]

end CMNRecursion

end LieRing
