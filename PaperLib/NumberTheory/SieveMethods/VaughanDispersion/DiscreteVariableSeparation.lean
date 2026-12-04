module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Exact Dyadic Prefix Variable Separation for Hyperbolic Bilinear Sums

This module develops the exact combinatorial binary-tree variable-separation identity decoupling
the discrete hyperbolic summation domain $m k \le N$ (equivalently $k < \min(K, \lfloor N/m\rfloor)
+ 1$ for $1 \le m$ and $k \le K$) into disjoint Cartesian rectangles indexed by dyadic tree depth
$s < r$ and binary prefix quotient $t < 2^{r - 1 - s}$, together with $L^2$ fiber energy
conservation and a general bilinear Large Sieve transfer theorem with zero truncation error.

## Mathematical overview

1. **Binary prefix partition of $\{0, \dots, B - 1\}$ (`dyadicLeftBlock`, `prefixBitActive`)**:
   For $s, t \in \mathbb{N}$, `dyadicLeftBlock s t` is the half-open dyadic interval
   $[t \cdot 2^{s+1}, t \cdot 2^{s+1} + 2^s)$ consisting of integers $k$ with
   $\lfloor k / 2^{s+1} \rfloor = t$ and $s$-th binary digit $\lfloor k / 2^s \rfloor \bmod 2 = 0$.
   Whenever $B < 2^r$, every $k < B$ belongs to `dyadicLeftBlock s t` for a unique pair $(s, t)$
   satisfying $s < r$, $t < 2^{r - 1 - s}$, and `prefixBitActive B s t` (meaning
   $\lfloor B / 2^{s+1} \rfloor = t$ and $\lfloor B / 2^s \rfloor \bmod 2 = 1$, i.e., $s$ is the
   most significant bit at which $k$ and $B$ differ).
2. **Exact hyperbolic-to-rectangular decoupling (`hyperbolicBilinearSum_eq_rect_sum`)**:
   Setting $r = \lfloor \log_2(K + 1) \rfloor + 1$ (`dyadicDepth K`) ensures
   $B(m) := \min(K, \lfloor N / m \rfloor) + 1 \le K + 1 < 2^r$ for every $m \ge 1$. Expanding the
   hyperbolic cutoff $k < B(m)$ along the binary prefix partition decomposes
   `hyperbolicBilinearSum f g I J N` and character-twisted `hyperbolicTwistedSum f g I J N χ` into
   a sum over $s < r$ and $t < 2^{r - 1 - s}$ of exact factored rectangular products with zero
   error term.
3. **Disjoint-fiber $L^2$ energy conservation and Large Sieve transfer
   (`hyperbolic_largeSieve_transfer`)**:
   At each fixed scale $s$, the active $m$-fibers $\{m \in I : \mathrm{prefixBitActive}(B(m), s,
   t)\}$ and the dyadic $k$-blocks `dyadicLeftBlock s t` are pairwise disjoint as $t$ varies, so
   their total squared $\ell^2$ norms are bounded by $\sum_{m \in I} \|f(m)\|^2$ and
   $\sum_{k \in J} \|g(k)\|^2$. Applying Cauchy–Schwarz over $(t, i)$ transfers any rectangular
   Large Sieve bounds with constants $A_I, A_J$ to the hyperbolic bilinear sum at the cost of a
   pure logarithmic factor $r = \lfloor \log_2(K + 1) \rfloor + 1$.
4. **Sanity checks, orthogonal non-vacuity witness, and sharpness counterexamples**:
   Explicit evaluations at $r = 2$ ($B \in \{0, 1, 2, 3\}$) and $(M, K, N) = (4, 4, 6)$, a concrete
   orthogonal parity-character witness, boundary failure at $B = 2^r$, necessity of $1 \le m$, and
   the rank-$2$ determinant obstruction proving single-rectangle non-factorability of
   $\mathbf{1}_{m k \le N}$ for $N \ge 2$.

## Main declarations

In `namespace NumberTheory.SieveMethods.VaughanDispersion.DiscreteVariableSeparation`:
- `dyadicLeftBlock`, `prefixBitActive`, `dyadicPrefixUnion`,
  `existsUnique_prefixBitActive_dyadicLeftBlock`, `dyadicPrefixUnion_eq_range`
- `dyadicDepth`, `hyperbolicBilinearSum`, `hyperbolicTwistedSum`, `leftFiberCoeff`,
  `rightBlockCoeff`, `hyperbolicBilinearSum_eq_rect_sum`
- `sum_norm_sq_leftFiberCoeff_le`, `sum_norm_sq_rightBlockCoeff_le`,
  `hyperbolic_largeSieve_transfer`, `hyperbolic_multiplicative_largeSieve_transfer`
- `modThreeCharFamily`, `hyperbolicIndicatorMatrix`,
  `not_exists_rank_one_hyperbolic_indicator`

## Source correspondence

- R. C. Vaughan (1977), *Sommes trigonométriques sur les nombres premiers*, C. R. Acad. Sci. Paris
  Sér. A 285, A981–A983.
- H. Davenport (2000), *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, Ch. 24 & Ch. 28.
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanDispersion.DiscreteVariableSeparation

open Complex Finset

/-! ### Section 1: Left-Child Dyadic Blocks and Binary Prefix Partition -/

/-- Left-child dyadic interval $[t \cdot 2^{s+1}, t \cdot 2^{s+1} + 2^s)$ at bit scale $s$ and
prefix quotient $t$, consisting of natural numbers whose $(s+1)$-bit prefix quotient is $t$ and
whose $s$-th binary bit is $0$. -/
def dyadicLeftBlock (s t : ℕ) : Finset ℕ :=
  Finset.Ico (t * 2 ^ (s + 1)) (t * 2 ^ (s + 1) + 2 ^ s)

/-- Definitional unfolding of `dyadicLeftBlock`. -/
theorem dyadicLeftBlock_def (s t : ℕ) :
    dyadicLeftBlock s t = Finset.Ico (t * 2 ^ (s + 1)) (t * 2 ^ (s + 1) + 2 ^ s) := rfl

/-- Interval membership criterion for `dyadicLeftBlock`. -/
@[simp] theorem mem_dyadicLeftBlock {s t k : ℕ} :
    k ∈ dyadicLeftBlock s t ↔ t * 2 ^ (s + 1) ≤ k ∧ k < t * 2 ^ (s + 1) + 2 ^ s := Finset.mem_Ico

/-- Every left-child dyadic block at scale $s$ has cardinality $2^s$. -/
@[simp] theorem card_dyadicLeftBlock (s t : ℕ) : (dyadicLeftBlock s t).card = 2 ^ s := by
  rw [dyadicLeftBlock_def, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Every left-child dyadic block `dyadicLeftBlock s t` is nonempty, containing
$t \cdot 2^{s+1}$. -/
theorem dyadicLeftBlock_nonempty (s t : ℕ) : (dyadicLeftBlock s t).Nonempty :=
  ⟨t * 2 ^ (s + 1), mem_dyadicLeftBlock.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (by positivity)⟩⟩

/-- Binary quotient-and-bit characterization of `dyadicLeftBlock`: $k$ lies in
$[t \cdot 2^{s+1}, t \cdot 2^{s+1} + 2^s)$ if and only if $\lfloor k / 2^{s+1} \rfloor = t$ and
$\lfloor k / 2^s \rfloor \bmod 2 = 0$. -/
theorem mem_dyadicLeftBlock_iff_div_and_bit {s t k : ℕ} :
    k ∈ dyadicLeftBlock s t ↔ k / 2 ^ (s + 1) = t ∧ (k / 2 ^ s) % 2 = 0 := by
  rw [mem_dyadicLeftBlock]
  have hp : 0 < 2 ^ s := by positivity
  have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := by ring
  have hmul₁ : 2 * t * 2 ^ s = t * 2 ^ (s + 1) := by ring
  have hmul₂ : (2 * t + 1) * 2 ^ s = t * 2 ^ (s + 1) + 2 ^ s := by ring
  constructor
  · rintro ⟨hlo, hhi⟩
    have hdiv_eq : k / 2 ^ s = 2 * t := by
      have h1 : 2 * t ≤ k / 2 ^ s := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
      have h2 : k / 2 ^ s < 2 * t + 1 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith)
      omega
    refine ⟨?_, ?_⟩
    · rw [hpow, ← Nat.div_div_eq_div_mul, hdiv_eq]
      omega
    · rw [hdiv_eq]
      omega
  · rintro ⟨hqt, hbit⟩
    have hdiv2 : (k / 2 ^ s) / 2 = t := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
      exact hqt
    have hdiv_eq : k / 2 ^ s = 2 * t := by
      have hmod := Nat.div_add_mod (k / 2 ^ s) 2
      omega
    have hk_decomp := Nat.div_add_mod k (2 ^ s)
    rw [hdiv_eq] at hk_decomp
    have hrem : k % 2 ^ s < 2 ^ s := Nat.mod_lt k hp
    have hmul₃ : 2 ^ s * (2 * t) = t * 2 ^ (s + 1) := by ring
    omega

/-- At any fixed bit scale $s$, an integer $k$ belongs to `dyadicLeftBlock s t` for at most one
prefix quotient $t$. -/
theorem eq_of_mem_dyadicLeftBlock {s t₁ t₂ k : ℕ}
    (h₁ : k ∈ dyadicLeftBlock s t₁) (h₂ : k ∈ dyadicLeftBlock s t₂) :
    t₁ = t₂ := by
  have hq₁ := (mem_dyadicLeftBlock_iff_div_and_bit.mp h₁).1
  have hq₂ := (mem_dyadicLeftBlock_iff_div_and_bit.mp h₂).1
  exact hq₁.symm.trans hq₂

/-- Distinct prefix quotients $t_1 \ne t_2$ yield disjoint dyadic blocks at scale $s$. -/
theorem disjoint_dyadicLeftBlock_of_ne {s t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (dyadicLeftBlock s t₁) (dyadicLeftBlock s t₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_dyadicLeftBlock h₁ h₂)

/-- For every fixed scale $s$, the family `t ↦ dyadicLeftBlock s t` is pairwise disjoint on `ℕ`. -/
theorem pairwiseDisjoint_dyadicLeftBlock (s : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicLeftBlock s) :=
  fun _ _ _ _ hne ↦ disjoint_dyadicLeftBlock_of_ne hne

private lemma two_pow_split_depth {r s : ℕ} (hs : s < r) :
    2 ^ (r - 1 - s) * 2 ^ (s + 1) = 2 ^ r := by
  rw [← pow_add]
  congr 1
  omega

/-- Every element of `dyadicLeftBlock s t` with $s < r$ and $t < 2^{r - 1 - s}$ is strictly less
than $2^r$. -/
theorem lt_two_pow_of_mem_dyadicLeftBlock {r s t k : ℕ}
    (hs : s < r) (ht : t < 2 ^ (r - 1 - s)) (hk : k ∈ dyadicLeftBlock s t) :
    k < 2 ^ r := by
  rcases mem_dyadicLeftBlock.mp hk with ⟨_, hhi⟩
  have hpow : 2 ^ s < 2 ^ (s + 1) := by
    rw [pow_succ]
    have hp : 0 < 2 ^ s := by positivity
    omega
  have hstep : t * 2 ^ (s + 1) + 2 ^ s < (t + 1) * 2 ^ (s + 1) := by
    rw [add_one_mul]
    exact Nat.add_lt_add_left hpow _
  have htop : (t + 1) * 2 ^ (s + 1) ≤ 2 ^ r := by
    rw [← two_pow_split_depth hs]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
  exact (hhi.trans hstep).trans_le htop

/-- Inclusion of `dyadicLeftBlock s t` into `Finset.range (2 ^ r)` when $s < r$ and
$t < 2^{r - 1 - s}$. -/
theorem dyadicLeftBlock_subset_range {r s t : ℕ}
    (hs : s < r) (ht : t < 2 ^ (r - 1 - s)) :
    dyadicLeftBlock s t ⊆ Finset.range (2 ^ r) :=
  fun _ hk ↦ Finset.mem_range.mpr (lt_two_pow_of_mem_dyadicLeftBlock hs ht hk)

/-- Binary prefix selector predicate: `prefixBitActive B s t` holds when the upper bound $B$ has
$(s+1)$-bit prefix quotient $\lfloor B / 2^{s+1} \rfloor = t$ and active $s$-th binary digit
$\lfloor B / 2^s \rfloor \bmod 2 = 1$. -/
def prefixBitActive (B s t : ℕ) : Prop :=
  B / 2 ^ (s + 1) = t ∧ (B / 2 ^ s) % 2 = 1

/-- Definitional unfolding of `prefixBitActive`. -/
theorem prefixBitActive_def (B s t : ℕ) :
    prefixBitActive B s t ↔ B / 2 ^ (s + 1) = t ∧ (B / 2 ^ s) % 2 = 1 := Iff.rfl

/-- Decidability of `prefixBitActive B s t`. -/
instance instDecidablePrefixBitActive (B s t : ℕ) : Decidable (prefixBitActive B s t) :=
  inferInstanceAs (Decidable (B / 2 ^ (s + 1) = t ∧ (B / 2 ^ s) % 2 = 1))

/-- At upper bound $B = 0$, no binary bit is active. -/
@[simp]
theorem not_prefixBitActive_zero (s t : ℕ) : ¬ prefixBitActive 0 s t := by
  simp [prefixBitActive_def]

/-- For fixed $B$ and scale $s$, `prefixBitActive B s t` uniquely determines $t = B / 2^{s+1}$. -/
theorem prefixBitActive_unique_quotient {B s t₁ t₂ : ℕ}
    (h₁ : prefixBitActive B s t₁) (h₂ : prefixBitActive B s t₂) :
    t₁ = t₂ :=
  h₁.1.symm.trans h₂.1

/-- If `prefixBitActive B s t` holds, then $\lfloor B / 2^s \rfloor = 2 t + 1$. -/
theorem div_pow_eq_of_prefixBitActive {B s t : ℕ} (h : prefixBitActive B s t) :
    B / 2 ^ s = 2 * t + 1 := by
  rcases h with ⟨hqt, hbit⟩
  have hdiv2 : (B / 2 ^ s) / 2 = t := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    exact hqt
  have hmod := Nat.div_add_mod (B / 2 ^ s) 2
  omega

/-- Whenever $B < 2^r$, $s < r$, and `prefixBitActive B s t` holds, the prefix quotient satisfies
$t < 2^{r - 1 - s}$. -/
theorem quotient_lt_of_prefixBitActive {r B s t : ℕ}
    (hB : B < 2 ^ r) (hs : s < r) (hact : prefixBitActive B s t) :
    t < 2 ^ (r - 1 - s) := by
  rw [← hact.1, Nat.div_lt_iff_lt_mul (by positivity), two_pow_split_depth hs]
  exact hB

/-- **Forward Soundness of Binary Prefix Selection**: if $k \in \mathrm{dyadicLeftBlock}(s, t)$
and `prefixBitActive B s t` holds, then $k < B$. -/
theorem lt_of_mem_dyadicLeftBlock_of_prefixBitActive {B s t k : ℕ}
    (hk : k ∈ dyadicLeftBlock s t) (hact : prefixBitActive B s t) :
    k < B := by
  have hk_hi : k < t * 2 ^ (s + 1) + 2 ^ s := (mem_dyadicLeftBlock.mp hk).2
  have hdiv : B / 2 ^ s = 2 * t + 1 := div_pow_eq_of_prefixBitActive hact
  have hB_lo : t * 2 ^ (s + 1) + 2 ^ s ≤ B := by
    have hmul : (2 * t + 1) * 2 ^ s ≤ B := by
      rw [← hdiv]
      exact Nat.div_mul_le_self B (2 ^ s)
    have hid : t * 2 ^ (s + 1) + 2 ^ s = (2 * t + 1) * 2 ^ s := by ring
    linarith
  exact hk_hi.trans_le hB_lo

private lemma false_of_lt_scale_conflict {B s₁ t₁ s₂ t₂ k : ℕ}
    (hs : s₁ < s₂) (hB₁ : prefixBitActive B s₁ t₁) (hk₁ : k ∈ dyadicLeftBlock s₁ t₁)
    (hB₂ : prefixBitActive B s₂ t₂) (hk₂ : k ∈ dyadicLeftBlock s₂ t₂) :
    False := by
  have hk_div₁ : k / 2 ^ (s₁ + 1) = t₁ := (mem_dyadicLeftBlock_iff_div_and_bit.mp hk₁).1
  have hpow : 2 ^ s₂ = 2 ^ (s₁ + 1) * 2 ^ (s₂ - (s₁ + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have heq_div : k / 2 ^ s₂ = B / 2 ^ s₂ := by
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hk_div₁, hB₁.1]
  have hk_bit : (k / 2 ^ s₂) % 2 = 0 := (mem_dyadicLeftBlock_iff_div_and_bit.mp hk₂).2
  have hB_bit : (B / 2 ^ s₂) % 2 = 1 := hB₂.2
  omega

/-- **Uniqueness of Active Binary Prefix Coordinates**: for any $B$ and $k$, at most one pair
$(s, t)$ satisfies both `prefixBitActive B s t` and $k \in \mathrm{dyadicLeftBlock}(s, t)$, namely
the unique bit position $s$ where $k$ and $B$ first differ when scanned from most significant bit
downward. -/
theorem eq_of_prefixBitActive_and_mem_dyadicLeftBlock {B s₁ t₁ s₂ t₂ k : ℕ}
    (hB₁ : prefixBitActive B s₁ t₁) (hk₁ : k ∈ dyadicLeftBlock s₁ t₁)
    (hB₂ : prefixBitActive B s₂ t₂) (hk₂ : k ∈ dyadicLeftBlock s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have hs_eq : s₁ = s₂ := by
    rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
    · exact False.elim (false_of_lt_scale_conflict hlt hB₁ hk₁ hB₂ hk₂)
    · exact heq
    · exact False.elim (false_of_lt_scale_conflict hgt hB₂ hk₂ hB₁ hk₁)
  subst hs_eq
  exact ⟨rfl, prefixBitActive_unique_quotient hB₁ hB₂⟩

/-- Distinct active pairs $(s_1, t_1) \ne (s_2, t_2)$ for the same upper bound $B$ yield disjoint
dyadic left-child blocks. -/
theorem disjoint_dyadicLeftBlock_of_prefixBitActive {B s₁ t₁ s₂ t₂ : ℕ}
    (hB₁ : prefixBitActive B s₁ t₁) (hB₂ : prefixBitActive B s₂ t₂)
    (hne : (s₁, t₁) ≠ (s₂, t₂)) :
    Disjoint (dyadicLeftBlock s₁ t₁) (dyadicLeftBlock s₂ t₂) := by
  refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
  rcases eq_of_prefixBitActive_and_mem_dyadicLeftBlock hB₁ hk₁ hB₂ hk₂ with ⟨rfl, rfl⟩
  rfl

/-- **Existence of Active Binary Prefix Coordinates**: for every tree depth $r$, upper bound
$B < 2^r$, and integer $k < B$, there exist $s < r$ and $t < 2^{r - 1 - s}$ such that
`prefixBitActive B s t` and $k \in \mathrm{dyadicLeftBlock}(s, t)$. -/
theorem exists_prefixBitActive_dyadicLeftBlock :
    ∀ {r B k : ℕ}, B < 2 ^ r → k < B →
      ∃ s < r, ∃ t < 2 ^ (r - 1 - s), prefixBitActive B s t ∧ k ∈ dyadicLeftBlock s t
  | 0, B, k, hB, hk => by
    simp only [pow_zero] at hB
    omega
  | r + 1, B, k, hB, hk => by
    by_cases hB_low : B < 2 ^ r
    · rcases exists_prefixBitActive_dyadicLeftBlock hB_low hk with
        ⟨s, hs, t, ht, hact, hmem⟩
      have hpow_le : 2 ^ (r - 1 - s) ≤ 2 ^ (r + 1 - 1 - s) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨s, Nat.lt_succ_of_lt hs, t, ht.trans_le hpow_le, hact, hmem⟩
    · push Not at hB_low
      by_cases hk_low : k < 2 ^ r
      · refine ⟨r, Nat.lt_succ_self r, 0, by simp, ?_, ?_⟩
        · rw [prefixBitActive_def]
          have hdiv_top : B / 2 ^ (r + 1) = 0 := Nat.div_eq_of_lt hB
          have hdiv_mid : B / 2 ^ r = 1 := by
            have hp : 0 < 2 ^ r := by positivity
            have h1 : 1 ≤ B / 2 ^ r := (Nat.le_div_iff_mul_le hp).mpr (by linarith)
            have h2 : B / 2 ^ r < 2 :=
              (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ, mul_comm] using hB)
            omega
          rw [hdiv_top, hdiv_mid]
          exact ⟨rfl, rfl⟩
        · rw [mem_dyadicLeftBlock]
          exact ⟨by simp, by simpa using hk_low⟩
      · push Not at hk_low
        have hB' : B - 2 ^ r < 2 ^ r := by
          rw [pow_succ] at hB
          omega
        have hk' : k - 2 ^ r < B - 2 ^ r := by omega
        rcases exists_prefixBitActive_dyadicLeftBlock hB' hk' with
          ⟨s, hs, t', ht', hact', hmem'⟩
        refine ⟨s, Nat.lt_succ_of_lt hs, t' + 2 ^ (r - 1 - s), ?_, ?_, ?_⟩
        · have hexp : r + 1 - 1 - s = (r - 1 - s) + 1 := by omega
          rw [hexp, pow_succ]
          omega
        · rw [prefixBitActive_def] at hact' ⊢
          have hB_eq : B = (B - 2 ^ r) + 2 ^ (r - 1 - s) * 2 ^ (s + 1) := by
            rw [two_pow_split_depth hs]
            omega
          have hB_eq_s : B = (B - 2 ^ r) + (2 * 2 ^ (r - 1 - s)) * 2 ^ s := by
            have hmul : (2 * 2 ^ (r - 1 - s)) * 2 ^ s = 2 ^ r := by
              calc
                (2 * 2 ^ (r - 1 - s)) * 2 ^ s
                    = 2 ^ (r - 1 - s) * (2 ^ s * 2) := by ring
                _ = 2 ^ (r - 1 - s) * 2 ^ (s + 1) := by rw [pow_succ]
                _ = 2 ^ r := two_pow_split_depth hs
            rw [hmul]
            omega
          refine ⟨?_, ?_⟩
          · conv_lhs => rw [hB_eq]
            rw [Nat.add_mul_div_right _ _ (by positivity), hact'.1]
          · conv_lhs => rw [hB_eq_s]
            rw [Nat.add_mul_div_right _ _ (by positivity)]
            have hmod : (B - 2 ^ r) / 2 ^ s % 2 = 1 := hact'.2
            omega
        · rw [mem_dyadicLeftBlock] at hmem' ⊢
          have hadd : (t' + 2 ^ (r - 1 - s)) * 2 ^ (s + 1) =
              t' * 2 ^ (s + 1) + 2 ^ r := by
            rw [add_mul, two_pow_split_depth hs]
          omega

/-- **Exact Binary Prefix Partition Theorem (Unique Existence)**: for every tree depth $r$, upper
bound $B < 2^r$, and integer $k < B$, there exists a unique coordinate pair $p = (s, t)$ satisfying
$s < r$, $t < 2^{r - 1 - s}$, `prefixBitActive B s t`, and
$k \in \mathrm{dyadicLeftBlock}(s, t)$. -/
theorem existsUnique_prefixBitActive_dyadicLeftBlock {r B k : ℕ}
    (hB : B < 2 ^ r) (hk : k < B) :
    ∃! p : ℕ × ℕ,
      p.1 < r ∧ p.2 < 2 ^ (r - 1 - p.1) ∧
        prefixBitActive B p.1 p.2 ∧ k ∈ dyadicLeftBlock p.1 p.2 := by
  rcases exists_prefixBitActive_dyadicLeftBlock hB hk with ⟨s, hs, t, ht, hact, hmem⟩
  refine ⟨(s, t), ⟨hs, ht, hact, hmem⟩, ?_⟩
  rintro ⟨s', t'⟩ ⟨_, _, hact', hmem'⟩
  rcases eq_of_prefixBitActive_and_mem_dyadicLeftBlock hact' hmem' hact hmem with ⟨rfl, rfl⟩
  rfl

/-- Union of all active left-child dyadic blocks at tree depth $r$ for upper bound $B$. -/
def dyadicPrefixUnion (r B : ℕ) : Finset ℕ :=
  (Finset.range r).biUnion fun s ↦
    ((Finset.range (2 ^ (r - 1 - s))).filter (prefixBitActive B s)).biUnion (dyadicLeftBlock s)

/-- Definitional unfolding of `dyadicPrefixUnion`. -/
theorem dyadicPrefixUnion_def (r B : ℕ) :
    dyadicPrefixUnion r B =
      (Finset.range r).biUnion fun s ↦
        ((Finset.range (2 ^ (r - 1 - s))).filter (prefixBitActive B s)).biUnion
          (dyadicLeftBlock s) := rfl

/-- Membership characterization for `dyadicPrefixUnion r B`. -/
theorem mem_dyadicPrefixUnion {r B k : ℕ} :
    k ∈ dyadicPrefixUnion r B ↔
      ∃ s < r, ∃ t < 2 ^ (r - 1 - s), prefixBitActive B s t ∧ k ∈ dyadicLeftBlock s t := by
  simp only [dyadicPrefixUnion_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  exact ⟨fun ⟨s, hs, t, ⟨ht, hact⟩, hk⟩ ↦ ⟨s, hs, t, ht, hact, hk⟩,
    fun ⟨s, hs, t, ht, hact, hk⟩ ↦ ⟨s, hs, t, ⟨ht, hact⟩, hk⟩⟩

/-- At upper bound $B = 0$, the dyadic prefix union is empty for every tree depth $r$. -/
@[simp] theorem dyadicPrefixUnion_zero (r : ℕ) : dyadicPrefixUnion r 0 = ∅ := by
  ext k
  simp [mem_dyadicPrefixUnion]

/-- **Finset Binary Prefix Partition Identity**: whenever $B < 2^r$, `dyadicPrefixUnion r B` equals
`Finset.range B` exactly. -/
theorem dyadicPrefixUnion_eq_range {r B : ℕ} (hB : B < 2 ^ r) :
    dyadicPrefixUnion r B = Finset.range B := by
  ext k
  rw [mem_dyadicPrefixUnion, Finset.mem_range]
  exact ⟨fun ⟨_, _, _, _, hact, hk⟩ ↦ lt_of_mem_dyadicLeftBlock_of_prefixBitActive hk hact,
    exists_prefixBitActive_dyadicLeftBlock hB⟩

/-- **Pointwise Indicator Partition Identity**: for every $B < 2^r$ and every $k \in \mathbb{N}$,
summing the complex indicator of `prefixBitActive B s t ∧ k ∈ dyadicLeftBlock s t` over $s < r$
and $t < 2^{r - 1 - s}$ reproduces the cutoff indicator $\mathbf{1}_{k < B}$ with zero error. -/
theorem sum_prefixBitActive_indicator_eq_ite {r B : ℕ} (hB : B < 2 ^ r) (k : ℕ) :
    (∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
      if prefixBitActive B s t ∧ k ∈ dyadicLeftBlock s t then (1 : ℂ) else 0) =
      if k < B then 1 else 0 := by
  by_cases hk : k < B
  · simp only [hk, ↓reduceIte]
    rcases exists_prefixBitActive_dyadicLeftBlock hB hk with ⟨s₀, hs₀, t₀, ht₀, hact₀, hmem₀⟩
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single t₀]
      · simp [hact₀, hmem₀]
      · intro t _ ht_ne
        have hnot : ¬ (prefixBitActive B s₀ t ∧ k ∈ dyadicLeftBlock s₀ t) := fun ⟨hact, hmem⟩ ↦
          ht_ne (eq_of_prefixBitActive_and_mem_dyadicLeftBlock hact hmem hact₀ hmem₀).2
        simp only [hnot, ↓reduceIte]
      · intro ht₀_mem
        exact absurd (Finset.mem_range.mpr ht₀) ht₀_mem
    · intro s _ hs_ne
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ¬ (prefixBitActive B s t ∧ k ∈ dyadicLeftBlock s t) := fun ⟨hact, hmem⟩ ↦
        hs_ne (eq_of_prefixBitActive_and_mem_dyadicLeftBlock hact hmem hact₀ hmem₀).1
      simp only [hnot, ↓reduceIte]
    · intro hs₀_mem
      exact absurd (Finset.mem_range.mpr hs₀) hs₀_mem
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    have hnot : ¬ (prefixBitActive B s t ∧ k ∈ dyadicLeftBlock s t) := fun ⟨hact, hmem⟩ ↦
      hk (lt_of_mem_dyadicLeftBlock_of_prefixBitActive hmem hact)
    simp only [hnot, ↓reduceIte]

/-- Summing the block cardinalities `card (dyadicLeftBlock s t) = 2 ^ s` over all active $(s, t)$
coordinates recovers $B$ whenever $B < 2^r$. -/
theorem sum_card_active_blocks_eq {r B : ℕ} (hB : B < 2 ^ r) :
    (∑ s ∈ Finset.range r,
      ∑ t ∈ (Finset.range (2 ^ (r - 1 - s))).filter (prefixBitActive B s),
        (dyadicLeftBlock s t).card) = B := by
  symm
  calc
    B = (Finset.range B).card := Finset.card_range B |>.symm
    _ = (dyadicPrefixUnion r B).card := by rw [dyadicPrefixUnion_eq_range hB]
    _ = ∑ s ∈ Finset.range r,
          (((Finset.range (2 ^ (r - 1 - s))).filter (prefixBitActive B s)).biUnion
            (dyadicLeftBlock s)).card := by
          rw [dyadicPrefixUnion_def, Finset.card_biUnion]
          intro s₁ _ s₂ _ hs_ne
          refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
          rcases Finset.mem_biUnion.mp hk₁ with ⟨t₁, ht₁, hmem₁⟩
          rcases Finset.mem_biUnion.mp hk₂ with ⟨t₂, ht₂, hmem₂⟩
          have hact₁ : prefixBitActive B s₁ t₁ := (Finset.mem_filter.mp ht₁).2
          have hact₂ : prefixBitActive B s₂ t₂ := (Finset.mem_filter.mp ht₂).2
          exact hs_ne (eq_of_prefixBitActive_and_mem_dyadicLeftBlock hact₁ hmem₁ hact₂ hmem₂).1
    _ = ∑ s ∈ Finset.range r,
          ∑ t ∈ (Finset.range (2 ^ (r - 1 - s))).filter (prefixBitActive B s),
            (dyadicLeftBlock s t).card := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.card_biUnion]
          intro t₁ _ t₂ _ hne
          exact disjoint_dyadicLeftBlock_of_ne hne

/-! ### Section 2: Logarithmic Tree Depth and Exact Hyperbolic Bilinear Decoupling -/

/-- Canonical binary-tree depth $r(K) := \lfloor \log_2(K + 1) \rfloor + 1$ strictly dominating the
shifted upper bound $K + 1 < 2^{r(K)}$. -/
def dyadicDepth (K : ℕ) : ℕ := Nat.log 2 (K + 1) + 1

/-- Definitional unfolding of `dyadicDepth`. -/
theorem dyadicDepth_def (K : ℕ) : dyadicDepth K = Nat.log 2 (K + 1) + 1 := rfl

/-- The dyadic tree depth `dyadicDepth K` is always positive. -/
theorem dyadicDepth_pos (K : ℕ) : 0 < dyadicDepth K := Nat.succ_pos _

/-- At $K = 0$, the canonical dyadic tree depth is $1$. -/
@[simp] theorem dyadicDepth_zero : dyadicDepth 0 = 1 := by simp [dyadicDepth_def]

/-- Strict power-of-two upper bound $K + 1 < 2^{\mathrm{dyadicDepth}(K)}$. -/
theorem succ_lt_two_pow_dyadicDepth (K : ℕ) : K + 1 < 2 ^ dyadicDepth K := by
  rw [dyadicDepth_def]
  exact Nat.lt_pow_succ_log_self (by norm_num) (K + 1)

/-- Sharp lower bound $2^{\mathrm{dyadicDepth}(K) - 1} \le K + 1$, witnessing that `dyadicDepth K`
grows logarithmically in $K + 1$. -/
theorem two_pow_pred_dyadicDepth_le (K : ℕ) : 2 ^ (dyadicDepth K - 1) ≤ K + 1 := by
  rw [dyadicDepth_def, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero K)

/-- For every $K, N, m, r \in \mathbb{N}$ with $K + 1 < 2^r$, the local hyperbolic cutoff
$B(m) := \min(K, \lfloor N / m \rfloor) + 1$ satisfies $B(m) < 2^r$. -/
theorem cutoff_lt_two_pow {K N m r : ℕ} (hr : K + 1 < 2 ^ r) : min K (N / m) + 1 < 2 ^ r :=
  (Nat.add_le_add_right (min_le_left K (N / m)) 1).trans_lt hr

/-- At the canonical depth `dyadicDepth K`, the local cutoff $\min(K, \lfloor N / m \rfloor) + 1$
always satisfies $\min(K, \lfloor N / m \rfloor) + 1 < 2^{\mathrm{dyadicDepth}(K)}$. -/
theorem cutoff_lt_two_pow_dyadicDepth (K N m : ℕ) : min K (N / m) + 1 < 2 ^ dyadicDepth K :=
  cutoff_lt_two_pow (succ_lt_two_pow_dyadicDepth K)

/-- Hyperbolic bilinear sum $\sum_{m \in I} \sum_{k \in J,\, m k \le N} f(m) g(k)$ over arbitrary
finite support sets $I, J \subseteq \mathbb{N}$. -/
def hyperbolicBilinearSum (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) : ℂ :=
  ∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k

/-- Definitional unfolding of `hyperbolicBilinearSum`. -/
theorem hyperbolicBilinearSum_def (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum f g I J N =
      ∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k := rfl

@[simp] theorem hyperbolicBilinearSum_zero_left (g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum 0 g I J N = 0 := by simp [hyperbolicBilinearSum_def]

@[simp] theorem hyperbolicBilinearSum_zero_right (f : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum f 0 I J N = 0 := by simp [hyperbolicBilinearSum_def]

@[simp] theorem hyperbolicBilinearSum_empty_left (f g : ℕ → ℂ) (J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum f g ∅ J N = 0 := by simp [hyperbolicBilinearSum_def]

@[simp] theorem hyperbolicBilinearSum_empty_right (f g : ℕ → ℂ) (I : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum f g I ∅ N = 0 := by simp [hyperbolicBilinearSum_def]

/-- Additivity of `hyperbolicBilinearSum` in the left sequence $f$. -/
theorem hyperbolicBilinearSum_add_left (f₁ f₂ g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum (f₁ + f₂) g I J N =
      hyperbolicBilinearSum f₁ g I J N + hyperbolicBilinearSum f₂ g I J N := by
  simp only [hyperbolicBilinearSum_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `hyperbolicBilinearSum` in the right sequence $g$. -/
theorem hyperbolicBilinearSum_add_right (f g₁ g₂ : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum f (g₁ + g₂) I J N =
      hyperbolicBilinearSum f g₁ I J N + hyperbolicBilinearSum f g₂ I J N := by
  simp only [hyperbolicBilinearSum_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `hyperbolicBilinearSum`. -/
theorem hyperbolicBilinearSum_const_mul_left (c : ℂ) (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum (fun m ↦ c * f m) g I J N =
      c * hyperbolicBilinearSum f g I J N := by
  simp only [hyperbolicBilinearSum_def, mul_assoc, ← Finset.mul_sum]

/-- Symmetry of `hyperbolicBilinearSum` under exchanging $(f, I)$ and $(g, J)$. -/
theorem hyperbolicBilinearSum_comm (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicBilinearSum f g I J N = hyperbolicBilinearSum g f J I N := by
  simp_rw [hyperbolicBilinearSum_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hmul : (m * k ≤ N) ↔ (k * m ≤ N) := by rw [mul_comm]
  by_cases h : m * k ≤ N
  · have h' : k * m ≤ N := hmul.mp h
    simp only [h', ↓reduceIte, mul_comm]
  · have h' : ¬ k * m ≤ N := mt hmul.mpr h
    simp only [h, h', ↓reduceIte]

/-- Character-twisted hyperbolic bilinear sum
$\sum_{m \in I} \sum_{k \in J,\, m k \le N} (f(m) \chi(m)) (g(k) \chi(k))$. -/
def hyperbolicTwistedSum (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) (χ : ℕ → ℂ) : ℂ :=
  ∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), (f m * χ m) * (g k * χ k)

/-- Definitional unfolding of `hyperbolicTwistedSum`. -/
theorem hyperbolicTwistedSum_def (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) (χ : ℕ → ℂ) :
    hyperbolicTwistedSum f g I J N χ =
      ∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), (f m * χ m) * (g k * χ k) := rfl

/-- Reduction of `hyperbolicTwistedSum` to `hyperbolicBilinearSum` with twisted weights
$m \mapsto f(m) \chi(m)$ and $k \mapsto g(k) \chi(k)$. -/
theorem hyperbolicTwistedSum_eq_hyperbolicBilinearSum
    (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) (χ : ℕ → ℂ) :
    hyperbolicTwistedSum f g I J N χ =
      hyperbolicBilinearSum (fun m ↦ f m * χ m) (fun k ↦ g k * χ k) I J N := rfl

/-- At the trivial twist $\chi \equiv 1$, `hyperbolicTwistedSum` reduces to
`hyperbolicBilinearSum`. -/
@[simp]
theorem hyperbolicTwistedSum_const_one (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) :
    hyperbolicTwistedSum f g I J N (fun _ ↦ 1) = hyperbolicBilinearSum f g I J N := by
  simp [hyperbolicTwistedSum_def, hyperbolicBilinearSum_def]

/-- Whenever $\chi$ is multiplicative on $I \times J$ ($\chi(m k) = \chi(m) \chi(k)$),
`hyperbolicTwistedSum` equals the product-twisted hyperbolic sum
$\sum_{m \in I} \sum_{k \in J,\, m k \le N} f(m) g(k) \chi(m k)$. -/
theorem hyperbolicTwistedSum_eq_mul_twist (f g : ℕ → ℂ) (I J : Finset ℕ) (N : ℕ) (χ : ℕ → ℂ)
    (hmul : ∀ m ∈ I, ∀ k ∈ J, χ (m * k) = χ m * χ k) :
    hyperbolicTwistedSum f g I J N χ =
      ∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * χ (m * k) := by
  rw [hyperbolicTwistedSum_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hmul m hm k (Finset.mem_filter.mp hk).1]
  ring

/-- Left-fiber coefficient projection at scale $s$ and prefix quotient $t$, selecting $m \in I$
whose hyperbolic cutoff $B(m) = \min(K, \lfloor N / m \rfloor) + 1$ has active bit
`prefixBitActive (min K (N / m) + 1) s t`. -/
def leftFiberCoeff (f : ℕ → ℂ) (I : Finset ℕ) (K N s t m : ℕ) : ℂ :=
  if m ∈ I ∧ prefixBitActive (min K (N / m) + 1) s t then f m else 0

/-- Definitional unfolding of `leftFiberCoeff`. -/
theorem leftFiberCoeff_def (f : ℕ → ℂ) (I : Finset ℕ) (K N s t m : ℕ) :
    leftFiberCoeff f I K N s t m =
      if m ∈ I ∧ prefixBitActive (min K (N / m) + 1) s t then f m else 0 := rfl

@[simp] theorem leftFiberCoeff_zero (I : Finset ℕ) (K N s t m : ℕ) :
    leftFiberCoeff 0 I K N s t m = 0 := by simp [leftFiberCoeff_def]

/-- Outside $I$, `leftFiberCoeff` vanishes identically. -/
theorem leftFiberCoeff_of_not_mem (f : ℕ → ℂ) {I : Finset ℕ} (K N s t : ℕ) {m : ℕ}
    (hm : m ∉ I) : leftFiberCoeff f I K N s t m = 0 := by simp [leftFiberCoeff_def, hm]

/-- Pointwise multiplication commutes with `leftFiberCoeff`. -/
theorem leftFiberCoeff_mul_right (f u : ℕ → ℂ) (I : Finset ℕ) (K N s t m : ℕ) :
    leftFiberCoeff (fun n ↦ f n * u n) I K N s t m = leftFiberCoeff f I K N s t m * u m := by
  simp only [leftFiberCoeff_def]
  split_ifs
  · rfl
  · rw [zero_mul]

/-- Right-block coefficient projection at scale $s$ and prefix quotient $t$, selecting $k \in J$
lying in `dyadicLeftBlock s t`. -/
def rightBlockCoeff (g : ℕ → ℂ) (J : Finset ℕ) (s t k : ℕ) : ℂ :=
  if k ∈ J ∧ k ∈ dyadicLeftBlock s t then g k else 0

/-- Definitional unfolding of `rightBlockCoeff`. -/
theorem rightBlockCoeff_def (g : ℕ → ℂ) (J : Finset ℕ) (s t k : ℕ) :
    rightBlockCoeff g J s t k = if k ∈ J ∧ k ∈ dyadicLeftBlock s t then g k else 0 := rfl

@[simp] theorem rightBlockCoeff_zero (J : Finset ℕ) (s t k : ℕ) :
    rightBlockCoeff 0 J s t k = 0 := by simp [rightBlockCoeff_def]

/-- Outside $J$, `rightBlockCoeff` vanishes identically. -/
theorem rightBlockCoeff_of_not_mem (g : ℕ → ℂ) {J : Finset ℕ} (s t : ℕ) {k : ℕ}
    (hk : k ∉ J) : rightBlockCoeff g J s t k = 0 := by simp [rightBlockCoeff_def, hk]

/-- Pointwise multiplication commutes with `rightBlockCoeff`. -/
theorem rightBlockCoeff_mul_right (g v : ℕ → ℂ) (J : Finset ℕ) (s t k : ℕ) :
    rightBlockCoeff (fun n ↦ g n * v n) J s t k = rightBlockCoeff g J s t k * v k := by
  simp only [rightBlockCoeff_def]
  split_ifs
  · rfl
  · rw [zero_mul]

private lemma mul_le_iff_lt_cutoff {K N m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ K) :
    m * k ≤ N ↔ k < min K (N / m) + 1 := by
  have hm_pos : 0 < m := by omega
  have hdiv : k ≤ N / m ↔ m * k ≤ N := by
    rw [Nat.le_div_iff_mul_le hm_pos, mul_comm]
  rw [Nat.lt_succ_iff, le_min_iff, ← hdiv]
  exact ⟨fun h ↦ ⟨hk, h⟩, fun h ↦ h.2⟩

/-- **Exact Algebraic Hyperbolic-to-Rectangular Identity**: for every $I, J \subseteq \mathbb{N}$
with $\forall m \in I,\, 1 \le m$, $\forall k \in J,\, k \le K$, and tree depth $r$ satisfying
$K + 1 < 2^r$, the hyperbolic bilinear sum equals the sum over $s < r$ and $t < 2^{r - 1 - s}$ of
factored rectangular products of `leftFiberCoeff` and `rightBlockCoeff` with zero error term. -/
theorem hyperbolicBilinearSum_eq_rect_sum (f g : ℕ → ℂ) (I J : Finset ℕ) (K N r : ℕ)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : ∀ k ∈ J, k ≤ K) (hr : K + 1 < 2 ^ r) :
    hyperbolicBilinearSum f g I J N =
      ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
        (∑ m ∈ I, leftFiberCoeff f I K N s t m) *
          (∑ k ∈ J, rightBlockCoeff g J s t k) := by
  symm
  calc
    (∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
        (∑ m ∈ I, leftFiberCoeff f I K N s t m) *
          (∑ k ∈ J, rightBlockCoeff g J s t k))
        = ∑ s ∈ Finset.range r, ∑ m ∈ I, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
            ∑ k ∈ J, leftFiberCoeff f I K N s t m * rightBlockCoeff g J s t k := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hstep :
              (∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
                (∑ m ∈ I, leftFiberCoeff f I K N s t m) *
                  (∑ k ∈ J, rightBlockCoeff g J s t k)) =
                ∑ t ∈ Finset.range (2 ^ (r - 1 - s)), ∑ m ∈ I, ∑ k ∈ J,
                  leftFiberCoeff f I K N s t m * rightBlockCoeff g J s t k :=
            Finset.sum_congr rfl fun t _ ↦ Finset.sum_mul_sum _ _ _ _
          rw [hstep, Finset.sum_comm]
    _ = ∑ m ∈ I, ∑ s ∈ Finset.range r, ∑ k ∈ J, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
          leftFiberCoeff f I K N s t m * rightBlockCoeff g J s t k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    _ = ∑ m ∈ I, ∑ k ∈ J, ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
          leftFiberCoeff f I K N s t m * rightBlockCoeff g J s t k :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ m ∈ I, ∑ k ∈ J, if m * k ≤ N then f m * g k else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hcell : ∀ s t,
              leftFiberCoeff f I K N s t m * rightBlockCoeff g J s t k =
                (f m * g k) *
                  (if prefixBitActive (min K (N / m) + 1) s t ∧ k ∈ dyadicLeftBlock s t
                    then (1 : ℂ) else 0) := by
            intro s t
            simp only [leftFiberCoeff_def, rightBlockCoeff_def, hm, hk, true_and]
            by_cases ha : prefixBitActive (min K (N / m) + 1) s t
            · by_cases hb : k ∈ dyadicLeftBlock s t
              · simp [ha, hb]
              · simp [ha, hb]
            · simp [ha]
          simp_rw [hcell, ← Finset.mul_sum]
          rw [sum_prefixBitActive_indicator_eq_ite (cutoff_lt_two_pow hr) k]
          have hiff := mul_le_iff_lt_cutoff (K := K) (N := N) (hI m hm) (hJ k hk)
          by_cases hmk : m * k ≤ N
          · have hlt : k < min K (N / m) + 1 := hiff.mp hmk
            simp only [hmk, hlt, ↓reduceIte, mul_one]
          · have hlt : ¬ k < min K (N / m) + 1 := mt hiff.mpr hmk
            simp only [hmk, hlt, ↓reduceIte, mul_zero]
    _ = hyperbolicBilinearSum f g I J N := by
          rw [hyperbolicBilinearSum_def]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_filter _ _).symm

/-- Canonical specialization of `hyperbolicBilinearSum_eq_rect_sum` at tree depth
$r = \mathrm{dyadicDepth}(K) = \lfloor \log_2(K + 1) \rfloor + 1$ for $J \subseteq [1, K]$. -/
theorem hyperbolicBilinearSum_eq_dyadicDepth_rect_sum
    (f g : ℕ → ℂ) (I J : Finset ℕ) (K N : ℕ)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : J ⊆ Finset.Icc 1 K) :
    hyperbolicBilinearSum f g I J N =
      ∑ s ∈ Finset.range (dyadicDepth K),
        ∑ t ∈ Finset.range (2 ^ (dyadicDepth K - 1 - s)),
          (∑ m ∈ I, leftFiberCoeff f I K N s t m) *
            (∑ k ∈ J, rightBlockCoeff g J s t k) :=
  hyperbolicBilinearSum_eq_rect_sum f g I J K N (dyadicDepth K) hI
    (fun _ hk ↦ (Finset.mem_Icc.mp (hJ hk)).2) (succ_lt_two_pow_dyadicDepth K)

/-- Exact rectangular decoupling of `hyperbolicTwistedSum` into character-twisted left-fiber and
right-block sums. -/
theorem hyperbolicTwistedSum_eq_rect_sum
    (f g : ℕ → ℂ) (I J : Finset ℕ) (K N r : ℕ) (χ : ℕ → ℂ)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : ∀ k ∈ J, k ≤ K) (hr : K + 1 < 2 ^ r) :
    hyperbolicTwistedSum f g I J N χ =
      ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
        (∑ m ∈ I, leftFiberCoeff f I K N s t m * χ m) *
          (∑ k ∈ J, rightBlockCoeff g J s t k * χ k) := by
  rw [hyperbolicTwistedSum_eq_hyperbolicBilinearSum]
  rw [hyperbolicBilinearSum_eq_rect_sum _ _ I J K N r hI hJ hr]
  simp_rw [leftFiberCoeff_mul_right, rightBlockCoeff_mul_right]

/-! ### Section 3: Disjoint-Fiber $L^2$ Energy Conservation -/

/-- At any fixed scale $s$, the active left-fiber subsets
$\{m \in I : \mathrm{prefixBitActive}(\min(K, \lfloor N / m \rfloor) + 1, s, t)\}$ are pairwise
disjoint as the prefix quotient $t \in \mathbb{N}$ varies. -/
theorem pairwiseDisjoint_leftFiber_filter (I : Finset ℕ) (K N s : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint
      (fun t ↦ I.filter fun m ↦ prefixBitActive (min K (N / m) + 1) s t) := by
  intro t₁ _ t₂ _ hne
  refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
  exact prefixBitActive_unique_quotient
    (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2

/-- At any fixed scale $s$, the active right-block intersections
$\{k \in J : k \in \mathrm{dyadicLeftBlock}(s, t)\}$ are pairwise disjoint as $t \in \mathbb{N}$
varies. -/
theorem pairwiseDisjoint_rightBlock_filter (J : Finset ℕ) (s : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint
      (fun t ↦ J.filter fun k ↦ k ∈ dyadicLeftBlock s t) := by
  intro t₁ _ t₂ _ hne
  refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
  exact eq_of_mem_dyadicLeftBlock
    (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2

/-- **Left-Fiber $L^2$ Energy Conservation (General Quotient Set)**: for any finite quotient set
$T \subseteq \mathbb{N}$ and fixed scale $s$, the sum over $t \in T$ of the squared $\ell^2(I)$
norms of `leftFiberCoeff f I K N s t` does not exceed $\sum_{m \in I} \|f(m)\|^2$. -/
theorem sum_norm_sq_leftFiberCoeff_le_over
    (f : ℕ → ℂ) (I T : Finset ℕ) (K N s : ℕ) :
    (∑ t ∈ T, ∑ m ∈ I, ‖leftFiberCoeff f I K N s t m‖ ^ 2) ≤
      ∑ m ∈ I, ‖f m‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  let q₀ : ℕ := (min K (N / m) + 1) / 2 ^ (s + 1)
  have hpoint : ∀ t ∈ T,
      ‖leftFiberCoeff f I K N s t m‖ ^ 2 ≤ if q₀ = t then ‖f m‖ ^ 2 else (0 : ℝ) := by
    intro t _
    simp only [leftFiberCoeff_def, hm, true_and]
    by_cases hact : prefixBitActive (min K (N / m) + 1) s t
    · have hq : q₀ = t := hact.1
      simp [hact, hq]
    · by_cases hq : q₀ = t
      · simp only [hact, hq, ↓reduceIte, norm_zero]
        norm_num
      · simp [hact, hq]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_ite_eq T q₀ (fun _ ↦ ‖f m‖ ^ 2)]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg ‖f m‖

/-- **Left-Fiber $L^2$ Energy Conservation at Scale $s$**: summing the squared $\ell^2(I)$ norms of
`leftFiberCoeff f I K N s t` over $t \in \mathrm{range}(2^{r - 1 - s})$ never exceeds
$\sum_{m \in I} \|f(m)\|^2$. -/
theorem sum_norm_sq_leftFiberCoeff_le (f : ℕ → ℂ) (I : Finset ℕ) (K N r s : ℕ) :
    (∑ t ∈ Finset.range (2 ^ (r - 1 - s)), ∑ m ∈ I, ‖leftFiberCoeff f I K N s t m‖ ^ 2) ≤
      ∑ m ∈ I, ‖f m‖ ^ 2 :=
  sum_norm_sq_leftFiberCoeff_le_over f I (Finset.range (2 ^ (r - 1 - s))) K N s

/-- **Right-Block $L^2$ Energy Conservation (General Quotient Set)**: for any finite quotient set
$T \subseteq \mathbb{N}$ and fixed scale $s$, the sum over $t \in T$ of the squared $\ell^2(J)$
norms of `rightBlockCoeff g J s t` does not exceed $\sum_{k \in J} \|g(k)\|^2$. -/
theorem sum_norm_sq_rightBlockCoeff_le_over
    (g : ℕ → ℂ) (J T : Finset ℕ) (s : ℕ) :
    (∑ t ∈ T, ∑ k ∈ J, ‖rightBlockCoeff g J s t k‖ ^ 2) ≤
      ∑ k ∈ J, ‖g k‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  let q₀ : ℕ := k / 2 ^ (s + 1)
  have hpoint : ∀ t ∈ T,
      ‖rightBlockCoeff g J s t k‖ ^ 2 ≤ if q₀ = t then ‖g k‖ ^ 2 else (0 : ℝ) := by
    intro t _
    simp only [rightBlockCoeff_def, hk, true_and]
    by_cases hblk : k ∈ dyadicLeftBlock s t
    · have hq : q₀ = t := (mem_dyadicLeftBlock_iff_div_and_bit.mp hblk).1
      simp [hblk, hq]
    · by_cases hq : q₀ = t
      · simp only [hblk, hq, ↓reduceIte, norm_zero]
        norm_num
      · simp [hblk, hq]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_ite_eq T q₀ (fun _ ↦ ‖g k‖ ^ 2)]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg ‖g k‖

/-- **Right-Block $L^2$ Energy Conservation at Scale $s$**: summing the squared $\ell^2(J)$ norms
of `rightBlockCoeff g J s t` over $t \in \mathrm{range}(2^{r - 1 - s})$ never exceeds
$\sum_{k \in J} \|g(k)\|^2$. -/
theorem sum_norm_sq_rightBlockCoeff_le (g : ℕ → ℂ) (J : Finset ℕ) (r s : ℕ) :
    (∑ t ∈ Finset.range (2 ^ (r - 1 - s)), ∑ k ∈ J, ‖rightBlockCoeff g J s t k‖ ^ 2) ≤
      ∑ k ∈ J, ‖g k‖ ^ 2 :=
  sum_norm_sq_rightBlockCoeff_le_over g J (Finset.range (2 ^ (r - 1 - s))) s

/-- Total multi-scale left-fiber $L^2$ energy summed across all $s < r$ is bounded by
$r \sum_{m \in I} \|f(m)\|^2$. -/
theorem sum_range_norm_sq_leftFiberCoeff_le
    (f : ℕ → ℂ) (I : Finset ℕ) (K N r : ℕ) :
    (∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
      ∑ m ∈ I, ‖leftFiberCoeff f I K N s t m‖ ^ 2) ≤
      (r : ℝ) * ∑ m ∈ I, ‖f m‖ ^ 2 := by
  calc
    (∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
        ∑ m ∈ I, ‖leftFiberCoeff f I K N s t m‖ ^ 2)
        ≤ ∑ _s ∈ Finset.range r, ∑ m ∈ I, ‖f m‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ sum_norm_sq_leftFiberCoeff_le f I K N r s
    _ = (r : ℝ) * ∑ m ∈ I, ‖f m‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Section 4: Master Hyperbolic Large-Sieve Transfer Theorem -/

private lemma finset_sum_mul_le_sqrt_mul_sqrt {α : Type*} (S : Finset α) (a b : α → ℝ) :
    (∑ x ∈ S, a x * b x) ≤
      Real.sqrt (∑ x ∈ S, a x ^ 2) * Real.sqrt (∑ x ∈ S, b x ^ 2) := by
  have hcs : (∑ x ∈ S, a x * b x) ^ 2 ≤ (∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S a b
  calc
    (∑ x ∈ S, a x * b x)
        ≤ |∑ x ∈ S, a x * b x| := le_abs_self _
    _ = Real.sqrt ((∑ x ∈ S, a x * b x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ x ∈ S, a x ^ 2) * Real.sqrt (∑ x ∈ S, b x ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

/-- **Single-Scale Bilinear Large-Sieve Bound**: at a fixed tree depth level $s$ and quotient set
$T$, Cauchy–Schwarz over $i \in \Omega$ followed by Cauchy–Schwarz over $t \in T$ combines
rectangular Large Sieve inequalities on $I$ and $J$ with disjoint-fiber $L^2$ energy conservation
with zero $T$-cardinality loss. -/
theorem singleScale_bilinear_largeSieve_le {ι : Type*} (Ω : Finset ι) (w : ι → ℝ)
    (f g : ℕ → ℂ) (u v : ι → ℕ → ℂ) (I J T : Finset ℕ) (K N s : ℕ) (A_I A_J : ℝ)
    (hw : ∀ i ∈ Ω, 0 ≤ w i) (hAI : 0 ≤ A_I) (hAJ : 0 ≤ A_J)
    (hLS_I : ∀ c : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ m ∈ I, c m * u i m‖ ^ 2 ≤ A_I * ∑ m ∈ I, ‖c m‖ ^ 2)
    (hLS_J : ∀ d : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ k ∈ J, d k * v i k‖ ^ 2 ≤ A_J * ∑ k ∈ J, ‖d k‖ ^ 2) :
    (∑ i ∈ Ω, w i *
      ∑ t ∈ T, ‖∑ m ∈ I, leftFiberCoeff f I K N s t m * u i m‖ *
        ‖∑ k ∈ J, rightBlockCoeff g J s t k * v i k‖) ≤
      Real.sqrt A_I * Real.sqrt A_J *
        Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) := by
  let U : ℕ → ι → ℝ := fun t i ↦ ‖∑ m ∈ I, leftFiberCoeff f I K N s t m * u i m‖
  let V : ℕ → ι → ℝ := fun t i ↦ ‖∑ k ∈ J, rightBlockCoeff g J s t k * v i k‖
  let EU : ℕ → ℝ := fun t ↦ ∑ i ∈ Ω, w i * U t i ^ 2
  let EV : ℕ → ℝ := fun t ↦ ∑ i ∈ Ω, w i * V t i ^ 2
  have hEU_nonneg : ∀ t, 0 ≤ EU t := fun t ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hEV_nonneg : ∀ t, 0 ≤ EV t := fun t ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hswap :
      (∑ i ∈ Ω, w i * ∑ t ∈ T, U t i * V t i) =
        ∑ t ∈ T, ∑ i ∈ Ω, (Real.sqrt (w i) * U t i) * (Real.sqrt (w i) * V t i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    linear_combination -hsq * (U t i * V t i)
  have hinner : ∀ t ∈ T,
      (∑ i ∈ Ω, (Real.sqrt (w i) * U t i) * (Real.sqrt (w i) * V t i)) ≤
        Real.sqrt (EU t) * Real.sqrt (EV t) := by
    intro t _
    refine (finset_sum_mul_le_sqrt_mul_sqrt Ω
      (fun i ↦ Real.sqrt (w i) * U t i) (fun i ↦ Real.sqrt (w i) * V t i)).trans_eq ?_
    have hsqU : (∑ i ∈ Ω, (Real.sqrt (w i) * U t i) ^ 2) = EU t :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have hsqV : (∑ i ∈ Ω, (Real.sqrt (w i) * V t i) ^ 2) = EV t :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [hsqU, hsqV]
  have hsumU : (∑ t ∈ T, EU t) ≤ A_I * ∑ m ∈ I, ‖f m‖ ^ 2 := by
    calc
      (∑ t ∈ T, EU t)
          ≤ ∑ t ∈ T, A_I * ∑ m ∈ I, ‖leftFiberCoeff f I K N s t m‖ ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ hLS_I (leftFiberCoeff f I K N s t)
      _ = A_I * ∑ t ∈ T, ∑ m ∈ I, ‖leftFiberCoeff f I K N s t m‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ A_I * ∑ m ∈ I, ‖f m‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_leftFiberCoeff_le_over f I T K N s) hAI
  have hsumV : (∑ t ∈ T, EV t) ≤ A_J * ∑ k ∈ J, ‖g k‖ ^ 2 := by
    calc
      (∑ t ∈ T, EV t)
          ≤ ∑ t ∈ T, A_J * ∑ k ∈ J, ‖rightBlockCoeff g J s t k‖ ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ hLS_J (rightBlockCoeff g J s t)
      _ = A_J * ∑ t ∈ T, ∑ k ∈ J, ‖rightBlockCoeff g J s t k‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ A_J * ∑ k ∈ J, ‖g k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_rightBlockCoeff_le_over g J T s) hAJ
  calc
    (∑ i ∈ Ω, w i * ∑ t ∈ T, U t i * V t i)
        = ∑ t ∈ T, ∑ i ∈ Ω, (Real.sqrt (w i) * U t i) * (Real.sqrt (w i) * V t i) := hswap
    _ ≤ ∑ t ∈ T, Real.sqrt (EU t) * Real.sqrt (EV t) := Finset.sum_le_sum hinner
    _ ≤ Real.sqrt (∑ t ∈ T, Real.sqrt (EU t) ^ 2) *
          Real.sqrt (∑ t ∈ T, Real.sqrt (EV t) ^ 2) :=
          finset_sum_mul_le_sqrt_mul_sqrt T (fun t ↦ Real.sqrt (EU t)) (fun t ↦ Real.sqrt (EV t))
    _ = Real.sqrt (∑ t ∈ T, EU t) * Real.sqrt (∑ t ∈ T, EV t) := by
          have h₁ : (∑ t ∈ T, Real.sqrt (EU t) ^ 2) = ∑ t ∈ T, EU t :=
            Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hEU_nonneg t)
          have h₂ : (∑ t ∈ T, Real.sqrt (EV t) ^ 2) = ∑ t ∈ T, EV t :=
            Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (hEV_nonneg t)
          rw [h₁, h₂]
    _ ≤ Real.sqrt (A_I * ∑ m ∈ I, ‖f m‖ ^ 2) *
          Real.sqrt (A_J * ∑ k ∈ J, ‖g k‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hsumU) (Real.sqrt_le_sqrt hsumV)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt A_I * Real.sqrt A_J *
          Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) := by
          rw [Real.sqrt_mul hAI, Real.sqrt_mul hAJ]
          ring

/-- **Master Hyperbolic Large-Sieve Transfer Theorem**: if a weighted family $(\Omega, w)$ of
kernels $(u_i, v_i)_{i \in \Omega}$ satisfies rectangular Large Sieve bounds with constants
$A_I \ge 0$ on $I$ ($\forall m \in I,\, 1 \le m$) and $A_J \ge 0$ on $J$ ($\forall k \in J,\,
k \le K$), then for every tree depth $r$ with $K + 1 < 2^r$, the $w$-weighted hyperbolic bilinear
dispersion sum is bounded by $r \sqrt{A_I} \sqrt{A_J} \|f\|_{\ell^2(I)} \|g\|_{\ell^2(J)}$ with
zero truncation error. -/
theorem hyperbolic_largeSieve_transfer {ι : Type*} (Ω : Finset ι) (w : ι → ℝ)
    (f g : ℕ → ℂ) (u v : ι → ℕ → ℂ) (I J : Finset ℕ) (K N r : ℕ) (A_I A_J : ℝ)
    (hw : ∀ i ∈ Ω, 0 ≤ w i) (hAI : 0 ≤ A_I) (hAJ : 0 ≤ A_J)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : ∀ k ∈ J, k ≤ K) (hr : K + 1 < 2 ^ r)
    (hLS_I : ∀ c : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ m ∈ I, c m * u i m‖ ^ 2 ≤ A_I * ∑ m ∈ I, ‖c m‖ ^ 2)
    (hLS_J : ∀ d : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ k ∈ J, d k * v i k‖ ^ 2 ≤ A_J * ∑ k ∈ J, ‖d k‖ ^ 2) :
    (∑ i ∈ Ω, w i *
      ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N),
        f m * g k * u i m * v i k‖) ≤
      (r : ℝ) * Real.sqrt A_I * Real.sqrt A_J *
        Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) := by
  have hpt : ∀ i ∈ Ω,
      w i * ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * u i m * v i k‖ ≤
        ∑ s ∈ Finset.range r, w i *
          ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
            ‖∑ m ∈ I, leftFiberCoeff f I K N s t m * u i m‖ *
              ‖∑ k ∈ J, rightBlockCoeff g J s t k * v i k‖ := by
    intro i hi
    have hrew :
        (∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * u i m * v i k) =
          hyperbolicBilinearSum (fun m ↦ f m * u i m) (fun k ↦ g k * v i k) I J N := by
      rw [hyperbolicBilinearSum_def]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, hyperbolicBilinearSum_eq_rect_sum _ _ I J K N r hI hJ hr]
    simp_rw [leftFiberCoeff_mul_right, rightBlockCoeff_mul_right]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_mul]
  calc
    (∑ i ∈ Ω, w i *
        ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * u i m * v i k‖)
        ≤ ∑ i ∈ Ω, ∑ s ∈ Finset.range r, w i *
            ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
              ‖∑ m ∈ I, leftFiberCoeff f I K N s t m * u i m‖ *
                ‖∑ k ∈ J, rightBlockCoeff g J s t k * v i k‖ :=
          Finset.sum_le_sum hpt
    _ = ∑ s ∈ Finset.range r, ∑ i ∈ Ω, w i *
          ∑ t ∈ Finset.range (2 ^ (r - 1 - s)),
            ‖∑ m ∈ I, leftFiberCoeff f I K N s t m * u i m‖ *
              ‖∑ k ∈ J, rightBlockCoeff g J s t k * v i k‖ := Finset.sum_comm
    _ ≤ ∑ _s ∈ Finset.range r,
          Real.sqrt A_I * Real.sqrt A_J *
            Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) :=
          Finset.sum_le_sum fun s _ ↦
            singleScale_bilinear_largeSieve_le Ω w f g u v I J
              (Finset.range (2 ^ (r - 1 - s))) K N s A_I A_J hw hAI hAJ hLS_I hLS_J
    _ = (r : ℝ) * Real.sqrt A_I * Real.sqrt A_J *
          Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- Canonical logarithmic-depth specialization of `hyperbolic_largeSieve_transfer` at
$r = \mathrm{dyadicDepth}(K) = \lfloor \log_2(K + 1) \rfloor + 1$ for $I \subseteq [1, M]$ and
$J \subseteq [1, K]$. -/
theorem hyperbolic_largeSieve_transfer_dyadicDepth {ι : Type*} (Ω : Finset ι) (w : ι → ℝ)
    (f g : ℕ → ℂ) (u v : ι → ℕ → ℂ) (I J : Finset ℕ) (M K N : ℕ) (A_I A_J : ℝ)
    (hw : ∀ i ∈ Ω, 0 ≤ w i) (hAI : 0 ≤ A_I) (hAJ : 0 ≤ A_J)
    (hI : I ⊆ Finset.Icc 1 M) (hJ : J ⊆ Finset.Icc 1 K)
    (hLS_I : ∀ c : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ m ∈ I, c m * u i m‖ ^ 2 ≤ A_I * ∑ m ∈ I, ‖c m‖ ^ 2)
    (hLS_J : ∀ d : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ k ∈ J, d k * v i k‖ ^ 2 ≤ A_J * ∑ k ∈ J, ‖d k‖ ^ 2) :
    (∑ i ∈ Ω, w i *
      ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N),
        f m * g k * u i m * v i k‖) ≤
      (dyadicDepth K : ℝ) * Real.sqrt A_I * Real.sqrt A_J *
        Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) :=
  hyperbolic_largeSieve_transfer Ω w f g u v I J K N (dyadicDepth K) A_I A_J hw hAI hAJ
    (fun _ hm ↦ (Finset.mem_Icc.mp (hI hm)).1)
    (fun _ hk ↦ (Finset.mem_Icc.mp (hJ hk)).2)
    (succ_lt_two_pow_dyadicDepth K) hLS_I hLS_J

/-- **Multiplicative Family Hyperbolic Large-Sieve Transfer**: for any family of sequences
$\omega_i : \mathbb{N} \to \mathbb{C}$ multiplicative on $I \times J$
($\omega_i(m k) = \omega_i(m) \omega_i(k)$, e.g. Dirichlet characters), rectangular Large Sieve
bounds on $I$ and $J$ transfer directly to the product-twisted hyperbolic sum
$\sum_{m \in I} \sum_{k \in J,\, m k \le N} f(m) g(k) \omega_i(m k)$. -/
theorem hyperbolic_multiplicative_largeSieve_transfer {ι : Type*} (Ω : Finset ι) (w : ι → ℝ)
    (f g : ℕ → ℂ) (ω : ι → ℕ → ℂ) (I J : Finset ℕ) (K N r : ℕ) (A_I A_J : ℝ)
    (hw : ∀ i ∈ Ω, 0 ≤ w i) (hAI : 0 ≤ A_I) (hAJ : 0 ≤ A_J)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : ∀ k ∈ J, k ≤ K) (hr : K + 1 < 2 ^ r)
    (hmul : ∀ i ∈ Ω, ∀ m ∈ I, ∀ k ∈ J, ω i (m * k) = ω i m * ω i k)
    (hLS_I : ∀ c : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ m ∈ I, c m * ω i m‖ ^ 2 ≤ A_I * ∑ m ∈ I, ‖c m‖ ^ 2)
    (hLS_J : ∀ d : ℕ → ℂ,
      ∑ i ∈ Ω, w i * ‖∑ k ∈ J, d k * ω i k‖ ^ 2 ≤ A_J * ∑ k ∈ J, ‖d k‖ ^ 2) :
    (∑ i ∈ Ω, w i *
      ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * ω i (m * k)‖) ≤
      (r : ℝ) * Real.sqrt A_I * Real.sqrt A_J *
        Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) := by
  have heq :
      (∑ i ∈ Ω, w i *
        ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * ω i (m * k)‖) =
        ∑ i ∈ Ω, w i *
          ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N), f m * g k * ω i m * ω i k‖ := by
    refine Finset.sum_congr rfl fun i hi ↦ congrArg (w i * ‖·‖) ?_
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hmul i hi m hm k (Finset.mem_filter.mp hk).1]
    ring
  rw [heq]
  exact hyperbolic_largeSieve_transfer Ω w f g ω ω I J K N r A_I A_J hw hAI hAJ hI hJ hr
    hLS_I hLS_J

/-- Specialization of `hyperbolic_largeSieve_transfer` to `NNReal`-valued weights
$w : \iota \to \mathbb{R}_{\ge 0}$, discharging weight nonnegativity automatically. -/
theorem hyperbolic_largeSieve_transfer_nnreal {ι : Type*} (Ω : Finset ι) (w : ι → NNReal)
    (f g : ℕ → ℂ) (u v : ι → ℕ → ℂ) (I J : Finset ℕ) (K N r : ℕ) (A_I A_J : ℝ)
    (hAI : 0 ≤ A_I) (hAJ : 0 ≤ A_J)
    (hI : ∀ m ∈ I, 1 ≤ m) (hJ : ∀ k ∈ J, k ≤ K) (hr : K + 1 < 2 ^ r)
    (hLS_I : ∀ c : ℕ → ℂ,
      ∑ i ∈ Ω, (w i : ℝ) * ‖∑ m ∈ I, c m * u i m‖ ^ 2 ≤ A_I * ∑ m ∈ I, ‖c m‖ ^ 2)
    (hLS_J : ∀ d : ℕ → ℂ,
      ∑ i ∈ Ω, (w i : ℝ) * ‖∑ k ∈ J, d k * v i k‖ ^ 2 ≤ A_J * ∑ k ∈ J, ‖d k‖ ^ 2) :
    (∑ i ∈ Ω, (w i : ℝ) *
      ‖∑ m ∈ I, ∑ k ∈ J.filter (fun k ↦ m * k ≤ N),
        f m * g k * u i m * v i k‖) ≤
      (r : ℝ) * Real.sqrt A_I * Real.sqrt A_J *
        Real.sqrt (∑ m ∈ I, ‖f m‖ ^ 2) * Real.sqrt (∑ k ∈ J, ‖g k‖ ^ 2) :=
  hyperbolic_largeSieve_transfer Ω (fun i ↦ (w i : ℝ)) f g u v I J K N r A_I A_J
    (fun i _ ↦ (w i).coe_nonneg) hAI hAJ hI hJ hr hLS_I hLS_J

/-! ### Section 5: Concrete Orthogonal Witness, Sanity Checks, and Sharpness Counterexamples -/

/-- Explicit modulo-$3$ Dirichlet character family $\chi_b : \mathbb{N} \to \mathbb{C}$ ($b \in
\mathrm{Fin}\,2$, consisting of the principal character $\chi_0$ and the quadratic Legendre
character $\chi_1$ modulo $3$), witnessing non-vacuous orthogonal Large Sieve hypotheses. -/
def modThreeCharFamily (b : Fin 2) (n : ℕ) : ℂ :=
  if n % 3 = 0 then 0 else if b.val = 0 ∨ n % 3 = 1 then 1 else -1

/-- Definitional unfolding of `modThreeCharFamily`. -/
theorem modThreeCharFamily_def (b : Fin 2) (n : ℕ) :
    modThreeCharFamily b n =
      if n % 3 = 0 then 0 else if b.val = 0 ∨ n % 3 = 1 then 1 else -1 := rfl

/-- Complete multiplicativity of `modThreeCharFamily b` on `ℕ`. -/
theorem modThreeCharFamily_mul (b : Fin 2) (m k : ℕ) :
    modThreeCharFamily b (m * k) = modThreeCharFamily b m * modThreeCharFamily b k := by
  simp only [modThreeCharFamily_def]
  rw [Nat.mul_mod m k 3]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rcases hm with hm₀ | hm₁ | hm₂
  · simp [hm₀]
  · rcases hk with hk₀ | hk₁ | hk₂
    · simp [hm₁, hk₀]
    · rcases hb with hb₀ | hb₁
      · simp [hm₁, hk₁, hb₀]
      · simp [hm₁, hk₁, hb₁]
    · rcases hb with hb₀ | hb₁
      · simp [hm₁, hk₂, hb₀]
      · simp [hm₁, hk₂, hb₁]
  · rcases hk with hk₀ | hk₁ | hk₂
    · simp [hm₂, hk₀]
    · rcases hb with hb₀ | hb₁
      · simp [hm₂, hk₁, hb₀]
      · simp [hm₂, hk₁, hb₁]
    · rcases hb with hb₀ | hb₁
      · simp [hm₂, hk₂, hb₀]
      · norm_num [hm₂, hk₂, hb₁]

/-- Exact Parseval–Large-Sieve bound for `modThreeCharFamily` on $I = \{1, 2\}$ with sharp constant
$A = 2$ (strictly beating the Cauchy–Schwarz bound $|\Omega| \cdot |I| = 4$). -/
theorem modThreeCharFamily_largeSieve_Icc_two (c : ℕ → ℂ) :
    (∑ b : Fin 2, (1 : ℝ) * ‖∑ m ∈ Finset.Icc 1 2, c m * modThreeCharFamily b m‖ ^ 2) ≤
      (2 : ℝ) * ∑ m ∈ Finset.Icc 1 2, ‖c m‖ ^ 2 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Fin.sum_univ_two]
  simp only [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), one_mul, modThreeCharFamily_def,
    Fin.val_zero, Fin.val_one]
  norm_num
  have hsub : c 1 + -(c 2) = c 1 - c 2 := by ring
  rw [hsub]
  have hpar : ‖c 1 + c 2‖ ^ 2 + ‖c 1 - c 2‖ ^ 2 = 2 * (‖c 1‖ ^ 2 + ‖c 2‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  linarith

/-- **Concrete Non-Vacuity Witness for `hyperbolic_multiplicative_largeSieve_transfer`**:
instantiates the Master Multiplicative Transfer Theorem unconditionally on `modThreeCharFamily`
over $I = J = \{1, 2\}$ at hyperbolic cutoff $N = 2$ and depth $r = 2$ ($K + 1 = 3 < 4 = 2^2$). -/
theorem modThreeCharFamily_hyperbolic_transfer_witness (f g : ℕ → ℂ) :
    (∑ b : Fin 2, (1 : ℝ) *
      ‖∑ m ∈ Finset.Icc 1 2, ∑ k ∈ (Finset.Icc 1 2).filter (fun k ↦ m * k ≤ 2),
        f m * g k * modThreeCharFamily b (m * k)‖) ≤
      4 * Real.sqrt (∑ m ∈ Finset.Icc 1 2, ‖f m‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 2, ‖g k‖ ^ 2) := by
  have hmain :=
    hyperbolic_multiplicative_largeSieve_transfer Finset.univ (fun _ : Fin 2 ↦ (1 : ℝ))
      f g modThreeCharFamily (Finset.Icc 1 2) (Finset.Icc 1 2) 2 2 2 2 2
      (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num)
      (fun _ hm ↦ (Finset.mem_Icc.mp hm).1) (fun _ hk ↦ (Finset.mem_Icc.mp hk).2) (by norm_num)
      (fun b _ m _ k _ ↦ modThreeCharFamily_mul b m k)
      modThreeCharFamily_largeSieve_Icc_two modThreeCharFamily_largeSieve_Icc_two
  have hfour : (2 : ℝ) * Real.sqrt 2 * Real.sqrt 2 = 4 := by
    rw [mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa [hfour, mul_assoc] using hmain

/-- Concrete ground witness 1 for `prefixBitActive`: bit $0$ of $B = 1$ is active at $t = 0$. -/
theorem prefixBitActive_one_zero_zero : prefixBitActive 1 0 0 := ⟨rfl, rfl⟩

/-- Concrete ground witness 2 for `prefixBitActive`: bit $1$ of $B = 2$ is active at $t = 0$. -/
theorem prefixBitActive_two_one_zero : prefixBitActive 2 1 0 := ⟨rfl, rfl⟩

/-- Small-parameter sanity check at tree depth $r = 2$: exact evaluation of `dyadicPrefixUnion 2 B`
for all four valid bounds $B \in \{0, 1, 2, 3\}$. -/
theorem dyadicPrefixUnion_depth_two_sanity :
    dyadicPrefixUnion 2 0 = ∅ ∧ dyadicPrefixUnion 2 1 = {0} ∧
      dyadicPrefixUnion 2 2 = {0, 1} ∧ dyadicPrefixUnion 2 3 = {0, 1, 2} :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Small-parameter sanity check for $(M, K, N) = (4, 4, 6)$ (`dyadicDepth 4 = 3`): the constant-$1$
hyperbolic sum counts all $10$ lattice points $(m, k) \in \{1, 2, 3, 4\}^2$ with $m k \le 6$, and
matches the decoupled $3$-level rectangular sum identically. -/
theorem hyperbolicBilinearSum_four_four_six_ones :
    dyadicDepth 4 = 3 ∧
      hyperbolicBilinearSum (fun _ ↦ 1) (fun _ ↦ 1) (Finset.Icc 1 4) (Finset.Icc 1 4) 6 = 10 ∧
      (∑ s ∈ Finset.range 3, ∑ t ∈ Finset.range (2 ^ (2 - s)),
        (∑ m ∈ Finset.Icc 1 4, leftFiberCoeff (fun _ ↦ 1) (Finset.Icc 1 4) 4 6 s t m) *
          (∑ k ∈ Finset.Icc 1 4, rightBlockCoeff (fun _ ↦ 1) (Finset.Icc 1 4) s t k)) = 10 := by
  have hd : dyadicDepth 4 = 3 := by
    change Nat.log 2 5 + 1 = 3
    have hlog : Nat.log 2 5 = 2 :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
    rw [hlog]
  have hf1 : (Finset.Icc 1 4).filter (fun k ↦ 1 * k ≤ 6) = {1, 2, 3, 4} := by decide
  have hf2 : (Finset.Icc 1 4).filter (fun k ↦ 2 * k ≤ 6) = {1, 2, 3} := by decide
  have hf3 : (Finset.Icc 1 4).filter (fun k ↦ 3 * k ≤ 6) = {1, 2} := by decide
  have hf4 : (Finset.Icc 1 4).filter (fun k ↦ 4 * k ≤ 6) = {1} := by decide
  have hsum :
      hyperbolicBilinearSum (fun _ ↦ 1) (fun _ ↦ 1) (Finset.Icc 1 4) (Finset.Icc 1 4) 6 = 10 := by
    rw [hyperbolicBilinearSum_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      hf1, hf2, hf3, hf4]
    norm_num
  have heq := hyperbolicBilinearSum_eq_rect_sum (fun _ ↦ 1) (fun _ ↦ 1)
    (Finset.Icc 1 4) (Finset.Icc 1 4) 4 6 3
    (fun _ hm ↦ (Finset.mem_Icc.mp hm).1) (fun _ hk ↦ (Finset.mem_Icc.mp hk).2) (by norm_num)
  exact ⟨hd, hsum, by simpa using heq.symm.trans hsum⟩

/-- Weighted small-parameter sanity check at $(M, K, N) = (4, 4, 6)$: for $f(m) = m$ and
$g(k) = k$, the hyperbolic bilinear sum over $m k \le 6$ evaluates to $35$. -/
theorem hyperbolicBilinearSum_four_four_six_linear :
    hyperbolicBilinearSum (fun m ↦ (m : ℂ)) (fun k ↦ (k : ℂ))
      (Finset.Icc 1 4) (Finset.Icc 1 4) 6 = 35 := by
  have hf1 : (Finset.Icc 1 4).filter (fun k ↦ 1 * k ≤ 6) = {1, 2, 3, 4} := by decide
  have hf2 : (Finset.Icc 1 4).filter (fun k ↦ 2 * k ≤ 6) = {1, 2, 3} := by decide
  have hf3 : (Finset.Icc 1 4).filter (fun k ↦ 3 * k ≤ 6) = {1, 2} := by decide
  have hf4 : (Finset.Icc 1 4).filter (fun k ↦ 4 * k ≤ 6) = {1} := by decide
  rw [hyperbolicBilinearSum_def, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    hf1, hf2, hf3, hf4]
  norm_num

/-- **Sharpness Counterexample 1a (All-Depth Boundary Vanishing at $B = 2^r$)**: for every tree
depth $r$ and every bit scale $s < r$, `prefixBitActive (2 ^ r) s t` fails identically because all
lower $r$ binary digits of $2^r$ are zero. -/
theorem not_prefixBitActive_two_pow {r s : ℕ} (hs : s < r) (t : ℕ) :
    ¬ prefixBitActive (2 ^ r) s t := by
  rw [prefixBitActive_def]
  intro h
  have hpow : 2 ^ r = (2 * 2 ^ (r - 1 - s)) * 2 ^ s := by
    calc
      2 ^ r = 2 ^ (r - 1 - s) * 2 ^ (s + 1) := (two_pow_split_depth hs).symm
      _ = (2 * 2 ^ (r - 1 - s)) * 2 ^ s := by
            rw [pow_succ]
            ring
  have hdiv : 2 ^ r / 2 ^ s = 2 * 2 ^ (r - 1 - s) := by
    rw [hpow, Nat.mul_div_cancel _ (by positivity)]
  have hbit : (2 ^ r / 2 ^ s) % 2 = 1 := h.2
  omega

/-- **Sharpness Counterexample 1b**: at the exact boundary $B = 2^r$, `dyadicPrefixUnion r (2 ^ r)`
collapses to $\emptyset \ne \mathrm{range}(2^r)$, proving that the strict bound $B < 2^r$ in
`dyadicPrefixUnion_eq_range` cannot be weakened to $B \le 2^r$. -/
theorem dyadicPrefixUnion_two_pow_eq_empty_and_ne_range (r : ℕ) :
    dyadicPrefixUnion r (2 ^ r) = ∅ ∧
      dyadicPrefixUnion r (2 ^ r) ≠ Finset.range (2 ^ r) := by
  have hemp : dyadicPrefixUnion r (2 ^ r) = ∅ := by
    ext k
    simp only [mem_dyadicPrefixUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro s hs t _ hact _
    exact not_prefixBitActive_two_pow hs t hact
  refine ⟨hemp, ?_⟩
  rw [hemp]
  intro hcontra
  have hmem : 0 ∈ Finset.range (2 ^ r) := Finset.mem_range.mpr (by positivity)
  rw [← hcontra] at hmem
  exact Finset.notMem_empty 0 hmem

/-- Explicit $r = 1, B = 2$ specialization of the boundary counterexample:
`dyadicPrefixUnion 1 2 = ∅ ≠ {0, 1}`. -/
theorem dyadicPrefixUnion_one_two_counterexample :
    dyadicPrefixUnion 1 2 = ∅ ∧ dyadicPrefixUnion 1 2 ≠ Finset.range 2 :=
  dyadicPrefixUnion_two_pow_eq_empty_and_ne_range 1

/-- **Sharpness Counterexample 2 (Necessity of $\forall m \in I,\, 1 \le m$)**: allowing $m = 0 \in
I$ breaks `hyperbolicBilinearSum_eq_rect_sum` at $I = \{0\}$, $J = \{2\}$, $K = 2$, $N = 0$, $r =
2$, because $0 \cdot 2 = 0 \le 0$ whereas totalized division gives
$\min(2, 0 / 0) + 1 = 1 \le 2$. -/
theorem hyperbolicBilinearSum_ne_rect_sum_at_zero :
    hyperbolicBilinearSum (fun _ ↦ 1) (fun _ ↦ 1) {0} {2} 0 = 1 ∧
      (∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range (2 ^ (2 - 1 - s)),
        (∑ m ∈ ({0} : Finset ℕ), leftFiberCoeff (fun _ ↦ 1) {0} 2 0 s t m) *
          (∑ k ∈ ({2} : Finset ℕ), rightBlockCoeff (fun _ ↦ 1) {2} s t k)) = 0 := by
  have hlhs : hyperbolicBilinearSum (fun _ ↦ 1) (fun _ ↦ 1) {0} {2} 0 = 1 := by
    have hf : ({2} : Finset ℕ).filter (fun k ↦ 0 * k ≤ 0) = {2} := by decide
    rw [hyperbolicBilinearSum_def, Finset.sum_singleton, hf, Finset.sum_singleton, mul_one]
  have hrhs :
      (∑ s ∈ Finset.range 2, ∑ t ∈ Finset.range (2 ^ (2 - 1 - s)),
        (∑ m ∈ ({0} : Finset ℕ), leftFiberCoeff (fun _ ↦ 1) {0} 2 0 s t m) *
          (∑ k ∈ ({2} : Finset ℕ), rightBlockCoeff (fun _ ↦ 1) {2} s t k)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [Finset.sum_singleton, Finset.sum_singleton]
    have hnot : (2 : ℕ) ∉ dyadicLeftBlock s t ∨ ¬ prefixBitActive 1 s t := by
      by_cases hact : prefixBitActive 1 s t
      · left
        intro hmem
        exact absurd (lt_of_mem_dyadicLeftBlock_of_prefixBitActive hmem hact) (by norm_num)
      · exact Or.inr hact
    rcases hnot with hnb | hna
    · have hz : rightBlockCoeff (fun _ ↦ 1) {2} s t 2 = 0 := by
        simp [rightBlockCoeff_def, hnb]
      rw [hz, mul_zero]
    · have hz : leftFiberCoeff (fun _ ↦ 1) {0} 2 0 s t 0 = 0 := by
        simp [leftFiberCoeff_def, hna]
      rw [hz, zero_mul]
  exact ⟨hlhs, hrhs⟩

/-- Hyperbolic cutoff indicator matrix $H_{N, M, K}(i, j) := \mathbf{1}_{(i+1)(j+1) \le N}$ on
$\mathrm{Fin}\,M \times \mathrm{Fin}\,K$ with complex entries. -/
def hyperbolicIndicatorMatrix (N M K : ℕ) : Matrix (Fin M) (Fin K) ℂ :=
  fun i j ↦ if (i.val + 1) * (j.val + 1) ≤ N then 1 else 0

/-- Definitional unfolding of `hyperbolicIndicatorMatrix`. -/
theorem hyperbolicIndicatorMatrix_def (N M K : ℕ) :
    hyperbolicIndicatorMatrix N M K =
      fun i j ↦ if (i.val + 1) * (j.val + 1) ≤ N then 1 else 0 := rfl

/-- Entrywise formula for `hyperbolicIndicatorMatrix`. -/
@[simp] theorem hyperbolicIndicatorMatrix_apply (N M K : ℕ) (i : Fin M) (j : Fin K) :
    hyperbolicIndicatorMatrix N M K i j =
      if (i.val + 1) * (j.val + 1) ≤ N then 1 else 0 := rfl

/-- **Sharpness Counterexample 3a (Rank-$2$ Determinant Obstruction at $M = K = N = 2$)**: the
$2 \times 2$ hyperbolic indicator matrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ has
determinant $-1 \ne 0$, proving that multi-term separation ($r \ge 2$ rectangles) is algebraically
unavoidable. -/
theorem det_hyperbolicIndicatorMatrix_two :
    (hyperbolicIndicatorMatrix 2 2 2).det = -1 ∧ (hyperbolicIndicatorMatrix 2 2 2).det ≠ 0 := by
  have hdet : (hyperbolicIndicatorMatrix 2 2 2).det = -1 := by
    rw [Matrix.det_fin_two]
    simp [hyperbolicIndicatorMatrix_apply]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  norm_num

/-- **Sharpness Counterexample 3b (Single-Term Rank-$1$ Non-Factorability for All $N \ge 2$)**: for
every $N \ge 2$, the hyperbolic indicator $\mathbf{1}_{m k \le N}$ cannot be represented as a
single rank-$1$ product $u(m) v(k)$ on $[1, N] \times [1, 2]$. -/
theorem not_exists_rank_one_hyperbolic_indicator {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ u v : ℕ → ℂ, ∀ m ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 2,
      (if m * k ≤ N then (1 : ℂ) else 0) = u m * v k := by
  rintro ⟨u, v, hfac⟩
  have hm1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hmN : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hk1 : 1 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩
  have hk2 : 2 ∈ Finset.Icc 1 2 := Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩
  have h11 : u 1 * v 1 = 1 := by
    have hc : 1 * 1 ≤ N := by omega
    simpa [hc] using (hfac 1 hm1 1 hk1).symm
  have h12 : u 1 * v 2 = 1 := by
    have hc : 1 * 2 ≤ N := by omega
    simpa [hc] using (hfac 1 hm1 2 hk2).symm
  have hN1 : u N * v 1 = 1 := by
    have hc : N * 1 ≤ N := by omega
    simpa [hc] using (hfac N hmN 1 hk1).symm
  have hN2 : u N * v 2 = 0 := by
    have hc : ¬ N * 2 ≤ N := by omega
    simpa [hc] using (hfac N hmN 2 hk2).symm
  have hone_eq_zero : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = (u 1 * v 2) * (u N * v 1) := by rw [h12, hN1, mul_one]
      _ = (u 1 * v 1) * (u N * v 2) := by ring
      _ = 0 := by rw [h11, hN2, mul_zero]
  exact one_ne_zero hone_eq_zero

/-- Explicit $M = K = N = 2$ specialization of single-term non-factorability on
$[1, 2] \times [1, 2]$. -/
theorem not_exists_rank_one_hyperbolic_indicator_two :
    ¬ ∃ u v : ℕ → ℂ, ∀ m ∈ Finset.Icc 1 2, ∀ k ∈ Finset.Icc 1 2,
      (if m * k ≤ 2 then (1 : ℂ) else 0) = u m * v k :=
  not_exists_rank_one_hyperbolic_indicator (by norm_num)

end NumberTheory.SieveMethods.VaughanDispersion.DiscreteVariableSeparation

end
