module

public import PaperLib.Combinatorics.Enumerative.LogConcaveInterop.UltraLogConcave
public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import PaperLib.Combinatorics.Enumerative.Ballot

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy and Binomial Convolutions, Stirling Rows, and Ballot Log-Concavity Bridges

Convolution closure theorems for discrete log-concave and ultra-log-concave sequences, together
with explicit log-concavity, ultra-log-concavity, and unimodality bridges for binomial rows,
Stirling numbers of both kinds, and Bertrand ballot rows.

## Main Definitions

- `Combinatorics.LogConcaveInterop.cauchyConvolution`, `seqZeroExt`, `binomialConvolution`:
  discrete Cauchy convolution, integer zero-extension, and binomial (exponential) convolution.
- `Combinatorics.LogConcaveInterop.stirlingFirstPoly`, `stirlingSecondPoly`: row generating
  polynomials for unsigned Stirling numbers of the first and second kinds over `ℝ`.

## Main Results

- `cauchyConvolution_discr_eq_sum_minors`, `cauchyConvolution_preserves_logConcaveSeq`:
  Hoggar–Cauchy–Binet Toeplitz minor identity and Cauchy convolution closure.
- `binomialConvolution_preserves_logConcaveSeq`, `cauchyConvolution_preserves_ultraLogConcaveInf`:
  Walkup's binomial convolution theorem and `ULC(∞)` Cauchy convolution closure.
- `stirlingSecondPoly_splits`, `isUltraLogConcaveSeq_stirlingFirst`,
  `isUltraLogConcaveSeq_stirlingSecond`, `isUltraLogConcaveSeq_ballotRow`,
  `isLogConcaveSeq_ballotFixedWinner`, `binomial_stirling_ballot_logConcave_bridge`:
  Harper's theorem and unified enumerative log-concavity and unimodality bridges.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

open scoped BigOperators Polynomial

public section

namespace Combinatorics.LogConcaveInterop

/-! ### 1. Cauchy Convolution and Hoggar–Cauchy–Binet Closure -/

/-- Discrete Cauchy convolution of two sequences `a b : ℕ → R`. -/
def cauchyConvolution {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- Definitional unfolding of `cauchyConvolution`. -/
lemma cauchyConvolution_def {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) :
    cauchyConvolution a b = fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by rfl

/-- Evaluation formula for `cauchyConvolution`. -/
@[simp]
lemma cauchyConvolution_apply {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) (n : ℕ) :
    cauchyConvolution a b n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by rfl

/-- Value of `cauchyConvolution` at `0`. -/
lemma cauchyConvolution_zero {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) :
    cauchyConvolution a b 0 = a 0 * b 0 := by
  simp [cauchyConvolution_apply]

/-- Commutativity of `cauchyConvolution`. -/
theorem cauchyConvolution_comm {R : Type*} [AddCommMonoid R] [CommMagma R] (a b : ℕ → R) :
    cauchyConvolution a b = cauchyConvolution b a := by
  funext n
  simp only [cauchyConvolution_apply]
  rw [← Finset.sum_range_reflect (fun k ↦ a k * b (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]

/-- Nonnegativity of `cauchyConvolution` of nonnegative sequences. -/
theorem cauchyConvolution_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {a b : ℕ → R} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    0 ≤ cauchyConvolution a b n :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha k) (hb (n - k))

/-- Support bound for `cauchyConvolution`. -/
theorem cauchyConvolution_eq_zero_of_support {R : Type*} [Semiring R] {a b : ℕ → R} {m n k : ℕ}
    (ha : ∀ i, m < i → a i = 0) (hb : ∀ j, n < j → b j = 0) (hk : m + n < k) :
    cauchyConvolution a b k = 0 := by
  rw [cauchyConvolution_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases le_or_gt i m with him | him
  · rw [hb (k - i) (by omega), mul_zero]
  · rw [ha i him, zero_mul]

/-- Polynomial product coefficients agree with `cauchyConvolution`. -/
theorem cauchyConvolution_eq_coeff_mul {R : Type*} [Semiring R] (p q : R[X]) (n : ℕ) :
    cauchyConvolution p.coeff q.coeff n = (p * q).coeff n := by
  rw [cauchyConvolution_apply, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) n]

/-- Shared positive-weight convolution helper for `HasNoInternalZerosSeq`. -/
private lemma hasNoInternalZerosSeq_weightedConv {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {w : ℕ → ℕ → R} {a b : ℕ → R}
    (hw : ∀ n r, r ≤ n → 0 < w n r) (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : HasNoInternalZerosSeq a) (hb : HasNoInternalZerosSeq b) :
    HasNoInternalZerosSeq (fun n ↦ ∑ r ∈ Finset.range (n + 1), w n r * a r * b (n - r)) := by
  rw [hasNoInternalZerosSeq_iff] at ha hb ⊢
  intro i j k hij hjk hi hk
  have hfind : ∀ n, 0 < ∑ r ∈ Finset.range (n + 1), w n r * a r * b (n - r) →
      ∃ r ≤ n, 0 < a r ∧ 0 < b (n - r) := fun n hpos ↦ by
    by_contra hnot; push Not at hnot
    refine not_lt_of_ge (Finset.sum_nonpos fun r hr ↦ ?_) hpos
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases har : 0 < a r
    · simp [le_antisymm (hnot r hrn har) (hb0 (n - r))]
    · simp [le_antisymm (not_lt.mp har) (ha0 r)]
  obtain ⟨r₁, hr₁, ha1, hb1⟩ := hfind i hi
  obtain ⟨r₂, hr₂, ha2, hb2⟩ := hfind k hk
  set s₁ := i - r₁; set s₂ := k - r₂; set r := min (max r₁ r₂) (j - min s₁ s₂)
  have har : 0 < a r := by
    rcases le_total r₁ r₂ with h12 | h21
    · exact ha (by omega) (by omega) ha1 ha2
    · exact ha (by omega) (by omega) ha2 ha1
  have hbs : 0 < b (j - r) := by
    rcases le_total s₁ s₂ with h12 | h21
    · exact hb (by omega) (by omega) hb1 hb2
    · exact hb (by omega) (by omega) hb2 hb1
  exact lt_of_lt_of_le (mul_pos (mul_pos (hw j r (by omega)) har) hbs)
    (Finset.single_le_sum
      (fun t ht ↦ mul_nonneg (mul_nonneg (le_of_lt (hw j t (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp ht)))) (ha0 t)) (hb0 (j - t)))
      (Finset.mem_range.mpr (by omega)))

/-- Cauchy convolution preserves `HasNoInternalZerosSeq` for nonnegative sequences. -/
theorem hasNoInternalZerosSeq_cauchyConvolution {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : HasNoInternalZerosSeq a) (hb : HasNoInternalZerosSeq b) :
    HasNoInternalZerosSeq (cauchyConvolution a b) := by
  have h := hasNoInternalZerosSeq_weightedConv (w := fun _ _ ↦ (1 : R))
    (fun _ _ _ ↦ zero_lt_one) ha0 hb0 ha hb
  simpa only [cauchyConvolution_def, one_mul] using h

/-- Zero-extension of a sequence `a : ℕ → R` to `ℤ` (mapping negative integers to `0`). -/
def seqZeroExt {R : Type*} [Zero R] (a : ℕ → R) (z : ℤ) : R :=
  if 0 ≤ z then a z.toNat else 0

/-- Definitional unfolding of `seqZeroExt`. -/
lemma seqZeroExt_def {R : Type*} [Zero R] (a : ℕ → R) :
    seqZeroExt a = fun z ↦ if 0 ≤ z then a z.toNat else 0 := by rfl

/-- Evaluation of `seqZeroExt` on natural numbers. -/
@[simp]
lemma seqZeroExt_natCast {R : Type*} [Zero R] (a : ℕ → R) (n : ℕ) :
    seqZeroExt a (n : ℤ) = a n := by
  simp [seqZeroExt]

/-- Evaluation of `seqZeroExt` on negative integers. -/
@[simp]
lemma seqZeroExt_of_neg {R : Type*} [Zero R] (a : ℕ → R) {z : ℤ} (hz : z < 0) :
    seqZeroExt a z = 0 := by
  simp [seqZeroExt, not_le.mpr hz]

private lemma seqZeroExt_nonneg {R : Type*} [Zero R] [Preorder R] {a : ℕ → R}
    (ha : ∀ k, 0 ≤ a k) (z : ℤ) : 0 ≤ seqZeroExt a z := by
  dsimp [seqZeroExt]; split_ifs
  · exact ha _
  · exact le_rfl

private lemma seqZeroExt_mul_sub_one_add_one_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : ℕ → R} (hlc : IsLogConcaveSeq a) (hnoz : HasNoInternalZerosSeq a)
    {x y : ℤ} (hxy : x ≤ y) :
    seqZeroExt a (x - 1) * seqZeroExt a (y + 1) ≤ seqZeroExt a x * seqZeroExt a y := by
  by_cases hx1 : x - 1 < 0
  · rw [seqZeroExt_of_neg a hx1, zero_mul]
    exact mul_nonneg (seqZeroExt_nonneg hlc.nonneg x) (seqZeroExt_nonneg hlc.nonneg y)
  · lift x to ℕ using (by omega : 0 ≤ x)
    lift y to ℕ using (by omega : 0 ≤ y)
    rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega,
      show (y : ℤ) + 1 = ((y + 1 : ℕ) : ℤ) by omega,
      seqZeroExt_natCast, seqZeroExt_natCast, seqZeroExt_natCast, seqZeroExt_natCast]
    exact hlc.mul_sub_one_add_one_le hnoz (by omega) (by omega)

/-- Generic `2 × 2` Cauchy–Binet identity over a finite range `Finset.range N`. -/
private theorem cauchy_binet_two_by_two {R : Type*} [CommRing R] (N : ℕ) (u u' v v' : ℕ → R) :
    (∑ r ∈ Finset.range N, u r * v r) * (∑ s ∈ Finset.range N, u' s * v' s) -
      (∑ r ∈ Finset.range N, u r * v' r) * (∑ s ∈ Finset.range N, u' s * v s) =
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.Ico (r + 1) N,
        (u r * u' s - u s * u' r) * (v r * v' s - v s * v' r) := by
  have hexp :
      (∑ r ∈ Finset.range N, u r * v r) * (∑ s ∈ Finset.range N, u' s * v' s) -
        (∑ r ∈ Finset.range N, u r * v' r) * (∑ s ∈ Finset.range N, u' s * v s) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          u r * u' s * (v r * v' s - v s * v' r) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hexp]
  have hsplit : ∀ r ∈ Finset.range N,
      ∑ s ∈ Finset.range N, u r * u' s * (v r * v' s - v s * v' r) =
        (∑ s ∈ Finset.range r, u r * u' s * (v r * v' s - v s * v' r)) +
        (∑ s ∈ Finset.Ico (r + 1) N, u r * u' s * (v r * v' s - v s * v' r)) := fun r hr ↦ by
    have hrN : r < N := Finset.mem_range.mp hr
    have h1 : Finset.range N = Finset.range (r + 1) ∪ Finset.Ico (r + 1) N := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) N) :=
      Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ,
      show u r * u' r * (v r * v' r - v r * v' r) = 0 by ring, add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range r, u r * u' s * (v r * v' s - v s * v' r) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.Ico (r + 1) N,
          (- (u s * u' r)) * (v r * v' s - v s * v' r) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ by ring)
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; simp [h.1, h.2]
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Explicit `2 × 2` Cauchy–Binet Toeplitz minor identity for the log-concavity discriminant of a
Cauchy convolution: `c (k + 1) ^ 2 - c k * c (k + 2)` equals a sum over `0 ≤ r < s ≤ k + 2` of
products of `2 × 2` Toeplitz minors of `a` and `b`. -/
theorem cauchyConvolution_discr_eq_sum_minors {R : Type*} [CommRing R] (a b : ℕ → R) (k : ℕ) :
    cauchyConvolution a b (k + 1) ^ 2 -
      cauchyConvolution a b k * cauchyConvolution a b (k + 2) =
      ∑ r ∈ Finset.range (k + 3), ∑ s ∈ Finset.Ico (r + 1) (k + 3),
        (seqZeroExt a (r : ℤ) * seqZeroExt a ((s : ℤ) - 1) -
          seqZeroExt a (s : ℤ) * seqZeroExt a ((r : ℤ) - 1)) *
        (seqZeroExt b ((k + 1 : ℤ) - r) * seqZeroExt b ((k + 2 : ℤ) - s) -
          seqZeroExt b ((k + 2 : ℤ) - r) * seqZeroExt b ((k + 1 : ℤ) - s)) := by
  let u : ℕ → R := fun r ↦ seqZeroExt a (r : ℤ)
  let u' : ℕ → R := fun r ↦ seqZeroExt a ((r : ℤ) - 1)
  let v : ℕ → R := fun r ↦ seqZeroExt b ((k + 1 : ℤ) - r)
  let v' : ℕ → R := fun r ↦ seqZeroExt b ((k + 2 : ℤ) - r)
  have hv_end : v (k + 2) = 0 := seqZeroExt_of_neg b (by omega)
  have hu'_0 : u' 0 = 0 := seqZeroExt_of_neg a (by omega)
  have h1 : ∑ r ∈ Finset.range (k + 3), u r * v r = cauchyConvolution a b (k + 1) := by
    rw [Finset.sum_range_succ, hv_end, mul_zero, add_zero, cauchyConvolution_apply]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [u, v, show (k + 1 : ℤ) - r = ((k + 1 - r : ℕ) : ℤ) by omega, seqZeroExt_natCast]
  have h2 : ∑ s ∈ Finset.range (k + 3), u' s * v' s = cauchyConvolution a b (k + 1) := by
    rw [Finset.sum_range_succ', hu'_0, zero_mul, add_zero, cauchyConvolution_apply]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have : s ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [u', v', show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega,
        show (k + 2 : ℤ) - ((s + 1 : ℕ) : ℤ) = ((k + 1 - s : ℕ) : ℤ) by omega, seqZeroExt_natCast]
  have h3 : ∑ r ∈ Finset.range (k + 3), u r * v' r = cauchyConvolution a b (k + 2) := by
    rw [cauchyConvolution_apply]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have : r ≤ k + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [u, v', show (k + 2 : ℤ) - (r : ℤ) = ((k + 2 - r : ℕ) : ℤ) by omega,
        seqZeroExt_natCast]
  have h4 : ∑ s ∈ Finset.range (k + 3), u' s * v s = cauchyConvolution a b k := by
    rw [Finset.sum_range_succ, hv_end, mul_zero, add_zero, Finset.sum_range_succ', hu'_0,
      zero_mul, add_zero, cauchyConvolution_apply]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [u', v, show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega,
        show (k + 1 : ℤ) - ((s + 1 : ℕ) : ℤ) = ((k - s : ℕ) : ℤ) by omega, seqZeroExt_natCast]
  have hcb := cauchy_binet_two_by_two (k + 3) u u' v v'
  rw [h1, h2, h3, h4] at hcb
  rw [sq, mul_comm (cauchyConvolution a b k), hcb]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    dsimp only [u, u', v, v']; ring

/-- **Hoggar–Cauchy–Binet convolution theorem**: Cauchy convolution preserves discrete
log-concavity and absence of internal zeros over any strictly ordered commutative ring. -/
theorem cauchyConvolution_preserves_logConcaveSeq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha : IsLogConcaveSeq a)
    (ha_noz : HasNoInternalZerosSeq a) (hb : IsLogConcaveSeq b)
    (hb_noz : HasNoInternalZerosSeq b) :
    IsLogConcaveSeq (cauchyConvolution a b) ∧ HasNoInternalZerosSeq (cauchyConvolution a b) := by
  refine ⟨isLogConcaveSeq_iff.mpr ⟨cauchyConvolution_nonneg ha.nonneg hb.nonneg, fun k ↦ ?_⟩,
    hasNoInternalZerosSeq_cauchyConvolution ha.nonneg hb.nonneg ha_noz hb_noz⟩
  rw [← sub_nonneg, cauchyConvolution_discr_eq_sum_minors]
  refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_Ico.mp hs).1
  have hf1 : 0 ≤ seqZeroExt a (r : ℤ) * seqZeroExt a ((s : ℤ) - 1) -
      seqZeroExt a (s : ℤ) * seqZeroExt a ((r : ℤ) - 1) := by
    have hle := seqZeroExt_mul_sub_one_add_one_le ha ha_noz
      (x := (r : ℤ)) (y := (s : ℤ) - 1) (by omega)
    rw [show ((s : ℤ) - 1) + 1 = (s : ℤ) by omega] at hle; linarith
  have hf2 : 0 ≤ seqZeroExt b ((k + 1 : ℤ) - r) * seqZeroExt b ((k + 2 : ℤ) - s) -
      seqZeroExt b ((k + 2 : ℤ) - r) * seqZeroExt b ((k + 1 : ℤ) - s) := by
    have hle := seqZeroExt_mul_sub_one_add_one_le hb hb_noz
      (x := (k + 2 : ℤ) - s) (y := (k + 1 : ℤ) - r) (by omega)
    rw [show ((k + 2 : ℤ) - s) - 1 = (k + 1 : ℤ) - s by omega,
      show ((k + 1 : ℤ) - r) + 1 = (k + 2 : ℤ) - r by omega] at hle; linarith
  exact mul_nonneg hf1 hf2

/-- `ℕ`-valued corollary of the Hoggar–Cauchy–Binet convolution theorem. -/
theorem cauchyConvolution_preserves_logConcaveSeq_nat {a b : ℕ → ℕ} (ha : IsLogConcaveSeq a)
    (ha_noz : HasNoInternalZerosSeq a) (hb : IsLogConcaveSeq b)
    (hb_noz : HasNoInternalZerosSeq b) :
    IsLogConcaveSeq (cauchyConvolution a b) ∧ HasNoInternalZerosSeq (cauchyConvolution a b) := by
  have hconv := cauchyConvolution_preserves_logConcaveSeq
    ((isLogConcaveSeq_natCast_iff (R := ℤ) a).mpr ha)
    ((hasNoInternalZerosSeq_natCast_iff (R := ℤ) a).mpr ha_noz)
    ((isLogConcaveSeq_natCast_iff (R := ℤ) b).mpr hb)
    ((hasNoInternalZerosSeq_natCast_iff (R := ℤ) b).mpr hb_noz)
  have hcast : cauchyConvolution (fun k ↦ (a k : ℤ)) (fun k ↦ (b k : ℤ)) =
      fun k ↦ ((cauchyConvolution a b k : ℕ) : ℤ) := by
    funext k; simp [cauchyConvolution_apply]
  rw [hcast] at hconv
  exact ⟨(isLogConcaveSeq_natCast_iff (R := ℤ) (cauchyConvolution a b)).mp hconv.1,
    (hasNoInternalZerosSeq_natCast_iff (R := ℤ) (cauchyConvolution a b)).mp hconv.2⟩

/-! ### 2. Binomial Convolution (Walkup's Theorem) and Ultra-Log-Concave Convolutions -/

/-- Binomial (exponential) convolution of two sequences `a b : ℕ → R`:
`binomialConvolution a b n = ∑ k ∈ range (n + 1), C(n, k) * a k * b (n - k)`. -/
def binomialConvolution {R : Type*} [CommSemiring R] (a b : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * b (n - k)

/-- Definitional unfolding of `binomialConvolution`. -/
lemma binomialConvolution_def {R : Type*} [CommSemiring R] (a b : ℕ → R) :
    binomialConvolution a b =
      fun n ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * b (n - k) := by rfl

/-- Evaluation formula for `binomialConvolution`. -/
@[simp]
lemma binomialConvolution_apply {R : Type*} [CommSemiring R] (a b : ℕ → R) (n : ℕ) :
    binomialConvolution a b n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k * b (n - k) := by rfl

/-- Value of `binomialConvolution` at `0`. -/
lemma binomialConvolution_zero {R : Type*} [CommSemiring R] (a b : ℕ → R) :
    binomialConvolution a b 0 = a 0 * b 0 := by
  simp [binomialConvolution_apply]

/-- Commutativity of `binomialConvolution`. -/
theorem binomialConvolution_comm {R : Type*} [CommSemiring R] (a b : ℕ → R) :
    binomialConvolution a b = binomialConvolution b a := by
  funext n
  simp only [binomialConvolution_apply]
  rw [← Finset.sum_range_reflect (fun k ↦ (n.choose k : R) * a k * b (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, Nat.choose_symm hk']
  ring

/-- Nonnegativity of `binomialConvolution` of nonnegative sequences. -/
theorem binomialConvolution_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {a b : ℕ → R} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (n : ℕ) :
    0 ≤ binomialConvolution a b n :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha k)) (hb (n - k))

/-- Support bound for `binomialConvolution`. -/
theorem binomialConvolution_eq_zero_of_support {R : Type*} [CommSemiring R] {a b : ℕ → R}
    {m n k : ℕ} (ha : ∀ i, m < i → a i = 0) (hb : ∀ j, n < j → b j = 0) (hk : m + n < k) :
    binomialConvolution a b k = 0 := by
  rw [binomialConvolution_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases le_or_gt i m with him | him
  · rw [hb (k - i) (by omega), mul_zero]
  · rw [ha i him, mul_zero, zero_mul]

/-- Binomial convolution preserves `HasNoInternalZerosSeq` for nonnegative sequences. -/
theorem hasNoInternalZerosSeq_binomialConvolution {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : HasNoInternalZerosSeq a) (hb : HasNoInternalZerosSeq b) :
    HasNoInternalZerosSeq (binomialConvolution a b) :=
  hasNoInternalZerosSeq_weightedConv (w := fun n r ↦ (n.choose r : R))
    (fun _ _ hr ↦ Nat.cast_pos.mpr (Nat.choose_pos hr)) ha0 hb0 ha hb

/-- Auxiliary integer-indexed binomial coefficient (`0` outside `0 ≤ i ≤ n`). -/
private def zChoose (n : ℕ) (i : ℤ) : ℤ :=
  if 0 ≤ i then (n.choose i.toNat : ℤ) else 0

private lemma zChoose_natCast (n k : ℕ) : zChoose n (k : ℤ) = (n.choose k : ℤ) := by
  simp [zChoose]

private lemma zChoose_of_neg (n : ℕ) {i : ℤ} (hi : i < 0) : zChoose n i = 0 := by
  simp [zChoose, not_le.mpr hi]

private lemma zChoose_of_gt (n : ℕ) {i : ℤ} (hi : (n : ℤ) < i) : zChoose n i = 0 := by
  have h0 : 0 ≤ i := by omega
  simp [zChoose, h0, Nat.choose_eq_zero_of_lt (by omega : n < i.toNat)]

private lemma zChoose_nonneg (n : ℕ) (i : ℤ) : 0 ≤ zChoose n i := by
  dsimp [zChoose]; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

private lemma zChoose_pascal (n : ℕ) (i : ℤ) :
    zChoose (n + 1) i = zChoose n i + zChoose n (i - 1) := by
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · rw [zChoose_of_neg _ hneg, zChoose_of_neg _ hneg, zChoose_of_neg _ (by omega)]; ring
  · rw [zChoose_of_neg n (by omega : (0 : ℤ) - 1 < 0), add_zero]; simp [zChoose]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = ((m + 1 : ℕ) : ℤ) := ⟨(i - 1).toNat, by omega⟩
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      zChoose_natCast, zChoose_natCast, zChoose_natCast, Nat.choose_succ_succ]
    push_cast; ring

/-- Pascal telescoping identity for Walkup's binomial convolution kernel. -/
private lemma walkup_pascal_telescope (k s : ℕ) (i : ℤ) :
    zChoose (k + 1) i * zChoose (k + 1) ((s : ℤ) - i) -
      zChoose k i * zChoose (k + 2) ((s : ℤ) - i) =
      zChoose k (i - 1) * zChoose (k + 1) ((s : ℤ) - i) -
      zChoose k i * zChoose (k + 1) ((s : ℤ) - i - 1) := by
  rw [zChoose_pascal k i, zChoose_pascal (k + 1) ((s : ℤ) - i)]; ring

/-- Nonnegativity of Walkup's off-diagonal kernel `K(a, b)` for `0 ≤ a < b ≤ s / 2`. -/
private lemma walkup_kernel_lt_nonneg (k s b : ℕ) (hb1 : 1 ≤ b) (hb2 : 2 * b ≤ s) :
    0 ≤ zChoose k ((s - b : ℕ) : ℤ) * zChoose (k + 1) (b : ℤ) -
        zChoose k ((b - 1 : ℕ) : ℤ) * zChoose (k + 1) ((s - b + 1 : ℕ) : ℤ) := by
  simp only [zChoose_natCast]
  have hid1 : b * (k + 1).choose b = (k + 1) * k.choose (b - 1) := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb1
    simpa [Nat.add_sub_cancel, Nat.mul_comm] using (Nat.add_one_mul_choose_eq k b').symm
  have hid2 : (s - b + 1) * (k + 1).choose (s - b + 1) = (k + 1) * k.choose (s - b) := by
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq k (s - b)).symm
  have hmul : b * (k.choose (s - b) * (k + 1).choose b) =
      (s - b + 1) * (k.choose (b - 1) * (k + 1).choose (s - b + 1)) := by
    calc b * (k.choose (s - b) * (k + 1).choose b)
        = k.choose (s - b) * (b * (k + 1).choose b) := by ring
      _ = k.choose (b - 1) * ((k + 1) * k.choose (s - b)) := by rw [hid1]; ring
      _ = (s - b + 1) * (k.choose (b - 1) * (k + 1).choose (s - b + 1)) := by rw [← hid2]; ring
  have hle_nat :
      k.choose (b - 1) * (k + 1).choose (s - b + 1) ≤ k.choose (s - b) * (k + 1).choose b :=
    Nat.le_of_mul_le_mul_left (hmul.symm ▸ Nat.mul_le_mul_right _ (by omega : b ≤ s - b + 1))
      (by omega)
  have hle_int : (k.choose (b - 1) : ℤ) * ((k + 1).choose (s - b + 1) : ℤ) ≤
      (k.choose (s - b) : ℤ) * ((k + 1).choose b : ℤ) := by exact_mod_cast hle_nat
  linarith

/-- Nonnegativity of Walkup's off-diagonal kernel `K(a, b)` for `0 ≤ b < a ≤ s / 2`. -/
private lemma walkup_kernel_gt_nonneg (k s a : ℕ) (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ s) :
    0 ≤ zChoose k ((a - 1 : ℕ) : ℤ) * zChoose (k + 1) ((s - a : ℕ) : ℤ) -
        zChoose k ((s - a : ℕ) : ℤ) * zChoose (k + 1) ((a - 1 : ℕ) : ℤ) := by
  simp only [zChoose_natCast]
  by_cases hbound : s - a ≤ k
  · have hid : ∀ m ≤ k, (k + 1 - m) * (k + 1).choose m = (k + 1) * k.choose m := fun m hm ↦ by
      rw [← Nat.choose_symm (by omega : m ≤ k + 1), ← Nat.choose_symm hm,
        show k + 1 - m = (k - m) + 1 by omega]
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq k (k - m)).symm
    have hmul : (k + 1 - (s - a)) * (k.choose (a - 1) * (k + 1).choose (s - a)) =
        (k + 1 - (a - 1)) * (k.choose (s - a) * (k + 1).choose (a - 1)) := by
      calc (k + 1 - (s - a)) * (k.choose (a - 1) * (k + 1).choose (s - a))
          = k.choose (a - 1) * ((k + 1 - (s - a)) * (k + 1).choose (s - a)) := by ring
        _ = k.choose (s - a) * ((k + 1) * k.choose (a - 1)) := by rw [hid _ hbound]; ring
        _ = (k + 1 - (a - 1)) * (k.choose (s - a) * (k + 1).choose (a - 1)) := by
            rw [← hid (a - 1) (by omega)]; ring
    have hle_nat :
        k.choose (s - a) * (k + 1).choose (a - 1) ≤ k.choose (a - 1) * (k + 1).choose (s - a) :=
      Nat.le_of_mul_le_mul_left
        (hmul.symm ▸ Nat.mul_le_mul_right _ (by omega : k + 1 - (s - a) ≤ k + 1 - (a - 1)))
        (by omega)
    have hle_int : (k.choose (s - a) : ℤ) * ((k + 1).choose (a - 1) : ℤ) ≤
        (k.choose (a - 1) : ℤ) * ((k + 1).choose (s - a) : ℤ) := by exact_mod_cast hle_nat
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < s - a)]
    simp only [Nat.cast_zero, zero_mul, sub_zero]; positivity

/-- Abel-summation layer decomposition of a nonnegative symmetric unimodal profile on `{0, ..., s}`.
-/
private lemma sym_unimodal_abel_rep {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : ℕ) (P : ℕ → R) (hP0 : 0 ≤ P 0)
    (hPmono : ∀ i : ℕ, 2 * (i + 1) ≤ s → P i ≤ P (i + 1))
    (hPsym : ∀ i ≤ s, P (s - i) = P i) :
    let dP : ℕ → R := fun a ↦ if a = 0 then P 0 else P a - P (a - 1)
    (∀ a ≤ s / 2, 0 ≤ dP a) ∧
    (∀ i ≤ s, P i = ∑ a ∈ Finset.range (s / 2 + 1), if a ≤ i ∧ i ≤ s - a then dP a else 0) := by
  intro dP
  refine ⟨fun a ha ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only [dP]
    split_ifs with h0
    · exact hP0
    · have h := hPmono (a - 1) (by omega); rw [show a - 1 + 1 = a by omega] at h
      exact sub_nonneg.mpr h
  · have hfilt :
        (∑ a ∈ Finset.range (s / 2 + 1), if a ≤ i ∧ i ≤ s - a then dP a else 0) =
          ∑ a ∈ Finset.range (min i (s - i) + 1), dP a := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega)
        fun _ _ ↦ rfl
    have htele : ∀ t : ℕ, ∑ a ∈ Finset.range (t + 1), dP a = P t := fun t ↦ by
      induction t with
      | zero => simp [dP]
      | succ t ih => rw [Finset.sum_range_succ, ih]; simp [dP]
    rw [hfilt, htele]
    rcases le_total i (s - i) with hle | hge
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right hge, hPsym i hi]

/-- Core slice inequality for Walkup's theorem: for fixed `k` and `s`, and any symmetric unimodal
nonnegative profiles `P, Q`,
`∑_{i=0}^s C(k+1, i) C(k+1, s-i) P_i Q_i ≥ ∑_{i=0}^s C(k, i) C(k+2, s-i) P_i Q'_{i+1}`
where `Q'_{s+1} = Q_0`. -/
private theorem walkup_slice_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (k s : ℕ) (P Q : ℕ → R)
    (hP0 : 0 ≤ P 0) (hQ0 : 0 ≤ Q 0)
    (hPmono : ∀ i : ℕ, 2 * (i + 1) ≤ s → P i ≤ P (i + 1))
    (hQmono : ∀ i : ℕ, 2 * (i + 1) ≤ s → Q i ≤ Q (i + 1))
    (hPsym : ∀ i ≤ s, P (s - i) = P i) (hQsym : ∀ i ≤ s, Q (s - i) = Q i) :
    0 ≤ ∑ i ∈ Finset.range (s + 1),
      ((zChoose (k + 1) (i : ℤ) * zChoose (k + 1) ((s : ℤ) - i) : ℤ) : R) * (P i * Q i) -
      ∑ i ∈ Finset.range (s + 1),
        ((zChoose k (i : ℤ) * zChoose (k + 2) ((s : ℤ) - i) : ℤ) : R) *
          (P i * (if i = s then Q 0 else Q (i + 1))) := by
  let M := s / 2
  let dP : ℕ → R := fun a ↦ if a = 0 then P 0 else P a - P (a - 1)
  let dQ : ℕ → R := fun b ↦ if b = 0 then Q 0 else Q b - Q (b - 1)
  obtain ⟨hdP_nn, hP_rep⟩ := sym_unimodal_abel_rep s P hP0 hPmono hPsym
  obtain ⟨hdQ_nn, hQ_rep⟩ := sym_unimodal_abel_rep s Q hQ0 hQmono hQsym
  let c : ℕ → ℤ := fun i ↦ zChoose (k + 1) (i : ℤ) * zChoose (k + 1) ((s : ℤ) - i)
  let d : ℕ → ℤ := fun i ↦ zChoose k (i : ℤ) * zChoose (k + 2) ((s : ℤ) - i)
  let hfun : ℤ → ℤ := fun i ↦ zChoose k i * zChoose (k + 1) ((s : ℤ) - i - 1)
  have hdiff : ∀ i : ℕ, c i - d i = hfun ((i : ℤ) - 1) - hfun (i : ℤ) := fun i ↦ by
    dsimp only [c, d, hfun]
    rw [show (s : ℤ) - ((i : ℤ) - 1) - 1 = (s : ℤ) - i by ring]
    exact walkup_pascal_telescope k s (i : ℤ)
  have hsum_Icc : ∀ u v : ℕ, u ≤ v →
      ∑ i ∈ Finset.Icc u v, (c i - d i) = hfun ((u : ℤ) - 1) - hfun (v : ℤ) := by
    intro u v huv
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le huv
    clear huv
    induction t with
    | zero => simpa using hdiff u
    | succ t ih =>
      have hIcc : Finset.Icc u (u + (t + 1)) = insert (u + (t + 1)) (Finset.Icc u (u + t)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hdiff (u + (t + 1)),
        show ((u + (t + 1) : ℕ) : ℤ) - 1 = ((u + t : ℕ) : ℤ) by omega]; ring
  have hIcc_split : ∀ (u v : ℕ) (f : ℕ → ℤ), 1 ≤ v → u ≤ v →
      ∑ i ∈ Finset.Icc u v, f i = f v + ∑ i ∈ Finset.Icc u (v - 1), f i := fun u v f hv huv ↦ by
    have hIcc : Finset.Icc u v = insert v (Finset.Icc u (v - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have htele_gen : ∀ u : ℕ, 1 ≤ u → 2 * u ≤ s →
      ∑ i ∈ Finset.Icc u (s - u - 1), c i - ∑ i ∈ Finset.Icc u (s - u - 1), d i =
        hfun ((u : ℤ) - 1) - hfun ((s - u - 1 : ℕ) : ℤ) := fun u hu1 hu2 ↦ by
    rw [← Finset.sum_sub_distrib]
    rcases le_or_gt u (s - u - 1) with hle | hgt
    · exact hsum_Icc u (s - u - 1) hle
    · have hempty : Finset.Icc u (s - u - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, show ((u : ℤ) - 1) = ((s - u - 1 : ℕ) : ℤ) by omega, sub_self]
  have hterm1_gen : ∀ u : ℕ, 1 ≤ u → 2 * u ≤ s →
      c (s - u) - hfun ((s - u - 1 : ℕ) : ℤ) =
        zChoose k ((s - u : ℕ) : ℤ) * zChoose (k + 1) (u : ℤ) := fun u hu1 hu2 ↦ by
    dsimp only [c, hfun]
    rw [show (s : ℤ) - ((s - u : ℕ) : ℤ) = (u : ℤ) by omega,
      show (s : ℤ) - ((s - u - 1 : ℕ) : ℤ) - 1 = (u : ℤ) by omega,
      zChoose_pascal k ((s - u : ℕ) : ℤ),
      show ((s - u : ℕ) : ℤ) - 1 = ((s - u - 1 : ℕ) : ℤ) by omega]; ring
  have hfilt_Icc : ∀ (f : ℕ → ℤ) (p : ℕ → Prop) [DecidablePred p] (u v : ℕ),
      (∀ i, (i < s + 1 ∧ p i) ↔ u ≤ i ∧ i ≤ v) →
      (∑ i ∈ Finset.range (s + 1), if p i then f i else 0) = ∑ i ∈ Finset.Icc u v, f i := by
    intro f p _ u v hiff; rw [← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; exact hiff i)
      fun _ _ ↦ rfl
  let K : ℕ → ℕ → ℤ := fun a b ↦
    (∑ i ∈ Finset.range (s + 1), if (a ≤ i ∧ i ≤ s - a) ∧ (b ≤ i ∧ i ≤ s - b) then c i else 0) -
    (∑ i ∈ Finset.range (s + 1),
      if (a ≤ i ∧ i ≤ s - a) ∧
          (if i = s then b ≤ 0 ∧ 0 ≤ s - b else b ≤ i + 1 ∧ i + 1 ≤ s - b) then d i else 0)
  have hK_nonneg : ∀ a ≤ M, ∀ b ≤ M, 0 ≤ K a b := fun a ha b hb ↦ by
    dsimp only [K]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hb1 : 1 ≤ b := by omega
      have hb2 : 2 * b ≤ s := by omega
      rw [hfilt_Icc c _ b (s - b) (fun i ↦ by omega),
        hfilt_Icc d _ (b - 1) (s - b - 1)
          (fun i ↦ by by_cases his : i = s <;> simp [his] <;> omega),
        hIcc_split b (s - b) c (by omega) (by omega)]
      have hsplit2 : ∑ i ∈ Finset.Icc (b - 1) (s - b - 1), d i =
          d (b - 1) + ∑ i ∈ Finset.Icc b (s - b - 1), d i := by
        rw [show Finset.Icc (b - 1) (s - b - 1) = insert (b - 1) (Finset.Icc b (s - b - 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hterm2 : hfun ((b : ℤ) - 1) - d (b - 1) =
          - (zChoose k ((b - 1 : ℕ) : ℤ) * zChoose (k + 1) ((s - b + 1 : ℕ) : ℤ)) := by
        dsimp only [d, hfun]
        rw [show ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega,
          show (s : ℤ) - ((b - 1 : ℕ) : ℤ) - 1 = ((s - b : ℕ) : ℤ) by omega,
          show (s : ℤ) - ((b - 1 : ℕ) : ℤ) = ((s - b + 1 : ℕ) : ℤ) by omega,
          zChoose_pascal (k + 1) ((s - b + 1 : ℕ) : ℤ),
          show ((s - b + 1 : ℕ) : ℤ) - 1 = ((s - b : ℕ) : ℤ) by omega]; ring
      rw [hsplit2]
      linarith [htele_gen b hb1 hb2, hterm1_gen b hb1 hb2, hterm2,
        walkup_kernel_lt_nonneg k s b hb1 hb2]
    · by_cases ha0 : a = 0
      · subst ha0
        rw [hfilt_Icc c _ 0 s (fun i ↦ by omega),
          hfilt_Icc d _ 0 s (fun i ↦ by by_cases his : i = s <;> simp [his]; omega),
          ← Finset.sum_sub_distrib, hsum_Icc 0 s (Nat.zero_le s)]
        have hL : hfun (((0 : ℕ) : ℤ) - 1) = 0 := by
          dsimp only [hfun]; rw [zChoose_of_neg k (by omega), zero_mul]
        have hR : hfun (s : ℤ) = 0 := by
          dsimp only [hfun]; rw [zChoose_of_neg (k + 1) (by omega), mul_zero]
        rw [hL, hR, sub_self]
      · have ha1 : 1 ≤ a := by omega
        have ha2 : 2 * a ≤ s := by omega
        rw [hfilt_Icc c _ a (s - a) (fun i ↦ by omega),
          hfilt_Icc d _ a (s - a - 1)
            (fun i ↦ by by_cases his : i = s <;> simp [his] <;> omega),
          hIcc_split a (s - a) c (by omega) (by omega)]
        linarith [htele_gen a ha1 ha2, hterm1_gen a ha1 ha2,
          mul_nonneg (zChoose_nonneg k ((s - a : ℕ) : ℤ)) (zChoose_nonneg (k + 1) (a : ℤ)),
          mul_nonneg (zChoose_nonneg k ((a : ℤ) - 1))
            (zChoose_nonneg (k + 1) ((s : ℤ) - ((a : ℤ) - 1) - 1))]
    · have ha1 : 1 ≤ a := by omega
      have ha2 : 2 * a ≤ s := by omega
      rw [hfilt_Icc c _ a (s - a) (fun i ↦ by omega),
        hfilt_Icc d _ a (s - a) (fun i ↦ by by_cases his : i = s <;> simp [his] <;> omega),
        ← Finset.sum_sub_distrib, hsum_Icc a (s - a) (by omega)]
      dsimp only [hfun]
      rw [show ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) by omega,
        show (s : ℤ) - ((a - 1 : ℕ) : ℤ) - 1 = ((s - a : ℕ) : ℤ) by omega,
        show (s : ℤ) - ((s - a : ℕ) : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega]
      exact walkup_kernel_gt_nonneg k s a ha1 ha2
  have hswap_sum : ∀ (w : ℕ → ℤ) (G : ℕ → R) (q : ℕ → ℕ → Prop) [∀ i, DecidablePred (q i)],
      (∀ i ≤ s, G i = ∑ b ∈ Finset.range (M + 1), if q i b then dQ b else 0) →
      ∑ i ∈ Finset.range (s + 1), ((w i : ℤ) : R) * (P i * G i) =
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          ((∑ i ∈ Finset.range (s + 1), if (a ≤ i ∧ i ≤ s - a) ∧ q i b then w i else 0 : ℤ) : R) *
            (dP a * dQ b) := by
    intro w G q _ hG
    have hterm : ∀ i ∈ Finset.range (s + 1), ((w i : ℤ) : R) * (P i * G i) =
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          (if (a ≤ i ∧ i ≤ s - a) ∧ q i b then ((w i : ℤ) : R) else 0) * (dP a * dQ b) := by
      intro i hi
      have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hP_rep i his, hG i his, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases h1 : a ≤ i ∧ i ≤ s - a <;> by_cases h2 : q i b <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  change 0 ≤ (∑ i ∈ Finset.range (s + 1), ((c i : ℤ) : R) * (P i * Q i)) -
    (∑ i ∈ Finset.range (s + 1), ((d i : ℤ) : R) * (P i * (if i = s then Q 0 else Q (i + 1))))
  rw [hswap_sum c Q (fun i b ↦ b ≤ i ∧ i ≤ s - b) hQ_rep,
    hswap_sum d (fun i ↦ if i = s then Q 0 else Q (i + 1))
      (fun i b ↦ if i = s then b ≤ 0 ∧ 0 ≤ s - b else b ≤ i + 1 ∧ i + 1 ≤ s - b) fun i his ↦ by
        by_cases hEq : i = s
        · simp only [hEq, ↓reduceIte]; exact hQ_rep 0 (Nat.zero_le s)
        · simp only [hEq, ↓reduceIte]; exact hQ_rep (i + 1) (by omega),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun a ha ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun b hb ↦ ?_
  have haM : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hbM : b ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hsub :
      ((∑ i ∈ Finset.range (s + 1), if (a ≤ i ∧ i ≤ s - a) ∧ b ≤ i ∧ i ≤ s - b then c i else 0 : ℤ)
          : R) * (dP a * dQ b) -
        ((∑ i ∈ Finset.range (s + 1),
          if (a ≤ i ∧ i ≤ s - a) ∧
              (if i = s then b ≤ 0 ∧ 0 ≤ s - b else b ≤ i + 1 ∧ i + 1 ≤ s - b)
          then d i else 0 : ℤ) : R) * (dP a * dQ b) =
        ((K a b : ℤ) : R) * (dP a * dQ b) := by
    dsimp only [K]; push_cast; ring
  rw [hsub]
  exact mul_nonneg (Int.cast_nonneg (hK_nonneg a haM b hbM))
    (mul_nonneg (hdP_nn a haM) (hdQ_nn b hbM))

/-- Anti-diagonal re-indexing helper for products of binomial convolutions. -/
private lemma sum_choose_mul_eq_sum_diag {R : Type*} [CommRing R] (a b : ℕ → R) (m n : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        ((m.choose i : R) * a i * b (m - i)) * ((n.choose j : R) * a j * b (n - j))) =
      ∑ s ∈ Finset.range (m + n + 1), ∑ i ∈ Finset.range (s + 1),
        ((zChoose m (i : ℤ) * zChoose n ((s : ℤ) - i) : ℤ) : R) *
          ((a i * a (s - i)) *
            (seqZeroExt b ((m : ℤ) - i) * seqZeroExt b ((n : ℤ) - ((s : ℤ) - i)))) := by
  symm
  rw [← Finset.sum_product', Finset.sum_sigma']
  have hbd : ∀ p : Σ _ : ℕ, ℕ, p.2 ≤ p.1 →
      ((zChoose m (p.2 : ℤ) * zChoose n ((p.1 : ℤ) - p.2) : ℤ) : R) *
        ((a p.2 * a (p.1 - p.2)) *
          (seqZeroExt b ((m : ℤ) - p.2) * seqZeroExt b ((n : ℤ) - ((p.1 : ℤ) - p.2)))) ≠ 0 →
      p.2 ≤ m ∧ p.1 - p.2 ≤ n := fun p _ hne ↦
    ⟨by by_contra hgt; exact hne (by simp [zChoose_of_gt m (by omega : (m : ℤ) < p.2)]),
     by by_contra hgt
        exact hne (by simp [zChoose_of_gt n (by omega : (n : ℤ) < (p.1 : ℤ) - p.2)])⟩
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp hne; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have ⟨h1, h2⟩ := hbd p (by omega) hne
    simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq; exact Sigma.ext (by omega) (heq_of_eq heq.1)
  · intro q hq hne; simp only [Finset.mem_product, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_, by simp⟩
    intro hz
    rw [show ((q.1 + q.2 : ℕ) : ℤ) - (q.1 : ℤ) = (q.2 : ℤ) by omega,
      show (m : ℤ) - (q.1 : ℤ) = ((m - q.1 : ℕ) : ℤ) by omega,
      show (n : ℤ) - (q.2 : ℤ) = ((n - q.2 : ℕ) : ℤ) by omega,
      zChoose_natCast, zChoose_natCast, seqZeroExt_natCast, seqZeroExt_natCast,
      Nat.add_sub_cancel_left] at hz
    exact hne (by convert hz using 1; push_cast; ring)
  · intro p hp hne; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have ⟨h1, h2⟩ := hbd p (by omega) hne
    rw [show ((p.1 : ℤ) - (p.2 : ℤ)) = ((p.1 - p.2 : ℕ) : ℤ) by omega,
      show (m : ℤ) - (p.2 : ℤ) = ((m - p.2 : ℕ) : ℤ) by omega,
      show (n : ℤ) - ((p.1 - p.2 : ℕ) : ℤ) = ((n - (p.1 - p.2) : ℕ) : ℤ) by omega,
      zChoose_natCast, zChoose_natCast, seqZeroExt_natCast, seqZeroExt_natCast]
    push_cast; ring

/-- **Walkup's binomial convolution theorem**: binomial convolution preserves discrete
log-concavity and absence of internal zeros over any strictly ordered commutative ring. -/
theorem binomialConvolution_preserves_logConcaveSeq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha : IsLogConcaveSeq a)
    (ha_noz : HasNoInternalZerosSeq a) (hb : IsLogConcaveSeq b)
    (hb_noz : HasNoInternalZerosSeq b) :
    IsLogConcaveSeq (binomialConvolution a b) ∧
      HasNoInternalZerosSeq (binomialConvolution a b) := by
  refine ⟨isLogConcaveSeq_iff.mpr ⟨binomialConvolution_nonneg ha.nonneg hb.nonneg, fun k ↦ ?_⟩,
    hasNoInternalZerosSeq_binomialConvolution ha.nonneg hb.nonneg ha_noz hb_noz⟩
  rw [← sub_nonneg, sq, binomialConvolution_apply, binomialConvolution_apply,
    binomialConvolution_apply, Finset.sum_mul_sum, Finset.sum_mul_sum,
    sum_choose_mul_eq_sum_diag a b (k + 1) (k + 1), sum_choose_mul_eq_sum_diag a b k (k + 2),
    show k + 1 + (k + 1) = 2 * (k + 1) by omega, show k + (k + 2) = 2 * (k + 1) by omega,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  let P : ℕ → R := fun i ↦ a i * a (s - i)
  let Q : ℕ → R := fun i ↦
    seqZeroExt b (((k + 1 : ℕ) : ℤ) - i) * seqZeroExt b (((k + 1 : ℕ) : ℤ) - ((s : ℤ) - i))
  have hP0 : 0 ≤ P 0 := mul_nonneg (ha.nonneg 0) (ha.nonneg (s - 0))
  have hQ0 : 0 ≤ Q 0 :=
    mul_nonneg (seqZeroExt_nonneg hb.nonneg _) (seqZeroExt_nonneg hb.nonneg _)
  have hPmono : ∀ i : ℕ, 2 * (i + 1) ≤ s → P i ≤ P (i + 1) := fun i hi ↦
    ha.mul_le_mul_of_sum_eq ha_noz (i₁ := i) (i₂ := i + 1) (j₂ := s - (i + 1)) (j₁ := s - i)
      (by omega) (by omega) (by omega)
  have hQmono : ∀ i : ℕ, 2 * (i + 1) ≤ s → Q i ≤ Q (i + 1) := fun i hi ↦ by
    dsimp only [Q]
    have h1 := seqZeroExt_mul_sub_one_add_one_le hb hb_noz
      (x := ((k + 1 : ℕ) : ℤ) - ((s : ℤ) - ((i + 1 : ℕ) : ℤ)))
      (y := ((k + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) (by omega)
    rw [show ((k + 1 : ℕ) : ℤ) - ((s : ℤ) - ((i + 1 : ℕ) : ℤ)) - 1 =
        ((k + 1 : ℕ) : ℤ) - ((s : ℤ) - (i : ℤ)) by omega,
      show ((k + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) - (i : ℤ) by omega] at h1
    linarith
  have hPsym : ∀ i ≤ s, P (s - i) = P i := fun i hi ↦ by
    dsimp only [P]; rw [Nat.sub_sub_self hi, mul_comm]
  have hQsym : ∀ i ≤ s, Q (s - i) = Q i := fun i hi ↦ by
    dsimp only [Q]
    rw [show ((s - i : ℕ) : ℤ) = (s : ℤ) - (i : ℤ) by omega,
      show (s : ℤ) - ((s : ℤ) - (i : ℤ)) = (i : ℤ) by ring, mul_comm]
  have hslice := walkup_slice_nonneg k s P Q hP0 hQ0 hPmono hQmono hPsym hQsym
  have hbound_R :
      ∑ i ∈ Finset.range (s + 1),
          ((zChoose k (i : ℤ) * zChoose (k + 2) ((s : ℤ) - i) : ℤ) : R) *
            (P i * (seqZeroExt b ((k : ℤ) - i) *
              seqZeroExt b (((k + 2 : ℕ) : ℤ) - ((s : ℤ) - i)))) ≤
        ∑ i ∈ Finset.range (s + 1),
          ((zChoose k (i : ℤ) * zChoose (k + 2) ((s : ℤ) - i) : ℤ) : R) *
            (P i * (if i = s then Q 0 else Q (i + 1))) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (ha.nonneg _) (ha.nonneg _)))
      (Int.cast_nonneg (mul_nonneg (zChoose_nonneg _ _) (zChoose_nonneg _ _)))
    split_ifs with hEq
    · subst hEq; dsimp only [Q]
      have h1 := seqZeroExt_mul_sub_one_add_one_le hb hb_noz
        (x := ((k + 1 : ℕ) : ℤ) - (i : ℤ)) (y := ((k + 1 : ℕ) : ℤ)) (by omega)
      rw [show ((k + 1 : ℕ) : ℤ) - (i : ℤ) - 1 = (k : ℤ) - (i : ℤ) by omega,
        show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega] at h1
      simpa only [Nat.cast_zero, sub_zero, sub_self, mul_comm] using h1
    · dsimp only [Q]
      rw [show ((k : ℤ) - (i : ℤ)) = ((k + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) by omega,
        show (((k + 2 : ℕ) : ℤ) - ((s : ℤ) - (i : ℤ))) =
          ((k + 1 : ℕ) : ℤ) - ((s : ℤ) - ((i + 1 : ℕ) : ℤ)) by omega]
  change 0 ≤ (∑ i ∈ Finset.range (s + 1),
      ((zChoose (k + 1) (i : ℤ) * zChoose (k + 1) ((s : ℤ) - i) : ℤ) : R) * (P i * Q i)) -
    ∑ i ∈ Finset.range (s + 1),
      ((zChoose k (i : ℤ) * zChoose (k + 2) ((s : ℤ) - i) : ℤ) : R) *
        (P i * (seqZeroExt b ((k : ℤ) - i) * seqZeroExt b (((k + 2 : ℕ) : ℤ) - ((s : ℤ) - i))))
  linarith

/-- Cauchy convolution preserves infinite-order ultra-log-concavity (`ULC(∞)`). -/
theorem cauchyConvolution_preserves_ultraLogConcaveInf {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : ℕ → R} (ha : IsUltraLogConcaveInfSeq a)
    (hb : IsUltraLogConcaveInfSeq b) :
    IsUltraLogConcaveInfSeq (cauchyConvolution a b) := by
  rw [isUltraLogConcaveInfSeq_iff_factorial_mul_logConcave] at ha hb ⊢
  have hbin := binomialConvolution_preserves_logConcaveSeq ha.1 ha.2 hb.1 hb.2
  have heq : binomialConvolution (fun i ↦ (i.factorial : R) * a i)
      (fun j ↦ (j.factorial : R) * b j) = fun n ↦ (n.factorial : R) * cauchyConvolution a b n := by
    funext n
    rw [binomialConvolution_apply, cauchyConvolution_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfac : (n.choose i : R) * (i.factorial : R) * ((n - i).factorial : R) =
      (n.factorial : R) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    calc (n.choose i : R) * ((i.factorial : R) * a i) * (((n - i).factorial : R) * b (n - i))
        = ((n.choose i : R) * (i.factorial : R) * ((n - i).factorial : R)) * (a i * b (n - i)) := by
          ring
      _ = (n.factorial : R) * (a i * b (n - i)) := by rw [hfac]
  rwa [heq] at hbin

/-- Binomial convolution of two finite-order ultra-log-concave sequences is log-concave, has no
internal zeros, and is unimodal on `ℕ`. -/
theorem binomialConvolution_ultraLogConcave_logConcave_unimodal {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {m n : ℕ} {a b : ℕ → R}
    (ha : IsUltraLogConcaveSeq m a) (hb : IsUltraLogConcaveSeq n b) :
    IsLogConcaveSeq (binomialConvolution a b) ∧
      HasNoInternalZerosSeq (binomialConvolution a b) ∧
      IsUnimodalSeq (binomialConvolution a b) := by
  have ⟨halc, hanoz⟩ := ultraLogConcave_implies_logConcave_noInternalZeros ha
  have ⟨hblc, hbnoz⟩ := ultraLogConcave_implies_logConcave_noInternalZeros hb
  have ⟨hlc, hnoz⟩ := binomialConvolution_preserves_logConcaveSeq halc hanoz hblc hbnoz
  exact ⟨hlc, hnoz, unimodal_of_logConcaveSeq_noInternalZeros hlc hnoz fun _ hk ↦
    binomialConvolution_eq_zero_of_support
      (isUltraLogConcaveSeq_iff.mp ha).2.1 (isUltraLogConcaveSeq_iff.mp hb).2.1 hk⟩

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  Polynomial.finsetSum_coeff s f k

/-- Convolving an order-`m` ultra-log-concave sequence with a nonnegative linear factor `(v, u)`
yields an order-`(m + 1)` ultra-log-concave sequence. -/
theorem cauchyConvolution_ultraLogConcave_linear {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} {a : ℕ → R} (ha : IsUltraLogConcaveSeq m a) {u v : R}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsUltraLogConcaveSeq (m + 1)
      (cauchyConvolution a (fun k ↦ if k = 0 then v else if k = 1 then u else 0)) := by
  have ha' := isUltraLogConcaveSeq_iff.mp ha
  let p : R[X] := ∑ i ∈ Finset.range (m + 1), Polynomial.C (a i) * Polynomial.X ^ i
  have hp_coeff : ∀ k, p.coeff k = a k := fun k ↦ by
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k ≤ m
    · rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hbm : b < m + 1 := Finset.mem_range.mp hb; simp [show k ≠ b by omega]]
      exact (ha'.2.1 k (by omega)).symm
  have hp_ulc : p.HasUltraLogConcaveCoeffsAt m :=
    Polynomial.hasUltraLogConcaveCoeffsAt_iff.mpr
      ⟨le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun i hi ↦
          le_trans (Polynomial.degree_C_mul_X_pow_le _ _)
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))),
        fun i ↦ by rw [hp_coeff]; exact ha'.1 _,
        fun _ _ _ hij hjk hi hk ↦ by
          simp only [hp_coeff] at hi hk ⊢
          exact (hasNoInternalZerosSeq_iff.mp ha'.2.2.1) hij hjk hi hk,
        fun k hk ↦ by simp only [hp_coeff]; exact ha'.2.2.2 k hk⟩
  have hmul := Polynomial.hasUltraLogConcaveCoeffsAt_iff.mp (hp_ulc.mul_linear hu hv)
  have hcoeff_eq : ((Polynomial.C u * Polynomial.X + Polynomial.C v) * p).coeff =
      cauchyConvolution a (fun k ↦ if k = 0 then v else if k = 1 then u else 0) := by
    funext k
    rw [cauchyConvolution_apply, add_mul, mul_assoc]
    rcases k with _ | k
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero,
        zero_add, Polynomial.coeff_C_mul, hp_coeff, Finset.sum_range_one]; simp [mul_comm]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_zero fun i hi ↦ by
          have hik : i < k := Finset.mem_range.mp hi
          simp [show k + 1 - i ≠ 0 by omega, show k + 1 - i ≠ 1 by omega],
        zero_add, show k + 1 - k = 1 by omega, show k + 1 - (k + 1) = 0 by omega,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, hp_coeff, hp_coeff]
      simp only [one_ne_zero, ↓reduceIte]; ring
  rw [← hcoeff_eq, isUltraLogConcaveSeq_iff_fin]
  refine ⟨fun k ↦ ?_, fun k hk ↦ Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hmul.1 (WithBot.coe_lt_coe.mpr hk)), hmul.2.2.1, hmul.2.2.2⟩
  by_cases hkm : k ≤ m + 1
  · exact hmul.2.1 ⟨k, by omega⟩
  · rw [Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hmul.1 (WithBot.coe_lt_coe.mpr (by omega : m + 1 < k)))]

/-- Cauchy convolution of an order-`m` ultra-log-concave sequence with the `n`-th binomial row
`k ↦ (n.choose k : R)` is ultra-log-concave of order `m + n`. -/
theorem cauchyConvolution_ultraLogConcave_choose {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (n : ℕ) {a : ℕ → R} (ha : IsUltraLogConcaveSeq m a) :
    IsUltraLogConcaveSeq (m + n) (cauchyConvolution a (fun k ↦ (n.choose k : R))) := by
  induction n with
  | zero =>
    have heq : cauchyConvolution a (fun k ↦ ((0 : ℕ).choose k : R)) = a := by
      funext k
      rw [cauchyConvolution_apply, Finset.sum_range_succ,
        Finset.sum_eq_zero fun i hi ↦ by
          have hik : i < k := Finset.mem_range.mp hi
          simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k - i)]]; simp
    simpa [heq] using ha
  | succ n ih =>
    have hstep := cauchyConvolution_ultraLogConcave_linear ih (u := 1) (v := 1)
      zero_le_one zero_le_one
    have heq : cauchyConvolution (cauchyConvolution a (fun k ↦ (n.choose k : R)))
        (fun k ↦ if k = 0 then (1 : R) else if k = 1 then 1 else 0) =
        cauchyConvolution a (fun k ↦ ((n + 1).choose k : R)) := by
      funext k
      rcases k with _ | k
      · simp
      · rw [cauchyConvolution_apply, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_eq_zero fun i hi ↦ by
            have hik : i < k := Finset.mem_range.mp hi
            simp [show k + 1 - i ≠ 0 by omega, show k + 1 - i ≠ 1 by omega],
          zero_add, show k + 1 - k = 1 by omega, show k + 1 - (k + 1) = 0 by omega]
        simp only [one_ne_zero, ↓reduceIte, mul_one, cauchyConvolution_apply]
        rw [Finset.sum_range_succ (fun i ↦ a i * ((n + 1).choose (k + 1 - i) : R)),
          Finset.sum_range_succ (fun i ↦ a i * (n.choose (k + 1 - i) : R))]
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [← add_assoc, add_comm (∑ i ∈ Finset.range (k + 1), a i * (n.choose (k - i) : R)),
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 1 - i = (k - i) + 1 by omega, Nat.choose_succ_succ]; push_cast; ring
    simpa [Nat.add_assoc, heq] using hstep

/-! ### 3. Stirling Number Rows (First Kind and Harper's Second-Kind Theorem) -/

/-- Row generating polynomial for unsigned Stirling numbers of the first kind:
`stirlingFirstPoly n = ∏ i ∈ range n, (X + C (i : ℝ))`. -/
noncomputable def stirlingFirstPoly (n : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℝ))

/-- Definitional unfolding of `stirlingFirstPoly`. -/
lemma stirlingFirstPoly_def (n : ℕ) :
    stirlingFirstPoly n = ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℝ)) := by rfl

/-- Coefficients of `stirlingFirstPoly n` are the unsigned Stirling numbers of the first kind. -/
theorem coeff_stirlingFirstPoly (n k : ℕ) :
    (stirlingFirstPoly n).coeff k = (Nat.stirlingFirst n k : ℝ) := by
  induction n generalizing k with
  | zero =>
    rw [stirlingFirstPoly_def, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    rcases k with _ | k <;> simp
  | succ n ih =>
    rw [stirlingFirstPoly_def, Finset.prod_range_succ, ← stirlingFirstPoly_def, mul_add]
    rcases k with _ | k
    · simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
        Polynomial.coeff_mul_C, ih 0, zero_add]
      rcases n with _ | n <;> simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, ih k, ih (k + 1), Nat.stirlingFirst_succ_succ]
      push_cast; ring

/-- `stirlingFirstPoly n` splits over `ℝ`. -/
theorem stirlingFirstPoly_splits (n : ℕ) : (stirlingFirstPoly n).Splits := by
  rw [stirlingFirstPoly_def]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_add_C (i : ℝ)

/-- Degree bound for `stirlingFirstPoly n`. -/
theorem natDegree_stirlingFirstPoly_le (n : ℕ) : (stirlingFirstPoly n).natDegree ≤ n := by
  rw [stirlingFirstPoly_def]
  exact le_trans (Polynomial.natDegree_prod_le (Finset.range n) _)
    (by simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, le_rfl])

/-- The `n`-th row of unsigned Stirling numbers of the first kind is ultra-log-concave of order `n`
over any strictly ordered commutative semiring. -/
theorem isUltraLogConcaveSeq_stirlingFirst {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    IsUltraLogConcaveSeq n (fun k ↦ (Nat.stirlingFirst n k : R)) := by
  have hreal : IsUltraLogConcaveSeq n (fun k ↦ (Nat.stirlingFirst n k : ℝ)) := by
    have h := newton_realRooted_ultraLogConcave (stirlingFirstPoly_splits n)
      (fun k ↦ by rw [coeff_stirlingFirstPoly]; exact Nat.cast_nonneg _)
      (natDegree_stirlingFirstPoly_le n)
    rwa [show (stirlingFirstPoly n).coeff = fun k ↦ (Nat.stirlingFirst n k : ℝ) from
      funext (coeff_stirlingFirstPoly n)] at h
  exact (isUltraLogConcaveSeq_natCast_iff (R := R) n (Nat.stirlingFirst n)).mpr
    ((isUltraLogConcaveSeq_natCast_iff (R := ℝ) n (Nat.stirlingFirst n)).mp hreal)

/-- Row generating polynomial for Stirling numbers of the second kind (Touchard/Bell polynomial):
`stirlingSecondPoly n = ∑ k ∈ range (n + 1), C (S(n, k) : ℝ) * X ^ k`. -/
noncomputable def stirlingSecondPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.stirlingSecond n k : ℝ) * Polynomial.X ^ k

/-- Definitional unfolding of `stirlingSecondPoly`. -/
lemma stirlingSecondPoly_def (n : ℕ) :
    stirlingSecondPoly n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n k : ℝ) * Polynomial.X ^ k := by rfl

/-- Coefficients of `stirlingSecondPoly n` are the Stirling numbers of the second kind. -/
theorem coeff_stirlingSecondPoly (n k : ℕ) :
    (stirlingSecondPoly n).coeff k = (Nat.stirlingSecond n k : ℝ) := by
  rw [stirlingSecondPoly_def, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      have hbn : b < n + 1 := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]]
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]

/-- Differential recurrence `B_{n+1}(X) = X * (B_n(X) + B_n'(X))` for Touchard/Stirling-2
polynomials. -/
theorem stirlingSecondPoly_succ (n : ℕ) :
    stirlingSecondPoly (n + 1) =
      Polynomial.X * (stirlingSecondPoly n + (stirlingSecondPoly n).derivative) := by
  ext k
  rw [coeff_stirlingSecondPoly]
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_derivative,
      coeff_stirlingSecondPoly, coeff_stirlingSecondPoly, Nat.stirlingSecond_succ_succ]
    push_cast; ring

/-- Degree and monicity of `stirlingSecondPoly n`. -/
private lemma stirlingSecondPoly_monic_natDegree (n : ℕ) :
    (stirlingSecondPoly n).Monic ∧ (stirlingSecondPoly n).natDegree = n := by
  have hle : (stirlingSecondPoly n).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_stirlingSecondPoly, Nat.stirlingSecond_eq_zero_of_lt hk, Nat.cast_zero]
  have hc : (stirlingSecondPoly n).coeff n = 1 := by
    rw [coeff_stirlingSecondPoly, Nat.stirlingSecond_self, Nat.cast_one]
  have hdeg : (stirlingSecondPoly n).natDegree = n :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc], hdeg⟩

/-- Rolle + IVT interlacing step for Harper's theorem: if a monic degree-`n` polynomial
`p : ℝ[X]` (`n ≥ 1`) has `n` strictly increasing roots `r_0 < ... < r_{n-1}`, then
`p + p.derivative` has `n` strictly increasing roots `c_0 < r_0 < c_1 < ... < c_{n-1} < r_{n-1}`. -/
private theorem exists_interlacing_roots_add_derivative {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = n) (r : Fin n → ℝ) (hmono : StrictMono r)
    (hroots : ∀ i : Fin n, p.eval (r i) = 0) :
    ∃ c : Fin n → ℝ, StrictMono c ∧
      (∀ i : Fin n, (p + p.derivative).eval (c i) = 0) ∧
      c ⟨0, hn⟩ < r ⟨0, hn⟩ ∧
      (∀ (i : ℕ) (hi : i + 1 < n), r ⟨i, by omega⟩ < c ⟨i + 1, hi⟩ ∧
        c ⟨i + 1, hi⟩ < r ⟨i + 1, hi⟩) := by
  have hp0 : p ≠ 0 := hmonic.ne_zero
  -- Interior roots via Rolle's theorem applied to `x ↦ exp x * p(x)`
  let f : ℝ → ℝ := fun x ↦ Real.exp x * p.eval x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x * (p + p.derivative).eval x) x := fun x ↦ by
    have h1 := (Real.hasDerivAt_exp x).mul (p.hasDerivAt x)
    convert h1 using 1; rw [Polynomial.eval_add]; ring
  have hex_mid : ∀ (i : ℕ) (hi : i + 1 < n),
      ∃ c : ℝ, r ⟨i, by omega⟩ < c ∧ c < r ⟨i + 1, hi⟩ ∧ (p + p.derivative).eval c = 0 := by
    intro i hi
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero
      (hmono (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i))
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt) (by simp [f, hroots])
    have h0 : Real.exp c * (p + p.derivative).eval c = 0 := by rw [← (hf_deriv c).deriv, hderiv]
    exact ⟨c, hc.1, hc.2, (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero c)⟩
  -- Leftmost root `c₀ < r 0` via IVT on the logarithmic derivative `1 + ∑ j, 1 / (x - r j)`
  have hcard_img : (Finset.univ.image r).val.card = n := by
    change (Finset.univ.image r).card = n
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  have hroots_eq : p.roots = (Finset.univ.image r).val := by
    have hsub : (Finset.univ.image r).val ≤ p.roots :=
      (Multiset.le_iff_subset (Finset.univ.image r).nodup).mpr fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
        exact (Polynomial.mem_roots hp0).mpr (hroots i)
    have hcard_le : p.roots.card ≤ n := le_trans (Polynomial.card_roots' p) hdeg.le
    exact (Multiset.eq_of_le_of_card_le hsub (by omega)).symm
  have hsplits : p.Splits := by rw [Polynomial.splits_iff_card_roots, hroots_eq, hdeg, hcard_img]
  let g : ℝ → ℝ := fun x ↦ 1 + ∑ j : Fin n, 1 / (x - r j)
  have hex_left : ∃ c₀ : ℝ, c₀ < r ⟨0, hn⟩ ∧ (p + p.derivative).eval c₀ = 0 := by
    let xL : ℝ := r ⟨0, hn⟩ - ((n : ℝ) + 1)
    let xR : ℝ := r ⟨0, hn⟩ - 1 / 2
    have hxLR : xL ≤ xR := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [xL, xR]; linarith
    have hne_Icc : ∀ x ∈ Set.Icc xL xR, ∀ j : Fin n, x ≠ r j := fun x hx j ↦ by
      have hr0 : r ⟨0, hn⟩ ≤ r j := hmono.monotone (Nat.zero_le j.val)
      have hx2 : x ≤ r ⟨0, hn⟩ - 1 / 2 := hx.2
      linarith
    have hg_cont : ContinuousOn g (Set.Icc xL xR) := by
      have hsum : ∀ S : Finset (Fin n),
          ContinuousOn (fun x ↦ ∑ j ∈ S, 1 / (x - r j)) (Set.Icc xL xR) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert j s hj ih =>
          have h1 : ContinuousOn (fun x ↦ 1 / (x - r j)) (Set.Icc xL xR) :=
            continuousOn_const.div (continuousOn_id.sub continuousOn_const)
              fun x hx ↦ sub_ne_zero.mpr (hne_Icc x hx j)
          exact (h1.add ih).congr fun x _ ↦ by simp [Finset.sum_insert hj]
      exact (continuousOn_const.add (hsum Finset.univ)).congr fun x _ ↦ rfl
    have hposL : 0 < g xL := by
      have hpos_d : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsum : ∑ _j : Fin n, (-(1 / ((n : ℝ) + 1))) ≤ ∑ j : Fin n, 1 / (xL - r j) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hr0 : r ⟨0, hn⟩ ≤ r j := hmono.monotone (Nat.zero_le j.val)
          have hle : 1 / (-(xL - r j)) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le hpos_d (by dsimp only [xL]; linarith)
          rw [show 1 / (xL - r j) = -(1 / (-(xL - r j))) by rw [div_neg, neg_neg]]; linarith
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hlt1 : (n : ℝ) * (1 / ((n : ℝ) + 1)) < 1 := by
        rw [mul_one_div, div_lt_one hpos_d]; linarith
      dsimp only [g]; linarith
    have hnegR : g xR < 0 := by
      have h0_val : 1 / (xR - r ⟨0, hn⟩) = -2 := by dsimp only [xR]; norm_num
      have hsum : ∑ j : Fin n, 1 / (xR - r j) ≤ 1 / (xR - r ⟨0, hn⟩) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
        have hle0 : ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, 1 / (xR - r j) ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ by
            have hr0 : r ⟨0, hn⟩ ≤ r j := hmono.monotone (Nat.zero_le j.val)
            exact le_of_lt (div_neg_of_pos_of_neg one_pos (by dsimp only [xR]; linarith))
        linarith
      dsimp only [g]; linarith
    obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ :=
      intermediate_value_Icc' hxLR hg_cont ⟨le_of_lt hnegR, le_of_lt hposL⟩
    have hc₀_le : c₀ ≤ r ⟨0, hn⟩ - 1 / 2 := hc₀_mem.2
    have hne0 : p.eval c₀ ≠ 0 := fun h0 ↦ by
      have hmem : c₀ ∈ p.roots := (Polynomial.mem_roots hp0).mpr h0
      rw [hroots_eq] at hmem
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hmem)
      exact hne_Icc _ hc₀_mem j rfl
    have hsum_eq : (p.roots.map fun z ↦ 1 / (c₀ - z)).sum = ∑ j : Fin n, 1 / (c₀ - r j) := by
      rw [hroots_eq]
      change ∑ z ∈ Finset.univ.image r, (1 / (c₀ - z)) = ∑ j : Fin n, 1 / (c₀ - r j)
      rw [Finset.sum_image (fun a _ b _ h ↦ hmono.injective h)]
    refine ⟨c₀, by linarith, ?_⟩
    rw [Polynomial.eval_add, hsplits.eval_derivative_eq_eval_mul_sum hne0, hsum_eq,
      show p.eval c₀ + p.eval c₀ * ∑ j : Fin n, 1 / (c₀ - r j) = p.eval c₀ * g c₀ by
        dsimp only [g]; ring, hc₀_eq, mul_zero]
  classical
  let c : Fin n → ℝ := fun j ↦
    if h0 : j.val = 0 then Classical.choose hex_left
    else Classical.choose (hex_mid (j.val - 1) (by omega))
  have hc0 : c ⟨0, hn⟩ < r ⟨0, hn⟩ ∧ (p + p.derivative).eval (c ⟨0, hn⟩) = 0 := by
    simpa [c] using Classical.choose_spec hex_left
  have hcmid : ∀ (i : ℕ) (hi : i + 1 < n),
      r ⟨i, by omega⟩ < c ⟨i + 1, hi⟩ ∧ c ⟨i + 1, hi⟩ < r ⟨i + 1, hi⟩ ∧
        (p + p.derivative).eval (c ⟨i + 1, hi⟩) = 0 := fun i hi ↦ by
    simpa [c, Nat.succ_ne_zero i] using Classical.choose_spec (hex_mid i hi)
  refine ⟨c, ?_, fun ⟨vj, hj⟩ ↦ by rcases vj with _ | vj; exacts [hc0.2, (hcmid vj hj).2.2],
    hc0.1, fun i hi ↦ ⟨(hcmid i hi).1, (hcmid i hi).2.1⟩⟩
  intro ⟨va, ha⟩ ⟨vb, hb⟩ hab
  have hcb : c ⟨va, ha⟩ < r ⟨va, ha⟩ := by
    rcases va with _ | va
    exacts [hc0.1, (hcmid va ha).2.1]
  rcases vb with _ | vb
  · exact absurd hab (Nat.not_lt_zero _)
  · exact lt_trans hcb (lt_of_le_of_lt (hmono.monotone (show va ≤ vb by
      change va < vb + 1 at hab; omega)) (hcmid vb hb).1)

/-- **Harper's theorem (1967)**: for every `n ≥ 1`, the Stirling second-kind generating polynomial
`stirlingSecondPoly n` has `n` distinct real roots in `(-∞, 0]` (with largest root `0`). -/
private theorem stirlingSecondPoly_has_distinct_nonpos_roots :
    ∀ (n : ℕ) (hn : 1 ≤ n),
      ∃ r : Fin n → ℝ, StrictMono r ∧ r ⟨n - 1, by omega⟩ = 0 ∧
        ∀ i : Fin n, (stirlingSecondPoly n).eval (r i) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, fun a b h ↦ by omega, rfl, fun _ ↦ ?_⟩
    have h1 : stirlingSecondPoly 1 = Polynomial.X := by
      ext k; rw [coeff_stirlingSecondPoly, Polynomial.coeff_X]
      rcases k with _ | _ | k <;> simp [Nat.stirlingSecond]
    simp [h1]
  | succ m ih =>
    obtain ⟨r, hmono, hlast, hroots⟩ := ih (by omega)
    have ⟨hmonic, hdeg⟩ := stirlingSecondPoly_monic_natDegree (m + 1)
    obtain ⟨c, hc_mono, hc_roots, hc0_lt, hc_mid⟩ :=
      exists_interlacing_roots_add_derivative (by omega : 1 ≤ m + 1) hmonic hdeg r hmono hroots
    let r' : Fin (m + 2) → ℝ := fun j ↦ if h : j.val < m + 1 then c ⟨j.val, h⟩ else 0
    have hc_neg : ∀ j : Fin (m + 1), c j < 0 := fun ⟨vj, hj⟩ ↦
      lt_of_lt_of_le (by rcases vj with _ | vj; exacts [hc0_lt, (hc_mid vj hj).2])
        ((hmono.monotone (show vj ≤ m + 1 - 1 by omega)).trans_eq hlast)
    refine ⟨r', fun a b hab ↦ ?_, by simp [r'], fun j ↦ ?_⟩
    · dsimp only [r']; split_ifs with ha hb hb
      · exact hc_mono hab
      · exact hc_neg ⟨a.val, ha⟩
      · omega
      · omega
    · rw [stirlingSecondPoly_succ, Polynomial.eval_mul, Polynomial.eval_X]; dsimp only [r']
      split_ifs with hj
      · rw [hc_roots ⟨j.val, hj⟩, mul_zero]
      · simp

/-- **Harper's real-rootedness theorem**: for every `n : ℕ`, the Touchard/Stirling-2 polynomial
`stirlingSecondPoly n` splits over `ℝ`. -/
theorem stirlingSecondPoly_splits (n : ℕ) : (stirlingSecondPoly n).Splits := by
  rcases n with _ | n
  · have h0 : stirlingSecondPoly 0 = 1 := by
      ext k; rw [coeff_stirlingSecondPoly, Polynomial.coeff_one]
      rcases k with _ | k <;> simp [Nat.stirlingSecond]
    rw [h0]; exact Polynomial.Splits.one
  · obtain ⟨r, hmono, _, hroots⟩ := stirlingSecondPoly_has_distinct_nonpos_roots (n + 1) (by omega)
    have ⟨hmonic, hdeg⟩ := stirlingSecondPoly_monic_natDegree (n + 1)
    have hsub : (Finset.univ.image r).val ≤ (stirlingSecondPoly (n + 1)).roots :=
      (Multiset.le_iff_subset (Finset.univ.image r).nodup).mpr fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
        exact (Polynomial.mem_roots hmonic.ne_zero).mpr (hroots i)
    have hcard_ge : n + 1 ≤ (stirlingSecondPoly (n + 1)).roots.card := by
      have h1 := Multiset.card_le_card hsub
      have h2 : (Finset.univ.image r).val.card = n + 1 := by
        change (Finset.univ.image r).card = n + 1
        rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_le : (stirlingSecondPoly (n + 1)).roots.card ≤ n + 1 :=
      le_trans (Polynomial.card_roots' (stirlingSecondPoly (n + 1))) hdeg.le
    rw [Polynomial.splits_iff_card_roots, hdeg]; omega

/-- **Harper–Newton theorem for Stirling numbers of the second kind**: the `n`-th row
`k ↦ (Nat.stirlingSecond n k : R)` is ultra-log-concave of order `n` over any strictly ordered
commutative semiring. -/
theorem isUltraLogConcaveSeq_stirlingSecond {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) :
    IsUltraLogConcaveSeq n (fun k ↦ (Nat.stirlingSecond n k : R)) := by
  have hreal : IsUltraLogConcaveSeq n (fun k ↦ (Nat.stirlingSecond n k : ℝ)) := by
    have ⟨_, hdeg⟩ := stirlingSecondPoly_monic_natDegree n
    have h := newton_realRooted_ultraLogConcave (stirlingSecondPoly_splits n)
      (fun k ↦ by rw [coeff_stirlingSecondPoly]; exact Nat.cast_nonneg _) hdeg.le
    rwa [show (stirlingSecondPoly n).coeff = fun k ↦ (Nat.stirlingSecond n k : ℝ) from
      funext (coeff_stirlingSecondPoly n)] at h
  exact (isUltraLogConcaveSeq_natCast_iff (R := R) n (Nat.stirlingSecond n)).mpr
    ((isUltraLogConcaveSeq_natCast_iff (R := ℝ) n (Nat.stirlingSecond n)).mp hreal)

/-- Absence of internal zeros for `2`-associated Stirling numbers of the first kind (via
`PaperLib.Combinatorics.Enumerative.AssociatedStirling`). -/
theorem hasNoInternalZerosSeq_stirlingFirstAssoc2 (n : ℕ) :
    HasNoInternalZerosSeq (fun k ↦ Nat.stirlingFirstAssoc2 n k) :=
  hasNoInternalZerosSeq_iff.mpr fun _ _ _ hij hjk hi hk ↦ by
    rw [Nat.stirlingFirstAssoc2_pos_iff] at hi hk ⊢; omega

/-- Absence of internal zeros for `2`-associated Stirling numbers of the second kind (via
`PaperLib.Combinatorics.Enumerative.AssociatedStirling`). -/
theorem hasNoInternalZerosSeq_stirlingSecondAssoc2 (n : ℕ) :
    HasNoInternalZerosSeq (fun k ↦ Nat.stirlingSecondAssoc2 n k) :=
  hasNoInternalZerosSeq_iff.mpr fun _ _ _ hij hjk hi hk ↦ by
    rw [Nat.stirlingSecondAssoc2_pos_iff] at hi hk ⊢; omega

/-! ### 4. Ballot Rows and Catalan Diagonal Contrast -/

/-- Exact total-votes ballot identity from `PaperLib.Combinatorics.Enumerative.Ballot`:
for `1 ≤ N` and all `q : ℕ`, `N * |(ballotSequences (N - q) q)| = (N - 2 * q) * N.choose q`. -/
theorem mul_card_ballotSequences_total {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    N * (Combinatorics.ballotSequences (N - q) q).card = (N - 2 * q) * N.choose q := by
  by_cases hlt : 2 * q < N
  · have h := Combinatorics.mul_card_ballotSequences (by omega : q < N - q)
    simpa [show (N - q) + q = N by omega, show (N - q) - q = N - 2 * q by omega] using h
  · rw [Combinatorics.ballotSequences_eq_empty_of_le (by omega) (by omega), Finset.card_empty,
      mul_zero, show N - 2 * q = 0 by omega, zero_mul]

/-- The truncated linear sequence `q ↦ N - 2 * q` is log-concave with no internal zeros in `ℕ`. -/
private lemma isLogConcaveSeq_sub_two_mul (N : ℕ) :
    IsLogConcaveSeq (fun q : ℕ ↦ N - 2 * q) ∧ HasNoInternalZerosSeq (fun q : ℕ ↦ N - 2 * q) := by
  refine ⟨isLogConcaveSeq_iff.mpr ⟨fun _ ↦ Nat.zero_le _, fun q ↦ ?_⟩,
    hasNoInternalZerosSeq_iff.mpr fun _ _ _ _ _ _ _ ↦ by omega⟩
  by_cases h : 2 * (q + 2) ≤ N
  · rw [show N - 2 * q = (N - 2 * (q + 2)) + 4 by omega,
      show N - 2 * (q + 1) = (N - 2 * (q + 2)) + 2 by omega, sq]; nlinarith
  · simp [show N - 2 * (q + 2) = 0 by omega]

/-- Every total-votes ballot row `q ↦ |(ballotSequences (N - q) q)|` (`1 ≤ N`) is ultra-log-concave
of order `N` over any strictly ordered commutative semiring. -/
theorem isUltraLogConcaveSeq_ballotRow {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {N : ℕ} (hN : 1 ≤ N) :
    IsUltraLogConcaveSeq N (fun q : ℕ ↦ ((Combinatorics.ballotSequences (N - q) q).card : R)) := by
  set b : ℕ → ℕ := fun q ↦ (Combinatorics.ballotSequences (N - q) q).card
  have hnat : IsUltraLogConcaveSeq N b := by
    have hlin := isLogConcaveSeq_sub_two_mul N
    have hscaled : IsUltraLogConcaveSeq N (fun q ↦ N * b q) := by
      have hprod := (isUltraLogConcaveSeq_choose (R := ℕ) N).mul_logConcave hlin.1 hlin.2
      simp only [Nat.cast_id] at hprod
      rwa [show (fun q ↦ N.choose q * (N - 2 * q)) = fun q ↦ N * b q from
        funext fun q ↦ by rw [mul_card_ballotSequences_total hN q, mul_comm]] at hprod
    have hsc := isUltraLogConcaveSeq_iff.mp hscaled
    refine isUltraLogConcaveSeq_iff.mpr ⟨fun _ ↦ Nat.zero_le _,
      fun q hq ↦ (mul_eq_zero.mp (hsc.2.1 q hq)).resolve_left (by omega),
      hasNoInternalZerosSeq_iff.mpr fun _ _ _ hij hjk hi hk ↦
        Nat.pos_of_mul_pos_left ((hasNoInternalZerosSeq_iff.mp hsc.2.2.1) hij hjk
          (Nat.mul_pos hN hi) (Nat.mul_pos hN hk)),
      fun q hq ↦ Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < N ^ 2)⟩
    calc N ^ 2 * (N.choose (q + 1) ^ 2 * (b q * b (q + 2)))
        = N.choose (q + 1) ^ 2 * ((N * b q) * (N * b (q + 2))) := by ring
      _ ≤ N.choose q * N.choose (q + 2) * (N * b (q + 1)) ^ 2 := hsc.2.2.2 q hq
      _ = N ^ 2 * (N.choose q * N.choose (q + 2) * b (q + 1) ^ 2) := by ring
  exact (isUltraLogConcaveSeq_natCast_iff (R := R) N b).mpr hnat

/-- Fixed-winner ballot row `q ↦ |(ballotSequences p q)|` is log-concave with no internal zeros
over any strictly ordered commutative semiring. -/
theorem isLogConcaveSeq_ballotFixedWinner {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : ℕ) :
    IsLogConcaveSeq (fun q : ℕ ↦ ((Combinatorics.ballotSequences p q).card : R)) ∧
      HasNoInternalZerosSeq (fun q : ℕ ↦ ((Combinatorics.ballotSequences p q).card : R)) := by
  have hnat_lc : IsLogConcaveSeq (fun q : ℕ ↦ (Combinatorics.ballotSequences p q).card) := by
    refine isLogConcaveSeq_iff.mpr ⟨fun _ ↦ Nat.zero_le _, fun q ↦ ?_⟩
    by_cases hlt : q + 2 < p
    · have h0 := Combinatorics.mul_card_ballotSequences (by omega : q < p)
      have h1 := Combinatorics.mul_card_ballotSequences (by omega : q + 1 < p)
      have h2 := Combinatorics.mul_card_ballotSequences (by omega : q + 2 < p)
      set b0 := (Combinatorics.ballotSequences p q).card
      set b1 := (Combinatorics.ballotSequences p (q + 1)).card
      set b2 := (Combinatorics.ballotSequences p (q + 2)).card
      have hc1 : (q + 1) * (p + (q + 1)).choose (q + 1) = (p + q + 1) * (p + q).choose q := by
        simpa [Nat.add_assoc, Nat.mul_comm] using (Nat.add_one_mul_choose_eq (p + q) q).symm
      have hc2 : (q + 2) * (p + (q + 2)).choose (q + 2) =
          (p + q + 2) * (p + (q + 1)).choose (q + 1) := by
        simpa [Nat.add_assoc, Nat.mul_comm] using
          (Nat.add_one_mul_choose_eq (p + q + 1) (q + 1)).symm
      have h1' : (p + q + 1) * b1 = (p - (q + 1)) * (p + (q + 1)).choose (q + 1) := by
        simpa [Nat.add_assoc] using h1
      let F := (p + q) * (p + (q + 2)) * (q + 2) * (p + q + 1) ^ 2
      have hL : F * (b0 * b2) = ((p - q) * (p - (q + 2)) * (q + 1) * (p + q + 2) * (p + q + 1)) *
          ((p + (q + 1)).choose (q + 1)) ^ 2 := by
        calc F * (b0 * b2)
            = ((p + q) * b0) * ((p + (q + 2)) * b2) * (q + 2) * (p + q + 1) ^ 2 := by
              dsimp only [F]; ring
          _ = (p - q) * (p - (q + 2)) * ((p + q + 1) * (p + q).choose q) *
                ((q + 2) * (p + (q + 2)).choose (q + 2)) * (p + q + 1) := by rw [h0, h2]; ring
          _ = ((p - q) * (p - (q + 2)) * (q + 1) * (p + q + 2) * (p + q + 1)) *
                ((p + (q + 1)).choose (q + 1)) ^ 2 := by rw [← hc1, hc2]; ring
      have hR : F * b1 ^ 2 = ((p - (q + 1)) ^ 2 * (p + q) * (p + (q + 2)) * (q + 2)) *
          ((p + (q + 1)).choose (q + 1)) ^ 2 := by
        calc F * b1 ^ 2 = (p + q) * (p + (q + 2)) * (q + 2) * ((p + q + 1) * b1) ^ 2 := by
              dsimp only [F]; ring
          _ = ((p - (q + 1)) ^ 2 * (p + q) * (p + (q + 2)) * (q + 2)) *
                ((p + (q + 1)).choose (q + 1)) ^ 2 := by rw [h1']; ring
      have hcoef : (p - q) * (p - (q + 2)) * (q + 1) * (p + q + 2) * (p + q + 1) ≤
          (p - (q + 1)) ^ 2 * (p + q) * (p + (q + 2)) * (q + 2) := by
        set d := p - (q + 2)
        rw [show p - q = d + 2 by omega, show p - (q + 1) = d + 1 by omega,
          show p = q + d + 2 by omega]
        have hC := Nat.mul_le_mul_right (q + d + 2 + q + 2)
          (Nat.mul_le_mul (by nlinarith : (d + 2) * d ≤ (d + 1) ^ 2)
            (by nlinarith : (q + 1) * (q + d + 2 + q + 1) ≤ (q + d + 2 + q) * (q + 2)))
        linarith
      exact Nat.le_of_mul_le_mul_left (by rw [hL, hR]; exact Nat.mul_le_mul_right _ hcoef)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by positivity))
    · rw [Combinatorics.ballotSequences_eq_empty_of_le (p := p) (q := q + 2) (by omega) (by omega),
        Finset.card_empty, mul_zero]; exact Nat.zero_le _
  have hnat_noz : HasNoInternalZerosSeq (fun q : ℕ ↦ (Combinatorics.ballotSequences p q).card) :=
    hasNoInternalZerosSeq_iff.mpr fun _ j k hij hjk _ hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rwa [show j = 0 by omega]
      · have hkp : k < p := by
          by_contra hge
          rw [Combinatorics.ballotSequences_eq_empty_of_le (by omega) (by omega),
            Finset.card_empty] at hk; omega
        exact Finset.card_pos.mpr (Combinatorics.ballotSequences_nonempty (by omega : j < p))
  exact ⟨(isLogConcaveSeq_natCast_iff (R := R) _).mpr hnat_lc,
    (hasNoInternalZerosSeq_natCast_iff (R := R) _).mpr hnat_noz⟩

/-- Sharpness contrast: the Catalan diagonal `d ↦ |(ballotSequences (d + 1) d)| = catalan d` is
strictly log-convex and therefore NOT log-concave. -/
theorem not_isLogConcaveSeq_catalan_diagonal :
    ¬ IsLogConcaveSeq (fun d : ℕ ↦ (Combinatorics.ballotSequences (d + 1) d).card) ∧
      ¬ IsLogConcaveSeq catalan := by
  have hcat : ¬ IsLogConcaveSeq catalan := fun h ↦ by
    have h0 := h.sq_ge 0
    have hc1 : catalan 1 = 1 := by simp [catalan_succ, catalan_zero]
    have hc2 : catalan 2 = 2 := by
      rw [catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ catalan i * catalan j) 1]
      simp [Finset.sum_range_succ, catalan_zero, hc1]
    rw [catalan_zero, hc1, hc2] at h0; norm_num at h0
  refine ⟨?_, hcat⟩
  rwa [show (fun d : ℕ ↦ (Combinatorics.ballotSequences (d + 1) d).card) = catalan from
    funext Combinatorics.card_ballotSequences_succ_self]

/-! ### 5. Unified Binomial, Stirling, and Ballot Bridge Theorem and Witnesses -/

/-- **Unified enumerative log-concavity and unimodality bridge**: for any strictly ordered
commutative semiring `R`, parameters `n, p : ℕ`, and `1 ≤ N`, the binomial row `n.choose`,
unsigned Stirling first-kind row `Nat.stirlingFirst n`, Stirling second-kind row
`Nat.stirlingSecond n`, and total-votes ballot row `|(ballotSequences (N - ·) ·)|` are all
ultra-log-concave, log-concave with no internal zeros, and unimodal on `ℕ`, and the fixed-winner
ballot row `|(ballotSequences p ·)|` is log-concave with no internal zeros and unimodal on `ℕ`. -/
theorem binomial_stirling_ballot_logConcave_bridge {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n p : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (IsUltraLogConcaveSeq n (fun k ↦ (n.choose k : R)) ∧
      IsLogConcaveSeq (fun k ↦ (n.choose k : R)) ∧
      IsUnimodalSeq (fun k ↦ (n.choose k : R))) ∧
    (IsUltraLogConcaveSeq n (fun k ↦ (Nat.stirlingFirst n k : R)) ∧
      IsLogConcaveSeq (fun k ↦ (Nat.stirlingFirst n k : R)) ∧
      IsUnimodalSeq (fun k ↦ (Nat.stirlingFirst n k : R))) ∧
    (IsUltraLogConcaveSeq n (fun k ↦ (Nat.stirlingSecond n k : R)) ∧
      IsLogConcaveSeq (fun k ↦ (Nat.stirlingSecond n k : R)) ∧
      IsUnimodalSeq (fun k ↦ (Nat.stirlingSecond n k : R))) ∧
    (IsUltraLogConcaveSeq N (fun q ↦ ((Combinatorics.ballotSequences (N - q) q).card : R)) ∧
      IsLogConcaveSeq (fun q ↦ ((Combinatorics.ballotSequences (N - q) q).card : R)) ∧
      IsUnimodalSeq (fun q ↦ ((Combinatorics.ballotSequences (N - q) q).card : R))) ∧
    (IsLogConcaveSeq (fun q ↦ ((Combinatorics.ballotSequences p q).card : R)) ∧
      HasNoInternalZerosSeq (fun q ↦ ((Combinatorics.ballotSequences p q).card : R)) ∧
      IsUnimodalSeq (fun q ↦ ((Combinatorics.ballotSequences p q).card : R))) := by
  have mkTriple : ∀ {m : ℕ} {a : ℕ → R}, IsUltraLogConcaveSeq m a →
      IsUltraLogConcaveSeq m a ∧ IsLogConcaveSeq a ∧ IsUnimodalSeq a := fun h ↦
    let hlc := ultraLogConcave_implies_logConcave_noInternalZeros h
    ⟨h, hlc.1, unimodal_of_logConcaveSeq_noInternalZeros hlc.1 hlc.2
      (isUltraLogConcaveSeq_iff.mp h).2.1⟩
  have hfix := isLogConcaveSeq_ballotFixedWinner (R := R) p
  have hfix_supp : ∀ q : ℕ, p < q → ((Combinatorics.ballotSequences p q).card : R) = 0 :=
    fun q hq ↦ by rw [Combinatorics.ballotSequences_eq_empty_of_le (by omega) (by omega)]; simp
  exact ⟨mkTriple (isUltraLogConcaveSeq_choose (R := R) n),
    mkTriple (isUltraLogConcaveSeq_stirlingFirst (R := R) n),
    mkTriple (isUltraLogConcaveSeq_stirlingSecond (R := R) n),
    mkTriple (isUltraLogConcaveSeq_ballotRow (R := R) hN),
    ⟨hfix.1, hfix.2, unimodal_of_logConcaveSeq_noInternalZeros hfix.1 hfix.2 hfix_supp⟩⟩

/-- Concrete convolution and enumerative sharpness witnesses:
(1) Cauchy convolution of two log-concave sequences without no-internal-zeros can fail
log-concavity (`(1, 0, 0, 1) * (1, 1) = (1, 1, 0, 1, 1)` fails at `k = 1`);
(2) binomial convolution of `(1, 1, 0, ...)` with itself yields `(1, 2, 2, 0, ...)`, which is
log-concave and unimodal yet NOT `ULC(2)`;
(3) explicit Stirling-1, Stirling-2, and ballot row ultra-log-concavity witnesses. -/
theorem exists_nontrivial_convolution_stirling_ballot_witnesses :
    (IsLogConcaveSeq (fun k : ℕ ↦ if k = 0 ∨ k = 3 then (1 : ℤ) else 0) ∧
      IsLogConcaveSeq (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0) ∧
      ¬ IsLogConcaveSeq (cauchyConvolution
        (fun k : ℕ ↦ if k = 0 ∨ k = 3 then (1 : ℤ) else 0)
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0))) ∧
    (IsLogConcaveSeq (binomialConvolution
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0)
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0)) ∧
      ¬ IsUltraLogConcaveSeq 2 (binomialConvolution
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0)
        (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0))) ∧
    (IsUltraLogConcaveSeq 4 (fun k ↦ (Nat.stirlingFirst 4 k : ℤ)) ∧
      IsUltraLogConcaveSeq 4 (fun k ↦ (Nat.stirlingSecond 4 k : ℤ)) ∧
      IsUltraLogConcaveSeq 6 (fun q ↦ ((Combinatorics.ballotSequences (6 - q) q).card : ℤ))) := by
  refine ⟨?_, ?_, isUltraLogConcaveSeq_stirlingFirst 4, isUltraLogConcaveSeq_stirlingSecond 4,
    isUltraLogConcaveSeq_ballotRow (by omega : 1 ≤ 6)⟩
  · refine ⟨isLogConcaveSeq_iff.mpr ⟨fun k ↦ by split_ifs <;> norm_num, fun k ↦ ?_⟩,
      isLogConcaveSeq_iff.mpr ⟨fun k ↦ by split_ifs <;> norm_num, fun k ↦ ?_⟩, ?_⟩
    · rcases k with _ | _ | _ | _ | k <;> simp
    · rcases k with _ | k <;> simp
    · intro h
      have h1 := h.sq_ge 1
      simp only [cauchyConvolution_apply, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add] at h1
      norm_num at h1
  · have h1 : IsUltraLogConcaveSeq 1 (fun k : ℕ ↦ if k ≤ 1 then (1 : ℤ) else 0) :=
      isUltraLogConcaveSeq_iff.mpr
        ⟨fun k ↦ by split_ifs <;> norm_num,
          fun k hk ↦ by simp [show ¬ k ≤ 1 by omega],
          hasNoInternalZerosSeq_iff.mpr fun i j k hij hjk hi hk ↦ by
            split_ifs at hi hk ⊢ <;> omega,
          fun k hk ↦ by omega⟩
    refine ⟨(binomialConvolution_ultraLogConcave_logConcave_unimodal h1 h1).1, fun hulc ↦ ?_⟩
    have h0 := (isUltraLogConcaveSeq_iff.mp hulc).2.2.2 0 (by omega)
    simp only [binomialConvolution_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add] at h0
    norm_num [Nat.choose] at h0

end Combinatorics.LogConcaveInterop
