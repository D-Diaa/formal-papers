module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Summation by Parts via Prefix Sums, Interval Anchoring, and Abel Inequalities

This module develops summation-by-parts identities for finite tuples `Fin (n + 1) → M` expressed
directly in terms of `TauCeti.prefixSum`, anchored prefix and suffix summation-by-parts formulas on
half-open natural and integer intervals `Finset.Ico` (without extraneous `[0, m)` terms), and
quantitative Abel partial-sum bounds over linearly ordered commutative rings.

## Main declarations

- `TauCeti.sum_univ_by_parts`: summation by parts on `Fin (n + 1)` differencing the scalar tuple
  against `TauCeti.prefixSum` of the module tuple.
- `TauCeti.sum_univ_by_parts'`: dual summation by parts on `Fin (n + 1)` pairing
  `TauCeti.prefixSum` of the scalar tuple against differences of the module tuple.
- `Finset.sum_Ico_by_parts_Ico`: anchored prefix summation by parts on `Finset.Ico m n` in `ℕ`.
- `Finset.sum_Ico_by_parts_Ico_suffix`: anchored suffix summation by parts on `Finset.Ico m n`
  in `ℕ`.
- `Int.sum_Ico_by_parts`: anchored prefix summation by parts on `Finset.Ico a b` in `ℤ`.
- `Int.sum_Ico_by_parts_suffix`: anchored suffix summation by parts on `Finset.Ico a b` in `ℤ`.
- `Int.abs_sum_Ico_mul_le_of_antitone`: Abel inequality $|\sum_{i=a}^{b-1} f(i) g(i)| \le f(a) B$
  for nonnegative antitone $f$ and bounded anchored prefix sums.
- `Int.abs_sum_Ico_mul_le_of_monotone_suffix`: dual Abel inequality
  $|\sum_{i=a}^{b-1} f(i) g(i)| \le f(b - 1) B$ for nonnegative monotone $f$ and bounded suffix
  sums.
- `Int.abs_sum_Ico_mul_le_of_monotone`: sign-free monotone Abel inequality
  $|\sum_{i=a}^{b-1} f(i) g(i)| \le (|f(b - 1)| + f(b - 1) - f(a)) B$ from prefix-sum bounds.
- `Finset.abs_sum_range_mul_le_of_antitone`: range specialization
  $|\sum_{i=0}^{n-1} f(i) g(i)| \le f(0) B$ on `ℕ`.
- `Int.abs_sum_Ico_mul_antitone_sharp_witness`: concrete sharpness witness on `ℤ` over
  `Finset.Ico (-1 : ℤ) 3` with alternating `g`, strict variation in `f`, and `B = 1`.
-/

public section

section TupleByParts

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- Summation by parts on `Fin (n + 1)` over a module $M$ over a ring $R$:
$\sum_{i = 0}^n f_i \cdot g_i = f_n \cdot \sum_{i = 0}^n g_i
- \sum_{i = 0}^{n - 1} (f_{i + 1} - f_i) \cdot \sum_{j \le i} g_j$,
expressed using `TauCeti.prefixSum`. -/
theorem sum_univ_by_parts (f : Fin (n + 1) → R) (g : Fin (n + 1) → M) :
    ∑ i : Fin (n + 1), f i • g i =
      f (Fin.last n) • (∑ i : Fin (n + 1), g i) -
        ∑ i : Fin n, (f i.succ - f i.castSucc) • TauCeti.prefixSum (i.val + 1) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) ↦ f i • g i),
      ih (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc),
      Fin.sum_univ_castSucc (f := g),
      Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦
        (f i.succ - f i.castSucc) • TauCeti.prefixSum (i.val + 1) g)]
    have hinit (i : Fin n) :
        TauCeti.prefixSum (i.val + 1) (fun j : Fin (n + 1) ↦ g j.castSucc) =
          TauCeti.prefixSum (i.val + 1) g :=
      TauCeti.prefixSum_init (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt)) g
    have hlast : TauCeti.prefixSum ((Fin.last n).val + 1) g =
        ∑ j : Fin (n + 1), g j.castSucc := by
      rw [Fin.val_last, ← TauCeti.prefixSum_init le_rfl g, TauCeti.prefixSum_of_le le_rfl]
      rfl
    have hcongr :
        (∑ i : Fin n,
          (f i.succ.castSucc - f i.castSucc.castSucc) •
            TauCeti.prefixSum (i.val + 1) (fun j : Fin (n + 1) ↦ g j.castSucc)) =
          ∑ i : Fin n,
            (f i.castSucc.succ - f i.castSucc.castSucc) •
              TauCeti.prefixSum (i.castSucc.val + 1) g :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hinit i, Fin.succ_castSucc, Fin.val_castSucc]
    rw [hcongr, hlast, Fin.succ_last, smul_add, sub_smul]
    abel

/-- Dual summation by parts on `Fin (n + 1)` over a module $M$ over a ring $R$, differencing the
module tuple $g$ against `TauCeti.prefixSum` of the scalar tuple $f$. -/
theorem sum_univ_by_parts' (f : Fin (n + 1) → R) (g : Fin (n + 1) → M) :
    ∑ i : Fin (n + 1), f i • g i =
      (∑ i : Fin (n + 1), f i) • g (Fin.last n) -
        ∑ i : Fin n, TauCeti.prefixSum (i.val + 1) f • (g i.succ - g i.castSucc) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) ↦ f i • g i),
      ih (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc),
      Fin.sum_univ_castSucc (f := f),
      Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦
        TauCeti.prefixSum (i.val + 1) f • (g i.succ - g i.castSucc))]
    have hinit (i : Fin n) :
        TauCeti.prefixSum (i.val + 1) (fun j : Fin (n + 1) ↦ f j.castSucc) =
          TauCeti.prefixSum (i.val + 1) f :=
      TauCeti.prefixSum_init (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt)) f
    have hlast : TauCeti.prefixSum ((Fin.last n).val + 1) f =
        ∑ j : Fin (n + 1), f j.castSucc := by
      rw [Fin.val_last, ← TauCeti.prefixSum_init le_rfl f, TauCeti.prefixSum_of_le le_rfl]
      rfl
    have hcongr :
        (∑ i : Fin n,
          TauCeti.prefixSum (i.val + 1) (fun j : Fin (n + 1) ↦ f j.castSucc) •
            (g i.succ.castSucc - g i.castSucc.castSucc)) =
          ∑ i : Fin n,
            TauCeti.prefixSum (i.castSucc.val + 1) f •
              (g i.castSucc.succ - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hinit i, Fin.succ_castSucc, Fin.val_castSucc]
    rw [hcongr, hlast, Fin.succ_last, add_smul, smul_sub]
    abel

end TauCeti

end TupleByParts

section IntervalByParts

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

namespace Finset

/-- Anchored prefix summation by parts on `Finset.Ico m n` in `ℕ` for $m < n$, expressed solely in
terms of partial sums anchored at $m$. -/
theorem sum_Ico_by_parts_Ico (f : ℕ → R) (g : ℕ → M) {m n : ℕ} (hmn : m < n) :
    ∑ i ∈ Finset.Ico m n, f i • g i =
      f (n - 1) • (∑ j ∈ Finset.Ico m n, g j) -
        ∑ i ∈ Finset.Ico m (n - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.Ico m (i + 1), g j) := by
  have h := Finset.sum_range_by_parts (fun k ↦ f (m + k)) (fun k ↦ g (m + k)) (n - m)
  have htop : m + (n - m - 1) = n - 1 := by omega
  have hlen : n - m - 1 = n - 1 - m := by omega
  rw [Finset.sum_Ico_eq_sum_range (fun i ↦ f i • g i) m n, h, htop,
    ← Finset.sum_Ico_eq_sum_range g m n, hlen,
    Finset.sum_Ico_eq_sum_range
      (fun i ↦ (f (i + 1) - f i) • (∑ j ∈ Finset.Ico m (i + 1), g j)) m (n - 1)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range g m (m + k + 1), show m + k + 1 - m = k + 1 by omega, add_assoc]

/-- Anchored suffix summation by parts on `Finset.Ico m n` in `ℕ` for $m < n$:
$\sum_{i = m}^{n - 1} f(i) \cdot g(i) = f(m) \cdot \sum_{j = m}^{n - 1} g(j)
+ \sum_{i = m}^{n - 2} (f(i + 1) - f(i)) \cdot \sum_{j = i + 1}^{n - 1} g(j)$. -/
theorem sum_Ico_by_parts_Ico_suffix (f : ℕ → R) (g : ℕ → M) {m n : ℕ} (hmn : m < n) :
    ∑ i ∈ Finset.Ico m n, f i • g i =
      f m • (∑ j ∈ Finset.Ico m n, g j) +
        ∑ i ∈ Finset.Ico m (n - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.Ico (i + 1) n, g j) := by
  rw [sum_Ico_by_parts_Ico f g hmn]
  have hsplit : ∀ i ∈ Finset.Ico m (n - 1),
      (f (i + 1) - f i) • (∑ j ∈ Finset.Ico m (i + 1), g j) =
        (f (i + 1) - f i) • (∑ j ∈ Finset.Ico m n, g j) -
          (f (i + 1) - f i) • (∑ j ∈ Finset.Ico (i + 1) n, g j) := by
    intro i hi
    have him : m ≤ i + 1 := by
      have := (Finset.mem_Ico.mp hi).1
      omega
    have hin : i + 1 ≤ n := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    have hcons := eq_sub_of_add_eq (Finset.sum_Ico_consecutive g him hin)
    rw [hcons, smul_sub]
  have htel : (∑ i ∈ Finset.Ico m (n - 1),
      (f (i + 1) - f i) • (∑ j ∈ Finset.Ico m n, g j)) =
      f (n - 1) • (∑ j ∈ Finset.Ico m n, g j) - f m • (∑ j ∈ Finset.Ico m n, g j) := by
    simp only [sub_smul]
    exact Finset.sum_Ico_sub (fun i ↦ f i • ∑ j ∈ Finset.Ico m n, g j) (Nat.le_sub_one_of_lt hmn)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, htel]
  abel

end Finset

private lemma int_sum_Ico_eq_sum_Ico_toNat {α : Type*} [AddCommMonoid α] (h : ℤ → α) (p q : ℤ) :
    ∑ i ∈ Finset.Ico p q, h i = ∑ k ∈ Finset.Ico 0 (q - p).toNat, h (p + k) := by
  rw [Nat.Ico_zero_eq_range, Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]

namespace Int

/-- Anchored prefix summation by parts on `Finset.Ico a b` in `ℤ` for $a < b$:
$\sum_{i = a}^{b - 1} f(i) \cdot g(i) = f(b - 1) \cdot \sum_{j = a}^{b - 1} g(j)
- \sum_{i = a}^{b - 2} (f(i + 1) - f(i)) \cdot \sum_{j = a}^i g(j)$. -/
theorem sum_Ico_by_parts (f : ℤ → R) (g : ℤ → M) {a b : ℤ} (hab : a < b) :
    ∑ i ∈ Finset.Ico a b, f i • g i =
      f (b - 1) • (∑ j ∈ Finset.Ico a b, g j) -
        ∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.Ico a (i + 1), g j) := by
  have hN : 0 < (b - a).toNat := by omega
  have h := Finset.sum_Ico_by_parts_Ico (fun k ↦ f (a + k)) (fun k ↦ g (a + k)) hN
  have htop : a + (((b - a).toNat - 1 : ℕ) : ℤ) = b - 1 := by omega
  have hlen : (b - a).toNat - 1 = (b - 1 - a).toNat := by omega
  rw [int_sum_Ico_eq_sum_Ico_toNat (fun i ↦ f i • g i) a b, h, htop,
    ← int_sum_Ico_eq_sum_Ico_toNat g a b, hlen,
    int_sum_Ico_eq_sum_Ico_toNat
      (fun i ↦ (f (i + 1) - f i) • (∑ j ∈ Finset.Ico a (i + 1), g j)) a (b - 1)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [int_sum_Ico_eq_sum_Ico_toNat g a (a + k + 1),
    show (a + (k : ℤ) + 1 - a).toNat = k + 1 by omega, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Anchored suffix summation by parts on `Finset.Ico a b` in `ℤ` for $a < b$:
$\sum_{i = a}^{b - 1} f(i) \cdot g(i) = f(a) \cdot \sum_{j = a}^{b - 1} g(j)
+ \sum_{i = a}^{b - 2} (f(i + 1) - f(i)) \cdot \sum_{j = i + 1}^{b - 1} g(j)$. -/
theorem sum_Ico_by_parts_suffix (f : ℤ → R) (g : ℤ → M) {a b : ℤ} (hab : a < b) :
    ∑ i ∈ Finset.Ico a b, f i • g i =
      f a • (∑ j ∈ Finset.Ico a b, g j) +
        ∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.Ico (i + 1) b, g j) := by
  have hN : 0 < (b - a).toNat := by omega
  have h := Finset.sum_Ico_by_parts_Ico_suffix (fun k ↦ f (a + k)) (fun k ↦ g (a + k)) hN
  have hlen : (b - a).toNat - 1 = (b - 1 - a).toNat := by omega
  rw [int_sum_Ico_eq_sum_Ico_toNat (fun i ↦ f i • g i) a b, h, Nat.cast_zero, add_zero,
    ← int_sum_Ico_eq_sum_Ico_toNat g a b, hlen,
    int_sum_Ico_eq_sum_Ico_toNat
      (fun i ↦ (f (i + 1) - f i) • (∑ j ∈ Finset.Ico (i + 1) b, g j)) a (b - 1)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsuf : (∑ j ∈ Finset.Ico (a + (k : ℤ) + 1) b, g j) =
      ∑ j ∈ Finset.Ico (k + 1) (b - a).toNat, g (a + j) := by
    rw [int_sum_Ico_eq_sum_Ico_toNat g (a + k + 1) b, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range,
      show (b - (a + (k : ℤ) + 1)).toNat = (b - a).toNat - (k + 1) by omega]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hsuf, Nat.cast_add, Nat.cast_one, add_assoc]

end Int

end IntervalByParts

section AbelBounds

private lemma int_sum_Ico_sub {G : Type*} [AddCommGroup G] (f : ℤ → G) {p q : ℤ} (hpq : p ≤ q) :
    ∑ i ∈ Finset.Ico p q, (f (i + 1) - f i) = f q - f p := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ f (p + k)) (q - p).toNat
  have hqp : p + ((q - p).toNat : ℤ) = q := by omega
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc, hqp] using htel

private lemma abs_sum_mul_le_sum_mul_of_nonneg {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) {w u : ι → R} {B : R}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, |u i| ≤ B) :
    |∑ i ∈ s, w i * u i| ≤ (∑ i ∈ s, w i) * B := by
  calc
    |∑ i ∈ s, w i * u i| ≤ ∑ i ∈ s, |w i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * B := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)
    _ = (∑ i ∈ s, w i) * B := (Finset.sum_mul s w B).symm

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Int

/-- Quantitative Abel partial-sum inequality for antitone nonnegative weights on `Finset.Ico a b`
($a < b$): if $f(i + 1) \le f(i)$ on $[a, b - 1)$, $0 \le f(b - 1)$, and every anchored prefix sum
$\left|\sum_{j = a}^k g(j)\right|$ for $k \in [a, b)$ is bounded by $B$, then
$\left|\sum_{i = a}^{b - 1} f(i) g(i)\right| \le f(a) B$. -/
theorem abs_sum_Ico_mul_le_of_antitone {f g : ℤ → R} {a b : ℤ} {B : R} (hab : a < b)
    (hf_anti : ∀ i ∈ Finset.Ico a (b - 1), f (i + 1) ≤ f i) (hf_nonneg : 0 ≤ f (b - 1))
    (hB : ∀ k ∈ Finset.Ico a b, |∑ j ∈ Finset.Ico a (k + 1), g j| ≤ B) :
    |∑ i ∈ Finset.Ico a b, f i * g i| ≤ f a * B := by
  have hbyparts : ∑ i ∈ Finset.Ico a b, f i * g i =
      f (b - 1) * (∑ j ∈ Finset.Ico a b, g j) +
        ∑ i ∈ Finset.Ico a (b - 1), (f i - f (i + 1)) * (∑ j ∈ Finset.Ico a (i + 1), g j) := by
    have h := sum_Ico_by_parts f g hab
    simp only [smul_eq_mul] at h
    rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have htop_bound : |f (b - 1) * ∑ j ∈ Finset.Ico a b, g j| ≤ f (b - 1) * B := by
    have hBb : |∑ j ∈ Finset.Ico a b, g j| ≤ B := by
      simpa only [sub_add_cancel] using hB (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [abs_mul, abs_of_nonneg hf_nonneg]
    exact mul_le_mul_of_nonneg_left hBb hf_nonneg
  have hsum_bound :
      |∑ i ∈ Finset.Ico a (b - 1), (f i - f (i + 1)) * (∑ j ∈ Finset.Ico a (i + 1), g j)| ≤
        (f a - f (b - 1)) * B := by
    have hle := abs_sum_mul_le_sum_mul_of_nonneg (Finset.Ico a (b - 1))
      (w := fun i ↦ f i - f (i + 1)) (u := fun i ↦ ∑ j ∈ Finset.Ico a (i + 1), g j)
      (fun i hi ↦ sub_nonneg.mpr (hf_anti i hi))
      (fun i hi ↦ hB i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
        by have := (Finset.mem_Ico.mp hi).2; omega⟩))
    have htel := int_sum_Ico_sub (fun i ↦ -f i) (by omega : a ≤ b - 1)
    have htel' : (∑ i ∈ Finset.Ico a (b - 1), (f i - f (i + 1))) = f a - f (b - 1) := by
      simpa only [neg_sub_neg] using htel
    rwa [htel'] at hle
  rw [hbyparts]
  calc
    |f (b - 1) * (∑ j ∈ Finset.Ico a b, g j) +
        ∑ i ∈ Finset.Ico a (b - 1), (f i - f (i + 1)) * (∑ j ∈ Finset.Ico a (i + 1), g j)|
      ≤ |f (b - 1) * (∑ j ∈ Finset.Ico a b, g j)| +
          |∑ i ∈ Finset.Ico a (b - 1),
            (f i - f (i + 1)) * (∑ j ∈ Finset.Ico a (i + 1), g j)| := abs_add_le _ _
    _ ≤ f (b - 1) * B + (f a - f (b - 1)) * B := add_le_add htop_bound hsum_bound
    _ = f a * B := by ring

/-- Dual quantitative Abel partial-sum inequality for monotone nonnegative weights on
`Finset.Ico a b` ($a < b$): if $f(i) \le f(i + 1)$ on $[a, b - 1)$, $0 \le f(a)$, and every suffix
sum $\left|\sum_{j = k}^{b - 1} g(j)\right|$ for $k \in [a, b)$ is bounded by $B$, then
$\left|\sum_{i = a}^{b - 1} f(i) g(i)\right| \le f(b - 1) B$. -/
theorem abs_sum_Ico_mul_le_of_monotone_suffix {f g : ℤ → R} {a b : ℤ} {B : R} (hab : a < b)
    (hf_mono : ∀ i ∈ Finset.Ico a (b - 1), f i ≤ f (i + 1)) (hf_nonneg : 0 ≤ f a)
    (hB : ∀ k ∈ Finset.Ico a b, |∑ j ∈ Finset.Ico k b, g j| ≤ B) :
    |∑ i ∈ Finset.Ico a b, f i * g i| ≤ f (b - 1) * B := by
  have hbyparts : ∑ i ∈ Finset.Ico a b, f i * g i =
      f a * (∑ j ∈ Finset.Ico a b, g j) +
        ∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ico (i + 1) b, g j) := by
    simpa only [smul_eq_mul] using sum_Ico_by_parts_suffix f g hab
  have hbot_bound : |f a * ∑ j ∈ Finset.Ico a b, g j| ≤ f a * B := by
    rw [abs_mul, abs_of_nonneg hf_nonneg]
    exact mul_le_mul_of_nonneg_left (hB a (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)) hf_nonneg
  have hsum_bound :
      |∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ico (i + 1) b, g j)| ≤
        (f (b - 1) - f a) * B := by
    have hle := abs_sum_mul_le_sum_mul_of_nonneg (Finset.Ico a (b - 1))
      (w := fun i ↦ f (i + 1) - f i) (u := fun i ↦ ∑ j ∈ Finset.Ico (i + 1) b, g j)
      (fun i hi ↦ sub_nonneg.mpr (hf_mono i hi))
      (fun i hi ↦ hB (i + 1) (Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
         by have := (Finset.mem_Ico.mp hi).2; omega⟩))
    rwa [int_sum_Ico_sub f (by omega : a ≤ b - 1)] at hle
  rw [hbyparts]
  calc
    |f a * (∑ j ∈ Finset.Ico a b, g j) +
        ∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ico (i + 1) b, g j)|
      ≤ |f a * (∑ j ∈ Finset.Ico a b, g j)| +
          |∑ i ∈ Finset.Ico a (b - 1),
            (f (i + 1) - f i) * (∑ j ∈ Finset.Ico (i + 1) b, g j)| := abs_add_le _ _
    _ ≤ f a * B + (f (b - 1) - f a) * B := add_le_add hbot_bound hsum_bound
    _ = f (b - 1) * B := by ring

/-- Quantitative Abel partial-sum inequality for monotone weights (without sign restriction) on
`Finset.Ico a b` ($a < b$): if $f(i) \le f(i + 1)$ on $[a, b - 1)$ and every anchored prefix sum
$\left|\sum_{j = a}^k g(j)\right|$ for $k \in [a, b)$ is bounded by $B$, then
$\left|\sum_{i = a}^{b - 1} f(i) g(i)\right| \le (|f(b - 1)| + f(b - 1) - f(a)) B$. -/
theorem abs_sum_Ico_mul_le_of_monotone {f g : ℤ → R} {a b : ℤ} {B : R} (hab : a < b)
    (hf_mono : ∀ i ∈ Finset.Ico a (b - 1), f i ≤ f (i + 1))
    (hB : ∀ k ∈ Finset.Ico a b, |∑ j ∈ Finset.Ico a (k + 1), g j| ≤ B) :
    |∑ i ∈ Finset.Ico a b, f i * g i| ≤ (|f (b - 1)| + f (b - 1) - f a) * B := by
  have hbyparts : ∑ i ∈ Finset.Ico a b, f i * g i =
      f (b - 1) * (∑ j ∈ Finset.Ico a b, g j) -
        ∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ico a (i + 1), g j) := by
    simpa only [smul_eq_mul] using sum_Ico_by_parts f g hab
  have htop_bound : |f (b - 1) * ∑ j ∈ Finset.Ico a b, g j| ≤ |f (b - 1)| * B := by
    have hBb : |∑ j ∈ Finset.Ico a b, g j| ≤ B := by
      simpa only [sub_add_cancel] using hB (b - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hBb (abs_nonneg _)
  have hsum_bound :
      |∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ico a (i + 1), g j)| ≤
        (f (b - 1) - f a) * B := by
    have hle := abs_sum_mul_le_sum_mul_of_nonneg (Finset.Ico a (b - 1))
      (w := fun i ↦ f (i + 1) - f i) (u := fun i ↦ ∑ j ∈ Finset.Ico a (i + 1), g j)
      (fun i hi ↦ sub_nonneg.mpr (hf_mono i hi))
      (fun i hi ↦ hB i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
        by have := (Finset.mem_Ico.mp hi).2; omega⟩))
    rwa [int_sum_Ico_sub f (by omega : a ≤ b - 1)] at hle
  rw [hbyparts]
  calc
    |f (b - 1) * (∑ j ∈ Finset.Ico a b, g j) -
        ∑ i ∈ Finset.Ico a (b - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.Ico a (i + 1), g j)|
      ≤ |f (b - 1) * (∑ j ∈ Finset.Ico a b, g j)| +
          |∑ i ∈ Finset.Ico a (b - 1),
            (f (i + 1) - f i) * (∑ j ∈ Finset.Ico a (i + 1), g j)| := abs_sub _ _
    _ ≤ |f (b - 1)| * B + (f (b - 1) - f a) * B := add_le_add htop_bound hsum_bound
    _ = (|f (b - 1)| + f (b - 1) - f a) * B := by ring

end Int

namespace Finset

/-- Quantitative Abel partial-sum inequality on `Finset.range n` ($0 < n$): if $f(i + 1) \le f(i)$
whenever $i + 1 < n$, $0 \le f(n - 1)$, and $\left|\sum_{j = 0}^k g(j)\right| \le B$ for all
$k < n$, then $\left|\sum_{i = 0}^{n - 1} f(i) g(i)\right| \le f(0) B$. -/
theorem abs_sum_range_mul_le_of_antitone {f g : ℕ → R} {n : ℕ} {B : R} (hn : 0 < n)
    (hf_anti : ∀ i, i + 1 < n → f (i + 1) ≤ f i) (hf_nonneg : 0 ≤ f (n - 1))
    (hB : ∀ k < n, |∑ j ∈ Finset.range (k + 1), g j| ≤ B) :
    |∑ i ∈ Finset.range n, f i * g i| ≤ f 0 * B := by
  have hZ := Int.abs_sum_Ico_mul_le_of_antitone (f := fun i : ℤ ↦ f i.toNat)
    (g := fun i : ℤ ↦ g i.toNat) (a := 0) (b := (n : ℤ)) (B := B) (Nat.cast_pos.mpr hn)
    (fun i hi ↦ by
      have hi0 := (Finset.mem_Ico.mp hi).1
      have hi1 := (Finset.mem_Ico.mp hi).2
      rw [show (i + 1).toNat = i.toNat + 1 by omega]
      exact hf_anti i.toNat (by omega))
    (by
      rw [show ((n : ℤ) - 1).toNat = n - 1 by omega]
      exact hf_nonneg)
    (fun k hk ↦ by
      have hk0 := (Finset.mem_Ico.mp hk).1
      have hk1 := (Finset.mem_Ico.mp hk).2
      rw [int_sum_Ico_eq_sum_Ico_toNat (fun j : ℤ ↦ g j.toNat) 0 (k + 1), Nat.Ico_zero_eq_range,
        show (k + 1 - 0).toNat = k.toNat + 1 by omega]
      have hsum : (∑ j ∈ Finset.range (k.toNat + 1), g (0 + (j : ℤ)).toNat) =
          ∑ j ∈ Finset.range (k.toNat + 1), g j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [zero_add, Int.toNat_natCast]
      rw [hsum]
      exact hB k.toNat (by omega))
  rw [int_sum_Ico_eq_sum_Ico_toNat (fun i : ℤ ↦ f i.toNat * g i.toNat) 0 (n : ℤ),
    Nat.Ico_zero_eq_range, sub_zero, Int.toNat_natCast] at hZ
  have hsum : (∑ k ∈ Finset.range n, f (0 + (k : ℤ)).toNat * g (0 + (k : ℤ)).toNat) =
      ∑ k ∈ Finset.range n, f k * g k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [zero_add, Int.toNat_natCast]
  simpa only [hsum, Int.toNat_zero] using hZ

end Finset

end OrderedRing

namespace Int

/-- Sharpness witness for `Int.abs_sum_Ico_mul_le_of_antitone` on `Finset.Ico (-1 : ℤ) 3` over `ℤ`:
exhibits an antitone nonnegative weight `f` with strict variation (`f 0 < f (-1)` and `f 2 < f 1`)
and an alternating sequence `g` (`g (i + 1) = -g i`) whose anchored partial sums have magnitude at
most `B = 1` and achieve exact equality `|∑ i ∈ Finset.Ico (-1 : ℤ) 3, f i * g i| = f (-1) * 1`. -/
theorem abs_sum_Ico_mul_antitone_sharp_witness :
    ∃ f g : ℤ → ℤ,
      (∀ i ∈ Finset.Ico (-1 : ℤ) (3 - 1), g (i + 1) = -g i) ∧
      (∀ i ∈ Finset.Ico (-1 : ℤ) (3 - 1), f (i + 1) ≤ f i) ∧
      f 0 < f (-1) ∧
      0 ≤ f (3 - 1) ∧
      (∀ k ∈ Finset.Ico (-1 : ℤ) 3, |∑ j ∈ Finset.Ico (-1 : ℤ) (k + 1), g j| ≤ 1) ∧
      |∑ i ∈ Finset.Ico (-1 : ℤ) 3, f i * g i| = f (-1) * 1 := by
  exact ⟨fun i ↦ if i ≤ -1 then 5 else if i ≤ 1 then 3 else 0,
    fun i ↦ (-1 : ℤ) ^ (i + 1).toNat,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end Int

end AbelBounds
