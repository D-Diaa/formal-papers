module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.SmoothNumbers.FriedlanderDensity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree

/-!
# Semi-Smooth Prime Lattice Counts and Discrete Simplex Sums

This module provides the prime-reciprocal bounds, squarefree $k$-factor decompositions, ordered
prime-tuple counts, and discrete simplex sums underlying Friedlander's quantitative semi-smooth
counting asymptotic (`Friedlander 1976`, Theorem 1(B)):
* Mertens-type prime-reciprocal sum and reciprocal-square tail bounds on $(z, y]$
  (`Nat.SemiSmoothInternal.primeInvSum_le_log_add`, `Nat.SemiSmoothInternal.sum_prime_inv_sq_le`);
* squarefree $k$-prime-factor sets `Nat.SemiSmoothInternal.sqfreeK` and ordered prime-tuple counts
  `Nat.SemiSmoothInternal.tupleCount`, with the reduction of `Nat.semiSmoothCount` to squarefree
  $k$-factor counts and the comparison between $k!\,|\mathcal{Q}_k(P, W)|$ and $T_k(P, W)$;
* discrete simplex sums `Nat.SemiSmoothInternal.discreteSimplex` and Chebyshev prime-counting
  approximation of $T_k(P, X / D_0)$ by $(X / (D_0 \log X))\,D_k(\log D_0 / \log X)$.

## Main declarations

- `Nat.SemiSmoothInternal.sqfreeK`, `Nat.SemiSmoothInternal.tupleCount`,
  `Nat.SemiSmoothInternal.discreteSimplex`: squarefree $k$-factor sets, ordered prime-tuple
  counts, and discrete simplex sums
- `Nat.SemiSmoothInternal.primeInvSum_le_log_add`, `Nat.SemiSmoothInternal.sum_prime_inv_sq_le`:
  prime-reciprocal and reciprocal-square bounds on $(z, y]$
- `Nat.SemiSmoothInternal.abs_semiSmoothCount_sub_sum_sqfreeK_le`: reduction of semi-smooth
  counting to squarefree $k$-factor counts for $2 \le k \le \lfloor v \rfloor_+$
- `Nat.SemiSmoothInternal.factorial_mul_card_sqfreeK_le`,
  `Nat.SemiSmoothInternal.tupleCount_sub_factorial_le`: comparison between squarefree $k$-factor
  counts and ordered prime-tuple counts
- `Nat.SemiSmoothInternal.abs_tupleCount_sub_discreteSimplex_le`: Chebyshev approximation of
  ordered prime-tuple counts by discrete simplex sums
- `Nat.SemiSmoothInternal.sum_Icc_two_eq_sum_range`: reindexing of sums over `Finset.Icc 2 ⌊v⌋₊`
-/

@[expose] public section

open Filter Finset
open scoped Topology

/-! ### Prime-Reciprocal Bounds, Squarefree $k$-Factor Counts, and Discrete Simplex Sums -/

section SemiSmoothLattice

private lemma abs_sub_le_add_abs' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private lemma primesLE_sdiff_eq_Ioc (a b : ℕ) :
    Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
  ext p; simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨hpb, hp⟩, hnot⟩ ↦ ⟨⟨by_contra fun hle ↦ hnot ⟨by omega, hp⟩, hpb⟩, hp⟩,
    fun ⟨⟨hap, hpb⟩, hp⟩ ↦ ⟨⟨hpb, hp⟩, fun h ↦ by omega⟩⟩

private lemma sum_Ioc_filter_prime_inv_eq_sub' {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a := by
  rw [EulerProduct.mertensSecondSum_eq b, EulerProduct.mertensSecondSum_eq a]
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.floor_mono hab), hp.2⟩
  rw [← Finset.sum_sdiff hsub, primesLE_sdiff_eq_Ioc]; ring

private lemma abs_sum_Ioc_prime_inv_sub_log_div_le' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 30 / Real.log a := by
  have hb : 2 ≤ b := ha.trans hab
  have hla : 0 < Real.log a := Real.log_pos (one_lt_two.trans_le ha)
  rw [sum_Ioc_filter_prime_inv_eq_sub' hab]
  have h1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le ha
  have h2 := (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hb).trans
    (div_le_div_of_nonneg_left (by norm_num) hla (Real.log_le_log (by linarith) hab))
  rw [show (EulerProduct.mertensSecondSum b - EulerProduct.mertensSecondSum a) -
      (Real.log (Real.log b) - Real.log (Real.log a)) =
      (EulerProduct.mertensSecondSum b - Real.log (Real.log b) -
        EulerProduct.meisselMertensConstant) -
      (EulerProduct.mertensSecondSum a - Real.log (Real.log a) -
        EulerProduct.meisselMertensConstant) by ring]
  linarith [abs_sub_le_add_abs'
    (EulerProduct.mertensSecondSum b - Real.log (Real.log b) - EulerProduct.meisselMertensConstant)
    (EulerProduct.mertensSecondSum a - Real.log (Real.log a) - EulerProduct.meisselMertensConstant),
    show 15 / Real.log a + 15 / Real.log a = 30 / Real.log a by ring]

/-- Meissel--Mertens upper bound for the prime-reciprocal sum on `(X ^ (1 / v), X ^ (1 / u)]`. -/
theorem Nat.SemiSmoothInternal.primeInvSum_le_log_add {u v X : ℝ} (hu : 1 < u) (huv : u < v)
    (hX : 2 ≤ X) (hz : Real.exp 4 ≤ X ^ (1 / v)) :
    ∑ p ∈ (Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (v / u) + 8 := by
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have hX1 : 1 < X := one_lt_two.trans_le hX; have hX0 : 0 < X := zero_lt_one.trans hX1
  have hlX : 0 < Real.log X := Real.log_pos hX1
  have hz0 : 0 < X ^ (1 / v) := (Real.exp_pos 4).trans_le hz
  have hz2 : 2 ≤ X ^ (1 / v) := by linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  have hzy : X ^ (1 / v) ≤ X ^ (1 / u) :=
    Real.rpow_le_rpow_of_exponent_le hX1.le (one_div_le_one_div_of_le hu0 huv.le)
  have h1 := (abs_le.mp (abs_sum_Ioc_prime_inv_sub_log_div_le' hz2 hzy)).2
  have hlz4 : 4 ≤ Real.log (X ^ (1 / v)) := by
    simpa using Real.log_le_log (Real.exp_pos 4) hz
  have hlog_eq : Real.log (Real.log (X ^ (1 / u))) - Real.log (Real.log (X ^ (1 / v))) =
      Real.log (v / u) := by
    rw [Real.log_rpow hX0, Real.log_rpow hX0, one_div_mul_eq_div, one_div_mul_eq_div,
      Real.log_div hlX.ne' hu0.ne', Real.log_div hlX.ne' hv0.ne', Real.log_div hv0.ne' hu0.ne']
    ring
  have h30 : 30 / Real.log (X ^ (1 / v)) ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

open Nat.SemiSmoothInternal

/-- Quantitative upper bound `12 / (Real.log z) ^ 2` on the prime-reciprocal-square sum over
`(⌊z⌋₊, ⌊y⌋₊]` when `Real.exp 4 ≤ z`. -/
theorem Nat.SemiSmoothInternal.sum_prime_inv_sq_le {z y : ℝ} (hz : Real.exp 4 ≤ z) :
    ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 / (p : ℝ) ^ 2) ≤ 12 / (Real.log z) ^ 2 := by
  have hz0 : 0 < z := (Real.exp_pos 4).trans_le hz
  have hexp1 : Real.exp 1 < z := (Real.exp_lt_exp.mpr (by norm_num)).trans_le hz
  have hlz : 4 ≤ Real.log z := by simpa using Real.log_le_log (Real.exp_pos 4) hz
  have hlz_pos : 0 < Real.log z := by linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  set P := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime
  have hsum_eq : ∑ p ∈ P, (1 / (p : ℝ) ^ 2) =
      ∑ p ∈ P, (if p.Prime ∧ z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rw [ite_eq_left ⟨hp_pr, (Nat.floor_lt hz0.le).mp (Finset.mem_Ioc.mp hpI).1⟩]
  rw [hsum_eq]
  calc ∑ p ∈ P, (if p.Prime ∧ z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0)
      ≤ ∑' p : ℕ, (if p.Prime ∧ z < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) :=
        (EulerProduct.summable_prime_gt_one_div_sq z).sum_le_tsum P
          fun _ _ ↦ by split_ifs <;> positivity
    _ ≤ 4 * Real.log 4 / (z * Real.log z) := EulerProduct.tsum_prime_gt_one_div_sq_le hexp1
    _ ≤ 12 / (z * Real.log z) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 12 / (Real.log z) ^ 2 := by
        refine div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlz_pos) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right
          (by linarith [Real.log_le_sub_one_of_pos hz0]) hlz_pos.le

/-- The finite set of squarefree positive integers `n ≤ W` having exactly `k` prime factors,
all lying in `P`. -/
noncomputable def Nat.SemiSmoothInternal.sqfreeK (P : Finset ℕ) (k : ℕ) (W : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊W⌋₊).filter fun n ↦ Squarefree n ∧ n.primeFactors ⊆ P ∧ n.primeFactors.card = k

@[simp]
theorem Nat.SemiSmoothInternal.mem_sqfreeK {P : Finset ℕ} {k : ℕ} {W : ℝ} {n : ℕ} :
    n ∈ sqfreeK P k W ↔
      (1 ≤ n ∧ n ≤ ⌊W⌋₊) ∧ Squarefree n ∧ n.primeFactors ⊆ P ∧ n.primeFactors.card = k := by
  simp [sqfreeK]

/-- The count of ordered `k`-tuples of primes in `P` whose product is at most `W`. -/
noncomputable def Nat.SemiSmoothInternal.tupleCount (P : Finset ℕ) : ℕ → ℝ → ℕ
  | 0, W => if 1 ≤ W then 1 else 0
  | k + 1, W => ∑ p ∈ P, tupleCount P k (W / (p : ℝ))

@[simp]
theorem Nat.SemiSmoothInternal.tupleCount_zero (P : Finset ℕ) (W : ℝ) :
    tupleCount P 0 W = if 1 ≤ W then 1 else 0 :=
  rfl

@[simp]
theorem Nat.SemiSmoothInternal.tupleCount_succ (P : Finset ℕ) (k : ℕ) (W : ℝ) :
    tupleCount P (k + 1) W = ∑ p ∈ P, tupleCount P k (W / (p : ℝ)) :=
  rfl

/-- Reduction of `Nat.semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v))` to the sum of squarefree
`k`-prime-factor counts `sqfreeK P k X` for `2 ≤ k ≤ ⌊v⌋₊`. -/
theorem Nat.SemiSmoothInternal.abs_semiSmoothCount_sub_sum_sqfreeK_le {u₀ u v X : ℝ}
    (hu₀ : 1 < u₀) (hu : u₀ ≤ u) (huv : u < v) (hX : 2 ≤ X) (hz : Real.exp 4 ≤ X ^ (1 / v)) :
    |(Nat.semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) -
        ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, ((sqfreeK ((Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter
          Nat.Prime) k X).card : ℝ)| ≤
      (12 + 1 / ((1 - 1 / u₀) / 2) ^ 2) * X / (Real.log (X ^ (1 / v))) ^ 2 := by
  set z : ℝ := X ^ (1 / v); set y : ℝ := X ^ (1 / u)
  set P := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime; set S := Nat.semiSmoothUpTo X y z
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans hu₀; have hu1 : 1 < u := hu₀.trans_le hu
  have hu_pos : 0 < u := zero_lt_one.trans hu1; have hv_pos : 0 < v := hu_pos.trans huv
  have hX1 : 1 < X := one_lt_two.trans_le hX; have hX0 : 0 < X := zero_lt_one.trans hX1
  have hz0 : 0 < z := (Real.exp_pos 4).trans_le hz; have hy0 : 0 < y := Real.rpow_pos_of_pos hX0 _
  have hzy : z ≤ y :=
    Real.rpow_le_rpow_of_exponent_le hX1.le (one_div_le_one_div_of_le hu_pos huv.le)
  have hlz4 : 4 ≤ Real.log z := by simpa using Real.log_le_log (Real.exp_pos 4) hz
  have hlz_pos : 0 < Real.log z := by linarith
  have hlz_eq : Real.log z = Real.log X / v := by dsimp [z]; rw [Real.log_rpow hX0]; ring
  have hlz_le_lX : Real.log z ≤ Real.log X := by
    rw [hlz_eq]; exact _root_.div_le_self (Real.log_nonneg hX1.le) (hu1.trans huv).le
  have hmemP : ∀ {n : ℕ}, n ∈ S → n.primeFactors ⊆ P := fun {n} hn p hp ↦ by
    rcases (Nat.mem_semiSmoothUpTo.mp hn).2 p hp with ⟨hzp, hpy⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt hz0.le).mpr hzp, (Nat.le_floor_iff hy0.le).mpr hpy⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  set S_sq := S.filter Squarefree; set S_nsq := S.filter fun n ↦ ¬ Squarefree n
  have hsplit1 : S.card = S_sq.card + S_nsq.card :=
    (Finset.card_filter_add_card_filter_not Squarefree).symm
  have hnsq_le : (S_nsq.card : ℝ) ≤ 12 * X / (Real.log z) ^ 2 := by
    have hsub : S_nsq ⊆ P.biUnion fun p ↦ (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ p * p ∣ n) := by
      intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnS, hnsq⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
      rcases hnsq with ⟨p, hp_pr, hpp_dvd⟩
      have hn0 : n ≠ 0 := by have := (Nat.mem_semiSmoothUpTo.mp hnS).1.1; omega
      exact Finset.mem_biUnion.mpr ⟨p, hmemP hnS (Nat.mem_primeFactors.mpr
        ⟨hp_pr, dvd_trans (dvd_mul_right p p) hpp_dvd, hn0⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (Nat.mem_semiSmoothUpTo.mp hnS).1, hpp_dvd⟩⟩
    have hdiv_card : ∀ p ∈ P,
        (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ p * p ∣ n)).card : ℝ) ≤ X / (p : ℝ) ^ 2 := by
      intro p hp; have hpp_pos : 0 < p * p :=
        Nat.mul_pos (Finset.mem_filter.mp hp).2.pos (Finset.mem_filter.mp hp).2.pos
      have hcard_nat : ((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ p * p ∣ n)).card ≤
          (Finset.Icc 1 (⌊X⌋₊ / (p * p))).card := by
        refine Finset.card_le_card_of_injOn (fun n ↦ n / (p * p)) (fun n hn ↦ ?_)
          (fun a ha b hb h ↦ ?_)
        · rcases Finset.mem_filter.mp hn with ⟨hnI, q, rfl⟩
          have hq_pos : 0 < q := by by_contra hq0; simp [Nat.eq_zero_of_not_pos hq0] at hnI
          dsimp only; rw [Nat.mul_div_cancel_left q hpp_pos]
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, Nat.le_div_iff_mul_le hpp_pos
            |>.mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hnI).2)⟩)
        · dsimp only at h
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, h]
      simp only [Nat.card_Icc, add_tsub_cancel_right] at hcard_nat
      calc (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ p * p ∣ n)).card : ℝ)
          ≤ ((⌊X⌋₊ / (p * p) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ (⌊X⌋₊ : ℝ) / ((p * p : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ X / (p : ℝ) ^ 2 := by
            rw [Nat.cast_mul, ← sq]
            exact div_le_div_of_nonneg_right (Nat.floor_le hX0.le) (by positivity)
    calc (S_nsq.card : ℝ)
        ≤ ∑ p ∈ P, (((Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ p * p ∣ n)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, X / (p : ℝ) ^ 2 := Finset.sum_le_sum hdiv_card
      _ = X * ∑ p ∈ P, (1 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_one_div _ _
      _ ≤ 12 * X / (Real.log z) ^ 2 :=
          (mul_le_mul_of_nonneg_left (sum_prime_inv_sq_le hz) hX0.le).trans_eq (by ring)
  set S_sq1 := S_sq.filter fun n ↦ n.primeFactors.card ≤ 1
  set S_sq2 := S_sq.filter fun n ↦ ¬ n.primeFactors.card ≤ 1
  have hsplit2 : S_sq.card = S_sq1.card + S_sq2.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  set η : ℝ := (1 - 1 / u₀) / 2
  have hη_pos : 0 < η := _root_.div_pos (sub_pos.mpr ((div_lt_one hu₀_pos).mpr hu₀)) two_pos
  have hsq1_le : (S_sq1.card : ℝ) ≤ (1 / η ^ 2) * X / (Real.log z) ^ 2 := by
    have hsub_y : S_sq1 ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_sq0, _⟩
      rcases Finset.mem_filter.mp hn_sq0 with ⟨hnS, hsq⟩
      have hn1 := (Nat.mem_semiSmoothUpTo.mp hnS).1.1
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      interval_cases hcard : n.primeFactors.card
      · rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty] at hprod; subst hprod
        have hy1 : (1 : ℝ) ≤ y := (Real.one_le_exp (by norm_num)).trans (hz.trans hzy)
        exact Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff hy0.le).mpr (by exact_mod_cast hy1)⟩
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
        rw [hp_eq, Finset.prod_singleton] at hprod; subst hprod
        have hpP : p ∈ P := hmemP hnS (by rw [hp_eq]; exact Finset.mem_singleton_self p)
        exact Finset.mem_Icc.mpr ⟨hn1, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).2⟩
    have hlog_rpow : Real.log X ≤ (1 / η) * X ^ η := by
      rw [one_div_mul_eq_div, le_div_iff₀' hη_pos, ← Real.log_rpow hX0]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0 η)]
    have hlz_sq : (Real.log z) ^ 2 ≤ (1 / η ^ 2) * X ^ (1 - 1 / u₀) := by
      calc (Real.log z) ^ 2 ≤ (Real.log X) ^ 2 := sq_le_sq' (by linarith) hlz_le_lX
        _ ≤ ((1 / η) * X ^ η) ^ 2 := sq_le_sq' (by linarith [Real.log_pos hX1]) hlog_rpow
        _ = (1 / η ^ 2) * (X ^ η) ^ (2 : ℝ) := by rw [mul_pow, one_div_pow, Real.rpow_two]
        _ = (1 / η ^ 2) * X ^ (1 - 1 / u₀) := by
            rw [← Real.rpow_mul hX0.le]; congr 2; dsimp [η]; ring
    calc (S_sq1.card : ℝ)
        ≤ ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_y
      _ ≤ X ^ (1 / u₀) := (by simp [Nat.floor_le hy0.le] : ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) ≤ y).trans
          (Real.rpow_le_rpow_of_exponent_le hX1.le (one_div_le_one_div_of_le hu₀_pos hu))
      _ ≤ (1 / η ^ 2) * X / (Real.log z) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hlz_pos)]
          calc X ^ (1 / u₀) * (Real.log z) ^ 2
              ≤ X ^ (1 / u₀) * ((1 / η ^ 2) * X ^ (1 - 1 / u₀)) :=
                mul_le_mul_of_nonneg_left hlz_sq (by positivity)
            _ = (1 / η ^ 2) * X := by
                rw [mul_left_comm, ← Real.rpow_add hX0, add_sub_cancel, Real.rpow_one]
  have hsq2_eq : S_sq2.card = ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (sqfreeK P k X).card := by
    have hbi : S_sq2 = (Finset.Icc 2 ⌊v⌋₊).biUnion (fun k ↦ sqfreeK P k X) := by
      ext n; simp only [S_sq2, S_sq, S, sqfreeK, Finset.mem_filter, Nat.mem_semiSmoothUpTo,
        Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hnI, hnP⟩, hsq⟩, hk2⟩
        refine ⟨n.primeFactors.card, ⟨by omega, ?_⟩, hnI, hsq,
          hmemP (Nat.mem_semiSmoothUpTo.mpr ⟨hnI, hnP⟩), rfl⟩
        have hlog_n : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          rw [Nat.cast_prod,
            Real.log_prod fun p hp ↦ (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne']
        have hgt : (n.primeFactors.card : ℝ) * Real.log z < Real.log (n : ℝ) := by
          rw [hlog_n, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
            fun p hp ↦ Real.log_lt_log hz0 (hnP p hp).1
        have hle_X : Real.log (n : ℝ) ≤ v * Real.log z := by
          have h1 := Real.log_le_log (Nat.cast_pos.mpr hnI.1) ((Nat.le_floor_iff hX0.le).mp hnI.2)
          have hvz : Real.log X = v * Real.log z := by rw [hlz_eq]; field_simp [hv_pos.ne']
          linarith
        exact (Nat.le_floor_iff hv_pos.le).mpr
          (lt_of_mul_lt_mul_right (hgt.trans_le hle_X) hlz_pos.le).le
      · rintro ⟨k, ⟨hk2, _⟩, hnI, hsq, hsubP, rfl⟩
        refine ⟨⟨⟨hnI, fun p hp ↦ ?_⟩, hsq⟩, by omega⟩
        rcases Finset.mem_filter.mp (hsubP hp) with ⟨hpI, _⟩
        exact ⟨(Nat.floor_lt hz0.le).mp (Finset.mem_Ioc.mp hpI).1,
          (Nat.le_floor_iff hy0.le).mp (Finset.mem_Ioc.mp hpI).2⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 2 ⌊v⌋₊) : Set ℕ) (fun k ↦ sqfreeK P k X) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hni hnj ↦ hij <| by
        rw [← (Finset.mem_filter.mp hni).2.2.2, ← (Finset.mem_filter.mp hnj).2.2.2]
    rw [hbi, Finset.card_biUnion hdisj]
  have hcount_eq : (Nat.semiSmoothCount X y z : ℝ) -
      ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, ((sqfreeK P k X).card : ℝ) =
      (S_sq1.card : ℝ) + (S_nsq.card : ℝ) := by
    rw [Nat.semiSmoothCount_def, hsplit1, hsplit2, hsq2_eq]; push_cast; ring
  rw [hcount_eq, abs_of_nonneg (by positivity)]
  have hsum := _root_.add_le_add hsq1_le hnsq_le
  exact hsum.trans_eq (by ring)

private lemma tupleCount_le_mul_pow (P : Finset ℕ) (k : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (tupleCount P k W : ℝ) ≤ W * (∑ p ∈ P, (1 / (p : ℝ))) ^ k := by
  induction k generalizing W with
  | zero =>
    simp only [tupleCount, pow_zero, mul_one]
    split_ifs with h
    · exact_mod_cast h
    · simpa using hW
  | succ k ih =>
    simp only [tupleCount, Nat.cast_sum]
    calc ∑ p ∈ P, (tupleCount P k (W / (p : ℝ)) : ℝ)
        ≤ ∑ p ∈ P, (W / (p : ℝ)) * (∑ q ∈ P, (1 / (q : ℝ))) ^ k :=
          Finset.sum_le_sum fun p _ ↦ ih (div_nonneg hW (Nat.cast_nonneg p))
      _ = W * (∑ q ∈ P, (1 / (q : ℝ))) ^ (k + 1) := by
          rw [pow_succ, ← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma card_sqfreeK_zero (P : Finset ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (sqfreeK P 0 W).card = tupleCount P 0 W := by
  simp only [tupleCount]; split_ifs with h1
  · have heq : sqfreeK P 0 W = {1} := by
      ext n; simp only [sqfreeK, Finset.mem_filter, Finset.mem_Icc, Finset.card_eq_zero,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hsq, _, hpf⟩ ↦ by
        have hpr := Nat.prod_primeFactors_of_squarefree hsq
        rw [hpf, Finset.prod_empty] at hpr; exact hpr.symm,
        by rintro rfl; exact ⟨⟨le_rfl, (Nat.le_floor_iff hW).mpr (by exact_mod_cast h1)⟩,
          squarefree_one, by simp, Nat.primeFactors_one⟩⟩
    rw [heq, Finset.card_singleton]
  · rw [show sqfreeK P 0 W = ∅ by simp [sqfreeK, Nat.floor_eq_zero.mpr (lt_of_not_ge h1)],
      Finset.card_empty]

private lemma div_mem_sqfreeK_of_mul {P : Finset ℕ} {p q k : ℕ} {V : ℝ}
    (hp : p.Prime) (hV : 0 ≤ V) (hm : p * q ∈ sqfreeK P (k + 1) V) :
    q ∈ sqfreeK P k (V / (p : ℝ)) ∧ ¬ p ∣ q := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rcases Finset.mem_filter.mp hm with ⟨hmI, hmsq, hmsub, hmcard⟩
  rcases Nat.squarefree_mul_iff.mp hmsq with ⟨hcop, _, hqsq⟩
  have hndvd : ¬ p ∣ q := hp.coprime_iff_not_dvd.mp hcop
  have hpf : (p * q).primeFactors = insert p q.primeFactors := by
    rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
  rw [hpf, Finset.insert_subset_iff] at hmsub
  rw [hpf, Finset.card_insert_of_notMem (fun h ↦ hndvd (Nat.dvd_of_mem_primeFactors h))] at hmcard
  have hq1 : 1 ≤ q := by by_contra hq0; simp [Nat.eq_zero_of_not_pos hq0] at hmI
  have hq_le : q ≤ ⌊V / (p : ℝ)⌋₊ := (Nat.le_floor_iff (div_nonneg hV hp_pos.le)).mpr <|
    (le_div_iff₀' hp_pos).mpr (by exact_mod_cast (Nat.le_floor_iff hV).mp (Finset.mem_Icc.mp hmI).2)
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, hqsq, hmsub.2, by omega⟩, hndvd⟩

private lemma card_sqfreeK_succ_mul {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ) {W : ℝ}
    (hW : 0 ≤ W) :
    (k + 1) * (sqfreeK P (k + 1) W).card =
      ∑ p ∈ P, ((sqfreeK P k (W / (p : ℝ))).filter (fun m ↦ ¬ p ∣ m)).card := by
  have hsum_n : ∑ p ∈ P, ((sqfreeK P (k + 1) W).filter (fun n ↦ p ∈ n.primeFactors)).card =
      (k + 1) * (sqfreeK P (k + 1) W).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ n ∈ sqfreeK P (k + 1) W,
        (∑ x ∈ P, if x ∈ n.primeFactors then 1 else 0) = k + 1 := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨_, _, hsub, hcard⟩
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, hcard]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum_n]
  refine Finset.sum_congr rfl fun p hpP ↦ (Finset.card_bij (fun m _ ↦ p * m) ?_ ?_ ?_).symm
  · intro m hm; have hp := hP p hpP; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rcases Finset.mem_filter.mp hm with ⟨hmK, hndvd⟩
    rcases Finset.mem_filter.mp hmK with ⟨hmI, hmsq, hmsub, hmcard⟩
    have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hndvd
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hpm_le : p * m ≤ ⌊W⌋₊ := (Nat.le_floor_iff hW).mpr <| by
      calc ((p * m : ℕ) : ℝ) = (p : ℝ) * (m : ℝ) := Nat.cast_mul p m
        _ ≤ (p : ℝ) * (W / (p : ℝ)) := mul_le_mul_of_nonneg_left ((Nat.le_floor_iff
            (div_nonneg hW hp_pos.le)).mp (Finset.mem_Icc.mp hmI).2) hp_pos.le
        _ = W := mul_div_cancel₀ W hp_pos.ne'
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hp.pos (Finset.mem_Icc.mp hmI).1, hpm_le⟩,
      Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hmsq⟩, ?_, ?_⟩, ?_⟩
    · rw [hpf]; exact Finset.insert_subset_iff.mpr ⟨hpP, hmsub⟩
    · rw [hpf, Finset.card_insert_of_notMem (fun h ↦ hndvd (Nat.dvd_of_mem_primeFactors h)), hmcard]
    · rw [hpf]; exact Finset.mem_insert_self p _
  · intro a _ b _ h; exact Nat.mul_left_cancel (hP p hpP).pos h
  · intro n hn; rcases Finset.mem_filter.mp hn with ⟨hnK, hp_mem⟩
    have hpm : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_mem)
    rw [← hpm] at hnK
    rcases div_mem_sqfreeK_of_mul (hP p hpP) hW hnK with ⟨hqK, hndvd⟩
    exact ⟨n / p, Finset.mem_filter.mpr ⟨hqK, hndvd⟩, hpm⟩

/-- Comparison between `k! * (sqfreeK P k W).card` and the ordered prime-tuple count
`tupleCount P k W`. -/
theorem Nat.SemiSmoothInternal.factorial_mul_card_sqfreeK_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    k.factorial * (sqfreeK P k W).card ≤ tupleCount P k W := by
  induction k generalizing W with
  | zero => simp [card_sqfreeK_zero P hW]
  | succ k ih =>
    rw [Nat.factorial_succ, mul_comm (k + 1) k.factorial, mul_assoc, card_sqfreeK_succ_mul hP k hW,
      Finset.mul_sum, tupleCount]
    exact Finset.sum_le_sum fun p _ ↦
      (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans
        (ih (div_nonneg hW (Nat.cast_nonneg p)))

/-- Quantitative upper bound on `tupleCount P k W - k! * (sqfreeK P k W).card` from repeated
prime factors. -/
theorem Nat.SemiSmoothInternal.tupleCount_sub_factorial_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (tupleCount P k W : ℝ) - (k.factorial : ℝ) * ((sqfreeK P k W).card : ℝ) ≤
      (k : ℝ) ^ 2 * W * ((∑ p ∈ P, (1 / (p : ℝ))) + 1) ^ k * (∑ p ∈ P, (1 / (p : ℝ) ^ 2)) := by
  set M := ∑ p ∈ P, (1 / (p : ℝ)); set S2 := ∑ p ∈ P, (1 / (p : ℝ) ^ 2)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  induction k generalizing W with
  | zero => simp [card_sqfreeK_zero P hW]
  | succ k ih =>
    have hrec : (tupleCount P (k + 1) W : ℝ) -
        ((k + 1).factorial : ℝ) * ((sqfreeK P (k + 1) W).card : ℝ) =
        ∑ p ∈ P, ((tupleCount P k (W / (p : ℝ)) : ℝ) -
          (k.factorial : ℝ) * ((sqfreeK P k (W / (p : ℝ))).card : ℝ)) +
        ∑ p ∈ P, (k.factorial : ℝ) *
          (((sqfreeK P k (W / (p : ℝ))).filter (fun m ↦ p ∣ m)).card : ℝ) := by
      have hcard := congrArg (Nat.cast (R := ℝ)) (card_sqfreeK_succ_mul hP k hW)
      rw [Nat.cast_mul, Nat.cast_sum] at hcard
      rw [Nat.factorial_succ, Nat.cast_mul, show ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) *
          ((sqfreeK P (k + 1) W).card : ℝ) =
        (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ((sqfreeK P (k + 1) W).card : ℝ)) by ring,
        hcard, tupleCount, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp := congrArg (Nat.cast (R := ℝ))
        ((sqfreeK P k (W / (p : ℝ))).card_filter_add_card_filter_not (fun m ↦ p ∣ m))
      push_cast at hp; rw [← hp]; ring
    rw [hrec]
    have hterm1 : ∑ p ∈ P, ((tupleCount P k (W / (p : ℝ)) : ℝ) -
          (k.factorial : ℝ) * ((sqfreeK P k (W / (p : ℝ))).card : ℝ)) ≤
        (k : ℝ) ^ 2 * W * (M + 1) ^ (k + 1) * S2 := by
      calc ∑ p ∈ P, ((tupleCount P k (W / (p : ℝ)) : ℝ) -
              (k.factorial : ℝ) * ((sqfreeK P k (W / (p : ℝ))).card : ℝ))
          ≤ ∑ p ∈ P, ((k : ℝ) ^ 2 * W * (M + 1) ^ k * S2) * (1 / (p : ℝ)) :=
            Finset.sum_le_sum fun p _ ↦
              (ih (div_nonneg hW (Nat.cast_nonneg p))).trans_eq (by ring)
        _ = (k : ℝ) ^ 2 * W * (M * (M + 1) ^ k) * S2 := by
            rw [← Finset.mul_sum]; dsimp [M]; ring
        _ ≤ (k : ℝ) ^ 2 * W * (M + 1) ^ (k + 1) * S2 := by
            have hmp : M * (M + 1) ^ k ≤ (M + 1) ^ (k + 1) := by
              calc M * (M + 1) ^ k ≤ (M + 1) * (M + 1) ^ k :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = (M + 1) ^ (k + 1) := by ring
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmp (by positivity)) hS2_nn
    have hterm2 : ∑ p ∈ P, (k.factorial : ℝ) *
          (((sqfreeK P k (W / (p : ℝ))).filter (fun m ↦ p ∣ m)).card : ℝ) ≤
        (k : ℝ) * W * (M + 1) ^ (k + 1) * S2 := by
      cases k with
      | zero =>
        have hemp : ∀ p ∈ P, (sqfreeK P 0 (W / (p : ℝ))).filter (fun m ↦ p ∣ m) = ∅ := by
          intro p hpP; ext m; simp only [Finset.mem_filter, sqfreeK, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hmI, _, _, hm0⟩, hdvd⟩
          exact absurd (Nat.mem_primeFactors.mpr
            ⟨hP p hpP, hdvd, by have := (Finset.mem_Icc.mp hmI).1; omega⟩)
            (by rw [Finset.card_eq_zero.mp hm0]; simp)
        rw [Finset.sum_eq_zero fun p hp ↦ by rw [hemp p hp]; simp]; simp
      | succ j =>
        change _ ≤ ((j + 1 : ℕ) : ℝ) * W * (M + 1) ^ (j + 2) * S2
        have hbad : ∀ p ∈ P, ((j + 1).factorial : ℝ) *
              (((sqfreeK P (j + 1) (W / (p : ℝ))).filter (fun m ↦ p ∣ m)).card : ℝ) ≤
            ((j + 1 : ℕ) : ℝ) * (W / (p : ℝ) ^ 2) * (M + 1) ^ (j + 2) := by
          intro p hpP; have hp := hP p hpP; set U : ℝ := W / (p : ℝ) ^ 2
          have hU : 0 ≤ U := div_nonneg hW (by positivity)
          have hinj : ((sqfreeK P (j + 1) (W / (p : ℝ))).filter (fun m ↦ p ∣ m)).card ≤
              (sqfreeK P j U).card := by
            refine Finset.card_le_card_of_injOn (fun m ↦ m / p) (fun m hm ↦ ?_)
              (fun a ha b hb h ↦ ?_)
            · rcases Finset.mem_filter.mp hm with ⟨hmK, q, rfl⟩
              dsimp only; rw [Nat.mul_div_cancel_left q hp.pos]
              have hdiv := (div_mem_sqfreeK_of_mul hp (div_nonneg hW (Nat.cast_nonneg p)) hmK).1
              rw [div_div, ← sq] at hdiv; exact Finset.mem_coe.mpr hdiv
            · dsimp only at h
              rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, h]
          have h1a : (j.factorial : ℝ) * ((sqfreeK P j U).card : ℝ) ≤ (tupleCount P j U : ℝ) := by
            exact_mod_cast factorial_mul_card_sqfreeK_le hP j hU
          have hpow : M ^ j ≤ (M + 1) ^ (j + 2) := (pow_le_pow_left₀ hM_nn (by linarith) j).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
          rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
          refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by exact_mod_cast hinj)
            (by positivity)).trans (h1a.trans (tupleCount_le_mul_pow P j hU)))
            (by positivity)).trans ?_
          rw [mul_assoc ((j + 1 : ℕ) : ℝ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hU) (by positivity)
        calc ∑ p ∈ P, ((j + 1).factorial : ℝ) *
                (((sqfreeK P (j + 1) (W / (p : ℝ))).filter (fun m ↦ p ∣ m)).card : ℝ)
            ≤ ∑ p ∈ P, ((j + 1 : ℕ) : ℝ) * W * (M + 1) ^ (j + 2) * (1 / (p : ℝ) ^ 2) :=
              Finset.sum_le_sum fun p hp ↦ (hbad p hp).trans_eq (by ring)
          _ = ((j + 1 : ℕ) : ℝ) * W * (M + 1) ^ (j + 2) * S2 := (Finset.mul_sum _ _ _).symm
    have hsum12 := _root_.add_le_add hterm1 hterm2
    have hk_sq : (k : ℝ) ^ 2 + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    refine hsum12.trans ?_
    calc (k : ℝ) ^ 2 * W * (M + 1) ^ (k + 1) * S2 + (k : ℝ) * W * (M + 1) ^ (k + 1) * S2
        = ((k : ℝ) ^ 2 + (k : ℝ)) * (W * (M + 1) ^ (k + 1) * S2) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * W * (M + 1) ^ (k + 1) * S2 :=
          (mul_le_mul_of_nonneg_right hk_sq (by positivity)).trans_eq (by ring)

/-- Discrete prime-sum analogue of `friedlanderSimplexAux`. -/
noncomputable def Nat.SemiSmoothInternal.discreteSimplex
    (P : Finset ℕ) (X u v : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => friedlanderSimplexAux 1 u v s
  | k + 2, s => ∑ p ∈ P, (1 / (p : ℝ)) *
      discreteSimplex P X u v (k + 1) (s + Real.log (p : ℝ) / Real.log X)

@[simp]
theorem Nat.SemiSmoothInternal.discreteSimplex_zero (P : Finset ℕ) (X u v s : ℝ) :
    discreteSimplex P X u v 0 s = 0 :=
  rfl

@[simp]
theorem Nat.SemiSmoothInternal.discreteSimplex_one (P : Finset ℕ) (X u v s : ℝ) :
    discreteSimplex P X u v 1 s = friedlanderSimplexAux 1 u v s :=
  rfl

/-- Recursive prime-sum formula for `discreteSimplex P X u v (k + 2) s`. -/
theorem Nat.SemiSmoothInternal.discreteSimplex_add_two
    (P : Finset ℕ) (X u v : ℝ) (k : ℕ) (s : ℝ) :
    discreteSimplex P X u v (k + 2) s =
      ∑ p ∈ P, (1 / (p : ℝ)) *
        discreteSimplex P X u v (k + 1) (s + Real.log (p : ℝ) / Real.log X) :=
  rfl

/-- Chebyshev prime-counting approximation of `tupleCount P (m + 2) (X / D₀)` by
`(X / D₀ / Real.log X) * discreteSimplex P X u v (m + 2) (Real.log D₀ / Real.log X)`. -/
theorem Nat.SemiSmoothInternal.abs_tupleCount_sub_discreteSimplex_le {u v X C_π : ℝ}
    (hu : 1 < u) (huv : u < v) (hX : 2 ≤ X) (hz : Real.exp 4 ≤ X ^ (1 / v))
    (hC_π_pos : 0 < C_π)
    (hπ : ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - x / Real.log x)| ≤ C_π * x / (Real.log x) ^ 2) :
    ∀ (m : ℕ) {D₀ : ℝ}, 0 < D₀ →
      |(tupleCount ((Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime)
            (m + 2) (X / D₀) : ℝ) -
          ((X / D₀) / Real.log X) *
            discreteSimplex ((Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime)
              X u v (m + 2) (Real.log D₀ / Real.log X)| ≤
        (C_π * (∑ p ∈ (Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime,
              (1 / (p : ℝ))) + 2 * (C_π + 1) ^ 2) *
          (∑ p ∈ (Finset.Ioc ⌊X ^ (1 / v)⌋₊ ⌊X ^ (1 / u)⌋₊).filter Nat.Prime,
            (1 / (p : ℝ))) ^ m *
          (X / (Real.log (X ^ (1 / v))) ^ 2) * (1 / D₀) := by
  set z : ℝ := X ^ (1 / v); set y : ℝ := X ^ (1 / u)
  set P := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime; set M := ∑ p ∈ P, (1 / (p : ℝ))
  have hu0 : 0 < u := zero_lt_one.trans hu; have hv0 : 0 < v := hu0.trans huv
  have hX1 : 1 < X := one_lt_two.trans_le hX; have hX0 : 0 < X := zero_lt_one.trans hX1
  have hlX_pos : 0 < Real.log X := Real.log_pos hX1
  have hz0 : 0 < z := (Real.exp_pos 4).trans_le hz
  have hz2 : 2 ≤ z := by linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  have hy0 : 0 < y := Real.rpow_pos_of_pos hX0 _
  have hzy : z ≤ y :=
    Real.rpow_le_rpow_of_exponent_le hX1.le (one_div_le_one_div_of_le hu0 huv.le)
  have hlz4 : 4 ≤ Real.log z := by simpa using Real.log_le_log (Real.exp_pos 4) hz
  have hlz_pos : 0 < Real.log z := by linarith
  have hly_pos : 0 < Real.log y := hlz_pos.trans_le (Real.log_le_log hz0 hzy)
  have hlz_eq : Real.log z = Real.log X / v := by dsimp [z]; rw [Real.log_rpow hX0]; ring
  have hly_eq : Real.log y = Real.log X / u := by dsimp [y]; rw [Real.log_rpow hX0]; ring
  have hπ_ub : ∀ {t : ℝ}, z ≤ t → (⌊t⌋₊.primeCounting : ℝ) ≤ (C_π + 1) * t / Real.log t := by
    intro t hzt; have ht0 : 0 < t := hz0.trans_le hzt
    have hlt1 : 1 ≤ Real.log t := by linarith [Real.log_le_log hz0 hzt]
    have hlt_pos : 0 < Real.log t := zero_lt_one.trans_le hlt1
    have h1 := (abs_le.mp (hπ t (hz2.trans hzt))).2
    have h2 : C_π * t / (Real.log t) ^ 2 ≤ C_π * t / Real.log t :=
      div_le_div_of_nonneg_left (by positivity) hlt_pos
        (by rw [sq]; exact le_mul_of_one_le_right hlt_pos.le hlt1)
    linarith [show t / Real.log t + C_π * t / Real.log t = (C_π + 1) * t / Real.log t by ring]
  have hfilt_ub : ∀ {b D : ℝ}, z ≤ b → 0 < D →
      ((P.filter (fun p : ℕ ↦ (p : ℝ) < (X / b) / D)).card : ℝ) * ((C_π + 1) * b / Real.log b) ≤
        (C_π + 1) ^ 2 * (X / (Real.log z) ^ 2) * (1 / D) := by
    intro b D hzb hD; have hb_pos : 0 < b := hz0.trans_le hzb
    have hlb_ge : Real.log z ≤ Real.log b := Real.log_le_log hz0 hzb
    set Q := (X / b) / D
    by_cases hQz : Q ≤ z
    · have hemp : P.filter (fun p : ℕ ↦ (p : ℝ) < Q) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hpP
        linarith [(Nat.floor_lt hz0.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1]
      rw [hemp]; simp only [Finset.card_empty, CharP.cast_eq_zero, zero_mul]; positivity
    · push Not at hQz
      have hsub : P.filter (fun p : ℕ ↦ (p : ℝ) < Q) ⊆ Nat.primesLE ⌊Q⌋₊ := fun p hp ↦
        Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (hz0.trans hQz).le).mpr
          (Finset.mem_filter.mp hp).2.le, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
      have hcard_Q :
          ((P.filter (fun p : ℕ ↦ (p : ℝ) < Q)).card : ℝ) ≤ (C_π + 1) * Q / Real.log z :=
        ((by exact_mod_cast Finset.card_le_card hsub :
            ((P.filter (fun p : ℕ ↦ (p : ℝ) < Q)).card : ℝ) ≤
              ((Nat.primesLE ⌊Q⌋₊).card : ℝ)).trans_eq
          (by exact_mod_cast Nat.primesLE_card_eq_primeCounting _)).trans ((hπ_ub hQz.le).trans
          (div_le_div_of_nonneg_left (by positivity) hlz_pos (Real.log_le_log hz0 hQz.le)))
      have hb_le : (C_π + 1) * b / Real.log b ≤ (C_π + 1) * b / Real.log z :=
        div_le_div_of_nonneg_left (by positivity) hlz_pos hlb_ge
      exact (mul_le_mul hcard_Q hb_le (div_nonneg (by positivity) (hlz_pos.trans_le hlb_ge).le)
        (by positivity)).trans_eq (by dsimp [Q]; field_simp [hb_pos.ne', hD.ne', hlz_pos.ne'])
  intro m
  induction m with
  | zero =>
    intro D₀ hD₀; simp only [Nat.zero_add, pow_zero, mul_one]
    have hdiff_eq : (tupleCount P 2 (X / D₀) : ℝ) -
        ((X / D₀) / Real.log X) * discreteSimplex P X u v 2 (Real.log D₀ / Real.log X) =
        ∑ p ∈ P, ((tupleCount P 1 (X / (D₀ * (p : ℝ))) : ℝ) -
          ((X / (D₀ * (p : ℝ))) / Real.log X) *
            friedlanderSimplexAux 1 u v (Real.log (D₀ * (p : ℝ)) / Real.log X)) := by
      rw [tupleCount, discreteSimplex, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hpP ↦ ?_
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Finset.mem_filter.mp hpP).2.pos
      rw [discreteSimplex, div_div, Real.log_mul hD₀.ne' hp_pos.ne', add_div]; congr 1; ring
    rw [hdiff_eq]
    have hpt : ∀ p ∈ P,
        |(tupleCount P 1 (X / (D₀ * (p : ℝ))) : ℝ) -
          ((X / (D₀ * (p : ℝ))) / Real.log X) *
            friedlanderSimplexAux 1 u v (Real.log (D₀ * (p : ℝ)) / Real.log X)| ≤
        C_π * (X / (Real.log z) ^ 2) * (1 / D₀) * (1 / (p : ℝ)) +
          (if (p : ℝ) < (X / z) / D₀ then (C_π + 1) * z / Real.log z else 0) +
          (if (p : ℝ) < (X / y) / D₀ then (C_π + 1) * y / Real.log y else 0) := by
      intro p hpP; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Finset.mem_filter.mp hpP).2.pos
      have hDp_pos : 0 < D₀ * (p : ℝ) := mul_pos hD₀ hp_pos
      set W := X / (D₀ * (p : ℝ)); have hW_pos : 0 < W := _root_.div_pos hX0 hDp_pos
      have h1s : 1 - Real.log (D₀ * (p : ℝ)) / Real.log X = Real.log W / Real.log X := by
        dsimp [W]; rw [Real.log_div hX0.ne' hDp_pos.ne']; field_simp [hlX_pos.ne']
      have ht1_eq : tupleCount P 1 W = (P.filter (fun q : ℕ ↦ (q : ℝ) ≤ W)).card := by
        simp only [tupleCount, Finset.card_filter]; refine Finset.sum_congr rfl fun q hqP ↦ ?_
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_filter.mp hqP).2.pos
        by_cases hqW : (q : ℝ) ≤ W
        · rw [ite_eq_left ((one_le_div hq_pos).mpr hqW), ite_eq_left hqW]
        · rw [ite_eq_right (fun h ↦ hqW ((one_le_div hq_pos).mp h)), ite_eq_right hqW]
      by_cases hWz : W ≤ z
      · have hemp : P.filter (fun q : ℕ ↦ (q : ℝ) ≤ W) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hqP
          linarith [(Nat.floor_lt hz0.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqP).1).1]
        have hnot_cond : ¬ (1 / v < 1 - Real.log (D₀ * (p : ℝ)) / Real.log X ∧
            1 - Real.log (D₀ * (p : ℝ)) / Real.log X ≤ 1 / u) := by
          rintro ⟨hc1, _⟩; rw [h1s, div_lt_div_iff₀ hv0 hlX_pos, one_mul] at hc1
          have := Real.log_le_log hW_pos hWz; rw [hlz_eq, le_div_iff₀ hv0] at this; linarith
        rw [ht1_eq, hemp, Finset.card_empty, Nat.cast_zero, friedlanderSimplexAux_one,
          ite_eq_right hnot_cond, mul_zero, sub_self, abs_zero]
        refine add_nonneg (add_nonneg (by positivity) ?_) ?_ <;> split_ifs <;> positivity
      · push Not at hWz
        have hp_lt_Xz : (p : ℝ) < (X / z) / D₀ := by
          rw [lt_div_iff₀' hD₀, lt_div_iff₀' hz0]
          exact (lt_div_iff₀ hDp_pos).mp hWz |>.trans_eq (by ring)
        by_cases hWy : W ≤ y
        · have hc1 : 1 / v < 1 - Real.log (D₀ * (p : ℝ)) / Real.log X := by
            rw [h1s, div_lt_div_iff₀ hv0 hlX_pos, one_mul]
            exact (div_le_iff₀ hv0).mp hlz_eq.ge |>.trans_lt
              (mul_lt_mul_of_pos_right (Real.log_lt_log hz0 hWz) hv0)
          have hc2 : 1 - Real.log (D₀ * (p : ℝ)) / Real.log X ≤ 1 / u := by
            rw [h1s, div_le_div_iff₀ hlX_pos hu0, one_mul]
            exact (mul_le_mul_of_nonneg_right (Real.log_le_log hW_pos hWy) hu0.le).trans_eq
              (by rw [hly_eq]; field_simp [hu0.ne'])
          have hP_W : P.filter (fun q : ℕ ↦ (q : ℝ) ≤ W) =
              (Finset.Ioc ⌊z⌋₊ ⌊W⌋₊).filter Nat.Prime := by
            ext q; simp only [P, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨fun ⟨⟨⟨hzq, _⟩, hq⟩, hqW⟩ ↦ ⟨⟨hzq, (Nat.le_floor_iff hW_pos.le).mpr hqW⟩, hq⟩,
              fun ⟨⟨hzq, hqW⟩, hq⟩ ↦ ⟨⟨⟨hzq, hqW.trans (Nat.floor_mono hWy)⟩, hq⟩,
                (Nat.le_floor_iff hW_pos.le).mp hqW⟩⟩
          have hcard_W : (((Finset.Ioc ⌊z⌋₊ ⌊W⌋₊).filter Nat.Prime).card : ℝ) =
              (⌊W⌋₊.primeCounting : ℝ) - (⌊z⌋₊.primeCounting : ℝ) := by
            have hsub_pr : Nat.primesLE ⌊z⌋₊ ⊆ Nat.primesLE ⌊W⌋₊ := fun q hq ↦
              Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hq).1.trans (Nat.floor_mono hWz.le),
                (Nat.mem_primesLE.mp hq).2⟩
            rw [← primesLE_sdiff_eq_Ioc, Finset.card_sdiff_of_subset hsub_pr,
              Nat.cast_sub (Finset.card_le_card hsub_pr),
              Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
          have hlW_pos : 0 < Real.log W := hlz_pos.trans (Real.log_lt_log hz0 hWz)
          have hmain_eq : (W / Real.log X) *
              friedlanderSimplexAux 1 u v (Real.log (D₀ * (p : ℝ)) / Real.log X) =
              W / Real.log W := by
            rw [friedlanderSimplexAux_one, ite_eq_left ⟨hc1, hc2⟩, h1s]
            field_simp [hlX_pos.ne', hlW_pos.ne']
          rw [ht1_eq, hP_W, hcard_W, hmain_eq, ite_eq_left hp_lt_Xz]
          have h1 := (hπ W (hz2.trans hWz.le)).trans
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlz_pos)
              (sq_le_sq' (by linarith) (Real.log_le_log hz0 hWz.le)))
          have h1_eq : C_π * W / (Real.log z) ^ 2 =
              C_π * (X / (Real.log z) ^ 2) * (1 / D₀) * (1 / (p : ℝ)) := by
            dsimp [W]; field_simp [hD₀.ne', hp_pos.ne', hlz_pos.ne']
          have h2 : |(⌊z⌋₊.primeCounting : ℝ)| ≤ (C_π + 1) * z / Real.log z := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hπ_ub le_rfl
          have htri := abs_sub_le_add_abs'
            ((⌊W⌋₊.primeCounting : ℝ) - W / Real.log W) (⌊z⌋₊.primeCounting : ℝ)
          have hnn3 : 0 ≤ (if (p : ℝ) < (X / y) / D₀ then (C_π + 1) * y / Real.log y else 0) := by
            split_ifs <;> positivity
          rw [show (⌊W⌋₊.primeCounting : ℝ) - (⌊z⌋₊.primeCounting : ℝ) - W / Real.log W =
            ((⌊W⌋₊.primeCounting : ℝ) - W / Real.log W) - (⌊z⌋₊.primeCounting : ℝ) by ring]
          linarith
        · push Not at hWy
          have hp_lt_Xy : (p : ℝ) < (X / y) / D₀ := by
            rw [lt_div_iff₀' hD₀, lt_div_iff₀' hy0]
            exact (lt_div_iff₀ hDp_pos).mp hWy |>.trans_eq (by ring)
          have hnot_cond : ¬ (1 / v < 1 - Real.log (D₀ * (p : ℝ)) / Real.log X ∧
              1 - Real.log (D₀ * (p : ℝ)) / Real.log X ≤ 1 / u) := by
            rintro ⟨_, hc2⟩; rw [h1s] at hc2
            have hlt : Real.log y < Real.log W := Real.log_lt_log hy0 hWy
            rw [hly_eq] at hlt
            have := (div_le_iff₀ hlX_pos).mp hc2; have := (div_lt_iff₀ hu0).mp hlt
            linarith [show (1 / u) * Real.log X = Real.log X / u by ring]
          have hP_le_y : ((P.filter (fun q : ℕ ↦ (q : ℝ) ≤ W)).card : ℝ) ≤
              (C_π + 1) * y / Real.log y := by
            have hsub_y : P.filter (fun q : ℕ ↦ (q : ℝ) ≤ W) ⊆ Nat.primesLE ⌊y⌋₊ := fun q hq ↦
              Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp hq).1).1).2,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
            exact ((by exact_mod_cast Finset.card_le_card hsub_y :
              ((P.filter (fun q : ℕ ↦ (q : ℝ) ≤ W)).card : ℝ) ≤
                ((Nat.primesLE ⌊y⌋₊).card : ℝ)).trans_eq
              (by exact_mod_cast Nat.primesLE_card_eq_primeCounting _)).trans (hπ_ub hzy)
          rw [ht1_eq, friedlanderSimplexAux_one, ite_eq_right hnot_cond, mul_zero, sub_zero,
            abs_of_nonneg (Nat.cast_nonneg _), ite_eq_left hp_lt_Xz, ite_eq_left hp_lt_Xy]
          linarith [show 0 ≤ C_π * (X / (Real.log z) ^ 2) * (1 / D₀) * (1 / (p : ℝ)) by positivity,
            show 0 ≤ (C_π + 1) * z / Real.log z by positivity]
    calc |∑ p ∈ P, ((tupleCount P 1 (X / (D₀ * (p : ℝ))) : ℝ) -
            ((X / (D₀ * (p : ℝ))) / Real.log X) *
              friedlanderSimplexAux 1 u v (Real.log (D₀ * (p : ℝ)) / Real.log X))|
        ≤ ∑ p ∈ P, (C_π * (X / (Real.log z) ^ 2) * (1 / D₀) * (1 / (p : ℝ)) +
            (if (p : ℝ) < (X / z) / D₀ then (C_π + 1) * z / Real.log z else 0) +
            (if (p : ℝ) < (X / y) / D₀ then (C_π + 1) * y / Real.log y else 0)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = C_π * M * (X / (Real.log z) ^ 2) * (1 / D₀) +
            ((P.filter (fun p : ℕ ↦ (p : ℝ) < (X / z) / D₀)).card : ℝ) *
              ((C_π + 1) * z / Real.log z) +
            ((P.filter (fun p : ℕ ↦ (p : ℝ) < (X / y) / D₀)).card : ℝ) *
              ((C_π + 1) * y / Real.log y) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          dsimp [M]; ring
      _ ≤ (C_π * M + 2 * (C_π + 1) ^ 2) * (X / (Real.log z) ^ 2) * (1 / D₀) := by
          linarith [hfilt_ub le_rfl hD₀, hfilt_ub hzy hD₀]
  | succ m ih =>
    intro D₀ hD₀
    have hrec : (tupleCount P (m + 3) (X / D₀) : ℝ) -
        ((X / D₀) / Real.log X) * discreteSimplex P X u v (m + 3) (Real.log D₀ / Real.log X) =
        ∑ q ∈ P, ((tupleCount P (m + 2) (X / (D₀ * (q : ℝ))) : ℝ) -
          ((X / (D₀ * (q : ℝ))) / Real.log X) *
            discreteSimplex P X u v (m + 2) (Real.log (D₀ * (q : ℝ)) / Real.log X)) := by
      rw [tupleCount, discreteSimplex, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hqP ↦ ?_
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_filter.mp hqP).2.pos
      rw [div_div, Real.log_mul hD₀.ne' hq_pos.ne', add_div]; congr 1; ring
    rw [hrec]
    calc |∑ q ∈ P, ((tupleCount P (m + 2) (X / (D₀ * (q : ℝ))) : ℝ) -
            ((X / (D₀ * (q : ℝ))) / Real.log X) *
              discreteSimplex P X u v (m + 2) (Real.log (D₀ * (q : ℝ)) / Real.log X))|
        ≤ ∑ q ∈ P, ((C_π * M + 2 * (C_π + 1) ^ 2) * M ^ m *
            (X / (Real.log z) ^ 2) * (1 / D₀)) * (1 / (q : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hqP ↦
            (ih (mul_pos hD₀ (Nat.cast_pos.mpr (Finset.mem_filter.mp hqP).2.pos))).trans_eq
              (by ring))
      _ = (C_π * M + 2 * (C_π + 1) ^ 2) * M ^ (m + 1) * (X / (Real.log z) ^ 2) * (1 / D₀) := by
          rw [← Finset.mul_sum, pow_succ M m]; dsimp [M]; ring

/-- Reindexing a sum over `Finset.Icc 2 ⌊v⌋₊` into a `Finset.range (⌊v⌋₊ - 1)` sum shifted by
`2`. -/
theorem Nat.SemiSmoothInternal.sum_Icc_two_eq_sum_range (f : ℕ → ℝ) {v : ℝ} (hv : 1 ≤ v) :
    ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, f k = ∑ m ∈ Finset.range (⌊v⌋₊ - 1), f (m + 2) := by
  have hv1 : 1 ≤ ⌊v⌋₊ := (Nat.le_floor_iff (zero_le_one.trans hv)).mpr (by exact_mod_cast hv)
  rw [show Finset.Icc 2 ⌊v⌋₊ = Finset.Ico (0 + 2) (⌊v⌋₊ - 1 + 2) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    ← Finset.sum_Ico_add' f 0 (⌊v⌋₊ - 1) 2, Nat.Ico_zero_eq_range]

end SemiSmoothLattice
