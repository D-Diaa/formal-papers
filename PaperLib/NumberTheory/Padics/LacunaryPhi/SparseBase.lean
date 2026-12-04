module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Base-$p$ Representation Uniqueness

This module formalizes the sparse base-$p$ representation uniqueness lemma valid for every integer
base $p \ge 2$ (including $p = 2$). It forms the arithmetic core of the $R[T; T^{-1}]$-linear
independence of the $p$-coprime auxiliary series $H_{a_1,\dots,a_r}(X)$.

## Main declarations

- `PaperLib.PowerSeries.lacunarySparseGapSum`: the weighted sparse power sum
  $\sum_{i=0}^{r-1} a_i p^{2 d (r - i)}$.
- `PaperLib.PowerSeries.lacunarySparseWeightedSum`: the general decreasing-exponent weighted sum
  $\sum_{j=0}^{s-1} b_j p^{n_j}$.
- `PaperLib.PowerSeries.lacunary_sparse_unique`: if $\sum_{i=0}^{r-1} a_i p^{2d(r-i)} =
  \sum_{j=0}^{s-1} b_j p^{n_j} + c$ with $1 \le a_i, b_j \le d$, $p \nmid a_i$, $p \nmid b_j$,
  $|c| \le d$, $r \ge s \ge 1$, and $n_0 > \dots > n_{s-1} \ge 0$, then $r = s$, $c = 0$,
  $a_i = b_i$, and $n_i = 2d(r - i)$.
- `PaperLib.PowerSeries.lacunary_sparse_not_unique_of_not_coprime`: sharpness witness showing the
  lemma fails when $p \mid a_i$ is allowed.
-/

public section

namespace PaperLib.PowerSeries

section SparseBase

/-- The sparse base-$p$ gap sum $\sum_{i : \mathrm{Fin}\, r} a(i)\, p^{2 d (r - i)}$. -/
@[expose] def lacunarySparseGapSum (p d r : ℕ) (a : Fin r → ℕ) : ℤ :=
  ∑ i : Fin r, (a i : ℤ) * (p : ℤ) ^ (2 * d * (r - i.1))

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunarySparseGapSum`. -/
theorem lacunarySparseGapSum_def (p d r : ℕ) (a : Fin r → ℕ) :
    lacunarySparseGapSum p d r a = ∑ i : Fin r, (a i : ℤ) * (p : ℤ) ^ (2 * d * (r - i.1)) :=
  rfl

/-- Evaluation of `PaperLib.PowerSeries.lacunarySparseGapSum` at `r = 0`. -/
@[simp]
theorem lacunarySparseGapSum_zero (p d : ℕ) (a : Fin 0 → ℕ) :
    lacunarySparseGapSum p d 0 a = 0 := by
  simp [lacunarySparseGapSum_def]

/-- Evaluation of `PaperLib.PowerSeries.lacunarySparseGapSum` at `r = 1`. -/
@[simp]
theorem lacunarySparseGapSum_one (p d : ℕ) (a : Fin 1 → ℕ) :
    lacunarySparseGapSum p d 1 a = (a 0 : ℤ) * (p : ℤ) ^ (2 * d) := by
  simp [lacunarySparseGapSum_def]

/-- The weighted decreasing-exponent power sum $\sum_{j : \mathrm{Fin}\, s} b(j)\, p^{n(j)}$. -/
@[expose] def lacunarySparseWeightedSum (p s : ℕ) (b n : Fin s → ℕ) : ℤ :=
  ∑ j : Fin s, (b j : ℤ) * (p : ℤ) ^ (n j)

/-- Unfolding lemma for `PaperLib.PowerSeries.lacunarySparseWeightedSum`. -/
theorem lacunarySparseWeightedSum_def (p s : ℕ) (b n : Fin s → ℕ) :
    lacunarySparseWeightedSum p s b n = ∑ j : Fin s, (b j : ℤ) * (p : ℤ) ^ (n j) :=
  rfl

/-- Evaluation of `PaperLib.PowerSeries.lacunarySparseWeightedSum` at `s = 0`. -/
@[simp]
theorem lacunarySparseWeightedSum_zero (p : ℕ) (b n : Fin 0 → ℕ) :
    lacunarySparseWeightedSum p 0 b n = 0 := by
  simp [lacunarySparseWeightedSum_def]

/-- Evaluation of `PaperLib.PowerSeries.lacunarySparseWeightedSum` at `s = 1`. -/
@[simp]
theorem lacunarySparseWeightedSum_one (p : ℕ) (b n : Fin 1 → ℕ) :
    lacunarySparseWeightedSum p 1 b n = (b 0 : ℤ) * (p : ℤ) ^ (n 0) := by
  simp [lacunarySparseWeightedSum_def]

private lemma int_lt_pow_d {p d : ℕ} (hp : 2 ≤ p) : (d : ℤ) < (p : ℤ) ^ d := by
  have h1 : d < 2 ^ d := Nat.lt_pow_self (by decide : 1 < 2)
  have h2 : (2 : ℤ) ^ d ≤ (p : ℤ) ^ d :=
    pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) (by exact_mod_cast hp) d
  have h1' : (d : ℤ) < (2 : ℤ) ^ d := by exact_mod_cast h1
  exact lt_of_lt_of_le h1' h2

private lemma abs_le_implies_lt_pow_d {p d : ℕ} {c : ℤ} (hp : 2 ≤ p)
    (hc : |c| ≤ (d : ℤ)) : |c| < (p : ℤ) ^ d :=
  lt_of_le_of_lt hc (int_lt_pow_d hp)

private lemma lacunarySparseGapSum_succ {p d r : ℕ} (a : Fin (r + 1) → ℕ) :
    lacunarySparseGapSum p d (r + 1) a =
      lacunarySparseGapSum p d r (fun i ↦ a i.castSucc) * (p : ℤ) ^ (2 * d) +
        (a ⟨r, Nat.lt_succ_self r⟩ : ℤ) * (p : ℤ) ^ (2 * d) := by
  rw [lacunarySparseGapSum_def, lacunarySparseGapSum_def, Fin.sum_univ_castSucc, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, mul_assoc]
    rw [← pow_add]
    congr 2
    have hi : i.1 < r := i.isLt
    have heq : 2 * (d * (r + 1 - i.1)) = 2 * (d * (r - i.1)) + 2 * d := by
      have : r + 1 - i.1 = (r - i.1) + 1 := by omega
      rw [this]
      ring
    exact heq
  · simp [Fin.last]

private lemma lacunary_sparse_base_one {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    {a b n : Fin 1 → ℕ} {c : ℤ} (ha : 1 ≤ a 0 ∧ a 0 ≤ d ∧ ¬ p ∣ a 0)
    (hb : 1 ≤ b 0 ∧ b 0 ≤ d ∧ ¬ p ∣ b 0) (hc : |c| ≤ d)
    (heq : (a 0 : ℤ) * (p : ℤ) ^ (2 * d) = (b 0 : ℤ) * (p : ℤ) ^ (n 0) + c) :
    c = 0 ∧ a 0 = b 0 ∧ n 0 = 2 * d := by
  have hp_pos : (0 : ℤ) < p := by positivity
  have hpd_pos : (0 : ℤ) < (p : ℤ) ^ d := pow_pos hp_pos d
  have hp2d_pos : (0 : ℤ) < (p : ℤ) ^ (2 * d) := pow_pos hp_pos (2 * d)
  have hcd : |c| < (p : ℤ) ^ d := abs_le_implies_lt_pow_d hp hc
  have hdp2d : (d : ℤ) < (p : ℤ) ^ (2 * d) := by
    have : (p : ℤ) ^ d < (p : ℤ) ^ (2 * d) := by
      gcongr
      · exact_mod_cast (by omega : 1 < p)
      · omega
    exact (int_lt_pow_d hp).trans this
  have hn_cases : n 0 = 2 * d := by
    rcases lt_trichotomy (n 0) (2 * d) with hlt | heqn | hgt
    · by_cases hnd : d < n 0
      · have hdvd1 : (p : ℤ) ^ (n 0) ∣ (a 0 : ℤ) * (p : ℤ) ^ (2 * d) :=
          dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hlt.le) _
        have hdvd2 : (p : ℤ) ^ (n 0) ∣ (b 0 : ℤ) * (p : ℤ) ^ (n 0) := dvd_mul_left _ _
        have hdvd_c : (p : ℤ) ^ (n 0) ∣ c := by
          have : c = (a 0 : ℤ) * (p : ℤ) ^ (2 * d) - (b 0 : ℤ) * (p : ℤ) ^ (n 0) := by linarith
          rw [this]
          exact dvd_sub hdvd1 hdvd2
        have hc_lt : |c| < (p : ℤ) ^ (n 0) := by
          refine hcd.trans ?_
          gcongr
          exact_mod_cast (by omega : 1 < p)
        have hc0 : c = 0 := Int.eq_zero_of_abs_lt_dvd hdvd_c hc_lt
        rw [hc0, add_zero] at heq
        have hk : 2 * d = n 0 + (2 * d - n 0) := by omega
        rw [hk, pow_add, ← mul_assoc] at heq
        have hbn : (a 0 : ℤ) * (p : ℤ) ^ (2 * d - n 0) = b 0 :=
          mul_right_cancel₀ (pow_pos hp_pos (n 0)).ne' (by linarith)
        have hpdvd : (p : ℤ) ∣ b 0 := by
          rw [← hbn]
          exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
        exact absurd (Int.natCast_dvd_natCast.mp hpdvd) hb.2.2
      · have hn_le_d : n 0 ≤ d := Nat.le_of_not_lt hnd
        have h1 : (b 0 : ℤ) * (p : ℤ) ^ (n 0) ≤ (d : ℤ) * (p : ℤ) ^ d := by
          refine mul_le_mul (by exact_mod_cast hb.2.1) ?_ (by positivity) (by positivity)
          exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) hn_le_d
        have h2 : c ≤ (p : ℤ) ^ d - 1 := by
          have : c ≤ (d : ℤ) := (le_abs_self c).trans hc
          have : (d : ℤ) ≤ (p : ℤ) ^ d - 1 := by linarith [int_lt_pow_d (d := d) hp]
          linarith
        have h3 : (d : ℤ) ≤ (p : ℤ) ^ d - 1 := by linarith [int_lt_pow_d (d := d) hp]
        have hupp : (b 0 : ℤ) * (p : ℤ) ^ (n 0) + c ≤
            ((p : ℤ) ^ d - 1) * (p : ℤ) ^ d + ((p : ℤ) ^ d - 1) := by
          have : (d : ℤ) * (p : ℤ) ^ d ≤ ((p : ℤ) ^ d - 1) * (p : ℤ) ^ d := by
            nlinarith [h3, hpd_pos]
          linarith
        have hsq : ((p : ℤ) ^ d - 1) * (p : ℤ) ^ d + ((p : ℤ) ^ d - 1) =
            (p : ℤ) ^ (2 * d) - 1 := by
          rw [two_mul, pow_add]; ring
        have hlow : (p : ℤ) ^ (2 * d) ≤ (a 0 : ℤ) * (p : ℤ) ^ (2 * d) :=
          le_mul_of_one_le_left hp2d_pos.le (by exact_mod_cast ha.1)
        linarith
    · exact heqn
    · have hdvd1 : (p : ℤ) ^ (2 * d + 1) ∣ (b 0 : ℤ) * (p : ℤ) ^ (n 0) :=
        dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hgt) _
      have hdvd2d : (p : ℤ) ^ (2 * d) ∣ (a 0 : ℤ) * (p : ℤ) ^ (2 * d) := dvd_mul_left _ _
      have hdvd2d' : (p : ℤ) ^ (2 * d) ∣ (b 0 : ℤ) * (p : ℤ) ^ (n 0) :=
        (pow_dvd_pow (p : ℤ) (Nat.le_succ (2 * d))).trans hdvd1
      have hdvd_c : (p : ℤ) ^ (2 * d) ∣ c := by
        have : c = (a 0 : ℤ) * (p : ℤ) ^ (2 * d) - (b 0 : ℤ) * (p : ℤ) ^ (n 0) := by linarith
        rw [this]
        exact dvd_sub hdvd2d hdvd2d'
      have hc0 : c = 0 := Int.eq_zero_of_abs_lt_dvd hdvd_c (lt_of_le_of_lt hc hdp2d)
      rw [hc0, add_zero] at heq
      have hdvd_a : (p : ℤ) ^ (2 * d + 1) ∣ (a 0 : ℤ) * (p : ℤ) ^ (2 * d) := heq ▸ hdvd1
      rw [pow_succ'] at hdvd_a
      have hpa : (p : ℤ) ∣ a 0 := Int.dvd_of_mul_dvd_mul_right hp2d_pos.ne' hdvd_a
      exact absurd (Int.natCast_dvd_natCast.mp hpa) ha.2.2
  rw [hn_cases] at heq
  have hdvd_c : (p : ℤ) ^ (2 * d) ∣ c := ⟨(a 0 : ℤ) - (b 0 : ℤ), by linarith⟩
  have hc0 : c = 0 := Int.eq_zero_of_abs_lt_dvd hdvd_c (lt_of_le_of_lt hc hdp2d)
  rw [hc0, add_zero] at heq
  have hab : (a 0 : ℤ) = (b 0 : ℤ) := mul_right_cancel₀ hp2d_pos.ne' heq
  exact ⟨hc0, by exact_mod_cast hab, hn_cases⟩

private lemma tail_sum_nonneg_and_bound {p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (b_tail n_tail : List ℕ) (hn_lt : ∀ x ∈ n_tail, x < 2 * d)
    (hn_dec : n_tail.Pairwise (· > ·)) (hb : ∀ x ∈ b_tail, x ≤ d) (c : ℤ) (hc : |c| ≤ d)
    (hlen : b_tail.length = n_tail.length) {b : ℤ}
    (hb_eq : ∑ i : Fin b_tail.length,
        (b_tail[i] : ℤ) * (p : ℤ) ^ (n_tail[i]'(hlen ▸ i.isLt)) + c = b * (p : ℤ) ^ (2 * d)) :
    0 ≤ b ∧ b ≤ d := by
  have hp_pos : (0 : ℤ) < p := by positivity
  have hp2d_pos : (0 : ℤ) < (p : ℤ) ^ (2 * d) := pow_pos hp_pos (2 * d)
  have hsum_nonneg : 0 ≤ ∑ i : Fin b_tail.length,
      (b_tail[i] : ℤ) * (p : ℤ) ^ (n_tail[i]'(hlen ▸ i.isLt)) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hcd : -(p : ℤ) ^ (2 * d) < c := by
    have h1 : -(d : ℤ) ≤ c := neg_le_of_abs_le hc
    have h2 : (d : ℤ) < (p : ℤ) ^ (2 * d) := by
      have : (p : ℤ) ^ d < (p : ℤ) ^ (2 * d) :=
        pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < p)) (by omega)
      exact (int_lt_pow_d hp).trans this
    linarith
  have _hbp_gt : -(p : ℤ) ^ (2 * d) < b * (p : ℤ) ^ (2 * d) := by linarith
  have hb_nonneg : 0 ≤ b := by
    by_contra hlt
    have _hble : b ≤ -1 := by linarith
    have : b * (p : ℤ) ^ (2 * d) ≤ -(p : ℤ) ^ (2 * d) := by nlinarith [hp2d_pos]
    linarith
  have hnodup : n_tail.Nodup := hn_dec.nodup
  have hsum_ub : ∑ i : Fin b_tail.length,
      (b_tail[i] : ℤ) * (p : ℤ) ^ (n_tail[i]'(hlen ▸ i.isLt)) ≤
      (d : ℤ) * ∑ k ∈ Finset.range (2 * d), (p : ℤ) ^ k := by
    have h1 : ∑ i : Fin b_tail.length,
        (b_tail[i] : ℤ) * (p : ℤ) ^ (n_tail[i]'(hlen ▸ i.isLt)) ≤
        ∑ i : Fin b_tail.length, (d : ℤ) * (p : ℤ) ^ (n_tail[i]'(hlen ▸ i.isLt)) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hb _ (List.getElem_mem i.isLt)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfun_eq : (∑ i : Fin b_tail.length, (p : ℤ) ^ (n_tail[i]'(hlen ▸ i.isLt))) =
        ∑ i : Fin n_tail.length, (p : ℤ) ^ n_tail[i] :=
      Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    rw [hfun_eq]
    have hinj : Function.Injective fun i : Fin n_tail.length ↦ n_tail[i] := by
      intro i j hij
      have := (List.nodup_iff_injective_getElem.1 hnodup) (by simpa using hij)
      exact Fin.ext (congrArg Fin.val this)
    calc ∑ i : Fin n_tail.length, (p : ℤ) ^ n_tail[i]
        = ∑ x ∈ (Finset.univ.image fun i : Fin n_tail.length ↦ n_tail[i]), (p : ℤ) ^ x := by
          rw [Finset.sum_image (fun i _ j _ h ↦ hinj h)]
      _ ≤ ∑ k ∈ Finset.range (2 * d), (p : ℤ) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ by positivity
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
          exact Finset.mem_range.2 (hn_lt _ (List.getElem_mem i.isLt))
  have hgeom : ((p : ℤ) - 1) * ∑ k ∈ Finset.range (2 * d), (p : ℤ) ^ k = (p : ℤ) ^ (2 * d) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℤ) (2 * d)
  have hp_sub : (1 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have hgeom_le : ∑ k ∈ Finset.range (2 * d), (p : ℤ) ^ k ≤ (p : ℤ) ^ (2 * d) - 1 := by
    have : ∑ k ∈ Finset.range (2 * d), (p : ℤ) ^ k ≤
        ((p : ℤ) - 1) * ∑ k ∈ Finset.range (2 * d), (p : ℤ) ^ k :=
      le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ by positivity) hp_sub
    linarith
  have hbp_le : b * (p : ℤ) ^ (2 * d) ≤ (d : ℤ) * (p : ℤ) ^ (2 * d) := by
    have hc_le : c ≤ d := (le_abs_self c).trans hc
    nlinarith [hsum_ub, hgeom_le, hc_le, hb_eq]
  have hb_le : b ≤ d := by
    by_contra hgt
    have : (d : ℤ) + 1 ≤ b := by linarith
    have : ((d : ℤ) + 1) * (p : ℤ) ^ (2 * d) ≤ b * (p : ℤ) ^ (2 * d) := by nlinarith [hp2d_pos]
    linarith
  exact ⟨hb_nonneg, hb_le⟩

/-- **Sparse base-$p$ representation uniqueness**: for any integer $p \ge 2$, $d \ge 1$,
$r \ge s \ge 1$, coefficients $1 \le a_i, b_j \le d$ not divisible by $p$, integer $|c| \le d$, and
strictly decreasing exponents $n_0 > n_1 > \dots > n_{s-1} \ge 0$, the equation
$\sum_{i=0}^{r-1} a_i p^{2d(r - i)} = \sum_{j=0}^{s-1} b_j p^{n_j} + c$ forces $r = s$,
$c = 0$, $a_i = b_i$, and $n_i = 2d(r - i)$ for every $i$. -/
theorem lacunary_sparse_unique {p d r s : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hrs : s ≤ r)
    (hs : 1 ≤ s) (a : Fin r → ℕ) (b : Fin s → ℕ) (n : Fin s → ℕ) (c : ℤ)
    (ha : ∀ i : Fin r, 1 ≤ a i ∧ a i ≤ d ∧ ¬ p ∣ a i)
    (hb : ∀ j : Fin s, 1 ≤ b j ∧ b j ≤ d ∧ ¬ p ∣ b j)
    (hn : ∀ i j : Fin s, i < j → n j < n i) (hc : |c| ≤ d)
    (heq : lacunarySparseGapSum p d r a = lacunarySparseWeightedSum p s b n + c) :
    ∃ h : r = s, c = 0 ∧ ∀ i : Fin s, a (Fin.cast h.symm i) = b i ∧ n i = 2 * d * (r - i.1) := by
  induction r generalizing s c with
  | zero => omega
  | succ R ih =>
    rcases Nat.eq_zero_or_pos R with rfl | hR_pos
    · have hs1 : s = 1 := by omega
      subst hs1
      rw [lacunarySparseGapSum_one, lacunarySparseWeightedSum_one] at heq
      obtain ⟨hc0, hab, hn0⟩ := lacunary_sparse_base_one hp hd (ha 0) (hb 0) hc heq
      refine ⟨rfl, hc0, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      exact ⟨hab, by simpa using hn0⟩
    · have hp_pos : (0 : ℤ) < p := by positivity
      have hp2d_pos : (0 : ℤ) < (p : ℤ) ^ (2 * d) := pow_pos hp_pos (2 * d)
      let tFin := Finset.univ.filter fun j : Fin s ↦ 2 * d ≤ n j
      let t := tFin.card
      have ht_split : ∀ j : Fin s, j ∈ tFin ↔ j.1 < t := by
        have hn_anti : StrictAnti n := fun i j hij ↦ hn i j hij
        have hpred : ∀ j₁ j₂ : Fin s, j₁ ≤ j₂ → 2 * d ≤ n j₂ → 2 * d ≤ n j₁ := by
          intro j₁ j₂ hjle h2
          rcases eq_or_lt_of_le hjle with rfl | hlt
          · exact h2
          · exact h2.trans (hn_anti hlt).le
        intro j
        constructor
        · intro hj
          by_contra hnot
          have _hj_ge : t ≤ j.1 := Nat.le_of_not_lt hnot
          have hsub : (Finset.univ.filter fun k : Fin s ↦ k.1 ≤ j.1) ⊆ tFin := by
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_univ _, hpred k j (Fin.le_def.2 hk.2) (Finset.mem_filter.1 hj).2⟩
          have hcard : j.1 + 1 ≤ t := by
            have hle := Finset.card_le_card hsub
            have hfc : (Finset.univ.filter fun k : Fin s ↦ k.1 ≤ j.1).card = j.1 + 1 := by
              have him : (Finset.univ.filter fun k : Fin s ↦ k.1 ≤ j.1) =
                  (Finset.range (j.1 + 1)).attach.image fun k ↦
                    ⟨k.1, (Finset.mem_range.1 k.2).trans_le (Nat.lt_iff_add_one_le.1 j.isLt)⟩ := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Fin.ext_iff, Finset.mem_range, Subtype.exists]
                constructor
                · intro hk; exact ⟨k.1, Nat.lt_succ_of_le hk, rfl⟩
                · rintro ⟨m, hm, rfl⟩; exact Nat.lt_succ_iff.1 hm
              rw [him, Finset.card_image_of_injective _
                (fun x y h ↦ Subtype.ext (congrArg Fin.val h))]
              simp
            omega
          omega
        · intro hjt
          by_contra hnot
          have hnot_le : n j < 2 * d := Nat.lt_of_not_ge (by simpa [tFin] using hnot)
          have hsub : tFin ⊆ Finset.univ.filter fun k : Fin s ↦ k.1 < j.1 := by
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hkj
            exact (hnot_le.trans_le hk.2).not_ge (by
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hkj) with h | h
              · rw [Fin.ext h]
              · exact (hn_anti h).le)
          have hcard := Finset.card_le_card hsub
          have hfc : (Finset.univ.filter fun k : Fin s ↦ k.1 < j.1).card = j.1 := by
            have him : (Finset.univ.filter fun k : Fin s ↦ k.1 < j.1) =
                (Finset.range j.1).attach.image fun k ↦
                  ⟨k.1, (Finset.mem_range.1 k.2).trans j.isLt⟩ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Fin.ext_iff, Finset.mem_range, Subtype.exists]
              constructor
              · intro hk; exact ⟨k.1, hk, rfl⟩
              · rintro ⟨m, hm, rfl⟩; exact hm
            rw [him, Finset.card_image_of_injective _
              (fun x y h ↦ Subtype.ext (congrArg Fin.val h))]
            simp
          have : t ≤ j.1 := hcard.trans_eq hfc
          omega
      have ht_le_s : t ≤ s := tFin.card_le_univ.trans (by simp)
      have hsplit_sum : lacunarySparseWeightedSum p s b n =
          (∑ j : Fin t, (b ⟨j.1, j.isLt.trans_le ht_le_s⟩ : ℤ) *
            (p : ℤ) ^ (n ⟨j.1, j.isLt.trans_le ht_le_s⟩)) +
          ∑ j : Fin (s - t),
            (b ⟨t + j.1, by omega⟩ : ℤ) * (p : ℤ) ^ (n ⟨t + j.1, by omega⟩) := by
        rw [lacunarySparseWeightedSum_def]
        let f : Fin s → ℤ := fun j ↦ (b j : ℤ) * (p : ℤ) ^ (n j)
        let e' : Fin t ⊕ Fin (s - t) ≃ Fin s :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht_le_s))
        rw [← Fintype.sum_equiv e' _ f fun _ ↦ rfl, Fintype.sum_sum_type]
        congr 1
      have hhead_dvd : (p : ℤ) ^ (2 * d) ∣
          ∑ j : Fin t, (b ⟨j.1, j.isLt.trans_le ht_le_s⟩ : ℤ) *
            (p : ℤ) ^ (n ⟨j.1, j.isLt.trans_le ht_le_s⟩) := by
        refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) ?_) _
        exact (Finset.mem_filter.1 ((ht_split ⟨j.1, j.isLt.trans_le ht_le_s⟩).2 j.isLt)).2
      have htail_dvd : (p : ℤ) ^ (2 * d) ∣
          (∑ j : Fin (s - t), (b ⟨t + j.1, by omega⟩ : ℤ) * (p : ℤ) ^ (n ⟨t + j.1, by omega⟩)) +
            c := by
        have hlhs_dvd : (p : ℤ) ^ (2 * d) ∣ lacunarySparseGapSum p d (R + 1) a := by
          rw [lacunarySparseGapSum_succ]
          exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
        have heq_sub : (∑ j : Fin (s - t),
            (b ⟨t + j.1, by omega⟩ : ℤ) * (p : ℤ) ^ (n ⟨t + j.1, by omega⟩)) + c =
            lacunarySparseGapSum p d (R + 1) a -
              ∑ j : Fin t, (b ⟨j.1, j.isLt.trans_le ht_le_s⟩ : ℤ) *
                (p : ℤ) ^ (n ⟨j.1, j.isLt.trans_le ht_le_s⟩) := by
          linarith [heq, hsplit_sum]
        rw [heq_sub]
        exact dvd_sub hlhs_dvd hhead_dvd
      obtain ⟨b_carry, hb_carry_eq⟩ := htail_dvd
      rw [mul_comm] at hb_carry_eq
      have hb_carry_eq' : (∑ j : Fin (s - t),
          (b ⟨t + j.1, by omega⟩ : ℤ) * (p : ℤ) ^ (n ⟨t + j.1, by omega⟩)) + c =
          b_carry * (p : ℤ) ^ (2 * d) := hb_carry_eq
      let b_tail := List.ofFn fun j : Fin (s - t) ↦ b ⟨t + j.1, by omega⟩
      let n_tail := List.ofFn fun j : Fin (s - t) ↦ n ⟨t + j.1, by omega⟩
      have htail_len : b_tail.length = n_tail.length := by simp [b_tail, n_tail]
      have hb_carry_bounds : 0 ≤ b_carry ∧ b_carry ≤ d := by
        refine tail_sum_nonneg_and_bound hp hd b_tail n_tail ?_ ?_ ?_ c hc htail_len ?_
        · intro x hx
          rcases List.mem_ofFn.1 hx with ⟨j, rfl⟩
          by_contra hge
          have hge' : 2 * d ≤ n ⟨t + j.1, by omega⟩ := Nat.le_of_not_lt hge
          have hlt := (ht_split ⟨t + j.1, by omega⟩).1
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge'⟩)
          dsimp only at hlt
          omega
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [n_tail, List.getElem_ofFn]
          exact hn _ _ (Fin.lt_def.2 (by dsimp; omega))
        · intro x hx
          rcases List.mem_ofFn.1 hx with ⟨j, rfl⟩
          exact (hb _).2.1
        · have hsum_tail_eq :
              (∑ i : Fin b_tail.length,
                (b_tail[i] : ℤ) * (p : ℤ) ^ (n_tail[i]'(htail_len ▸ i.isLt))) =
              ∑ j : Fin (s - t), (b ⟨t + j.1, by omega⟩ : ℤ) *
                (p : ℤ) ^ (n ⟨t + j.1, by omega⟩) :=
            Fintype.sum_equiv (finCongr (List.length_ofFn (f := _))) _ _ fun i ↦ by
              simp [b_tail, n_tail]
          rw [hsum_tail_eq]
          exact hb_carry_eq'
      have hhead_shifted :
          (∑ j : Fin t, (b ⟨j.1, j.isLt.trans_le ht_le_s⟩ : ℤ) *
            (p : ℤ) ^ (n ⟨j.1, j.isLt.trans_le ht_le_s⟩)) =
          (∑ j : Fin t, (b ⟨j.1, j.isLt.trans_le ht_le_s⟩ : ℤ) *
            (p : ℤ) ^ (n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d)) * (p : ℤ) ^ (2 * d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjge : 2 * d ≤ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ :=
          (Finset.mem_filter.1 ((ht_split ⟨j.1, j.isLt.trans_le ht_le_s⟩).2 j.isLt)).2
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjge]
      have haR_val := ha ⟨R, Nat.lt_succ_self R⟩
      have hc'_abs : |b_carry - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ)| ≤ d := by
        rw [abs_le]
        constructor <;> linarith [hb_carry_bounds.1, hb_carry_bounds.2, haR_val.1, haR_val.2.1]
      have heq_red :
          lacunarySparseGapSum p d R (fun i ↦ a i.castSucc) =
            lacunarySparseWeightedSum p t (fun j ↦ b ⟨j.1, j.isLt.trans_le ht_le_s⟩)
              (fun j ↦ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d) +
              (b_carry - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ)) := by
        apply mul_right_cancel₀ hp2d_pos.ne'
        have hgap := lacunarySparseGapSum_succ (p := p) (d := d) a
        have htot : lacunarySparseGapSum p d R (fun i ↦ a i.castSucc) * (p : ℤ) ^ (2 * d) +
            (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) * (p : ℤ) ^ (2 * d) =
            (∑ j : Fin t, (b ⟨j.1, j.isLt.trans_le ht_le_s⟩ : ℤ) *
              (p : ℤ) ^ (n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d)) * (p : ℤ) ^ (2 * d) +
              b_carry * (p : ℤ) ^ (2 * d) := by
          linarith [hgap, heq, hsplit_sum, hhead_shifted, hb_carry_eq']
        rw [lacunarySparseWeightedSum_def, add_mul, sub_mul]
        linarith [htot]
      have ht_cases : t = 0 ∨ (1 ≤ t ∧ t ≤ R) ∨ t = R + 1 := by omega
      rcases ht_cases with ht0 | ⟨ht_pos, ht_le_R⟩ | ht_eq
      · have hzero : lacunarySparseWeightedSum p t (fun j ↦ b ⟨j.1, j.isLt.trans_le ht_le_s⟩)
            (fun j ↦ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d) = 0 := by
          rw [lacunarySparseWeightedSum_def]
          exact Finset.sum_eq_zero fun j _ ↦
            False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt ht0))
        rw [hzero, zero_add] at heq_red
        have hlow : (p : ℤ) ^ (2 * d) ≤ lacunarySparseGapSum p d R (fun i ↦ a i.castSucc) := by
          rw [lacunarySparseGapSum_def]
          let i0 : Fin R := ⟨0, hR_pos⟩
          have hterm : (p : ℤ) ^ (2 * d) ≤
              (a i0.castSucc : ℤ) * (p : ℤ) ^ (2 * d * (R - i0.1)) := by
            have h1 : (p : ℤ) ^ (2 * d) ≤ (p : ℤ) ^ (2 * d * (R - i0.1)) := by
              refine pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) ?_
              have : i0.1 = 0 := rfl
              rw [this, Nat.sub_zero]
              exact Nat.le_mul_of_pos_right _ hR_pos
            exact h1.trans (le_mul_of_one_le_left (by positivity)
              (by exact_mod_cast (ha i0.castSucc).1))
          have hsum_ge := Finset.single_le_sum (f := fun i : Fin R ↦
              (a i.castSucc : ℤ) * (p : ℤ) ^ (2 * d * (R - i.1)))
            (fun _ _ ↦ by positivity) (Finset.mem_univ i0)
          exact hterm.trans hsum_ge
        have hupp : b_carry - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) < (p : ℤ) ^ (2 * d) := by
          have : (d : ℤ) < (p : ℤ) ^ (2 * d) := by
            have : (p : ℤ) ^ d < (p : ℤ) ^ (2 * d) :=
              pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < p)) (by omega)
            exact (int_lt_pow_d hp).trans this
          linarith [hb_carry_bounds.2, haR_val.1]
        linarith
      · obtain ⟨hRt, hc_eq, _⟩ := ih ht_le_R ht_pos (fun i ↦ a i.castSucc)
          (fun j ↦ b ⟨j.1, j.isLt.trans_le ht_le_s⟩)
          (fun j ↦ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d)
          (b_carry - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ))
          (fun i ↦ ha i.castSucc)
          (fun j ↦ hb ⟨j.1, j.isLt.trans_le ht_le_s⟩)
          (fun i j hij ↦ by
            have hj : 2 * d ≤ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ :=
              (Finset.mem_filter.1 ((ht_split ⟨j.1, j.isLt.trans_le ht_le_s⟩).2 j.isLt)).2
            have hlt := hn ⟨i.1, i.isLt.trans_le ht_le_s⟩ ⟨j.1, j.isLt.trans_le ht_le_s⟩ hij
            omega)
          hc'_abs heq_red
        have hbc_eq : b_carry = (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) := by linarith
        rw [hbc_eq] at hb_carry_eq'
        have hs_cases : s = R ∨ s = R + 1 := by omega
        rcases hs_cases with hs_eq | hs_eq
        · have hst : s - t = 0 := by omega
          have hsum_zero : ∑ j : Fin (s - t), (b ⟨t + j.1, by omega⟩ : ℤ) *
              (p : ℤ) ^ (n ⟨t + j.1, by omega⟩) = 0 :=
            Finset.sum_eq_zero fun j _ ↦
              False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt hst))
          rw [hsum_zero, zero_add] at hb_carry_eq'
          have hupp : c < (p : ℤ) ^ (2 * d) := by
            have hdp2d : (d : ℤ) < (p : ℤ) ^ (2 * d) := by
              have : (p : ℤ) ^ d < (p : ℤ) ^ (2 * d) :=
                pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < p)) (by omega)
              exact (int_lt_pow_d hp).trans this
            linarith [(le_abs_self c).trans hc]
          have hlow : (p : ℤ) ^ (2 * d) ≤ (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) * (p : ℤ) ^ (2 * d) :=
            le_mul_of_one_le_left hp2d_pos.le (by exact_mod_cast haR_val.1)
          linarith
        · have hst1 : s - t = 1 := by omega
          have hR_lt_s : R < s := by omega
          have hsum_single : ∑ j : Fin (s - t), (b ⟨t + j.1, by omega⟩ : ℤ) *
              (p : ℤ) ^ (n ⟨t + j.1, by omega⟩) =
              (b ⟨R, hR_lt_s⟩ : ℤ) * (p : ℤ) ^ (n ⟨R, hR_lt_s⟩) := by
            let e : Fin 1 ≃ Fin (s - t) := finCongr hst1.symm
            rw [← Fintype.sum_equiv e _ (fun j ↦ (b ⟨t + j.1, by omega⟩ : ℤ) *
              (p : ℤ) ^ (n ⟨t + j.1, by omega⟩)) (fun _ ↦ rfl), Fintype.sum_unique]
            have hidx : (⟨t + (e default).1, by omega⟩ : Fin s) = ⟨R, hR_lt_s⟩ := by
              ext
              dsimp [e]
              omega
            rw [hidx]
          rw [hsum_single] at hb_carry_eq'
          have hnR_lt : n ⟨R, hR_lt_s⟩ < 2 * d := by
            by_contra hge
            have hlt := (ht_split ⟨R, hR_lt_s⟩).1
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
            dsimp only at hlt
            omega
          obtain ⟨_, _, hnR⟩ := lacunary_sparse_base_one hp hd
            (a := fun _ ↦ a ⟨R, Nat.lt_succ_self R⟩)
            (b := fun _ ↦ b ⟨R, hR_lt_s⟩)
            (n := fun _ ↦ n ⟨R, hR_lt_s⟩)
            haR_val (hb ⟨R, hR_lt_s⟩) hc hb_carry_eq'.symm
          exact absurd hnR hnR_lt.ne
      · have hs_eq : R + 1 = s := by omega
        subst hs_eq
        have hst : (R + 1) - t = 0 := by omega
        have hsum_zero : ∑ j : Fin ((R + 1) - t), (b ⟨t + j.1, by omega⟩ : ℤ) *
            (p : ℤ) ^ (n ⟨t + j.1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun j _ ↦
            False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt hst))
        rw [hsum_zero, zero_add] at hb_carry_eq'
        have hcd2d : |c| < (p : ℤ) ^ (2 * d) := by
          have : (p : ℤ) ^ d < (p : ℤ) ^ (2 * d) :=
            pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < p)) (by omega)
          exact hc.trans_lt ((int_lt_pow_d hp).trans this)
        have hc0 : c = 0 := Int.eq_zero_of_abs_lt_dvd ⟨b_carry, by linarith⟩ hcd2d
        rw [hc0] at hb_carry_eq'
        have hbc0 : b_carry = 0 := by
          by_contra hb0
          exact (Int.mul_ne_zero hb0 hp2d_pos.ne') hb_carry_eq'.symm
        rw [hbc0, zero_sub] at heq_red
        have hsplit_top :
            lacunarySparseWeightedSum p t (fun j ↦ b ⟨j.1, j.isLt.trans_le ht_le_s⟩)
              (fun j ↦ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d) =
            lacunarySparseWeightedSum p R (fun j ↦ b j.castSucc)
              (fun j ↦ n j.castSucc - 2 * d) +
              (b ⟨R, Nat.lt_succ_self R⟩ : ℤ) *
                (p : ℤ) ^ (n ⟨R, Nat.lt_succ_self R⟩ - 2 * d) := by
          have hwt : lacunarySparseWeightedSum p t (fun j ↦ b ⟨j.1, j.isLt.trans_le ht_le_s⟩)
              (fun j ↦ n ⟨j.1, j.isLt.trans_le ht_le_s⟩ - 2 * d) =
              lacunarySparseWeightedSum p (R + 1) b (fun j ↦ n j - 2 * d) := by
            rw [lacunarySparseWeightedSum_def, lacunarySparseWeightedSum_def]
            exact Fintype.sum_equiv (finCongr ht_eq) _ _ fun _ ↦ rfl
          rw [hwt, lacunarySparseWeightedSum_def, lacunarySparseWeightedSum_def,
            Fin.sum_univ_castSucc]
          simp [Fin.last]
        rw [hsplit_top] at heq_red
        have hn_all_ge : ∀ j : Fin (R + 1), 2 * d ≤ n j := fun j ↦
          (Finset.mem_filter.1 ((ht_split j).2 (Nat.lt_of_lt_of_eq j.isLt ht_eq.symm))).2
        have hnR_eq : n ⟨R, Nat.lt_succ_self R⟩ = 2 * d := by
          by_contra hne
          have hnR_gt : 2 * d < n ⟨R, Nat.lt_succ_self R⟩ :=
            lt_of_le_of_ne (hn_all_ge ⟨R, Nat.lt_succ_self R⟩) (Ne.symm hne)
          have hn_pos : ∀ j : Fin (R + 1), 1 ≤ n j - 2 * d := fun j ↦ by
            by_cases hj : j.1 = R
            · have : j = ⟨R, Nat.lt_succ_self R⟩ := Fin.ext hj
              rw [this]; omega
            · have hj_lt : j < ⟨R, Nat.lt_succ_self R⟩ := Fin.lt_def.2 (by dsimp; omega)
              have hlt := hn j ⟨R, Nat.lt_succ_self R⟩ hj_lt
              omega
          have hp_dvd_lhs : (p : ℤ) ∣ lacunarySparseGapSum p d R (fun i ↦ a i.castSucc) := by
            rw [lacunarySparseGapSum_def]
            refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) ?_) _
            have hi : i.1 < R := i.isLt
            have : 1 ≤ R - i.1 := by omega
            have : 1 ≤ 2 * d * (R - i.1) := by nlinarith
            omega
          have hp_dvd_rhs : (p : ℤ) ∣
              lacunarySparseWeightedSum p R (fun j ↦ b j.castSucc)
                (fun j ↦ n j.castSucc - 2 * d) +
              (b ⟨R, Nat.lt_succ_self R⟩ : ℤ) *
                (p : ℤ) ^ (n ⟨R, Nat.lt_succ_self R⟩ - 2 * d) := by
            refine dvd_add ?_ (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ)
              (Nat.pos_iff_ne_zero.1 (hn_pos ⟨R, Nat.lt_succ_self R⟩))) _)
            rw [lacunarySparseWeightedSum_def]
            refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ)
              (Nat.pos_iff_ne_zero.1 (hn_pos j.castSucc))) _
          have hp_dvd_aR : (p : ℤ) ∣ (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) := by
            have : (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) =
                (lacunarySparseWeightedSum p R (fun j ↦ b j.castSucc)
                  (fun j ↦ n j.castSucc - 2 * d) +
                  (b ⟨R, Nat.lt_succ_self R⟩ : ℤ) *
                    (p : ℤ) ^ (n ⟨R, Nat.lt_succ_self R⟩ - 2 * d)) -
                lacunarySparseGapSum p d R (fun i ↦ a i.castSucc) := by linarith
            rw [this]
            exact dvd_sub hp_dvd_rhs hp_dvd_lhs
          exact absurd (Int.natCast_dvd_natCast.mp hp_dvd_aR) haR_val.2.2
        have hsub_eq :
            lacunarySparseGapSum p d R (fun i ↦ a i.castSucc) =
              lacunarySparseWeightedSum p R (fun j ↦ b j.castSucc)
                (fun j ↦ n j.castSucc - 2 * d) +
              ((b ⟨R, Nat.lt_succ_self R⟩ : ℤ) - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ)) := by
          rw [hnR_eq, Nat.sub_self, pow_zero, mul_one] at heq_red
          linarith
        have hba_abs : |(b ⟨R, Nat.lt_succ_self R⟩ : ℤ) - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ)| ≤ d := by
          have hbR := (hb ⟨R, Nat.lt_succ_self R⟩)
          rw [abs_le]
          constructor <;> linarith [hbR.1, hbR.2.1, haR_val.1, haR_val.2.1]
        obtain ⟨_, hba0, hrest⟩ := ih le_rfl hR_pos (fun i ↦ a i.castSucc)
          (fun j ↦ b j.castSucc) (fun j ↦ n j.castSucc - 2 * d)
          ((b ⟨R, Nat.lt_succ_self R⟩ : ℤ) - (a ⟨R, Nat.lt_succ_self R⟩ : ℤ))
          (fun i ↦ ha i.castSucc) (fun j ↦ hb j.castSucc)
          (fun i j hij ↦ by
            have hj : 2 * d ≤ n j.castSucc := hn_all_ge j.castSucc
            have hlt := hn i.castSucc j.castSucc hij
            omega)
          hba_abs hsub_eq
        have habR : a ⟨R, Nat.lt_succ_self R⟩ = b ⟨R, Nat.lt_succ_self R⟩ := by
          have : (b ⟨R, Nat.lt_succ_self R⟩ : ℤ) = (a ⟨R, Nat.lt_succ_self R⟩ : ℤ) := by linarith
          exact_mod_cast this.symm
        refine ⟨rfl, hc0, fun i ↦ ?_⟩
        by_cases hiR : i.1 = R
        · have hi_eq : i = ⟨R, Nat.lt_succ_self R⟩ := Fin.ext hiR
          subst hi_eq
          refine ⟨habR, ?_⟩
          rw [hnR_eq]
          simp
        · have hi_lt : i.1 < R := by omega
          let i' : Fin R := ⟨i.1, hi_lt⟩
          have hi_cast : i'.castSucc = i := Fin.ext rfl
          obtain ⟨h1, h2⟩ := hrest i'
          rw [← hi_cast]
          refine ⟨(congrArg a (Fin.ext rfl)).trans h1, ?_⟩
          have hge : 2 * d ≤ n i'.castSucc := hn_all_ge i'.castSucc
          have hRsub : R + 1 - i'.1 = (R - i'.1) + 1 := by omega
          rw [Fin.val_castSucc, hRsub, mul_add, mul_one]
          omega

/-- Concrete intended-domain verification of `PaperLib.PowerSeries.lacunary_sparse_unique` at
`p = 2`, `d = 2`, `r = s = 2` with coefficients `[1, 1]` and `c = 0`. -/
private theorem lacunary_sparse_unique_two_witness :
    let a : Fin 2 → ℕ := ![1, 1]
    let n : Fin 2 → ℕ := ![8, 4]
    lacunarySparseGapSum 2 2 2 a = lacunarySparseWeightedSum 2 2 a n + 0 ∧
      (∀ i : Fin 2, 1 ≤ a i ∧ a i ≤ 2 ∧ ¬ 2 ∣ a i) := by
  refine ⟨?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

/-- Sharpness witness for the $p$-coprimality hypothesis in
`PaperLib.PowerSeries.lacunary_sparse_unique`: at `p = 2`, `d = 2`, `r = 2`, allowing `a₁ = 2`
(divisible by `p`) gives a collision
$2 \cdot 2^8 + 1 \cdot 2^4 = 1 \cdot 2^9 + 1 \cdot 2^4$. -/
theorem lacunary_sparse_not_unique_of_not_coprime :
    let a : Fin 2 → ℕ := ![2, 1]
    let b : Fin 2 → ℕ := ![1, 1]
    let n : Fin 2 → ℕ := ![9, 4]
    lacunarySparseGapSum 2 2 2 a = lacunarySparseWeightedSum 2 2 b n + 0 ∧ a 0 ≠ b 0 := by
  decide

end SparseBase

end PaperLib.PowerSeries
