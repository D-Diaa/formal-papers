module

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.LpMinkowski.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Volume of the $L_p$-Difference Body of a Simplex

This module develops the Firey–Lutwak $L_p$-Rogers–Shephard constant and evaluates the exact
Lebesgue volume of the $L_p$-difference body $K +_p (-K)$ of any full-dimensional simplex $K$
having one vertex at the origin across all exponents $p \in (1, \infty]$ with Hölder conjugate
$q \in [1, \infty)$:

- **The $L_p$-Rogers–Shephard constant and Euler Beta integral identities**:
  `Convex.lpRogersShephardConst`, `Convex.lpRogersShephardConst_def`,
  `Convex.lpRogersShephardConst_eq_sum_mul_inv`, `Convex.lpRogersShephardConst_zero_dim`,
  `Convex.lpRogersShephardConst_one_dim`, `Convex.lpRogersShephardConst_one`,
  `Convex.lpRogersShephardConst_zero_right`, `Convex.lpRogersShephardConst_pos`,
  `Convex.one_add_div_mul_integral_rpow_eq_inv_gammaChoose`, and
  `Convex.one_add_div_mul_integral_choose_mul_rpow_eq_lpRogersShephardConst`.
- **Coordinate characterization and volume on `TauCeti.fullSimplex n`**:
  `Convex.mem_lpMinkowskiSum_fullSimplex_neg_iff`,
  `Convex.volumeReal_lpMinkowskiSum_fullSimplex_neg`, and
  `Convex.volume_lpMinkowskiSum_fullSimplex_neg`, obtained by decomposing $\mathbb{R}^n$ into its
  $2^n$ coordinate orthants and integrating scaled product simplices against the Euler Beta kernel.
- **General finite-dimensional simplex volume formula**:
  `Convex.exists_linearEquiv_image_fullSimplex_of_isSimplex_zero_mem_extremePoints`,
  `Convex.volumeReal_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints`, and
  `Convex.volume_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints` in any finite-dimensional
  real inner product space equipped with an additive Haar measure, together with concrete
  nontriviality and origin-extremality sharpness witnesses.

## Main declarations

- `Convex.lpRogersShephardConst`, `Convex.lpRogersShephardConst_eq_sum_mul_inv`,
  `Convex.lpRogersShephardConst_zero_dim`, `Convex.lpRogersShephardConst_one_dim`,
  `Convex.lpRogersShephardConst_one`, `Convex.lpRogersShephardConst_pos`
- `Convex.one_add_div_mul_integral_rpow_eq_inv_gammaChoose`,
  `Convex.one_add_div_mul_integral_choose_mul_rpow_eq_lpRogersShephardConst`
- `Convex.mem_lpMinkowskiSum_fullSimplex_neg_iff`,
  `Convex.volumeReal_lpMinkowskiSum_fullSimplex_neg`,
  `Convex.volume_lpMinkowskiSum_fullSimplex_neg`
- `Convex.exists_linearEquiv_image_fullSimplex_of_isSimplex_zero_mem_extremePoints`,
  `Convex.volumeReal_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints`,
  `Convex.volume_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints`
- `Convex.volumeReal_lpMinkowskiSum_top_Icc_zero_one`,
  `Convex.volumeReal_lpMinkowskiSum_top_Icc_neg_one_one_lt`,
  `Convex.volumeReal_lpMinkowskiSum_two_fullSimplex_two`
-/

public section

open Finset MeasureTheory Set WithLp
open scoped ENNReal NNReal Nat Pointwise

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. The $L_p$-Rogers–Shephard constant and Euler Beta identities -/

section LpRogersShephardConst

/-- The Firey–Lutwak $L_p$-Rogers–Shephard constant in dimension $n$ for conjugate exponent $q$:
$$c_{n, q} := \sum_{k=0}^n \frac{\binom{n}{k}^2}{\binom{n/q}{k/q}_\Gamma}.$$ -/
noncomputable def lpRogersShephardConst (n : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    ((n.choose k : ℝ) ^ 2) / Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q)

/-- Definitional unfolding of `Convex.lpRogersShephardConst`. -/
theorem lpRogersShephardConst_def (n : ℕ) (q : ℝ) :
    lpRogersShephardConst n q =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℝ) ^ 2) / Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q) :=
  (rfl)

/-- Equivalent reciprocal-product form of `Convex.lpRogersShephardConst`. -/
theorem lpRogersShephardConst_eq_sum_mul_inv (n : ℕ) (q : ℝ) :
    lpRogersShephardConst n q =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℝ) ^ 2) * (Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q))⁻¹ := by
  simp_rw [lpRogersShephardConst_def, div_eq_mul_inv]

/-- In dimension $0$, `lpRogersShephardConst 0 q = 1` unconditionally for all $q \in \mathbb{R}$. -/
@[simp, grind =]
theorem lpRogersShephardConst_zero_dim (q : ℝ) :
    lpRogersShephardConst 0 q = 1 := by
  rw [lpRogersShephardConst_def, sum_range_one]
  simp

/-- In dimension $1$, `lpRogersShephardConst 1 q = 2` for every $q > 0$. -/
theorem lpRogersShephardConst_one_dim {q : ℝ} (hq : 0 < q) :
    lpRogersShephardConst 1 q = 2 := by
  rw [lpRogersShephardConst_def, sum_range_succ, sum_range_one]
  have h1 : (-1 : ℝ) < (1 : ℝ) / q := by linarith [div_pos one_pos hq]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow, Nat.cast_zero, zero_div]
  rw [Real.gammaChoose_zero_right_of_lt h1, Real.gammaChoose_self_of_lt h1]
  norm_num

/-- At $q = 1$ (corresponding to $p = \infty$), `lpRogersShephardConst n 1 = 2 ^ n`
since $\sum_{k=0}^n \binom{n}{k}^2 \binom{n}{k}^{-1} = \sum_{k=0}^n \binom{n}{k} = 2^n$. -/
@[simp, grind =]
theorem lpRogersShephardConst_one (n : ℕ) :
    lpRogersShephardConst n 1 = (2 : ℝ) ^ n := by
  rw [lpRogersShephardConst_def]
  have hterm : ∀ k ∈ range (n + 1),
      ((n.choose k : ℝ) ^ 2) / Real.gammaChoose ((n : ℝ) / 1) ((k : ℝ) / 1) =
        (n.choose k : ℝ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [div_one, div_one, Real.gammaChoose_natCast, sq, mul_div_cancel_right₀ _ hpos]
  rw [sum_congr rfl hterm]
  exact_mod_cast Nat.sum_range_choose n

/-- Formal limit at $q \to \infty$ (realized at $q = 0$ under totalized division `(x : ℝ) / 0 = 0`):
$\sum_{k=0}^n \binom{n}{k}^2 = \binom{2n}{n}$ by Vandermonde's identity. -/
theorem lpRogersShephardConst_zero_right (n : ℕ) :
    lpRogersShephardConst n 0 = ((2 * n).choose n : ℝ) := by
  rw [lpRogersShephardConst_def]
  simp only [div_zero, Real.gammaChoose_zero_zero, div_one]
  exact_mod_cast Nat.sum_range_choose_sq n

private lemma gammaChoose_div_pos {n k : ℕ} {q : ℝ} (hkn : k ≤ n) (hq : 0 < q) :
    0 < Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q) := by
  refine Real.gammaChoose_pos
    (by linarith [div_nonneg (Nat.cast_nonneg n) hq.le])
    (by linarith [div_nonneg (Nat.cast_nonneg k) hq.le]) ?_
  rw [← sub_div]
  linarith [div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn)) hq.le]

/-- Strict positivity of `Convex.lpRogersShephardConst` for every $n \in \mathbb{N}$ and $q > 0$. -/
theorem lpRogersShephardConst_pos (n : ℕ) {q : ℝ} (hq : 0 < q) :
    0 < lpRogersShephardConst n q := by
  rw [lpRogersShephardConst_def]
  refine sum_pos (fun k hk ↦ ?_) nonempty_range_add_one
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  exact div_pos (sq_pos_of_pos hch) (gammaChoose_div_pos hkn hq)

/-- Termwise Euler Beta integral identity: for $k \le n$ and $0 < q$,
$$(1 + n / q) \int_0^1 (1 - t)^{k / q} t^{(n - k) / q}\,\mathrm{d}t
  = \binom{n / q}{k / q}_\Gamma^{-1}.$$ -/
theorem one_add_div_mul_integral_rpow_eq_inv_gammaChoose {n k : ℕ} (hkn : k ≤ n)
    {q : ℝ} (hq : 0 < q) :
    (1 + (n : ℝ) / q) *
        (∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / q) * t ^ (((n - k : ℕ) : ℝ) / q)) =
      (Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q))⁻¹ := by
  set a : ℝ := (k : ℝ) / q
  set b : ℝ := ((n - k : ℕ) : ℝ) / q
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hq.le
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hq.le
  have hsum : b + a = (n : ℝ) / q := by
    dsimp [a, b]
    rw [Nat.cast_sub hkn]
    ring
  have hcongr :
      (∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b) =
        ∫ t in (0 : ℝ)..1, t ^ ((b + 1) - 1) * (1 - t / 1) ^ a := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [add_sub_cancel_right, div_one, mul_comm]
  have heval := Real.intervalIntegral_rpow_mul_one_sub_div_rpow zero_lt_one
    (p := b + 1) (r := a) (by linarith) (by linarith)
  have hshift : Real.gammaChoose (b + 1 + a) a =
      (b + a + 1) / (b + 1) * Real.gammaChoose (b + a) a := by
    rw [show b + 1 + a = (b + a) + 1 by ring,
      Real.gammaChoose_add_one_left (by linarith) (by linarith),
      add_sub_cancel_right]
  have hgc_ne : Real.gammaChoose ((n : ℝ) / q) a ≠ 0 := (gammaChoose_div_pos hkn hq).ne'
  have hb1_ne : b + 1 ≠ 0 := by linarith
  have hnq1_ne : 1 + (n : ℝ) / q ≠ 0 := by positivity
  rw [hcongr, heval, Real.one_rpow, hshift, hsum,
    show (n : ℝ) / q + 1 = 1 + (n : ℝ) / q by ring]
  field_simp [hb1_ne, hnq1_ne, hgc_ne]

/-- **Euler Beta Integral Formula for the $L_p$-Rogers–Shephard Constant**: for every
$n \in \mathbb{N}$ and $0 < q$,
$$(1 + n / q) \int_0^1 \sum_{k=0}^n \binom{n}{k}^2 (1 - t)^{k / q} t^{(n - k) / q}\,\mathrm{d}t
  = c_{n, q}.$$ -/
theorem one_add_div_mul_integral_choose_mul_rpow_eq_lpRogersShephardConst (n : ℕ)
    {q : ℝ} (hq : 0 < q) :
    (1 + (n : ℝ) / q) *
        (∫ t in (0 : ℝ)..1,
          ∑ k ∈ range (n + 1),
            (n.choose k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) * t ^ (((n - k : ℕ) : ℝ) / q)) =
      lpRogersShephardConst n q := by
  have hint : ∀ k ∈ range (n + 1),
      IntervalIntegrable
        (fun t : ℝ ↦
          (n.choose k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) * t ^ (((n - k : ℕ) : ℝ) / q))
        volume 0 1 := by
    intro k _
    have hc1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ ((k : ℝ) / q)) (uIcc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr (div_nonneg (Nat.cast_nonneg k) hq.le)
    have hc2 : ContinuousOn (fun t : ℝ ↦ t ^ (((n - k : ℕ) : ℝ) / q)) (uIcc 0 1) :=
      ContinuousOn.rpow_const continuousOn_id
        fun _ _ ↦ Or.inr (div_nonneg (Nat.cast_nonneg _) hq.le)
    exact ((continuousOn_const.mul hc1).mul hc2).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hint, mul_sum, lpRogersShephardConst_eq_sum_mul_inv]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpull :
      (∫ t in (0 : ℝ)..1,
          (n.choose k : ℝ) ^ 2 * (1 - t) ^ ((k : ℝ) / q) * t ^ (((n - k : ℕ) : ℝ) / q)) =
        (n.choose k : ℝ) ^ 2 *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / q) * t ^ (((n - k : ℕ) : ℝ) / q) := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull, ← mul_left_comm, one_add_div_mul_integral_rpow_eq_inv_gammaChoose hkn hq]

end LpRogersShephardConst

/-! ### 2. Coordinate characterization and volume on `TauCeti.fullSimplex n` -/

section StandardSimplex

private lemma one_le_of_holderConjugate_ofReal {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    1 ≤ q := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q :=
    ENNReal.HolderConjugate.one_le (ENNReal.ofReal q) p
  by_contra hlt
  push Not at hlt
  have h2 : ENNReal.ofReal q < 1 := by
    rcases le_or_gt q 0 with hq0 | hq0
    · rw [ENNReal.ofReal_of_nonpos hq0]; exact zero_lt_one
    · rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt
  exact not_lt_of_ge h1 h2

private lemma mem_smul_fullSimplex_iff {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ r • TauCeti.fullSimplex n ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [zero_smul_set (TauCeti.fullSimplex_nonempty n)]
    change u = 0 ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 0
    refine ⟨fun hu ↦ by simp [hu], fun ⟨hu0, hsum⟩ ↦ ?_⟩
    ext i
    exact le_antisymm ((single_le_sum (fun j _ ↦ hu0 j) (mem_univ i)).trans hsum) (hu0 i)
  · rw [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', TauCeti.mem_fullSimplex_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ ?_, (inv_mul_le_one₀ hr_pos).mp h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (h0 i),
        (inv_mul_le_one₀ hr_pos).mpr h1⟩⟩
    have hi := mul_nonneg hr_pos.le (h0 i)
    rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hi

private lemma mem_smul_coordinateSimplex_iff {m : ℕ} {r : ℝ} (hr : 0 ≤ r) {u : Fin m → ℝ} :
    u ∈ r • TauCeti.coordinateSimplex (Fin m) ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hne : (TauCeti.coordinateSimplex (Fin m)).Nonempty :=
      ⟨0, (TauCeti.mem_coordinateSimplex _ _).mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩
    rw [zero_smul_set hne]
    change u = 0 ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 0
    refine ⟨fun hu ↦ by simp [hu], fun ⟨hu0, hsum⟩ ↦ ?_⟩
    ext i
    exact le_antisymm ((single_le_sum (fun j _ ↦ hu0 j) (mem_univ i)).trans hsum) (hu0 i)
  · rw [mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', TauCeti.mem_coordinateSimplex]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ ?_, (inv_mul_le_one₀ hr_pos).mp h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (h0 i),
        (inv_mul_le_one₀ hr_pos).mpr h1⟩⟩
    have hi := mul_nonneg hr_pos.le (h0 i)
    rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hi

private lemma volumeReal_smul_coordinateSimplex {m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • TauCeti.coordinateSimplex (Fin m)) = r ^ m / (m ! : ℝ) := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr,
    Module.finrank_fin_fun, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr m),
    ← measureReal_def, TauCeti.volume_real_coordinateSimplex_fin, div_eq_mul_inv]

/-- **Coordinate Characterization of the $L_p$-Difference Body of the Standard Simplex**:
for $p \in (1, \infty]$ with Hölder conjugate $q \in [1, \infty)$ satisfying
`ENNReal.HolderConjugate p (ENNReal.ofReal q)` and `S = TauCeti.fullSimplex n`,
$$x \in S +_p (-S) \iff \Bigl(\sum_{i=0}^{n-1} \max(x_i, 0)\Bigr)^q
  + \Bigl(\sum_{i=0}^{n-1} \max(-x_i, 0)\Bigr)^q \le 1.$$ -/
theorem mem_lpMinkowskiSum_fullSimplex_neg_iff {n : ℕ} {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n) ↔
      (∑ i : Fin n, max (x i) 0) ^ q + (∑ i : Fin n, max (-x i) 0) ^ q ≤ 1 := by
  have hq1 : 1 ≤ q := one_le_of_holderConjugate_ofReal hpq
  have hq_pos : 0 < q := by linarith
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ TauCeti.fullSimplex n :=
    TauCeti.zero_mem_fullSimplex n
  have h0negS : (0 : EuclideanSpace ℝ (Fin n)) ∈ -TauCeti.fullSimplex n := by simp
  rw [mem_lpMinkowskiSum_iff_exists hpq (TauCeti.isCompact_fullSimplex n)
    (TauCeti.convex_fullSimplex n) h0S (TauCeti.isCompact_fullSimplex n).neg
    (TauCeti.convex_fullSimplex n).neg h0negS]
  set U : ℝ := ∑ i : Fin n, max (x i) 0
  set V : ℝ := ∑ i : Fin n, max (-x i) 0
  have hU0 : 0 ≤ U := sum_nonneg fun _ _ ↦ le_max_right _ _
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ ↦ le_max_right _ _
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, a, ha, b, hb, hcomb⟩
    have hb' : -b ∈ TauCeti.fullSimplex n := mem_neg.mp hb
    rw [TauCeti.mem_fullSimplex_iff] at ha hb'
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcoord : ∀ i : Fin n,
        x i = (1 - t) ^ (1 / q) * a i - t ^ (1 / q) * (-b) i := fun i ↦ by
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hcomb.symm
      simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, sub_eq_add_neg] using hi
    have hU_le : U ≤ (1 - t) ^ (1 / q) := by
      calc U ≤ ∑ i : Fin n, (1 - t) ^ (1 / q) * a i := by
            refine sum_le_sum fun i _ ↦ max_le ?_
              (mul_nonneg (Real.rpow_nonneg h1t0 _) (ha.1 i))
            rw [hcoord i]
            linarith [mul_nonneg (Real.rpow_nonneg ht0 (1 / q)) (hb'.1 i)]
        _ = (1 - t) ^ (1 / q) * ∑ i : Fin n, a i := (mul_sum _ _ _).symm
        _ ≤ (1 - t) ^ (1 / q) * 1 :=
            mul_le_mul_of_nonneg_left ha.2 (Real.rpow_nonneg h1t0 _)
        _ = (1 - t) ^ (1 / q) := mul_one _
    have hV_le : V ≤ t ^ (1 / q) := by
      calc V ≤ ∑ i : Fin n, t ^ (1 / q) * (-b) i := by
            refine sum_le_sum fun i _ ↦ max_le ?_
              (mul_nonneg (Real.rpow_nonneg ht0 _) (hb'.1 i))
            rw [hcoord i]
            linarith [mul_nonneg (Real.rpow_nonneg h1t0 (1 / q)) (ha.1 i)]
        _ = t ^ (1 / q) * ∑ i : Fin n, (-b) i := (mul_sum _ _ _).symm
        _ ≤ t ^ (1 / q) * 1 :=
            mul_le_mul_of_nonneg_left hb'.2 (Real.rpow_nonneg ht0 _)
        _ = t ^ (1 / q) := mul_one _
    have hUq : U ^ q ≤ 1 - t := by
      calc U ^ q ≤ ((1 - t) ^ (1 / q)) ^ q := Real.rpow_le_rpow hU0 hU_le hq_pos.le
        _ = 1 - t := by rw [← Real.rpow_mul h1t0, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hVq : V ^ q ≤ t := by
      calc V ^ q ≤ (t ^ (1 / q)) ^ q := Real.rpow_le_rpow hV0 hV_le hq_pos.le
        _ = t := by rw [← Real.rpow_mul ht0, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    linarith
  · intro hsum
    set t : ℝ := V ^ q
    have ht0 : 0 ≤ t := Real.rpow_nonneg hV0 q
    have ht1 : t ≤ 1 := by linarith [Real.rpow_nonneg hU0 q]
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hU_le : U ≤ (1 - t) ^ (1 / q) := by
      calc U = (U ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hU0, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        _ ≤ (1 - t) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hU0 q) (by linarith) (by positivity)
    have hV_eq : V = t ^ (1 / q) := by
      dsimp [t]
      rw [← Real.rpow_mul hV0, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    let uVec : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i : Fin n ↦ max (x i) 0)
    let vVec : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i : Fin n ↦ max (-x i) 0)
    have hu_mem : uVec ∈ (1 - t) ^ (1 / q) • TauCeti.fullSimplex n :=
      (mem_smul_fullSimplex_iff (Real.rpow_nonneg h1t0 _)).mpr
        ⟨fun i ↦ le_max_right (x i) 0, hU_le⟩
    have hv_mem : vVec ∈ t ^ (1 / q) • TauCeti.fullSimplex n :=
      (mem_smul_fullSimplex_iff (Real.rpow_nonneg ht0 _)).mpr
        ⟨fun i ↦ le_max_right (-x i) 0, hV_eq.le⟩
    obtain ⟨a, ha, ha_eq⟩ := mem_smul_set.mp hu_mem
    obtain ⟨b, hb, hb_eq⟩ := mem_smul_set.mp hv_mem
    refine ⟨t, ⟨ht0, ht1⟩, a, ha, -b, neg_mem_neg.mpr hb, ?_⟩
    rw [smul_neg, ha_eq, hb_eq]
    ext i
    simp only [uVec, vVec, PiLp.add_apply, PiLp.neg_apply]
    rcases le_total 0 (x i) with hxi | hxi
    · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi), neg_zero, add_zero]
    · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi), zero_add, neg_neg]

/-- Orthant region in `Fin n → ℝ` where coordinates in `s` are nonnegative, coordinates in `sᶜ`
are nonpositive, and the $q$-th power sum of their coordinate totals is at most $1$. -/
private def orthantLpRegion {n : ℕ} (q : ℝ) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ |
    (∀ i ∈ s, 0 ≤ y i) ∧ (∀ i ∈ sᶜ, y i ≤ 0) ∧
      (∑ i ∈ s, y i) ^ q + (∑ i ∈ sᶜ, -y i) ^ q ≤ 1}

private lemma isClosed_orthantLpRegion {n : ℕ} {q : ℝ} (hq : 0 < q) (s : Finset (Fin n)) :
    IsClosed (orthantLpRegion q s) := by
  have heq : orthantLpRegion q s =
      (⋂ i ∈ s, {y : Fin n → ℝ | 0 ≤ y i}) ∩
      (⋂ i ∈ sᶜ, {y : Fin n → ℝ | y i ≤ 0}) ∩
      {y : Fin n → ℝ |
        (max (∑ i ∈ s, y i) 0) ^ q + (max (∑ i ∈ sᶜ, -y i) 0) ^ q ≤ 1} := by
    ext y
    simp only [orthantLpRegion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
    · rw [max_eq_left (sum_nonneg h1),
        max_eq_left (sum_nonneg fun i hi ↦ neg_nonneg.mpr (h2 i hi))]
      exact h3
    · rw [max_eq_left (sum_nonneg h1),
        max_eq_left (sum_nonneg fun i hi ↦ neg_nonneg.mpr (h2 i hi))] at h3
      exact h3
  rw [heq]
  have hc_pos : Continuous (fun y : Fin n → ℝ ↦ (max (∑ i ∈ s, y i) 0) ^ q) := by
    have hsum : Continuous (fun y : Fin n → ℝ ↦ ∑ i ∈ s, y i) := by fun_prop
    exact (hsum.max continuous_const).rpow_const fun _ ↦ Or.inr hq.le
  have hc_neg : Continuous (fun y : Fin n → ℝ ↦ (max (∑ i ∈ sᶜ, -y i) 0) ^ q) := by
    have hsum : Continuous (fun y : Fin n → ℝ ↦ ∑ i ∈ sᶜ, -y i) := by fun_prop
    exact (hsum.max continuous_const).rpow_const fun _ ↦ Or.inr hq.le
  exact ((isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_biInter fun i _ ↦ isClosed_le (continuous_apply i) continuous_const)).inter
    (isClosed_le (hc_pos.add hc_neg) continuous_const)

private lemma isCompact_orthantLpRegion {n : ℕ} {q : ℝ} (hq : 0 < q) (s : Finset (Fin n)) :
    IsCompact (orthantLpRegion q s) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_orthantLpRegion hq s) fun y ⟨h1, h2, h3⟩ i _ ↦ ?_
  by_cases his : i ∈ s
  · have hsum_nn : 0 ≤ ∑ j ∈ s, y j := sum_nonneg h1
    have hneg_nn : 0 ≤ (∑ j ∈ sᶜ, -y j) ^ q :=
      Real.rpow_nonneg (sum_nonneg fun j hj ↦ neg_nonneg.mpr (h2 j hj)) q
    have hle1 : ∑ j ∈ s, y j ≤ 1 := by
      calc ∑ j ∈ s, y j = ((∑ j ∈ s, y j) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (1 : ℝ) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn q) (by linarith) (by positivity)
        _ = 1 := Real.one_rpow _
    exact ⟨by linarith [h1 i his], (single_le_sum h1 his).trans hle1⟩
  · have hisc : i ∈ sᶜ := Finset.mem_compl.mpr his
    have hsum_nn : 0 ≤ ∑ j ∈ sᶜ, -y j := sum_nonneg fun j hj ↦ neg_nonneg.mpr (h2 j hj)
    have hpos_nn : 0 ≤ (∑ j ∈ s, y j) ^ q := Real.rpow_nonneg (sum_nonneg h1) q
    have hle1 : ∑ j ∈ sᶜ, -y j ≤ 1 := by
      calc ∑ j ∈ sᶜ, -y j = ((∑ j ∈ sᶜ, -y j) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (1 : ℝ) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn q) (by linarith) (by positivity)
        _ = 1 := Real.one_rpow _
    have hyi : -y i ≤ 1 :=
      (single_le_sum (fun j hj ↦ neg_nonneg.mpr (h2 j hj)) hisc).trans hle1
    exact ⟨by linarith, by linarith [h2 i hisc]⟩

private lemma preimage_toLp_lpMinkowskiSum_fullSimplex_eq_iUnion {n : ℕ} {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n) =
      ⋃ s : Finset (Fin n), orthantLpRegion q s := by
  ext y
  rw [Set.mem_preimage, mem_lpMinkowskiSum_fullSimplex_neg_iff hpq, mem_iUnion]
  constructor
  · intro hy
    refine ⟨univ.filter fun i : Fin n ↦ 0 ≤ y i,
      fun i hi ↦ (mem_filter.mp hi).2,
      fun i hi ↦ le_of_not_ge (by simpa [Finset.mem_compl, mem_filter] using hi), ?_⟩
    have h1 : (∑ i ∈ univ.filter (fun i : Fin n ↦ 0 ≤ y i), y i) = ∑ i : Fin n, max (y i) 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · exact (max_eq_left h).symm
      · exact (max_eq_right (le_of_not_ge h)).symm
    have h2 : (∑ i ∈ (univ.filter (fun i : Fin n ↦ 0 ≤ y i))ᶜ, -y i) =
        ∑ i : Fin n, max (-y i) 0 := by
      have hcompl : (univ.filter (fun i : Fin n ↦ 0 ≤ y i))ᶜ =
          univ.filter (fun i : Fin n ↦ ¬ 0 ≤ y i) := by
        ext i; simp
      rw [hcompl, sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : 0 ≤ y i
      · simp [h]
      · simp [h, max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    rwa [h1, h2]
  · rintro ⟨s, h1, h2, h3⟩
    have hpos : (∑ i : Fin n, max (y i) 0) = ∑ i ∈ s, y i := by
      rw [← sum_add_sum_compl s]
      have hs : ∑ i ∈ s, max (y i) 0 = ∑ i ∈ s, y i :=
        sum_congr rfl fun i hi ↦ max_eq_left (h1 i hi)
      have hsc : ∑ i ∈ sᶜ, max (y i) 0 = 0 :=
        sum_eq_zero fun i hi ↦ max_eq_right (h2 i hi)
      rw [hs, hsc, add_zero]
    have hneg : (∑ i : Fin n, max (-y i) 0) = ∑ i ∈ sᶜ, -y i := by
      rw [← sum_add_sum_compl s]
      have hs : ∑ i ∈ s, max (-y i) 0 = 0 :=
        sum_eq_zero fun i hi ↦ max_eq_right (neg_nonpos.mpr (h1 i hi))
      have hsc : ∑ i ∈ sᶜ, max (-y i) 0 = ∑ i ∈ sᶜ, -y i :=
        sum_congr rfl fun i hi ↦ max_eq_left (neg_nonneg.mpr (h2 i hi))
      rw [hs, hsc, zero_add]
    rwa [hpos, hneg]

private lemma aeDisjoint_orthantLpRegion {n : ℕ} (q : ℝ) :
    Pairwise (Function.onFun (AEDisjoint (volume : Measure (Fin n → ℝ))) (orthantLpRegion q)) := by
  intro s₁ s₂ hne
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, (i ∈ s₁ ∧ i ∉ s₂) ∨ (i ∈ s₂ ∧ i ∉ s₁) := by
    by_contra h
    push Not at h
    exact hne (ext fun i ↦ ⟨fun h1 ↦ (h i).1 h1, fun h2 ↦ (h i).2 h2⟩)
  have hsub : orthantLpRegion q s₁ ∩ orthantLpRegion q s₂ ⊆ {y : Fin n → ℝ | y i₀ = 0} := by
    rintro y ⟨⟨h1₁, h2₁, -⟩, ⟨h1₂, h2₂, -⟩⟩
    rcases hi₀ with ⟨hs₁, hs₂⟩ | ⟨hs₂, hs₁⟩
    · exact le_antisymm (h2₂ i₀ (Finset.mem_compl.mpr hs₂)) (h1₁ i₀ hs₁)
    · exact le_antisymm (h2₁ i₀ (Finset.mem_compl.mpr hs₁)) (h1₂ i₀ hs₂)
  let H : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i₀)
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i₀ (1 : ℝ) ∈ H := htop ▸ Submodule.mem_top
    have hval : (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i₀ = 0 := LinearMap.mem_ker.mp hmem
    simp at hval
  exact measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne)

/-- Product simplex region in `(Fin k → ℝ) × (Fin m → ℝ)` defined by nonnegativity and
$\bigl(\sum u_i\bigr)^q + \bigl(\sum v_j\bigr)^q \le 1$. -/
private def prodSimplexLpRegion (k m : ℕ) (q : ℝ) : Set ((Fin k → ℝ) × (Fin m → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧
    (∑ i : Fin k, p.1 i) ^ q + (∑ j : Fin m, p.2 j) ^ q ≤ 1}

private lemma isCompact_prodSimplexLpRegion {k m : ℕ} {q : ℝ} (hq : 0 < q) :
    IsCompact (prodSimplexLpRegion k m q) := by
  have hclosed : IsClosed (prodSimplexLpRegion k m q) := by
    have heq : prodSimplexLpRegion k m q =
        (⋂ i : Fin k, {p : (Fin k → ℝ) × (Fin m → ℝ) | 0 ≤ p.1 i}) ∩
        (⋂ j : Fin m, {p : (Fin k → ℝ) × (Fin m → ℝ) | 0 ≤ p.2 j}) ∩
        {p : (Fin k → ℝ) × (Fin m → ℝ) |
          (max (∑ i : Fin k, p.1 i) 0) ^ q + (max (∑ j : Fin m, p.2 j) 0) ^ q ≤ 1} := by
      ext p
      simp only [prodSimplexLpRegion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
      · rw [max_eq_left (sum_nonneg fun i _ ↦ h1 i), max_eq_left (sum_nonneg fun j _ ↦ h2 j)]
        exact h3
      · rw [max_eq_left (sum_nonneg fun i _ ↦ h1 i), max_eq_left (sum_nonneg fun j _ ↦ h2 j)] at h3
        exact h3
    rw [heq]
    have hc1 : Continuous (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ (max (∑ i, p.1 i) 0) ^ q) := by
      have hs1 : Continuous (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ ∑ i, p.1 i) := by fun_prop
      exact (hs1.max continuous_const).rpow_const fun _ ↦ Or.inr hq.le
    have hc2 : Continuous (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ (max (∑ j, p.2 j) 0) ^ q) := by
      have hs2 : Continuous (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ ∑ j, p.2 j) := by fun_prop
      exact (hs2.max continuous_const).rpow_const fun _ ↦ Or.inr hq.le
    exact ((isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp
        continuous_fst)).inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const ((continuous_apply j).comp
        continuous_snd))).inter
      (isClosed_le (hc1.add hc2) continuous_const)
  have hbox : IsCompact
      ((Set.pi Set.univ fun _ : Fin k ↦ Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin m ↦ Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset hclosed fun p ⟨h1, h2, h3⟩ ↦ ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ a : Fin k, p.1 a := sum_nonneg fun a _ ↦ h1 a
    have h2_nn : 0 ≤ (∑ b : Fin m, p.2 b) ^ q := Real.rpow_nonneg (sum_nonneg fun b _ ↦ h2 b) q
    have hle1 : ∑ a : Fin k, p.1 a ≤ 1 := by
      calc ∑ a : Fin k, p.1 a = ((∑ a : Fin k, p.1 a) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (1 : ℝ) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn q) (by linarith) (by positivity)
        _ = 1 := Real.one_rpow _
    exact ⟨h1 i, (single_le_sum (fun a _ ↦ h1 a) (mem_univ i)).trans hle1⟩
  · have hsum_nn : 0 ≤ ∑ b : Fin m, p.2 b := sum_nonneg fun b _ ↦ h2 b
    have h1_nn : 0 ≤ (∑ a : Fin k, p.1 a) ^ q := Real.rpow_nonneg (sum_nonneg fun a _ ↦ h1 a) q
    have hle1 : ∑ b : Fin m, p.2 b ≤ 1 := by
      calc ∑ b : Fin m, p.2 b = ((∑ b : Fin m, p.2 b) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (1 : ℝ) ^ (1 / q) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn q) (by linarith) (by positivity)
        _ = 1 := Real.one_rpow _
    exact ⟨h2 j, (single_le_sum (fun b _ ↦ h2 b) (mem_univ j)).trans hle1⟩

private lemma volume_orthantLpRegion_eq_prodSimplexLpRegion {n : ℕ} (q : ℝ) (s : Finset (Fin n)) :
    volume (orthantLpRegion q s) = volume (prodSimplexLpRegion #s #(sᶜ) q) := by
  let signFn : Fin n → ℝ → ℝ := fun i ↦ if i ∈ s then id else Neg.neg
  have hsign_inv : ∀ (i : Fin n) (r : ℝ), signFn i (signFn i r) = r := fun i r ↦ by
    dsimp [signFn]; split_ifs <;> simp
  let signMap : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toEquiv :=
        { toFun := fun y i ↦ signFn i (y i)
          invFun := fun y i ↦ signFn i (y i)
          left_inv := fun y ↦ funext fun i ↦ hsign_inv i (y i)
          right_inv := fun y ↦ funext fun i ↦ hsign_inv i (y i) }
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
        dsimp [signFn]
        split_ifs
        · exact measurable_pi_apply i
        · exact (measurable_pi_apply i).neg
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        dsimp [signFn]
        split_ifs
        · exact measurable_pi_apply i
        · exact (measurable_pi_apply i).neg }
  have hmp_sign : MeasurePreserving signMap volume volume := by
    refine volume_preserving_pi (f := signFn) fun i ↦ ?_
    dsimp [signFn]
    split_ifs
    · exact MeasurePreserving.id (volume : Measure ℝ)
    · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  have hdisj : Disjoint (s : Set (Fin n)) (sᶜ : Finset (Fin n)) :=
    Set.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_compl.mp hi2) hi1
  let eIdx : Fin #s ⊕ Fin #(sᶜ) ≃ Fin n :=
    (s.equivFin.symm.sumCongr sᶜ.equivFin.symm).trans
      ((Equiv.Set.union hdisj).symm.trans
        ((Equiv.subtypeEquivRight fun i : Fin n ↦ by simp).trans
          (Equiv.Set.univ (Fin n))))
  let permEquiv : (Fin n → ℝ) ≃ᵐ (Fin #s ⊕ Fin #(sᶜ) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eIdx).symm
  have hmp_perm : MeasurePreserving permEquiv volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) eIdx).symm
  let splitSum : (Fin #s ⊕ Fin #(sᶜ) → ℝ) ≃ᵐ ((Fin #s → ℝ) × (Fin #(sᶜ) → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin #s ⊕ Fin #(sᶜ) ↦ ℝ)
  have hmp_split : MeasurePreserving splitSum volume volume :=
    volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin #s ⊕ Fin #(sᶜ) ↦ ℝ)
  let Ψ := (signMap.trans permEquiv).trans splitSum
  have hmp_Ψ : MeasurePreserving Ψ volume volume :=
    (hmp_split.comp hmp_perm).comp hmp_sign
  have heIdx_inl : ∀ a : Fin #s, eIdx (.inl a) = (s.equivFin.symm a : Fin n) := fun _ ↦ rfl
  have heIdx_inr : ∀ b : Fin #(sᶜ), eIdx (.inr b) = (sᶜ.equivFin.symm b : Fin n) := fun _ ↦ rfl
  have hΨ_fst : ∀ (y : Fin n → ℝ) (a : Fin #s),
      (Ψ y).1 a = y (s.equivFin.symm a) := fun y a ↦ by
    change signFn (eIdx (.inl a)) (y (eIdx (.inl a))) = _
    rw [heIdx_inl]
    have hm : (s.equivFin.symm a : Fin n) ∈ s := (s.equivFin.symm a).2
    simp [signFn, hm]
  have hΨ_snd : ∀ (y : Fin n → ℝ) (b : Fin #(sᶜ)),
      (Ψ y).2 b = -y (sᶜ.equivFin.symm b) := fun y b ↦ by
    change signFn (eIdx (.inr b)) (y (eIdx (.inr b))) = _
    rw [heIdx_inr]
    have hm : (sᶜ.equivFin.symm b : Fin n) ∉ s :=
      Finset.mem_compl.mp (sᶜ.equivFin.symm b).2
    simp [signFn, hm]
  have hpre : Ψ ⁻¹' prodSimplexLpRegion #s #(sᶜ) q = orthantLpRegion q s := by
    ext y
    rw [Set.mem_preimage]
    simp only [prodSimplexLpRegion, orthantLpRegion, mem_ofPred_eq, hΨ_fst, hΨ_snd]
    have hsum1 : (∑ a : Fin #s, y (s.equivFin.symm a)) = ∑ i ∈ s, y i := by
      rw [← Finset.sum_coe_sort s]
      exact s.equivFin.symm.sum_comp (fun x : s ↦ y x)
    have hsum2 : (∑ b : Fin #(sᶜ), -y (sᶜ.equivFin.symm b)) = ∑ i ∈ sᶜ, -y i := by
      rw [← Finset.sum_coe_sort sᶜ]
      exact sᶜ.equivFin.symm.sum_comp (fun x : ↥(sᶜ) ↦ -y x)
    rw [hsum1, hsum2]
    refine ⟨fun ⟨hp1, hp2, h3⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun a ↦ h1 _ (s.equivFin.symm a).2,
        fun b ↦ neg_nonneg.mpr (h2 _ (sᶜ.equivFin.symm b).2), h3⟩⟩
    · simpa using hp1 (s.equivFin ⟨i, hi⟩)
    · have hle := hp2 (sᶜ.equivFin ⟨i, hi⟩)
      simp only [Equiv.symm_apply_apply] at hle
      linarith
  rw [← hpre]
  exact hmp_Ψ.measure_preimage_equiv _

private lemma volumeReal_prodSimplexLpRegion (k m : ℕ) {q : ℝ} (hq : 0 < q) :
    volume.real (prodSimplexLpRegion k m q) =
      ((k + m).choose k : ℝ) /
        (((k + m)! : ℝ) * Real.gammaChoose (((k + m : ℕ) : ℝ) / q) ((k : ℝ) / q)) := by
  have hcpt := isCompact_prodSimplexLpRegion (k := k) (m := m) hq
  have hmeas : MeasurableSet (prodSimplexLpRegion k m q) := hcpt.isClosed.measurableSet
  have hind_int : Integrable
      ((prodSimplexLpRegion k m q).indicator (1 : (Fin k → ℝ) × (Fin m → ℝ) → ℝ))
      (volume.prod volume) := by
    have hprod : (volume.prod volume : Measure ((Fin k → ℝ) × (Fin m → ℝ))) = volume := rfl
    rw [hprod, integrable_indicator_iff hmeas]
    exact integrableOn_const hcpt.measure_lt_top.ne
  have hvol_eq : volume.real (prodSimplexLpRegion k m q) =
      ∫ u : Fin k → ℝ, ∫ v : Fin m → ℝ,
        (prodSimplexLpRegion k m q).indicator (1 : (Fin k → ℝ) × (Fin m → ℝ) → ℝ) (u, v) := by
    rw [← integral_prod _ hind_int]
    exact (integral_indicator_one hmeas).symm
  have hinner : ∀ u : Fin k → ℝ,
      (∫ v : Fin m → ℝ,
          (prodSimplexLpRegion k m q).indicator (1 : (Fin k → ℝ) × (Fin m → ℝ) → ℝ) (u, v)) =
        (TauCeti.coordinateSimplex (Fin k)).indicator
          (fun u ↦ (1 - (∑ i : Fin k, u i) ^ q) ^ ((m : ℝ) / q) / (m ! : ℝ)) u := by
    intro u
    by_cases hu : u ∈ TauCeti.coordinateSimplex (Fin k)
    · rw [indicator_of_mem hu]
      obtain ⟨hu0, hu1⟩ := (TauCeti.mem_coordinateSimplex _ _).mp hu
      have hsum_nn : 0 ≤ ∑ i : Fin k, u i := sum_nonneg fun i _ ↦ hu0 i
      have h1_sub_nn : 0 ≤ 1 - (∑ i : Fin k, u i) ^ q :=
        sub_nonneg.mpr (Real.rpow_le_one hsum_nn hu1 hq.le)
      set R : ℝ := (1 - (∑ i : Fin k, u i) ^ q) ^ (1 / q)
      have hR_nn : 0 ≤ R := Real.rpow_nonneg h1_sub_nn _
      have hslice :
          (fun v : Fin m → ℝ ↦
              (prodSimplexLpRegion k m q).indicator (1 : (Fin k → ℝ) × (Fin m → ℝ) → ℝ) (u, v)) =
            (R • TauCeti.coordinateSimplex (Fin m)).indicator (1 : (Fin m → ℝ) → ℝ) := by
        ext v
        have hmem_iff : (u, v) ∈ prodSimplexLpRegion k m q ↔
            v ∈ R • TauCeti.coordinateSimplex (Fin m) := by
          rw [prodSimplexLpRegion, mem_ofPred_eq, mem_smul_coordinateSimplex_iff hR_nn]
          refine ⟨fun ⟨_, hv0, hsum⟩ ↦ ⟨hv0, ?_⟩, fun ⟨hv0, hsum⟩ ↦ ⟨hu0, hv0, ?_⟩⟩
          · have hv_nn : 0 ≤ ∑ j : Fin m, v j := sum_nonneg fun j _ ↦ hv0 j
            calc ∑ j : Fin m, v j = ((∑ j : Fin m, v j) ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul hv_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
              _ ≤ R := Real.rpow_le_rpow (Real.rpow_nonneg hv_nn q) (by linarith) (by positivity)
          · have hv_nn : 0 ≤ ∑ j : Fin m, v j := sum_nonneg fun j _ ↦ hv0 j
            have hvq : (∑ j : Fin m, v j) ^ q ≤ 1 - (∑ i : Fin k, u i) ^ q := by
              calc (∑ j : Fin m, v j) ^ q ≤ R ^ q := Real.rpow_le_rpow hv_nn hsum hq.le
                _ = 1 - (∑ i : Fin k, u i) ^ q := by
                    dsimp [R]
                    rw [← Real.rpow_mul h1_sub_nn, one_div_mul_cancel hq.ne', Real.rpow_one]
            linarith
        by_cases hv : v ∈ R • TauCeti.coordinateSimplex (Fin m)
        · simp [hv, hmem_iff.mpr hv]
        · have hnot : (u, v) ∉ prodSimplexLpRegion k m q := fun h ↦ hv (hmem_iff.mp h)
          simp [hv, hnot]
      have hR_meas : MeasurableSet (R • TauCeti.coordinateSimplex (Fin m)) :=
        ((TauCeti.isCompact_coordinateSimplex (Fin m)).smul R).isClosed.measurableSet
      have hpow_eq : R ^ m = (1 - (∑ i : Fin k, u i) ^ q) ^ ((m : ℝ) / q) := by
        dsimp [R]
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h1_sub_nn, one_div_mul_eq_div]
      rw [hslice, integral_indicator_one hR_meas, volumeReal_smul_coordinateSimplex hR_nn, hpow_eq]
    · rw [indicator_of_notMem hu]
      have hzero : (fun v : Fin m → ℝ ↦
          (prodSimplexLpRegion k m q).indicator
            (1 : (Fin k → ℝ) × (Fin m → ℝ) → ℝ) (u, v)) = 0 := by
        ext v
        have hnot : (u, v) ∉ prodSimplexLpRegion k m q := by
          rintro ⟨hu0, hv0, hsum⟩
          apply hu
          rw [TauCeti.mem_coordinateSimplex]
          refine ⟨hu0, ?_⟩
          have hu_nn : 0 ≤ ∑ i : Fin k, u i := sum_nonneg fun i _ ↦ hu0 i
          have hv_nn : 0 ≤ (∑ j : Fin m, v j) ^ q :=
            Real.rpow_nonneg (sum_nonneg fun j _ ↦ hv0 j) q
          calc ∑ i : Fin k, u i = ((∑ i : Fin k, u i) ^ q) ^ (1 / q) := by
                rw [← Real.rpow_mul hu_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
            _ ≤ (1 : ℝ) ^ (1 / q) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hu_nn q) (by linarith) (by positivity)
            _ = 1 := Real.one_rpow _
        simp [hnot]
      simp [hzero]
  rw [hvol_eq]
  simp_rw [hinner]
  rw [integral_indicator (TauCeti.isClosed_coordinateSimplex (Fin k)).measurableSet]
  have h1 : (-1 : ℝ) < (k : ℝ) / q := by linarith [div_nonneg (Nat.cast_nonneg k) hq.le]
  rcases eq_or_ne m 0 with rfl | hm_ne
  · have hzero_m : ∀ u : Fin k → ℝ,
        (1 - (∑ i : Fin k, u i) ^ q) ^ (((0 : ℕ) : ℝ) / q) / ((0 : ℕ)! : ℝ) = 1 := fun _ ↦ by
      simp
    simp_rw [hzero_m]
    rw [setIntegral_const, smul_eq_mul, mul_one, TauCeti.volume_real_coordinateSimplex_fin k]
    simp only [add_zero, Nat.choose_self, Nat.cast_one]
    rw [Real.gammaChoose_self_of_lt h1, mul_one, one_div]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    have hmq_pos : 0 < (m : ℝ) / q := div_pos hm_pos hq
    have hqm_pos : 0 < q / (m : ℝ) := div_pos hq hm_pos
    let Δk : Set (Fin k → ℝ) := TauCeti.coordinateSimplex (Fin k)
    have hΔk_cpt : IsCompact Δk := TauCeti.isCompact_coordinateSimplex (Fin k)
    have hΔk_meas : MeasurableSet Δk := hΔk_cpt.isClosed.measurableSet
    let f : (Fin k → ℝ) → ℝ :=
      fun u ↦ (max (1 - (max (∑ i : Fin k, u i) 0) ^ q) 0) ^ ((m : ℝ) / q)
    have hf_cont : Continuous f := by
      have hs : Continuous (fun u : Fin k → ℝ ↦ ∑ i : Fin k, u i) := by fun_prop
      have hs_q : Continuous (fun u : Fin k → ℝ ↦ (max (∑ i : Fin k, u i) 0) ^ q) :=
        (hs.max continuous_const).rpow_const fun _ ↦ Or.inr hq.le
      exact ((continuous_const.sub hs_q).max continuous_const).rpow_const
        fun _ ↦ Or.inr hmq_pos.le
    have hfeq : ∀ u ∈ Δk,
        (1 - (∑ i : Fin k, u i) ^ q) ^ ((m : ℝ) / q) / (m ! : ℝ) = f u / (m ! : ℝ) := by
      intro u hu
      obtain ⟨hu0, hu1⟩ := (TauCeti.mem_coordinateSimplex _ _).mp hu
      have hsum_nn : 0 ≤ ∑ i : Fin k, u i := sum_nonneg fun i _ ↦ hu0 i
      have h1_sub : 0 ≤ 1 - (∑ i : Fin k, u i) ^ q :=
        sub_nonneg.mpr (Real.rpow_le_one hsum_nn hu1 hq.le)
      dsimp [f]
      rw [max_eq_left hsum_nn, max_eq_left h1_sub]
    rw [setIntegral_congr_fun hΔk_meas hfeq]
    simp_rw [div_eq_mul_inv (f _) (m ! : ℝ)]
    rw [integral_mul_const]
    have hf_int : Integrable f (volume.restrict Δk) :=
      hf_cont.continuousOn.integrableOn_compact hΔk_cpt
    have hf_nn : 0 ≤ᵐ[volume.restrict Δk] f :=
      Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
    have hf_bdd : f ≤ᵐ[volume.restrict Δk] fun _ ↦ (1 : ℝ) :=
      ae_restrict_of_forall_mem hΔk_meas fun u hu ↦ by
        obtain ⟨hu0, hu1⟩ := (TauCeti.mem_coordinateSimplex _ _).mp hu
        have hsum_nn : 0 ≤ ∑ i : Fin k, u i := sum_nonneg fun i _ ↦ hu0 i
        have h1_sub : 0 ≤ 1 - (∑ i : Fin k, u i) ^ q :=
          sub_nonneg.mpr (Real.rpow_le_one hsum_nn hu1 hq.le)
        dsimp [f]
        rw [max_eq_left hsum_nn, max_eq_left h1_sub]
        exact Real.rpow_le_one h1_sub
          (sub_le_self 1 (Real.rpow_nonneg hsum_nn q)) hmq_pos.le
    have hlayer : ∫ u in Δk, f u =
        (Real.gammaChoose (((k + m : ℕ) : ℝ) / q) ((k : ℝ) / q) * (k ! : ℝ))⁻¹ := by
      rw [hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd]
      have hslice_t : ∀ t ∈ Ioc (0 : ℝ) 1,
          (volume.restrict Δk).real {u : Fin k → ℝ | t ≤ f u} =
            (1 - t ^ (q / (m : ℝ))) ^ ((k : ℝ) / q) * (k ! : ℝ)⁻¹ := by
        intro t ht
        set r : ℝ := (1 - t ^ (q / (m : ℝ))) ^ (1 / q)
        have h1t_nn : 0 ≤ 1 - t ^ (q / (m : ℝ)) :=
          sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2 hqm_pos.le)
        have hr_nn : 0 ≤ r := Real.rpow_nonneg h1t_nn _
        have hset : {u : Fin k → ℝ | t ≤ f u} ∩ Δk = r • Δk := by
          ext u
          rw [mem_inter_iff, mem_ofPred_eq, mem_smul_coordinateSimplex_iff hr_nn]
          constructor
          · rintro ⟨htf, hu⟩
            obtain ⟨hu0, hu1⟩ := (TauCeti.mem_coordinateSimplex _ _).mp hu
            have hsum_nn : 0 ≤ ∑ i : Fin k, u i := sum_nonneg fun i _ ↦ hu0 i
            have h1_sub : 0 ≤ 1 - (∑ i : Fin k, u i) ^ q :=
              sub_nonneg.mpr (Real.rpow_le_one hsum_nn hu1 hq.le)
            dsimp [f] at htf
            rw [max_eq_left hsum_nn, max_eq_left h1_sub] at htf
            have hpow := Real.rpow_le_rpow ht.1.le htf hqm_pos.le
            rw [← Real.rpow_mul h1_sub, div_mul_div_cancel₀ hq.ne', div_self hm_pos.ne',
              Real.rpow_one] at hpow
            refine ⟨hu0, ?_⟩
            calc ∑ i : Fin k, u i = ((∑ i : Fin k, u i) ^ q) ^ (1 / q) := by
                  rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
              _ ≤ r :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn q) (by linarith) (by positivity)
          · rintro ⟨hu0, hsum_r⟩
            have hsum_nn : 0 ≤ ∑ i : Fin k, u i := sum_nonneg fun i _ ↦ hu0 i
            have hr_le_one : r ≤ 1 :=
              Real.rpow_le_one h1t_nn
                (sub_le_self 1 (Real.rpow_nonneg ht.1.le _)) (by positivity)
            have hu_mem : u ∈ Δk :=
              (TauCeti.mem_coordinateSimplex _ _).mpr ⟨hu0, hsum_r.trans hr_le_one⟩
            have h1_sub : 0 ≤ 1 - (∑ i : Fin k, u i) ^ q :=
              sub_nonneg.mpr (Real.rpow_le_one hsum_nn (hsum_r.trans hr_le_one) hq.le)
            have hsum_q : (∑ i : Fin k, u i) ^ q ≤ 1 - t ^ (q / (m : ℝ)) := by
              calc (∑ i : Fin k, u i) ^ q ≤ r ^ q :=
                    Real.rpow_le_rpow hsum_nn hsum_r hq.le
                _ = 1 - t ^ (q / (m : ℝ)) := by
                    dsimp [r]
                    rw [← Real.rpow_mul h1t_nn, one_div_mul_cancel hq.ne', Real.rpow_one]
            refine ⟨?_, hu_mem⟩
            dsimp [f]
            rw [max_eq_left hsum_nn, max_eq_left h1_sub]
            have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht.1.le _)
              (by linarith : t ^ (q / (m : ℝ)) ≤ 1 - (∑ i : Fin k, u i) ^ q) hmq_pos.le
            rwa [← Real.rpow_mul ht.1.le, div_mul_div_cancel₀ hm_pos.ne',
              div_self hq.ne', Real.rpow_one] at hpow
        have hmeas_t : MeasurableSet {u : Fin k → ℝ | t ≤ f u} :=
          (isClosed_le continuous_const hf_cont).measurableSet
        have hr_pow : r ^ k = (1 - t ^ (q / (m : ℝ))) ^ ((k : ℝ) / q) := by
          dsimp [r]
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul h1t_nn, one_div_mul_eq_div]
        rw [measureReal_def, Measure.restrict_apply hmeas_t, hset, ← measureReal_def,
          volumeReal_smul_coordinateSimplex hr_nn, hr_pow, div_eq_mul_inv]
      rw [setIntegral_congr_fun measurableSet_Ioc hslice_t, integral_mul_const,
        ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have heval :
          ∫ t in (0 : ℝ)..1, (1 - t ^ (q / (m : ℝ))) ^ ((k : ℝ) / q) =
            (Real.gammaChoose (((k + m : ℕ) : ℝ) / q) ((k : ℝ) / q))⁻¹ := by
        have hcongr :
            (∫ t in (0 : ℝ)..1, (1 - t ^ (q / (m : ℝ))) ^ ((k : ℝ) / q)) =
              ∫ t in (0 : ℝ)..1, (1 - t ^ (q / (m : ℝ))) ^ (((k : ℝ) / q + 1) - 1) := by
          simp_rw [add_sub_cancel_right]
        rw [hcongr, TauCeti.integral_one_sub_rpow_rpow hqm_pos (by positivity), inv_div,
          Real.beta_eq_one_div_mul_gammaChoose hmq_pos.ne']
        have hsum_km : (m : ℝ) / q + (k : ℝ) / q = ((k + m : ℕ) : ℝ) / q := by
          push_cast; ring
        have hgc_ne : Real.gammaChoose (((k + m : ℕ) : ℝ) / q) ((k : ℝ) / q) ≠ 0 :=
          (gammaChoose_div_pos (Nat.le_add_right k m) hq).ne'
        rw [hsum_km]
        field_simp [hq.ne', hm_pos.ne', hgc_ne]
      rw [heval, mul_inv]
    rw [hlayer]
    have hfac : ((k + m)! : ℝ) = ((k + m).choose k : ℝ) * (k ! : ℝ) * (m ! : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat.symm
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm_fac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch_ne : ((k + m).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right k m)).ne'
    have hgc_ne : Real.gammaChoose (((k + m : ℕ) : ℝ) / q) ((k : ℝ) / q) ≠ 0 :=
      (gammaChoose_div_pos (Nat.le_add_right k m) hq).ne'
    rw [hfac]
    field_simp [hk_ne, hm_fac_ne, hch_ne, hgc_ne]

/-- **Exact Real Volume of the $L_p$-Difference Body of the Standard Simplex**:
for $p \in (1, \infty]$ with Hölder conjugate $q \in [1, \infty)$ satisfying
`ENNReal.HolderConjugate p (ENNReal.ofReal q)` and `S = TauCeti.fullSimplex n`,
$$\mathrm{vol}_{\mathbb{R}}(S +_p (-S)) = c_{n, q}\,\mathrm{vol}_{\mathbb{R}}(S).$$ -/
theorem volumeReal_lpMinkowskiSum_fullSimplex_neg (n : ℕ) {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    volume.real (lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n)) =
      lpRogersShephardConst n q * volume.real (TauCeti.fullSimplex n) := by
  have hq1 : 1 ≤ q := one_le_of_holderConjugate_ofReal hpq
  have hq : 0 < q := by linarith
  set D : Set (EuclideanSpace ℝ (Fin n)) :=
    lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n)
  have hD_meas : MeasurableSet D :=
    (isClosed_lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n)).measurableSet
  have hvol_eq : volume.real D =
      volume.real (⋃ s ∈ (univ : Finset (Finset (Fin n))), orthantLpRegion q s) := by
    have hpre : (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' D =
        ⋃ s ∈ (univ : Finset (Finset (Fin n))), orthantLpRegion q s := by
      simpa using preimage_toLp_lpMinkowskiSum_fullSimplex_eq_iUnion (n := n) hpq
    rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      hD_meas.nullMeasurableSet, hpre, ← measureReal_def]
  rw [hvol_eq, measureReal_biUnion_finset₀
    ((aeDisjoint_orthantLpRegion q).set_pairwise _)
    (fun s _ ↦ (isClosed_orthantLpRegion hq s).measurableSet.nullMeasurableSet)
    (fun s _ ↦ (isCompact_orthantLpRegion hq s).measure_lt_top.ne)]
  have hterm : ∀ s : Finset (Fin n),
      volume.real (orthantLpRegion q s) =
        (n.choose #s : ℝ) /
          ((n ! : ℝ) * Real.gammaChoose ((n : ℝ) / q) ((#s : ℝ) / q)) := by
    intro s
    have hcard : #s + #(sᶜ) = n := by simp
    rw [measureReal_def, volume_orthantLpRegion_eq_prodSimplexLpRegion q s, ← measureReal_def,
      volumeReal_prodSimplexLpRegion #s #(sᶜ) hq, hcard]
  simp_rw [hterm]
  have hmaps : ((univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).MapsTo
      Finset.card (Finset.range (n + 1)) := fun s _ ↦
    Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  rw [TauCeti.volume_real_fullSimplex n, lpRogersShephardConst_def, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hfilt : univ.filter (fun s : Finset (Fin n) ↦ #s = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext s; simp [mem_powersetCard]
  have hsum_k :
      (∑ s ∈ univ.filter (fun s : Finset (Fin n) ↦ #s = k),
        (n.choose #s : ℝ) /
          ((n ! : ℝ) * Real.gammaChoose ((n : ℝ) / q) ((#s : ℝ) / q))) =
      ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k,
        (n.choose k : ℝ) /
          ((n ! : ℝ) * Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q)) := by
    rw [← hfilt]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [(mem_filter.mp hs).2]
  rw [hsum_k, sum_const, card_powersetCard, card_fin, nsmul_eq_mul]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hgc_ne : Real.gammaChoose ((n : ℝ) / q) ((k : ℝ) / q) ≠ 0 :=
    (gammaChoose_div_pos (Nat.lt_succ_iff.mp (mem_range.mp hk)) hq).ne'
  field_simp [hn_ne, hgc_ne]

/-- `ℝ≥0∞`-valued Lebesgue volume of the $L_p$-difference body of `TauCeti.fullSimplex n`. -/
theorem volume_lpMinkowskiSum_fullSimplex_neg (n : ℕ) {p : ℝ≥0∞} {q : ℝ}
    (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    volume (lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n)) =
      ENNReal.ofReal (lpRogersShephardConst n q) * volume (TauCeti.fullSimplex n) := by
  have hq : 0 < q := by linarith [one_le_of_holderConjugate_ofReal hpq]
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p (ENNReal.ofReal q)
  have hcpt : IsCompact
      (lpMinkowskiSum p (TauCeti.fullSimplex n) (-TauCeti.fullSimplex n)) :=
    isCompact_lpMinkowskiSum hp1 (TauCeti.isBounded_fullSimplex n)
      (TauCeti.zero_mem_fullSimplex n) (TauCeti.isBounded_fullSimplex n).neg (by simp)
  rw [← ENNReal.ofReal_toReal hcpt.measure_lt_top.ne,
    ← ENNReal.ofReal_toReal (TauCeti.isCompact_fullSimplex n).measure_lt_top.ne,
    ← measureReal_def, ← measureReal_def,
    volumeReal_lpMinkowskiSum_fullSimplex_neg n hpq,
    ENNReal.ofReal_mul (lpRogersShephardConst_pos n hq).le]

end StandardSimplex

/-! ### 3. General finite-dimensional simplex volume formula and sharpness witnesses -/

section GeneralSimplex

/-- Every full-dimensional simplex $K \subseteq E$ in a finite-dimensional real vector space $E$
with $0 \in \mathrm{ext}_{\mathbb{R}}(K)$ is the linear-equivalence image of the canonical standard
simplex `TauCeti.fullSimplex (Module.finrank ℝ E)`. -/
theorem exists_linearEquiv_image_fullSimplex_of_isSimplex_zero_mem_extremePoints
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsSimplex K) (h0 : (0 : E) ∈ K.extremePoints ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗ[ℝ] E,
      T '' TauCeti.fullSimplex (Module.finrank ℝ E) = K := by
  set n : ℕ := Module.finrank ℝ E
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  rw [extremePoints_closedSimplex] at h0
  obtain ⟨i₀, hi₀⟩ := h0
  let s' : Affine.Simplex ℝ E n := s.reindex (Equiv.swap i₀ 0)
  have hs'_closed : s'.closedSimplex = s.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
      s.reindex_range_points]
  have hs'_zero : s'.points 0 = 0 := by
    change s.points ((Equiv.swap i₀ 0).symm 0) = 0
    simpa [Equiv.swap_comm] using hi₀
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E :=
    s'.coordLinear.linearEquivOfInjective s'.coordLinear_injective hdim
  refine ⟨T, ?_⟩
  have hmap : (T : EuclideanSpace ℝ (Fin n) → E) = s'.coordMap := by
    ext α
    change s'.coordLinear α = s'.coordMap α
    rw [s'.coordMap_eq_add_coordLinear, hs'_zero, zero_add]
  rw [hmap, s'.image_coordMap_fullSimplex, hs'_closed]

section HaarVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **`ℝ≥0∞` Volume of the $L_p$-Difference Body of a Simplex with a Vertex at the Origin**:
for any full-dimensional simplex $K \subseteq E$ with $0 \in \mathrm{ext}_{\mathbb{R}}(K)$ and any
$p \in (1, \infty]$ with Hölder conjugate $q \in [1, \infty)$ satisfying
`ENNReal.HolderConjugate p (ENNReal.ofReal q)`,
$$\mathrm{vol}(K +_p (-K)) = c_{\dim E, q}\,\mathrm{vol}(K).$$ -/
theorem volume_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints
    {K : Set E} (hK : IsSimplex K) (h0 : (0 : E) ∈ K.extremePoints ℝ)
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    volume (lpMinkowskiSum p K (-K)) =
      ENNReal.ofReal (lpRogersShephardConst (Module.finrank ℝ E) q) * volume K := by
  set n : ℕ := Module.finrank ℝ E
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p (ENNReal.ofReal q)
  obtain ⟨T, hTK⟩ := exists_linearEquiv_image_fullSimplex_of_isSimplex_zero_mem_extremePoints hK h0
  let S : Set (EuclideanSpace ℝ (Fin n)) := TauCeti.fullSimplex n
  have hTnegS : T '' (-S) = -K := by
    rw [← hTK]
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, hx, by rw [map_neg, hxy]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, Set.mem_neg.mpr (by simpa using hx), by rw [map_neg, hxy, neg_neg]⟩⟩
  have hTD : T '' lpMinkowskiSum p S (-S) = lpMinkowskiSum p K (-K) := by
    have himg := image_linearMap_lpMinkowskiSum hp1 T.toLinearMap
      (TauCeti.isBounded_fullSimplex n) (TauCeti.zero_mem_fullSimplex n)
      (TauCeti.isBounded_fullSimplex n).neg (by simp [Set.mem_neg])
    rw [LinearEquiv.coe_coe, hTK, hTnegS] at himg
    exact himg
  let Tc : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E := T.toContinuousLinearEquiv
  let μ' : Measure (EuclideanSpace ℝ (Fin n)) := (volume : Measure E).map Tc.symm
  have : μ'.IsAddHaarMeasure := Tc.symm.isAddHaarMeasure_map (volume : Measure E)
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ' volume
  have hμ'_eq : μ' = c • (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Measure.isAddLeftInvariant_eq_smul μ' volume
  have hscale : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      (volume : Measure E) (T '' A) = (c : ℝ≥0∞) * volume A := by
    intro A hA
    have hpre : Tc.symm ⁻¹' A = T '' A := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨Tc.symm y, hy, Tc.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by subst hxy; exact (Tc.symm_apply_apply x).symm ▸ hx⟩
    have hmap_apply : μ' A = (volume : Measure E) (T '' A) := by
      rw [← hpre]
      exact Measure.map_apply Tc.symm.continuous.measurable hA
    rw [← hmap_apply, hμ'_eq, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hD_meas : MeasurableSet (lpMinkowskiSum p S (-S)) :=
    (isClosed_lpMinkowskiSum p S (-S)).measurableSet
  rw [← hTD, ← hTK, hscale _ hD_meas, hscale _ (TauCeti.measurableSet_fullSimplex n),
    volume_lpMinkowskiSum_fullSimplex_neg n hpq, mul_left_comm]

/-- **Exact Real Volume of the $L_p$-Difference Body of a Simplex** (Godbersen–Lenz–Schütt):
for any full-dimensional simplex $K \subseteq E$ in a finite-dimensional real inner product space
equipped with an additive Haar measure, if $0 \in \mathrm{ext}_{\mathbb{R}}(K)$ and
$p \in (1, \infty]$ has Hölder conjugate $q \in [1, \infty)$ satisfying
`ENNReal.HolderConjugate p (ENNReal.ofReal q)`, then
$$\mathrm{vol}_{\mathbb{R}}(K +_p (-K)) = c_{\dim E, q}\,\mathrm{vol}_{\mathbb{R}}(K).$$ -/
theorem volumeReal_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints
    {K : Set E} (hK : IsSimplex K) (h0 : (0 : E) ∈ K.extremePoints ℝ)
    {p : ℝ≥0∞} {q : ℝ} (hpq : ENNReal.HolderConjugate p (ENNReal.ofReal q)) :
    volume.real (lpMinkowskiSum p K (-K)) =
      lpRogersShephardConst (Module.finrank ℝ E) q * volume.real K := by
  have hq : 0 < q := by linarith [one_le_of_holderConjugate_ofReal hpq]
  rw [measureReal_def, measureReal_def,
    volume_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints hK h0 hpq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (lpRogersShephardConst_pos _ hq).le]

end HaarVolume

section Witnesses

/-- Concrete $1$-dimensional witness at $p = \infty, q = 1$: for $K = [0, 1] \subseteq \mathbb{R}$,
$0 \in \mathrm{ext}_{\mathbb{R}}(K)$ and $\mathrm{vol}_{\mathbb{R}}(K +_\infty (-K)) = 2 =
c_{1, 1}\,\mathrm{vol}_{\mathbb{R}}(K)$. -/
theorem volumeReal_lpMinkowskiSum_top_Icc_zero_one :
    volume.real (lpMinkowskiSum ⊤ (Icc (0 : ℝ) 1) (-Icc (0 : ℝ) 1)) = 2 ∧
      volume.real (lpMinkowskiSum ⊤ (Icc (0 : ℝ) 1) (-Icc (0 : ℝ) 1)) =
        lpRogersShephardConst 1 1 * volume.real (Icc (0 : ℝ) 1) := by
  have hK : IsSimplex (Icc (0 : ℝ) 1) := isSimplex_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by
    rw [extremePoints_Icc zero_le_one]
    exact Or.inl rfl
  have hpq : ENNReal.HolderConjugate ⊤ (ENNReal.ofReal 1) := by
    rw [ENNReal.ofReal_one]
    infer_instance
  have hformula := volumeReal_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints hK h0 hpq
  rw [Module.finrank_self ℝ] at hformula
  have hval : lpRogersShephardConst 1 1 * volume.real (Icc (0 : ℝ) 1) = 2 := by
    rw [lpRogersShephardConst_one 1, Real.volume_real_Icc]
    norm_num
  exact ⟨hformula.trans hval, hformula⟩

/-- **Sharpness of `0 ∈ K.extremePoints ℝ`**: $K = [-1, 1] \subseteq \mathbb{R}$ is a $1$-simplex
containing $0$ in its interior (so $0 \notin \mathrm{ext}_{\mathbb{R}}(K)$), and
$K +_\infty (-K) = [-1, 1]$ has volume $2 < 4 = c_{1, 1}\,\mathrm{vol}_{\mathbb{R}}(K)$. -/
theorem volumeReal_lpMinkowskiSum_top_Icc_neg_one_one_lt :
    let K : Set ℝ := Icc (-1 : ℝ) 1
    IsSimplex K ∧ (0 : ℝ) ∈ K ∧ (0 : ℝ) ∉ K.extremePoints ℝ ∧
      lpMinkowskiSum ⊤ K (-K) = K ∧
      volume.real (lpMinkowskiSum ⊤ K (-K)) = 2 ∧
      volume.real (lpMinkowskiSum ⊤ K (-K)) < lpRogersShephardConst 1 1 * volume.real K := by
  let K : Set ℝ := Icc (-1 : ℝ) 1
  have hK : IsSimplex K := isSimplex_Icc (by norm_num : (-1 : ℝ) < 1)
  have h0K : (0 : ℝ) ∈ K := ⟨by norm_num, by norm_num⟩
  have h0_not_ext : (0 : ℝ) ∉ K.extremePoints ℝ := by
    rw [extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hnegK : -K = K := by
    ext x
    simp only [K, Set.mem_neg, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have htop : lpMinkowskiSum ⊤ K (-K) = K := by
    rw [hnegK, lpMinkowskiSum_top isCompact_Icc ⟨0, h0K⟩ isCompact_Icc ⟨0, h0K⟩,
      Set.union_self, (convex_Icc (-1 : ℝ) 1).convexHull_eq]
  have hvolK : volume.real K = 2 := by
    simp only [K, Real.volume_real_Icc]
    norm_num
  have hc1 : lpRogersShephardConst 1 1 = 2 := by
    rw [lpRogersShephardConst_one 1]; norm_num
  refine ⟨hK, h0K, h0_not_ext, htop, ?_, ?_⟩
  · rw [htop, hvolK]
  · rw [htop, hvolK, hc1]; norm_num

/-- Active $2$-dimensional finite-exponent witness at $p = q = 2$ on `TauCeti.fullSimplex 2`:
$0 \in \mathrm{ext}_{\mathbb{R}}(\Delta_2)$ and $\mathrm{vol}_{\mathbb{R}}(\Delta_2 +_2 (-\Delta_2))
= c_{2, 2} / 2 = 1 + \frac{\pi}{2} > 0$. -/
theorem volumeReal_lpMinkowskiSum_two_fullSimplex_two :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
    IsSimplex S ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ S.extremePoints ℝ ∧
      volume.real (lpMinkowskiSum 2 S (-S)) = lpRogersShephardConst 2 2 / 2 ∧
      0 < volume.real (lpMinkowskiSum 2 S (-S)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
  have hS : IsSimplex S :=
    (Affine.Simplex.stdEuclideanSimplex_closedSimplex 2 ▸
      isSimplex_stdEuclideanSimplex 2 : IsSimplex (TauCeti.fullSimplex 2))
  have h0_ext : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S.extremePoints ℝ := by
    have hclosed : S = (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex :=
      (Affine.Simplex.stdEuclideanSimplex_closedSimplex 2).symm
    rw [hclosed, extremePoints_closedSimplex]
    exact ⟨0, Affine.Simplex.stdEuclideanSimplex_points_zero 2⟩
  have hpq : ENNReal.HolderConjugate 2 (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]
    infer_instance
  have hvol := volumeReal_lpMinkowskiSum_neg_of_isSimplex_zero_mem_extremePoints hS h0_ext hpq
  rw [finrank_euclideanSpace_fin] at hvol
  have hvolS : volume.real S = (2 : ℝ)⁻¹ := by
    rw [TauCeti.volume_real_fullSimplex 2]
    norm_num
  have hval : volume.real (lpMinkowskiSum 2 S (-S)) = lpRogersShephardConst 2 2 / 2 := by
    rw [hvol, hvolS, div_eq_mul_inv]
  refine ⟨hS, h0_ext, hval, ?_⟩
  rw [hval]
  exact div_pos (lpRogersShephardConst_pos 2 two_pos) two_pos

end Witnesses

end GeneralSimplex

end Convex
