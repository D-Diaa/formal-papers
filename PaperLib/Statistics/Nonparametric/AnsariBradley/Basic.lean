module

public import PaperLib.Statistics.Nonparametric.LinearRank.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Ansari–Bradley Two-Sample Dispersion Scores, Closed-Form Moments, and Finite-Sample Bounds

Finite-sample theory of the Ansari–Bradley (1960) two-sample nonparametric scale and dispersion
test on $\mathbb{R}^{m+n}$:

1. **Ansari–Bradley dispersion scores and continuum tent profile
   (`ProbabilityTheory.ansariBradleyScore`, `ProbabilityTheory.ansariBradleyProfile`)**: folded
   rank scores $R_N(r) = \min(r + 1, N - r)$, reflection symmetry under `Fin.rev`, piecewise even
   ($N = 2k$) and odd ($N = 2k + 1$) profiles, exact sums and sums of squares, and uniform $1 / N$
   approximation by the $1$-Lipschitz tent profile $\varphi_{\mathrm{AB}}(u) = \min(u, 1 - u)$.
2. **Test statistic, null moments, standardized $Z$-statistic, normal $p$-values, and scale-sign
   invariance (`ProbabilityTheory.ansariBradleyStat`, `ProbabilityTheory.ansariBradleyMean`,
   `ProbabilityTheory.ansariBradleyVar`, `ProbabilityTheory.ansariBradleyZStat`,
   `ProbabilityTheory.ansariBradleyLeftPValue`, `ProbabilityTheory.ansariBradleyRightPValue`,
   `ProbabilityTheory.ansariBradleyTwoSidedPValue`)**: Borel measurability, $L^p$ integrability,
   $[0, 1]$ $p$-value bounds, tie-safe location and positive-scale invariance, and sign-flip and
   nonzero-scale invariance on injective tuples via `tupleRank (-z) i = (tupleRank z i).rev`.
3. **Closed-form parity formulas and exact null moments**: rational closed forms for
   `ansariBradleyMean`, `ansariBradleyVar`, and `ansariBradleyZStat` in even and odd pooled sample
   sizes, positivity characterization `0 < ansariBradleyVar m n ↔ 0 < m ∧ 0 < n ∧ 3 ≤ m + n`, and
   exact null expectation and variance under `Equiv.Perm.uniformMeasure` and i.i.d. atomless laws.
4. **Finite-sample witnesses and fixed-$n$ non-Gaussianity sharpness**: exact extremal evaluations
   at $m = n = 2$, the uniform envelope $|W_{2k-1, 1}^*(z)| < \sqrt{3}$ for $n = 1$, vanishing
   super-$\sqrt{3}$ tail probability, and impossibility of convergence in distribution to
   $\mathcal{N}(0, 1)$ as $k \to \infty$.

## Main declarations

- `ProbabilityTheory.ansariBradleyScore`, `ProbabilityTheory.sum_ansariBradleyScore_even`,
  `ProbabilityTheory.sum_ansariBradleyScore_odd`,
  `ProbabilityTheory.sum_sq_ansariBradleyScore_even`,
  `ProbabilityTheory.sum_sq_ansariBradleyScore_odd`.
- `ProbabilityTheory.ansariBradleyProfile`, `ProbabilityTheory.lipschitzWith_ansariBradleyProfile`,
  `ProbabilityTheory.abs_ansariBradleyScore_div_sub_profile_le`.
- `ProbabilityTheory.ansariBradleyStat`, `ProbabilityTheory.ansariBradleyMean`,
  `ProbabilityTheory.ansariBradleyVar`, `ProbabilityTheory.ansariBradleyZStat`,
  `ProbabilityTheory.ansariBradleyLeftPValue`, `ProbabilityTheory.ansariBradleyRightPValue`,
  `ProbabilityTheory.ansariBradleyTwoSidedPValue`.
- `ProbabilityTheory.tupleRank_neg_apply_of_injective`,
  `ProbabilityTheory.ansariBradleyZStat_const_mul_of_injective`.
- `ProbabilityTheory.ansariBradleyMean_of_even`, `ProbabilityTheory.ansariBradleyVar_of_even`,
  `ProbabilityTheory.ansariBradleyMean_of_odd`, `ProbabilityTheory.ansariBradleyVar_of_odd`,
  `ProbabilityTheory.ansariBradleyVar_pos_iff`.
- `ProbabilityTheory.abs_ansariBradleyZStat_odd_one_lt_sqrt_three`,
  `ProbabilityTheory.not_tendstoInDistribution_ansariBradleyZStat_odd_one`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Finset
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Ansari–Bradley dispersion scores and continuum tent profile -/

section AnsariBradleyScore

/-- The Ansari–Bradley dispersion score $R_N(r) = \min(r + 1, N - r)$ assigned to 0-based rank
$r \in \mathrm{Fin}\,N$, folding inward symmetrically from $1$ at both extreme ranks. -/
def ansariBradleyScore (N : ℕ) (r : Fin N) : ℕ := min (r.val + 1) (N - r.val)

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyScore`. -/
theorem ansariBradleyScore_def (N : ℕ) (r : Fin N) :
    ansariBradleyScore N r = min (r.val + 1) (N - r.val) := rfl

/-- Every Ansari–Bradley dispersion score is at least $1$. -/
theorem one_le_ansariBradleyScore {N : ℕ} (r : Fin N) : 1 ≤ ansariBradleyScore N r := by
  rw [ansariBradleyScore_def]; omega

/-- Every Ansari–Bradley dispersion score is strictly positive. -/
theorem ansariBradleyScore_pos {N : ℕ} (r : Fin N) : 0 < ansariBradleyScore N r :=
  one_le_ansariBradleyScore r

/-- Upper bound `ansariBradleyScore N r ≤ N / 2 + 1` for every rank $r \in \mathrm{Fin}\,N$. -/
theorem ansariBradleyScore_le_half_add_one {N : ℕ} (r : Fin N) :
    ansariBradleyScore N r ≤ N / 2 + 1 := by
  rw [ansariBradleyScore_def]; omega

/-- For an even pooled sample size $N = 2k$, every Ansari–Bradley score is at most $k$. -/
theorem ansariBradleyScore_even_le {k : ℕ} (r : Fin (2 * k)) :
    ansariBradleyScore (2 * k) r ≤ k := by
  rw [ansariBradleyScore_def]; omega

/-- For an odd pooled sample size $N = 2k + 1$, every Ansari–Bradley score is at most $k + 1$. -/
theorem ansariBradleyScore_odd_le {k : ℕ} (r : Fin (2 * k + 1)) :
    ansariBradleyScore (2 * k + 1) r ≤ k + 1 := by
  rw [ansariBradleyScore_def]; omega

/-- Reflection symmetry $R_N(N - 1 - r) = R_N(r)$ under `Fin.rev`. -/
@[simp, grind =] theorem ansariBradleyScore_rev {N : ℕ} (r : Fin N) :
    ansariBradleyScore N r.rev = ansariBradleyScore N r := by
  rw [ansariBradleyScore_def, ansariBradleyScore_def, Fin.val_rev]; omega

/-- Lower-half score formula for even pooled size $N = 2k$: if $r < k$, then $R_{2k}(r) = r + 1$. -/
theorem ansariBradleyScore_even_of_lt {k : ℕ} {r : Fin (2 * k)} (hr : r.val < k) :
    ansariBradleyScore (2 * k) r = r.val + 1 := by
  rw [ansariBradleyScore_def]; omega

/-- Upper-half score formula for even pooled size $N = 2k$: if $k \le r$, then
$R_{2k}(r) = 2k - r$. -/
theorem ansariBradleyScore_even_of_le {k : ℕ} {r : Fin (2 * k)} (hr : k ≤ r.val) :
    ansariBradleyScore (2 * k) r = 2 * k - r.val := by
  rw [ansariBradleyScore_def]; omega

/-- Lower-half and median score formula for odd pooled size $N = 2k + 1$: if $r \le k$, then
$R_{2k+1}(r) = r + 1$. -/
theorem ansariBradleyScore_odd_of_le {k : ℕ} {r : Fin (2 * k + 1)} (hr : r.val ≤ k) :
    ansariBradleyScore (2 * k + 1) r = r.val + 1 := by
  rw [ansariBradleyScore_def]; omega

/-- Strict upper-half score formula for odd pooled size $N = 2k + 1$: if $k < r$, then
$R_{2k+1}(r) = 2k + 1 - r$. -/
theorem ansariBradleyScore_odd_of_lt {k : ℕ} {r : Fin (2 * k + 1)} (hr : k < r.val) :
    ansariBradleyScore (2 * k + 1) r = 2 * k + 1 - r.val := by
  rw [ansariBradleyScore_def]; omega

private lemma two_mul_sum_succ (k : ℕ) : 2 * ∑ i : Fin k, (i.val + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma six_mul_sum_sq_succ (k : ℕ) :
    6 * ∑ i : Fin k, (i.val + 1) ^ 2 = k * (k + 1) * (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma sum_sub_val_eq_sum_succ (k : ℕ) (f : ℕ → ℕ) :
    (∑ j : Fin k, f (k - j.val)) = ∑ j : Fin k, f (j.val + 1) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin k ↦ f (j.val + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg f ?_
  rw [Fin.revPerm_apply, Fin.val_rev]; omega

/-- Exact score sum for even pooled sample size $N = 2k$:
$\sum_{r : \mathrm{Fin}\,(2k)} R_{2k}(r) = k(k + 1)$. -/
theorem sum_ansariBradleyScore_even (k : ℕ) :
    ∑ r : Fin (2 * k), ansariBradleyScore (2 * k) r = k * (k + 1) := by
  let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (two_mul k).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : ∀ i : Fin k, ansariBradleyScore (2 * k) (e (Fin.castAdd k i)) = i.val + 1 :=
    fun i ↦ ansariBradleyScore_even_of_lt (by simp [e])
  have h2 : ∀ j : Fin k, ansariBradleyScore (2 * k) (e (Fin.natAdd k j)) = k - j.val := fun j ↦ by
    rw [ansariBradleyScore_even_of_le (by simp [e])]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
  simp_rw [h1, h2]
  rw [sum_sub_val_eq_sum_succ k (fun n ↦ n), ← two_mul]
  exact two_mul_sum_succ k

/-- Real-valued score sum for even pooled sample size $N = 2k$. -/
theorem sum_ansariBradleyScore_even_real (k : ℕ) :
    ∑ r : Fin (2 * k), (ansariBradleyScore (2 * k) r : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
  exact_mod_cast sum_ansariBradleyScore_even k

/-- Exact score sum for odd pooled sample size $N = 2k + 1$:
$\sum_{r : \mathrm{Fin}\,(2k+1)} R_{2k+1}(r) = (k + 1)^2$. -/
theorem sum_ansariBradleyScore_odd (k : ℕ) :
    ∑ r : Fin (2 * k + 1), ansariBradleyScore (2 * k + 1) r = (k + 1) ^ 2 := by
  let e : Fin ((k + 1) + k) ≃ Fin (2 * k + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : ∀ i : Fin (k + 1),
      ansariBradleyScore (2 * k + 1) (e (Fin.castAdd k i)) = i.val + 1 :=
    fun i ↦ ansariBradleyScore_odd_of_le (by simp [e]; omega)
  have h2 : ∀ j : Fin k,
      ansariBradleyScore (2 * k + 1) (e (Fin.natAdd (k + 1) j)) = k - j.val := fun j ↦ by
    rw [ansariBradleyScore_odd_of_lt (by simp [e]; omega)]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
  simp_rw [h1, h2]
  rw [sum_sub_val_eq_sum_succ k (fun n ↦ n)]
  have hmul : 2 * ((∑ i : Fin (k + 1), (i.val + 1)) + ∑ j : Fin k, (j.val + 1)) =
      2 * (k + 1) ^ 2 := by
    rw [mul_add, two_mul_sum_succ (k + 1), two_mul_sum_succ k]; ring
  omega

/-- Real-valued score sum for odd pooled sample size $N = 2k + 1$. -/
theorem sum_ansariBradleyScore_odd_real (k : ℕ) :
    ∑ r : Fin (2 * k + 1), (ansariBradleyScore (2 * k + 1) r : ℝ) = ((k : ℝ) + 1) ^ 2 := by
  exact_mod_cast sum_ansariBradleyScore_odd k

/-- Exact sum of squared scores for even pooled sample size $N = 2k$:
$3 \sum_{r : \mathrm{Fin}\,(2k)} R_{2k}(r)^2 = k(k + 1)(2k + 1)$. -/
theorem sum_sq_ansariBradleyScore_even (k : ℕ) :
    3 * ∑ r : Fin (2 * k), (ansariBradleyScore (2 * k) r) ^ 2 = k * (k + 1) * (2 * k + 1) := by
  let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (two_mul k).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : ∀ i : Fin k, (ansariBradleyScore (2 * k) (e (Fin.castAdd k i))) ^ 2 =
      (i.val + 1) ^ 2 := fun i ↦ by
    rw [ansariBradleyScore_even_of_lt (by simp [e])]; rfl
  have h2 : ∀ j : Fin k, (ansariBradleyScore (2 * k) (e (Fin.natAdd k j))) ^ 2 =
      (k - j.val) ^ 2 := fun j ↦ by
    rw [ansariBradleyScore_even_of_le (by simp [e])]
    simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    exact congrArg (· ^ 2) (by omega)
  simp_rw [h1, h2]
  rw [sum_sub_val_eq_sum_succ k (· ^ 2), ← two_mul, ← mul_assoc]
  exact six_mul_sum_sq_succ k

/-- Real-valued sum of squared scores for even pooled sample size $N = 2k$. -/
theorem sum_sq_ansariBradleyScore_even_real (k : ℕ) :
    ∑ r : Fin (2 * k), ((ansariBradleyScore (2 * k) r : ℝ)) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 3 := by
  have h : (3 : ℝ) * ∑ r : Fin (2 * k), ((ansariBradleyScore (2 * k) r : ℝ)) ^ 2 =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
    exact_mod_cast sum_sq_ansariBradleyScore_even k
  linarith

/-- Exact sum of squared scores for odd pooled sample size $N = 2k + 1$:
$3 \sum_{r : \mathrm{Fin}\,(2k+1)} R_{2k+1}(r)^2 = (k + 1)(2k^2 + 4k + 3)$. -/
theorem sum_sq_ansariBradleyScore_odd (k : ℕ) :
    3 * ∑ r : Fin (2 * k + 1), (ansariBradleyScore (2 * k + 1) r) ^ 2 =
      (k + 1) * (2 * k ^ 2 + 4 * k + 3) := by
  let e : Fin ((k + 1) + k) ≃ Fin (2 * k + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : ∀ i : Fin (k + 1),
      (ansariBradleyScore (2 * k + 1) (e (Fin.castAdd k i))) ^ 2 = (i.val + 1) ^ 2 := fun i ↦ by
    rw [ansariBradleyScore_odd_of_le (by simp [e]; omega)]; rfl
  have h2 : ∀ j : Fin k,
      (ansariBradleyScore (2 * k + 1) (e (Fin.natAdd (k + 1) j))) ^ 2 = (k - j.val) ^ 2 :=
    fun j ↦ by
      rw [ansariBradleyScore_odd_of_lt (by simp [e]; omega)]
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      exact congrArg (· ^ 2) (by omega)
  simp_rw [h1, h2]
  rw [sum_sub_val_eq_sum_succ k (· ^ 2)]
  have hmul : 2 * (3 * ((∑ i : Fin (k + 1), (i.val + 1) ^ 2) + ∑ j : Fin k, (j.val + 1) ^ 2)) =
      2 * ((k + 1) * (2 * k ^ 2 + 4 * k + 3)) := by
    calc
      2 * (3 * ((∑ i : Fin (k + 1), (i.val + 1) ^ 2) + ∑ j : Fin k, (j.val + 1) ^ 2))
          = 6 * (∑ i : Fin (k + 1), (i.val + 1) ^ 2) + 6 * ∑ j : Fin k, (j.val + 1) ^ 2 := by ring
      _ = (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) + k * (k + 1) * (2 * k + 1) := by
          rw [six_mul_sum_sq_succ (k + 1), six_mul_sum_sq_succ k]
      _ = 2 * ((k + 1) * (2 * k ^ 2 + 4 * k + 3)) := by ring
  omega

/-- Real-valued sum of squared scores for odd pooled sample size $N = 2k + 1$. -/
theorem sum_sq_ansariBradleyScore_odd_real (k : ℕ) :
    ∑ r : Fin (2 * k + 1), ((ansariBradleyScore (2 * k + 1) r : ℝ)) ^ 2 =
      ((k : ℝ) + 1) * (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 3) / 3 := by
  have h : (3 : ℝ) * ∑ r : Fin (2 * k + 1), ((ansariBradleyScore (2 * k + 1) r : ℝ)) ^ 2 =
      ((k : ℝ) + 1) * (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 3) := by
    exact_mod_cast sum_sq_ansariBradleyScore_odd k
  linarith

/-- The continuum Ansari–Bradley tent score-generating profile $\varphi_{\mathrm{AB}}(u) =
\min(u, 1 - u)$ on $\mathbb{R}$. -/
def ansariBradleyProfile (u : ℝ) : ℝ := min u (1 - u)

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyProfile`. -/
theorem ansariBradleyProfile_def (u : ℝ) : ansariBradleyProfile u = min u (1 - u) := rfl

/-- The tent profile `ProbabilityTheory.ansariBradleyProfile` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_ansariBradleyProfile : LipschitzWith 1 ansariBradleyProfile := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ansariBradleyProfile_def,
    ansariBradleyProfile_def]
  rcases min_cases x (1 - x) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    rcases min_cases y (1 - y) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    rw [hx1, hy1, abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

/-- On $[0, 1]$, `ProbabilityTheory.ansariBradleyProfile` is nonnegative. -/
theorem ansariBradleyProfile_nonneg_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    0 ≤ ansariBradleyProfile u := le_min hu.1 (sub_nonneg.mpr hu.2)

/-- Global peak bound `ansariBradleyProfile u ≤ 1 / 2` for all $u \in \mathbb{R}$. -/
theorem ansariBradleyProfile_le_half (u : ℝ) : ansariBradleyProfile u ≤ 1 / 2 := by
  rw [ansariBradleyProfile_def]
  rcases min_cases u (1 - u) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Reflection symmetry $\varphi_{\mathrm{AB}}(1 - u) = \varphi_{\mathrm{AB}}(u)$ around $1 / 2$. -/
theorem ansariBradleyProfile_symm (u : ℝ) :
    ansariBradleyProfile (1 - u) = ansariBradleyProfile u := by
  rw [ansariBradleyProfile_def, sub_sub_cancel, min_comm, ← ansariBradleyProfile_def]

/-- Uniform discretization error bound ($0 < N$):
$|R_N(r) / N - \varphi_{\mathrm{AB}}(r / N)| \le 1 / N$ for every $r \in \mathrm{Fin}\,N$. -/
theorem abs_ansariBradleyScore_div_sub_profile_le {N : ℕ} (hN : 0 < N) (r : Fin N) :
    |(ansariBradleyScore N r : ℝ) / (N : ℝ) - ansariBradleyProfile ((r : ℝ) / (N : ℝ))| ≤
      1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hscore : (ansariBradleyScore N r : ℝ) / (N : ℝ) =
      min ((r : ℝ) / (N : ℝ) + 1 / (N : ℝ)) (1 - (r : ℝ) / (N : ℝ)) := by
    rw [ansariBradleyScore_def, Nat.cast_min, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub r.isLt.le, ← min_div_div_right (Nat.cast_nonneg N), add_div, sub_div,
      div_self hN0]
  rw [hscore, ansariBradleyProfile_def]
  set a : ℝ := (r : ℝ) / (N : ℝ)
  set c : ℝ := 1 - a
  have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rcases min_cases (a + 1 / (N : ℝ)) c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases min_cases a c with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3, abs_le] <;> constructor <;> linarith

end AnsariBradleyScore

/-! ### 2. Test statistic, null moments, $Z$-statistic, normal $p$-values, and invariance -/

section AnsariBradleyStat

/-- The Ansari–Bradley two-sample dispersion statistic
$W_{m,n}(z) = \sum_{i : \mathrm{Fin}\,m} R_{m+n}(\pi_z(\mathrm{castAdd}\,n\,i))$ on a pooled sample
$z : \mathrm{Fin}\,(m + n) \to \mathbb{R}$. -/
noncomputable def ansariBradleyStat (m n : ℕ) (z : Fin (m + n) → ℝ) : ℝ :=
  twoSampleRankStat m n (fun r ↦ (ansariBradleyScore (m + n) r : ℝ)) z

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyStat`. -/
theorem ansariBradleyStat_def (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyStat m n z =
      twoSampleRankStat m n (fun r ↦ (ansariBradleyScore (m + n) r : ℝ)) z := rfl

/-- Explicit first-sample sum formula for `ProbabilityTheory.ansariBradleyStat`. -/
theorem ansariBradleyStat_eq_sum (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyStat m n z =
      ∑ i : Fin m, (ansariBradleyScore (m + n) (tupleRank z (Fin.castAdd n i)) : ℝ) := by
  rw [ansariBradleyStat_def, twoSampleRankStat_def]

@[simp, grind =] theorem ansariBradleyStat_zero_left (n : ℕ) (z : Fin (0 + n) → ℝ) :
    ansariBradleyStat 0 n z = 0 := by
  rw [ansariBradleyStat_def, twoSampleRankStat_zero_left]

/-- The exact finite-population null mean $\mu_{\mathrm{AB}}(m, n)$ of the Ansari–Bradley
two-sample statistic. -/
noncomputable def ansariBradleyMean (m n : ℕ) : ℝ :=
  linearRankMean m (fun r : Fin (m + n) ↦ (ansariBradleyScore (m + n) r : ℝ))

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyMean`. -/
theorem ansariBradleyMean_def (m n : ℕ) :
    ansariBradleyMean m n =
      linearRankMean m (fun r : Fin (m + n) ↦ (ansariBradleyScore (m + n) r : ℝ)) := rfl

@[simp, grind =] theorem ansariBradleyMean_zero_left (n : ℕ) : ansariBradleyMean 0 n = 0 := by
  rw [ansariBradleyMean_def, linearRankMean_zero_left]

/-- The exact finite-population null variance $\sigma_{\mathrm{AB}}^2(m, n)$ of the Ansari–Bradley
two-sample statistic. -/
noncomputable def ansariBradleyVar (m n : ℕ) : ℝ :=
  linearRankVar m n (fun r : Fin (m + n) ↦ (ansariBradleyScore (m + n) r : ℝ))

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyVar`. -/
theorem ansariBradleyVar_def (m n : ℕ) :
    ansariBradleyVar m n =
      linearRankVar m n (fun r : Fin (m + n) ↦ (ansariBradleyScore (m + n) r : ℝ)) := rfl

@[simp, grind =] theorem ansariBradleyVar_zero_left (n : ℕ) : ansariBradleyVar 0 n = 0 := by
  rw [ansariBradleyVar_def, linearRankVar_zero_left]

@[simp, grind =] theorem ansariBradleyVar_zero_right (m : ℕ) : ansariBradleyVar m 0 = 0 := by
  rw [ansariBradleyVar_def, linearRankVar_zero_right]

/-- The standardized Ansari–Bradley $Z$-statistic
$W_{m,n}^*(z) = (W_{m,n}(z) - \mu_{\mathrm{AB}}(m, n)) / \sqrt{\sigma_{\mathrm{AB}}^2(m, n)}$. -/
noncomputable def ansariBradleyZStat (m n : ℕ) (z : Fin (m + n) → ℝ) : ℝ :=
  linearRankZStat m n (fun r : Fin (m + n) ↦ (ansariBradleyScore (m + n) r : ℝ)) z

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyZStat`. -/
theorem ansariBradleyZStat_def (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyZStat m n z =
      linearRankZStat m n (fun r : Fin (m + n) ↦ (ansariBradleyScore (m + n) r : ℝ)) z := rfl

/-- Ratio representation of `ProbabilityTheory.ansariBradleyZStat` in terms of
`ansariBradleyStat`, `ansariBradleyMean`, and `ansariBradleyVar`. -/
theorem ansariBradleyZStat_eq_div (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyZStat m n z =
      (ansariBradleyStat m n z - ansariBradleyMean m n) / √(ansariBradleyVar m n) := by
  rw [ansariBradleyZStat_def, linearRankZStat_def, ansariBradleyStat_def, ansariBradleyMean_def,
    ansariBradleyVar_def]

/-- Lower-tail asymptotic normal $p$-value $p_{m,n}^{-}(z) = \Phi(W_{m,n}^*(z))$ of the
Ansari–Bradley test, testing greater dispersion in the first sample. -/
noncomputable def ansariBradleyLeftPValue (m n : ℕ) (z : Fin (m + n) → ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (ansariBradleyZStat m n z)

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyLeftPValue`. -/
theorem ansariBradleyLeftPValue_def (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyLeftPValue m n z = cdf (gaussianReal 0 1) (ansariBradleyZStat m n z) := rfl

/-- Upper-tail asymptotic normal $p$-value $p_{m,n}^{+}(z) = 1 - \Phi(W_{m,n}^*(z))$ of the
Ansari–Bradley test, testing smaller dispersion in the first sample. -/
noncomputable def ansariBradleyRightPValue (m n : ℕ) (z : Fin (m + n) → ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) (ansariBradleyZStat m n z)

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyRightPValue`. -/
theorem ansariBradleyRightPValue_def (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyRightPValue m n z = 1 - cdf (gaussianReal 0 1) (ansariBradleyZStat m n z) := rfl

/-- Two-sided asymptotic normal $p$-value $p_{m,n}^{\pm}(z) = 2(1 - \Phi(|W_{m,n}^*(z)|))$ of the
Ansari–Bradley test. -/
noncomputable def ansariBradleyTwoSidedPValue (m n : ℕ) (z : Fin (m + n) → ℝ) : ℝ :=
  2 * (1 - cdf (gaussianReal 0 1) |ansariBradleyZStat m n z|)

/-- Definitional expansion of `ProbabilityTheory.ansariBradleyTwoSidedPValue`. -/
theorem ansariBradleyTwoSidedPValue_def (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyTwoSidedPValue m n z =
      2 * (1 - cdf (gaussianReal 0 1) |ansariBradleyZStat m n z|) := rfl

/-- Complementarity $p_{m,n}^{-}(z) + p_{m,n}^{+}(z) = 1$ of the one-sided normal $p$-values. -/
theorem ansariBradleyLeftPValue_add_ansariBradleyRightPValue (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyLeftPValue m n z + ansariBradleyRightPValue m n z = 1 := by
  rw [ansariBradleyLeftPValue_def, ansariBradleyRightPValue_def]; ring

/-- Borel measurability of `ProbabilityTheory.ansariBradleyStat m n`. -/
@[fun_prop] theorem measurable_ansariBradleyStat (m n : ℕ) :
    Measurable (ansariBradleyStat m n) :=
  measurable_twoSampleRankStat m n _

/-- Every Ansari–Bradley statistic of an a.e.-measurable vector on a finite measure space belongs
to $L^p$ for all $p \in [0, \infty]$. -/
theorem memLp_ansariBradleyStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (m n : ℕ) {Z : Ω → Fin (m + n) → ℝ} (hZ : AEMeasurable Z P) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ ansariBradleyStat m n (Z ω)) p P :=
  memLp_twoSampleRankStat m n _ hZ p

/-- Integrability of `ProbabilityTheory.ansariBradleyStat` on any finite measure space. -/
theorem integrable_ansariBradleyStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (m n : ℕ) {Z : Ω → Fin (m + n) → ℝ} (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ ansariBradleyStat m n (Z ω)) P :=
  integrable_twoSampleRankStat m n _ hZ

/-- Borel measurability of `ProbabilityTheory.ansariBradleyZStat m n`. -/
@[fun_prop] theorem measurable_ansariBradleyZStat (m n : ℕ) :
    Measurable (ansariBradleyZStat m n) :=
  measurable_linearRankZStat m n _

/-- Borel measurability of `ProbabilityTheory.ansariBradleyLeftPValue m n`. -/
@[fun_prop] theorem measurable_ansariBradleyLeftPValue (m n : ℕ) :
    Measurable (ansariBradleyLeftPValue m n) :=
  (monotone_cdf (gaussianReal 0 1)).measurable.comp (measurable_ansariBradleyZStat m n)

/-- Borel measurability of `ProbabilityTheory.ansariBradleyRightPValue m n`. -/
@[fun_prop] theorem measurable_ansariBradleyRightPValue (m n : ℕ) :
    Measurable (ansariBradleyRightPValue m n) :=
  measurable_const.sub (measurable_ansariBradleyLeftPValue m n)

/-- Borel measurability of `ProbabilityTheory.ansariBradleyTwoSidedPValue m n`. -/
@[fun_prop] theorem measurable_ansariBradleyTwoSidedPValue (m n : ℕ) :
    Measurable (ansariBradleyTwoSidedPValue m n) :=
  measurable_const.mul <| measurable_const.sub <|
    (monotone_cdf (gaussianReal 0 1)).measurable.comp <|
      continuous_abs.measurable.comp (measurable_ansariBradleyZStat m n)

private lemma cdf_gaussianReal_zero_one_neg (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  have hno : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : (gaussianReal 0 1).neg = gaussianReal 0 1 := by
    simpa [Measure.neg] using gaussianReal_map_neg (μ := 0) (v := 1)
  have h := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := gaussianReal 0 1) (x := -x)
    (measure_singleton _)
  rw [hneg, neg_neg] at h
  exact h

private lemma cdf_gaussianReal_zero_one_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h := cdf_gaussianReal_zero_one_neg 0
  rw [neg_zero] at h
  linarith

private lemma cdf_gaussianReal_zero_one_lt_one (x : ℝ) : cdf (gaussianReal 0 1) x < 1 := by
  have hvol : (volume : Measure ℝ) (Set.Ioc x (x + 1)) ≠ 0 := by simp [Real.volume_Ioc]
  have hpos : 0 < gaussianReal 0 1 (Set.Ioc x (x + 1)) :=
    pos_iff_ne_zero.mpr fun h0 ↦ hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
  exact ((Measure.measure_Ioc_pos_iff_cdf_lt (gaussianReal 0 1)).mp hpos).trans_le
    (cdf_le_one (gaussianReal 0 1) (x + 1))

/-- Nonnegativity of `ProbabilityTheory.ansariBradleyLeftPValue`. -/
theorem ansariBradleyLeftPValue_nonneg (m n : ℕ) (z : Fin (m + n) → ℝ) :
    0 ≤ ansariBradleyLeftPValue m n z := cdf_nonneg _ _

/-- Upper bound `ansariBradleyLeftPValue m n z ≤ 1`. -/
theorem ansariBradleyLeftPValue_le_one (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyLeftPValue m n z ≤ 1 := cdf_le_one _ _

/-- Every lower-tail Ansari–Bradley normal $p$-value lies in $[0, 1]$. -/
theorem ansariBradleyLeftPValue_mem_Icc (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyLeftPValue m n z ∈ Set.Icc 0 1 :=
  ⟨ansariBradleyLeftPValue_nonneg m n z, ansariBradleyLeftPValue_le_one m n z⟩

/-- Nonnegativity of `ProbabilityTheory.ansariBradleyRightPValue`. -/
theorem ansariBradleyRightPValue_nonneg (m n : ℕ) (z : Fin (m + n) → ℝ) :
    0 ≤ ansariBradleyRightPValue m n z := sub_nonneg.mpr (cdf_le_one _ _)

/-- Upper bound `ansariBradleyRightPValue m n z ≤ 1`. -/
theorem ansariBradleyRightPValue_le_one (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyRightPValue m n z ≤ 1 := sub_le_self 1 (cdf_nonneg _ _)

/-- Every upper-tail Ansari–Bradley normal $p$-value lies in $[0, 1]$. -/
theorem ansariBradleyRightPValue_mem_Icc (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyRightPValue m n z ∈ Set.Icc 0 1 :=
  ⟨ansariBradleyRightPValue_nonneg m n z, ansariBradleyRightPValue_le_one m n z⟩

/-- Nonnegativity of `ProbabilityTheory.ansariBradleyTwoSidedPValue`. -/
theorem ansariBradleyTwoSidedPValue_nonneg (m n : ℕ) (z : Fin (m + n) → ℝ) :
    0 ≤ ansariBradleyTwoSidedPValue m n z :=
  mul_nonneg zero_le_two (sub_nonneg.mpr (cdf_le_one _ _))

/-- Upper bound `ansariBradleyTwoSidedPValue m n z ≤ 1` via $\Phi(|x|) \ge \Phi(0) = 1 / 2$. -/
theorem ansariBradleyTwoSidedPValue_le_one (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyTwoSidedPValue m n z ≤ 1 := by
  rw [ansariBradleyTwoSidedPValue_def]
  have hge : 1 / 2 ≤ cdf (gaussianReal 0 1) |ansariBradleyZStat m n z| := by
    rw [← cdf_gaussianReal_zero_one_zero]
    exact monotone_cdf (gaussianReal 0 1) (abs_nonneg _)
  linarith

/-- Every two-sided Ansari–Bradley normal $p$-value lies in $[0, 1]$. -/
theorem ansariBradleyTwoSidedPValue_mem_Icc (m n : ℕ) (z : Fin (m + n) → ℝ) :
    ansariBradleyTwoSidedPValue m n z ∈ Set.Icc 0 1 :=
  ⟨ansariBradleyTwoSidedPValue_nonneg m n z, ansariBradleyTwoSidedPValue_le_one m n z⟩

/-- Invariance of `ProbabilityTheory.ansariBradleyStat` under any strictly increasing map
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem ansariBradleyStat_comp_strictMono (m n : ℕ) {g : ℝ → ℝ} (hg : StrictMono g)
    (z : Fin (m + n) → ℝ) : ansariBradleyStat m n (g ∘ z) = ansariBradleyStat m n z :=
  twoSampleRankStat_comp_strictMono m n _ hg z

@[simp] theorem ansariBradleyStat_add_const (m n : ℕ) (z : Fin (m + n) → ℝ) (c : ℝ) :
    ansariBradleyStat m n (fun i ↦ z i + c) = ansariBradleyStat m n z :=
  twoSampleRankStat_add_const m n _ z c

/-- Positive scale invariance of `ProbabilityTheory.ansariBradleyStat` for $c > 0$. -/
theorem ansariBradleyStat_const_mul_of_pos (m n : ℕ) {c : ℝ} (hc : 0 < c)
    (z : Fin (m + n) → ℝ) :
    ansariBradleyStat m n (fun i ↦ c * z i) = ansariBradleyStat m n z :=
  twoSampleRankStat_const_mul_of_pos m n _ hc z

/-- Invariance of `ProbabilityTheory.ansariBradleyZStat` under any strictly increasing map
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem ansariBradleyZStat_comp_strictMono (m n : ℕ) {g : ℝ → ℝ} (hg : StrictMono g)
    (z : Fin (m + n) → ℝ) : ansariBradleyZStat m n (g ∘ z) = ansariBradleyZStat m n z :=
  linearRankZStat_comp_strictMono m n _ hg z

@[simp] theorem ansariBradleyZStat_add_const (m n : ℕ) (z : Fin (m + n) → ℝ) (c : ℝ) :
    ansariBradleyZStat m n (fun i ↦ z i + c) = ansariBradleyZStat m n z :=
  linearRankZStat_add_const m n _ z c

/-- Positive scale invariance of `ProbabilityTheory.ansariBradleyZStat` for $c > 0$. -/
theorem ansariBradleyZStat_const_mul_of_pos (m n : ℕ) {c : ℝ} (hc : 0 < c)
    (z : Fin (m + n) → ℝ) :
    ansariBradleyZStat m n (fun i ↦ c * z i) = ansariBradleyZStat m n z :=
  linearRankZStat_const_mul_of_pos m n _ hc z

/-- Negating an injective tuple reverses all 0-based ranks via `Fin.rev`:
`tupleRank (fun j ↦ -z j) i = (tupleRank z i).rev`. -/
theorem tupleRank_neg_apply_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    (i : Fin N) : tupleRank (fun j ↦ -z j) i = (tupleRank z i).rev := by
  classical
  have hneg_inj : Function.Injective (fun j ↦ -z j) := neg_injective.comp hz
  apply Fin.ext
  rw [val_tupleRank_of_injective hneg_inj i, Fin.val_rev]
  let ltSet : Finset (Fin N) := Finset.univ.filter fun j ↦ z j < z i
  have hpart : (Finset.univ.filter fun j : Fin N ↦ -z j < -z i) =
      (Finset.univ.erase i) \ ltSet := by
    ext j
    simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and, neg_lt_neg_iff,
      Finset.mem_sdiff, Finset.mem_erase, ne_eq, and_true]
    exact ⟨fun hlt ↦ ⟨fun heq ↦ hlt.ne (congrArg z heq.symm), not_lt_of_gt hlt⟩,
      fun ⟨hne, hnotlt⟩ ↦ lt_of_le_of_ne (le_of_not_gt hnotlt) fun heq ↦ hne (hz heq).symm⟩
  have hsub : ltSet ⊆ Finset.univ.erase i := fun j hj ↦ by
    simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨fun heq ↦ hj.ne (congrArg z heq), Finset.mem_univ j⟩
  have hlt : #ltSet = (tupleRank z i : ℕ) := (val_tupleRank_of_injective hz i).symm
  have hneg_eq : #{j : Fin N | -z j < -z i} =
      #(Finset.univ.filter fun j : Fin N ↦ -z j < -z i) := rfl
  rw [hneg_eq, hpart, Finset.card_sdiff_of_subset hsub,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hlt]
  omega

/-- Sign-flip invariance of `ProbabilityTheory.ansariBradleyStat` on injective tuples. -/
theorem ansariBradleyStat_neg_of_injective (m n : ℕ) {z : Fin (m + n) → ℝ}
    (hz : Function.Injective z) :
    ansariBradleyStat m n (fun i ↦ -z i) = ansariBradleyStat m n z := by
  simp only [ansariBradleyStat_eq_sum, tupleRank_neg_apply_of_injective hz, ansariBradleyScore_rev]

/-- Sign-flip invariance of `ProbabilityTheory.ansariBradleyZStat` on injective tuples. -/
theorem ansariBradleyZStat_neg_of_injective (m n : ℕ) {z : Fin (m + n) → ℝ}
    (hz : Function.Injective z) :
    ansariBradleyZStat m n (fun i ↦ -z i) = ansariBradleyZStat m n z := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyZStat_eq_div,
    ansariBradleyStat_neg_of_injective m n hz]

/-- Nonzero scale invariance of `ProbabilityTheory.ansariBradleyStat` ($c \ne 0$) on injective
tuples. -/
theorem ansariBradleyStat_const_mul_of_injective (m n : ℕ) {c : ℝ} (hc : c ≠ 0)
    {z : Fin (m + n) → ℝ} (hz : Function.Injective z) :
    ansariBradleyStat m n (fun i ↦ c * z i) = ansariBradleyStat m n z := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hfun : (fun i ↦ c * z i) = fun i ↦ (-c) * (-z i) := by ext i; ring
    rw [hfun, ansariBradleyStat_const_mul_of_pos m n (neg_pos.mpr hneg),
      ansariBradleyStat_neg_of_injective m n hz]
  · exact ansariBradleyStat_const_mul_of_pos m n hpos z

/-- Nonzero scale invariance of `ProbabilityTheory.ansariBradleyZStat` ($c \ne 0$) on injective
tuples. -/
theorem ansariBradleyZStat_const_mul_of_injective (m n : ℕ) {c : ℝ} (hc : c ≠ 0)
    {z : Fin (m + n) → ℝ} (hz : Function.Injective z) :
    ansariBradleyZStat m n (fun i ↦ c * z i) = ansariBradleyZStat m n z := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyZStat_eq_div,
    ansariBradleyStat_const_mul_of_injective m n hc hz]

end AnsariBradleyStat

/-! ### 3. Closed-form parity formulas and exact finite-population null moments -/

section AnsariBradleyMoments

private lemma sum_sq_sub_mean {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) :
    ∑ r : Fin N, (a r - (∑ s : Fin N, a s) / (N : ℝ)) ^ 2 =
      (∑ r : Fin N, a r ^ 2) - (∑ s : Fin N, a s) ^ 2 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set S : ℝ := ∑ s : Fin N, a s
  have hexp : ∀ r : Fin N, (a r - S / (N : ℝ)) ^ 2 =
      a r ^ 2 - 2 * (S / (N : ℝ)) * a r + (S / (N : ℝ)) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ r : Fin N, a r ^ 2) - 2 * (S / (N : ℝ)) * S + (N : ℝ) * (S / (N : ℝ)) ^ 2 =
    (∑ r : Fin N, a r ^ 2) - S ^ 2 / (N : ℝ)
  field_simp [hN0]; ring

private lemma sum_ansariBradleyScore_congr {M N : ℕ} (h : M = N) :
    (∑ r : Fin M, (ansariBradleyScore M r : ℝ)) = ∑ r : Fin N, (ansariBradleyScore N r : ℝ) := by
  subst h; rfl

private lemma sum_sq_ansariBradleyScore_congr {M N : ℕ} (h : M = N) :
    (∑ r : Fin M, ((ansariBradleyScore M r : ℝ)) ^ 2) =
      ∑ r : Fin N, ((ansariBradleyScore N r : ℝ)) ^ 2 := by
  subst h; rfl

/-- Closed-form Ansari–Bradley null mean for even pooled sample size:
$\mu_{\mathrm{AB}}(m, n) = m(m + n + 2) / 4$. -/
theorem ansariBradleyMean_of_even {m n : ℕ} (h : Even (m + n)) :
    ansariBradleyMean m n = (m : ℝ) * (((m + n : ℕ) : ℝ) + 2) / 4 := by
  obtain ⟨k, hk⟩ := h
  have h2k : m + n = 2 * k := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h2k
    simp
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hN : ((m + n : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast h2k
    rw [ansariBradleyMean_def, linearRankMean_def, sum_ansariBradleyScore_congr h2k,
      sum_ansariBradleyScore_even_real k, hN]
    field_simp [hk0]; ring

/-- Closed-form Ansari–Bradley null variance for even pooled sample size:
$\sigma_{\mathrm{AB}}^2(m, n) = m n (m + n + 2)(m + n - 2) / (48(m + n - 1))$. -/
theorem ansariBradleyVar_of_even {m n : ℕ} (h : Even (m + n)) :
    ansariBradleyVar m n =
      (m : ℝ) * (n : ℝ) * (((m + n : ℕ) : ℝ) + 2) * (((m + n : ℕ) : ℝ) - 2) /
        (48 * (((m + n : ℕ) : ℝ) - 1)) := by
  obtain ⟨k, hk⟩ := h
  have h2k : m + n = 2 * k := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h2k
    simp
  · have hmn_pos : 0 < m + n := by omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have h2k1 : (2 * (k : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith
    have hN : ((m + n : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast h2k
    rw [ansariBradleyVar_def, linearRankVar_def, sum_sq_sub_mean hmn_pos,
      sum_ansariBradleyScore_congr h2k, sum_sq_ansariBradleyScore_congr h2k,
      sum_ansariBradleyScore_even_real k, sum_sq_ansariBradleyScore_even_real k, hN]
    field_simp [hk0, h2k1]; ring

/-- Closed-form rational expansion of `ProbabilityTheory.ansariBradleyZStat` for even pooled
sample size. -/
theorem ansariBradleyZStat_of_even {m n : ℕ} (h : Even (m + n)) (z : Fin (m + n) → ℝ) :
    ansariBradleyZStat m n z =
      (ansariBradleyStat m n z - (m : ℝ) * (((m + n : ℕ) : ℝ) + 2) / 4) /
        √((m : ℝ) * (n : ℝ) * (((m + n : ℕ) : ℝ) + 2) * (((m + n : ℕ) : ℝ) - 2) /
          (48 * (((m + n : ℕ) : ℝ) - 1))) := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyMean_of_even h, ansariBradleyVar_of_even h]

/-- Closed-form Ansari–Bradley null mean for odd pooled sample size:
$\mu_{\mathrm{AB}}(m, n) = m(m + n + 1)^2 / (4(m + n))$. -/
theorem ansariBradleyMean_of_odd {m n : ℕ} (h : Odd (m + n)) :
    ansariBradleyMean m n =
      (m : ℝ) * (((m + n : ℕ) : ℝ) + 1) ^ 2 / (4 * ((m + n : ℕ) : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  have h2k1_pos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hN : ((m + n : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  rw [ansariBradleyMean_def, linearRankMean_def, sum_ansariBradleyScore_congr hk,
    sum_ansariBradleyScore_odd_real k, hN]
  field_simp [h2k1_pos]; ring

/-- Closed-form Ansari–Bradley null variance for odd pooled sample size:
$\sigma_{\mathrm{AB}}^2(m, n) = m n (m + n + 1)(3 + (m + n)^2) / (48(m + n)^2)$. -/
theorem ansariBradleyVar_of_odd {m n : ℕ} (h : Odd (m + n)) :
    ansariBradleyVar m n =
      (m : ℝ) * (n : ℝ) * (((m + n : ℕ) : ℝ) + 1) * (3 + ((m + n : ℕ) : ℝ) ^ 2) /
        (48 * ((m + n : ℕ) : ℝ) ^ 2) := by
  obtain ⟨k, hk⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h0 : m = 0 ∨ n = 0 := by omega
    rcases h0 with rfl | rfl <;> simp
  · have hmn_pos : 0 < m + n := by omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have h2k1_pos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hN : ((m + n : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    rw [ansariBradleyVar_def, linearRankVar_def, sum_sq_sub_mean hmn_pos,
      sum_ansariBradleyScore_congr hk, sum_sq_ansariBradleyScore_congr hk,
      sum_ansariBradleyScore_odd_real k, sum_sq_ansariBradleyScore_odd_real k, hN]
    field_simp [hk0, h2k1_pos]; ring

/-- Closed-form rational expansion of `ProbabilityTheory.ansariBradleyZStat` for odd pooled
sample size. -/
theorem ansariBradleyZStat_of_odd {m n : ℕ} (h : Odd (m + n)) (z : Fin (m + n) → ℝ) :
    ansariBradleyZStat m n z =
      (ansariBradleyStat m n z -
          (m : ℝ) * (((m + n : ℕ) : ℝ) + 1) ^ 2 / (4 * ((m + n : ℕ) : ℝ))) /
        √((m : ℝ) * (n : ℝ) * (((m + n : ℕ) : ℝ) + 1) * (3 + ((m + n : ℕ) : ℝ) ^ 2) /
          (48 * ((m + n : ℕ) : ℝ) ^ 2)) := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyMean_of_odd h, ansariBradleyVar_of_odd h]

/-- Nonnegativity of `ProbabilityTheory.ansariBradleyVar` for all sample sizes $m, n \in
\mathbb{N}$. -/
theorem ansariBradleyVar_nonneg (m n : ℕ) : 0 ≤ ansariBradleyVar m n :=
  linearRankVar_nonneg m n _

@[simp, grind =] theorem ansariBradleyVar_one_one : ansariBradleyVar 1 1 = 0 := by
  rw [ansariBradleyVar_of_even (by decide)]; norm_num

@[simp, grind =] theorem ansariBradleyZStat_one_one (z : Fin (1 + 1) → ℝ) :
    ansariBradleyZStat 1 1 z = 0 := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyVar_one_one, Real.sqrt_zero, div_zero]

/-- Exact positivity criterion for the Ansari–Bradley null variance:
$\sigma_{\mathrm{AB}}^2(m, n) > 0 \iff m > 0 \land n > 0 \land m + n \ge 3$ (excluding the
constant-score $N = 2$ boundary $m = n = 1$). -/
theorem ansariBradleyVar_pos_iff {m n : ℕ} :
    0 < ansariBradleyVar m n ↔ 0 < m ∧ 0 < n ∧ 3 ≤ m + n := by
  constructor
  · intro hpos
    have hm : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | hm; exacts [by simp at hpos, hm]
    have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | hn; exacts [by simp at hpos, hn]
    refine ⟨hm, hn, ?_⟩
    by_contra! hlt
    obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 1 := by omega
    simp at hpos
  · rintro ⟨hm, hn, h3⟩
    rcases Nat.even_or_odd (m + n) with heven | hodd
    · rw [ansariBradleyVar_of_even heven]
      have h4 : 4 ≤ m + n := by obtain ⟨k, hk⟩ := heven; omega
      have hN4 : (4 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast h4
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_pos (mul_pos (mul_pos (mul_pos hmR hnR) (by linarith)) (by linarith)) (by linarith)
    · rw [ansariBradleyVar_of_odd hodd]
      have hN3 : (3 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast h3
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity

/-- Pushforward law of `ansariBradleyStat m n ∘ Z` when `tupleRank ∘ Z` follows
`Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem hasLaw_ansariBradleyStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m n : ℕ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    HasLaw (fun ω ↦ ansariBradleyStat m n (Z ω))
      ((Equiv.Perm.uniformMeasure (Fin (m + n))).map fun σ : Equiv.Perm (Fin (m + n)) ↦
        ∑ i : Fin m, (ansariBradleyScore (m + n) (σ (Fin.castAdd n i)) : ℝ)) P :=
  hasLaw_twoSampleRankStat_of_hasLaw_uniformMeasure m n _ hZ

/-- Pushforward law of `ansariBradleyZStat m n ∘ Z` when `tupleRank ∘ Z` follows
`Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem hasLaw_ansariBradleyZStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m n : ℕ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    HasLaw (fun ω ↦ ansariBradleyZStat m n (Z ω))
      ((Equiv.Perm.uniformMeasure (Fin (m + n))).map fun σ : Equiv.Perm (Fin (m + n)) ↦
        ((∑ i : Fin m, (ansariBradleyScore (m + n) (σ (Fin.castAdd n i)) : ℝ)) -
          ansariBradleyMean m n) / √(ansariBradleyVar m n)) P :=
  hasLaw_linearRankZStat_of_hasLaw_uniformMeasure m n _ hZ

/-- Exact null expectation $\mathbb{E}[W_{m,n}(Z)] = \mu_{\mathrm{AB}}(m, n)$ ($0 < m + n$)
whenever `tupleRank ∘ Z` follows `Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem integral_ansariBradleyStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : 0 < m + n) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    (∫ ω, ansariBradleyStat m n (Z ω) ∂P) = ansariBradleyMean m n :=
  integral_twoSampleRankStat_of_hasLaw_uniformMeasure hmn _ hZ

/-- Exact null expectation $\mathbb{E}[W_{m,n}(X)] = \mu_{\mathrm{AB}}(m, n)$ ($0 < m + n$) for
mutually independent coordinates with a common atomless real law $\mu$. -/
theorem integral_ansariBradleyStat_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [NullSingletonClass μ] {m n : ℕ} (hmn : 0 < m + n)
    {X : Fin (m + n) → Ω → ℝ} (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) μ P) :
    (∫ ω, ansariBradleyStat m n (fun i ↦ X i ω) ∂P) = ansariBradleyMean m n :=
  integral_twoSampleRankStat_of_iIndepFun_noAtoms hmn _ h_indep h_law

/-- Exact null variance $\mathrm{Var}(W_{m,n}(Z)) = \sigma_{\mathrm{AB}}^2(m, n)$ ($1 < m + n$)
whenever `tupleRank ∘ Z` follows `Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem variance_ansariBradleyStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : 1 < m + n) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    variance (fun ω ↦ ansariBradleyStat m n (Z ω)) P = ansariBradleyVar m n :=
  variance_twoSampleRankStat_of_hasLaw_uniformMeasure hmn _ hZ

/-- Exact null variance $\mathrm{Var}(W_{m,n}(X)) = \sigma_{\mathrm{AB}}^2(m, n)$ ($1 < m + n$) for
mutually independent coordinates with a common atomless real law $\mu$. -/
theorem variance_ansariBradleyStat_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [NullSingletonClass μ] {m n : ℕ} (hmn : 1 < m + n)
    {X : Fin (m + n) → Ω → ℝ} (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) μ P) :
    variance (fun ω ↦ ansariBradleyStat m n (fun i ↦ X i ω)) P = ansariBradleyVar m n :=
  variance_twoSampleRankStat_of_iIndepFun_noAtoms hmn _ h_indep h_law

/-- Under a uniform rank law ($0 < m + n$), `ansariBradleyZStat m n` has expectation $0$. -/
theorem integral_ansariBradleyZStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : 0 < m + n) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    (∫ ω, ansariBradleyZStat m n (Z ω) ∂P) = 0 :=
  integral_linearRankZStat_of_hasLaw_uniformMeasure hmn _ hZ

/-- For mutually independent coordinates with a common atomless real law $\mu$ ($0 < m + n$),
`ansariBradleyZStat m n` has expectation $0$. -/
theorem integral_ansariBradleyZStat_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [NullSingletonClass μ] {m n : ℕ} (hmn : 0 < m + n)
    {X : Fin (m + n) → Ω → ℝ} (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) μ P) :
    (∫ ω, ansariBradleyZStat m n (fun i ↦ X i ω) ∂P) = 0 :=
  integral_ansariBradleyZStat_of_hasLaw_uniformMeasure hmn
    (hasLaw_tupleRank_of_iIndepFun_noAtoms h_indep h_law)

/-- Under a uniform rank law with $m > 0$, $n > 0$, and $m + n \ge 3$, `ansariBradleyZStat m n` has
exact unit variance $1$. -/
theorem variance_ansariBradleyZStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 3 ≤ m + n)
    {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    variance (fun ω ↦ ansariBradleyZStat m n (Z ω)) P = 1 :=
  variance_linearRankZStat_of_hasLaw_uniformMeasure _
    (ansariBradleyVar_pos_iff.mpr ⟨hm, hn, hmn⟩) hZ

/-- For mutually independent coordinates with a common atomless real law $\mu$ ($m > 0$, $n > 0$,
$m + n \ge 3$), `ansariBradleyZStat m n` has exact unit variance $1$. -/
theorem variance_ansariBradleyZStat_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [NullSingletonClass μ] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 3 ≤ m + n) {X : Fin (m + n) → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) μ P) :
    variance (fun ω ↦ ansariBradleyZStat m n (fun i ↦ X i ω)) P = 1 :=
  variance_ansariBradleyZStat_of_hasLaw_uniformMeasure hm hn hmn
    (hasLaw_tupleRank_of_iIndepFun_noAtoms h_indep h_law)

end AnsariBradleyMoments

/-! ### 4. Finite-sample witnesses at $m = n = 2$ and fixed-$n$ $\sqrt{3}$ sharpness -/

section AnsariBradleyWitnesses

/-- Four-observation Ansari–Bradley score profile $(R_4(0), R_4(1), R_4(2), R_4(3)) =
(1, 2, 2, 1)$. -/
theorem ansariBradleyScore_four : ansariBradleyScore 4 = ![1, 2, 2, 1] := by
  ext i; fin_cases i <;> rfl

/-- Exact Ansari–Bradley null mean $\mu_{\mathrm{AB}}(2, 2) = 3$. -/
theorem ansariBradleyMean_two_two : ansariBradleyMean 2 2 = 3 := by
  rw [ansariBradleyMean_of_even (by decide)]; norm_num

/-- Exact Ansari–Bradley null variance $\sigma_{\mathrm{AB}}^2(2, 2) = 1 / 3$. -/
theorem ansariBradleyVar_two_two : ansariBradleyVar 2 2 = 1 / 3 := by
  rw [ansariBradleyVar_of_even (by decide)]; norm_num

private lemma strictMono_iota_four : StrictMono (![0, 1, 2, 3] : Fin 4 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num

private lemma tupleRank_iota_four : tupleRank (![0, 1, 2, 3] : Fin 4 → ℝ) = 1 :=
  tupleRank_eq_one_iff_monotone.mpr strictMono_iota_four.monotone

/-- Exact Ansari–Bradley statistic $W_{2,2}(0, 3, 1, 2) = 2$ on the outer-dispersed
configuration. -/
theorem ansariBradleyStat_two_two_outer : ansariBradleyStat 2 2 ![0, 3, 1, 2] = 2 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
  have hσ : σ 0 = 0 ∧ σ 1 = 3 ∧ σ 2 = 1 ∧ σ 3 = 2 := by decide
  have hcomp : (![0, 3, 1, 2] : Fin 4 → ℝ) = (![0, 1, 2, 3] : Fin 4 → ℝ) ∘ σ := by
    ext i; fin_cases i <;> simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2]
  have hrank : tupleRank (![0, 3, 1, 2] : Fin 4 → ℝ) = σ := by
    rw [hcomp, tupleRank_comp_perm_of_injective strictMono_iota_four.injective σ,
      tupleRank_iota_four, one_mul]
  rw [ansariBradleyStat_eq_sum, Fin.sum_univ_two, hrank]
  change (ansariBradleyScore 4 (σ 0) : ℝ) + (ansariBradleyScore 4 (σ 1) : ℝ) = 2
  rw [hσ.1, hσ.2.1]; norm_num [ansariBradleyScore_def]

/-- Exact standardized Ansari–Bradley $Z$-statistic $W_{2,2}^*(0, 3, 1, 2) = -\sqrt{3}$ on the
outer-dispersed configuration. -/
theorem ansariBradleyZStat_two_two_outer : ansariBradleyZStat 2 2 ![0, 3, 1, 2] = -√3 := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyStat_two_two_outer, ansariBradleyMean_two_two,
    ansariBradleyVar_two_two, Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num

/-- Exact Ansari–Bradley statistic $W_{2,2}(1, 2, 0, 3) = 4$ on the inner-concentrated
configuration. -/
theorem ansariBradleyStat_two_two_inner : ansariBradleyStat 2 2 ![1, 2, 0, 3] = 4 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 3 := by decide
  have hcomp : (![1, 2, 0, 3] : Fin 4 → ℝ) = (![0, 1, 2, 3] : Fin 4 → ℝ) ∘ σ := by
    ext i; fin_cases i <;> simp [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2]
  have hrank : tupleRank (![1, 2, 0, 3] : Fin 4 → ℝ) = σ := by
    rw [hcomp, tupleRank_comp_perm_of_injective strictMono_iota_four.injective σ,
      tupleRank_iota_four, one_mul]
  rw [ansariBradleyStat_eq_sum, Fin.sum_univ_two, hrank]
  change (ansariBradleyScore 4 (σ 0) : ℝ) + (ansariBradleyScore 4 (σ 1) : ℝ) = 4
  rw [hσ.1, hσ.2.1]; norm_num [ansariBradleyScore_def]

/-- Exact standardized Ansari–Bradley $Z$-statistic $W_{2,2}^*(1, 2, 0, 3) = \sqrt{3}$ on the
inner-concentrated configuration. -/
theorem ansariBradleyZStat_two_two_inner : ansariBradleyZStat 2 2 ![1, 2, 0, 3] = √3 := by
  rw [ansariBradleyZStat_eq_div, ansariBradleyStat_two_two_inner, ansariBradleyMean_two_two,
    ansariBradleyVar_two_two, Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num

/-- Uniform boundedness sharpness for $n = 1$: for every $k \ge 1$ and pooled observation vector
$z \in \mathbb{R}^{(2k - 1) + 1}$, $|W_{2k - 1, 1}^*(z)| < \sqrt{3}$. -/
theorem abs_ansariBradleyZStat_odd_one_lt_sqrt_three {k : ℕ} (hk : 1 ≤ k)
    (z : Fin ((2 * k - 1) + 1) → ℝ) : |ansariBradleyZStat (2 * k - 1) 1 z| < √3 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · let m : ℕ := 2 * k - 1
    have hm1 : m + 1 = 2 * k := by omega
    have heven : Even (m + 1) := ⟨k, by omega⟩
    have hmR : (m : ℝ) = 2 * (k : ℝ) - 1 := by
      have hsub : 1 ≤ 2 * k := by omega
      dsimp [m]
      rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hNR : (((m + 1 : ℕ) : ℝ)) = 2 * (k : ℝ) := by exact_mod_cast hm1
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hpart := twoSampleRankStat_add_secondSample m 1
      (fun r ↦ (ansariBradleyScore (m + 1) r : ℝ)) z
    rw [← ansariBradleyStat_def, Fin.sum_univ_one, sum_ansariBradleyScore_congr hm1,
      sum_ansariBradleyScore_even_real k] at hpart
    set r₀ : Fin (m + 1) := tupleRank z (Fin.natAdd m 0)
    set r₁ : Fin (2 * k) := finCongr hm1 r₀
    have hr_eq : ansariBradleyScore (m + 1) r₀ = ansariBradleyScore (2 * k) r₁ := by
      rw [ansariBradleyScore_def, ansariBradleyScore_def]; simp [r₁, hm1]
    have hs_ge : (1 : ℝ) ≤ (ansariBradleyScore (m + 1) r₀ : ℝ) := by
      exact_mod_cast one_le_ansariBradleyScore r₀
    have hs_le : (ansariBradleyScore (m + 1) r₀ : ℝ) ≤ (k : ℝ) := by
      rw [hr_eq]; exact_mod_cast ansariBradleyScore_even_le r₁
    have hmean : ansariBradleyMean m 1 = (k : ℝ) * ((k : ℝ) + 1) - ((k : ℝ) + 1) / 2 := by
      rw [ansariBradleyMean_of_even heven, hmR, hNR]; ring
    have hvar : ansariBradleyVar m 1 = ((k : ℝ) ^ 2 - 1) / 12 := by
      have h2k1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      rw [ansariBradleyVar_of_even heven, hmR, hNR, Nat.cast_one]
      field_simp [h2k1]; ring
    have hv_pos : 0 < ((k : ℝ) ^ 2 - 1) / 12 := by nlinarith
    have hnum : |ansariBradleyStat m 1 z - ansariBradleyMean m 1| ≤ ((k : ℝ) - 1) / 2 := by
      have hdiff : ansariBradleyStat m 1 z - ansariBradleyMean m 1 =
          ((k : ℝ) + 1) / 2 - (ansariBradleyScore (m + 1) r₀ : ℝ) := by linarith
      rw [hdiff, abs_le]; constructor <;> linarith
    rw [ansariBradleyZStat_eq_div, hvar, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_lt_iff₀ (Real.sqrt_pos.mpr hv_pos), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    refine lt_of_le_of_lt hnum ?_
    rw [Real.lt_sqrt (by linarith)]; nlinarith

/-- For every $k \ge 1$, threshold $t \ge \sqrt{3}$, measure $P$ on $\Omega$, and random vector
$Z : \Omega \to \mathrm{Fin}\,((2k - 1) + 1) \to \mathbb{R}$, the event
$\{|W_{2k - 1, 1}^*(Z)| > t\}$ is empty and hence has $P$-measure $0$. -/
theorem measure_abs_ansariBradleyZStat_odd_one_gt_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : √3 ≤ t)
    (Z : Ω → Fin ((2 * k - 1) + 1) → ℝ) :
    P {ω | t < |ansariBradleyZStat (2 * k - 1) 1 (Z ω)|} = 0 := by
  have hemp : {ω | t < |ansariBradleyZStat (2 * k - 1) 1 (Z ω)|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦
      (ht.trans_lt hω).not_gt (abs_ansariBradleyZStat_odd_one_lt_sqrt_three hk (Z ω))
  rw [hemp, measure_empty]

/-- Fixed-$n$ non-Gaussianity sharpness: for $n = 1$, no sequence of random vectors
$Z_k : \Omega_k \to \mathrm{Fin}\,((2k - 1) + 1) \to \mathbb{R}$ can make
`ansariBradleyZStat (2 * k - 1) 1 ∘ Z_k` converge in distribution to $\mathcal{N}(0, 1)$ as
$k \to \infty$, despite $(2k - 1) + 1 \to \infty$. -/
theorem not_tendstoInDistribution_ansariBradleyZStat_odd_one {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (Z : ∀ k, Ω k → Fin ((2 * k - 1) + 1) → ℝ) :
    ¬ TendstoInDistribution (fun k ω ↦ ansariBradleyZStat (2 * k - 1) 1 (Z k ω))
        atTop id P (gaussianReal 0 1) := by
  intro hconv
  have hno : NullSingletonClass ((gaussianReal 0 1).map id) := by
    rw [Measure.map_id]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_lim := hconv.tendsto_cdf √3
  rw [Measure.map_id] at hcdf_lim
  have hev : (fun k ↦ cdf ((P k).map
      (fun ω ↦ ansariBradleyZStat (2 * k - 1) 1 (Z k ω))) √3) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hX : AEMeasurable (fun ω ↦ ansariBradleyZStat (2 * k - 1) 1 (Z k ω)) (P k) :=
      hconv.forall_aemeasurable k
    rw [Measure.cdf_map (P k) _ hX √3]
    have huniv : (fun ω ↦ ansariBradleyZStat (2 * k - 1) 1 (Z k ω)) ⁻¹' Set.Iic √3 = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦
        (le_abs_self _).trans (abs_ansariBradleyZStat_odd_one_lt_sqrt_three hk (Z k ω)).le
    rw [huniv, probReal_univ]
  have heq : cdf (gaussianReal 0 1) √3 = 1 :=
    tendsto_nhds_unique (hcdf_lim.congr' hev) tendsto_const_nhds
  exact (cdf_gaussianReal_zero_one_lt_one √3).ne heq

end AnsariBradleyWitnesses

end ProbabilityTheory
