module

public import PaperLib.Combinatorics.Discrepancy.OnlineVectorBalancing
public import PaperLib.Combinatorics.Discrepancy.SparseBinary

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Altschuler--Tikhomirov Sparse Online Balancing Conjecture and Regime Dichotomy

This module defines the paper-independent open conjecture
`PaperLib.Discrepancy.SparseOnlineBalancingConjecture` and proves elementary iterated-logarithm
bounds together with the conditional regime dichotomy.

## Main definitions

* `PaperLib.Discrepancy.SparseOnlineBalancingConjecture`: open conjecture asserting
  $\mathrm{ondisc}(\mu_d, n) = \Theta(\max(\sqrt{d}, \log\log n))$ uniformly for $2 \le d \le n / 2$
  and sufficiently large $n$.
* `PaperLib.Discrepancy.sparseOnlineBalancingConjecture_def`,
  `PaperLib.Discrepancy.sparseOnlineBalancingConjecture_iff`: definitional and `@[grind =]`
  unfolding lemmas for `PaperLib.Discrepancy.SparseOnlineBalancingConjecture`.

## Main results

* `PaperLib.Discrepancy.one_lt_log_log_of_sixteen_le`,
  `PaperLib.Discrepancy.four_le_sq_div_log_of_one_lt`,
  `PaperLib.Discrepancy.four_le_ultraSparseThreshold_of_sixteen_le`: elementary iterated-logarithm
  bounds showing $\log\log n > 1$ and $4 \le (\log\log n)^2 / \log\log\log n$ for all $n \ge 16$.
* `PaperLib.Discrepancy.SparseOnlineBalancingConjecture.exists_ultraSparse_bounds`,
  `PaperLib.Discrepancy.SparseOnlineBalancingConjecture.exists_moderatelySparse_bounds`,
  `PaperLib.Discrepancy.SparseOnlineBalancingConjecture.tendsto_div_sqrt_atTop`: conditional regime
  dichotomy and fixed-sparsity divergence consequences of the conjecture.

## References

* Altschuler, D. J. and Tikhomirov, K. (2025), *A threshold for online balancing of sparse i.i.d.
  vectors*, Conjecture 1.
* Bansal, N., Jiang, H., Singla, S., and Sinha, M. (2020), *Online vector balancing and geometric
  discrepancy*, Proceedings of the 52nd Annual ACM SIGACT Symposium on Theory of Computing
  (STOC 2020), pp. 1139--1152, DOI: `10.1145/3357713.3384280`.
* Bansal, N., Jiang, H., Meka, R., Singla, S., and Sinha, M. (2021), *Online discrepancy
  minimization for stochastic arrivals*, Proceedings of the 2021 ACM--SIAM Symposium on Discrete
  Algorithms (SODA 2021), pp. 2842--2861, DOI: `10.1137/1.9781611976465.169`.
* Spencer, J. (1985), *Six standard deviations suffice*, Transactions of the American Mathematical
  Society, Vol. 289, No. 2, pp. 679--706, DOI: `10.1090/s0002-9947-1985-0784009-0`.
* Matoušek, J. (1999), *Geometric Discrepancy*, Springer, Algorithms and Combinatorics,
  DOI: `10.1007/978-3-642-03942-3`.
* Chazelle, B. (2000), *The Discrepancy Method*, Cambridge University Press,
  DOI: `10.1017/cbo9780511626371`.
-/

public section

open Filter

namespace PaperLib.Discrepancy

section ElementaryLogBounds

/-- For every natural number $n \ge 16$, we have $1 < \log\log n$. -/
theorem one_lt_log_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    1 < Real.log (Real.log (n : ℝ)) := by
  have hlog16 : Real.exp 1 < Real.log (16 : ℝ) := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hnR : Real.exp 1 < Real.log (n : ℝ) :=
    hlog16.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hnR)).mpr hnR

/-- For every real $x > 1$, we have $4 \le x^2 / \log x$. -/
theorem four_le_sq_div_log_of_one_lt {x : ℝ} (hx : 1 < x) :
    4 ≤ x ^ 2 / Real.log x := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  rw [le_div_iff₀ hlog_pos]
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hlog_half : Real.log (x ^ 2 / 2) ≤ x ^ 2 / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hx_pos) two_pos)
  have hlog_div : Real.log (x ^ 2 / 2) = 2 * Real.log x - Real.log 2 := by
    rw [Real.log_div (sq_pos_of_pos hx_pos).ne' two_ne_zero, Real.log_pow]
    push_cast; ring
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- For every natural number $n \ge 16$, the ultra-sparse threshold
$(\log\log n)^2 / \log\log\log n$ is at least $4$, so $d \in \{2, 3, 4\}$ always lie inside the
ultra-sparse regime. -/
theorem four_le_ultraSparseThreshold_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    4 ≤ (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (Real.log (Real.log (n : ℝ))) :=
  four_le_sq_div_log_of_one_lt (one_lt_log_log_of_sixteen_le hn)

end ElementaryLogBounds

section ConjectureDef

/-- **Altschuler--Tikhomirov Sparse Online Balancing Conjecture**
(Dylan J. Altschuler and Konstantin Tikhomirov, *A threshold for online balancing of sparse i.i.d.
vectors*, 2025, Conjecture 1): there exist universal constants $0 < c \le C$ and a threshold
$N_0 \in \mathbb{N}$ such that for every $n \ge N_0$ and every sparsity $2 \le d \le n / 2$, the
optimal expected online discrepancy $\mathrm{ondisc}(\mu_d, n)$ satisfies
$$c \max(\sqrt{d}, \log\log n) \le \mathrm{ondisc}(\mu_d, n) \le C \max(\sqrt{d}, \log\log n).$$ -/
def SparseOnlineBalancingConjecture : Prop :=
  ∃ c > (0 : ℝ), ∃ C ≥ c, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ d : ℕ, 2 ≤ d → d ≤ n / 2 →
    c * max (Real.sqrt d) (Real.log (Real.log n)) ≤
      optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ∧
    optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ≤
      C * max (Real.sqrt d) (Real.log (Real.log n))

lemma sparseOnlineBalancingConjecture_def :
    SparseOnlineBalancingConjecture =
      (∃ c > (0 : ℝ), ∃ C ≥ c, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ d : ℕ, 2 ≤ d → d ≤ n / 2 →
        c * max (Real.sqrt d) (Real.log (Real.log n)) ≤
          optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ∧
        optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ≤
          C * max (Real.sqrt d) (Real.log (Real.log n))) := by
  rfl

@[grind =]
lemma sparseOnlineBalancingConjecture_iff :
    SparseOnlineBalancingConjecture ↔
      ∃ c > (0 : ℝ), ∃ C ≥ c, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ d : ℕ, 2 ≤ d → d ≤ n / 2 →
        c * max (Real.sqrt d) (Real.log (Real.log n)) ≤
          optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ∧
        optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ≤
          C * max (Real.sqrt d) (Real.log (Real.log n)) := by
  exact Iff.rfl

end ConjectureDef

section ConditionalRegimes

/-- Under `PaperLib.Discrepancy.SparseOnlineBalancingConjecture`, in the ultra-sparse regime
$2 \le d \le \min(n / 2, (\log\log n)^2)$ for $n \ge \max(N_0, 16)$, the optimal expected online
discrepancy satisfies $c \log\log n \le \mathrm{ondisc}(\mu_d, n) \le C \log\log n$. -/
theorem SparseOnlineBalancingConjecture.exists_ultraSparse_bounds
    (h : SparseOnlineBalancingConjecture) :
    ∃ c > (0 : ℝ), ∃ C ≥ c, ∃ N₀ : ℕ, ∀ n ≥ max N₀ 16, ∀ d : ℕ,
      2 ≤ d → d ≤ n / 2 → (d : ℝ) ≤ (Real.log (Real.log n)) ^ 2 →
        c * Real.log (Real.log n) ≤
          optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ∧
        optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ≤
          C * Real.log (Real.log n) := by
  rcases sparseOnlineBalancingConjecture_iff.mp h with ⟨c, hc, C, hC, N₀, hbound⟩
  refine ⟨c, hc, C, hC, N₀, fun n hn d hd2 hdn hd_us ↦ ?_⟩
  have h16 : 16 ≤ n := (le_max_right N₀ 16).trans hn
  have hn0 : N₀ ≤ n := (le_max_left N₀ 16).trans hn
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (zero_lt_one.trans (one_lt_log_log_of_sixteen_le h16)).le
  have hsqrt_le : Real.sqrt d ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.sqrt_le_iff).mpr ⟨hloglog, hd_us⟩
  have hmax : max (Real.sqrt d) (Real.log (Real.log (n : ℝ))) = Real.log (Real.log (n : ℝ)) :=
    max_eq_right hsqrt_le
  simpa only [hmax] using hbound n hn0 d hd2 hdn

/-- Under `PaperLib.Discrepancy.SparseOnlineBalancingConjecture`, in the moderately sparse regime
$\max(2, (\log\log n)^2) \le d \le n / 2$ for $n \ge \max(N_0, 16)$, the optimal expected online
discrepancy matches the offline Beck--Fiala scale $c \sqrt{d} \le \mathrm{ondisc}(\mu_d, n) \le
C \sqrt{d}$. -/
theorem SparseOnlineBalancingConjecture.exists_moderatelySparse_bounds
    (h : SparseOnlineBalancingConjecture) :
    ∃ c > (0 : ℝ), ∃ C ≥ c, ∃ N₀ : ℕ, ∀ n ≥ max N₀ 16, ∀ d : ℕ,
      2 ≤ d → d ≤ n / 2 → (Real.log (Real.log n)) ^ 2 ≤ (d : ℝ) →
        c * Real.sqrt d ≤
          optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ∧
        optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n ≤
          C * Real.sqrt d := by
  rcases sparseOnlineBalancingConjecture_iff.mp h with ⟨c, hc, C, hC, N₀, hbound⟩
  refine ⟨c, hc, C, hC, N₀, fun n hn d hd2 hdn hms_d ↦ ?_⟩
  have h16 : 16 ≤ n := (le_max_right N₀ 16).trans hn
  have hn0 : N₀ ≤ n := (le_max_left N₀ 16).trans hn
  have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    (zero_lt_one.trans (one_lt_log_log_of_sixteen_le h16)).le
  have hle_sqrt : Real.log (Real.log (n : ℝ)) ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq hloglog]
    exact Real.sqrt_le_sqrt hms_d
  have hmax : max (Real.sqrt d) (Real.log (Real.log (n : ℝ))) = Real.sqrt d :=
    max_eq_left hle_sqrt
  simpa only [hmax] using hbound n hn0 d hd2 hdn

/-- Under `PaperLib.Discrepancy.SparseOnlineBalancingConjecture`, for any fixed sparsity $d \ge 2$,
the ratio $\mathrm{ondisc}(\mu_d, n) / \sqrt{d}$ diverges to $+\infty$ as $n \to \infty$. -/
theorem SparseOnlineBalancingConjecture.tendsto_div_sqrt_atTop
    (h : SparseOnlineBalancingConjecture) {d : ℕ} (hd : 2 ≤ d) :
    Tendsto
      (fun n : ℕ ↦
        optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n / Real.sqrt d)
      atTop atTop := by
  rcases sparseOnlineBalancingConjecture_iff.mp h with ⟨c, hc, _, _, N₀, hbound⟩
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hc_div_pos : 0 < c / Real.sqrt d := div_pos hc hsqrt_pos
  have hloglog_nat : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrhs : Tendsto (fun n : ℕ ↦ (c / Real.sqrt d) * Real.log (Real.log (n : ℝ)))
      atTop atTop :=
    hloglog_nat.const_mul_atTop hc_div_pos
  refine tendsto_atTop_mono' atTop ?_ hrhs
  filter_upwards [eventually_ge_atTop (max N₀ (2 * d))] with n hn
  have hn0 : N₀ ≤ n := (le_max_left N₀ (2 * d)).trans hn
  have hdn : d ≤ n / 2 := by
    have h2d : 2 * d ≤ n := (le_max_right N₀ (2 * d)).trans hn
    omega
  have hlow := (hbound n hn0 d hd hdn).1
  have hlog_le : c * Real.log (Real.log (n : ℝ)) ≤
      optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans hlow
  calc (c / Real.sqrt d) * Real.log (Real.log (n : ℝ))
      = (c * Real.log (Real.log (n : ℝ))) / Real.sqrt d := by ring
    _ ≤ optimalExpectedOnlineDiscrepancy (uniformSparseBinaryMeasure n d) n / Real.sqrt d :=
      div_le_div_of_nonneg_right hlog_le hsqrt_pos.le

end ConditionalRegimes

end PaperLib.Discrepancy
