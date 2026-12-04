module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Rogers--Fine Identity and Triangular-Exponent Specialization

This module proves the general Rogers--Fine transformation identity for basic hypergeometric
series over any complete normed field `𝕜`, together with its triangular-exponent specialization,
under standard Lean axioms:

1. **Absolute and ordinary summability**: for $\lVert q \rVert < 1$, $\lVert t \rVert < 1$, and
   $b q^k \ne 1$ for all $k \in \mathbb{N}$, both sides of the Rogers--Fine identity converge
   absolutely.
2. **One-step contiguous recurrence**: writing
   $F(a, b, t, q) = \sum_{n=0}^\infty \frac{(a; q)_n}{(b; q)_n} t^n$,
   $$(1 - t) F(a, b, t, q) = (1 - a t) + \frac{(1 - a)(b - a t q) t}{1 - b}
     F(a q, b q, t q, q),$$
   without dividing by $b$.
3. **General Rogers--Fine identity**: iterating the recurrence and bounding the shifted series
   uniformly in the shift order yields both the denominator-free product form (valid for all $b$,
   including $b = 0$) and the classical textbook form (for $b \ne 0$).
4. **Triangular-exponent specialization**: specializing $(a, b, t, q) \mapsto
   (x q, x q^2, x q, q^2)$ yields
   $$\sum_{n=0}^\infty x^n q^{n(n+1)/2} =
     \sum_{n=0}^\infty \frac{(x q; q^2)_n}{(x q^2; q^2)_n} (x q)^n$$
   whenever $\lVert q \rVert < 1$ and $\lVert x q \rVert < 1$, together with a concrete
   non-vanishing witness on $\mathbb{C}$.

## Main declarations

* `QCalculus.summable_norm_rogersFine_lhs`, `QCalculus.summable_rogersFine_lhs`: absolute and
  ordinary summability of the left-hand Rogers--Fine series.
* `QCalculus.summable_norm_rogersFine_rhs`, `QCalculus.summable_rogersFine_rhs`: absolute and
  ordinary summability of the right-hand Rogers--Fine series.
* `QCalculus.rogersFine_recurrence`: the one-step contiguous recurrence for the Rogers--Fine
  series.
* `QCalculus.tsum_rogersFine_mul_prod`: the denominator-free Rogers--Fine identity valid for all
  $b$ with $b q^k \ne 1$.
* `QCalculus.tsum_rogersFine`: the classical Rogers--Fine identity for $b \ne 0$.
* `QCalculus.summable_norm_triangular_pow`, `QCalculus.summable_triangular_pow`: absolute and
  ordinary summability of $\sum_{n=0}^\infty x^n q^{n(n+1)/2}$.
* `QCalculus.tsum_rogersFine_triangular`: the triangular-exponent specialization of the
  Rogers--Fine identity.
* `QCalculus.tsum_rogersFine_triangular_witness`: non-vacuity and non-vanishing witness on
  $\mathbb{C}$ at $q = 1 / 2$, $x = -1$.
-/

public section

namespace QCalculus

section Normed

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Exponential upper bound on the finite $q$-Pochhammer symbol for $\lVert q \rVert < 1$. -/
private lemma norm_qPochhammer_le_exp (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammer a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  calc
    ∏ k ∈ Finset.range n, ‖1 - a * q ^ k‖
      ≤ ∏ k ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc
          ‖1 - a * q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖a * q ^ k‖ := norm_sub_le _ _
          _ = ‖a‖ * ‖q‖ ^ k + 1 := by simp [norm_mul, norm_pow, add_comm]
          _ ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := Real.add_one_le_exp _
    _ = Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
        rw [geom_sum_eq (ne_of_lt hq), ← neg_div_neg_eq, neg_sub, neg_sub]
        have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
        rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
        exact sub_le_self 1 (pow_nonneg (norm_nonneg q) n)

/-- A positive sequence converging to a positive limit is bounded away from zero uniformly. -/
private lemma exists_pos_le_of_tendsto_pos {f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) (hpos : ∀ n : ℕ, 0 < f n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ f n := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hf.eventually (Ioi_mem_nhds (half_lt_self hL)))
  let S : Finset ℝ := insert (L / 2) ((Finset.range M).image f)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, fun n ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact half_pos hL
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy'
      exact hpos k
  · by_cases hn : n < M
    · exact Finset.min'_le S (f n)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_range.mpr hn)))
    · exact le_trans (Finset.min'_le S (L / 2) (Finset.mem_insert_self _ _))
        (le_of_lt (hM n (not_lt.mp hn)))

/-- Non-vanishing of `1 - b * q ^ k` from `b * q ^ k ≠ 1`. -/
private lemma one_sub_mul_pow_ne_zero {b q : 𝕜} (hb : ∀ k : ℕ, b * q ^ k ≠ 1) (k : ℕ) :
    1 - b * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (hb k).symm

/-- Non-vanishing of `t * q ^ k ≠ 1` when `‖q‖ < 1` and `‖t‖ < 1`. -/
private lemma mul_pow_ne_one_of_norm_lt_one {t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (k : ℕ) :
    t * q ^ k ≠ 1 := by
  intro h
  have h1 : ‖t * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc
      ‖t‖ * ‖q‖ ^ k ≤ ‖t‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg t)
      _ = ‖t‖ := mul_one _
      _ < 1 := ht
  rw [h, norm_one] at h1
  exact lt_irrefl 1 h1

/-- Uniform upper bound on the product factor `∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))`. -/
private lemma norm_prod_sub_le (a b t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))‖ ≤ (‖b‖ + ‖a * t‖ + 1) ^ n := by
  rw [norm_prod]
  calc
    ∏ k ∈ Finset.range n, ‖b - a * t * q ^ (k + 1)‖
      ≤ ∏ _k ∈ Finset.range n, (‖b‖ + ‖a * t‖ + 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc
          ‖b - a * t * q ^ (k + 1)‖ ≤ ‖b‖ + ‖a * t * q ^ (k + 1)‖ := norm_sub_le _ _
          _ = ‖b‖ + ‖a * t‖ * ‖q‖ ^ (k + 1) := by rw [norm_mul, norm_pow]
          _ ≤ ‖b‖ + ‖a * t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ ≤ ‖b‖ + ‖a * t‖ + 1 := by linarith
    _ = (‖b‖ + ‖a * t‖ + 1) ^ n := by simp

/-- Eventually `(M * ‖q‖ ^ (n - 1)) ^ n ≤ 1` when `0 ≤ M` and `‖q‖ < 1`. -/
private lemma eventually_pow_mul_norm_pow_le_one {M : ℝ} (hM : 0 ≤ M) {q : 𝕜} (hq : ‖q‖ < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, M ^ n * ‖q‖ ^ (n * (n - 1)) ≤ 1 := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M * ‖q‖ ^ (n - 1)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ‖q‖ ^ (n - 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
        (Filter.tendsto_sub_atTop_nat 1)
    simpa using hpow.const_mul M
  filter_upwards [hlim.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with n hn
  have hmul : M ^ n * ‖q‖ ^ (n * (n - 1)) = (M * ‖q‖ ^ (n - 1)) ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm (n - 1) n]
  rw [hmul]
  exact pow_le_one₀ (mul_nonneg hM (pow_nonneg (norm_nonneg q) _)) hn.le

/-- Absolute summability of the triangular-exponent series `∑' n, x ^ n * q ^ (n * (n + 1) / 2)`
for `‖q‖ < 1`. -/
theorem summable_norm_triangular_pow (x : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖x ^ n * q ^ (n * (n + 1) / 2)‖ := by
  have hhalf : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hhalf ?_
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (n + 1) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖x‖ * ‖q‖ ^ ((n + 1) / 2)) Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp hdiv
    simpa using hpow.const_mul ‖x‖
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_pow]
  have hexp : n * ((n + 1) / 2) ≤ n * (n + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    have h2 : (n + 1) / 2 * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
    calc
      n * ((n + 1) / 2) * 2 = n * ((n + 1) / 2 * 2) := by ring
      _ ≤ n * (n + 1) := Nat.mul_le_mul_left n h2
  calc
    ‖x‖ ^ n * ‖q‖ ^ (n * (n + 1) / 2)
      ≤ ‖x‖ ^ n * ‖q‖ ^ (n * ((n + 1) / 2)) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp) (pow_nonneg (norm_nonneg x) n)
    _ = (‖x‖ * ‖q‖ ^ ((n + 1) / 2)) ^ n := by rw [mul_pow, ← pow_mul, mul_comm ((n + 1) / 2) n]
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg x) (pow_nonneg (norm_nonneg q) _)) hn.le n

/-- Pure field identity for the `k`-th summand of the one-step Rogers--Fine recurrence. -/
private lemma rf_recurrence_summand {pa pb a b qk tk : 𝕜} (hpb : pb ≠ 0) (h1b : 1 - b * qk ≠ 0) :
    (pa * (1 - a * qk) / (pb * (1 - b * qk)) - pa / pb) * tk =
      (b * (pa * (1 - a * qk) / (pb * (1 - b * qk))) - a * (pa / pb)) * qk * tk := by
  have h1b' : 1 - qk * b ≠ 0 := by rwa [mul_comm]
  field_simp [hpb, h1b, h1b']
  ring

/-- Pure field identity for the remainder coefficient step in `rogersFine_iter`. -/
private lemma rf_iter_coeff_step {pa pb pt P a b t qN qN1 q2 tN : 𝕜}
    (hpb : pb ≠ 0) (hpt : pt ≠ 0) :
    (pa * P * tN * q2) / (pb * pt) *
        ((1 - a * qN) * (qN * (b - a * t * qN1)) * (t * qN) /
          ((1 - b * qN) * (1 - t * qN))) =
      (pa * (1 - a * qN) * (P * (b - a * t * qN1)) * (tN * t) * (q2 * (qN * qN))) /
        (pb * (1 - b * qN) * (pt * (1 - t * qN))) := by
  field_simp

/-- Pure field cancellation in the triangular-exponent specialization of Rogers--Fine. -/
private lemma rf_triangular_cancel {A B D u v w z : 𝕜} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) :
    (A * (v * B) * w * z * (D * u)) / (B * (A * D)) = v * w * z * u := by
  field_simp

/-- Term-level simplification for the triangular-exponent specialization of Rogers--Fine. -/
private lemma rogersFine_triangular_term {x q : 𝕜} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) (n : ℕ) :
    x ^ (2 * n) * q ^ ((2 * n) * (2 * n + 1) / 2) +
        x ^ (2 * n + 1) * q ^ ((2 * n + 1) * (2 * n + 1 + 1) / 2) =
      (TauCeti.qPochhammer (x * q) (q ^ 2) n *
          (∏ k ∈ Finset.range n, (x * q ^ 2 - (x * q) * (x * q) * (q ^ 2) ^ (k + 1))) *
          (x * q) ^ n * (q ^ 2) ^ (n * (n - 1)) * (1 - (x * q) * (x * q) * (q ^ 2) ^ (2 * n))) /
        (TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (x * q) (q ^ 2) (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hxq2 : ‖x * q ^ 2‖ < 1 := by
    have hmul : x * q ^ 2 = (x * q) * q := by ring
    rw [hmul, norm_mul]
    calc
      ‖x * q‖ * ‖q‖ ≤ ‖x * q‖ * 1 := mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
      _ = ‖x * q‖ := mul_one _
      _ < 1 := hxq
  have hb : ∀ k : ℕ, (x * q ^ 2) * (q ^ 2) ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq2 hxq2
  have ha : ∀ k : ℕ, (x * q) * (q ^ 2) ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq2 hxq
  have hprod :
      (∏ k ∈ Finset.range n, (x * q ^ 2 - (x * q) * (x * q) * (q ^ 2) ^ (k + 1))) =
        (x * q ^ 2) ^ n * TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n := by
    have hpow : (x * q ^ 2) ^ n = ∏ _k ∈ Finset.range n, (x * q ^ 2) := by simp
    rw [TauCeti.qPochhammer_def, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  have hbn : TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb k
  have han : TauCeti.qPochhammer (x * q) (q ^ 2) n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ ha k
  have h1an : (1 - (x * q) * (q ^ 2) ^ n : 𝕜) ≠ 0 := one_sub_mul_pow_ne_zero ha n
  have hdiff :
      1 - (x * q) * (x * q) * (q ^ 2) ^ (2 * n) =
        (1 - (x * q) * (q ^ 2) ^ n) * (1 + (x * q) * (q ^ 2) ^ n) := by
    rw [two_mul, pow_add]
    ring
  rw [hprod, TauCeti.qPochhammer_succ (x * q) (q ^ 2) n, hdiff,
    rf_triangular_cancel han hbn h1an]
  have hq_even : 3 * n + 2 * (n * (n - 1)) = (2 * n) * (2 * n + 1) / 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hdiv : (2 * (m + 1)) * (2 * (m + 1) + 1) / 2 = (m + 1) * (2 * (m + 1) + 1) := by
        rw [mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]
      rw [hdiv]
      simp only [Nat.add_sub_cancel]
      ring
  have hq_odd :
      (2 * n) * (2 * n + 1) / 2 + (2 * n + 1) = (2 * n + 1) * (2 * n + 1 + 1) / 2 := by
    have hdiv1 : (2 * n) * (2 * n + 1) / 2 = n * (2 * n + 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    have hdiv2 : (2 * n + 1) * (2 * n + 1 + 1) / 2 = (2 * n + 1) * (n + 1) := by
      have hfac : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
      rw [hfac, ← mul_assoc, mul_comm (2 * n + 1) 2, mul_assoc,
        Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [hdiv1, hdiv2]
    ring
  have hbase :
      (x * q ^ 2) ^ n * (x * q) ^ n * (q ^ 2) ^ (n * (n - 1)) =
        x ^ (2 * n) * q ^ ((2 * n) * (2 * n + 1) / 2) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← hq_even]
    calc
      x ^ n * q ^ (2 * n) * (x ^ n * q ^ n) * q ^ (2 * (n * (n - 1)))
        = (x ^ n * x ^ n) * (q ^ (2 * n) * q ^ n * q ^ (2 * (n * (n - 1)))) := by ring
      _ = x ^ (2 * n) * q ^ (3 * n + 2 * (n * (n - 1))) := by
          rw [← pow_add, ← two_mul, ← pow_add, ← pow_add]
          congr 2
          ring
  rw [hbase, mul_add, mul_one, ← pow_mul, pow_succ, ← hq_odd, pow_add, pow_add, pow_one]
  ring_nf

end Normed

section Complete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Uniform positive lower bound on `‖TauCeti.qPochhammer b q n‖` when `‖q‖ < 1` and
`∀ k, b * q ^ k ≠ 1`. -/
private lemma exists_pos_le_norm_qPochhammer {b q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖TauCeti.qPochhammer b q n‖ :=
  exists_pos_le_of_tendsto_pos
    (norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero hq hb))
    (TauCeti.tendsto_qPochhammer hq b).norm
    (fun _ ↦ norm_pos_iff.mpr (TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb k))

/-- Absolute summability of the left-hand series in the Rogers--Fine identity. -/
private theorem summable_norm_rogersFine_lhs (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ ‖TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n‖ := by
  obtain ⟨cb, hcb, hble⟩ := exists_pos_le_norm_qPochhammer hq hb
  have hgeom : Summable fun n : ℕ ↦ Real.exp (‖a‖ / (1 - ‖q‖)) / cb * ‖t‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_mul, norm_div, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (Real.exp_nonneg _) (norm_qPochhammer_le_exp a hq n) hcb (hble n))
    (pow_nonneg (norm_nonneg t) n)

/-- Summability of the left-hand series in the Rogers--Fine identity. -/
theorem summable_rogersFine_lhs' (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n :=
  (summable_norm_rogersFine_lhs a hq ht hb).of_norm

/-- Absolute summability of the right-hand series in the Rogers--Fine identity. -/
private theorem summable_norm_rogersFine_rhs (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      ‖(TauCeti.qPochhammer a q n * (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) *
          t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
        (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1))‖ := by
  obtain ⟨cb, hcb, hble⟩ := exists_pos_le_norm_qPochhammer hq hb
  obtain ⟨ct, hct, htle⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq ht)
  let M : ℝ := ‖b‖ + ‖a * t‖ + 1
  have hM : 0 ≤ M := by positivity
  let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * (1 + ‖a * t‖) / (cb * ct)
  have hgeom : Summable fun n : ℕ ↦ C * ‖t‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_pow_mul_norm_pow_le_one hM hq] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow]
  have hfac : ‖1 - a * t * q ^ (2 * n)‖ ≤ 1 + ‖a * t‖ := by
    calc
      ‖1 - a * t * q ^ (2 * n)‖ ≤ ‖(1 : 𝕜)‖ + ‖a * t * q ^ (2 * n)‖ := norm_sub_le _ _
      _ = 1 + ‖a * t‖ * ‖q‖ ^ (2 * n) := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ 1 + ‖a * t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 1 + ‖a * t‖ := by ring
  have hnum :
      ‖TauCeti.qPochhammer a q n‖ * ‖∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))‖ *
          ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) * ‖1 - a * t * q ^ (2 * n)‖ ≤
        Real.exp (‖a‖ / (1 - ‖q‖)) * (1 + ‖a * t‖) * ‖t‖ ^ n := by
    have hprod := norm_prod_sub_le a b t hq n
    have hqa := norm_qPochhammer_le_exp a hq n
    calc
      ‖TauCeti.qPochhammer a q n‖ * ‖∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))‖ *
            ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) * ‖1 - a * t * q ^ (2 * n)‖
        = ‖TauCeti.qPochhammer a q n‖ * ‖1 - a * t * q ^ (2 * n)‖ *
            (‖∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))‖ * ‖q‖ ^ (n * (n - 1))) *
            ‖t‖ ^ n := by ring
      _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * (1 + ‖a * t‖) * (M ^ n * ‖q‖ ^ (n * (n - 1))) *
            ‖t‖ ^ n := by gcongr
      _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * (1 + ‖a * t‖) * 1 * ‖t‖ ^ n := by gcongr
      _ = Real.exp (‖a‖ / (1 - ‖q‖)) * (1 + ‖a * t‖) * ‖t‖ ^ n := by ring
  have hden : cb * ct ≤ ‖TauCeti.qPochhammer b q n‖ * ‖TauCeti.qPochhammer t q (n + 1)‖ :=
    mul_le_mul (hble n) (htle (n + 1)) hct.le (norm_nonneg _)
  calc
    ‖TauCeti.qPochhammer a q n‖ * ‖∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))‖ *
          ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) * ‖1 - a * t * q ^ (2 * n)‖ /
        (‖TauCeti.qPochhammer b q n‖ * ‖TauCeti.qPochhammer t q (n + 1)‖)
      ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * (1 + ‖a * t‖) * ‖t‖ ^ n / (cb * ct) :=
        div_le_div₀ (by positivity) hnum (mul_pos hcb hct) hden
    _ = C * ‖t‖ ^ n := by simp [C]; ring

/-- Summability of the right-hand series in the Rogers--Fine identity. -/
private theorem summable_rogersFine_rhs (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      (TauCeti.qPochhammer a q n * (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) *
          t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
        (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1)) :=
  (summable_norm_rogersFine_rhs a hq ht hb).of_norm

/-- The one-step contiguous recurrence for the Rogers--Fine series, without dividing by `b`. -/
theorem rogersFine_recurrence (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (1 - t) * (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n) =
      (1 - a * t) +
        (1 - a) * (b - a * t * q) * t / (1 - b) *
          (∑' n : ℕ, TauCeti.qPochhammer (a * q) q n /
            TauCeti.qPochhammer (b * q) q n * (t * q) ^ n) := by
  let r : ℕ → 𝕜 := fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n
  have hr0 : r 0 = 1 := by simp [r, TauCeti.qPochhammer_zero]
  have hs : Summable fun n : ℕ ↦ r n * t ^ n := summable_rogersFine_lhs' a hq ht hb
  have hs1 : Summable fun k : ℕ ↦ r (k + 1) * t ^ (k + 1) :=
    hs.comp_injective Nat.succ_injective
  have hsn : Summable fun n : ℕ ↦ ‖r n * t ^ n‖ := summable_norm_rogersFine_lhs a hq ht hb
  have hbq : ∀ k : ℕ, (b * q) * q ^ k ≠ 1 := fun k ↦ by
    simpa [mul_assoc, pow_succ'] using hb (k + 1)
  have h1b : (1 - b : 𝕜) ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hb 0
  have hshift_eq :
      ∀ k : ℕ,
        (1 - a) * (b - a * t * q) * t / (1 - b) *
            (TauCeti.qPochhammer (a * q) q k / TauCeti.qPochhammer (b * q) q k * (t * q) ^ k) =
          b * (r (k + 1) * q ^ k * t ^ (k + 1)) - a * (r (k + 1) * q ^ (k + 1) * t ^ (k + 2)) := by
    intro k
    have hbqk : TauCeti.qPochhammer (b * q) q k ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hbq j
    dsimp only [r]
    rw [TauCeti.qPochhammer_succ_left a q k, TauCeti.qPochhammer_succ_left b q k, mul_pow]
    generalize TauCeti.qPochhammer (a * q) q k = pa
    generalize TauCeti.qPochhammer (b * q) q k = pb at hbqk ⊢
    field_simp [h1b, hbqk]
    ring
  have hsum_A : Summable fun k : ℕ ↦ r (k + 1) * q ^ k * t ^ (k + 1) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsn.comp_injective Nat.succ_injective)
    change ‖r (k + 1) * q ^ k * t ^ (k + 1)‖ ≤ ‖r (k + 1) * t ^ (k + 1)‖
    rw [norm_mul, norm_mul, norm_mul, norm_pow, mul_right_comm]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hsum_B : Summable fun k : ℕ ↦ r k * q ^ k * t ^ (k + 1) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsn.mul_left ‖t‖)
    have hq1 : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    rw [pow_succ, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    calc
      ‖r k‖ * ‖q‖ ^ k * (‖t ^ k‖ * ‖t‖) = ‖t‖ * (‖r k‖ * ‖t ^ k‖) * ‖q‖ ^ k := by ring
      _ ≤ ‖t‖ * (‖r k‖ * ‖t ^ k‖) * 1 := by gcongr
      _ = ‖t‖ * (‖r k‖ * ‖t ^ k‖) := mul_one _
  have hsum_B_succ : Summable fun k : ℕ ↦ r (k + 1) * q ^ (k + 1) * t ^ (k + 2) :=
    hsum_B.comp_injective Nat.succ_injective
  have hLHS :
      (1 - t) * (∑' n : ℕ, r n * t ^ n) = 1 + ∑' k : ℕ, (r (k + 1) - r k) * t ^ (k + 1) := by
    calc
      (1 - t) * (∑' n : ℕ, r n * t ^ n)
        = (∑' n : ℕ, r n * t ^ n) - t * (∑' n : ℕ, r n * t ^ n) := by ring
      _ = (r 0 * t ^ 0 + ∑' k : ℕ, r (k + 1) * t ^ (k + 1)) - t * (∑' n : ℕ, r n * t ^ n) := by
          rw [hs.tsum_eq_zero_add]
      _ = 1 + ((∑' k : ℕ, r (k + 1) * t ^ (k + 1)) - t * (∑' n : ℕ, r n * t ^ n)) := by
          rw [hr0, pow_zero, mul_one, add_sub_assoc]
      _ = 1 + ∑' k : ℕ, (r (k + 1) - r k) * t ^ (k + 1) := by
          congr 1
          rw [← tsum_mul_left, ← hs1.tsum_sub (hs.mul_left t)]
          refine tsum_congr fun k ↦ ?_
          rw [pow_succ]
          ring
  have hRHS :
      (1 - a * t) +
          (1 - a) * (b - a * t * q) * t / (1 - b) *
            (∑' n : ℕ, TauCeti.qPochhammer (a * q) q n /
              TauCeti.qPochhammer (b * q) q n * (t * q) ^ n) =
        1 + ∑' k : ℕ, (b * r (k + 1) - a * r k) * q ^ k * t ^ (k + 1) := by
    rw [← tsum_mul_left]
    simp_rw [hshift_eq]
    rw [(hsum_A.mul_left b).tsum_sub (hsum_B_succ.mul_left a)]
    have hsplit :
        (∑' k : ℕ, a * (r k * q ^ k * t ^ (k + 1))) =
          a * t + ∑' k : ℕ, a * (r (k + 1) * q ^ (k + 1) * t ^ (k + 2)) := by
      rw [(hsum_B.mul_left a).tsum_eq_zero_add, hr0]
      simp
    have hring :
        (1 - a * t) +
            ((∑' k : ℕ, b * (r (k + 1) * q ^ k * t ^ (k + 1))) -
              (∑' k : ℕ, a * (r (k + 1) * q ^ (k + 1) * t ^ (k + 2)))) =
          1 + ((∑' k : ℕ, b * (r (k + 1) * q ^ k * t ^ (k + 1))) -
            (a * t + ∑' k : ℕ, a * (r (k + 1) * q ^ (k + 1) * t ^ (k + 2)))) := by ring
    rw [hring, ← hsplit, ← (hsum_A.mul_left b).tsum_sub (hsum_B.mul_left a)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    ring
  change (1 - t) * (∑' n : ℕ, r n * t ^ n) = _
  rw [hLHS, hRHS]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hbk : TauCeti.qPochhammer b q k ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hb j
  have h1bk : 1 - b * q ^ k ≠ 0 := one_sub_mul_pow_ne_zero hb k
  dsimp only [r]
  rw [TauCeti.qPochhammer_succ a q k, TauCeti.qPochhammer_succ b q k]
  exact rf_recurrence_summand hbk h1bk

/-- Helper: finite-step iteration of the Rogers--Fine recurrence. -/
private lemma rogersFine_iter (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) (N : ℕ) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n) =
      (∑ n ∈ Finset.range N,
        (TauCeti.qPochhammer a q n * (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) *
            t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
          (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1))) +
      ((TauCeti.qPochhammer a q N * (∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))) *
            t ^ N * q ^ (N * (N - 1))) /
          (TauCeti.qPochhammer b q N * TauCeti.qPochhammer t q N)) *
        (∑' n : ℕ, TauCeti.qPochhammer (a * q ^ N) q n /
          TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n) := by
  induction N with
  | zero =>
    simp [TauCeti.qPochhammer_zero]
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have htN : ‖t * q ^ N‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc
        ‖t‖ * ‖q‖ ^ N ≤ ‖t‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg t)
        _ = ‖t‖ := mul_one _
        _ < 1 := ht
    have hbN : ∀ k : ℕ, (b * q ^ N) * q ^ k ≠ 1 := fun k ↦ by
      simpa [mul_assoc, ← pow_add] using hb (N + k)
    have hrec := rogersFine_recurrence (a * q ^ N) hq htN hbN
    have h1tN : (1 - t * q ^ N : 𝕜) ≠ 0 :=
      one_sub_mul_pow_ne_zero (mul_pow_ne_one_of_norm_lt_one hq ht) N
    have hF :
        (∑' n : ℕ, TauCeti.qPochhammer (a * q ^ N) q n /
            TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n) =
          (1 - (a * q ^ N) * (t * q ^ N)) / (1 - t * q ^ N) +
            ((1 - a * q ^ N) * (b * q ^ N - (a * q ^ N) * (t * q ^ N) * q) * (t * q ^ N) /
              ((1 - b * q ^ N) * (1 - t * q ^ N))) *
              (∑' n : ℕ, TauCeti.qPochhammer (a * q ^ (N + 1)) q n /
                TauCeti.qPochhammer (b * q ^ (N + 1)) q n * (t * q ^ (N + 1)) ^ n) := by
      have hmula : (a * q ^ N) * q = a * q ^ (N + 1) := by rw [pow_succ]; ring
      have hmulb : (b * q ^ N) * q = b * q ^ (N + 1) := by rw [pow_succ]; ring
      have hmult : (t * q ^ N) * q = t * q ^ (N + 1) := by rw [pow_succ]; ring
      rw [hmula, hmulb, hmult] at hrec
      have hdiv := congrArg (fun z ↦ z / (1 - t * q ^ N)) hrec
      rw [mul_div_cancel_left₀ _ h1tN] at hdiv
      rw [hdiv, add_div, mul_div_right_comm, div_div]
    rw [hF, mul_add]
    have hbN0 : TauCeti.qPochhammer b q N ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb k
    have htN0 : TauCeti.qPochhammer t q N ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_pow_ne_one_of_norm_lt_one hq ht k
    have hexp : N * (N - 1) + 2 * N = (N + 1) * N := by
      cases N with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    congr 1
    · rw [TauCeti.qPochhammer_succ t q N]
      have h2N : q ^ (2 * N) = q ^ N * q ^ N := by rw [two_mul, pow_add]
      have hnum : (a * q ^ N) * (t * q ^ N) = a * t * q ^ (2 * N) := by rw [h2N]; ring
      rw [hnum, div_mul_div_comm]
      ring
    · rw [← mul_assoc]
      congr 1
      have hqexp : q ^ ((N + 1) * N) = q ^ (N * (N - 1)) * (q ^ N * q ^ N) := by
        rw [← hexp, pow_add, two_mul, pow_add]
      rw [TauCeti.qPochhammer_succ a q N, TauCeti.qPochhammer_succ b q N,
        TauCeti.qPochhammer_succ t q N, Finset.prod_range_succ, Nat.add_sub_cancel, hqexp,
        pow_succ t N]
      have hfac :
          b * q ^ N - (a * q ^ N) * (t * q ^ N) * q =
            q ^ N * (b - a * t * q ^ (N + 1)) := by
        rw [pow_succ]
        ring
      rw [hfac]
      exact rf_iter_coeff_step hbN0 htN0

/-- Uniform upper bound on the shifted Rogers--Fine series `F(a q^N, b q^N, t q^N, q)`. -/
private lemma norm_shifted_rogersFine_le (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      ‖∑' n : ℕ, TauCeti.qPochhammer (a * q ^ N) q n /
        TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n‖ ≤ K := by
  obtain ⟨cb, hcb, hble⟩ := exists_pos_le_norm_qPochhammer hq hb
  let Ca : ℝ := Real.exp (‖a‖ / (1 - ‖q‖))
  let Cb : ℝ := Real.exp (‖b‖ / (1 - ‖q‖))
  refine ⟨Ca * Cb / cb * (1 - ‖t‖)⁻¹, by have := sub_pos.mpr ht; positivity, fun N ↦ ?_⟩
  have htN : ‖t * q ^ N‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc
      ‖t‖ * ‖q‖ ^ N ≤ ‖t‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg t)
      _ = ‖t‖ := mul_one _
      _ < 1 := ht
  have hbN : ∀ k : ℕ, (b * q ^ N) * q ^ k ≠ 1 := fun k ↦ by
    simpa [mul_assoc, ← pow_add] using hb (N + k)
  have hsn := summable_norm_rogersFine_lhs (a * q ^ N) hq htN hbN
  have hgeom : Summable fun n : ℕ ↦ Ca * Cb / cb * ‖t‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left _
  calc
    ‖∑' n : ℕ, TauCeti.qPochhammer (a * q ^ N) q n /
        TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n‖
      ≤ ∑' n : ℕ, ‖TauCeti.qPochhammer (a * q ^ N) q n /
          TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, Ca * Cb / cb * ‖t‖ ^ n := by
        refine hsn.tsum_le_tsum (fun n ↦ ?_) hgeom
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_pow, mul_pow]
        have hnum : ‖TauCeti.qPochhammer (a * q ^ N) q n‖ ≤ Ca := by
          calc
            ‖TauCeti.qPochhammer (a * q ^ N) q n‖
              ≤ Real.exp (‖a * q ^ N‖ / (1 - ‖q‖)) := norm_qPochhammer_le_exp _ hq n
            _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
                apply Real.exp_le_exp.mpr
                refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
                rw [norm_mul, norm_pow]
                exact mul_le_of_le_one_right (norm_nonneg a)
                  (pow_le_one₀ (norm_nonneg q) hq.le)
        have hden : cb / Cb ≤ ‖TauCeti.qPochhammer (b * q ^ N) q n‖ := by
          have hadd := congrArg norm (TauCeti.qPochhammer_add b q N n)
          rw [norm_mul] at hadd
          rw [div_le_iff₀ (Real.exp_pos _)]
          calc
            cb ≤ ‖TauCeti.qPochhammer b q N‖ * ‖TauCeti.qPochhammer (b * q ^ N) q n‖ := by
                rw [← hadd]; exact hble (N + n)
            _ ≤ Cb * ‖TauCeti.qPochhammer (b * q ^ N) q n‖ :=
                mul_le_mul_of_nonneg_right (norm_qPochhammer_le_exp b hq N) (norm_nonneg _)
            _ = ‖TauCeti.qPochhammer (b * q ^ N) q n‖ * Cb := mul_comm _ _
        have hrat :
            ‖TauCeti.qPochhammer (a * q ^ N) q n‖ / ‖TauCeti.qPochhammer (b * q ^ N) q n‖ ≤
              Ca * Cb / cb := by
          calc
            ‖TauCeti.qPochhammer (a * q ^ N) q n‖ / ‖TauCeti.qPochhammer (b * q ^ N) q n‖
              ≤ Ca / (cb / Cb) :=
                div_le_div₀ (Real.exp_nonneg _) hnum (div_pos hcb (Real.exp_pos _)) hden
            _ = Ca * Cb / cb := by rw [div_div_eq_mul_div]
        have hqpow : (‖q‖ ^ N) ^ n ≤ 1 :=
          pow_le_one₀ (pow_nonneg (norm_nonneg q) N) (pow_le_one₀ (norm_nonneg q) hq.le)
        calc
          ‖TauCeti.qPochhammer (a * q ^ N) q n‖ / ‖TauCeti.qPochhammer (b * q ^ N) q n‖ *
              (‖t‖ ^ n * (‖q‖ ^ N) ^ n)
            ≤ Ca * Cb / cb * (‖t‖ ^ n * 1) := by gcongr
          _ = Ca * Cb / cb * ‖t‖ ^ n := by ring
    _ = Ca * Cb / cb * (1 - ‖t‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg t) ht]

/-- **General Rogers--Fine identity (denominator-free product form)** over any complete normed
field `𝕜`, valid for all `b : 𝕜` (including `b = 0`) with `∀ k, b * q ^ k ≠ 1`. -/
theorem tsum_rogersFine_mul_prod (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n) =
      ∑' n : ℕ,
        (TauCeti.qPochhammer a q n * (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) *
            t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
          (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1)) := by
  let F : 𝕜 := ∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n
  let term : ℕ → 𝕜 := fun n ↦
    (TauCeti.qPochhammer a q n * (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) *
        t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
      (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1))
  let R : ℕ → 𝕜 := fun N ↦
    ((TauCeti.qPochhammer a q N * (∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))) *
          t ^ N * q ^ (N * (N - 1))) /
        (TauCeti.qPochhammer b q N * TauCeti.qPochhammer t q N)) *
      (∑' n : ℕ, TauCeti.qPochhammer (a * q ^ N) q n /
        TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n)
  have hR_tendsto : Filter.Tendsto R Filter.atTop (nhds 0) := by
    obtain ⟨cb, hcb, hble⟩ := exists_pos_le_norm_qPochhammer hq hb
    obtain ⟨ct, hct, htle⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq ht)
    obtain ⟨K, hK, hFle⟩ := norm_shifted_rogersFine_le a hq ht hb
    let M : ℝ := ‖b‖ + ‖a * t‖ + 1
    have hM : 0 ≤ M := by positivity
    let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) / (cb * ct) * K
    have hbound_zero : Filter.Tendsto (fun N : ℕ ↦ C * ‖t‖ ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) ht).const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_pow_mul_norm_pow_le_one hM hq] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow]
    have hcoeff :
        ‖TauCeti.qPochhammer a q N‖ * ‖∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))‖ *
            ‖t‖ ^ N * ‖q‖ ^ (N * (N - 1)) /
          (‖TauCeti.qPochhammer b q N‖ * ‖TauCeti.qPochhammer t q N‖) ≤
          Real.exp (‖a‖ / (1 - ‖q‖)) / (cb * ct) * ‖t‖ ^ N := by
      have hprod := norm_prod_sub_le a b t hq N
      have hqa := norm_qPochhammer_le_exp a hq N
      have hnum :
          ‖TauCeti.qPochhammer a q N‖ * ‖∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))‖ *
              ‖t‖ ^ N * ‖q‖ ^ (N * (N - 1)) ≤
            Real.exp (‖a‖ / (1 - ‖q‖)) * ‖t‖ ^ N := by
        calc
          ‖TauCeti.qPochhammer a q N‖ * ‖∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))‖ *
                ‖t‖ ^ N * ‖q‖ ^ (N * (N - 1))
            = ‖TauCeti.qPochhammer a q N‖ *
                (‖∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))‖ * ‖q‖ ^ (N * (N - 1))) *
                ‖t‖ ^ N := by ring
          _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * (M ^ N * ‖q‖ ^ (N * (N - 1))) * ‖t‖ ^ N := by gcongr
          _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * 1 * ‖t‖ ^ N := by gcongr
          _ = Real.exp (‖a‖ / (1 - ‖q‖)) * ‖t‖ ^ N := by ring
      have hden : cb * ct ≤ ‖TauCeti.qPochhammer b q N‖ * ‖TauCeti.qPochhammer t q N‖ :=
        mul_le_mul (hble N) (htle N) hct.le (norm_nonneg _)
      calc
        ‖TauCeti.qPochhammer a q N‖ * ‖∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))‖ *
              ‖t‖ ^ N * ‖q‖ ^ (N * (N - 1)) /
            (‖TauCeti.qPochhammer b q N‖ * ‖TauCeti.qPochhammer t q N‖)
          ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * ‖t‖ ^ N / (cb * ct) :=
            div_le_div₀ (by positivity) hnum (mul_pos hcb hct) hden
        _ = Real.exp (‖a‖ / (1 - ‖q‖)) / (cb * ct) * ‖t‖ ^ N := by ring
    calc
      ‖TauCeti.qPochhammer a q N‖ * ‖∏ k ∈ Finset.range N, (b - a * t * q ^ (k + 1))‖ *
            ‖t‖ ^ N * ‖q‖ ^ (N * (N - 1)) /
          (‖TauCeti.qPochhammer b q N‖ * ‖TauCeti.qPochhammer t q N‖) *
        ‖∑' n : ℕ, TauCeti.qPochhammer (a * q ^ N) q n /
          TauCeti.qPochhammer (b * q ^ N) q n * (t * q ^ N) ^ n‖
        ≤ Real.exp (‖a‖ / (1 - ‖q‖)) / (cb * ct) * ‖t‖ ^ N * K :=
          mul_le_mul hcoeff (hFle N) (norm_nonneg _) (by positivity)
      _ = C * ‖t‖ ^ N := by simp [C]; ring
  have hpart :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, term n) Filter.atTop (nhds F) := by
    have hsub : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, term n) = fun N ↦ F - R N := by
      ext N
      exact eq_sub_of_add_eq (rogersFine_iter a hq ht hb N).symm
    rw [hsub]
    simpa using tendsto_const_nhds.sub hR_tendsto
  exact tendsto_nhds_unique hpart (summable_rogersFine_rhs a hq ht hb).hasSum.tendsto_sum_nat

/-- **Classical Rogers--Fine identity** over any complete normed field `𝕜` for `b ≠ 0`. -/
private theorem tsum_rogersFine (a : 𝕜) {b t q : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hb0 : b ≠ 0) (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n * t ^ n) =
      ∑' n : ℕ,
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (a * t * q / b) q n * b ^ n *
            t ^ n * q ^ (n * (n - 1)) * (1 - a * t * q ^ (2 * n))) /
          (TauCeti.qPochhammer b q n * TauCeti.qPochhammer t q (n + 1)) := by
  rw [tsum_rogersFine_mul_prod a hq ht hb]
  refine tsum_congr fun n ↦ ?_
  have hprod :
      (∏ k ∈ Finset.range n, (b - a * t * q ^ (k + 1))) =
        TauCeti.qPochhammer (a * t * q / b) q n * b ^ n := by
    have hbpow : b ^ n = ∏ _k ∈ Finset.range n, b := by simp
    rw [TauCeti.qPochhammer_def, hbpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    field_simp [hb0]
  rw [hprod]
  ring

/-- Summability of the triangular-exponent series `∑' n, x ^ n * q ^ (n * (n + 1) / 2)` for
`‖q‖ < 1`. -/
theorem summable_triangular_pow (x : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ x ^ n * q ^ (n * (n + 1) / 2) :=
  (summable_norm_triangular_pow x hq).of_norm

/-- **Triangular-exponent specialization of the Rogers--Fine identity**:
for `‖q‖ < 1` and `‖x * q‖ < 1`,
`∑' n, x ^ n * q ^ (n * (n + 1) / 2) = ∑' n, (x * q; q^2)_n / (x * q^2; q^2)_n * (x * q)^n`. -/
theorem tsum_rogersFine_triangular {x q : 𝕜} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    (∑' n : ℕ, x ^ n * q ^ (n * (n + 1) / 2)) =
      ∑' n : ℕ,
        TauCeti.qPochhammer (x * q) (q ^ 2) n /
          TauCeti.qPochhammer (x * q ^ 2) (q ^ 2) n * (x * q) ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hxq2 : ‖x * q ^ 2‖ < 1 := by
    have hmul : x * q ^ 2 = (x * q) * q := by ring
    rw [hmul, norm_mul]
    calc
      ‖x * q‖ * ‖q‖ ≤ ‖x * q‖ * 1 := mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
      _ = ‖x * q‖ := mul_one _
      _ < 1 := hxq
  have hb : ∀ k : ℕ, (x * q ^ 2) * (q ^ 2) ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq2 hxq2
  rw [tsum_rogersFine_mul_prod (x * q) hq2 hxq hb]
  let f : ℕ → 𝕜 := fun m ↦ x ^ m * q ^ (m * (m + 1) / 2)
  have hs : Summable f := summable_triangular_pow x hq
  have heven : Summable fun n : ℕ ↦ f (2 * n) := hs.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable fun n : ℕ ↦ f (2 * n + 1) := hs.comp_injective fun _ _ h ↦ by omega
  change (∑' m : ℕ, f m) = _
  rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
  exact tsum_congr (rogersFine_triangular_term hq hxq)

end Complete

/-- Concrete non-vacuity and non-vanishing witness for `QCalculus.tsum_rogersFine_triangular`
on `ℂ` at `q = 1 / 2`, `x = -1`. -/
theorem tsum_rogersFine_triangular_witness :
    (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) =
      (∑' n : ℕ,
        TauCeti.qPochhammer (-1 / 2 : ℂ) (1 / 4) n /
          TauCeti.qPochhammer (-1 / 4) (1 / 4) n * (-1 / 2) ^ n) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hxq : ‖(-1 : ℂ) * (1 / 2 : ℂ)‖ < 1 := by norm_num
  constructor
  · have h := tsum_rogersFine_triangular hq hxq
    have h1 : (-1 : ℂ) * (1 / 2 : ℂ) = -1 / 2 := by norm_num
    have h2 : (1 / 2 : ℂ) ^ 2 = 1 / 4 := by norm_num
    have h3 : (-1 : ℂ) * (1 / 4 : ℂ) = -1 / 4 := by norm_num
    simpa only [h1, h2, h3] using h
  · intro hzero
    have hs : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) :=
      summable_triangular_pow (-1 : ℂ) hq
    have hs1 : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ ((n + 1) * (n + 2) / 2) :=
      hs.comp_injective Nat.succ_injective
    have hsplit :
        (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n + 1) / 2)) =
          (1 / 2 : ℂ) +
            ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2) := by
      rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
      have hhead :
          (-1 : ℂ) ^ 0 * (1 / 2 : ℂ) ^ (0 * (0 + 1) / 2) +
              (-1 : ℂ) ^ 1 * (1 / 2 : ℂ) ^ (1 * (1 + 1) / 2) = 1 / 2 := by norm_num
      rw [← add_assoc, hhead]
    rw [hsplit] at hzero
    have htail_eq :
        -(1 / 2 : ℂ) = ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2) :=
      (eq_neg_of_add_eq_zero_right hzero).symm
    have hsn :
        Summable fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖ := by
      have hinj : Function.Injective (fun k : ℕ ↦ k + 2) := fun a b h ↦ by
        dsimp only at h
        omega
      exact (summable_norm_triangular_pow (-1 : ℂ) hq).comp_injective hinj
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3) := by
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hle :
        ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖ ≤ 1 / 4 := by
      calc
        ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖
          ≤ ∑' k : ℕ, ‖(-1 : ℂ) ^ (k + 2) * (1 / 2 : ℂ) ^ ((k + 2) * (k + 3) / 2)‖ :=
            norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 3) := by
            refine hsn.tsum_le_tsum (fun k ↦ ?_) hgeom
            rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
            rw [hnorm_half]
            refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
            rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
            nlinarith
        _ = (1 / 2 : ℝ) ^ 3 * (1 - 1 / 2 : ℝ)⁻¹ := by
            simp_rw [pow_add]
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            ring
        _ = 1 / 4 := by norm_num
    rw [← htail_eq, norm_neg] at hle
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_norm] at hle
    linarith

end QCalculus

end
