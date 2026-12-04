/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lacunary Subsequence Bracketing and Coarse-Lipschitz Ratio Interpolation

This module develops elementary logarithmic-power growth bounds, floor-power ratio asymptotics,
bracketing indices along unbounded natural-number sequences, and `Filter.limsup` / `Filter.liminf`
interpolation inequalities transferring asymptotic ratio bounds for normalized coarse-Lipschitz
sequences $f(n) / n$ and $R_n / n$ from $(1 + \eta)$-lacunary subsequences to all natural numbers.

## Main definitions

* `PaperLib.Filter.lacunaryBracketIdx`: the bracketing index
  $\kappa_a(n) = \min\{k \in \mathbb{N} : n < a_k\} - 1$ for an unbounded sequence
  $a : \mathbb{N} \to \mathbb{N}$.

## Main results

* `PaperLib.Real.log_lt_half_of_pos`, `PaperLib.Real.half_lt_sub_log_of_pos`,
  `PaperLib.Real.half_log_lt_log_sub_log_log`, `PaperLib.Real.log_pow_le_mul_rpow`,
  `PaperLib.Real.log_sq_le_mul_rpow`: strict linear domination of $\log u$ by $u / 2$ for
  $u > 0$ and polynomial-logarithmic domination $(\log x)^m \le (m / p)^m x^p$ for $x \ge 1$ and
  $p > 0$.
* `PaperLib.Filter.tendsto_natFloor_div_of_tendsto_atTop`, `PaperLib.Filter.monotone_floor_rpow`,
  `PaperLib.Filter.tendsto_floor_rpow_atTop`, `PaperLib.Filter.tendsto_floor_rpow_div`,
  `PaperLib.Filter.tendsto_floor_rpow_succ_div`, `PaperLib.Filter.tendsto_floor_pow_succ_div`:
  asymptotic equivalence $\lfloor f(x) \rfloor / f(x) \to 1$ along filters and adjacent-ratio
  limits $\lfloor c^{\alpha(k+1)} \rfloor / \lfloor c^{\alpha k} \rfloor \to c^\alpha$ for
  $c > 1$, $\alpha > 0$.
* `PaperLib.Filter.lacunaryBracketIdx_eq_zero_iff`, `PaperLib.Filter.monotone_lacunaryBracketIdx`,
  `PaperLib.Filter.lacunaryBracketIdx_mono`, `PaperLib.Filter.apply_lacunaryBracketIdx_le`,
  `PaperLib.Filter.lt_apply_lacunaryBracketIdx_add_one`, `PaperLib.Filter.lacunaryBracketIdx_spec`,
  `PaperLib.Filter.lacunaryBracketIdx_le_iff_of_monotone`,
  `PaperLib.Filter.lacunaryBracketIdx_apply_of_strictMono`,
  `PaperLib.Filter.lacunaryBracketIdx_id`, `PaperLib.Filter.lacunaryBracketIdx_pow`,
  `PaperLib.Filter.tendsto_lacunaryBracketIdx`: monotonicity, interval bracketing
  $[a_{\kappa_a(n)}, a_{\kappa_a(n) + 1})$ for $a_0 \le n$, simplification API, and divergence
  to $+\infty$.
* `PaperLib.Filter.limsup_div_le_of_lacunary_of_isBoundedUnder`,
  `PaperLib.Filter.le_liminf_div_of_lacunary_of_isBoundedUnder`,
  `PaperLib.Filter.limsup_div_le_of_lacunary`, `PaperLib.Filter.le_liminf_div_of_lacunary`,
  `PaperLib.Filter.limsup_div_le_of_forall_pos_lacunary`,
  `PaperLib.Filter.le_liminf_div_of_forall_pos_lacunary`,
  `PaperLib.Filter.tendsto_div_of_forall_pos_lacunary`,
  `PaperLib.Filter.tendsto_div_of_tendsto_floor_pow`: upper, lower, and two-sided ratio limit
  transfer across $(1 + \eta)$-lacunary subsequences under coarse-Lipschitz bounds.
* `PaperLib.Filter.exists_not_monotone_tendsto_div_half`,
  `PaperLib.Filter.exists_tendsto_lacunary_pow_two_not_tendsto_div`: non-monotone and sharpness
  counterexamples for coarse-Lipschitz lacunary interpolation.

## References

* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*][hardy2008introduction] (2008), 6th ed.,
  Oxford University Press, ISBN 978-0-19-921986-5.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), Third Edition,
  McGraw-Hill Book Company, ISBN 0-07-100276-6.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (1995),
  Cambridge Studies in Advanced Mathematics 46, Cambridge University Press, Cambridge,
  ISBN 0-521-41261-7.

## Tags

lacunary subsequence, bracketing index, coarse-Lipschitz, limsup, liminf, ratio interpolation
-/

public section

open _root_.Filter _root_.Real
open scoped Topology

section RealLogRpowBounds

namespace PaperLib.Real

/-- For every positive real number $u > 0$, one has $\log u < u / 2$. -/
theorem log_lt_half_of_pos {u : ℝ} (hu : 0 < u) : _root_.Real.log u < u / 2 := by
  have h1 : _root_.Real.log (u / 2) ≤ u / 2 - 1 := _root_.Real.log_le_sub_one_of_pos (half_pos hu)
  rw [_root_.Real.log_div hu.ne' two_ne_zero] at h1
  have h2_lt_exp : (2 : ℝ) < _root_.Real.exp 1 := by
    linarith [_root_.Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : _root_.Real.log 2 < 1 := (_root_.Real.log_lt_iff_lt_exp zero_lt_two).2 h2_lt_exp
  linarith

/-- For every positive real number $u > 0$, one has $u / 2 < u - \log u$. -/
theorem half_lt_sub_log_of_pos {u : ℝ} (hu : 0 < u) : u / 2 < u - _root_.Real.log u := by
  linarith [log_lt_half_of_pos hu]

/-- For every real number $x > 1$, one has $(\log x) / 2 < \log x - \log(\log x)$. -/
theorem half_log_lt_log_sub_log_log {x : ℝ} (hx : 1 < x) :
    _root_.Real.log x / 2 < _root_.Real.log x - _root_.Real.log (_root_.Real.log x) :=
  half_lt_sub_log_of_pos (_root_.Real.log_pos hx)

/-- For every $m \in \mathbb{N}$, $p > 0$, and $x \ge 1$, one has
$(\log x)^m \le (m / p)^m x^p$. -/
theorem log_pow_le_mul_rpow (m : ℕ) {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 1 ≤ x) :
    (_root_.Real.log x) ^ m ≤ ((m : ℝ) / p) ^ m * x ^ p := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [pow_zero, one_mul]
    exact _root_.Real.one_le_rpow hx hp.le
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    have hq : 0 < p / (m : ℝ) := div_pos hp hm_pos
    have hlog_le : _root_.Real.log x ≤ ((m : ℝ) / p) * x ^ (p / (m : ℝ)) := by
      refine (_root_.Real.log_le_rpow_div hx_pos.le hq).trans_eq ?_
      rw [div_div_eq_mul_div]
      ring
    have h_pow : (_root_.Real.log x) ^ m ≤ (((m : ℝ) / p) * x ^ (p / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ (_root_.Real.log_nonneg hx) hlog_le m
    refine h_pow.trans_eq ?_
    rw [mul_pow, ← _root_.Real.rpow_natCast (x ^ (p / (m : ℝ))) m,
      ← _root_.Real.rpow_mul hx_pos.le, div_mul_cancel₀ p hm_pos.ne']

/-- For every $p > 0$ and $x \ge 1$, one has $(\log x)^2 \le (4 / p^2) x^p$. -/
theorem log_sq_le_mul_rpow {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 1 ≤ x) :
    (_root_.Real.log x) ^ 2 ≤ (4 / p ^ 2) * x ^ p := by
  refine (log_pow_le_mul_rpow 2 hp hx).trans_eq ?_
  rw [div_pow]
  norm_num

end PaperLib.Real

end RealLogRpowBounds

section FloorRpowAsymptotics

namespace PaperLib.Filter

private lemma tendsto_rpow_mul_natCast_atTop {c : ℝ} (hc : 1 < c) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ c ^ (α * (k : ℝ))) atTop atTop := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have h_pow_eq : (fun k : ℕ ↦ c ^ (α * (k : ℝ))) = fun k : ℕ ↦ (c ^ α) ^ k :=
    funext fun k ↦ by rw [rpow_mul hc_pos.le, rpow_natCast]
  rw [h_pow_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt (one_lt_rpow hc hα)

/-- If $f : \alpha \to \mathbb{R}$ diverges to $+\infty$ along a filter $l$, then
$\lfloor f(x) \rfloor / f(x) \to 1$ along $l$, where $\lfloor \cdot \rfloor$ denotes the
non-negative integer floor. -/
theorem tendsto_natFloor_div_of_tendsto_atTop {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun x ↦ (⌊f x⌋₊ : ℝ) / f x) l (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp hf

/-- For $c \ge 1$ and $\alpha \ge 0$, the floored real-power sequence
$k \mapsto \lfloor c^{\alpha k} \rfloor$ on $\mathbb{N}$ is monotone. -/
theorem monotone_floor_rpow {c : ℝ} (hc : 1 ≤ c) {α : ℝ} (hα : 0 ≤ α) :
    Monotone (fun k : ℕ ↦ ⌊c ^ (α * (k : ℝ))⌋₊) := fun _ _ hk ↦
  Nat.floor_mono (rpow_le_rpow_of_exponent_le hc
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hk) hα))

/-- For $c > 1$ and $\alpha > 0$, the floored real-power sequence
$k \mapsto \lfloor c^{\alpha k} \rfloor$ diverges to $+\infty$ as $k \to \infty$. -/
theorem tendsto_floor_rpow_atTop {c : ℝ} (hc : 1 < c) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ ⌊c ^ (α * (k : ℝ))⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_mul_natCast_atTop hc hα)

/-- For $c > 1$ and $\alpha > 0$, one has
$\lim_{k \to \infty} \lfloor c^{\alpha k} \rfloor / c^{\alpha k} = 1$. -/
theorem tendsto_floor_rpow_div {c : ℝ} (hc : 1 < c) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ ↦ (⌊c ^ (α * (k : ℝ))⌋₊ : ℝ) / c ^ (α * (k : ℝ))) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (tendsto_rpow_mul_natCast_atTop hc hα)

/-- For $c > 1$ and $\alpha > 0$, the adjacent ratio of floored real powers satisfies
$\lim_{k \to \infty} \lfloor c^{\alpha(k + 1)} \rfloor / \lfloor c^{\alpha k} \rfloor =
c^\alpha$. -/
theorem tendsto_floor_rpow_succ_div {c : ℝ} (hc : 1 < c) {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun k : ℕ ↦ (⌊c ^ (α * ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / (⌊c ^ (α * (k : ℝ))⌋₊ : ℝ))
      atTop (𝓝 (c ^ α)) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have h_curr := tendsto_floor_rpow_div hc hα
  have h_succ : Tendsto
      (fun k : ℕ ↦ (⌊c ^ (α * ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / c ^ (α * ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := h_curr.comp (tendsto_add_atTop_nat 1)
  have h_comb : Tendsto
      (fun k : ℕ ↦ c ^ α *
        (((⌊c ^ (α * ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) / c ^ (α * ((k + 1 : ℕ) : ℝ))) /
          ((⌊c ^ (α * (k : ℝ))⌋₊ : ℝ) / c ^ (α * (k : ℝ)))))
      atTop (𝓝 (c ^ α)) := by
    simpa only [div_one, mul_one, Pi.div_apply] using
      (tendsto_const_nhds (x := c ^ α)).mul (h_succ.div h_curr one_ne_zero)
  refine h_comb.congr' ?_
  filter_upwards [(tendsto_floor_rpow_atTop hc hα).eventually (eventually_ge_atTop 1)] with k hk
  have hfk : (⌊c ^ (α * (k : ℝ))⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpk : c ^ (α * (k : ℝ)) ≠ 0 := (rpow_pos_of_pos hc_pos _).ne'
  have hcα : c ^ α ≠ 0 := (rpow_pos_of_pos hc_pos α).ne'
  have h_exp : c ^ (α * ((k + 1 : ℕ) : ℝ)) = c ^ (α * (k : ℝ)) * c ^ α := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, rpow_add hc_pos]
  generalize (⌊c ^ (α * ((k + 1 : ℕ) : ℝ))⌋₊ : ℝ) = num
  rw [h_exp]
  field_simp [hfk, hpk, hcα]

/-- For $c > 1$, the adjacent ratio of floored integer powers satisfies
$\lim_{k \to \infty} \lfloor c^{k + 1} \rfloor / \lfloor c^k \rfloor = c$. -/
theorem tendsto_floor_pow_succ_div {c : ℝ} (hc : 1 < c) :
    Tendsto (fun k : ℕ ↦ (⌊c ^ (k + 1)⌋₊ : ℝ) / (⌊c ^ k⌋₊ : ℝ)) atTop (𝓝 c) := by
  simpa only [rpow_one, one_mul, rpow_natCast] using
    tendsto_floor_rpow_succ_div hc zero_lt_one

end PaperLib.Filter

end FloorRpowAsymptotics

section LacunaryBracketing

namespace PaperLib.Filter

/-- For a sequence $a : \mathbb{N} \to \mathbb{N}$ unbounded above and $n \in \mathbb{N}$, the
bracketing index $\kappa_a(n) = \min\{k \in \mathbb{N} : n < a_k\} - 1$ (with truncating
subtraction on $\mathbb{N}$), satisfying $a_{\kappa_a(n)} \le n < a_{\kappa_a(n) + 1}$ whenever
$a_0 \le n$. -/
@[expose]
def lacunaryBracketIdx {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) (n : ℕ) : ℕ :=
  Nat.find (ha n) - 1

/-- The bracketing index `PaperLib.Filter.lacunaryBracketIdx` vanishes at $n$ if and only if
$n < a_0$ or $n < a_1$. -/
@[simp, grind .]
theorem lacunaryBracketIdx_eq_zero_iff {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) {n : ℕ} :
    lacunaryBracketIdx ha n = 0 ↔ n < a 0 ∨ n < a 1 := by
  dsimp only [lacunaryBracketIdx]
  rw [Nat.sub_eq_zero_iff_le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hspec := Nat.find_spec (ha n)
    have h01 : Nat.find (ha n) = 0 ∨ Nat.find (ha n) = 1 := by omega
    rcases h01 with h0 | h1
    · exact Or.inl (h0 ▸ hspec)
    · exact Or.inr (h1 ▸ hspec)
  · rcases h with h0 | h1
    · exact (Nat.find_min' (ha n) h0).trans (Nat.zero_le 1)
    · exact Nat.find_min' (ha n) h1

private lemma lacunaryBracketIdx_add_one_eq_find {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k)
    {n : ℕ} (hn : a 0 ≤ n) :
    lacunaryBracketIdx ha n + 1 = Nat.find (ha n) := by
  have h_ne0 : Nat.find (ha n) ≠ 0 := fun h0 ↦ by
    have hlt := h0 ▸ Nat.find_spec (ha n)
    omega
  dsimp only [lacunaryBracketIdx]
  omega

/-- For any sequence $a : \mathbb{N} \to \mathbb{N}$ unbounded above, its bracketing index
`PaperLib.Filter.lacunaryBracketIdx` is monotone on $\mathbb{N}$. -/
theorem monotone_lacunaryBracketIdx {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) :
    Monotone (lacunaryBracketIdx ha) := by
  intro n₁ n₂ hn
  have h_find : Nat.find (ha n₁) ≤ Nat.find (ha n₂) :=
    Nat.find_min' (ha n₁) (lt_of_le_of_lt hn (Nat.find_spec (ha n₂)))
  dsimp only [lacunaryBracketIdx]
  omega

/-- Pointwise monotonicity of `PaperLib.Filter.lacunaryBracketIdx`. -/
@[gcongr]
theorem lacunaryBracketIdx_mono {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) {m n : ℕ} (h : m ≤ n) :
    lacunaryBracketIdx ha m ≤ lacunaryBracketIdx ha n :=
  monotone_lacunaryBracketIdx ha h

/-- For a sequence $a : \mathbb{N} \to \mathbb{N}$ unbounded above and $n \ge a_0$, the bracketing
index `PaperLib.Filter.lacunaryBracketIdx` satisfies $a_{\kappa_a(n)} \le n$. -/
theorem apply_lacunaryBracketIdx_le {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) {n : ℕ} (hn : a 0 ≤ n) :
    a (lacunaryBracketIdx ha n) ≤ n := by
  have h_succ := lacunaryBracketIdx_add_one_eq_find ha hn
  by_contra! hlt
  exact Nat.find_min (ha n) (by omega) hlt

/-- For a sequence $a : \mathbb{N} \to \mathbb{N}$ unbounded above and $n \ge a_0$, the bracketing
index `PaperLib.Filter.lacunaryBracketIdx` satisfies $n < a_{\kappa_a(n) + 1}$. -/
theorem lt_apply_lacunaryBracketIdx_add_one {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) {n : ℕ}
    (hn : a 0 ≤ n) : n < a (lacunaryBracketIdx ha n + 1) :=
  lacunaryBracketIdx_add_one_eq_find ha hn ▸ Nat.find_spec (ha n)

/-- For a sequence $a : \mathbb{N} \to \mathbb{N}$ unbounded above and $n \ge a_0$, the bracketing
index `PaperLib.Filter.lacunaryBracketIdx` places $n$ in the half-open interval
$[a_{\kappa_a(n)}, a_{\kappa_a(n) + 1})$. -/
theorem lacunaryBracketIdx_spec {a : ℕ → ℕ} (ha : ∀ n, ∃ k, n < a k) {n : ℕ} (hn : a 0 ≤ n) :
    n ∈ Set.Ico (a (lacunaryBracketIdx ha n)) (a (lacunaryBracketIdx ha n + 1)) :=
  ⟨apply_lacunaryBracketIdx_le ha hn, lt_apply_lacunaryBracketIdx_add_one ha hn⟩

/-- For a monotone unbounded sequence $a : \mathbb{N} \to \mathbb{N}$, one has
$\kappa_a(n) \le k$ if and only if $n < a_{k + 1}$. -/
theorem lacunaryBracketIdx_le_iff_of_monotone {a : ℕ → ℕ} (ha_mono : Monotone a)
    (ha : ∀ n, ∃ k, n < a k) {n k : ℕ} :
    lacunaryBracketIdx ha n ≤ k ↔ n < a (k + 1) := by
  dsimp only [lacunaryBracketIdx]
  rw [Nat.sub_le_iff_le_add]
  exact ⟨fun h ↦ (Nat.find_spec (ha n)).trans_le (ha_mono h),
    fun h ↦ Nat.find_min' (ha n) h⟩

/-- Along a strictly increasing unbounded sequence $a : \mathbb{N} \to \mathbb{N}$, the bracketing
index recovers each index: $\kappa_a(a_k) = k$. -/
theorem lacunaryBracketIdx_apply_of_strictMono {a : ℕ → ℕ} (ha_strict : StrictMono a)
    (ha : ∀ n, ∃ k, n < a k) (k : ℕ) :
    lacunaryBracketIdx ha (a k) = k := by
  have hk0 : a 0 ≤ a k := ha_strict.monotone (Nat.zero_le k)
  have hle : lacunaryBracketIdx ha (a k) ≤ k :=
    ha_strict.le_iff_le.mp (apply_lacunaryBracketIdx_le ha hk0)
  have hlt : k < lacunaryBracketIdx ha (a k) + 1 :=
    ha_strict.lt_iff_lt.mp (lt_apply_lacunaryBracketIdx_add_one ha hk0)
  omega

/-- The bracketing index of the identity sequence `id` on $\mathbb{N}$ is the identity. -/
@[simp, grind =]
theorem lacunaryBracketIdx_id (ha : ∀ n : ℕ, ∃ k, n < id k) (n : ℕ) :
    lacunaryBracketIdx ha n = n :=
  lacunaryBracketIdx_apply_of_strictMono strictMono_id ha n

/-- Along integer powers $k \mapsto b^k$ with $b > 1$, $\kappa_{b^\bullet}(b^k) = k$. -/
@[simp, grind =]
theorem lacunaryBracketIdx_pow {b : ℕ} (hb : 1 < b) (ha : ∀ n, ∃ k, n < b ^ k) (k : ℕ) :
    lacunaryBracketIdx ha (b ^ k) = k :=
  lacunaryBracketIdx_apply_of_strictMono (pow_right_strictMono₀ hb) ha k

/-- If $a : \mathbb{N} \to \mathbb{N}$ is monotone and unbounded above, then its bracketing index
`PaperLib.Filter.lacunaryBracketIdx` diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_lacunaryBracketIdx {a : ℕ → ℕ} (ha_mono : Monotone a) (ha : ∀ n, ∃ k, n < a k) :
    Tendsto (lacunaryBracketIdx ha) atTop atTop := by
  refine tendsto_atTop.2 fun K ↦ ?_
  filter_upwards [eventually_ge_atTop (max (a 0) (a K))] with n hn
  have hn0 : a 0 ≤ n := (le_max_left _ _).trans hn
  have hnK : a K ≤ n := (le_max_right _ _).trans hn
  have hlt : a K < a (lacunaryBracketIdx ha n + 1) :=
    lt_of_le_of_lt hnK (lt_apply_lacunaryBracketIdx_add_one ha hn0)
  by_contra! hk
  exact not_le_of_gt hlt (ha_mono (by omega : lacunaryBracketIdx ha n + 1 ≤ K))

end PaperLib.Filter

end LacunaryBracketing

section LacunaryInterpolation

namespace PaperLib.Filter

private lemma unbounded_of_tendsto_atTop {a : ℕ → ℕ} (ha_top : Tendsto a atTop atTop) :
    ∀ n, ∃ k, n < a k := fun n ↦
  (ha_top.eventually (mem_atTop (n + 1))).exists

private lemma isBoundedUnder_nat_div_of_le {R : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) :=
  isBoundedUnder_of ⟨1, fun n ↦ div_le_one_of_le₀ (Nat.cast_le.2 (hR_le n)) (Nat.cast_nonneg n)⟩

private lemma isBoundedUnder_nat_div_ge_zero (R : ℕ → ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) :=
  isBoundedUnder_of ⟨0, fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

private lemma pointwise_upper_div_bound {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) {c : ℝ}
    (hc : 0 ≤ c) (h_lip : ∀ n m, n ≤ m → f n ≤ f m + c * ((m : ℝ) - (n : ℝ))) {a : ℕ → ℕ}
    (ha_mono : Monotone a) {η δ' B : ℝ} (hηδ_nonneg : 0 ≤ 1 + η + δ') {k n : ℕ}
    (hak1 : 1 ≤ a k) (hak_le : a k ≤ n) (hn_lt : n < a (k + 1))
    (hsub_lt : f (a (k + 1)) / (a (k + 1) : ℝ) < B + δ')
    (hrat_lt : (a (k + 1) : ℝ) / (a k : ℝ) < 1 + η + δ') :
    f n / (n : ℝ) ≤ (1 + η + δ') * (B + δ') + c * (η + δ') := by
  have hak_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast hak1
  have hak1_pos : (0 : ℝ) < (a (k + 1) : ℝ) :=
    lt_of_lt_of_le hak_pos (Nat.cast_le.2 (ha_mono (Nat.le_succ k)))
  have hlip_n : f n ≤ f (a (k + 1)) + c * ((a (k + 1) : ℝ) - (a k : ℝ)) := by
    have hstep := h_lip n (a (k + 1)) hn_lt.le
    have hrem : c * ((a (k + 1) : ℝ) - (n : ℝ)) ≤ c * ((a (k + 1) : ℝ) - (a k : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.2 hak_le) _) hc
    linarith
  calc f n / (n : ℝ)
      ≤ f n / (a k : ℝ) :=
        div_le_div_of_nonneg_left (hf_nonneg n) hak_pos (Nat.cast_le.2 hak_le)
    _ ≤ (f (a (k + 1)) + c * ((a (k + 1) : ℝ) - (a k : ℝ))) / (a k : ℝ) :=
        div_le_div_of_nonneg_right hlip_n hak_pos.le
    _ = ((a (k + 1) : ℝ) / (a k : ℝ)) * (f (a (k + 1)) / (a (k + 1) : ℝ)) +
          c * ((a (k + 1) : ℝ) / (a k : ℝ) - 1) := by
        field_simp [hak_pos.ne', hak1_pos.ne']
    _ ≤ (1 + η + δ') * (B + δ') + c * (η + δ') := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (by linarith) hc)
        exact mul_le_mul hrat_lt.le hsub_lt.le
          (div_nonneg (hf_nonneg (a (k + 1))) hak1_pos.le) hηδ_nonneg

private lemma pointwise_lower_div_bound {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) {c : ℝ}
    (hc : 0 ≤ c) (h_lip : ∀ n m, n ≤ m → f n ≤ f m + c * ((m : ℝ) - (n : ℝ))) {b : ℕ → ℕ}
    (hb_mono : Monotone b) {η δ' L' : ℝ} {k n : ℕ}
    (hbk1 : 1 ≤ b k) (hbk_le : b k ≤ n) (hn_lt : n < b (k + 1))
    (hsub_ge : max (L' - δ') 0 ≤ f (b k) / (b k : ℝ))
    (hinv_ge : max (1 / (1 + η) - δ') 0 ≤ (b k : ℝ) / (b (k + 1) : ℝ))
    (hrat_lt : (b (k + 1) : ℝ) / (b k : ℝ) < 1 + η + δ') :
    max (1 / (1 + η) - δ') 0 * max (L' - δ') 0 - c * (η + δ') ≤ f n / (n : ℝ) := by
  have hbk_pos : (0 : ℝ) < (b k : ℝ) := by exact_mod_cast hbk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hbk_pos (Nat.cast_le.2 hbk_le)
  have hbk1_pos : (0 : ℝ) < (b (k + 1) : ℝ) := hn_pos.trans (Nat.cast_lt.2 hn_lt)
  have hlip_n : f (b k) - c * ((b (k + 1) : ℝ) - (b k : ℝ)) ≤ f n := by
    have hstep := h_lip (b k) n hbk_le
    have hrem : c * ((n : ℝ) - (b k : ℝ)) ≤ c * ((b (k + 1) : ℝ) - (b k : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.2 hn_lt.le) _) hc
    linarith
  have hpos_part : ((b k : ℝ) / (b (k + 1) : ℝ)) * (f (b k) / (b k : ℝ)) ≤ f (b k) / (n : ℝ) := by
    have heq : ((b k : ℝ) / (b (k + 1) : ℝ)) * (f (b k) / (b k : ℝ)) =
        f (b k) / (b (k + 1) : ℝ) := by
      field_simp [hbk_pos.ne', hbk1_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (hf_nonneg (b k)) hn_pos (Nat.cast_le.2 hn_lt.le)
  have hneg_part : c * (((b (k + 1) : ℝ) - (b k : ℝ)) / (n : ℝ)) ≤
      c * ((b (k + 1) : ℝ) / (b k : ℝ) - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hdiff_nonneg : 0 ≤ (b (k + 1) : ℝ) - (b k : ℝ) :=
      sub_nonneg.2 (Nat.cast_le.2 (hb_mono (Nat.le_succ k)))
    calc ((b (k + 1) : ℝ) - (b k : ℝ)) / (n : ℝ)
        ≤ ((b (k + 1) : ℝ) - (b k : ℝ)) / (b k : ℝ) :=
          div_le_div_of_nonneg_left hdiff_nonneg hbk_pos (Nat.cast_le.2 hbk_le)
      _ = (b (k + 1) : ℝ) / (b k : ℝ) - 1 := by rw [sub_div, div_self hbk_pos.ne']
  have hdiv_lip : f (b k) / (n : ℝ) - c * (((b (k + 1) : ℝ) - (b k : ℝ)) / (n : ℝ)) ≤
      f n / (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hlip_n hn_pos.le
    rwa [sub_div, mul_div_assoc] at hdiv
  have hprod_ge : max (1 / (1 + η) - δ') 0 * max (L' - δ') 0 ≤
      ((b k : ℝ) / (b (k + 1) : ℝ)) * (f (b k) / (b k : ℝ)) :=
    mul_le_mul hinv_ge hsub_ge (le_max_right _ _) (div_nonneg (Nat.cast_nonneg _) hbk1_pos.le)
  have herr_le : c * ((b (k + 1) : ℝ) / (b k : ℝ) - 1) ≤ c * (η + δ') :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  linarith

/-- Upper coarse-Lipschitz lacunary interpolation for real sequences: let
$f : \mathbb{N} \to \mathbb{R}$ be non-negative with $n \mapsto f(n) / n$ bounded above along
`Filter.atTop`, and suppose $f(n) \le f(m) + c(m - n)$ for all $n \le m$ with $c \ge 0$. If
$a : \mathbb{N} \to \mathbb{N}$ is monotone, diverges to $+\infty$, satisfies
$\lim_{k \to \infty} a_{k + 1} / a_k = 1 + \eta$ with $\eta > 0$, and satisfies
$\limsup_{k \to \infty} f(a_k) / a_k \le B$, then
$\limsup_{n \to \infty} f(n) / n \le (1 + \eta) B + c \eta$. -/
theorem limsup_div_le_of_lacunary_of_isBoundedUnder {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f n / (n : ℝ))) {c : ℝ} (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → f n ≤ f m + c * ((m : ℝ) - (n : ℝ)))
    {a : ℕ → ℕ} (ha_mono : Monotone a) (ha_top : Tendsto a atTop atTop) {η : ℝ} (hη : 0 < η)
    (ha_rat : Tendsto (fun k : ℕ ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 (1 + η)))
    {B : ℝ} (h_sub : limsup (fun k : ℕ ↦ f (a k) / (a k : ℝ)) atTop ≤ B) :
    limsup (fun n : ℕ ↦ f n / (n : ℝ)) atTop ≤ (1 + η) * B + c * η := by
  -- Step 1: Establish boundedness/coboundedness along `atTop` and along the subsequence.
  have ha_ex := unbounded_of_tendsto_atTop ha_top
  rcases hf_bdd with ⟨M, hM⟩
  have hsub_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ f (a k) / (a k : ℝ)) :=
    isBoundedUnder_of_eventually_le (ha_top.eventually (eventually_map.1 hM))
  have hfull_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f n / (n : ℝ)) :=
    (isBoundedUnder_of ⟨0, fun n ↦ div_nonneg (hf_nonneg n) (Nat.cast_nonneg n)⟩)
      |>.isCoboundedUnder_le
  -- Step 2: Obtain the quantitative `(δ' = (m + 1)⁻¹)`-slack limsup bound via bracketing.
  have hstep : ∀ m : ℕ,
      limsup (fun n : ℕ ↦ f n / (n : ℝ)) atTop ≤
        (1 + η + 1 / ((m : ℝ) + 1)) * (B + 1 / ((m : ℝ) + 1)) +
          c * (η + 1 / ((m : ℝ) + 1)) := by
    intro m
    let δ' : ℝ := 1 / ((m : ℝ) + 1)
    have hδ' : 0 < δ' := by positivity
    have hev_k : ∀ᶠ k : ℕ in atTop,
        1 ≤ a k ∧ f (a (k + 1)) / (a (k + 1) : ℝ) < B + δ' ∧
          (a (k + 1) : ℝ) / (a k : ℝ) < 1 + η + δ' := by
      have hsub_lt : ∀ᶠ k : ℕ in atTop, f (a k) / (a k : ℝ) < B + δ' :=
        eventually_lt_of_limsup_lt (lt_of_le_of_lt h_sub (by linarith)) hsub_bdd
      filter_upwards [ha_top.eventually (mem_atTop 1),
        (tendsto_add_atTop_nat 1).eventually hsub_lt,
        ha_rat.eventually (Iio_mem_nhds (by linarith : 1 + η < 1 + η + δ'))]
        with k hk1 hsub_succ hrat
      exact ⟨hk1, hsub_succ, hrat⟩
    refine limsup_le_of_le hfull_cobdd ?_
    filter_upwards [eventually_ge_atTop (a 0),
      (tendsto_lacunaryBracketIdx ha_mono ha_ex).eventually hev_k]
      with n hn0 ⟨hak1, hsub_lt, hrat_lt⟩
    obtain ⟨hak_le, hn_lt⟩ := lacunaryBracketIdx_spec ha_ex hn0
    exact pointwise_upper_div_bound hf_nonneg hc h_lip ha_mono (by linarith) hak1 hak_le hn_lt
      hsub_lt hrat_lt
  -- Step 3: Pass `m → ∞` (`δ' → 0`).
  have h_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_rhs : Tendsto
      (fun m : ℕ ↦ (1 + η + 1 / ((m : ℝ) + 1)) * (B + 1 / ((m : ℝ) + 1)) +
        c * (η + 1 / ((m : ℝ) + 1))) atTop (𝓝 ((1 + η) * B + c * η)) := by
    simpa only [add_zero] using
      (((tendsto_const_nhds (x := 1 + η)).add h_inv).mul
        ((tendsto_const_nhds (x := B)).add h_inv)).add
        ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := η)).add h_inv))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs hstep

/-- Lower coarse-Lipschitz lacunary interpolation for real sequences: let
$f : \mathbb{N} \to \mathbb{R}$ be non-negative with $n \mapsto f(n) / n$ bounded above along
`Filter.atTop`, and suppose $f(n) \le f(m) + c(m - n)$ for all $n \le m$ with $c \ge 0$. If
$b : \mathbb{N} \to \mathbb{N}$ is monotone, diverges to $+\infty$, satisfies
$\lim_{k \to \infty} b_{k + 1} / b_k = 1 + \eta$ with $\eta > 0$, and satisfies
$L \le \liminf_{k \to \infty} f(b_k) / b_k$, then
$L / (1 + \eta) - c \eta \le \liminf_{n \to \infty} f(n) / n$. -/
theorem le_liminf_div_of_lacunary_of_isBoundedUnder {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ f n / (n : ℝ))) {c : ℝ} (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → f n ≤ f m + c * ((m : ℝ) - (n : ℝ)))
    {b : ℕ → ℕ} (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop) {η : ℝ} (hη : 0 < η)
    (hb_rat : Tendsto (fun k : ℕ ↦ (b (k + 1) : ℝ) / (b k : ℝ)) atTop (𝓝 (1 + η)))
    {L : ℝ} (h_sub : L ≤ liminf (fun k : ℕ ↦ f (b k) / (b k : ℝ)) atTop) :
    L / (1 + η) - c * η ≤ liminf (fun n : ℕ ↦ f n / (n : ℝ)) atTop := by
  -- Step 1: Truncate `L` below at `0` and record boundedness, coboundedness, and `bₖ / b_{k+1}`.
  have hb_ex := unbounded_of_tendsto_atTop hb_top
  have hfull_cobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ f n / (n : ℝ)) :=
    hf_bdd.isCoboundedUnder_ge
  rcases hf_bdd with ⟨M, hM⟩
  have hsub_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ f (b k) / (b k : ℝ)) :=
    isBoundedUnder_of ⟨0, fun k ↦ div_nonneg (hf_nonneg (b k)) (Nat.cast_nonneg (b k))⟩
  have hsub_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ f (b k) / (b k : ℝ)) :=
    (isBoundedUnder_of_eventually_le
      (f := atTop) (u := fun k : ℕ ↦ f (b k) / (b k : ℝ))
      (hb_top.eventually (eventually_map.1 hM))).isCoboundedUnder_ge
  have h0_sub : 0 ≤ liminf (fun k : ℕ ↦ f (b k) / (b k : ℝ)) atTop :=
    le_liminf_of_le hsub_cobdd_ge
      (Eventually.of_forall fun k ↦ div_nonneg (hf_nonneg (b k)) (Nat.cast_nonneg (b k)))
  let L' := max L 0
  have hL'_nonneg : 0 ≤ L' := le_max_right L 0
  have hL'_sub : L' ≤ liminf (fun k : ℕ ↦ f (b k) / (b k : ℝ)) atTop := max_le h_sub h0_sub
  have hb_inv : Tendsto (fun k : ℕ ↦ (b k : ℝ) / (b (k + 1) : ℝ)) atTop (𝓝 (1 / (1 + η))) := by
    have hinv := hb_rat.inv₀ (by linarith : 1 + η ≠ 0)
    rw [← one_div] at hinv
    exact hinv.congr fun k ↦ inv_div _ _
  -- Step 2: Obtain the quantitative `(δ' = (m + 1)⁻¹)`-slack liminf bound via bracketing.
  have hstep : ∀ m : ℕ,
      max (1 / (1 + η) - 1 / ((m : ℝ) + 1)) 0 * max (L' - 1 / ((m : ℝ) + 1)) 0 -
          c * (η + 1 / ((m : ℝ) + 1)) ≤
        liminf (fun n : ℕ ↦ f n / (n : ℝ)) atTop := by
    intro m
    let δ' : ℝ := 1 / ((m : ℝ) + 1)
    have hδ' : 0 < δ' := by positivity
    have hev_k : ∀ᶠ k : ℕ in atTop,
        1 ≤ b k ∧ max (L' - δ') 0 ≤ f (b k) / (b k : ℝ) ∧
          max (1 / (1 + η) - δ') 0 ≤ (b k : ℝ) / (b (k + 1) : ℝ) ∧
          (b (k + 1) : ℝ) / (b k : ℝ) < 1 + η + δ' := by
      have hsub_gt : ∀ᶠ k : ℕ in atTop, L' - δ' < f (b k) / (b k : ℝ) :=
        eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith) hL'_sub) hsub_bdd_ge
      have hinv_gt : ∀ᶠ k : ℕ in atTop, 1 / (1 + η) - δ' < (b k : ℝ) / (b (k + 1) : ℝ) :=
        hb_inv.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [hb_top.eventually (mem_atTop 1), hsub_gt, hinv_gt,
        hb_rat.eventually (Iio_mem_nhds (by linarith : 1 + η < 1 + η + δ'))]
        with k hbk1 hsub_lo hinv_lo hrat
      exact ⟨hbk1, max_le hsub_lo.le (div_nonneg (hf_nonneg (b k)) (Nat.cast_nonneg (b k))),
        max_le hinv_lo.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), hrat⟩
    refine le_liminf_of_le hfull_cobdd ?_
    filter_upwards [eventually_ge_atTop (b 0),
      (tendsto_lacunaryBracketIdx hb_mono hb_ex).eventually hev_k]
      with n hn0 ⟨hbk1, hsub_ge, hinv_ge, hrat_lt⟩
    obtain ⟨hbk_le, hn_lt⟩ := lacunaryBracketIdx_spec hb_ex hn0
    exact pointwise_lower_div_bound hf_nonneg hc h_lip hb_mono hbk1 hbk_le hn_lt
      hsub_ge hinv_ge hrat_lt
  -- Step 3: Pass `m → ∞` (`δ' → 0`) and compare `L ≤ L'`.
  have h_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_lhs : Tendsto
      (fun m : ℕ ↦ max (1 / (1 + η) - 1 / ((m : ℝ) + 1)) 0 * max (L' - 1 / ((m : ℝ) + 1)) 0 -
        c * (η + 1 / ((m : ℝ) + 1)))
      atTop (𝓝 ((1 / (1 + η)) * L' - c * η)) := by
    have hlim : Tendsto
        (fun m : ℕ ↦ max (1 / (1 + η) - 1 / ((m : ℝ) + 1)) 0 *
          max (L' - 1 / ((m : ℝ) + 1)) 0 - c * (η + 1 / ((m : ℝ) + 1)))
        atTop (𝓝 (max (1 / (1 + η) - 0) 0 * max (L' - 0) 0 - c * (η + 0))) :=
      (((tendsto_const_nhds.sub h_inv).max tendsto_const_nhds).mul
        ((tendsto_const_nhds.sub h_inv).max tendsto_const_nhds)).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.add h_inv))
    rwa [sub_zero, max_eq_left (by positivity), sub_zero, max_eq_left hL'_nonneg, add_zero] at hlim
  have hlim_le := le_of_tendsto_of_tendsto' h_lhs tendsto_const_nhds hstep
  have hL_le : L / (1 + η) ≤ (1 / (1 + η)) * L' := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_max_left L 0) (by linarith)
  linarith

/-- Upper coarse-Lipschitz lacunary interpolation: let $R : \mathbb{N} \to \mathbb{N}$ satisfy
$R_n \le n$ for all $n$ and $R_n \le R_m + c(m - n)$ for all $n \le m$ with $c \ge 0$. If
$a : \mathbb{N} \to \mathbb{N}$ is monotone, diverges to $+\infty$, satisfies
$\lim_{k \to \infty} a_{k + 1} / a_k = 1 + \eta$ with $\eta > 0$, and satisfies
$\limsup_{k \to \infty} R_{a_k} / a_k \le B$, then
$\limsup_{n \to \infty} R_n / n \le (1 + \eta) B + c \eta$. -/
theorem limsup_div_le_of_lacunary {R a : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + c * ((m : ℝ) - (n : ℝ)))
    (ha_mono : Monotone a) (ha_top : Tendsto a atTop atTop) {η : ℝ} (hη : 0 < η)
    (ha_rat : Tendsto (fun k : ℕ ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 (1 + η)))
    {B : ℝ} (h_sub : limsup (fun k : ℕ ↦ (R (a k) : ℝ) / (a k : ℝ)) atTop ≤ B) :
    limsup (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop ≤ (1 + η) * B + c * η :=
  limsup_div_le_of_lacunary_of_isBoundedUnder (fun n ↦ Nat.cast_nonneg (R n))
    (isBoundedUnder_nat_div_of_le hR_le) hc h_lip ha_mono ha_top hη ha_rat h_sub

/-- Lower coarse-Lipschitz lacunary interpolation: let $R : \mathbb{N} \to \mathbb{N}$ satisfy
$R_n \le n$ for all $n$ and $R_n \le R_m + c(m - n)$ for all $n \le m$ with $c \ge 0$. If
$b : \mathbb{N} \to \mathbb{N}$ is monotone, diverges to $+\infty$, satisfies
$\lim_{k \to \infty} b_{k + 1} / b_k = 1 + \eta$ with $\eta > 0$, and satisfies
$L \le \liminf_{k \to \infty} R_{b_k} / b_k$, then
$L / (1 + \eta) - c \eta \le \liminf_{n \to \infty} R_n / n$. -/
theorem le_liminf_div_of_lacunary {R b : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + c * ((m : ℝ) - (n : ℝ)))
    (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop) {η : ℝ} (hη : 0 < η)
    (hb_rat : Tendsto (fun k : ℕ ↦ (b (k + 1) : ℝ) / (b k : ℝ)) atTop (𝓝 (1 + η)))
    {L : ℝ} (h_sub : L ≤ liminf (fun k : ℕ ↦ (R (b k) : ℝ) / (b k : ℝ)) atTop) :
    L / (1 + η) - c * η ≤ liminf (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop :=
  le_liminf_div_of_lacunary_of_isBoundedUnder (fun n ↦ Nat.cast_nonneg (R n))
    (isBoundedUnder_nat_div_of_le hR_le) hc h_lip hb_mono hb_top hη hb_rat h_sub

/-- Exact upper ratio transfer across arbitrarily fine $(1 + \eta)$-lacunary subsequences: let
$R : \mathbb{N} \to \mathbb{N}$ satisfy $R_n \le n$ and $R_n \le R_m + c(m - n)$ for all
$n \le m$ with $c \ge 0$. If for every $\eta > 0$ there exists a monotone sequence
$a : \mathbb{N} \to \mathbb{N}$ diverging to $+\infty$ with
$\lim_{k \to \infty} a_{k + 1} / a_k = 1 + \eta$ and
$\limsup_{k \to \infty} R_{a_k} / a_k \le B + \eta$, then
$\limsup_{n \to \infty} R_n / n \le B$. -/
theorem limsup_div_le_of_forall_pos_lacunary {R : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) {c : ℝ}
    (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + c * ((m : ℝ) - (n : ℝ))) {B : ℝ}
    (h_lac : ∀ η : ℝ, 0 < η → ∃ a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 (1 + η)) ∧
      limsup (fun k : ℕ ↦ (R (a k) : ℝ) / (a k : ℝ)) atTop ≤ B + η) :
    limsup (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop ≤ B := by
  have hstep : ∀ m : ℕ, limsup (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop ≤
      (1 + 1 / ((m : ℝ) + 1)) * (B + 1 / ((m : ℝ) + 1)) + c * (1 / ((m : ℝ) + 1)) := fun m ↦ by
    obtain ⟨a, ha_mono, ha_top, ha_rat, h_sub⟩ := h_lac (1 / ((m : ℝ) + 1)) (by positivity)
    exact limsup_div_le_of_lacunary hR_le hc h_lip ha_mono ha_top (by positivity) ha_rat h_sub
  have h_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_rhs : Tendsto
      (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * (B + 1 / ((m : ℝ) + 1)) +
        c * (1 / ((m : ℝ) + 1))) atTop (𝓝 B) := by
    simpa only [add_zero, one_mul, mul_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add h_inv).mul
        ((tendsto_const_nhds (x := B)).add h_inv)).add
        ((tendsto_const_nhds (x := c)).mul h_inv)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs hstep

/-- Exact lower ratio transfer across arbitrarily fine $(1 + \eta)$-lacunary subsequences: let
$R : \mathbb{N} \to \mathbb{N}$ satisfy $R_n \le n$ and $R_n \le R_m + c(m - n)$ for all
$n \le m$ with $c \ge 0$. If for every $\eta > 0$ there exists a monotone sequence
$b : \mathbb{N} \to \mathbb{N}$ diverging to $+\infty$ with
$\lim_{k \to \infty} b_{k + 1} / b_k = 1 + \eta$ and
$L - \eta \le \liminf_{k \to \infty} R_{b_k} / b_k$, then
$L \le \liminf_{n \to \infty} R_n / n$. -/
theorem le_liminf_div_of_forall_pos_lacunary {R : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) {c : ℝ}
    (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + c * ((m : ℝ) - (n : ℝ))) {L : ℝ}
    (h_lac : ∀ η : ℝ, 0 < η → ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (b (k + 1) : ℝ) / (b k : ℝ)) atTop (𝓝 (1 + η)) ∧
      L - η ≤ liminf (fun k : ℕ ↦ (R (b k) : ℝ) / (b k : ℝ)) atTop) :
    L ≤ liminf (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop := by
  have hstep : ∀ m : ℕ,
      (L - 1 / ((m : ℝ) + 1)) / (1 + 1 / ((m : ℝ) + 1)) - c * (1 / ((m : ℝ) + 1)) ≤
        liminf (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop := fun m ↦ by
    obtain ⟨b, hb_mono, hb_top, hb_rat, h_sub⟩ := h_lac (1 / ((m : ℝ) + 1)) (by positivity)
    exact le_liminf_div_of_lacunary hR_le hc h_lip hb_mono hb_top (by positivity) hb_rat h_sub
  have h_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_lhs : Tendsto
      (fun m : ℕ ↦ (L - 1 / ((m : ℝ) + 1)) / (1 + 1 / ((m : ℝ) + 1)) -
        c * (1 / ((m : ℝ) + 1))) atTop (𝓝 L) := by
    simpa only [sub_zero, add_zero, div_one, mul_zero, Pi.div_apply] using
      (((tendsto_const_nhds (x := L)).sub h_inv).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h_inv) (by norm_num)).sub
        ((tendsto_const_nhds (x := c)).mul h_inv)
  exact le_of_tendsto_of_tendsto' h_lhs tendsto_const_nhds hstep

/-- Two-sided limit transfer across arbitrarily fine $(1 + \eta)$-lacunary subsequences: let
$R : \mathbb{N} \to \mathbb{N}$ satisfy $R_n \le n$ and $R_n \le R_m + c(m - n)$ for all
$n \le m$ with $c \ge 0$. If for every $\eta > 0$ there exists a monotone sequence
$a : \mathbb{N} \to \mathbb{N}$ diverging to $+\infty$ with
$\lim_{k \to \infty} a_{k + 1} / a_k = 1 + \eta$ and $\lim_{k \to \infty} R_{a_k} / a_k = L$,
then $\lim_{n \to \infty} R_n / n = L$. -/
theorem tendsto_div_of_forall_pos_lacunary {R : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) {c : ℝ}
    (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + c * ((m : ℝ) - (n : ℝ))) {L : ℝ}
    (h_lac : ∀ η : ℝ, 0 < η → ∃ a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧
      Tendsto (fun k : ℕ ↦ (a (k + 1) : ℝ) / (a k : ℝ)) atTop (𝓝 (1 + η)) ∧
      Tendsto (fun k : ℕ ↦ (R (a k) : ℝ) / (a k : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
  have h_sup : limsup (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop ≤ L :=
    limsup_div_le_of_forall_pos_lacunary hR_le hc h_lip fun η hη ↦ by
      obtain ⟨a, ha_mono, ha_top, ha_rat, ha_lim⟩ := h_lac η hη
      exact ⟨a, ha_mono, ha_top, ha_rat, ha_lim.limsup_eq.le.trans (by linarith)⟩
  have h_inf : L ≤ liminf (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop :=
    le_liminf_div_of_forall_pos_lacunary hR_le hc h_lip fun η hη ↦ by
      obtain ⟨a, ha_mono, ha_top, ha_rat, ha_lim⟩ := h_lac η hη
      exact ⟨a, ha_mono, ha_top, ha_rat, (by linarith : L - η ≤ L).trans ha_lim.liminf_eq.ge⟩
  exact tendsto_of_le_liminf_of_limsup_le h_inf h_sup
    (isBoundedUnder_nat_div_of_le hR_le) (isBoundedUnder_nat_div_ge_zero R)

/-- Limit transfer from geometric-floor subsequences: let $R : \mathbb{N} \to \mathbb{N}$ satisfy
$R_n \le n$ and $R_n \le R_m + c(m - n)$ for all $n \le m$ with $c \ge 0$. If
$\lim_{k \to \infty} R_{\lfloor (1 + \eta)^k \rfloor} / \lfloor (1 + \eta)^k \rfloor = L$ for
every $\eta > 0$, then $\lim_{n \to \infty} R_n / n = L$. -/
theorem tendsto_div_of_tendsto_floor_pow {R : ℕ → ℕ} (hR_le : ∀ n, R n ≤ n) {c : ℝ}
    (hc : 0 ≤ c)
    (h_lip : ∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + c * ((m : ℝ) - (n : ℝ))) {L : ℝ}
    (h_floor : ∀ η : ℝ, 0 < η →
      Tendsto (fun k : ℕ ↦ (R ⌊(1 + η) ^ k⌋₊ : ℝ) / (⌊(1 + η) ^ k⌋₊ : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop (𝓝 L) := by
  refine tendsto_div_of_forall_pos_lacunary hR_le hc h_lip fun η hη ↦ ?_
  have hc1 : 1 < 1 + η := by linarith
  have ha_mono : Monotone (fun k : ℕ ↦ ⌊(1 + η) ^ k⌋₊) := fun _ _ hk ↦ by
    simpa only [one_mul, rpow_natCast] using monotone_floor_rpow hc1.le zero_le_one hk
  have ha_top : Tendsto (fun k : ℕ ↦ ⌊(1 + η) ^ k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hc1)
  exact ⟨fun k : ℕ ↦ ⌊(1 + η) ^ k⌋₊, ha_mono, ha_top, tendsto_floor_pow_succ_div hc1,
    h_floor η hη⟩

end PaperLib.Filter

end LacunaryInterpolation

section LacunaryWitnesses

namespace PaperLib.Filter

example :
    ∃ ha : ∀ n : ℕ, ∃ k : ℕ, n < 2 ^ k,
      lacunaryBracketIdx ha 0 = 0 ∧ lacunaryBracketIdx ha 5 = 2 := by
  have ha : ∀ n : ℕ, ∃ k : ℕ, n < 2 ^ k := fun n ↦ ⟨n, n.lt_two_pow_self⟩
  refine ⟨ha, ?_, ?_⟩
  · exact (lacunaryBracketIdx_eq_zero_iff ha).mpr (Or.inl (by norm_num))
  · refine le_antisymm ?_ ?_
    · rw [lacunaryBracketIdx_le_iff_of_monotone (pow_right_strictMono₀ Nat.one_lt_two).monotone]
      norm_num
    · have h4 : lacunaryBracketIdx ha (2 ^ 2) ≤ lacunaryBracketIdx ha 5 :=
        monotone_lacunaryBracketIdx ha (by norm_num)
      rwa [lacunaryBracketIdx_pow Nat.one_lt_two ha 2] at h4

/-- Non-monotone example with coarse-Lipschitz constant $c = 1$:
$R_n = \lfloor n / 2 \rfloor - (n \bmod 2)$ is not monotone, satisfies $R_n \le n$ and
$R_n \le R_m + (m - n)$ for $n \le m$, and converges after normalization to $1 / 2$. -/
theorem exists_not_monotone_tendsto_div_half :
    ∃ R : ℕ → ℕ, ¬ Monotone R ∧ (∀ n, R n ≤ n) ∧
      (∀ n m, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + 1 * ((m : ℝ) - (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  let R : ℕ → ℕ := fun n ↦ n / 2 - n % 2
  have hnot_mono : ¬ Monotone R := fun hmono ↦ by
    have h23 : R 2 ≤ R 3 := hmono (by decide : 2 ≤ 3)
    dsimp only [R] at h23
    omega
  have hle_id : ∀ n : ℕ, R n ≤ n := fun n ↦ by dsimp only [R]; omega
  have hlip : ∀ n m : ℕ, n ≤ m → (R n : ℝ) ≤ (R m : ℝ) + 1 * ((m : ℝ) - (n : ℝ)) :=
    fun n m hnm ↦ by
      have hcast : ((n / 2 - n % 2 + n : ℕ) : ℝ) ≤ ((m / 2 - m % 2 + m : ℕ) : ℝ) :=
        Nat.cast_le.2 (by omega)
      push_cast at hcast
      dsimp only [R]
      linarith
  refine ⟨R, hnot_mono, hle_id, hlip,
    tendsto_div_of_tendsto_floor_pow hle_id zero_le_one hlip fun η hη ↦ ?_⟩
  let a : ℕ → ℕ := fun k ↦ ⌊(1 + η) ^ k⌋₊
  have ha_top : Tendsto a atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  have ha_cast_top : Tendsto (fun k : ℕ ↦ (a k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha_top
  have h_lo : Tendsto (fun k : ℕ ↦ (1 : ℝ) / 2 - 3 / (2 * (a k : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h_zero : Tendsto (fun k : ℕ ↦ 3 / (2 * (a k : ℝ))) atTop (𝓝 0) := by
      have htwo := ha_cast_top.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2)
      have hmul := (tendsto_const_nhds (x := (3 : ℝ))).mul htwo.inv_tendsto_atTop
      simpa only [mul_zero, div_eq_mul_inv, Pi.inv_apply] using hmul
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub h_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [ha_top.eventually (eventually_ge_atTop 1)] with k hk
    have hak_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast hk
    have hcast : (a k : ℝ) ≤ ((2 * (a k / 2 - a k % 2) + 3 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    push_cast at hcast
    have hlhs : (1 : ℝ) / 2 - 3 / (2 * (a k : ℝ)) = ((a k : ℝ) - 3) / (2 * (a k : ℝ)) := by
      field_simp [hak_pos.ne']
    dsimp only [R]
    rw [hlhs, div_le_div_iff₀ (mul_pos zero_lt_two hak_pos) hak_pos]
    nlinarith
  · filter_upwards [ha_top.eventually (eventually_ge_atTop 1)] with k hk
    have hak_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast hk
    have hcast : ((2 * (a k / 2 - a k % 2) : ℕ) : ℝ) ≤ (a k : ℝ) := Nat.cast_le.2 (by omega)
    push_cast at hcast
    dsimp only [R]
    rw [div_le_div_iff₀ hak_pos zero_lt_two]
    linarith

/-- Counterexample showing that the coarse-Lipschitz hypothesis in
`PaperLib.Filter.limsup_div_le_of_lacunary` cannot be omitted: there exists
$R : \mathbb{N} \to \mathbb{N}$ with $R_n \le n$ vanishing along $k \mapsto 2^k$ such that
$R_n / n$ fails to converge to $0$. -/
theorem exists_tendsto_lacunary_pow_two_not_tendsto_div :
    ∃ R : ℕ → ℕ, (∀ n, R n ≤ n) ∧
      Tendsto (fun k : ℕ ↦ (R (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ (R n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  classical
  let R : ℕ → ℕ := fun n ↦ if ∃ k : ℕ, n = 2 ^ k then 0 else n
  refine ⟨R, fun n ↦ ?_, ?_, ?_⟩
  · dsimp only [R]; split_ifs <;> omega
  · have hzero : (fun k : ℕ ↦ (R (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ)) = fun _ ↦ 0 :=
      funext fun k ↦ by
        have hex : ∃ m : ℕ, 2 ^ k = 2 ^ m := ⟨k, rfl⟩
        dsimp only [R]
        rw [ite_eq_left_iff.2 fun h ↦ absurd hex h, Nat.cast_zero, zero_div]
    rw [hzero]
    exact tendsto_const_nhds
  · intro htend
    have hsub_idx : Tendsto (fun k : ℕ ↦ 2 ^ (k + 1) + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp
        ((tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two).comp (tendsto_add_atTop_nat 1))
    have hsub := htend.comp hsub_idx
    have hone : ∀ᶠ k : ℕ in atTop,
        (R (2 ^ (k + 1) + 1) : ℝ) / ((2 ^ (k + 1) + 1 : ℕ) : ℝ) = 1 := by
      filter_upwards with k
      have hnot_pow : ¬ ∃ m : ℕ, 2 ^ (k + 1) + 1 = 2 ^ m := by
        rintro ⟨m, hm⟩
        rcases le_or_gt m (k + 1) with hle | hgt
        · have hlow : 2 ^ m ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right zero_lt_two hle
          omega
        · have hhi : 2 ^ (k + 2) ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hgt
          have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          have htwo : 2 ≤ 2 ^ (k + 1) :=
            Nat.pow_le_pow_right zero_lt_two (Nat.succ_le_succ (Nat.zero_le k))
          omega
      have hpos : ((2 ^ (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [Function.comp_def, R]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot_pow, div_self hpos]
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hsub (tendsto_const_nhds.congr'
      (hone.mono fun _ hk ↦ hk.symm))
    norm_num at h01

end PaperLib.Filter

end LacunaryWitnesses
