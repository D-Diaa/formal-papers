/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ruban $p$-adic Fractional Norm and Modular Inverse Truncations

This module develops the Ruban $p$-adic fractional norm and modular inverse truncations on the
$p$-adic integers $\mathbb{Z}_p$ under standard Lean axioms:

* the $p$-adic unit set `PaperLib.PadicInt.unitSet` ($U_p = \mathbb{Z}_p \setminus p\mathbb{Z}_p$),
  its equivalence with `IsUnit`, unit group membership, and unit-norm characterization
  $\|\alpha\|_p = 1$;
* uniqueness and elementary evaluations of canonical $p$-adic truncations `PadicInt.appr`;
* the Ruban series `PaperLib.PadicInt.rubanSeries`
  ($\rho_p(\beta) = \sum_{j=0}^\infty d_j(\beta) p^{-(j+1)}$) and Ruban $p$-adic fractional norm
  `PaperLib.PadicInt.fracNorm`
  ($\|\beta\|_{\mathrm{frac}, p} = \min(\rho_p(\beta), 1 - \rho_p(\beta))$),
  with unconditional summability, range bounds $0 \le \rho_p(\beta) \le 1$ and
  $0 \le \|\beta\|_{\mathrm{frac}, p} \le 1/2$, special values at $0, -1, 1$, and congruence bounds
  $\|\beta\|_{\mathrm{frac}, p} \le p^{-(n+1)}$ when $\beta \equiv -1 \pmod{p^{n+1}\mathbb{Z}_p}$;
* modular inverse truncations `PaperLib.PadicInt.invAppr`
  ($u_n(\alpha) = \mathrm{appr}_{n+1}(-\alpha^{-1})$ for $\alpha \in U_p$), coprimality
  $\gcd(u_n(\alpha), p^{n+1}) = 1$, and the multiplicative unit approximation bound
  $\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} < l^{-\tau}$ for $1 \le l \le p^K$ congruent to
  $u_{\lceil \tau K \rceil_+}(\alpha) \pmod{p^{\lceil \tau K \rceil_+ + 1}}$.

## Main definitions

- `PaperLib.PadicInt.unitSet`
- `PaperLib.PadicInt.rubanSeries`
- `PaperLib.PadicInt.fracNorm`
- `PaperLib.PadicInt.invAppr`

## Main results

- `PaperLib.PadicInt.mem_unitSet_iff_isUnit`, `PaperLib.PadicInt.mem_unitSet_iff_norm_eq_one`
- `PaperLib.PadicInt.appr_eq_of_lt_of_sub_mem_span`, `PaperLib.PadicInt.appr_natCast_of_lt`,
  `PaperLib.PadicInt.appr_neg_one`
- `PaperLib.PadicInt.summable_rubanSeriesTerm`, `PaperLib.PadicInt.rubanSeries_le_one`,
  `PaperLib.PadicInt.fracNorm_le_one_half`
- `PaperLib.PadicInt.fracNorm_le_one_div_pow_of_sub_neg_one_mem_span`,
  `PaperLib.PadicInt.fracNorm_le_zpow_neg_of_dvd_add_one`
- `PaperLib.PadicInt.invAppr_mul_sub_neg_one_mem_span`,
  `PaperLib.PadicInt.coprime_invAppr_pow_of_mem_unitSet`,
  `PaperLib.PadicInt.fracNorm_natCast_mul_lt_rpow_neg_of_modEq_invAppr`

## References

- A. A. Ruban, *Certain metric properties of the $p$-adic numbers*, *Sibirsk. Mat. Ž.* **11**
  (1970), 222–227.
- N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Graduate Texts in
  Mathematics **58**, Springer, New York, 1977, DOI: `10.1007/978-1-4684-0047-2`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, DOI: `10.1017/cbo9780511618314`.
-/

public section

open Finset

namespace PaperLib.PadicInt

section PadicFractionalNorm

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The set $U_p := \mathbb{Z}_p \setminus p\mathbb{Z}_p$ of $p$-adic units in $\mathbb{Z}_p$,
defined as the complement of the principal ideal $(p) \subset \mathbb{Z}_p$. -/
noncomputable def unitSet : Set ℤ_[p] := (Ideal.span {(p : ℤ_[p])} : Set ℤ_[p])ᶜ

variable (p) in
/-- Definitional unfolding of `PaperLib.PadicInt.unitSet`. -/
theorem unitSet_def : unitSet p = (Ideal.span {(p : ℤ_[p])} : Set ℤ_[p])ᶜ := by rfl

/-- Membership in `PaperLib.PadicInt.unitSet` holds iff $p$ does not divide $\alpha$ in
$\mathbb{Z}_p$. -/
@[simp, grind =]
theorem mem_unitSet_iff {α : ℤ_[p]} : α ∈ unitSet p ↔ ¬ (p : ℤ_[p]) ∣ α := by
  rw [unitSet_def, Set.mem_compl_iff, SetLike.mem_coe, Ideal.mem_span_singleton]

/-- Membership in `PaperLib.PadicInt.unitSet` holds iff $\alpha \notin p\mathbb{Z}_p$. -/
theorem mem_unitSet_iff_notMem_span {α : ℤ_[p]} :
    α ∈ unitSet p ↔ α ∉ Ideal.span {(p : ℤ_[p])} := by
  rw [unitSet_def, Set.mem_compl_iff, SetLike.mem_coe]

/-- Membership in `PaperLib.PadicInt.unitSet` holds iff $\alpha$ is a unit of $\mathbb{Z}_p$. -/
theorem mem_unitSet_iff_isUnit {α : ℤ_[p]} : α ∈ unitSet p ↔ IsUnit α := by
  rw [mem_unitSet_iff, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]

/-- Membership in `PaperLib.PadicInt.unitSet` holds iff $\|\alpha\|_p = 1$. -/
theorem mem_unitSet_iff_norm_eq_one {α : ℤ_[p]} : α ∈ unitSet p ↔ ‖α‖ = 1 := by
  rw [mem_unitSet_iff_isUnit, PadicInt.isUnit_iff]

variable (p) in
/-- `PaperLib.PadicInt.unitSet` coincides with the image of $\mathbb{Z}_p^\times$ in
$\mathbb{Z}_p$. -/
theorem unitSet_eq_range_units_val : unitSet p = Set.range (Units.val : ℤ_[p]ˣ → ℤ_[p]) := by
  ext α; exact mem_unitSet_iff_isUnit

/-- Multiplicative identity witness: $1 \in U_p$. -/
theorem one_mem_unitSet : (1 : ℤ_[p]) ∈ unitSet p := mem_unitSet_iff_isUnit.mpr isUnit_one

/-- Additive inverse witness: $-1 \in U_p$. -/
theorem neg_one_mem_unitSet : (-1 : ℤ_[p]) ∈ unitSet p := mem_unitSet_iff_isUnit.mpr isUnit_one.neg

/-- Non-unit witness: $0 \notin U_p$. -/
theorem zero_notMem_unitSet : (0 : ℤ_[p]) ∉ unitSet p := by simp

/-- Uniformizer non-unit witness: $p \notin U_p$. -/
theorem natCast_p_notMem_unitSet : (p : ℤ_[p]) ∉ unitSet p := by simp

/-- Uniqueness of the $N$-th canonical truncation `PadicInt.appr`: any natural number $k < p^N$
satisfying $\beta - k \in p^N \mathbb{Z}_p$ equals $\mathrm{appr}_N(\beta)$. -/
theorem appr_eq_of_lt_of_sub_mem_span {β : ℤ_[p]} {N k : ℕ} (hk : k < p ^ N)
    (hsub : β - (k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ N}) : β.appr N = k := by
  have hz := PadicInt.zmod_congr_of_sub_mem_span N β (β.appr N) k (PadicInt.appr_spec N β) hsub
  rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (PadicInt.appr_lt β N),
    Nat.mod_eq_of_lt hk] at hz

/-- Canonical truncation of a natural number $k < p^N$: $\mathrm{appr}_N(k) = k$. -/
theorem appr_natCast_of_lt {N k : ℕ} (hk : k < p ^ N) : (k : ℤ_[p]).appr N = k :=
  appr_eq_of_lt_of_sub_mem_span hk (by simp)

/-- Canonical truncation of $0 \in \mathbb{Z}_p$: $\mathrm{appr}_N(0) = 0$. -/
@[simp, grind =]
theorem appr_zero_left (N : ℕ) : (0 : ℤ_[p]).appr N = 0 := by
  simpa using appr_natCast_of_lt (p := p) (pow_pos (Fact.out : p.Prime).pos N)

private lemma appr_one_of_pos {N : ℕ} (hN : 0 < N) : (1 : ℤ_[p]).appr N = 1 := by
  simpa using appr_natCast_of_lt (p := p) (Nat.one_lt_pow hN.ne' (Fact.out : p.Prime).one_lt)

/-- Canonical truncation of $-1 \in \mathbb{Z}_p$: $\mathrm{appr}_N(-1) = p^N - 1$. -/
@[simp, grind =]
theorem appr_neg_one (N : ℕ) : (-1 : ℤ_[p]).appr N = p ^ N - 1 := by
  have hpN : 1 ≤ p ^ N := Nat.one_le_pow N p (Fact.out : p.Prime).pos
  refine appr_eq_of_lt_of_sub_mem_span (Nat.sub_lt hpN zero_lt_one) ?_
  rw [Ideal.mem_span_singleton, Nat.cast_sub hpN, Nat.cast_pow, Nat.cast_one]
  exact ⟨-1, by ring⟩

/-- The Ruban series $\rho_p(\beta) := \sum_{j=0}^\infty d_j(\beta) p^{-(j+1)} \in [0, 1]$ of
$\beta \in \mathbb{Z}_p$. -/
noncomputable def rubanSeries (β : ℤ_[p]) : ℝ := ∑' j : ℕ, (β.digit j : ℝ) / (p : ℝ) ^ (j + 1)

/-- Definitional unfolding of `PaperLib.PadicInt.rubanSeries`. -/
theorem rubanSeries_def (β : ℤ_[p]) :
    rubanSeries β = ∑' j : ℕ, (β.digit j : ℝ) / (p : ℝ) ^ (j + 1) := by rfl

/-- The Ruban $p$-adic fractional norm $\|\beta\|_{\mathrm{frac}, p} :=
\min(\rho_p(\beta), 1 - \rho_p(\beta)) \in [0, 1 / 2]$ of $\beta \in \mathbb{Z}_p$. -/
noncomputable def fracNorm (β : ℤ_[p]) : ℝ := min (rubanSeries β) (1 - rubanSeries β)

/-- Definitional unfolding of `PaperLib.PadicInt.fracNorm`. -/
theorem fracNorm_def (β : ℤ_[p]) :
    fracNorm β = min (rubanSeries β) (1 - rubanSeries β) := by rfl

private lemma sum_range_pred_div_pow (N : ℕ) :
    ∑ j ∈ range N, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (j + 1) = 1 - 1 / (p : ℝ) ^ N := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.cast_sub hp1, Nat.cast_one, pow_succ]; field_simp; ring

private lemma rubanSeriesTerm_nonneg (β : ℤ_[p]) (j : ℕ) :
    0 ≤ (β.digit j : ℝ) / (p : ℝ) ^ (j + 1) :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) _)

private lemma rubanSeriesTerm_le_pred_div_pow (β : ℤ_[p]) (j : ℕ) :
    (β.digit j : ℝ) / (p : ℝ) ^ (j + 1) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (j + 1) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (PadicInt.digit_lt β j)))
    (pow_nonneg (Nat.cast_nonneg p) _)

private lemma sum_range_rubanSeriesTerm_le_one (β : ℤ_[p]) (N : ℕ) :
    ∑ j ∈ range N, (β.digit j : ℝ) / (p : ℝ) ^ (j + 1) ≤ 1 :=
  (sum_le_sum fun j _ ↦ rubanSeriesTerm_le_pred_div_pow β j).trans
    ((sum_range_pred_div_pow N).trans_le (sub_le_self 1 (by positivity)))

/-- Summability of $j \mapsto d_j(\beta) / p^{j+1}$ for every $\beta \in \mathbb{Z}_p$. -/
theorem summable_rubanSeriesTerm (β : ℤ_[p]) :
    Summable fun j : ℕ ↦ (β.digit j : ℝ) / (p : ℝ) ^ (j + 1) :=
  summable_of_sum_range_le (rubanSeriesTerm_nonneg β) (sum_range_rubanSeriesTerm_le_one β)

/-- Non-negativity $0 \le \rho_p(\beta)$ of the Ruban series for every $\beta \in \mathbb{Z}_p$. -/
theorem rubanSeries_nonneg (β : ℤ_[p]) : 0 ≤ rubanSeries β :=
  tsum_nonneg (rubanSeriesTerm_nonneg β)

/-- Upper bound $\rho_p(\beta) \le 1$ on the Ruban series for every $\beta \in \mathbb{Z}_p$. -/
theorem rubanSeries_le_one (β : ℤ_[p]) : rubanSeries β ≤ 1 :=
  Real.tsum_le_of_sum_range_le (rubanSeriesTerm_nonneg β) (sum_range_rubanSeriesTerm_le_one β)

/-- Non-negativity $0 \le \|\beta\|_{\mathrm{frac}, p}$ for every $\beta \in \mathbb{Z}_p$. -/
theorem fracNorm_nonneg (β : ℤ_[p]) : 0 ≤ fracNorm β :=
  le_min (rubanSeries_nonneg β) (sub_nonneg.mpr (rubanSeries_le_one β))

/-- Upper bound $\|\beta\|_{\mathrm{frac}, p} \le 1 / 2$ for every $\beta \in \mathbb{Z}_p$. -/
theorem fracNorm_le_one_half (β : ℤ_[p]) : fracNorm β ≤ 1 / 2 := by
  rcases le_total (rubanSeries β) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- Evaluation of the Ruban series at $0 \in \mathbb{Z}_p$: $\rho_p(0) = 0$. -/
@[simp, grind =]
theorem rubanSeries_zero : rubanSeries (0 : ℤ_[p]) = 0 := by simp [rubanSeries_def]

/-- Evaluation of the Ruban fractional norm at $0$: $\|0\|_{\mathrm{frac}, p} = 0$. -/
@[simp, grind =]
theorem fracNorm_zero : fracNorm (0 : ℤ_[p]) = 0 := by simp [fracNorm_def]

/-- Evaluation of the Ruban series at $-1 \in \mathbb{Z}_p$: $\rho_p(-1) = 1$. -/
@[simp, grind =]
theorem rubanSeries_neg_one : rubanSeries (-1 : ℤ_[p]) = 1 := by
  refine le_antisymm (rubanSeries_le_one (-1)) ?_
  by_contra! hlt
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p (sub_pos.mpr hlt)
  have hsum : 1 - 1 / (p : ℝ) ^ N ≤ rubanSeries (-1 : ℤ_[p]) := by
    rw [rubanSeries_def, ← sum_range_pred_div_pow (p := p) N, sum_congr rfl
      (g := fun j ↦ ((-1 : ℤ_[p]).digit j : ℝ) / (p : ℝ) ^ (j + 1))
      fun j _ ↦ by rw [PadicInt.neg_one_digit]]
    exact (summable_rubanSeriesTerm (-1)).sum_le_tsum (range N)
      fun j _ ↦ rubanSeriesTerm_nonneg (-1) j
  rw [zpow_neg, zpow_natCast, ← one_div] at hN; linarith

/-- Evaluation of the Ruban fractional norm at $-1$: $\|-1\|_{\mathrm{frac}, p} = 0$. -/
@[simp, grind =]
theorem fracNorm_neg_one : fracNorm (-1 : ℤ_[p]) = 0 := by simp [fracNorm_def]

/-- Evaluation of the Ruban series at $1 \in \mathbb{Z}_p$: $\rho_p(1) = 1 / p$. -/
@[simp, grind =]
theorem rubanSeries_one : rubanSeries (1 : ℤ_[p]) = 1 / (p : ℝ) := by
  rw [rubanSeries_def, tsum_eq_single 0]
  · simp [PadicInt.digit_def, appr_one_of_pos zero_lt_one]
  · intro j hj
    rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, rfl⟩
    simp [PadicInt.digit_def, appr_one_of_pos (Nat.succ_pos _)]

/-- Evaluation of the Ruban fractional norm at $1$: $\|1\|_{\mathrm{frac}, p} = 1 / p$. -/
@[simp, grind =]
theorem fracNorm_one : fracNorm (1 : ℤ_[p]) = 1 / (p : ℝ) := by
  rw [fracNorm_def, rubanSeries_one, min_eq_left]
  have h2 : 1 / (p : ℝ) + 1 / p ≤ 1 := by
    rw [← add_div, one_add_one_eq_two, div_le_one (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)]
    exact Nat.ofNat_le_cast.mpr (Fact.out : p.Prime).two_le
  linarith

/-- If $\beta \equiv -1 \pmod{p^N \mathbb{Z}_p}$, then $\mathrm{appr}_N(\beta) = p^N - 1$. -/
theorem appr_eq_pow_sub_one_of_sub_neg_one_mem_span {β : ℤ_[p]} {N : ℕ}
    (hβ : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ N}) : β.appr N = p ^ N - 1 := by
  have hpN : 1 ≤ p ^ N := Nat.one_le_pow N p (Fact.out : p.Prime).pos
  refine appr_eq_of_lt_of_sub_mem_span (Nat.sub_lt hpN zero_lt_one) ?_
  have h1 : (-1 : ℤ_[p]) - ((p ^ N - 1 : ℕ) : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ N} := by
    rw [Ideal.mem_span_singleton, Nat.cast_sub hpN, Nat.cast_pow, Nat.cast_one]
    exact ⟨-1, by ring⟩
  convert Ideal.add_mem _ hβ h1 using 1; ring

/-- If $\beta \equiv -1 \pmod{p^{n+1}\mathbb{Z}_p}$, then $d_j(\beta) = p - 1$ for all $j \le n$. -/
theorem digit_eq_pred_of_sub_neg_one_mem_span {β : ℤ_[p]} {n : ℕ}
    (hβ : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)}) {j : ℕ} (hj : j ≤ n) :
    β.digit j = p - 1 := by
  have hspan_j : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ j} :=
    Ideal.mem_span_singleton.mpr <|
      (pow_dvd_pow (p : ℤ_[p]) (hj.trans (Nat.le_succ n))).trans (Ideal.mem_span_singleton.mp hβ)
  have hspan_j1 : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (j + 1)} :=
    Ideal.mem_span_singleton.mpr <|
      (pow_dvd_pow (p : ℤ_[p]) (Nat.add_le_add_right hj 1)).trans (Ideal.mem_span_singleton.mp hβ)
  rw [PadicInt.digit_def, appr_eq_pow_sub_one_of_sub_neg_one_mem_span hspan_j1,
    appr_eq_pow_sub_one_of_sub_neg_one_mem_span hspan_j, ← appr_neg_one (p := p),
    ← appr_neg_one (p := p), ← PadicInt.digit_def, PadicInt.neg_one_digit]

/-- If $\beta \equiv -1 \pmod{p^{n+1}\mathbb{Z}_p}$, then $1 - p^{-(n+1)} \le \rho_p(\beta)$. -/
theorem one_sub_one_div_pow_le_rubanSeries_of_sub_neg_one_mem_span {β : ℤ_[p]} {n : ℕ}
    (hβ : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)}) :
    1 - 1 / (p : ℝ) ^ (n + 1) ≤ rubanSeries β := by
  rw [rubanSeries_def, ← sum_range_pred_div_pow (p := p) (n + 1),
    sum_congr rfl (g := fun j ↦ (β.digit j : ℝ) / (p : ℝ) ^ (j + 1)) fun j hj ↦ by
      rw [digit_eq_pred_of_sub_neg_one_mem_span hβ (Nat.lt_succ_iff.mp (mem_range.mp hj))]]
  exact (summable_rubanSeriesTerm β).sum_le_tsum (range (n + 1))
    fun j _ ↦ rubanSeriesTerm_nonneg β j

/-- Congruence bound $\|\beta\|_{\mathrm{frac}, p} \le 1 / p^{n+1}$ when
$\beta \equiv -1 \pmod{p^{n+1}\mathbb{Z}_p}$. -/
theorem fracNorm_le_one_div_pow_of_sub_neg_one_mem_span {β : ℤ_[p]} {n : ℕ}
    (hβ : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)}) :
    fracNorm β ≤ 1 / (p : ℝ) ^ (n + 1) := by
  rw [fracNorm_def]
  linarith [one_sub_one_div_pow_le_rubanSeries_of_sub_neg_one_mem_span hβ,
    min_le_right (rubanSeries β) (1 - rubanSeries β)]

/-- Divisibility form of the congruence bound: if $p^{n+1} \mid \beta + 1$ in $\mathbb{Z}_p$, then
$\|\beta\|_{\mathrm{frac}, p} \le p^{-(n+1)}$. -/
theorem fracNorm_le_zpow_neg_of_dvd_add_one {β : ℤ_[p]} {n : ℕ}
    (hβ : (p : ℤ_[p]) ^ (n + 1) ∣ β + 1) : fracNorm β ≤ (p : ℝ) ^ (-(n + 1 : ℤ)) := by
  have hmem : β - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} := by
    rwa [sub_neg_eq_add, Ideal.mem_span_singleton]
  refine (fracNorm_le_one_div_pow_of_sub_neg_one_mem_span hmem).trans_eq ?_
  rw [one_div, ← zpow_natCast, ← zpow_neg, Nat.cast_add, Nat.cast_one]

/-- The modular inverse truncation $u_n(\alpha) \in \{0, \dots, p^{n+1} - 1\}$ of $\alpha \in
\mathbb{Z}_p$, equal to $\mathrm{appr}_{n+1}(-\alpha^{-1})$ on $U_p$ and $0$ on $p\mathbb{Z}_p$. -/
noncomputable def invAppr (α : ℤ_[p]) (n : ℕ) : ℕ := by
  classical exact if α ∈ unitSet p then (-Ring.inverse α).appr (n + 1) else 0

/-- Definitional unfolding of `PaperLib.PadicInt.invAppr`. -/
theorem invAppr_def (α : ℤ_[p]) (n : ℕ) :
    invAppr α n =
      by classical exact if α ∈ unitSet p then (-Ring.inverse α).appr (n + 1) else 0 := by
  rfl

/-- Evaluation of `PaperLib.PadicInt.invAppr` on a $p$-adic unit $\alpha \in U_p$. -/
@[simp, grind =]
theorem invAppr_of_mem_unitSet {α : ℤ_[p]} (hα : α ∈ unitSet p) (n : ℕ) :
    invAppr α n = (-Ring.inverse α).appr (n + 1) := by rw [invAppr_def]; simp [hα]

/-- Evaluation of `PaperLib.PadicInt.invAppr` on a non-unit $\alpha \notin U_p$. -/
@[simp, grind =]
theorem invAppr_of_notMem_unitSet {α : ℤ_[p]} (hα : α ∉ unitSet p) (n : ℕ) :
    invAppr α n = 0 := by rw [invAppr_def]; simp [hα]

/-- For every $\alpha \in \mathbb{Z}_p$ and $n \in \mathbb{N}$, $u_n(\alpha) < p^{n+1}$. -/
theorem invAppr_lt_pow (α : ℤ_[p]) (n : ℕ) : invAppr α n < p ^ (n + 1) := by
  by_cases hα : α ∈ unitSet p
  · rw [invAppr_of_mem_unitSet hα]; exact PadicInt.appr_lt _ (n + 1)
  · rw [invAppr_of_notMem_unitSet hα]; exact pow_pos (Fact.out : p.Prime).pos (n + 1)

/-- For $\alpha \in U_p$ and $n \in \mathbb{N}$, $u_n(\alpha)\alpha \equiv -1
\pmod{p^{n+1}\mathbb{Z}_p}$. -/
theorem invAppr_mul_sub_neg_one_mem_span {α : ℤ_[p]} (hα : α ∈ unitSet p) (n : ℕ) :
    (invAppr α n : ℤ_[p]) * α - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} := by
  obtain ⟨u, rfl⟩ := mem_unitSet_iff_isUnit.mp hα
  have hmul := Ideal.mul_mem_right (u : ℤ_[p]) _
    (invAppr_of_mem_unitSet hα n ▸ PadicInt.appr_spec (n + 1) (-Ring.inverse (u : ℤ_[p])))
  have hinv : (-Ring.inverse (u : ℤ_[p])) * (u : ℤ_[p]) = -1 := by
    rw [Ring.inverse_unit u, neg_mul, Units.inv_mul]
  convert Submodule.neg_mem _ hmul using 1; rw [sub_mul, hinv]; ring

/-- Divisibility form of `PaperLib.PadicInt.invAppr_mul_sub_neg_one_mem_span`: for
$\alpha \in U_p$, $p^{n+1} \mid u_n(\alpha) \alpha + 1$ in $\mathbb{Z}_p$. -/
theorem pow_dvd_invAppr_mul_add_one {α : ℤ_[p]} (hα : α ∈ unitSet p) (n : ℕ) :
    (p : ℤ_[p]) ^ (n + 1) ∣ (invAppr α n : ℤ_[p]) * α + 1 := by
  rw [← Ideal.mem_span_singleton, ← sub_neg_eq_add]; exact invAppr_mul_sub_neg_one_mem_span hα n

/-- For $\alpha \in U_p$ and $n \in \mathbb{N}$, $u_n(\alpha)$ is coprime to $p^{n+1}$. -/
theorem coprime_invAppr_pow_of_mem_unitSet {α : ℤ_[p]} (hα : α ∈ unitSet p) (n : ℕ) :
    (invAppr α n).Coprime (p ^ (n + 1)) := by
  have hp_not_dvd : ¬ p ∣ invAppr α n := fun hdvd ↦ by
    have hdvd_cast : (p : ℤ_[p]) ∣ (invAppr α n : ℤ_[p]) := by
      simpa using map_dvd (Nat.castRingHom ℤ_[p]) hdvd
    have hdvd_add : (p : ℤ_[p]) ∣ (invAppr α n : ℤ_[p]) * α + 1 :=
      (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero n)).trans (pow_dvd_invAppr_mul_add_one hα n)
    have hdvd_one : (p : ℤ_[p]) ∣ 1 := by
      simpa using dvd_sub hdvd_add (dvd_mul_of_dvd_left hdvd_cast α)
    exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one hdvd_one)
  exact (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp_not_dvd).symm).pow_right (n + 1)

/-- Multiplicative $p$-adic unit approximation: for $\alpha \in U_p$, $\tau \ge 0$, $K \in
\mathbb{N}$, and $1 \le l \le p^K$ with $l \equiv u_{\lceil \tau K \rceil_+}(\alpha)
\pmod{p^{\lceil \tau K \rceil_+ + 1}}$, $\|(l : \mathbb{Z}_p)\alpha\|_{\mathrm{frac}, p} <
l^{-\tau}$. -/
theorem fracNorm_natCast_mul_lt_rpow_neg_of_modEq_invAppr {α : ℤ_[p]} (hα : α ∈ unitSet p)
    {τ : ℝ} (hτ : 0 ≤ τ) {K l : ℕ} (hl_pos : 1 ≤ l) (hl_le : l ≤ p ^ K)
    (hl_mod : l ≡ invAppr α ⌈τ * (K : ℝ)⌉₊ [MOD p ^ (⌈τ * (K : ℝ)⌉₊ + 1)]) :
    fracNorm ((l : ℤ_[p]) * α) < (l : ℝ) ^ (-τ) := by
  set n := ⌈τ * (K : ℝ)⌉₊
  have hdvd_int : (p : ℤ) ^ (n + 1) ∣ (l : ℤ) - (invAppr α n : ℤ) := by
    rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_eq_natCast_iff]; exact hl_mod.symm
  have hdvd_padic : (p : ℤ_[p]) ^ (n + 1) ∣ (l : ℤ_[p]) - (invAppr α n : ℤ_[p]) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      (PadicInt.pow_p_dvd_int_iff (n + 1) _).mpr hdvd_int
  have hdiff_mem := Ideal.mul_mem_right α _ (Ideal.mem_span_singleton.mpr hdvd_padic)
  have hl_mem : (l : ℤ_[p]) * α - (-1) ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 1)} := by
    convert Ideal.add_mem _ hdiff_mem (invAppr_mul_sub_neg_one_mem_span hα n) using 1; ring
  have hp_one_lt : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hrpow_pos : 0 < (l : ℝ) ^ τ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl_pos) τ
  have hrpow_lt : (l : ℝ) ^ τ < (p : ℝ) ^ (n + 1) := by
    calc
      (l : ℝ) ^ τ ≤ ((p ^ K : ℕ) : ℝ) ^ τ :=
        Real.rpow_le_rpow (Nat.cast_nonneg l) (Nat.cast_le.mpr hl_le) hτ
      _ = (p : ℝ) ^ (τ * (K : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      _ ≤ (p : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_one_lt.le (Nat.le_ceil _)
      _ = (p : ℝ) ^ n := Real.rpow_natCast (p : ℝ) n
      _ < (p : ℝ) ^ (n + 1) := pow_lt_pow_right₀ hp_one_lt (Nat.lt_succ_self n)
  refine (fracNorm_le_one_div_pow_of_sub_neg_one_mem_span hl_mem).trans_lt ?_
  rw [Real.rpow_neg (Nat.cast_nonneg l), ← one_div]
  exact one_div_lt_one_div_of_lt hrpow_pos hrpow_lt

end PadicFractionalNorm

end PaperLib.PadicInt
