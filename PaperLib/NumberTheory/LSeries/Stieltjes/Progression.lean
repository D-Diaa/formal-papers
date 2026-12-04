module

public import PaperLib.NumberTheory.Harmonic.StieltjesConstant
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Generalized Euler Constants for Arithmetic Progressions and Knopfmacher's Criterion

This module develops generalized Euler--Stieltjes constants $\gamma_k(a, q)$ associated with
arithmetic progressions $n \equiv a \pmod q$ ($q > 0$, $k \in \mathbb{N}$), following Lehmer
(1975), Knopfmacher (1978), and Dilcher (1992), and proves Knopfmacher's periodic convergence
criterion for conditionally convergent logarithmically weighted Dirichlet series at $s = 1$.

## Main definitions

- `PaperLib.Real.progressionStieltjesApprox`: real-cutoff logarithmic discrepancy
  $\sum_{\substack{1 \le n \le \lfloor x \rfloor_+ \\ n \equiv a \pmod q}} \frac{(\log n)^k}{n}
  - \frac{(\log x)^{k+1}}{q(k + 1)}$ on an arithmetic progression.
- `PaperLib.Real.progressionStieltjes`: the $k$-th generalized Euler--Stieltjes constant
  $\gamma_k(a, q)$ for an arithmetic progression $n \equiv a \pmod q$ ($q > 0$), extended by $0$
  at $q = 0$.

## Main results

- `PaperLib.Real.progressionStieltjesApprox_def`,
  `PaperLib.Real.progressionStieltjesApprox_natCast`,
  `PaperLib.Real.progressionStieltjesApprox_zero`, `PaperLib.Real.progressionStieltjesApprox_congr`,
  `PaperLib.Real.progressionStieltjesApprox_mod`: unfolding, natural-cutoff evaluation, vanishing
  at $0$, and residue-class invariance of the real-cutoff discrepancy.
- `PaperLib.Real.progressionStieltjes_def`, `PaperLib.Real.progressionStieltjes_zero_right`,
  `PaperLib.Real.progressionStieltjes_of_pos`, `PaperLib.Real.progressionStieltjes_congr`,
  `PaperLib.Real.progressionStieltjes_mod`: unfolding and congruence invariance of $\gamma_k(a, q)$.
- `PaperLib.Real.tendsto_progressionStieltjesApprox`,
  `PaperLib.Real.tendsto_progressionStieltjesApprox_natCast`,
  `PaperLib.Real.tendsto_progressionStieltjes_nat`,
  `PaperLib.Real.progressionStieltjes_zero_one_one`,
  `PaperLib.Real.progressionStieltjes_one_one_one`, `PaperLib.Real.sum_Icc_progressionStieltjes`:
  real- and integer-cutoff convergence to $\gamma_k(a, q)$, specializations
  $\gamma_0(1, 1) = \gamma$ (`Real.eulerMascheroniConstant`) and $\gamma_1(1, 1) = \gamma_1$
  (`Real.firstStieltjesConstant`), and the residue-class partition sum
  $\sum_{a=1}^q \gamma_k(a, q) = \gamma_k(1, 1)$.
- `PaperLib.Real.tendsto_sum_filter_logPow_div_sub_atBot`,
  `PaperLib.Real.not_exists_tendsto_sum_filter_logPow_div_sub`,
  `PaperLib.Real.tendsto_sum_Icc_filter_logPow_div_sub_atBot`,
  `PaperLib.Real.not_exists_tendsto_sum_Icc_filter_logPow_div_sub`: divergence to $-\infty$ when
  the logarithmic main term is placed inside the progression sum.
- `PaperLib.Complex.sum_Icc_floor_periodic_logPow_div`,
  `PaperLib.Complex.sum_Icc_periodic_logPow_div`,
  `PaperLib.Complex.tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero`,
  `PaperLib.Complex.tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero`,
  `PaperLib.Complex.periodic_sum_eq_zero_iff_exists_tendsto_logPow_div`,
  `PaperLib.Complex.periodic_sum_eq_zero_iff_exists_tendsto_floor_logPow_div`,
  `PaperLib.Complex.periodic_sum_eq_zero_iff_tendsto_logPow_div`,
  `PaperLib.Complex.periodic_sum_eq_zero_iff_tendsto_floor_logPow_div`: Knopfmacher's partition
  identity and periodic convergence criterion for $g : \mathbb{N} \to \mathbb{C}$, showing
  convergence of $\sum_{n=1}^N \frac{g(n)(\log n)^k}{n}$ holds iff $\sum_{a=1}^q g(a) = 0$ with
  limit $\sum_{a=1}^q g(a)\,\gamma_k(a, q)$.
- `PaperLib.Real.sum_Icc_floor_periodic_logPow_div`, `PaperLib.Real.sum_Icc_periodic_logPow_div`,
  `PaperLib.Real.tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero`,
  `PaperLib.Real.tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero`,
  `PaperLib.Real.periodic_sum_eq_zero_iff_exists_tendsto_logPow_div`,
  `PaperLib.Real.periodic_sum_eq_zero_iff_exists_tendsto_floor_logPow_div`,
  `PaperLib.Real.periodic_sum_eq_zero_iff_tendsto_logPow_div`,
  `PaperLib.Real.periodic_sum_eq_zero_iff_tendsto_floor_logPow_div`: real-valued corollaries for
  $g : \mathbb{N} \to \mathbb{R}$.

## References

- Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  DOI: `10.1007/978-1-4757-5579-4`.
- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I*, Cambridge University
  Press, 2006, DOI: `10.1017/cbo9780511618314`.
- D. H. Lehmer, *Euler constants for arithmetic progressions*, Acta Arithmetica (1975),
  DOI: `10.4064/aa-27-1-125-142`.
- J. Knopfmacher, *Generalised Euler constants*, Proceedings of the Edinburgh Mathematical Society
  (1978), DOI: `10.1017/s0013091500015844`.
- Karl Dilcher, *Generalized Euler Constants for Arithmetical Progressions*, Mathematics of
  Computation (1992), DOI: `10.1090/s0025-5718-1992-1134726-5`.
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib

namespace Real

open _root_.Real

/-! ### Generalized Euler Constants for Arithmetic Progressions -/

/-- For $k, a, q \in \mathbb{N}$ and $x \in \mathbb{R}$, the real-cutoff logarithmic discrepancy on
the arithmetic progression $n \equiv a \pmod q$ is
$\left(\sum_{\substack{1 \le n \le \lfloor x \rfloor_+ \\ n \equiv a \pmod q}}
\frac{(\log n)^k}{n}\right) - \frac{(\log x)^{k+1}}{q (k + 1)}$. -/
noncomputable def progressionStieltjesApprox (k a q : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]), (Real.log n) ^ k / (n : ℝ)) -
    (Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))

/-- Unfolding equation for `PaperLib.Real.progressionStieltjesApprox`. -/
theorem progressionStieltjesApprox_def (k a q : ℕ) (x : ℝ) :
    progressionStieltjesApprox k a q x =
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]), (Real.log n) ^ k / (n : ℝ)) -
        (Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1)) := by
  rfl

/-- Evaluation of `PaperLib.Real.progressionStieltjesApprox` at a natural-number cutoff $x = N$. -/
theorem progressionStieltjesApprox_natCast (k a q N : ℕ) :
    progressionStieltjesApprox k a q N =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ≡ a [MOD q]), (Real.log n) ^ k / (n : ℝ)) -
        (Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1)) := by
  rw [progressionStieltjesApprox_def, Nat.floor_natCast]

/-- At $x = 0$, `PaperLib.Real.progressionStieltjesApprox` vanishes. -/
@[simp, grind =]
theorem progressionStieltjesApprox_zero (k a q : ℕ) :
    progressionStieltjesApprox k a q 0 = 0 := by
  simp [progressionStieltjesApprox_def]

/-- Congruence invariance of `PaperLib.Real.progressionStieltjesApprox`: if
$a_1 \equiv a_2 \pmod q$, then
`progressionStieltjesApprox k a₁ q x = progressionStieltjesApprox k a₂ q x`. -/
theorem progressionStieltjesApprox_congr {k a₁ a₂ q : ℕ} {x : ℝ} (h : a₁ ≡ a₂ [MOD q]) :
    progressionStieltjesApprox k a₁ q x = progressionStieltjesApprox k a₂ q x := by
  simp only [progressionStieltjesApprox_def]
  congr 2
  ext n
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun hn ↦ hn.trans h, fun hn ↦ hn.trans h.symm⟩

/-- Reducing the residue $a$ modulo $q$ preserves `PaperLib.Real.progressionStieltjesApprox`. -/
@[simp, grind =]
theorem progressionStieltjesApprox_mod (k a q : ℕ) (x : ℝ) :
    progressionStieltjesApprox k (a % q) q x = progressionStieltjesApprox k a q x :=
  progressionStieltjesApprox_congr (Nat.mod_modEq a q)

/-- The $k$-th generalized Euler--Stieltjes constant $\gamma_k(a, q)$ associated with the
arithmetic progression $n \equiv a \pmod q$, defined for $q > 0$ as
$\lim_{x \to \infty} \mathrm{progressionStieltjesApprox}(k, a, q, x)$ and $0$ at $q = 0$. -/
noncomputable def progressionStieltjes (k a q : ℕ) : ℝ :=
  if 0 < q then limUnder Filter.atTop (progressionStieltjesApprox k a q) else 0

/-- Unfolding equation for `PaperLib.Real.progressionStieltjes`. -/
theorem progressionStieltjes_def (k a q : ℕ) :
    progressionStieltjes k a q =
      if 0 < q then limUnder Filter.atTop (progressionStieltjesApprox k a q) else 0 := by
  rfl

/-- At degenerate modulus $q = 0$, `PaperLib.Real.progressionStieltjes k a 0 = 0`. -/
@[simp, grind =]
theorem progressionStieltjes_zero_right (k a : ℕ) :
    progressionStieltjes k a 0 = 0 := by
  simp [progressionStieltjes_def]

/-- For $q > 0$, `PaperLib.Real.progressionStieltjes k a q` is the `atTop` limit of
`PaperLib.Real.progressionStieltjesApprox k a q`. -/
theorem progressionStieltjes_of_pos (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    progressionStieltjes k a q = limUnder Filter.atTop (progressionStieltjesApprox k a q) := by
  simp only [progressionStieltjes_def, hq, ↓reduceIte]

/-- Congruence invariance of `PaperLib.Real.progressionStieltjes`: if $a_1 \equiv a_2 \pmod q$, then
$\gamma_k(a_1, q) = \gamma_k(a_2, q)$. -/
theorem progressionStieltjes_congr {k a₁ a₂ q : ℕ} (h : a₁ ≡ a₂ [MOD q]) :
    progressionStieltjes k a₁ q = progressionStieltjes k a₂ q := by
  have hfun : progressionStieltjesApprox k a₁ q = progressionStieltjesApprox k a₂ q :=
    funext fun _ ↦ progressionStieltjesApprox_congr h
  rw [progressionStieltjes_def, progressionStieltjes_def, hfun]

/-- Reducing the residue $a$ modulo $q$ preserves `PaperLib.Real.progressionStieltjes`. -/
@[simp, grind =]
theorem progressionStieltjes_mod (k a q : ℕ) :
    progressionStieltjes k (a % q) q = progressionStieltjes k a q :=
  progressionStieltjes_congr (Nat.mod_modEq a q)

/-! ### Bijection and Calculus Helpers for Progression Sums -/

private def canonicalResidue (a q : ℕ) : ℕ :=
  if a % q = 0 then q else a % q

private lemma canonicalResidue_bounds (a : ℕ) {q : ℕ} (hq : 0 < q) :
    1 ≤ canonicalResidue a q ∧ canonicalResidue a q ≤ q := by
  unfold canonicalResidue
  split_ifs with h
  · exact ⟨hq, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h, (Nat.mod_lt a hq).le⟩

private lemma canonicalResidue_modEq (a q : ℕ) :
    canonicalResidue a q ≡ a [MOD q] := by
  unfold canonicalResidue
  split_ifs with h
  · calc
      q ≡ 0 [MOD q] := by simp [Nat.ModEq]
      _ = a % q := h.symm
      _ ≡ a [MOD q] := Nat.mod_modEq a q
  · exact Nat.mod_modEq a q

private lemma canonicalResidue_eq_iff {q a : ℕ} (ha : a ∈ Finset.Icc 1 q) (n : ℕ) :
    canonicalResidue n q = a ↔ n ≡ a [MOD q] := by
  obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (ha1.trans haq)
  unfold canonicalResidue Nat.ModEq
  rcases eq_or_lt_of_le haq with rfl | hlt
  · simp only [Nat.mod_self]
    split_ifs with hn0
    · simp [hn0]
    · exact ⟨fun hqa ↦ absurd hqa (Nat.mod_lt n hq).ne, fun h0 ↦ absurd h0 hn0⟩
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs with hn0
    · exact ⟨fun hqa ↦ absurd hqa hlt.ne', fun h0 ↦ by omega⟩
    · rfl

private lemma le_of_pos_of_modEq {n r q : ℕ} (hn : 1 ≤ n) (hrq : r ≤ q)
    (hmod : n ≡ r [MOD q]) : r ≤ n := by
  by_contra hlt
  push Not at hlt
  have hnq : n < q := lt_of_lt_of_le hlt hrq
  have hn_mod : n % q = n := Nat.mod_eq_of_lt hnq
  change n % q = r % q at hmod
  rw [hn_mod] at hmod
  rcases eq_or_lt_of_le hrq with rfl | hrlt
  · rw [Nat.mod_self] at hmod
    omega
  · rw [Nat.mod_eq_of_lt hrlt] at hmod
    omega

private lemma sum_filter_modEq_eq_sum_range {M : Type*} [AddCommMonoid M] {r q : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ≡ r [MOD q]), f n =
      ∑ m ∈ Finset.range ((N + q - r) / q), f (m * q + r) := by
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (hr1.trans hrq)
  symm
  refine Finset.sum_nbij (fun m ↦ m * q + r) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro m hm
    rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_one_mul] at hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    change (m * q + r) % q = r % q
    rw [Nat.mul_add_mod_self_right]
  · intro m₁ _ m₂ _ heq
    dsimp at heq
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel heq)
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hmod⟩ := hn
    have hrn : r ≤ n := le_of_pos_of_modEq hn1 hrq hmod
    have hdvd : q ∣ n - r := (Nat.modEq_iff_dvd' hrn).mp hmod.symm
    have hmul : (n - r) / q * q = n - r := Nat.div_mul_cancel hdvd
    refine ⟨(n - r) / q, Finset.mem_coe.mpr ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_one_mul, hmul]
      omega
    · dsimp
      omega

private lemma card_filter_modEq_eq {r q : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ n ≡ r [MOD q])).card = (N + q - r) / q := by
  have h := sum_filter_modEq_eq_sum_range hr1 hrq N (fun _ ↦ (1 : ℕ))
  simpa using h

private lemma hasDerivAt_logPow_div_succ (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (k + 1) / ((k : ℝ) + 1))
      ((Real.log t) ^ k / t) t := by
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (k + 1) / ((k : ℝ) + 1))
      ((((k + 1 : ℕ) : ℝ) * (Real.log t) ^ (k + 1 - 1) * t⁻¹) / ((k : ℝ) + 1)) t :=
    ((Real.hasDerivAt_log ht).pow (k + 1)).div_const ((k : ℝ) + 1)
  refine hd.congr_deriv ?_
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [Nat.add_sub_cancel, hcast]
  field_simp [ht, hk0]

private lemma antitoneOn_logPow_div (k : ℕ) :
    AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ k / t) (Set.Ici (Real.exp k)) := by
  rcases k with _ | m
  · intro x hx y _ hxy
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    simpa only [pow_zero] using one_div_le_one_div_of_le hx0 hxy
  · set a : ℝ := Real.exp ((m + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Real.exp_pos _
    have hderiv_pt : ∀ {t : ℝ}, t ≠ 0 →
        HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (m + 1) / y)
          ((Real.log t) ^ m * (((m + 1 : ℕ) : ℝ) - Real.log t) / t ^ 2) t := by
      intro t ht
      have hd : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (m + 1) / y)
          (((((m + 1 : ℕ) : ℝ) * (Real.log t) ^ (m + 1 - 1) * t⁻¹) * t -
            (Real.log t) ^ (m + 1) * 1) / t ^ 2) t :=
        (((Real.hasDerivAt_log ht).pow (m + 1)).div (hasDerivAt_id' t) ht)
      refine hd.congr_deriv ?_
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp [ht]
    have hcont : ContinuousOn (fun y : ℝ ↦ (Real.log y) ^ (m + 1) / y) (Set.Ici a) :=
      fun t ht ↦ (hderiv_pt (ha_pos.trans_le ht).ne').continuousAt.continuousWithinAt
    have hd_within : ∀ t ∈ interior (Set.Ici a),
        HasDerivWithinAt (fun y : ℝ ↦ (Real.log y) ^ (m + 1) / y)
          ((Real.log t) ^ m * (((m + 1 : ℕ) : ℝ) - Real.log t) / t ^ 2)
          (interior (Set.Ici a)) t :=
      fun t ht ↦ (hderiv_pt (ha_pos.trans (by rwa [interior_Ici] at ht)).ne').hasDerivWithinAt
    refine (strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici a) hcont hd_within fun t ht ↦ ?_
      ).antitoneOn
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ha_pos.trans ht
    have hlog_gt : ((m + 1 : ℕ) : ℝ) < Real.log t := by
      simpa [a, Real.log_exp] using Real.log_lt_log ha_pos ht
    have hlog_pos : 0 < Real.log t := lt_trans (by positivity) hlog_gt
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos hlog_pos m) (sub_neg.mpr hlog_gt))
      (sq_pos_of_pos ht_pos)

private lemma mvt_logPow_div_succ (k : ℕ) {u v : ℝ} (hu : Real.exp k ≤ u) (huv : u < v) :
    (Real.log v) ^ k / v * (v - u) ≤
        (Real.log v) ^ (k + 1) / ((k : ℝ) + 1) - (Real.log u) ^ (k + 1) / ((k : ℝ) + 1) ∧
      (Real.log v) ^ (k + 1) / ((k : ℝ) + 1) - (Real.log u) ^ (k + 1) / ((k : ℝ) + 1) ≤
        (Real.log u) ^ k / u * (v - u) := by
  have hexp_pos : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  have hu_pos : 0 < u := hexp_pos.trans_le hu
  let F : ℝ → ℝ := fun y ↦ (Real.log y) ^ (k + 1) / ((k : ℝ) + 1)
  let f : ℝ → ℝ := fun y ↦ (Real.log y) ^ k / y
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f huv
    (fun t ht ↦ (hasDerivAt_logPow_div_succ k (hu_pos.trans_le ht.1).ne'
      ).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_logPow_div_succ k (hu_pos.trans ht.1).ne')
  have hsub_pos : 0 < v - u := sub_pos.mpr huv
  have hdiff : F v - F u = f c * (v - u) :=
    ((eq_div_iff hsub_pos.ne').mp hslope).symm
  have hcu : Real.exp (k : ℝ) ≤ c := hu.trans hc.1.le
  have hcv : Real.exp (k : ℝ) ≤ v := hcu.trans hc.2.le
  have hlow : f v ≤ f c := antitoneOn_logPow_div k hcu hcv hc.2.le
  have hhigh : f c ≤ f u := antitoneOn_logPow_div k hu hcu hc.1.le
  dsimp only [F, f] at hdiff hlow hhigh
  rw [hdiff]
  exact ⟨mul_le_mul_of_nonneg_right hlow hsub_pos.le,
    mul_le_mul_of_nonneg_right hhigh hsub_pos.le⟩

private lemma exists_tendsto_progression_block (k : ℕ) {r q : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    ∃ L : ℝ, Tendsto
      (fun M : ℕ ↦
        (∑ m ∈ Finset.range M, (Real.log (m * q + r : ℕ)) ^ k / ((m * q + r : ℕ) : ℝ)) -
          (Real.log (M * q + r : ℕ)) ^ (k + 1) / ((q : ℝ) * (k + 1)))
      atTop (𝓝 L) := by
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (hr1.trans hrq)
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let a : ℕ → ℝ := fun m ↦ ((m * q + r : ℕ) : ℝ)
  let f : ℝ → ℝ := fun y ↦ (Real.log y) ^ k / y
  let F : ℝ → ℝ := fun y ↦ (Real.log y) ^ (k + 1) / ((k : ℝ) + 1)
  let u : ℕ → ℝ := fun M ↦ (∑ m ∈ Finset.range M, f (a m)) - F (a M) / q
  have hu_eq : ∀ M : ℕ, u M =
      (∑ m ∈ Finset.range M, (Real.log (m * q + r : ℕ)) ^ k / ((m * q + r : ℕ) : ℝ)) -
        (Real.log (M * q + r : ℕ)) ^ (k + 1) / ((q : ℝ) * (k + 1)) := fun M ↦ by
    dsimp only [u, f, F, a]; rw [div_div, mul_comm ((k : ℝ) + 1) (q : ℝ)]
  have ha_succ : ∀ m : ℕ, a (m + 1) - a m = q := fun m ↦ by dsimp only [a]; push_cast; ring
  have hu_step : ∀ m : ℕ, u (m + 1) - u m = f (a m) - (F (a (m + 1)) - F (a m)) / q := fun m ↦ by
    dsimp only [u]; rw [Finset.sum_range_succ]; ring
  let m₀ : ℕ := ⌈Real.exp k⌉₊
  have hm₀_exp : ∀ j : ℕ, Real.exp k ≤ a (m₀ + j) := fun j ↦ by
    refine (Nat.le_ceil _).trans ?_
    have hnat : m₀ ≤ (m₀ + j) * q + r :=
      (Nat.le_add_right m₀ j).trans <| (Nat.mul_one _).symm.le.trans <|
        (Nat.mul_le_mul_left _ hq).trans (Nat.le_add_right _ r)
    dsimp only [a]; exact_mod_cast hnat
  have hstep_bounds : ∀ j : ℕ, 0 ≤ u (m₀ + j + 1) - u (m₀ + j) ∧
      u (m₀ + j + 1) - u (m₀ + j) ≤ f (a (m₀ + j)) - f (a (m₀ + j + 1)) := fun j ↦ by
    have ha_lt : a (m₀ + j) < a (m₀ + j + 1) := by linarith [ha_succ (m₀ + j)]
    obtain ⟨hlow, hhigh⟩ := mvt_logPow_div_succ k (hm₀_exp j) ha_lt
    rw [ha_succ (m₀ + j)] at hlow hhigh
    have hdiv_low : f (a (m₀ + j + 1)) ≤ (F (a (m₀ + j + 1)) - F (a (m₀ + j))) / q :=
      (le_div_iff₀ hqr).mpr hlow
    have hdiv_high : (F (a (m₀ + j + 1)) - F (a (m₀ + j))) / q ≤ f (a (m₀ + j)) :=
      (div_le_iff₀ hqr).mpr hhigh
    rw [hu_step (m₀ + j)]
    exact ⟨by linarith, by linarith⟩
  let v : ℕ → ℝ := fun j ↦ u (m₀ + j)
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun j ↦ by
    dsimp only [v]; rw [← Nat.add_assoc]; linarith [(hstep_bounds j).1]
  have hv_tel : ∀ j : ℕ, v j - v 0 ≤ f (a m₀) - f (a (m₀ + j)) := fun j ↦ by
    induction j with
    | zero => dsimp only [v]; simp
    | succ j ih =>
      have hs := (hstep_bounds j).2; dsimp only [v] at ih ⊢; rw [← Nat.add_assoc]; linarith
  have hv_bdd : BddAbove (Set.range v) := by
    refine ⟨v 0 + f (a m₀), ?_⟩
    rintro _ ⟨j, rfl⟩
    have ha1 : (1 : ℝ) ≤ a (m₀ + j) := (Real.one_le_exp (Nat.cast_nonneg k)).trans (hm₀_exp j)
    have hf_nn : 0 ≤ f (a (m₀ + j)) := div_nonneg (pow_nonneg (Real.log_nonneg ha1) k) (by linarith)
    linarith [hv_tel j]
  have hv_tendsto : Tendsto (fun j : ℕ ↦ u (j + m₀)) atTop (𝓝 (⨆ j, v j)) :=
    (tendsto_atTop_ciSup hv_mono hv_bdd).congr fun j ↦ by dsimp only [v]; rw [Nat.add_comm]
  exact ⟨⨆ j, v j, ((tendsto_add_atTop_iff_nat m₀).mp hv_tendsto).congr hu_eq⟩

private lemma exists_tendsto_progressionStieltjesApprox (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ L : ℝ, Tendsto (progressionStieltjesApprox k a q) atTop (𝓝 L) := by
  let r : ℕ := canonicalResidue a q
  have hr_bounds : 1 ≤ r ∧ r ≤ q := canonicalResidue_bounds a hq
  obtain ⟨hr1, hrq⟩ := hr_bounds
  have hra : r ≡ a [MOD q] := canonicalResidue_modEq a q
  obtain ⟨L, hL⟩ := exists_tendsto_progression_block k hr1 hrq
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let M : ℝ → ℕ := fun x ↦ (⌊x⌋₊ + q - r) / q
  have hM_top : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨((B * q + r : ℕ) : ℝ), fun x hx ↦ ?_⟩
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx
    have hfl : B * q + r ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx_nn).mpr hx
    dsimp only [M]
    rw [Nat.le_div_iff_mul_le hq]
    omega
  have huM : Tendsto
      (fun x : ℝ ↦
        (∑ m ∈ Finset.range (M x),
          (Real.log (m * q + r : ℕ)) ^ k / ((m * q + r : ℕ) : ℝ)) -
          (Real.log (M x * q + r : ℕ)) ^ (k + 1) / ((q : ℝ) * (k + 1)))
      atTop (𝓝 L) :=
    hL.comp hM_top
  let rem : ℝ → ℝ := fun x ↦
    ((Real.log (M x * q + r : ℕ)) ^ (k + 1) - (Real.log x) ^ (k + 1)) / ((q : ℝ) * (k + 1))
  have hN_lt_M : ∀ n : ℕ, n < (n + q - r) / q * q + r := fun n ↦ by
    have hmod := Nat.mod_lt (n + q - r) hq
    have hdiv := Nat.mod_add_div' (n + q - r) q
    omega
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
    · filter_upwards [eventually_ge_atTop (Real.exp k)] with x hx
      have hx1 : 1 ≤ x := (Real.one_le_exp (Nat.cast_nonneg k)).trans hx
      have hx_lt : x < ((M x * q + r : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN_lt_M ⌊x⌋₊)
      have hlog_le : Real.log x ≤ Real.log (M x * q + r : ℕ) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hx1) hx_lt.le
      have hpow_le : (Real.log x) ^ (k + 1) ≤ (Real.log (M x * q + r : ℕ)) ^ (k + 1) :=
        pow_le_pow_left₀ (Real.log_nonneg hx1) hlog_le (k + 1)
      exact div_nonneg (sub_nonneg.mpr hpow_le) (by positivity)
    · filter_upwards [eventually_ge_atTop (Real.exp k)] with x hx
      have hx1 : 1 ≤ x := (Real.one_le_exp (Nat.cast_nonneg k)).trans hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx1
      have hx_lt : x < ((M x * q + r : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN_lt_M ⌊x⌋₊)
      have ha_le : ((M x * q + r : ℕ) : ℝ) ≤ x + q := by
        have hnat : M x * q + r ≤ ⌊x⌋₊ + q := by
          dsimp only [M]
          have hle := Nat.div_mul_le_self (⌊x⌋₊ + q - r) q
          omega
        have hcast : ((M x * q + r : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) + q := by exact_mod_cast hnat
        linarith [Nat.floor_le hx0]
      obtain ⟨_, hhigh⟩ := mvt_logPow_div_succ k hx hx_lt
      have hfx_nn : 0 ≤ (Real.log x) ^ k / x :=
        div_nonneg (pow_nonneg (Real.log_nonneg hx1) k) (by linarith)
      have hsub_le : ((M x * q + r : ℕ) : ℝ) - x ≤ q := by linarith
      have hF_le : (Real.log (M x * q + r : ℕ)) ^ (k + 1) / ((k : ℝ) + 1) -
          (Real.log x) ^ (k + 1) / ((k : ℝ) + 1) ≤ (Real.log x) ^ k / x * q :=
        hhigh.trans (mul_le_mul_of_nonneg_left hsub_le hfx_nn)
      have hrem_eq : rem x =
          ((Real.log (M x * q + r : ℕ)) ^ (k + 1) / ((k : ℝ) + 1) -
            (Real.log x) ^ (k + 1) / ((k : ℝ) + 1)) / q := by
        dsimp only [rem]
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hqr.ne', hk0]
      rw [hrem_eq]
      exact (div_le_iff₀ hqr).mpr hF_le
  refine ⟨L, ?_⟩
  have hsum := huM.add hrem_zero
  rw [add_zero] at hsum
  refine hsum.congr fun x ↦ ?_
  rw [progressionStieltjesApprox_congr hra.symm, progressionStieltjesApprox_def,
    sum_filter_modEq_eq_sum_range hr1 hrq ⌊x⌋₊]
  dsimp only [M, rem]
  ring

/-! ### Convergence, Specializations, and Inner-Parenthesized Divergence -/

/-- For every modulus $q > 0$ and all $k, a \in \mathbb{N}$,
`PaperLib.Real.progressionStieltjesApprox k a q` converges as $x \to \infty$ to
`PaperLib.Real.progressionStieltjes k a q`. -/
theorem tendsto_progressionStieltjesApprox (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    Filter.Tendsto (progressionStieltjesApprox k a q) Filter.atTop
      (𝓝 (progressionStieltjes k a q)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_progressionStieltjesApprox k a hq
  rwa [progressionStieltjes_of_pos k a hq, hL.limUnder_eq]

/-- Along natural-number cutoffs $N \to \infty$, `PaperLib.Real.progressionStieltjesApprox k a q N`
converges for $q > 0$ to `PaperLib.Real.progressionStieltjes k a q`. -/
theorem tendsto_progressionStieltjesApprox_natCast (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    Filter.Tendsto (fun N : ℕ ↦ progressionStieltjesApprox k a q N) Filter.atTop
      (𝓝 (progressionStieltjes k a q)) :=
  (tendsto_progressionStieltjesApprox k a hq).comp tendsto_natCast_atTop_atTop

/-- Integer-cutoff convergence to the generalized progression Euler--Stieltjes constant
$\gamma_k(a, q)$ for $q > 0$. -/
theorem tendsto_progressionStieltjes_nat (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ≡ a [MOD q]),
          (Real.log n) ^ k / (n : ℝ)) -
        (Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1)))
      Filter.atTop (𝓝 (progressionStieltjes k a q)) :=
  (tendsto_progressionStieltjesApprox_natCast k a hq).congr
    fun N ↦ progressionStieltjesApprox_natCast k a q N

/-- At $k = 0$, $a = 1$, $q = 1$, the progression Euler--Stieltjes constant equals the classical
Euler--Mascheroni constant $\gamma$. -/
@[simp, grind =]
theorem progressionStieltjes_zero_one_one :
    progressionStieltjes 0 1 1 = eulerMascheroniConstant := by
  have hharm : ∀ N : ℕ, (harmonic N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
      simp [one_div]
  refine tendsto_nhds_unique (tendsto_progressionStieltjes_nat 0 1 zero_lt_one)
    (tendsto_harmonic_sub_log.congr fun N ↦ ?_)
  have hfilt : (Finset.Icc 1 N).filter (fun n ↦ n ≡ 1 [MOD 1]) = Finset.Icc 1 N :=
    Finset.filter_true_of_mem fun n _ ↦ Nat.modEq_one
  rw [hfilt, hharm]; simp [one_div]

/-- At $k = 1$, $a = 1$, $q = 1$, the progression Euler--Stieltjes constant equals the first
Stieltjes constant $\gamma_1$. -/
@[simp, grind =]
theorem progressionStieltjes_one_one_one :
    progressionStieltjes 1 1 1 = firstStieltjesConstant := by
  refine tendsto_nhds_unique (tendsto_progressionStieltjes_nat 1 1 zero_lt_one)
    (tendsto_weightedLogHarmonicDiscrepancy.congr fun N ↦ ?_)
  have hfilt : (Finset.Icc 1 N).filter (fun n ↦ n ≡ 1 [MOD 1]) = Finset.Icc 1 N :=
    Finset.filter_true_of_mem fun n _ ↦ Nat.modEq_one
  rw [weightedLogHarmonicDiscrepancy_def, hfilt]; norm_num

/-- Placing the logarithmic main term inside the progression sum causes divergence to $-\infty$ as
$x \to \infty$ for every $k, a \in \mathbb{N}$ and $q > 0$. -/
theorem tendsto_sum_filter_logPow_div_sub_atBot (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ((Real.log n) ^ k / (n : ℝ) - (Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))))
      Filter.atTop Filter.atBot := by
  let r : ℕ := canonicalResidue a q
  have hr_bounds : 1 ≤ r ∧ r ≤ q := canonicalResidue_bounds a hq
  obtain ⟨hr1, hrq⟩ := hr_bounds
  have hra : r ≡ a [MOD q] := canonicalResidue_modEq a q
  have hlog_top : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1)))
      atTop atTop :=
    ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp Real.tendsto_log_atTop).atTop_div_const
      (by positivity)
  have htail_bot : Tendsto
      (fun x : ℝ ↦
        (1 - ((((⌊x⌋₊ + q - r) / q : ℕ) : ℝ))) *
          ((Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))))
      atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hlog_top)
    filter_upwards [eventually_ge_atTop ((2 * q + 1 : ℕ) : ℝ)] with x hx
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx
    have hfl : 2 * q + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx_nn).mpr hx
    have hcard_ge : 2 ≤ (⌊x⌋₊ + q - r) / q := by
      rw [Nat.le_div_iff_mul_le hq]
      omega
    have hcard_real : (2 : ℝ) ≤ (((⌊x⌋₊ + q - r) / q : ℕ) : ℝ) := by exact_mod_cast hcard_ge
    have hx1 : 1 ≤ x := by
      have h1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
      exact h1.trans hx
    have hw_nn : 0 ≤ (Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1)) :=
      div_nonneg (pow_nonneg (Real.log_nonneg hx1) (k + 1)) (by positivity)
    dsimp only [Function.comp_apply]
    nlinarith
  have hsum_bot : Tendsto
      (fun x : ℝ ↦
        progressionStieltjesApprox k r q x +
          (1 - ((((⌊x⌋₊ + q - r) / q : ℕ) : ℝ))) *
            ((Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))))
      atTop atBot :=
    (tendsto_progressionStieltjesApprox k r hq).add_atBot htail_bot
  refine hsum_bot.congr fun x ↦ ?_
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ r [MOD q]) := by
    ext n
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun hn ↦ hn.trans hra.symm, fun hn ↦ hn.trans hra⟩
  rw [hfilt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    card_filter_modEq_eq hr1 hrq ⌊x⌋₊, progressionStieltjesApprox_def]
  ring

/-- The inner-parenthesized progression sum does not converge to any finite real limit as
$x \to \infty$ for $q > 0$. -/
theorem not_exists_tendsto_sum_filter_logPow_div_sub (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun x : ℝ ↦
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ((Real.log n) ^ k / (n : ℝ) - (Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))))
      Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atBot (tendsto_sum_filter_logPow_div_sub_atBot k a hq) L hL

/-- Along integer cutoffs $N \to \infty$, placing the logarithmic main term inside the progression
sum causes divergence to $-\infty$ for every $k, a \in \mathbb{N}$ and $q > 0$. -/
theorem tendsto_sum_Icc_filter_logPow_div_sub_atBot (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ≡ a [MOD q]),
          ((Real.log n) ^ k / (n : ℝ) - (Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1))))
      Filter.atTop Filter.atBot := by
  refine ((tendsto_sum_filter_logPow_div_sub_atBot k a hq).comp tendsto_natCast_atTop_atTop).congr
    fun N ↦ ?_
  simp only [Function.comp_apply, Nat.floor_natCast]

/-- Along integer cutoffs $N \to \infty$, the inner-parenthesized progression sum does not converge
to any finite real limit for $q > 0$. -/
theorem not_exists_tendsto_sum_Icc_filter_logPow_div_sub (k a : ℕ) {q : ℕ} (hq : 0 < q) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ≡ a [MOD q]),
          ((Real.log n) ^ k / (n : ℝ) - (Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1))))
      Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atBot (tendsto_sum_Icc_filter_logPow_div_sub_atBot k a hq) L hL

end Real

/-! ### Knopfmacher's Periodic Convergence Criterion -/

private lemma periodic_eq_of_modEq {β : Type*} {g : ℕ → β} {q n a : ℕ}
    (hg : Function.Periodic g q) (hmod : n ≡ a [MOD q]) :
    g n = g a := by
  have hmod_eq : ∀ m : ℕ, g (m % q) = g m := fun m ↦ by
    conv_rhs => rw [← Nat.mod_add_div' m q]
    exact (hg.nat_mul (m / q) (m % q)).symm
  rw [← hmod_eq n, ← hmod_eq a, hmod]

private lemma tendsto_sum_finset {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

namespace Complex

/-- Real-cutoff residue-class partition identity for a $q$-periodic function
$g : \mathbb{N} \to \mathbb{C}$ ($q > 0$). -/
theorem sum_Icc_floor_periodic_logPow_div {g : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hg : Function.Periodic g q) (k : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n : ℂ) ^ k / (n : ℂ) =
      (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjesApprox k a q x : ℂ)) +
        (∑ a ∈ Finset.Icc 1 q, g a) *
          ((Real.log x : ℂ) ^ (k + 1) / ((q : ℂ) * (k + 1))) := by
  have hmaps : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.canonicalResidue n q ∈ Finset.Icc 1 q :=
    fun n _ ↦ Finset.mem_Icc.mpr (Real.canonicalResidue_bounds n hq)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hpart :
      (∑ a ∈ Finset.Icc 1 q,
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Real.canonicalResidue n q = a),
          g n * (Real.log n : ℂ) ^ k / (n : ℂ)) =
      ∑ a ∈ Finset.Icc 1 q,
        g a * ((Real.progressionStieltjesApprox k a q x : ℂ) +
          (Real.log x : ℂ) ^ (k + 1) / ((q : ℂ) * (k + 1))) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Real.canonicalResidue n q = a) =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]) := by
      ext n
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact Real.canonicalResidue_eq_iff ha n
    rw [hfilt]
    have dinner :
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          g n * (Real.log n : ℂ) ^ k / (n : ℂ)) =
        g a * ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          (Real.log n) ^ k / (n : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hmod : n ≡ a [MOD q] := (Finset.mem_filter.mp hn).2
      rw [periodic_eq_of_modEq hg hmod, mul_div_assoc]
    rw [dinner, Real.progressionStieltjesApprox_def]
    push_cast
    ring
  rw [hpart, Finset.sum_mul]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Integer-cutoff residue-class partition identity for a $q$-periodic function
$g : \mathbb{N} \to \mathbb{C}$ ($q > 0$). -/
theorem sum_Icc_periodic_logPow_div {g : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hg : Function.Periodic g q) (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n : ℂ) ^ k / (n : ℂ) =
      (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjesApprox k a q N : ℂ)) +
        (∑ a ∈ Finset.Icc 1 q, g a) *
          ((Real.log N : ℂ) ^ (k + 1) / ((q : ℂ) * (k + 1))) := by
  simpa only [Nat.floor_natCast] using sum_Icc_floor_periodic_logPow_div hq hg k (N : ℝ)

private lemma tendsto_sum_progressionStieltjesApprox_ofReal {g : ℕ → ℂ} (q k : ℕ) (hq : 0 < q) :
    Tendsto
      (fun x : ℝ ↦ ∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjesApprox k a q x : ℂ))
      atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) :=
  tendsto_sum_finset (Finset.Icc 1 q) fun a _ ↦
    tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_progressionStieltjesApprox k a hq))

/-- If $g : \mathbb{N} \to \mathbb{C}$ is $q$-periodic ($q > 0$) with vanishing period sum
$\sum_{a=1}^q g(a) = 0$, then the real-cutoff partial sums
$\sum_{1 \le n \le x} \frac{g(n) (\log n)^k}{n}$ converge as $x \to \infty$ to
$\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero {g : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (hsum : ∑ a ∈ Finset.Icc 1 q, g a = 0)
    (k : ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
      Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) := by
  refine (tendsto_sum_progressionStieltjesApprox_ofReal q k hq).congr fun x ↦ ?_
  rw [sum_Icc_floor_periodic_logPow_div hq hg k x, hsum, zero_mul, add_zero]

/-- If $g : \mathbb{N} \to \mathbb{C}$ is $q$-periodic ($q > 0$) with vanishing period sum
$\sum_{a=1}^q g(a) = 0$, then the ordered partial sums
$\sum_{n=1}^N \frac{g(n) (\log n)^k}{n}$ converge as $N \to \infty$ to
$\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero {g : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (hsum : ∑ a ∈ Finset.Icc 1 q, g a = 0)
    (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
      Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) := by
  refine ((tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero hq hg hsum k).comp
    tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  simp only [Function.comp_apply, Nat.floor_natCast]

/-- Knopfmacher's periodic convergence criterion (integer cutoffs): for a $q$-periodic function
$g : \mathbb{N} \to \mathbb{C}$ ($q > 0$) and any $k \in \mathbb{N}$, the ordered partial sums
$\sum_{n=1}^N \frac{g(n) (\log n)^k}{n}$ converge to a finite complex limit if and only if
$\sum_{a=1}^q g(a) = 0$. -/
theorem periodic_sum_eq_zero_iff_exists_tendsto_logPow_div {g : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      ∃ L : ℂ, Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
        Filter.atTop (𝓝 L) := by
  refine ⟨fun hsum ↦ ⟨_, tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero hq hg hsum k⟩, ?_⟩
  rintro ⟨L, hL⟩
  by_contra hne
  let C : ℂ := ∑ a ∈ Finset.Icc 1 q, g a
  have hC : C ≠ 0 := hne
  have hA : Tendsto
      (fun N : ℕ ↦ ∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjesApprox k a q N : ℂ))
      atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) :=
    (tendsto_sum_progressionStieltjesApprox_ofReal q k hq).comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun N : ℕ ↦ C * ((Real.log N : ℂ) ^ (k + 1) / ((q : ℂ) * (k + 1)))) atTop
      (𝓝 (L - ∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) :=
    (hL.sub hA).congr fun N ↦ by rw [sum_Icc_periodic_logPow_div hq hg k N]; dsimp only [C]; ring
  have hw_complex : Tendsto
      (fun N : ℕ ↦ (((Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1)) : ℝ) : ℂ)) atTop
      (𝓝 (C⁻¹ * (L - ∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ)))) :=
    (tendsto_const_nhds.mul hdiff).congr fun N ↦ by rw [inv_mul_cancel_left₀ hC]; push_cast; rfl
  have hw_real : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1))) atTop
      (𝓝 (C⁻¹ * (L - ∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hw_complex
  have hw_top : Tendsto (fun N : ℕ ↦ (Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1))) atTop atTop :=
    (((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  exact not_tendsto_nhds_of_tendsto_atTop hw_top _ hw_real

/-- Knopfmacher's periodic convergence criterion (real cutoffs): for a $q$-periodic function
$g : \mathbb{N} \to \mathbb{C}$ ($q > 0$) and any $k \in \mathbb{N}$, the real-cutoff partial sums
$\sum_{1 \le n \le x} \frac{g(n) (\log n)^k}{n}$ converge to a finite complex limit if and only if
$\sum_{a=1}^q g(a) = 0$. -/
theorem periodic_sum_eq_zero_iff_exists_tendsto_floor_logPow_div {g : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      ∃ L : ℂ, Filter.Tendsto
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
        Filter.atTop (𝓝 L) := by
  refine ⟨fun hsum ↦ ⟨_, tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero hq hg hsum k⟩,
    ?_⟩
  rintro ⟨L, hL⟩
  refine (periodic_sum_eq_zero_iff_exists_tendsto_logPow_div hq hg k).mpr ⟨L, ?_⟩
  refine (hL.comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  simp only [Function.comp_apply, Nat.floor_natCast]

/-- Combined Knopfmacher periodic convergence criterion and limit evaluation (integer cutoffs): for
a $q$-periodic function $g : \mathbb{N} \to \mathbb{C}$ ($q > 0$) and any $k \in \mathbb{N}$,
$\sum_{a=1}^q g(a) = 0$ holds if and only if $\sum_{n=1}^N \frac{g(n) (\log n)^k}{n}$ converges
and its limit equals $\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem periodic_sum_eq_zero_iff_tendsto_logPow_div {g : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      (∃ L : ℂ, Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
        Filter.atTop (𝓝 L)) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
        Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) := by
  refine ⟨fun hsum ↦ ?_, fun h ↦
    (periodic_sum_eq_zero_iff_exists_tendsto_logPow_div hq hg k).mpr h.1⟩
  have ht := tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero hq hg hsum k
  exact ⟨⟨_, ht⟩, ht⟩

/-- Combined Knopfmacher periodic convergence criterion and limit evaluation (real cutoffs): for a
$q$-periodic function $g : \mathbb{N} \to \mathbb{C}$ ($q > 0$) and any $k \in \mathbb{N}$,
$\sum_{a=1}^q g(a) = 0$ holds if and only if $\sum_{1 \le n \le x} \frac{g(n) (\log n)^k}{n}$
converges and its limit equals $\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem periodic_sum_eq_zero_iff_tendsto_floor_logPow_div {g : ℕ → ℂ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      (∃ L : ℂ, Filter.Tendsto
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
        Filter.atTop (𝓝 L)) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n : ℂ) ^ k / (n : ℂ))
        Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * (Real.progressionStieltjes k a q : ℂ))) := by
  refine ⟨fun hsum ↦ ?_, fun h ↦
    (periodic_sum_eq_zero_iff_exists_tendsto_floor_logPow_div hq hg k).mpr h.1⟩
  have ht := tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero hq hg hsum k
  exact ⟨⟨_, ht⟩, ht⟩

end Complex

namespace Real

/-! ### Real-Valued Periodic Criterion and Residue-Class Sum Identity -/

/-- Real-cutoff residue-class partition identity for a $q$-periodic function
$g : \mathbb{N} \to \mathbb{R}$ ($q > 0$). -/
theorem sum_Icc_floor_periodic_logPow_div {g : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hg : Function.Periodic g q) (k : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n) ^ k / (n : ℝ) =
      (∑ a ∈ Finset.Icc 1 q, g a * progressionStieltjesApprox k a q x) +
        (∑ a ∈ Finset.Icc 1 q, g a) *
          ((Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))) := by
  have hgℂ : Function.Periodic (fun n ↦ (g n : ℂ)) q := fun n ↦ congrArg Complex.ofReal (hg n)
  have h := Complex.sum_Icc_floor_periodic_logPow_div hq hgℂ k x
  refine Complex.ofReal_injective ?_
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_one] using h

/-- Integer-cutoff residue-class partition identity for a $q$-periodic function
$g : \mathbb{N} \to \mathbb{R}$ ($q > 0$). -/
theorem sum_Icc_periodic_logPow_div {g : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hg : Function.Periodic g q) (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n) ^ k / (n : ℝ) =
      (∑ a ∈ Finset.Icc 1 q, g a * progressionStieltjesApprox k a q N) +
        (∑ a ∈ Finset.Icc 1 q, g a) *
          ((Real.log N) ^ (k + 1) / ((q : ℝ) * (k + 1))) := by
  simpa only [Nat.floor_natCast] using sum_Icc_floor_periodic_logPow_div hq hg k (N : ℝ)

/-- Residue-class partition identity for generalized Euler--Stieltjes constants: for every modulus
$q > 0$ and $k \in \mathbb{N}$, $\sum_{a=1}^q \gamma_k(a, q) = \gamma_k(1, 1)$. -/
theorem sum_Icc_progressionStieltjes (k : ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ Finset.Icc 1 q, progressionStieltjes k a q = progressionStieltjes k 1 1 := by
  have hsum_approx : ∀ x : ℝ, ∑ a ∈ Finset.Icc 1 q, progressionStieltjesApprox k a q x =
      progressionStieltjesApprox k 1 1 x := fun x ↦ by
    have hconst : Function.Periodic (fun _ : ℕ ↦ (1 : ℝ)) q := fun _ ↦ rfl
    have hpart := sum_Icc_floor_periodic_logPow_div hq hconst k x
    simp only [one_mul, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      one_mul] at hpart
    have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hcancel : (q : ℝ) * ((Real.log x) ^ (k + 1) / ((q : ℝ) * (k + 1))) =
        (Real.log x) ^ (k + 1) / ((1 : ℝ) * (k + 1)) := by
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hqr, hk0]
    have hfilt1 : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≡ 1 [MOD 1]) = Finset.Icc 1 ⌊x⌋₊ :=
      Finset.filter_true_of_mem fun n _ ↦ Nat.modEq_one
    rw [progressionStieltjesApprox_def, hfilt1]; linarith
  exact tendsto_nhds_unique
    (tendsto_sum_finset (Finset.Icc 1 q) fun a _ ↦ tendsto_progressionStieltjesApprox k a hq)
    ((tendsto_progressionStieltjesApprox k 1 zero_lt_one).congr fun x ↦ (hsum_approx x).symm)

/-- If $g : \mathbb{N} \to \mathbb{R}$ is $q$-periodic ($q > 0$) with vanishing period sum
$\sum_{a=1}^q g(a) = 0$, then the real-cutoff partial sums
$\sum_{1 \le n \le x} \frac{g(n) (\log n)^k}{n}$ converge as $x \to \infty$ to
$\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero {g : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (hsum : ∑ a ∈ Finset.Icc 1 q, g a = 0) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n) ^ k / (n : ℝ))
      Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * progressionStieltjes k a q)) := by
  refine (tendsto_sum_finset (Finset.Icc 1 q) fun a _ ↦
    tendsto_const_nhds.mul (tendsto_progressionStieltjesApprox k a hq)).congr fun x ↦ ?_
  rw [sum_Icc_floor_periodic_logPow_div hq hg k x, hsum, zero_mul, add_zero]

/-- If $g : \mathbb{N} \to \mathbb{R}$ is $q$-periodic ($q > 0$) with vanishing period sum
$\sum_{a=1}^q g(a) = 0$, then the ordered partial sums
$\sum_{n=1}^N \frac{g(n) (\log n)^k}{n}$ converge as $N \to \infty$ to
$\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero {g : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (hsum : ∑ a ∈ Finset.Icc 1 q, g a = 0) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n) ^ k / (n : ℝ))
      Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * progressionStieltjes k a q)) :=
  ((tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero hq hg hsum k).comp
    tendsto_natCast_atTop_atTop).congr fun N ↦ by simp only [Function.comp_apply, Nat.floor_natCast]

/-- Knopfmacher's periodic convergence criterion for real-valued sequences (integer cutoffs): for a
$q$-periodic function $g : \mathbb{N} \to \mathbb{R}$ ($q > 0$) and any $k \in \mathbb{N}$, the
ordered partial sums $\sum_{n=1}^N \frac{g(n) (\log n)^k}{n}$ converge to a finite real limit if
and only if $\sum_{a=1}^q g(a) = 0$. -/
theorem periodic_sum_eq_zero_iff_exists_tendsto_logPow_div {g : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      ∃ L : ℝ, Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n) ^ k / (n : ℝ))
        Filter.atTop (𝓝 L) := by
  refine ⟨fun hsum ↦ ⟨_, tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero hq hg hsum k⟩, ?_⟩
  rintro ⟨L, hL⟩
  have hgℂ : Function.Periodic (fun n ↦ (g n : ℂ)) q := fun n ↦ congrArg Complex.ofReal (hg n)
  have hLℂ : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (g n : ℂ) * (Real.log n : ℂ) ^ k / (n : ℂ))
      atTop (𝓝 (L : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hL).congr fun N ↦ by
      simp only [Function.comp_apply]; push_cast; rfl
  have h0ℂ : ∑ a ∈ Finset.Icc 1 q, (g a : ℂ) = 0 :=
    (Complex.periodic_sum_eq_zero_iff_exists_tendsto_logPow_div hq hgℂ k).mpr ⟨L, hLℂ⟩
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sum, Complex.ofReal_zero] using h0ℂ)

/-- Knopfmacher's periodic convergence criterion for real-valued sequences (real cutoffs): for a
$q$-periodic function $g : \mathbb{N} \to \mathbb{R}$ ($q > 0$) and any $k \in \mathbb{N}$, the
real-cutoff partial sums $\sum_{1 \le n \le x} \frac{g(n) (\log n)^k}{n}$ converge to a finite real
limit if and only if $\sum_{a=1}^q g(a) = 0$. -/
theorem periodic_sum_eq_zero_iff_exists_tendsto_floor_logPow_div {g : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      ∃ L : ℝ, Filter.Tendsto
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n) ^ k / (n : ℝ))
        Filter.atTop (𝓝 L) := by
  refine ⟨fun hsum ↦ ⟨_, tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero hq hg hsum k⟩,
    fun ⟨L, hL⟩ ↦ (periodic_sum_eq_zero_iff_exists_tendsto_logPow_div hq hg k).mpr ⟨L, ?_⟩⟩
  exact (hL.comp tendsto_natCast_atTop_atTop).congr fun N ↦ by
    simp only [Function.comp_apply, Nat.floor_natCast]

/-- Combined Knopfmacher periodic convergence criterion and limit evaluation (integer cutoffs): for
a $q$-periodic function $g : \mathbb{N} \to \mathbb{R}$ ($q > 0$) and any $k \in \mathbb{N}$,
$\sum_{a=1}^q g(a) = 0$ holds if and only if $\sum_{n=1}^N \frac{g(n) (\log n)^k}{n}$ converges
and its limit equals $\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem periodic_sum_eq_zero_iff_tendsto_logPow_div {g : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      (∃ L : ℝ, Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n) ^ k / (n : ℝ))
        Filter.atTop (𝓝 L)) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n * (Real.log n) ^ k / (n : ℝ))
        Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * progressionStieltjes k a q)) := by
  refine ⟨fun hsum ↦ ?_, fun h ↦
    (periodic_sum_eq_zero_iff_exists_tendsto_logPow_div hq hg k).mpr h.1⟩
  have ht := tendsto_sum_Icc_periodic_logPow_div_of_sum_eq_zero hq hg hsum k
  exact ⟨⟨_, ht⟩, ht⟩

/-- Combined Knopfmacher periodic convergence criterion and limit evaluation (real cutoffs): for a
$q$-periodic function $g : \mathbb{N} \to \mathbb{R}$ ($q > 0$) and any $k \in \mathbb{N}$,
$\sum_{a=1}^q g(a) = 0$ holds if and only if $\sum_{1 \le n \le x} \frac{g(n) (\log n)^k}{n}$
converges and its limit equals $\sum_{a=1}^q g(a)\,\gamma_k(a, q)$. -/
theorem periodic_sum_eq_zero_iff_tendsto_floor_logPow_div {g : ℕ → ℝ} {q : ℕ}
    (hq : 0 < q) (hg : Function.Periodic g q) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, g a = 0 ↔
      (∃ L : ℝ, Filter.Tendsto
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n) ^ k / (n : ℝ))
        Filter.atTop (𝓝 L)) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * (Real.log n) ^ k / (n : ℝ))
        Filter.atTop (𝓝 (∑ a ∈ Finset.Icc 1 q, g a * progressionStieltjes k a q)) := by
  refine ⟨fun hsum ↦ ?_, fun h ↦
    (periodic_sum_eq_zero_iff_exists_tendsto_floor_logPow_div hq hg k).mpr h.1⟩
  have ht := tendsto_sum_Icc_floor_periodic_logPow_div_of_sum_eq_zero hq hg hsum k
  exact ⟨⟨_, ht⟩, ht⟩

end Real

end PaperLib
