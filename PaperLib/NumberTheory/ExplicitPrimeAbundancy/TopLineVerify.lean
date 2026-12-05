module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.EulerMaclaurinZeta

/-!
# Sound Pure-`Nat` Verifier for $\mathrm{Re}\,\zeta(\sigma + \tfrac{4005}{2} i) > 0$

This module verifies that $\mathrm{Re}\,\zeta(\sigma + \frac{4005}{2} i) > 0$ uniformly
for all $\sigma \in [\frac{1}{2}, 2]$, using the order-3 Euler–Maclaurin interval lower bound
`re_riemannZeta_ge_of_em3_interval` with $N = 550$ evaluated over 7 subintervals of
$[\frac{1}{2}, 2]$ by pure-`Nat` fixed-point arithmetic (`FixedLogExp`).

## Main Results
- `Nat.ExplicitPrimeAbundancy.re_riemannZeta_two_add_im_pos`:
  $\mathrm{Re}\,\zeta(2 + i t) > 0$ for every $t \in \mathbb{R}$.
- `Nat.ExplicitPrimeAbundancy.re_riemannZeta_topLine_pos`:
  $\mathrm{Re}\,\zeta(\sigma + \frac{4005}{2} i) > 0$ for every $\sigma \in [\frac{1}{2}, 2]$.
-/

@[expose] public section

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

/-! ### Pure-`Nat` Blocked Evaluator for the Top Horizontal Line -/

/-- One signed fixed-point summand for `re_riemannZeta_ge_of_em3_interval` at `t = 4005 / 2`. -/
private def topTerm (s0 s1 n : ℕ) : Bool × ℕ :=
  let ln := logFix (n * 1000000000)
  let cs := (cosSinSigned (true, (4005 * ln) / 2)).1
  let w := expNegFix (((cond cs.1 s1 s0) * ln) / 1000)
  (cs.1, (w * cs.2) / 1000000000)

/-- Non-tail-recursive inner sum of `len` consecutive terms starting at `n` (depth `≤ 22`). -/
private def topRunSum (s0 s1 : ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (0, 0)
  | n, len + 1 =>
    let tm := topTerm s0 s1 n
    let rest := topRunSum s0 s1 (n + 1) len
    (cond tm.1 (rest.1 + tm.2) rest.1, cond tm.1 rest.2 (rest.2 + tm.2))

/-- Non-tail-recursive outer sum of `blocks` runs of length `22` (total depth `≤ 47`). -/
private def topBlockSum (s0 s1 : ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (0, 0)
  | n, blocks + 1 =>
    let blk := topRunSum s0 s1 n 22
    let rest := topBlockSum s0 s1 (n + 22) blocks
    (blk.1 + rest.1, blk.2 + rest.2)

/-- Pure-`Nat` error-budget inequality check for the top-line interval verifier. -/
private def checkTopCore (w0N : ℕ) (pn : ℕ × ℕ) : Bool :=
  let e1 := (1100 * w0N) / 4005 + 1
  let e2 := w0N / 2 + 1
  let e3 := (2003 * w0N) / 6600 + 1
  let e4 := (2003 * 2003 * 2003 * w0N) / (720 * 550 * 550 * 550) + 1
  let e5 := (2003 * 2003 * 2003 * 2003 * 2003 * w0N) /
    (18000 * 550 * 550 * 550 * 550) + 1
  let efix := 4200 * 550
  Nat.blt (pn.2 + e1 + e2 + e3 + e4 + e5 + efix) pn.1

/-- Pure-`Nat` checker verifying `Re ζ(σ + (4005 / 2) * I) > 0` for `σ ∈ [s0 / 1000, s1 / 1000]`. -/
private def checkTopInterval (s0 s1 : ℕ) : Bool :=
  match Nat.ble 500 s0 with
  | false => false
  | true =>
    match Nat.ble s0 s1 with
    | false => false
    | true =>
      match Nat.ble s1 2000 with
      | false => false
      | true =>
        checkTopCore (expNegFix ((s0 * logFix 550000000000) / 1000) + 55)
          (topBlockSum s0 s1 1 25)

/-! ### Positivity on the Right Edge `Re s = 2` -/

/-- Positivity of `Re ζ(2 + t * I)` for every real `t` via the Dirichlet series. -/
theorem re_riemannZeta_two_add_im_pos (t : ℝ) :
    0 < (riemannZeta ((2 : ℂ) + (t : ℂ) * I)).re := by
  have hs_ne : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h; have := congr_arg Complex.re h; norm_num at this
  have hts : riemannZeta ((2 : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, 1 / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) :=
    zeta_eq_tsum_one_div_nat_cpow (by simp)
  rw [hts]
  have hsumm : Summable fun n : ℕ ↦ 1 / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ)))
      (Real.summable_nat_rpow.mpr (by norm_num)) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [Complex.zero_cpow hs_ne]
    · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp, Real.rpow_neg (Nat.cast_nonneg n), one_div]
  rw [Complex.re_tsum hsumm]
  have hre_summ : Summable fun n : ℕ ↦ (1 / (n : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)).re :=
    Complex.reCLM.summable hsumm
  have hsplit2 := hre_summ.sum_add_tsum_nat_add 2
  have hsum_range2 : ∑ i ∈ Finset.range 2,
      (1 / (i : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)).re = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Complex.zero_cpow hs_ne]
  have hsumm_norm_tail : Summable fun k : ℕ ↦
      ‖(1 / ((k + 2 : ℕ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)).re‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ Complex.abs_re_le_norm _)
      (hsumm.comp_injective (add_left_injective 2)).norm
  have hsumm_tail : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      (add_left_injective 2)
    refine h.congr fun k ↦ ?_
    simp [Function.comp, one_div]
  have htail_bound : |∑' k : ℕ, (1 / ((k + 2 : ℕ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)).re| ≤
      ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    refine (norm_tsum_le_tsum_norm hsumm_norm_tail).trans ?_
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_norm_tail hsumm_tail
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega),
      show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have htail_lt : ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
    have hsp := hsumm_tail.sum_add_tsum_nat_add 1
    have h0 : ∑ k ∈ Finset.range 1, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
    have htel_has : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) -
        (1 : ℝ) / ((k + 3 : ℕ) : ℝ)) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - (1 : ℝ) / ((k + 3 : ℕ) : ℝ)) =
            1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
          intro N; induction N with
          | zero => norm_num
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have hzero : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 2 : ℕ) : ℝ))
            Filter.atTop (nhds 0) := by
          refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          rw [one_div]; ring_nf
        simpa using tendsto_const_nhds.sub hzero
      · intro k
        have h1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have h2 : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have := one_div_le_one_div_of_le h1 h2
        linarith
    have htail1 : ∑' k : ℕ, (1 : ℝ) / (((k + 1) + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [← htel_has.tsum_eq]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        (hsumm_tail.comp_injective (add_left_injective 1)) htel_has.summable
      have hk1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      rw [show (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) by
        field_simp [hk1.ne', hk2.ne']; push_cast; ring]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hcast : (((k + 1 + 2 : ℕ) : ℝ)) = ((k + 3 : ℕ) : ℝ) := by congr 1
      rw [hcast, sq]; exact mul_le_mul_of_nonneg_right this hk2.le
    linarith
  rw [← hsplit2, hsum_range2]
  linarith [(abs_le.mp (htail_bound.trans htail_lt)).1]

/-! ### Soundness of the Top-Line Verifier -/

private lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Real.cos_sub_cos x y
  rw [h, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * |(x - y) / 2| :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by norm_num)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

private lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hle)
  have h0 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), neg_sub]
  have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
    have := Real.add_one_le_exp (-(y - x)); linarith
  have h2 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [h2]
  calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
      ≤ 1 * (y - x) :=
        _root_.mul_le_mul hexp_le (by linarith)
          (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(y - x) ≤ 0)])
          (by norm_num)
    _ = y - x := one_mul _

private lemma abs_piecewise_mul_sub_le {A B x y : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    |(if 0 ≤ x then A else B) * x - (if 0 ≤ y then A else B) * y| ≤ |x - y| := by
  split_ifs with hx hy hy
  · rw [← mul_sub, abs_mul, abs_of_nonneg hA0]
    exact mul_le_of_le_one_left (abs_nonneg _) hA1
  · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)]; nlinarith
  · rw [← mul_sub, abs_mul, abs_of_nonneg hB0]
    exact mul_le_of_le_one_left (abs_nonneg _) hB1

private lemma fxVal_abs_le_one (p : Bool × ℕ) (hp : p.2 ≤ 1000000000) : |fxVal p| ≤ 1 := by
  rcases p with ⟨b, m⟩
  have h1 : (m : ℝ) / 1000000000 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hp
  have hm : (0 : ℝ) ≤ (m : ℝ) / 1000000000 := by positivity
  cases b
  · simp only [fxVal_false, abs_neg, abs_of_nonneg hm]; exact h1
  · simp only [fxVal_true, abs_of_nonneg hm]; exact h1

private lemma fxVal_mul_natDiv_err (p : Bool × ℕ) (w : ℕ) :
    |fxVal (p.1, (w * p.2) / 1000000000) - ((w : ℕ) : ℝ) / 1000000000 * fxVal p| ≤
      1 / 1000000000 := by
  rcases p with ⟨b, m⟩
  have hdiv := abs_natDiv_scale_le (a := w * m) (b := 1000000000) (by omega)
    (by norm_num : (0 : ℝ) < 1000000000)
  have hdiv' : |(((w * m) / 1000000000 : ℕ) : ℝ) / 1000000000 -
      ((w : ℝ) / 1000000000) * ((m : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
    have : ((w * m : ℕ) : ℝ) / (1000000000 : ℕ) / 1000000000 =
        ((w : ℝ) / 1000000000) * ((m : ℝ) / 1000000000) := by push_cast; ring
    rwa [this] at hdiv
  cases b
  · simp only [fxVal_false]
    rw [show -((((w * m) / 1000000000 : ℕ) : ℝ) / 1000000000) -
        ((w : ℝ) / 1000000000) * -((m : ℝ) / 1000000000) =
        -((((w * m) / 1000000000 : ℕ) : ℝ) / 1000000000 -
          ((w : ℝ) / 1000000000) * ((m : ℝ) / 1000000000)) by ring, abs_neg]
    exact hdiv'
  · simpa only [fxVal_true] using hdiv'

private lemma fxVal_piecewise_eq (p : Bool × ℕ) (s0 s1 n : ℕ) :
    (n : ℝ) ^ (-(((cond p.1 s1 s0 : ℕ) : ℝ) / 1000)) * fxVal p =
      (if 0 ≤ fxVal p then (n : ℝ) ^ (-((s1 : ℝ) / 1000))
        else (n : ℝ) ^ (-((s0 : ℝ) / 1000))) * fxVal p := by
  rcases p with ⟨b, m⟩
  cases b
  · by_cases hm : m = 0
    · subst hm; simp [fxVal_false]
    · have hpos : (0 : ℝ) < (m : ℝ) / 1000000000 :=
        _root_.div_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (by norm_num)
      have hneg : ¬ (0 : ℝ) ≤ fxVal (false, m) := by simp only [fxVal_false]; linarith
      rw [Bool.cond_false, ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
  · have hnn : (0 : ℝ) ≤ fxVal (true, m) := by simp only [fxVal_true]; positivity
    rw [Bool.cond_true, ite_eq_left_iff.mpr fun h ↦ absurd hnn h]

private lemma log_le_seven_of_le_550 {n : ℕ} (hn1 : 1 ≤ n) (hn550 : n ≤ 550) :
    Real.log (n : ℝ) ≤ 7 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp : (550 : ℝ) ≤ Real.exp 7 := by
    have h := Real.sum_le_exp_of_nonneg (x := (7 : ℝ)) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hn_le : (n : ℝ) ≤ Real.exp 7 :=
    (by exact_mod_cast hn550 : (n : ℝ) ≤ 550).trans hexp
  rw [← Real.log_exp 7]
  exact Real.log_le_log hn_pos hn_le

private lemma expNeg_rpow_err {s n : ℕ} (hs : s ≤ 2000) (hn1 : 1 ≤ n) (hn550 : n ≤ 550) :
    let ln := logFix (n * 1000000000)
    let w := expNegFix ((s * ln) / 1000)
    |((w : ℕ) : ℝ) / 1000000000 - (n : ℝ) ^ (-((s : ℝ) / 1000))| ≤ 55 / 1000000000 := by
  intro ln w
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hln_err : |((ln : ℕ) : ℝ) / 1000000000 - Real.log n| ≤ 2 / 1000000000 := by
    have h := logFix_sound (a := n * 1000000000) (by omega) (by omega)
    have heq : ((n * 1000000000 : ℕ) : ℝ) / 1000000000 = (n : ℝ) := by push_cast; ring
    rwa [heq] at h
  have hln_le : ln ≤ 8000000000 := by
    have h1 := log_le_seven_of_le_550 hn1 hn550
    have h2 : (ln : ℝ) / 1000000000 ≤ 8 := by linarith [(abs_le.mp hln_err).2]
    rw [div_le_iff₀ (by norm_num)] at h2
    exact_mod_cast (by linarith : (ln : ℝ) ≤ 8000000000)
  set arg := (s * ln) / 1000
  have harg_le : arg ≤ 20000000000 := by
    dsimp [arg]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  have hw_err := expNegFix_sound harg_le
  have harg_err : |((arg : ℕ) : ℝ) / 1000000000 - ((s : ℝ) / 1000) * Real.log n| ≤
      5 / 1000000000 := by
    have hdiv := abs_natDiv_scale_le (a := s * ln) (b := 1000) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |((arg : ℕ) : ℝ) / 1000000000 -
        ((s : ℝ) / 1000) * ((ln : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
      have : ((s * ln : ℕ) : ℝ) / (1000 : ℕ) / 1000000000 =
          ((s : ℝ) / 1000) * ((ln : ℝ) / 1000000000) := by push_cast; ring
      rwa [this] at hdiv
    have hs_r : (s : ℝ) / 1000 ≤ 2 := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : s ≤ 2000)
    have hmul : |((s : ℝ) / 1000) * ((ln : ℝ) / 1000000000) -
        ((s : ℝ) / 1000) * Real.log n| ≤ 4 / 1000000000 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc ((s : ℝ) / 1000) * |((ln : ℕ) : ℝ) / 1000000000 - Real.log n|
          ≤ 2 * (2 / 1000000000) :=
            _root_.mul_le_mul hs_r hln_err (abs_nonneg _) (by norm_num)
        _ = 4 / 1000000000 := by ring
    exact (abs_sub_le _ (((s : ℝ) / 1000) * ((ln : ℝ) / 1000000000)) _).trans (by linarith)
  have hexp_eq : (n : ℝ) ^ (-((s : ℝ) / 1000)) = Real.exp (-(((s : ℝ) / 1000) * Real.log n)) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hexp_err : |Real.exp (-(((arg : ℕ) : ℝ) / 1000000000)) - (n : ℝ) ^ (-((s : ℝ) / 1000))| ≤
      5 / 1000000000 := by
    rw [hexp_eq]
    exact (abs_exp_neg_sub_le (by positivity)
      (mul_nonneg (by positivity) (Real.log_nonneg hn1_r))).trans harg_err
  exact (abs_sub_le _ (Real.exp (-(((arg : ℕ) : ℝ) / 1000000000))) _).trans
    (by linarith [hw_err, hexp_err])

private lemma topTerm_core_sound {s0 s1 n w : ℕ} {cs : Bool × ℕ}
    (hn1 : 1 ≤ n) (hcs_abs1 : |fxVal cs| ≤ 1)
    (hcs_err : |fxVal cs - Real.cos ((4005 / 2 : ℝ) * Real.log n)| ≤ 4051 / 1000000000)
    (hw_err : |((w : ℕ) : ℝ) / 1000000000 -
        (n : ℝ) ^ (-(((cond cs.1 s1 s0 : ℕ) : ℝ) / 1000))| ≤ 55 / 1000000000) :
    let σ₀ : ℝ := (s0 : ℝ) / 1000
    let σ₁ : ℝ := (s1 : ℝ) / 1000
    let c : ℝ := Real.cos ((4005 / 2 : ℝ) * Real.log n)
    |fxVal (cs.1, (w * cs.2) / 1000000000) -
        (if 0 ≤ c then (n : ℝ) ^ (-σ₁) else (n : ℝ) ^ (-σ₀)) * c| ≤
      4200 / 1000000000 := by
  intro σ₀ σ₁ c
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hdiv_err := fxVal_mul_natDiv_err cs w
  have hmul_err : |((w : ℕ) : ℝ) / 1000000000 * fxVal cs -
      (n : ℝ) ^ (-(((cond cs.1 s1 s0 : ℕ) : ℝ) / 1000)) * fxVal cs| ≤ 55 / 1000000000 := by
    rw [← sub_mul, abs_mul]
    calc |((w : ℕ) : ℝ) / 1000000000 - (n : ℝ) ^ (-(((cond cs.1 s1 s0 : ℕ) : ℝ) / 1000))| *
            |fxVal cs|
        ≤ (55 / 1000000000) * 1 :=
          _root_.mul_le_mul hw_err hcs_abs1 (abs_nonneg _) (by norm_num)
      _ = 55 / 1000000000 := mul_one _
  have hpw_eq := fxVal_piecewise_eq cs s0 s1 n
  have hA0 : (0 : ℝ) ≤ (n : ℝ) ^ (-σ₁) := Real.rpow_nonneg hn_pos.le _
  have hA1 : (n : ℝ) ^ (-σ₁) ≤ 1 := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1_r (by positivity))
  have hB0 : (0 : ℝ) ≤ (n : ℝ) ^ (-σ₀) := Real.rpow_nonneg hn_pos.le _
  have hB1 : (n : ℝ) ^ (-σ₀) ≤ 1 := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1_r (by positivity))
  have hlip := abs_piecewise_mul_sub_le hA0 hA1 hB0 hB1 (x := fxVal cs) (y := c)
  have hstep1 : |fxVal (cs.1, (w * cs.2) / 1000000000) -
      (n : ℝ) ^ (-(((cond cs.1 s1 s0 : ℕ) : ℝ) / 1000)) * fxVal cs| ≤ 56 / 1000000000 :=
    (abs_sub_le _ (((w : ℕ) : ℝ) / 1000000000 * fxVal cs) _).trans (by linarith)
  rw [hpw_eq] at hstep1
  exact (abs_sub_le _ ((if 0 ≤ fxVal cs then (n : ℝ) ^ (-σ₁) else (n : ℝ) ^ (-σ₀)) * fxVal cs)
    _).trans (by linarith [hstep1, hlip, hcs_err])

private lemma topTerm_sound {s0 s1 n : ℕ}
    (_hs0 : 500 ≤ s0) (hs01 : s0 ≤ s1) (hs1 : s1 ≤ 2000) (hn1 : 1 ≤ n) (hn550 : n ≤ 550) :
    let σ₀ : ℝ := (s0 : ℝ) / 1000
    let σ₁ : ℝ := (s1 : ℝ) / 1000
    let c : ℝ := Real.cos ((4005 / 2 : ℝ) * Real.log n)
    |fxVal (topTerm s0 s1 n) -
        (if 0 ≤ c then (n : ℝ) ^ (-σ₁) else (n : ℝ) ^ (-σ₀)) * c| ≤
      4200 / 1000000000 := by
  dsimp only [topTerm]
  refine topTerm_core_sound hn1 ?_ ?_ ?_
  · exact fxVal_abs_le_one _ (cosSinSigned_mag_le _).1
  · have hln_err : |((logFix (n * 1000000000) : ℕ) : ℝ) / 1000000000 - Real.log n| ≤
        2 / 1000000000 := by
      have h := logFix_sound (a := n * 1000000000) (by omega) (by omega)
      have heq : ((n * 1000000000 : ℕ) : ℝ) / 1000000000 = (n : ℝ) := by push_cast; ring
      rwa [heq] at h
    have hln_le : logFix (n * 1000000000) ≤ 8000000000 := by
      have h1 := log_le_seven_of_le_550 hn1 hn550
      have h2 : (logFix (n * 1000000000) : ℝ) / 1000000000 ≤ 8 := by
        linarith [(abs_le.mp hln_err).2]
      rw [div_le_iff₀ (by norm_num)] at h2
      exact_mod_cast (by linarith : (logFix (n * 1000000000) : ℝ) ≤ 8000000000)
    have hang_le : (4005 * logFix (n * 1000000000)) / 2 ≤ 20000000000000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
    have hang_err : |((((4005 * logFix (n * 1000000000)) / 2 : ℕ) : ℝ) / 1000000000) -
        (4005 / 2 : ℝ) * Real.log n| ≤ 4006 / 1000000000 := by
      have hdiv := abs_natDiv_scale_le (a := 4005 * logFix (n * 1000000000)) (b := 2) (by omega)
        (by norm_num : (0 : ℝ) < 1000000000)
      have hdiv' : |((((4005 * logFix (n * 1000000000)) / 2 : ℕ) : ℝ) / 1000000000) -
          (4005 / 2 : ℝ) * ((logFix (n * 1000000000) : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
        have : ((4005 * logFix (n * 1000000000) : ℕ) : ℝ) / (2 : ℕ) / 1000000000 =
            (4005 / 2 : ℝ) * ((logFix (n * 1000000000) : ℝ) / 1000000000) := by push_cast; ring
        rwa [this] at hdiv
      have hmul : |(4005 / 2 : ℝ) * ((logFix (n * 1000000000) : ℝ) / 1000000000) -
          (4005 / 2 : ℝ) * Real.log n| ≤ 4005 / 1000000000 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]; linarith
      exact (abs_sub_le _ ((4005 / 2 : ℝ) * ((logFix (n * 1000000000) : ℝ) / 1000000000)) _).trans
        (by linarith)
    have htrig := (cosSinSigned_sound (ang := (true, (4005 * logFix (n * 1000000000)) / 2))
      hang_le).1
    simp only [fxVal_true] at htrig
    have hlip := abs_cos_sub_le ((((4005 * logFix (n * 1000000000)) / 2 : ℕ) : ℝ) / 1000000000)
      ((4005 / 2 : ℝ) * Real.log n)
    exact (abs_sub_le _ (Real.cos
      ((((4005 * logFix (n * 1000000000)) / 2 : ℕ) : ℝ) / 1000000000)) _).trans
      (by linarith [htrig, hlip, hang_err])
  · have hcond : ∀ (b : Bool) (a c B : ℕ), a ≤ B → c ≤ B → cond b a c ≤ B := by
      intro b a c B ha hc; cases b <;> simpa
    exact expNeg_rpow_err (hcond _ s1 s0 2000 hs1 (by omega)) hn1 hn550

private lemma cond_sub_step (p q : ℕ) (tm : Bool × ℕ) :
    (((cond tm.1 (p + tm.2) p : ℕ) : ℝ) - ((cond tm.1 q (q + tm.2) : ℕ) : ℝ)) / 1000000000 =
      ((p : ℝ) - (q : ℝ)) / 1000000000 + fxVal tm := by
  rcases tm with ⟨b, m⟩
  cases b <;> simp [fxVal_true, fxVal_false] <;> ring

private lemma topRunSum_sound {s0 s1 : ℕ}
    (hs0 : 500 ≤ s0) (hs01 : s0 ≤ s1) (hs1 : s1 ≤ 2000) :
    ∀ (len n : ℕ), 1 ≤ n → n + len ≤ 551 →
      let pn := topRunSum s0 s1 n len
      let σ₀ : ℝ := (s0 : ℝ) / 1000
      let σ₁ : ℝ := (s1 : ℝ) / 1000
      |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
          ∑ k ∈ Finset.Ico n (n + len),
            (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-σ₁)
              else (k : ℝ) ^ (-σ₀)) * Real.cos ((4005 / 2 : ℝ) * Real.log k)| ≤
        (len : ℝ) * (4200 / 1000000000) := by
  intro len
  induction len with
  | zero => intro n _ _; simp [topRunSum]
  | succ len ih =>
    intro n hn1 hle
    dsimp only [topRunSum]
    set tm := topTerm s0 s1 n
    set rest := topRunSum s0 s1 (n + 1) len
    have hrest := ih (n + 1) (by omega) (by omega)
    have htm := topTerm_sound hs0 hs01 hs1 hn1 (by omega : n ≤ 550)
    have hval := cond_sub_step rest.1 rest.2 tm
    rw [hval]
    have hsplit : ∑ k ∈ Finset.Ico n (n + (len + 1)),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k) =
        (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log n) then (n : ℝ) ^ (-((s1 : ℝ) / 1000))
          else (n : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log n) +
        ∑ k ∈ Finset.Ico (n + 1) (n + 1 + len),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k) := by
      rw [show n + (len + 1) = n + 1 + len by omega,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : n < n + 1 + len)]
    rw [hsplit]
    have hsp : (((rest.1 : ℝ) - (rest.2 : ℝ)) / 1000000000 + fxVal tm) -
        ((if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log n) then (n : ℝ) ^ (-((s1 : ℝ) / 1000))
          else (n : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log n) +
         ∑ k ∈ Finset.Ico (n + 1) (n + 1 + len),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) =
        (((rest.1 : ℝ) - (rest.2 : ℝ)) / 1000000000 -
         ∑ k ∈ Finset.Ico (n + 1) (n + 1 + len),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) +
        (fxVal tm -
         (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log n) then (n : ℝ) ^ (-((s1 : ℝ) / 1000))
          else (n : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log n)) := by
      ring
    rw [hsp, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith [hrest, htm])

private lemma topBlockSum_sound {s0 s1 : ℕ}
    (hs0 : 500 ≤ s0) (hs01 : s0 ≤ s1) (hs1 : s1 ≤ 2000) :
    ∀ (blocks n : ℕ), 1 ≤ n → n + 22 * blocks ≤ 551 →
      let pn := topBlockSum s0 s1 n blocks
      let σ₀ : ℝ := (s0 : ℝ) / 1000
      let σ₁ : ℝ := (s1 : ℝ) / 1000
      |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
          ∑ k ∈ Finset.Ico n (n + 22 * blocks),
            (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-σ₁)
              else (k : ℝ) ^ (-σ₀)) * Real.cos ((4005 / 2 : ℝ) * Real.log k)| ≤
        ((22 * blocks : ℕ) : ℝ) * (4200 / 1000000000) := by
  intro blocks
  induction blocks with
  | zero => intro n _ _; simp [topBlockSum]
  | succ blocks ih =>
    intro n hn1 hle
    dsimp only [topBlockSum]
    set blk := topRunSum s0 s1 n 22
    set rest := topBlockSum s0 s1 (n + 22) blocks
    have hblk := topRunSum_sound hs0 hs01 hs1 22 n hn1 (by omega)
    have hrest := ih (n + 22) (by omega) (by omega)
    have hsplit : ∑ k ∈ Finset.Ico n (n + 22 * (blocks + 1)),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k) =
        (∑ k ∈ Finset.Ico n (n + 22),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) +
        (∑ k ∈ Finset.Ico (n + 22) (n + 22 + 22 * blocks),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) := by
      rw [show n + 22 * (blocks + 1) = n + 22 + 22 * blocks by omega]
      exact (Finset.sum_Ico_consecutive _ (by omega : n ≤ n + 22)
        (by omega : n + 22 ≤ n + 22 + 22 * blocks)).symm
    rw [hsplit]
    have hsp : ((((blk.1 + rest.1 : ℕ) : ℝ) - ((blk.2 + rest.2 : ℕ) : ℝ)) / 1000000000) -
        ((∑ k ∈ Finset.Ico n (n + 22),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) +
         (∑ k ∈ Finset.Ico (n + 22) (n + 22 + 22 * blocks),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k))) =
        (((blk.1 : ℝ) - (blk.2 : ℝ)) / 1000000000 -
         ∑ k ∈ Finset.Ico n (n + 22),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) +
        (((rest.1 : ℝ) - (rest.2 : ℝ)) / 1000000000 -
         ∑ k ∈ Finset.Ico (n + 22) (n + 22 + 22 * blocks),
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log k) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log k)) := by
      push_cast; ring
    rw [hsp]
    have hcast : ((22 * (blocks + 1) : ℕ) : ℝ) = (22 : ℝ) + ((22 * blocks : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact (abs_add_le _ _).trans (by linarith [hblk, hrest])

private lemma re_riemannZeta_pos_of_top_data {s0 s1 w0N : ℕ} {pn : ℕ × ℕ}
    (hs0 : 500 ≤ s0) (hs01 : s0 ≤ s1) (hs1 : s1 ≤ 2000)
    (hsum_err : |((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
        ∑ k ∈ Finset.Icc (1 : ℕ) 550,
          (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log (k : ℝ)) then (k : ℝ) ^ (-((s1 : ℝ) / 1000))
            else (k : ℝ) ^ (-((s0 : ℝ) / 1000))) * Real.cos ((4005 / 2 : ℝ) * Real.log (k : ℝ))| ≤
      (550 : ℝ) * (4200 / 1000000000))
    (hw0_ub : (550 : ℝ) ^ (-((s0 : ℝ) / 1000)) ≤ (w0N : ℝ) / 1000000000)
    (hok : checkTopCore w0N pn = true) :
    ∀ σ : ℝ, (s0 : ℝ) / 1000 ≤ σ → σ ≤ (s1 : ℝ) / 1000 →
      0 < (riemannZeta ((σ : ℂ) + (4005 / 2 : ℝ) * I)).re := by
  intro σ hlo hhi
  set σ₀ : ℝ := (s0 : ℝ) / 1000
  set σ₁ : ℝ := (s1 : ℝ) / 1000
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := by
    dsimp [σ₀]; rw [le_div_iff₀ (by norm_num)]
    have : (500 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0
    linarith
  have hσ₁_hi : σ₁ ≤ 2 := by
    dsimp [σ₁]; rw [div_le_iff₀ (by norm_num)]
    have : (s1 : ℝ) ≤ (2000 : ℝ) := by exact_mod_cast hs1
    linarith
  have hbase := re_riemannZeta_ge_of_em3_interval (N := 550) (by omega)
    (σ₀ := σ₀) (σ₁ := σ₁) (σ := σ) (t := 4005 / 2)
    (by linarith) hlo hhi (by norm_num)
  have h550 : ((550 : ℕ) : ℝ) = (550 : ℝ) := by norm_num
  rw [h550] at hbase
  have hsq_le : ∀ k : ℝ, 0 ≤ k → k ≤ 4 →
      Real.sqrt ((σ₁ + k) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 := by
    intro k hk0 hk4
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · have h01 : σ₀ ≤ σ₁ := by dsimp [σ₀, σ₁]; gcongr
      nlinarith [hσ₀_lo, hσ₁_hi]
  have hsq0 : Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 := by
    simpa using hsq_le 0 le_rfl (by norm_num)
  have hsq1 : Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 :=
    hsq_le 1 (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 :=
    hsq_le 2 (by norm_num) (by norm_num)
  have hsq3 : Real.sqrt ((σ₁ + 3) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 :=
    hsq_le 3 (by norm_num) (by norm_num)
  have hsq4 : Real.sqrt ((σ₁ + 4) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 :=
    hsq_le 4 (by norm_num) le_rfl
  dsimp only [checkTopCore] at hok
  have hlt := blt_true hok
  set e1 := (1100 * w0N) / 4005 + 1
  set e2 := w0N / 2 + 1
  set e3 := (2003 * w0N) / 6600 + 1
  set e4 := (2003 * 2003 * 2003 * w0N) / (720 * 550 * 550 * 550) + 1
  set e5 := (2003 * 2003 * 2003 * 2003 * 2003 * w0N) /
    (18000 * 550 * 550 * 550 * 550) + 1
  set efix := 4200 * 550
  have hr1 : (550 : ℝ) ^ (1 - σ₀) / (4005 / 2 : ℝ) ≤ (e1 : ℝ) / 1000000000 := by
    have hp : (550 : ℝ) ^ (1 - σ₀) = 550 * (550 : ℝ) ^ (-σ₀) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
    have hdiv := real_div_sub_natDiv_lt_one (1100 * w0N) 4005 (by omega)
    rw [hp]
    have h1 : 550 * (550 : ℝ) ^ (-σ₀) / (4005 / 2 : ℝ) ≤
        ((1100 * w0N : ℕ) : ℝ) / 4005 / 1000000000 := by
      push_cast; linarith
    dsimp [e1]; push_cast at hdiv ⊢; linarith
  have hr2 : (1 / 2 : ℝ) * (550 : ℝ) ^ (-σ₀) ≤ (e2 : ℝ) / 1000000000 := by
    have hdiv := real_div_sub_natDiv_lt_one w0N 2 (by omega)
    dsimp [e2]; push_cast at hdiv ⊢; linarith
  have hr3 : (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) / 12) * (550 : ℝ) ^ (-σ₀ - 1) ≤
      (e3 : ℝ) / 1000000000 := by
    have hp : (550 : ℝ) ^ (-σ₀ - 1) = (550 : ℝ) ^ (-σ₀) / 550 := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]
    have hdiv := real_div_sub_natDiv_lt_one (2003 * w0N) 6600 (by omega)
    rw [hp]
    have h1 : (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) / 12) * ((550 : ℝ) ^ (-σ₀) / 550) ≤
        (2003 / 12) * (((w0N : ℝ) / 1000000000) / 550) :=
      _root_.mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    dsimp [e3]; push_cast at hdiv ⊢; linarith
  have hr4 : (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
      Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
      Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) / 720) * (550 : ℝ) ^ (-σ₀ - 3) ≤
      (e4 : ℝ) / 1000000000 := by
    have hp : (550 : ℝ) ^ (-σ₀ - 3) = (550 : ℝ) ^ (-σ₀) / (550 : ℝ) ^ 3 := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), div_eq_mul_inv]
      congr 1
      rw [Real.rpow_neg (by norm_num),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprod : Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 ^ 3 := by
      have h01 := _root_.mul_le_mul hsq0 hsq1 (Real.sqrt_nonneg _) (by norm_num)
      have h012 := _root_.mul_le_mul h01 hsq2 (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hdiv := real_div_sub_natDiv_lt_one (2003 * 2003 * 2003 * w0N)
      (720 * 550 * 550 * 550) (by omega)
    rw [hp]
    have h1 : (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) / 720) *
        ((550 : ℝ) ^ (-σ₀) / (550 : ℝ) ^ 3) ≤
        (2003 ^ 3 / 720) * (((w0N : ℝ) / 1000000000) / (550 : ℝ) ^ 3) :=
      _root_.mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    dsimp [e4]; push_cast at hdiv ⊢; linarith
  have hr5 : (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
      Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
      Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
      Real.sqrt ((σ₁ + 3) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
      Real.sqrt ((σ₁ + 4) ^ 2 + (4005 / 2 : ℝ) ^ 2)) /
      (4000 * (σ₀ + 4) * (550 : ℝ) ^ (σ₀ + 4)) ≤ (e5 : ℝ) / 1000000000 := by
    have hprod : Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 3) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 4) ^ 2 + (4005 / 2 : ℝ) ^ 2) ≤ 2003 ^ 5 := by
      have h01 := _root_.mul_le_mul hsq0 hsq1 (Real.sqrt_nonneg _) (by norm_num)
      have h02 := _root_.mul_le_mul h01 hsq2 (Real.sqrt_nonneg _) (by norm_num)
      have h03 := _root_.mul_le_mul h02 hsq3 (Real.sqrt_nonneg _) (by norm_num)
      have h04 := _root_.mul_le_mul h03 hsq4 (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hp : ((550 : ℝ) ^ (σ₀ + 4))⁻¹ = (550 : ℝ) ^ (-σ₀) / (550 : ℝ) ^ 4 := by
      rw [Real.rpow_add (by norm_num), mul_inv, ← Real.rpow_neg (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    have hden : 18000 ≤ 4000 * (σ₀ + 4) := by linarith
    have hinv_den : (4000 * (σ₀ + 4))⁻¹ ≤ (18000 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hden
    have hdiv := real_div_sub_natDiv_lt_one (2003 * 2003 * 2003 * 2003 * 2003 * w0N)
      (18000 * 550 * 550 * 550 * 550) (by omega)
    have hrew : (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 3) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
        Real.sqrt ((σ₁ + 4) ^ 2 + (4005 / 2 : ℝ) ^ 2)) /
        (4000 * (σ₀ + 4) * (550 : ℝ) ^ (σ₀ + 4)) =
        (Real.sqrt (σ₁ ^ 2 + (4005 / 2 : ℝ) ^ 2) *
          Real.sqrt ((σ₁ + 1) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
          Real.sqrt ((σ₁ + 2) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
          Real.sqrt ((σ₁ + 3) ^ 2 + (4005 / 2 : ℝ) ^ 2) *
          Real.sqrt ((σ₁ + 4) ^ 2 + (4005 / 2 : ℝ) ^ 2)) *
        ((4000 * (σ₀ + 4))⁻¹ * ((550 : ℝ) ^ (-σ₀) / (550 : ℝ) ^ 4)) := by
      rw [div_eq_mul_inv, mul_inv, hp]
    rw [hrew]
    have hfac : (4000 * (σ₀ + 4))⁻¹ * ((550 : ℝ) ^ (-σ₀) / (550 : ℝ) ^ 4) ≤
        (18000 : ℝ)⁻¹ * (((w0N : ℝ) / 1000000000) / (550 : ℝ) ^ 4) :=
      _root_.mul_le_mul hinv_den (by linarith) (by positivity) (by norm_num)
    have h1 := _root_.mul_le_mul hprod hfac (by positivity) (by norm_num)
    dsimp [e5]; push_cast at hdiv ⊢; linarith
  have hlt_r : (pn.2 : ℝ) + (e1 : ℝ) + (e2 : ℝ) + (e3 : ℝ) + (e4 : ℝ) + (e5 : ℝ) + (efix : ℝ) <
      (pn.1 : ℝ) := by
    exact_mod_cast hlt
  have hsum_lo : ((pn.1 : ℝ) - (pn.2 : ℝ)) / 1000000000 -
      ∑ k ∈ Finset.Icc (1 : ℕ) 550,
        (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log (k : ℝ)) then (k : ℝ) ^ (-σ₁)
          else (k : ℝ) ^ (-σ₀)) * Real.cos ((4005 / 2 : ℝ) * Real.log (k : ℝ)) ≤
      (550 : ℝ) * (4200 / 1000000000) :=
    (abs_le.mp hsum_err).2
  have hefix_eq : (550 : ℝ) * (4200 / 1000000000) = (efix : ℝ) / 1000000000 := by
    dsimp [efix]; ring
  have hS_gt : ((e1 : ℝ) + (e2 : ℝ) + (e3 : ℝ) + (e4 : ℝ) + (e5 : ℝ)) / 1000000000 <
      ∑ k ∈ Finset.Icc (1 : ℕ) 550,
        (if 0 ≤ Real.cos ((4005 / 2 : ℝ) * Real.log (k : ℝ)) then (k : ℝ) ^ (-σ₁)
          else (k : ℝ) ^ (-σ₀)) * Real.cos ((4005 / 2 : ℝ) * Real.log (k : ℝ)) := by
    rw [hefix_eq] at hsum_lo
    have hlt_div : ((pn.2 : ℝ) + (e1 : ℝ) + (e2 : ℝ) + (e3 : ℝ) + (e4 : ℝ) + (e5 : ℝ) +
        (efix : ℝ)) / 1000000000 < (pn.1 : ℝ) / 1000000000 :=
      div_lt_div_of_pos_right hlt_r (by norm_num)
    linarith [hlt_div, hsum_lo]
  linarith [hbase, hr1, hr2, hr3, hr4, hr5, hS_gt]

/-- Soundness of `checkTopInterval`: `Re ζ(σ + (4005 / 2) * I) > 0` across `[s0/1000, s1/1000]`. -/
private theorem re_riemannZeta_pos_of_checkTopInterval {s0 s1 : ℕ}
    (hok : checkTopInterval s0 s1 = true) :
    ∀ σ : ℝ, (s0 : ℝ) / 1000 ≤ σ → σ ≤ (s1 : ℝ) / 1000 →
      0 < (riemannZeta ((σ : ℂ) + (4005 / 2 : ℝ) * I)).re := by
  dsimp only [checkTopInterval] at hok
  rcases Bool.eq_false_or_eq_true (Nat.ble 500 s0) with h1 | h1
  · rw [h1] at hok
    rcases Bool.eq_false_or_eq_true (Nat.ble s0 s1) with h2 | h2
    · rw [h2] at hok
      rcases Bool.eq_false_or_eq_true (Nat.ble s1 2000) with h3 | h3
      · rw [h3] at hok
        have hs0 : 500 ≤ s0 := ble_true h1
        have hs01 : s0 ≤ s1 := ble_true h2
        have hs1 : s1 ≤ 2000 := ble_true h3
        have hsum_err := topBlockSum_sound hs0 hs01 hs1 25 1 (by omega) (by omega)
        have hIcc : Finset.Ico (1 : ℕ) (1 + 22 * 25) = Finset.Icc (1 : ℕ) 550 := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        have h550c : ((22 * 25 : ℕ) : ℝ) = (550 : ℝ) := by norm_num
        rw [hIcc, h550c] at hsum_err
        have hw0_ub : (550 : ℝ) ^ (-((s0 : ℝ) / 1000)) ≤
            ((expNegFix ((s0 * logFix 550000000000) / 1000) + 55 : ℕ) : ℝ) / 1000000000 := by
          have herr := expNeg_rpow_err (s := s0) (n := 550) (by omega) (by omega) (by omega)
          have hln550 : 550 * 1000000000 = 550000000000 := by norm_num
          rw [hln550] at herr
          have hle := (abs_le.mp herr).1
          push_cast; linarith
        exact re_riemannZeta_pos_of_top_data hs0 hs01 hs1 hsum_err hw0_ub hok
      · rw [h3] at hok; cases hok
    · rw [h2] at hok; cases hok
  · rw [h1] at hok; cases hok

private lemma topIv1_ok : checkTopInterval 500 532 = true := rfl

private lemma topIv2_ok : checkTopInterval 532 574 = true := rfl

private lemma topIv3_ok : checkTopInterval 574 630 = true := rfl

private lemma topIv4_ok : checkTopInterval 630 711 = true := rfl

private lemma topIv5_ok : checkTopInterval 711 842 = true := rfl

private lemma topIv6_ok : checkTopInterval 842 1130 = true := rfl

private lemma topIv7_ok : checkTopInterval 1130 2000 = true := rfl

/-- Positivity of `Re ζ(σ + (4005 / 2) * I)` on the entire top horizontal segment `[1/2, 2]`. -/
theorem re_riemannZeta_topLine_pos :
    ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta ((σ : ℂ) + (4005 / 2 : ℝ) * I)).re := by
  intro σ hσ
  have hlo : (500 : ℝ) / 1000 ≤ σ := by linarith [hσ.1]
  have hhi : σ ≤ (2000 : ℝ) / 1000 := by linarith [hσ.2]
  by_cases h1 : σ ≤ (532 : ℝ) / 1000
  · exact re_riemannZeta_pos_of_checkTopInterval topIv1_ok σ hlo h1
  · by_cases h2 : σ ≤ (574 : ℝ) / 1000
    · exact re_riemannZeta_pos_of_checkTopInterval topIv2_ok σ (le_of_not_ge h1) h2
    · by_cases h3 : σ ≤ (630 : ℝ) / 1000
      · exact re_riemannZeta_pos_of_checkTopInterval topIv3_ok σ (le_of_not_ge h2) h3
      · by_cases h4 : σ ≤ (711 : ℝ) / 1000
        · exact re_riemannZeta_pos_of_checkTopInterval topIv4_ok σ (le_of_not_ge h3) h4
        · by_cases h5 : σ ≤ (842 : ℝ) / 1000
          · exact re_riemannZeta_pos_of_checkTopInterval topIv5_ok σ (le_of_not_ge h4) h5
          · by_cases h6 : σ ≤ (1130 : ℝ) / 1000
            · exact re_riemannZeta_pos_of_checkTopInterval topIv6_ok σ (le_of_not_ge h5) h6
            · exact re_riemannZeta_pos_of_checkTopInterval topIv7_ok σ (le_of_not_ge h6) hhi

end Nat.ExplicitPrimeAbundancy
