module

public import PaperLib.Analysis.Polynomial.Bernstein

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Quantitative Hölder Error Bounds, Regularity Preservation, and Monomial Expansions

Quantitative pointwise and uniform convergence rates for Bernstein approximation of Hölder
continuous functions on compact intervals, preservation of the exact Hölder seminorm across all
polynomial degrees, explicit monomial coefficient expansions on `[0, T]`, and nontrivial fractional
Hölder and quadratic-error witnesses.

## Main declarations

- `Polynomial.abs_sub_eval_bernsteinOperator_le_of_holder`,
  `Polynomial.abs_sub_eval_bernsteinOperator_le_uniform_of_holder`,
  `Polynomial.abs_sub_intervalBernsteinApprox_le_of_holder`,
  `Polynomial.abs_sub_intervalBernsteinApprox_le_uniform_of_holder`,
  `Polynomial.abs_sub_intervalBernsteinApprox_zero_le_of_holder`,
  `Polynomial.abs_sub_intervalBernsteinApprox_zero_le_uniform_of_holder`: Mathé's quantitative
  pointwise and uniform Hölder error bounds on `[0, 1]`, `[a, b]`, and `[0, T]`.
- `Polynomial.abs_eval_bernsteinOperator_sub_le_of_holder`,
  `Polynomial.abs_intervalBernsteinApprox_sub_le_of_holder`,
  `Polynomial.abs_intervalBernsteinApprox_zero_sub_le_of_holder`: Hölder regularity preservation for
  all degrees `n : ℕ` on `[0, 1]`, `[a, b]`, and `[0, T]`.
- `Polynomial.bernsteinMonomialCoeff`, `Polynomial.bernsteinMonomialCoeff_def`,
  `Polynomial.bernsteinMonomialCoeff_zero`, `Polynomial.bernsteinMonomialCoeff_of_lt`,
  `Polynomial.bernsteinMonomialCoeff_zero_degree`, `Polynomial.bernsteinMonomialCoeff_const_of_pos`,
  `Polynomial.bernsteinMonomialCoeff_const`, `Polynomial.bernsteinMonomialCoeff_add`,
  `Polynomial.bernsteinMonomialCoeff_sub`, `Polynomial.bernsteinMonomialCoeff_smul`,
  `Polynomial.intervalBernsteinApprox_eq_sum_bernsteinMonomialCoeff`: explicit monomial
  coefficient expansion on `[0, T]` for `T ≠ 0`.
- `Polynomial.holder_sqrt_max_zero`, `Polynomial.not_lipschitzOn_sqrt_max_zero`,
  `Polynomial.abs_sub_intervalBernsteinApprox_sqrt_max_zero_le`,
  `Polynomial.abs_sub_intervalBernsteinApprox_sqrt_max_zero_le_rate`,
  `Polynomial.abs_intervalBernsteinApprox_sqrt_max_zero_sub_le`,
  `Polynomial.intervalBernsteinApprox_sq_zero_one`,
  `Polynomial.abs_sub_intervalBernsteinApprox_sq_half`: fractional Hölder (`t ↦ √(max t 0)`) and
  exact quadratic-error (`t ↦ t ^ 2`) witnesses.
-/

@[expose] public section

namespace Polynomial

open PaperLib.Polynomial

section QuantitativeHolderError

private lemma eval_bernsteinPolynomial_eq_bernstein (n k : ℕ) (x : unitInterval) :
    (bernsteinPolynomial ℝ n k).eval (x : ℝ) = bernstein n k x := by
  simp [bernstein_apply, bernsteinPolynomial]

private lemma abs_rpow_eq_sq_rpow_half (u h : ℝ) : |u| ^ h = (u ^ 2) ^ (h / 2) := by
  rw [← sq_abs u, ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u),
    show ((2 : ℕ) : ℝ) * (h / 2) = h by ring]

private lemma rpow_half_le_of_prod_le {v c n h : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (hn : 0 < n)
    (hh0 : 0 ≤ h) (hvc : v ≤ c ^ 2) :
    (v / n) ^ (h / 2) ≤ c ^ h * n ^ (-(h / 2)) := by
  have hdiv : v / n ≤ c ^ 2 * n⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hvc (inv_nonneg.mpr hn.le)
  calc
    (v / n) ^ (h / 2) ≤ (c ^ 2 * n⁻¹) ^ (h / 2) :=
      Real.rpow_le_rpow (div_nonneg hv hn.le) hdiv (div_nonneg hh0 (by norm_num))
    _ = (c ^ 2) ^ (h / 2) * (n⁻¹) ^ (h / 2) :=
      Real.mul_rpow (sq_nonneg c) (inv_nonneg.mpr hn.le)
    _ = c ^ h * n ^ (-(h / 2)) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc, Nat.cast_ofNat,
        mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.inv_rpow hn.le,
        ← Real.rpow_neg hn.le]

private lemma holder_rescale_unit {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {H h : ℝ}
    (hf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f t - f s| ≤ H * |t - s| ^ h) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |f (a + v * (b - a)) - f (a + u * (b - a))| ≤ (H * (b - a) ^ h) * |v - u| ^ h := by
  have hba : 0 < b - a := sub_pos.mpr hab
  intro u hu v hv
  have hmem : ∀ w ∈ Set.Icc (0 : ℝ) 1, a + w * (b - a) ∈ Set.Icc a b := fun w hw ↦
    ⟨by nlinarith [hw.1, hba], by nlinarith [hw.2, hba]⟩
  have hdiff : (a + v * (b - a)) - (a + u * (b - a)) = (b - a) * (v - u) := by ring
  calc
    |f (a + v * (b - a)) - f (a + u * (b - a))|
        ≤ H * |(a + v * (b - a)) - (a + u * (b - a))| ^ h :=
          hf _ (hmem u hu) _ (hmem v hv)
    _ = H * ((b - a) * |v - u|) ^ h := by
          rw [hdiff, abs_mul, abs_of_pos hba]
    _ = (H * (b - a) ^ h) * |v - u| ^ h := by
          rw [Real.mul_rpow hba.le (abs_nonneg _), mul_assoc]

/-- Pointwise quantitative Hölder error bound on `[0, 1]` for `bernsteinOperator`: if
$|f(v) - f(u)| \le H |v - u|^h$ on $[0, 1]$ with $H \ge 0$ and $0 < h \le 1$, then for every
$n > 0$ and $x \in [0, 1]$, $|f(x) - B_n(f)(x)| \le H \bigl(x(1 - x) / n\bigr)^{h / 2}$. -/
theorem abs_sub_eval_bernsteinOperator_le_of_holder {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {H h : ℝ}
    (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f v - f u| ≤ H * |v - u| ^ h)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f x - (bernsteinOperator n f).eval x| ≤ H * (x * (1 - x) / n) ^ (h / 2) := by
  let xI : unitInterval := ⟨x, hx⟩
  have hdiff : f x - (bernsteinOperator n f).eval x =
      ∑ k : Fin (n + 1), bernstein n k xI * (f x - f (bernstein.z k)) := by
    rw [eval_bernsteinOperator]
    have h1 : f x = ∑ k : Fin (n + 1), bernstein n k xI * f x := by
      rw [← Finset.sum_mul, bernstein.probability n xI, one_mul]
    conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_bernsteinPolynomial_eq_bernstein n k xI]
    change bernstein n k xI * f x - f ((k : ℝ) / n) * bernstein n k xI =
      bernstein n k xI * (f x - f (bernstein.z k))
    rw [mul_comm (f ((k : ℝ) / n)), ← mul_sub]
    rfl
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ (h / 2)) :=
    Real.concaveOn_rpow (by linarith) (by linarith)
  have hjensen :
      (∑ k : Fin (n + 1), bernstein n k xI * ((x - (bernstein.z k : ℝ)) ^ 2) ^ (h / 2)) ≤
        (∑ k : Fin (n + 1), bernstein n k xI * (x - (bernstein.z k : ℝ)) ^ 2) ^ (h / 2) := by
    simpa only [smul_eq_mul] using
      hconc.le_map_sum (fun _ _ ↦ bernstein_nonneg) (bernstein.probability n xI)
        (fun _ _ ↦ sq_nonneg _)
  have hvar : (∑ k : Fin (n + 1), bernstein n k xI * (x - (bernstein.z k : ℝ)) ^ 2) =
      x * (1 - x) / n := by
    simp_rw [mul_comm (bernstein n _ xI)]
    exact bernstein.variance hn.ne' xI
  calc
    |f x - (bernsteinOperator n f).eval x|
        = |∑ k : Fin (n + 1), bernstein n k xI * (f x - f (bernstein.z k))| := by rw [hdiff]
    _ ≤ ∑ k : Fin (n + 1), |bernstein n k xI * (f x - f (bernstein.z k))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (n + 1), bernstein n k xI * |f x - f (bernstein.z k)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg bernstein_nonneg]
    _ ≤ ∑ k : Fin (n + 1), bernstein n k xI * (H * |(x : ℝ) - (bernstein.z k : ℝ)| ^ h) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ bernstein_nonneg
          exact hf (bernstein.z k : ℝ) (bernstein.z k).2 x hx
    _ = H * ∑ k : Fin (n + 1), bernstein n k xI * ((x - (bernstein.z k : ℝ)) ^ 2) ^ (h / 2) := by
          simp_rw [abs_rpow_eq_sq_rpow_half _ h, ← mul_assoc, mul_comm (bernstein n _ xI) H,
            mul_assoc, ← Finset.mul_sum]
    _ ≤ H * (x * (1 - x) / n) ^ (h / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hH
          rwa [hvar] at hjensen

/-- Uniform quantitative Hölder error bound on `[0, 1]` for `bernsteinOperator`: under the
hypotheses of `abs_sub_eval_bernsteinOperator_le_of_holder`,
$|f(x) - B_n(f)(x)| \le H (1 / 2)^h n^{-h / 2}$ for every $n > 0$ and $x \in [0, 1]$. -/
theorem abs_sub_eval_bernsteinOperator_le_uniform_of_holder {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f v - f u| ≤ H * |v - u| ^ h)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f x - (bernsteinOperator n f).eval x| ≤ H * (1 / 2 : ℝ) ^ h * (n : ℝ) ^ (-(h / 2)) := by
  refine (abs_sub_eval_bernsteinOperator_le_of_holder hn hH hh0 hh1 hf hx).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hH
  refine rpow_half_le_of_prod_le (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num)
    (Nat.cast_pos.mpr hn) hh0.le ?_
  nlinarith [sq_nonneg (2 * x - 1)]

/-- Pointwise quantitative Hölder error bound on `[a, b]` (`a < b`) for `intervalBernsteinApprox`:
if $|f(t) - f(s)| \le H |t - s|^h$ on $[a, b]$ with $H \ge 0$ and $0 < h \le 1$, then for every
$n > 0$ and $t \in [a, b]$,
$|f(t) - \mathcal{B}_n^{[a, b]} f(t)| \le H \bigl((t - a)(b - t) / n\bigr)^{h / 2}$. -/
theorem abs_sub_intervalBernsteinApprox_le_of_holder {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 0 < n) {f : ℝ → ℝ} {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f t - f s| ≤ H * |t - s| ^ h)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - intervalBernsteinApprox a b n f t| ≤ H * ((t - a) * (b - t) / n) ^ (h / 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let g : ℝ → ℝ := fun u ↦ f (a + u * (b - a))
  have hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |g v - g u| ≤ (H * (b - a) ^ h) * |v - u| ^ h :=
    holder_rescale_unit hab hf
  let x : ℝ := (t - a) / (b - a)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right ht.2 a)⟩
  have hgx : g x = f t := by
    dsimp [g, x]
    rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  have hbound := abs_sub_eval_bernsteinOperator_le_of_holder hn
    (mul_nonneg hH (Real.rpow_nonneg hba.le h)) hh0 hh1 hg hx
  rw [hgx, ← intervalBernsteinApprox_def] at hbound
  refine hbound.trans_eq ?_
  have h1x : 1 - x = (b - t) / (b - a) := by
    dsimp [x]
    field_simp [hba.ne']
    ring
  have hprod : x * (1 - x) / n = ((t - a) * (b - t) / n) / (b - a) ^ 2 := by
    rw [h1x]
    dsimp [x]
    field_simp [hba.ne']
  have hnum : 0 ≤ (t - a) * (b - t) / n :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) (Nat.cast_nonneg n)
  have hden : ((b - a) ^ 2) ^ (h / 2) = (b - a) ^ h := by
    rw [← Real.rpow_natCast (b - a) 2, ← Real.rpow_mul hba.le, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hprod, Real.div_rpow hnum (sq_nonneg (b - a)), hden, mul_assoc,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hba h).ne']

/-- Uniform quantitative Hölder error bound on `[a, b]` (`a < b`) for `intervalBernsteinApprox`:
under the hypotheses of `abs_sub_intervalBernsteinApprox_le_of_holder`,
$|f(t) - \mathcal{B}_n^{[a, b]} f(t)| \le H \bigl((b - a) / 2\bigr)^h n^{-h / 2}$ for every
$n > 0$ and $t \in [a, b]$. -/
theorem abs_sub_intervalBernsteinApprox_le_uniform_of_holder {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 0 < n) {f : ℝ → ℝ} {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f t - f s| ≤ H * |t - s| ^ h)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - intervalBernsteinApprox a b n f t| ≤
      H * ((b - a) / 2) ^ h * (n : ℝ) ^ (-(h / 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine (abs_sub_intervalBernsteinApprox_le_of_holder hab hn hH hh0 hh1 hf ht).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hH
  refine rpow_half_le_of_prod_le
    (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) (by linarith)
    (Nat.cast_pos.mpr hn) hh0.le ?_
  nlinarith [sq_nonneg (2 * t - (a + b))]

/-- Pointwise quantitative Hölder error bound specialized to `[0, T]` (`0 < T`). -/
theorem abs_sub_intervalBernsteinApprox_zero_le_of_holder {T : ℝ} (hT : 0 < T) {n : ℕ}
    (hn : 0 < n) {f : ℝ → ℝ} {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, |f t - f s| ≤ H * |t - s| ^ h)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |f t - intervalBernsteinApprox 0 T n f t| ≤ H * (t * (T - t) / n) ^ (h / 2) := by
  simpa only [sub_zero] using
    abs_sub_intervalBernsteinApprox_le_of_holder hT hn hH hh0 hh1 hf ht

/-- Uniform quantitative Hölder error bound specialized to `[0, T]` (`0 < T`). -/
theorem abs_sub_intervalBernsteinApprox_zero_le_uniform_of_holder {T : ℝ} (hT : 0 < T) {n : ℕ}
    (hn : 0 < n) {f : ℝ → ℝ} {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, |f t - f s| ≤ H * |t - s| ^ h)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |f t - intervalBernsteinApprox 0 T n f t| ≤ H * (T / 2) ^ h * (n : ℝ) ^ (-(h / 2)) := by
  simpa only [sub_zero] using
    abs_sub_intervalBernsteinApprox_le_uniform_of_holder hT hn hH hh0 hh1 hf ht

end QuantitativeHolderError

section HolderPreservation

private noncomputable def couplingWeight (n : ℕ) (x y : ℝ) (b c : ℕ) : ℝ :=
  (n.choose b : ℝ) * ((n - b).choose c : ℝ) * (1 - y) ^ (n - b - c) * (y - x) ^ b * x ^ c

private noncomputable def couplingFinset (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (n + 1)).sigma (fun b ↦ Finset.range (n - b + 1))

private lemma sum_couplingFinset_fst (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ p ∈ couplingFinset n, F p.1 p.2 =
      ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - b + 1), F b c :=
  Finset.sum_sigma (Finset.range (n + 1)) (fun b ↦ Finset.range (n - b + 1))
    (fun p ↦ F p.1 p.2)

private lemma sum_couplingFinset_snd (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ p ∈ couplingFinset n, F p.1 p.2 =
      ∑ c ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - c + 1), F b c := by
  rw [sum_couplingFinset_fst]
  have h1 :
      ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - b + 1), F b c =
        ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1),
          (if b + c ≤ n then F b c else 0) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext c
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h2 :
      ∑ c ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - c + 1), F b c =
        ∑ c ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (if b + c ≤ n then F b c else 0) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcn : c ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [h1, h2, Finset.sum_comm]

private lemma sum_couplingFinset_add (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ p ∈ couplingFinset n, F p.1 p.2 =
      ∑ k ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (k + 1), F b (k - b) := by
  rw [← Finset.sum_sigma (Finset.range (n + 1)) (fun k ↦ Finset.range (k + 1))
    (fun q ↦ F q.2 (q.1 - q.2))]
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun q _ ↦ ⟨q.2, q.1 - q.2⟩)
    (fun p hp ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
  · rcases Finset.mem_sigma.mp hp with ⟨hb, hc⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hb hc ⊢
    omega
  · rcases Finset.mem_sigma.mp hq with ⟨hk, hb⟩
    simp only [couplingFinset, Finset.mem_sigma, Finset.mem_range] at hk hb ⊢
    omega
  · rcases p with ⟨b, c⟩
    simp
  · rcases q with ⟨k, b⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
    simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hq.2)]
  · rw [Nat.add_sub_cancel_left]

private lemma choose_mul_choose_sub_comm {n b c : ℕ} (hbc : b + c ≤ n) :
    n.choose b * (n - b).choose c = n.choose c * (n - c).choose b := by
  have h1 : n.choose (n - b) * (n - b).choose c = n.choose c * (n - c).choose (n - b - c) :=
    Nat.choose_mul (by omega)
  rw [Nat.choose_symm (by omega), Nat.sub_right_comm, Nat.choose_symm (by omega)] at h1
  exact h1

private lemma couplingWeight_nonneg {n : ℕ} {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (b c : ℕ) : 0 ≤ couplingWeight n x y b c := by
  dsimp [couplingWeight]
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  positivity

private lemma sum_couplingWeight_fst (n : ℕ) (x y : ℝ) {c : ℕ} (hcn : c ≤ n) :
    ∑ b ∈ Finset.range (n - c + 1), couplingWeight n x y b c =
      (bernsteinPolynomial ℝ n c).eval x := by
  have hterm : ∀ b ∈ Finset.range (n - c + 1),
      couplingWeight n x y b c = (n.choose c : ℝ) * x ^ c *
        (((n - c).choose b : ℝ) * (y - x) ^ b * (1 - y) ^ (n - c - b)) := fun b hb ↦ by
    have hbc : b + c ≤ n := by have := Finset.mem_range.mp hb; omega
    have hch : ((n.choose b * (n - b).choose c : ℕ) : ℝ) =
        ((n.choose c * (n - c).choose b : ℕ) : ℝ) :=
      congrArg Nat.cast (choose_mul_choose_sub_comm hbc)
    push_cast at hch
    have hpow : n - b - c = n - c - b := by omega
    dsimp [couplingWeight]
    rw [hpow]
    calc
      (n.choose b : ℝ) * ((n - b).choose c : ℝ) * (1 - y) ^ (n - c - b) * (y - x) ^ b * x ^ c
          = ((n.choose b : ℝ) * ((n - b).choose c : ℝ)) *
              ((1 - y) ^ (n - c - b) * (y - x) ^ b * x ^ c) := by ring
      _ = ((n.choose c : ℝ) * ((n - c).choose b : ℝ)) *
              ((1 - y) ^ (n - c - b) * (y - x) ^ b * x ^ c) := by rw [hch]
      _ = (n.choose c : ℝ) * x ^ c *
              (((n - c).choose b : ℝ) * (y - x) ^ b * (1 - y) ^ (n - c - b)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ b ∈ Finset.range (n - c + 1),
      ((n - c).choose b : ℝ) * (y - x) ^ b * (1 - y) ^ (n - c - b) = (1 - x) ^ (n - c) := by
    rw [show 1 - x = (y - x) + (1 - y) by ring, add_pow]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hbin]
  simp [bernsteinPolynomial, mul_assoc]

private lemma sum_couplingWeight_add (n : ℕ) (x y : ℝ) {k : ℕ} (hkn : k ≤ n) :
    ∑ b ∈ Finset.range (k + 1), couplingWeight n x y b (k - b) =
      (bernsteinPolynomial ℝ n k).eval y := by
  have hterm : ∀ b ∈ Finset.range (k + 1),
      couplingWeight n x y b (k - b) = (n.choose k : ℝ) * (1 - y) ^ (n - k) *
        ((k.choose b : ℝ) * (y - x) ^ b * x ^ (k - b)) := fun b hb ↦ by
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hch : ((n.choose b * (n - b).choose (k - b) : ℕ) : ℝ) =
        ((n.choose k * k.choose b : ℕ) : ℝ) :=
      congrArg Nat.cast (Nat.choose_mul hbk).symm
    push_cast at hch
    have hpow : n - b - (k - b) = n - k := by omega
    dsimp [couplingWeight]
    rw [hpow]
    calc
      (n.choose b : ℝ) * ((n - b).choose (k - b) : ℝ) * (1 - y) ^ (n - k) * (y - x) ^ b *
            x ^ (k - b)
          = ((n.choose b : ℝ) * ((n - b).choose (k - b) : ℝ)) *
              ((1 - y) ^ (n - k) * (y - x) ^ b * x ^ (k - b)) := by ring
      _ = ((n.choose k : ℝ) * (k.choose b : ℝ)) *
              ((1 - y) ^ (n - k) * (y - x) ^ b * x ^ (k - b)) := by rw [hch]
      _ = (n.choose k : ℝ) * (1 - y) ^ (n - k) *
              ((k.choose b : ℝ) * (y - x) ^ b * x ^ (k - b)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ b ∈ Finset.range (k + 1),
      (k.choose b : ℝ) * (y - x) ^ b * x ^ (k - b) = y ^ k := by
    rw [show y = (y - x) + x by ring, add_pow]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hbin]
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  ring

private lemma sum_couplingWeight_snd (n : ℕ) (x y : ℝ) (b : ℕ) :
    ∑ c ∈ Finset.range (n - b + 1), couplingWeight n x y b c =
      (bernsteinPolynomial ℝ n b).eval (y - x) := by
  by_cases hbn : b ≤ n
  · have hterm : ∀ c ∈ Finset.range (n - b + 1),
        couplingWeight n x y b c = (n.choose b : ℝ) * (y - x) ^ b *
          (((n - b).choose c : ℝ) * x ^ c * (1 - y) ^ (n - b - c)) := fun c _ ↦ by
      dsimp [couplingWeight]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ c ∈ Finset.range (n - b + 1),
        ((n - b).choose c : ℝ) * x ^ c * (1 - y) ^ (n - b - c) = (1 - (y - x)) ^ (n - b) := by
      rw [show 1 - (y - x) = x + (1 - y) by ring, add_pow]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hbin]
    simp [bernsteinPolynomial, mul_assoc]
  · have hlt : n < b := Nat.lt_of_not_ge hbn
    rw [bernsteinPolynomial.eq_zero_of_lt ℝ hlt, eval_zero, Nat.sub_eq_zero_of_le hlt.le,
      zero_add, Finset.sum_range_one]
    simp [couplingWeight, Nat.choose_eq_zero_of_lt hlt]

private lemma sum_couplingWeight_eq_one (n : ℕ) (x y : ℝ) :
    ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 = 1 := by
  rw [sum_couplingFinset_snd]
  have hcongr : ∑ c ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - c + 1),
      couplingWeight n x y b c =
      ∑ c ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n c).eval x :=
    Finset.sum_congr rfl fun c hc ↦
      sum_couplingWeight_fst n x y (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
  rw [hcongr, ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

private lemma sum_couplingWeight_mul_fst_div (n : ℕ) (hn : n ≠ 0) (x y : ℝ) :
    ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * ((p.1 : ℝ) / n) = y - x := by
  rw [sum_couplingFinset_fst n (fun b c ↦ couplingWeight n x y b c * ((b : ℝ) / n))]
  have hcongr : ∑ b ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - b + 1),
      couplingWeight n x y b c * ((b : ℝ) / n) =
      ∑ b ∈ Finset.range (n + 1), ((b : ℝ) / n) * (bernsteinPolynomial ℝ n b).eval (y - x) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, sum_couplingWeight_snd, mul_comm]
  rw [hcongr, ← Fin.sum_univ_eq_sum_range (fun b : ℕ ↦
    ((b : ℝ) / n) * (bernsteinPolynomial ℝ n b).eval (y - x))]
  have hev := congrArg (eval (y - x)) (bernsteinOperator_id hn)
  rw [eval_bernsteinOperator] at hev
  simpa [eval_X] using hev

private lemma eval_bernsteinOperator_sub_eq_coupling (n : ℕ) (f : ℝ → ℝ) (x y : ℝ) :
    (bernsteinOperator n f).eval y - (bernsteinOperator n f).eval x =
      ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 *
        (f (((p.1 + p.2 : ℕ) : ℝ) / n) - f ((p.2 : ℝ) / n)) := by
  have hy : (bernsteinOperator n f).eval y =
      ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * f (((p.1 + p.2 : ℕ) : ℝ) / n) := by
    rw [sum_couplingFinset_add n (fun b c ↦ couplingWeight n x y b c * f (((b + c : ℕ) : ℝ) / n)),
      eval_bernsteinOperator, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval y)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcongr : ∑ b ∈ Finset.range (k + 1),
        couplingWeight n x y b (k - b) * f (((b + (k - b) : ℕ) : ℝ) / n) =
        ∑ b ∈ Finset.range (k + 1), couplingWeight n x y b (k - b) * f ((k : ℝ) / n) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
    rw [hcongr, ← Finset.sum_mul, sum_couplingWeight_add n x y hkn, mul_comm]
  have hx : (bernsteinOperator n f).eval x =
      ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * f ((p.2 : ℝ) / n) := by
    rw [sum_couplingFinset_snd n (fun b c ↦ couplingWeight n x y b c * f ((c : ℝ) / n)),
      eval_bernsteinOperator, Fin.sum_univ_eq_sum_range (fun c : ℕ ↦
        f ((c : ℝ) / n) * (bernsteinPolynomial ℝ n c).eval x)]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcn : c ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [← Finset.sum_mul, sum_couplingWeight_fst n x y hcn, mul_comm]
  rw [hy, hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

private lemma abs_eval_bernsteinOperator_sub_le_of_le {n : ℕ} (hn : n ≠ 0) {f : ℝ → ℝ}
    {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f v - f u| ≤ H * |v - u| ^ h)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    |(bernsteinOperator n f).eval y - (bernsteinOperator n f).eval x| ≤ H * |y - x| ^ h := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ h) :=
    Real.concaveOn_rpow hh0.le hh1
  have hjensen :
      (∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * ((p.1 : ℝ) / n) ^ h) ≤
        (∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * ((p.1 : ℝ) / n)) ^ h := by
    simpa only [smul_eq_mul] using hconc.le_map_sum
      (fun _ _ ↦ couplingWeight_nonneg hx0 hxy hy1 _ _)
      (sum_couplingWeight_eq_one n x y)
      (fun p _ ↦ div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  rw [sum_couplingWeight_mul_fst_div n hn x y, ← abs_of_nonneg (sub_nonneg.mpr hxy)] at hjensen
  calc
    |(bernsteinOperator n f).eval y - (bernsteinOperator n f).eval x|
        = |∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 *
            (f (((p.1 + p.2 : ℕ) : ℝ) / n) - f ((p.2 : ℝ) / n))| := by
          rw [eval_bernsteinOperator_sub_eq_coupling]
    _ ≤ ∑ p ∈ couplingFinset n, |couplingWeight n x y p.1 p.2 *
          (f (((p.1 + p.2 : ℕ) : ℝ) / n) - f ((p.2 : ℝ) / n))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * (H * ((p.1 : ℝ) / n) ^ h) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hw : 0 ≤ couplingWeight n x y p.1 p.2 := couplingWeight_nonneg hx0 hxy hy1 p.1 p.2
          rw [abs_mul, abs_of_nonneg hw]
          refine mul_le_mul_of_nonneg_left ?_ hw
          rcases Finset.mem_sigma.mp hp with ⟨hb, hc⟩
          rw [Finset.mem_range] at hb hc
          have hmem_c : (p.2 : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
              (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : p.2 ≤ n))⟩
          have hmem_bc : ((p.1 + p.2 : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
              (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : p.1 + p.2 ≤ n))⟩
          have hdiff : ((p.1 + p.2 : ℕ) : ℝ) / n - (p.2 : ℝ) / n = (p.1 : ℝ) / n := by
            push_cast; ring
          have hbnd := hf _ hmem_c _ hmem_bc
          rwa [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)] at hbnd
    _ = H * ∑ p ∈ couplingFinset n, couplingWeight n x y p.1 p.2 * ((p.1 : ℝ) / n) ^ h := by
          simp_rw [← mul_assoc, mul_comm (couplingWeight n x y _ _) H, mul_assoc, ← Finset.mul_sum]
    _ ≤ H * |y - x| ^ h := mul_le_mul_of_nonneg_left hjensen hH

/-- Hölder regularity preservation on `[0, 1]` for `bernsteinOperator` across all `n : ℕ`:
if $|f(v) - f(u)| \le H |v - u|^h$ on $[0, 1]$ with $H \ge 0$ and $0 < h \le 1$, then for every
$n \in \mathbb{N}$ and all $x, y \in [0, 1]$,
$|B_n(f)(y) - B_n(f)(x)| \le H |y - x|^h$. -/
theorem abs_eval_bernsteinOperator_sub_le_of_holder (n : ℕ) {f : ℝ → ℝ} {H h : ℝ} (hH : 0 ≤ H)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f v - f u| ≤ H * |v - u| ^ h)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinOperator n f).eval y - (bernsteinOperator n f).eval x| ≤ H * |y - x| ^ h := by
  by_cases hn : n = 0
  · subst hn
    simp only [bernsteinOperator_zero_degree, eval_C, sub_self, abs_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) _)
  · rcases le_total x y with hxy | hyx
    · exact abs_eval_bernsteinOperator_sub_le_of_le hn hH hh0 hh1 hf hx.1 hxy hy.2
    · rw [abs_sub_comm ((bernsteinOperator n f).eval y), abs_sub_comm y x]
      exact abs_eval_bernsteinOperator_sub_le_of_le hn hH hh0 hh1 hf hy.1 hyx hx.2

/-- Hölder regularity preservation on `[a, b]` (`a < b`) for `intervalBernsteinApprox` across all
`n : ℕ`: if $|f(t) - f(s)| \le H |t - s|^h$ on $[a, b]$ with $H \ge 0$ and $0 < h \le 1$, then
for every $n \in \mathbb{N}$ and all $s, t \in [a, b]$,
$|\mathcal{B}_n^{[a, b]} f(t) - \mathcal{B}_n^{[a, b]} f(s)| \le H |t - s|^h$. -/
theorem abs_intervalBernsteinApprox_sub_le_of_holder {a b : ℝ} (hab : a < b) (n : ℕ) {f : ℝ → ℝ}
    {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f t - f s| ≤ H * |t - s| ^ h)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |intervalBernsteinApprox a b n f t - intervalBernsteinApprox a b n f s| ≤ H * |t - s| ^ h := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let g : ℝ → ℝ := fun u ↦ f (a + u * (b - a))
  have hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |g v - g u| ≤ (H * (b - a) ^ h) * |v - u| ^ h :=
    holder_rescale_unit hab hf
  let x : ℝ := (s - a) / (b - a)
  let y : ℝ := (t - a) / (b - a)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hs.2 a)⟩
  have hy : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right ht.2 a)⟩
  have hbound := abs_eval_bernsteinOperator_sub_le_of_holder n
    (mul_nonneg hH (Real.rpow_nonneg hba.le h)) hh0 hh1 hg hx hy
  simp_rw [intervalBernsteinApprox_def]
  refine hbound.trans_eq ?_
  have hdiff : y - x = (t - s) / (b - a) := by
    dsimp [x, y]
    ring
  rw [hdiff, abs_div, abs_of_pos hba, Real.div_rpow (abs_nonneg _) hba.le, mul_assoc,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hba h).ne']

/-- Hölder regularity preservation specialized to `[0, T]` (`0 < T`) for all `n : ℕ`. -/
theorem abs_intervalBernsteinApprox_zero_sub_le_of_holder {T : ℝ} (hT : 0 < T) (n : ℕ)
    {f : ℝ → ℝ} {H h : ℝ} (hH : 0 ≤ H) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, |f t - f s| ≤ H * |t - s| ^ h)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |intervalBernsteinApprox 0 T n f t - intervalBernsteinApprox 0 T n f s| ≤ H * |t - s| ^ h :=
  abs_intervalBernsteinApprox_sub_le_of_holder hT n hH hh0 hh1 hf hs ht

end HolderPreservation

section MonomialExpansion

/-- Explicit $k$-th monomial coefficient $\kappa_{n, k}$ in the power expansion of the degree-$n$
interval Bernstein approximation `intervalBernsteinApprox 0 T n K` on $[0, T]$. -/
noncomputable def bernsteinMonomialCoeff (T : ℝ) (n k : ℕ) (K : ℝ → ℝ) : ℝ :=
  (T ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ (k - i) * K ((i : ℝ) * T / n) * (n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ)

/-- Definitional unfolding of `Polynomial.bernsteinMonomialCoeff`. -/
lemma bernsteinMonomialCoeff_def (T : ℝ) (n k : ℕ) (K : ℝ → ℝ) :
    bernsteinMonomialCoeff T n k K =
      (T ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - i) * K ((i : ℝ) * T / n) * (n.choose i : ℝ) *
          ((n - i).choose (k - i) : ℝ) := rfl

/-- At monomial degree $k = 0$, `bernsteinMonomialCoeff T n 0 K` equals $K(0)$. -/
@[simp, grind =]
theorem bernsteinMonomialCoeff_zero (T : ℝ) (n : ℕ) (K : ℝ → ℝ) :
    bernsteinMonomialCoeff T n 0 K = K 0 := by
  simp [bernsteinMonomialCoeff_def]

/-- Above degree $n < k$, `bernsteinMonomialCoeff T n k K` vanishes identically. -/
@[simp, grind =]
theorem bernsteinMonomialCoeff_of_lt (T : ℝ) {n k : ℕ} (h : n < k) (K : ℝ → ℝ) :
    bernsteinMonomialCoeff T n k K = 0 := by
  rw [bernsteinMonomialCoeff_def]
  have hzero : ∑ i ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - i) * K ((i : ℝ) * T / n) * (n.choose i : ℝ) *
        ((n - i).choose (k - i) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases le_or_gt i n with hin | hni
    · simp [Nat.choose_eq_zero_of_lt (by omega : n - i < k - i)]
    · simp [Nat.choose_eq_zero_of_lt hni]
  rw [hzero, mul_zero]

/-- At Bernstein degree $n = 0$, `bernsteinMonomialCoeff T 0 k K` is $K(0)$ for $k = 0$ and $0$ for
$k > 0$. -/
theorem bernsteinMonomialCoeff_zero_degree (T : ℝ) (k : ℕ) (K : ℝ → ℝ) :
    bernsteinMonomialCoeff T 0 k K = if k = 0 then K 0 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp

/-- For positive monomial degrees $k > 0$, `bernsteinMonomialCoeff T n k` vanishes on constant
functions. -/
@[simp]
theorem bernsteinMonomialCoeff_const_of_pos (T : ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) (c : ℝ) :
    bernsteinMonomialCoeff T n k (fun _ ↦ c) = 0 := by
  by_cases hkn : k ≤ n
  · rw [bernsteinMonomialCoeff_def]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - i) * c * (n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ) =
          c * (n.choose k : ℝ) * ((k.choose i : ℝ) * (1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i)) :=
      fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hch : ((n.choose i * (n - i).choose (k - i) : ℕ) : ℝ) =
            ((n.choose k * k.choose i : ℕ) : ℝ) :=
          congrArg Nat.cast (Nat.choose_mul hik).symm
        push_cast at hch
        calc
          (-1 : ℝ) ^ (k - i) * c * (n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ)
              = c * (-1 : ℝ) ^ (k - i) * ((n.choose i : ℝ) * ((n - i).choose (k - i) : ℝ)) := by
                ring
          _ = c * (-1 : ℝ) ^ (k - i) * ((n.choose k : ℝ) * (k.choose i : ℝ)) := by rw [hch]
          _ = c * (n.choose k : ℝ) * ((k.choose i : ℝ) * (1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i)) := by
                ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) = 0 := by
      have h0 : (0 : ℝ) ^ k = ((1 : ℝ) + (-1 : ℝ)) ^ k := by ring_nf
      rw [← zero_pow hk.ne', h0, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hbin, mul_zero, mul_zero]
  · exact bernsteinMonomialCoeff_of_lt T (Nat.lt_of_not_ge hkn) _

/-- Constant-function evaluation of `bernsteinMonomialCoeff`. -/
theorem bernsteinMonomialCoeff_const (T : ℝ) (n k : ℕ) (c : ℝ) :
    bernsteinMonomialCoeff T n k (fun _ ↦ c) = if k = 0 then c else 0 := by
  cases k with
  | zero => simp
  | succ k => simp

/-- Additivity of `bernsteinMonomialCoeff` in the function argument. -/
theorem bernsteinMonomialCoeff_add (T : ℝ) (n k : ℕ) (K₁ K₂ : ℝ → ℝ) :
    bernsteinMonomialCoeff T n k (K₁ + K₂) =
      bernsteinMonomialCoeff T n k K₁ + bernsteinMonomialCoeff T n k K₂ := by
  simp only [bernsteinMonomialCoeff_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Subtractivity of `bernsteinMonomialCoeff` in the function argument. -/
theorem bernsteinMonomialCoeff_sub (T : ℝ) (n k : ℕ) (K₁ K₂ : ℝ → ℝ) :
    bernsteinMonomialCoeff T n k (K₁ - K₂) =
      bernsteinMonomialCoeff T n k K₁ - bernsteinMonomialCoeff T n k K₂ := by
  simp only [bernsteinMonomialCoeff_def, Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scalar homogeneity of `bernsteinMonomialCoeff` in the function argument. -/
theorem bernsteinMonomialCoeff_smul (T : ℝ) (n k : ℕ) (c : ℝ) (K : ℝ → ℝ) :
    bernsteinMonomialCoeff T n k (c • K) = c * bernsteinMonomialCoeff T n k K := by
  simp only [bernsteinMonomialCoeff_def, Pi.smul_apply, smul_eq_mul]
  calc
    (T ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - i) * (c * K ((i : ℝ) * T / n)) * (n.choose i : ℝ) *
          ((n - i).choose (k - i) : ℝ)
        = (T ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1), c *
            ((-1 : ℝ) ^ (k - i) * K ((i : ℝ) * T / n) * (n.choose i : ℝ) *
              ((n - i).choose (k - i) : ℝ)) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = c * ((T ^ k)⁻¹ * ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - i) * K ((i : ℝ) * T / n) * (n.choose i : ℝ) *
            ((n - i).choose (k - i) : ℝ)) := by
          rw [← Finset.mul_sum]; ring

private lemma sum_range_sum_sub_eq_sum_add (n : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F i j =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), F i (k - i) := by
  rw [← sum_couplingFinset_fst, sum_couplingFinset_add]

/-- Monomial expansion of `intervalBernsteinApprox 0 T n K t` on $[0, T]$ for all $T \ne 0$,
$n \in \mathbb{N}$, and $t \in \mathbb{R}$. -/
theorem intervalBernsteinApprox_eq_sum_bernsteinMonomialCoeff {T : ℝ} (hT : T ≠ 0) (n : ℕ)
    (K : ℝ → ℝ) (t : ℝ) :
    intervalBernsteinApprox 0 T n K t =
      ∑ k ∈ Finset.range (n + 1), bernsteinMonomialCoeff T n k K * t ^ k := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [intervalBernsteinApprox_apply]
    have hstep1 :
        ∑ i ∈ Finset.range (n + 1),
            K (if n = 0 then 0 else 0 + (i : ℝ) / n * (T - 0)) * intervalBernstein 0 T n i t =
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
            (-1 : ℝ) ^ j * K ((i : ℝ) * T / n) * (n.choose i : ℝ) *
              ((n - i).choose j : ℝ) * (t / T) ^ (i + j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hn, ↓reduceIte, zero_add, sub_zero, div_mul_eq_mul_div]
      rw [intervalBernstein_def]
      simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one,
        eval_X, sub_zero]
      have hbin : (1 - t / T) ^ (n - i) = ∑ j ∈ Finset.range (n - i + 1),
          (-1 : ℝ) ^ j * ((n - i).choose j : ℝ) * (t / T) ^ j := by
        rw [show 1 - t / T = -(t / T) + 1 by ring, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
          ring
      rw [hbin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    rw [hstep1, sum_range_sum_sub_eq_sum_add n (fun i j ↦
      (-1 : ℝ) ^ j * K ((i : ℝ) * T / n) * (n.choose i : ℝ) *
        ((n - i).choose j : ℝ) * (t / T) ^ (i + j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bernsteinMonomialCoeff_def, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_of_le hik, div_pow]
    have hTk : T ^ k ≠ 0 := pow_ne_zero k hT
    field_simp [hTk]

end MonomialExpansion

section Witnesses

private lemma abs_sqrt_sub_sqrt_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt v - Real.sqrt u| ≤ Real.sqrt |v - u| := by
  wlog huv : u ≤ v
  · rw [abs_sub_comm, abs_sub_comm v u]
    exact this v u hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt huv)),
    abs_of_nonneg (sub_nonneg.mpr huv)]
  refine (Real.le_sqrt_of_sq_le ?_)
  have hmul : u ≤ Real.sqrt (u * v) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hsq_uv : Real.sqrt u * Real.sqrt v = Real.sqrt (u * v) := (Real.sqrt_mul hu v).symm
  nlinarith

/-- The truncated square-root function $t \mapsto \sqrt{\max(t, 0)}$ is $(1, 1/2)$-Hölder
continuous globally on $\mathbb{R}$. -/
theorem holder_sqrt_max_zero (s t : ℝ) :
    |Real.sqrt (max t 0) - Real.sqrt (max s 0)| ≤ 1 * |t - s| ^ (1 / 2 : ℝ) := by
  rw [one_mul, ← Real.sqrt_eq_rpow]
  refine (abs_sqrt_sub_sqrt_le (max s 0) (max t 0) (le_max_right _ _) (le_max_right _ _)).trans ?_
  refine Real.sqrt_le_sqrt ?_
  rcases le_total t 0 with ht0 | ht0 <;> rcases le_total s 0 with hs0 | hs0
  · simp [max_eq_right ht0, max_eq_right hs0]
  · rw [max_eq_right ht0, max_eq_left hs0, zero_sub, abs_neg, abs_of_nonneg hs0]
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [max_eq_left ht0, max_eq_right hs0, sub_zero, abs_of_nonneg ht0]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [max_eq_left ht0, max_eq_left hs0]

/-- Non-Lipschitz witness: $t \mapsto \sqrt{\max(t, 0)}$ is not Lipschitz continuous on $[0, 1]$,
so its $(1, 1/2)$-Hölder modulus is strictly sublinear. -/
theorem not_lipschitzOn_sqrt_max_zero :
    ¬ ∃ L : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.sqrt (max t 0) - Real.sqrt (max s 0)| ≤ L * |t - s| := by
  rintro ⟨L, hL⟩
  let k : ℝ := max L 1 + 1
  have hk1 : 1 < k := by dsimp [k]; linarith [le_max_right L 1]
  have hkL : L < k := by dsimp [k]; linarith [le_max_left L 1]
  let t : ℝ := k⁻¹ ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1.le)
  have h0t := hL 0 ⟨le_rfl, zero_le_one⟩ t ⟨ht0.le, ht1⟩
  have hsqrt : Real.sqrt (max t 0) = k⁻¹ := by
    rw [max_eq_left ht0.le]
    exact Real.sqrt_sq (inv_nonneg.mpr (zero_le_one.trans hk1.le))
  simp only [max_self, Real.sqrt_zero, sub_zero, hsqrt] at h0t
  rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < k)), abs_of_pos ht0] at h0t
  have h1 : k⁻¹ ≤ L * k⁻¹ ^ 2 := h0t
  have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ k ^ 2)
  have hleft : k⁻¹ * k ^ 2 = k := by field_simp [(by positivity : k ≠ 0)]
  have hright : L * k⁻¹ ^ 2 * k ^ 2 = L := by field_simp [(by positivity : k ≠ 0)]
  rw [hleft, hright] at hmul
  linarith

/-- Pointwise fractional-Hölder Bernstein error witness for $t \mapsto \sqrt{\max(t, 0)}$ on
$[0, 1]$. -/
theorem abs_sub_intervalBernsteinApprox_sqrt_max_zero_le {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |Real.sqrt (max t 0) - intervalBernsteinApprox 0 1 n (fun u ↦ Real.sqrt (max u 0)) t| ≤
      (t * (1 - t) / n) ^ (1 / 4 : ℝ) := by
  have h := abs_sub_intervalBernsteinApprox_zero_le_of_holder zero_lt_one hn zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun s _ t _ ↦ holder_sqrt_max_zero s t) ht
  simpa only [one_mul, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using h

/-- Uniform $O(n^{-1/4})$ rate witness for Bernstein approximation of $t \mapsto \sqrt{\max(t, 0)}$
on $[0, 1]$. -/
theorem abs_sub_intervalBernsteinApprox_sqrt_max_zero_le_rate {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |Real.sqrt (max t 0) - intervalBernsteinApprox 0 1 n (fun u ↦ Real.sqrt (max u 0)) t| ≤
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have h := abs_sub_intervalBernsteinApprox_zero_le_uniform_of_holder zero_lt_one hn zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun s _ t _ ↦ holder_sqrt_max_zero s t) ht
  simpa only [one_mul, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using h

/-- Regularity preservation witness for $t \mapsto \sqrt{\max(t, 0)}$ on $[0, 1]$ across all degrees
$n \in \mathbb{N}$. -/
theorem abs_intervalBernsteinApprox_sqrt_max_zero_sub_le (n : ℕ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |intervalBernsteinApprox 0 1 n (fun u ↦ Real.sqrt (max u 0)) t -
        intervalBernsteinApprox 0 1 n (fun u ↦ Real.sqrt (max u 0)) s| ≤ |t - s| ^ (1 / 2 : ℝ) := by
  have h := abs_intervalBernsteinApprox_zero_sub_le_of_holder zero_lt_one n zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun u _ v _ ↦ holder_sqrt_max_zero u v) hs ht
  simpa only [one_mul] using h

/-- Exact quadratic evaluation identity on $[0, 1]$: for every $n > 0$ and $t \in \mathbb{R}$,
$\mathcal{B}_n^{[0, 1]}(u \mapsto u^2)(t) = t^2 + \frac{t(1 - t)}{n}$. -/
theorem intervalBernsteinApprox_sq_zero_one {n : ℕ} (hn : 0 < n) (t : ℝ) :
    intervalBernsteinApprox 0 1 n (fun u ↦ u ^ 2) t = t ^ 2 + t * (1 - t) / n := by
  rw [intervalBernsteinApprox_def]
  simp only [zero_add, sub_zero, mul_one, div_one, bernsteinOperator_sq hn.ne', eval_add,
    eval_pow, eval_mul, eval_C, eval_X, eval_sub, eval_one]
  ring

/-- Exact quadratic midpoint error witness: for every $n > 0$, the Bernstein approximation error of
$t \mapsto t^2$ on $[0, 1]$ at $t = 1 / 2$ equals $\frac{1}{4 n}$. -/
theorem abs_sub_intervalBernsteinApprox_sq_half {n : ℕ} (hn : 0 < n) :
    |(1 / 2 : ℝ) ^ 2 - intervalBernsteinApprox 0 1 n (fun u ↦ u ^ 2) (1 / 2)| =
      1 / (4 * (n : ℝ)) := by
  rw [intervalBernsteinApprox_sq_zero_one hn (1 / 2)]
  have hdiff : (1 / 2 : ℝ) ^ 2 - ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 - 1 / 2) / n) =
      -(1 / (4 * (n : ℝ))) := by ring
  rw [hdiff, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (n : ℝ)))]

end Witnesses

end Polynomial
