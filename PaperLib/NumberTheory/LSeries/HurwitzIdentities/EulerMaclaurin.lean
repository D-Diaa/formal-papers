module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaEulerMaclaurin
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.LerchZeta
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Arbitrary-Order Euler–Maclaurin Expansion for the Hurwitz Zeta Function

This module constructs the arbitrary-order Euler–Maclaurin representation and explicit remainder
estimate for `HurwitzZeta.hurwitzZeta` in the shift parameter $a \in (0, 1]$ on the right
half-plane $\{\mathrm{Re}(s) > 1 - 2r\} \setminus \{1\}$, together with its exact value at $s = 0$
and parameter-derivative helper for the remainder cell integrals.

## Main declarations

- `HurwitzZeta.hurwitzEMMain`, `HurwitzZeta.hurwitzEMMain_def`
- `HurwitzZeta.hurwitzEMCell`
- `HurwitzZeta.hurwitzZeta_eq_em`
- `HurwitzZeta.norm_hurwitzZeta_sub_hurwitzEMMain_le`
- `HurwitzZeta.hurwitzZeta_zero_eq_half_sub`
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace HurwitzZeta

/-- Order-`2 r` Euler–Maclaurin main approximation to `hurwitzZeta (a : UnitAddCircle) s` for
`a ∈ (0, 1]`, using cutoff `1` so that `1 + a ≥ 1`. -/
noncomputable def hurwitzEMMain (r : ℕ) (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-s) +
    ((1 + a : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
    (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s) +
    ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        Complex.ascPochhammer s (2 * k - 1) * ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))

/-- Definitional unfolding of `hurwitzEMMain`. -/
theorem hurwitzEMMain_def (r : ℕ) (a : ℝ) (s : ℂ) :
    hurwitzEMMain r a s =
      (a : ℂ) ^ (-s) +
        ((1 + a : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s) +
        ∑ k ∈ Finset.Icc 1 r,
          ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            Complex.ascPochhammer s (2 * k - 1) *
            ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) := rfl

/-- Single Euler–Maclaurin remainder cell integral over $[0, 1]$ with shift parameter $a$. -/
noncomputable def hurwitzEMCell (k n : ℕ) (a : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bernoulliFun k u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))

/-- Definitional unfolding of `hurwitzEMCell`. -/
theorem hurwitzEMCell_def (k n : ℕ) (a : ℝ) (s : ℂ) :
    hurwitzEMCell k n a s =
      ∫ u in (0 : ℝ)..1,
        (bernoulliFun k u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + (k : ℂ))) := rfl

private lemma differentiable_ascPochhammer (m : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Complex.ascPochhammer s m) := by
  induction m with
  | zero => simp [Complex.ascPochhammer_zero]
  | succ m ih =>
    have hfun : (fun s : ℂ ↦ Complex.ascPochhammer s (m + 1)) =
        fun s : ℂ ↦ Complex.ascPochhammer s m * (s + (m : ℂ)) :=
      funext fun s ↦ Complex.ascPochhammer_succ s m
    rw [hfun]
    exact ih.fun_mul (differentiable_id.add_const _)

private lemma hasDerivAt_shift_hurwitz_cpow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (w : ℂ)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ ↦ (((n : ℝ) + a + t : ℝ) : ℂ) ^ w)
      (w * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hpos : (0 : ℝ) < (n : ℝ) + a + u := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hslit : (((n : ℝ) + a + u : ℝ) : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos]))
  have h1 : HasDerivAt (fun z : ℂ ↦ (((n : ℝ) + a : ℝ) : ℂ) + z) 1 (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).const_add _
  have h2 := (h1.cpow_const (by simpa [ofReal_add] using hslit) (c := w)).comp_ofReal
  simpa [Function.comp_def, ofReal_add, add_assoc] using h2

private lemma continuousOn_shift_hurwitz_cpow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (((n : ℝ) + a + t : ℝ) : ℂ) ^ w) (uIcc (0 : ℝ) 1) := by
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact (hasDerivAt_shift_hurwitz_cpow hn ha w hu.1).continuousAt.continuousWithinAt

private lemma hurwitzEMCell_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : s ≠ 1) :
    hurwitzEMCell 0 n a s =
      ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) / (1 - s) -
        (((n : ℝ) + a : ℝ) : ℂ) ^ (1 - s) / (1 - s) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (((n : ℝ) + a + t : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((bernoulliFun 0 u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + ((0 : ℕ) : ℂ)))) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := (hasDerivAt_shift_hurwitz_cpow hn ha (1 - s) hu.1).div_const (1 - s)
    convert h using 1
    simp only [bernoulliFun_zero, ofReal_one, one_mul, Nat.cast_zero, add_zero]
    rw [mul_div_cancel_left₀ _ h1s]
    congr 1; ring
  have hcont : ContinuousOn
      (fun u : ℝ ↦
        (bernoulliFun 0 u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + ((0 : ℕ) : ℂ))))
      (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 0)).continuousOn.mul
      (continuousOn_shift_hurwitz_cpow hn ha _)
  rw [hurwitzEMCell, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hcast : (((n : ℝ) + a + 1 : ℝ) : ℂ) = ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) := by
    push_cast; ring_nf
  have hcast0 : (((n : ℝ) + a + 0 : ℝ) : ℂ) = (((n : ℝ) + a : ℝ) : ℂ) := by simp
  rw [hcast, hcast0]

private lemma hurwitzEMCell_step_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    {s : ℂ} (hs : s ≠ 1) :
    (1 / 2 : ℂ) * ((((n : ℝ) + a : ℝ) : ℂ) ^ (-s) + ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      (((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) -
          (((n : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s) -
        s * hurwitzEMCell 1 n a s := by
  let u : ℝ → ℂ := fun t ↦ (((n : ℝ) + a + t : ℝ) : ℂ) ^ (-s)
  let u' : ℝ → ℂ := fun t ↦ (-s) * (((n : ℝ) + a + t : ℝ) : ℂ) ^ (-(s + 1))
  let v : ℝ → ℂ := fun t ↦ (bernoulliFun 1 t : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (bernoulliFun 0 t : ℂ)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := continuousOn_shift_hurwitz_cpow hn ha (-s)
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 1)).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at ht
    convert hasDerivAt_shift_hurwitz_cpow hn ha (-s) ht.1.le using 1
    dsimp [u']; congr 2; ring
  have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := fun t _ ↦ by
    simpa [v, v'] using (hasDerivAt_bernoulliFun 1 t).ofReal_comp
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (continuousOn_const.mul (continuousOn_shift_hurwitz_cpow hn ha (-(s + 1)))).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 0)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hLHS : ∫ t in (0 : ℝ)..1, u t * v' t = hurwitzEMCell 0 n a s := by
    rw [hurwitzEMCell]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [u, v', mul_comm]
  have hRHS_int : ∫ t in (0 : ℝ)..1, u' t * v t = (-s) * hurwitzEMCell 1 n a s := by
    rw [hurwitzEMCell, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; push_cast; ring
  rw [hLHS, hurwitzEMCell_zero hn ha hs, hRHS_int] at hibp
  have hv1 : v 1 = (1 / 2 : ℂ) := by simp [v, bernoulliFun_one]; norm_num
  have hv0 : v 0 = -(1 / 2 : ℂ) := by simp [v, bernoulliFun_one]
  have hu1 : u 1 = ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) := by
    simp only [u]; congr 1; push_cast; ring_nf
  have hu0 : u 0 = (((n : ℝ) + a : ℝ) : ℂ) ^ (-s) := by simp [u]
  rw [hv1, hv0, hu1, hu0] at hibp
  rw [sub_div]
  linear_combination -hibp

private lemma hurwitzEMCell_step {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    hurwitzEMCell k n a s =
      ((bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
        (((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (k : ℂ))) -
          (((n : ℝ) + a : ℝ) : ℂ) ^ (-(s + (k : ℂ)))) +
      ((s + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * hurwitzEMCell (k + 1) n a s := by
  let u : ℝ → ℂ := fun t ↦ (((n : ℝ) + a + t : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let u' : ℝ → ℂ :=
    fun t ↦ (-(s + (k : ℂ))) * (((n : ℝ) + a + t : ℝ) : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ)))
  let v : ℝ → ℂ := fun t ↦ ((bernoulliFun (k + 1) t / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (bernoulliFun k t : ℂ)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := continuousOn_shift_hurwitz_cpow hn ha _
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun (k + 1)).div_const _)).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at ht
    convert hasDerivAt_shift_hurwitz_cpow hn ha (-(s + (k : ℂ))) ht.1.le using 1
    dsimp [u']; congr 2; push_cast; ring
  have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := fun t _ ↦ by
    simpa [v, v'] using (antideriv_bernoulliFun k t).ofReal_comp
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (continuousOn_const.mul (continuousOn_shift_hurwitz_cpow hn ha _)).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hLHS : ∫ t in (0 : ℝ)..1, u t * v' t = hurwitzEMCell k n a s := by
    rw [hurwitzEMCell]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [u, v', mul_comm]
  have hRHS_int : ∫ t in (0 : ℝ)..1, u' t * v t =
      (-(s + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * hurwitzEMCell (k + 1) n a s := by
    rw [hurwitzEMCell, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; push_cast; ring
  have hk1 : k + 1 ≠ 1 := by omega
  have hv1 : v 1 = (bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    simp [v, bernoulliFun_endpoints_eq_of_ne_one hk1, bernoulliFun_eval_zero]
  have hv0 : v 0 = (bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    simp [v, bernoulliFun_eval_zero]
  have hu1 : u 1 = ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (k : ℂ))) := by
    simp only [u]; congr 1; push_cast; ring_nf
  have hu0 : u 0 = (((n : ℝ) + a : ℝ) : ℂ) ^ (-(s + (k : ℂ))) := by simp [u]
  rw [hLHS, hRHS_int, hv1, hv0, hu1, hu0] at hibp
  linear_combination hibp

private lemma hurwitzEMCell_expand {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : s ≠ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℂ) * ((((n : ℝ) + a : ℝ) : ℂ) ^ (-s) + ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      (((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) - (((n : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s) -
      (∑ j ∈ Finset.Ico 1 m,
        ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * Complex.ascPochhammer s j *
          (((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (j : ℂ))) -
            (((n : ℝ) + a : ℝ) : ℂ) ^ (-(s + (j : ℂ))))) -
      (Complex.ascPochhammer s m / (m.factorial : ℂ)) * hurwitzEMCell m n a s := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, Complex.ascPochhammer_succ,
      Complex.ascPochhammer_zero, one_mul, Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_zero,
      add_zero]
    exact hurwitzEMCell_step_zero hn ha hs
  | succ m hm ih =>
    rw [ih, hurwitzEMCell_step hm hn ha s, Finset.sum_Ico_succ_top hm]
    have hfac : ((m + 1).factorial : ℂ) = (m.factorial : ℂ) * ((m + 1 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Complex.ascPochhammer_succ, hfac]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    ring

private lemma hurwitzEMCell_sum_even_eq (r : ℕ) (s : ℂ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.Ico 1 (2 * r),
        ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * Complex.ascPochhammer s j * f j) =
      ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          Complex.ascPochhammer s (2 * k - 1) * f (2 * k - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hIco' : Finset.Ico 1 (2 * (r + 1)) =
          insert (2 * r + 1) (insert (2 * r) (Finset.Ico 1 (2 * r))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIcc' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hodd : bernoulli (2 * r + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨r, rfl⟩ (by omega)
      rw [hIco', Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        hodd, Rat.cast_zero, zero_div, zero_mul, zero_mul, zero_add, ih,
        hIcc', Finset.sum_insert (by simp),
        show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show 2 * (r + 1) = 2 * r + 1 + 1 by omega]

lemma norm_hurwitzEMCell_even_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    {s : ℂ} (hs : 1 - (2 * r : ℝ) < s.re) :
    ‖hurwitzEMCell (2 * r) n a s‖ ≤
      |(bernoulli (2 * r) : ℝ)| / (s.re + (2 * r : ℝ) - 1) *
        (((n : ℝ) + a) ^ (-(s.re + (2 * r : ℝ) - 1)) -
          (((n + 1 : ℕ) : ℝ) + a) ^ (-(s.re + (2 * r : ℝ) - 1))) := by
  have hα_pos : 0 < s.re + (2 * r : ℝ) - 1 := by linarith
  have hint_bd : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bernoulliFun (2 * r) u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + ((2 * r : ℕ) : ℂ)))‖ ≤
        |(bernoulli (2 * r) : ℝ)| * ((n : ℝ) + a + u) ^ (-(s.re + (2 * r : ℝ))) := by
    intro u hu
    have hpos : 0 < (n : ℝ) + a + u := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hu.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (-(s + ((2 * r : ℕ) : ℂ))).re = -(s.re + (2 * r : ℝ)) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      (Complex.abs_bernoulliFun_even_le (k := r) (by omega) ⟨hu.1.le, hu.2⟩)
      (Real.rpow_nonneg hpos.le _)
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ |(bernoulli (2 * r) : ℝ)| *
      ((n : ℝ) + a + u) ^ (-(s.re + (2 * r : ℝ)))) (uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.mul ?_
    refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [Pi.add_apply, id_eq]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hu.1]
  have hnorm_le : ‖hurwitzEMCell (2 * r) n a s‖ ≤
      ∫ u in (0 : ℝ)..1, |(bernoulli (2 * r) : ℝ)| *
        ((n : ℝ) + a + u) ^ (-(s.re + (2 * r : ℝ))) := by
    rw [hurwitzEMCell]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hint_bd) hcont_rhs.intervalIntegrable
  have heval : ∫ u in (0 : ℝ)..1, ((n : ℝ) + a + u) ^ (-(s.re + (2 * r : ℝ))) =
      (((n : ℝ) + a) ^ (-(s.re + (2 * r : ℝ) - 1)) -
        (((n + 1 : ℕ) : ℝ) + a) ^ (-(s.re + (2 * r : ℝ) - 1))) /
        (s.re + (2 * r : ℝ) - 1) := by
    set α : ℝ := s.re + (2 * r : ℝ) - 1
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(((n : ℝ) + a + t) ^ (-α) / α))
          (((n : ℝ) + a + u) ^ (-(s.re + (2 * r : ℝ)))) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hpos : 0 < (n : ℝ) + a + u := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + a + t) ^ (-α))
          ((-α) * ((n : ℝ) + a + u) ^ (-α - 1)) u := by
        simpa using ((hasDerivAt_id u).const_add ((n : ℝ) + a)).rpow_const
          (Or.inl hpos.ne') (p := -α)
      convert (h1.div_const α).neg using 1
      have hαne : α ≠ 0 := hα_pos.ne'
      rw [show -α - 1 = -(s.re + (2 * r : ℝ)) by dsimp [α]; ring]
      field_simp
    have hcont : ContinuousOn (fun u : ℝ ↦ ((n : ℝ) + a + u) ^ (-(s.re + (2 * r : ℝ))))
        (uIcc (0 : ℝ) 1) := by
      refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
      rw [uIcc_of_le zero_le_one] at hu
      simp only [Pi.add_apply, id_eq]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hu.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hcast : (n : ℝ) + a + 1 = ((n + 1 : ℕ) : ℝ) + a := by push_cast; ring
    rw [hcast, add_zero]; ring
  rw [intervalIntegral.integral_const_mul, heval] at hnorm_le
  exact hnorm_le.trans_eq (by ring)

lemma hasSum_telesc_hurwitz_rpow_neg {a : ℝ} (ha : 0 ≤ a) {α : ℝ} (hα : 0 < α) :
    HasSum (fun m : ℕ ↦
        (((1 + m : ℕ) : ℝ) + a) ^ (-α) - (((1 + m + 1 : ℕ) : ℝ) + a) ^ (-α))
      ((1 + a) ^ (-α)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        ((((1 + m : ℕ) : ℝ) + a) ^ (-α) - (((1 + m + 1 : ℕ) : ℝ) + a) ^ (-α)) =
        (1 + a) ^ (-α) - (((1 + M : ℕ) : ℝ) + a) ^ (-α) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, show 1 + (M + 1) = 1 + M + 1 by omega]
        ring
    simp_rw [hsum]
    have hlim : Tendsto (fun M : ℕ ↦ (((1 + M : ℕ) : ℝ) + a) ^ (-α)) atTop (𝓝 0) := by
      have harg : Tendsto (fun M : ℕ ↦ ((1 + M : ℕ) : ℝ) + a) atTop atTop := by
        have hnat : Tendsto (fun M : ℕ ↦ (1 : ℝ) + (M : ℝ)) atTop atTop :=
          tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
        simpa [Nat.cast_add, Nat.cast_one] using hnat.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hα).comp harg
    simpa using tendsto_const_nhds.sub hlim
  · intro m
    rw [sub_nonneg]
    have hpos : (0 : ℝ) < ((1 + m : ℕ) : ℝ) + a := by positivity
    have hle : ((1 + m : ℕ) : ℝ) + a ≤ ((1 + m + 1 : ℕ) : ℝ) + a := by push_cast; linarith
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)

lemma summable_hurwitzEMCell_even {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    Summable (fun m : ℕ ↦ hurwitzEMCell (2 * r) (1 + m) a s) := by
  set α : ℝ := s.re + (2 * r : ℝ) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdom := (hasSum_telesc_hurwitz_rpow_neg ha hα_pos).summable.mul_left
    (|(bernoulli (2 * r) : ℝ)| / α)
  exact Summable.of_norm_bounded hdom fun m ↦ norm_hurwitzEMCell_even_le hr (by omega) ha hs

private lemma norm_tsum_hurwitzEMCell_even_le {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a)
    {s : ℂ} (hs : 1 - (2 * r : ℝ) < s.re) :
    ‖∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s‖ ≤
      |(bernoulli (2 * r) : ℝ)| /
        ((s.re + (2 * r : ℝ) - 1) * (1 + a) ^ (s.re + (2 * r : ℝ) - 1)) := by
  set α : ℝ := s.re + (2 * r : ℝ) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdom := (hasSum_telesc_hurwitz_rpow_neg ha hα_pos).mul_left
    (|(bernoulli (2 * r) : ℝ)| / α)
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖hurwitzEMCell (2 * r) (1 + m) a s‖) :=
    (summable_hurwitzEMCell_even hr ha hs).norm
  calc ‖∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s‖
      ≤ ∑' m : ℕ, ‖hurwitzEMCell (2 * r) (1 + m) a s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (|(bernoulli (2 * r) : ℝ)| / α *
          ((((1 + m : ℕ) : ℝ) + a) ^ (-α) - (((1 + m + 1 : ℕ) : ℝ) + a) ^ (-α))) :=
        Summable.tsum_le_tsum (fun m ↦ norm_hurwitzEMCell_even_le hr (by omega) ha hs)
          hnorm_sum hdom.summable
    _ = |(bernoulli (2 * r) : ℝ)| / α * (1 + a) ^ (-α) := hdom.tsum_eq
    _ = |(bernoulli (2 * r) : ℝ)| / (α * (1 + a) ^ α) := by
        rw [Real.rpow_neg (by linarith), div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]

private lemma hurwitzZeta_eq_em_of_one_lt_re {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    hurwitzZeta (a : UnitAddCircle) s =
      hurwitzEMMain r a s -
        (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s := by
  have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  have hzeta_has := hasSum_hurwitzZeta_Ioc_of_one_lt_re ha hs
  have hLHS_telesc : ∀ M : ℕ,
      (∑ m ∈ Finset.range M,
          ((1 / 2 : ℂ) * ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) +
            (1 / 2 : ℂ) * ((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s))) =
      (∑ m ∈ Finset.range M, ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s)) -
        (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show 1 + (M + 1) = 1 + M + 1 by omega]
      ring
  have htelesc_pow : ∀ (w : ℂ) (M : ℕ),
      ∑ m ∈ Finset.range M,
          (((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ w -
            ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ w) =
        ((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ w - ((1 + a : ℝ) : ℂ) ^ w := by
    intro w M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show 1 + (M + 1) = 1 + M + 1 by omega]
      ring
  have hpart : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s)) -
        (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) =
      (((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) - ((1 + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s) -
      (∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          Complex.ascPochhammer s (2 * k - 1) *
          (((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) -
            ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))))) -
      (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑ m ∈ Finset.range M, hurwitzEMCell (2 * r) (1 + m) a s := by
    intro M
    have hpt : ∀ m : ℕ,
        (1 / 2 : ℂ) * ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) +
          (1 / 2 : ℂ) * ((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) =
        (((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) -
            ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s) -
        (∑ j ∈ Finset.Ico 1 (2 * r),
          ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * Complex.ascPochhammer s j *
            (((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (j : ℂ))) -
              ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (j : ℂ))))) -
        (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          hurwitzEMCell (2 * r) (1 + m) a s := fun m ↦ by
      rw [← mul_add]
      exact hurwitzEMCell_expand (by omega) ha.1.le hs_ne1 (2 * r) (by omega)
    have hsum :
        (∑ m ∈ Finset.range M,
          ((1 / 2 : ℂ) * ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s) +
            (1 / 2 : ℂ) * ((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s))) =
        (∑ m ∈ Finset.range M,
          (((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) -
            ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s)) -
        (∑ j ∈ Finset.Ico 1 (2 * r),
          ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * Complex.ascPochhammer s j *
            (∑ m ∈ Finset.range M,
              (((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (j : ℂ))) -
                ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (j : ℂ)))))) -
        (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑ m ∈ Finset.range M, hurwitzEMCell (2 * r) (1 + m) a s := by
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hpole :
        (∑ m ∈ Finset.range M,
          (((((1 + m + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) -
            ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s)) =
          (((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) - ((1 + a : ℝ) : ℂ) ^ (1 - s)) /
            (1 - s) := by
      rw [← Finset.sum_div, htelesc_pow]
    simp_rw [htelesc_pow] at hsum
    rw [hpole, hurwitzEMCell_sum_even_eq] at hsum
    linear_combination hsum - hLHS_telesc M
  have hlim_pow : ∀ w : ℂ, w.re < 0 →
      Tendsto (fun M : ℕ ↦ ((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ,
        ‖((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ w‖ = (((1 + M : ℕ) : ℝ) + a) ^ w.re := fun M ↦ by
      have ha_pos : 0 < a := ha.1
      have hpos : (0 : ℝ) < ((1 + M : ℕ) : ℝ) + a := by positivity
      exact Complex.norm_cpow_eq_rpow_re_of_pos hpos w
    simp_rw [hnorm]
    have harg : Tendsto (fun M : ℕ ↦ ((1 + M : ℕ) : ℝ) + a) atTop atTop := by
      have hnat : Tendsto (fun M : ℕ ↦ (1 : ℝ) + (M : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
      simpa [Nat.cast_add, Nat.cast_one] using hnat.atTop_add tendsto_const_nhds
    simpa [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (show 0 < -w.re by linarith)).comp harg
  have hlim_zeta :
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s))
        atTop (𝓝 (hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s))) := by
    have hsplit : HasSum (fun n : ℕ ↦ 1 / ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ s)
        (hurwitzZeta (a : UnitAddCircle) s - ∑ i ∈ Finset.range 1, 1 / ((i + a : ℝ) : ℂ) ^ s) := by
      simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).mpr hzeta_has
    have hsum1 : (∑ i ∈ Finset.range 1, 1 / ((i + a : ℝ) : ℂ) ^ s) = (a : ℂ) ^ (-s) := by
      simp [one_div, cpow_neg]
    rw [hsum1] at hsplit
    have hlim := hsplit.tendsto_sum_nat
    refine hlim.congr fun M ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_div, cpow_neg, show ((m + 1 : ℕ) : ℝ) + a = ((1 + m : ℕ) : ℝ) + a by push_cast; ring]
  have hlim_LHS : Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.range M, ((((1 + m : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s)) -
        (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-s))
      atTop
      (𝓝 (hurwitzZeta (a : UnitAddCircle) s - (a : ℂ) ^ (-s) -
        (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s))) := by
    simpa using
      (hlim_zeta.sub (tendsto_const_nhds (x := (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s)))).add
        ((hlim_pow (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ))
  have hlim_pole : Tendsto (fun M : ℕ ↦
      (((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (1 - s) - ((1 + a : ℝ) : ℂ) ^ (1 - s)) / (1 - s))
      atTop (𝓝 (((1 + a : ℝ) : ℂ) ^ (1 - s) / (s - 1))) := by
    have h := ((hlim_pow (1 - s) (by simp; linarith)).sub
      (tendsto_const_nhds (x := ((1 + a : ℝ) : ℂ) ^ (1 - s)))).div_const (1 - s)
    convert h using 2
    rw [zero_sub, neg_div, ← div_neg, neg_sub]
  have hlim_bern : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          Complex.ascPochhammer s (2 * k - 1) *
          (((((1 + M : ℕ) : ℝ) + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) -
            ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))
      atTop (𝓝 (-(∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          Complex.ascPochhammer s (2 * k - 1) *
          ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))) := by
    rw [← Finset.sum_neg_distrib]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hre : (-(s + (2 * k - 1 : ℕ))).re < 0 := by
      simp only [neg_re, add_re, natCast_re]
      have : (0 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by positivity
      linarith
    simpa using (((hlim_pow _ hre).sub
      (tendsto_const_nhds (x := ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))).const_mul _)
  have hlim_rem : Tendsto (fun M : ℕ ↦
      (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑ m ∈ Finset.range M, hurwitzEMCell (2 * r) (1 + m) a s)
      atTop (𝓝 ((Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s)) :=
    ((summable_hurwitzEMCell_even hr ha.1.le (by linarith)).hasSum.tendsto_sum_nat).const_mul _
  have heq := tendsto_nhds_unique (hlim_LHS.congr fun M ↦ by simpa [sub_add] using hpart M)
    ((hlim_pole.sub hlim_bern).sub hlim_rem)
  rw [hurwitzEMMain]
  linear_combination heq

private lemma differentiable_hurwitzEMCell {k n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Differentiable ℂ (fun s : ℂ ↦ hurwitzEMCell k n a s) := by
  intro s₀
  let F : ℂ → ℝ → ℂ :=
    fun s u ↦ (bernoulliFun k u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s u ↦
    -(bernoulliFun k u : ℂ) * Complex.log (((n : ℝ) + a + u : ℝ) : ℂ) *
      (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  have hpos_u : ∀ u ∈ Icc (0 : ℝ) 1, (0 : ℝ) < (n : ℝ) + a + u := fun u hu ↦ by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hu.1]
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := fun s ↦
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.mul
      (continuousOn_shift_hurwitz_cpow hn ha _)
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) := by
    refine ((ContinuousOn.neg
      (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn).mul ?_).mul
      (continuousOn_shift_hurwitz_cpow hn ha _)
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hslit : (((n : ℝ) + a + u : ℝ) : ℂ) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos_u u hu]))
    have hlog_c : ContinuousAt Complex.log (((n : ℝ) + a + u : ℝ) : ℂ) :=
      (Complex.hasDerivAt_log hslit).continuousAt
    exact (hlog_c.comp (f := fun t : ℝ ↦ (((n : ℝ) + a + t : ℝ) : ℂ))
      (by fun_prop)).continuousWithinAt
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  have hB' : ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun k u| ≤ B := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hB u hu
  let C : ℝ :=
    max B 0 * Real.log ((n : ℝ) + a + 1) * max (((n : ℝ) + a + 1) ^ (|s₀.re| + 1 + k)) 1
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := Metric.closedBall s₀ 1)
    (F := F) (F' := F') (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hcont_F s).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (hcont_F s₀).intervalIntegrable
    ((hcont_F'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun u hu s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hpos : 0 < (n : ℝ) + a + u := hpos_u u hu'
      have h1 : (1 : ℝ) ≤ (n : ℝ) + a + u := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have hle_n1 : (n : ℝ) + a + u ≤ (n : ℝ) + a + 1 := by linarith [hu.2]
      have hsre : |s.re| ≤ |s₀.re| + 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hs
        have h1' : |s.re - s₀.re| ≤ 1 := (Complex.abs_re_le_norm (s - s₀)).trans hs
        have h2' := abs_add_le (s.re - s₀.re) s₀.re
        have h3' : s.re - s₀.re + s₀.re = s.re := by ring
        rw [h3'] at h2'
        linarith
      have hlog_eq : ‖Complex.log (((n : ℝ) + a + u : ℝ) : ℂ)‖ = Real.log ((n : ℝ) + a + u) := by
        rw [← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg h1)]
      have hpow_le : ‖(((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))‖ ≤
          max (((n : ℝ) + a + 1) ^ (|s₀.re| + 1 + k)) 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (-(s + (k : ℂ))).re ≤ |s₀.re| + 1 + k := by
          simp only [neg_re, add_re, natCast_re]
          linarith [neg_abs_le s.re]
        calc ((n : ℝ) + a + u) ^ (-(s + (k : ℂ))).re
            ≤ ((n : ℝ) + a + u) ^ (|s₀.re| + 1 + k) := Real.rpow_le_rpow_of_exponent_le h1 hre
          _ ≤ ((n : ℝ) + a + 1) ^ (|s₀.re| + 1 + k) :=
              Real.rpow_le_rpow hpos.le hle_n1 (by positivity)
          _ ≤ max _ 1 := le_max_left _ _
      have hlog_le : Real.log ((n : ℝ) + a + u) ≤ Real.log ((n : ℝ) + a + 1) :=
        Real.log_le_log hpos hle_n1
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hlog_eq]
      exact mul_le_mul (mul_le_mul ((hB' u hu').trans (le_max_left _ _)) hlog_le
        (Real.log_nonneg h1) (le_max_right _ _)) hpow_le (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (Real.log_nonneg (by linarith))))
    intervalIntegrable_const
    (Eventually.of_forall fun u hu s _ ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hpos : (0 : ℝ) < (n : ℝ) + a + u := hpos_u u ⟨hu.1.le, hu.2⟩
      have hne : (((n : ℝ) + a + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h1 : HasDerivAt (fun w : ℂ ↦ (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(w + (k : ℂ))))
          ((((n : ℝ) + a + u : ℝ) : ℂ) ^ (-(s + (k : ℂ))) *
            Complex.log (((n : ℝ) + a + u : ℝ) : ℂ) * (-1)) s :=
        ((hasDerivAt_id s).add_const (k : ℂ)).neg.const_cpow (Or.inl hne)
      convert h1.const_mul (bernoulliFun k u : ℂ) using 1
      dsimp [F']; ring)
  exact hdiff.2.differentiableAt

private lemma differentiableOn_tsum_hurwitzEMCell_even {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : 0 ≤ a) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s)
      {s : ℂ | 1 - (2 * r : ℝ) < s.re} := by
  intro s₀ hs₀
  change 1 - (2 * r : ℝ) < s₀.re at hs₀
  let σ₀ : ℝ := (1 - (2 * r : ℝ) + s₀.re) / 2
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ U := by dsimp [U, σ₀]; linarith
  have hα_pos : 0 < σ₀ + (2 * r : ℝ) - 1 := by dsimp [σ₀]; linarith
  let α : ℝ := σ₀ + (2 * r : ℝ) - 1
  have hu_sum : Summable (fun m : ℕ ↦ |(bernoulli (2 * r) : ℝ)| / α *
      ((((1 + m : ℕ) : ℝ) + a) ^ (-α) - (((1 + m + 1 : ℕ) : ℝ) + a) ^ (-α))) :=
    (hasSum_telesc_hurwitz_rpow_neg ha hα_pos).summable.mul_left _
  have hdiffU : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s) U := by
    refine differentiableOn_tsum_of_summable_norm hu_sum
      (fun m ↦
        (differentiable_hurwitzEMCell (k := 2 * r) (n := 1 + m) (by omega) ha).differentiableOn)
      hU_open fun m s hs ↦ ?_
    have h2 : ‖hurwitzEMCell (2 * r) (1 + m) a s‖ ≤
        ∫ u in (0 : ℝ)..1, |(bernoulli (2 * r) : ℝ)| *
          (((1 + m : ℕ) : ℝ) + a + u) ^ (-(σ₀ + (2 * r : ℝ))) := by
      rw [hurwitzEMCell]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun u hu ↦ ?_) ?_
      · have hpos : (0 : ℝ) < ((1 + m : ℕ) : ℝ) + a + u := by
          have : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + m)
          linarith [hu.1]
        have hge1 : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) + a + u := by
          have : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + m)
          linarith [hu.1]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (-(s + ((2 * r : ℕ) : ℂ))).re ≤ -(σ₀ + (2 * r : ℝ)) := by
          simp only [neg_re, add_re, natCast_re]
          have hs' : σ₀ < s.re := hs
          push_cast at *
          linarith
        exact mul_le_mul (Complex.abs_bernoulliFun_even_le (k := r) (by omega) ⟨hu.1.le, hu.2⟩)
          (Real.rpow_le_rpow_of_exponent_le hge1 hre) (by positivity) (abs_nonneg _)
      · refine (continuousOn_const.mul
          (((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_))
          |>.intervalIntegrable
        rw [uIcc_of_le zero_le_one] at hu
        simp only [Pi.add_apply, id_eq]
        have : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + m)
        linarith [hu.1]
    have heval : ∫ u in (0 : ℝ)..1, (((1 + m : ℕ) : ℝ) + a + u) ^ (-(σ₀ + (2 * r : ℝ))) =
        ((((1 + m : ℕ) : ℝ) + a) ^ (-α) - (((1 + m + 1 : ℕ) : ℝ) + a) ^ (-α)) / α := by
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -((((1 + m : ℕ) : ℝ) + a + t) ^ (-α) / α))
            ((((1 + m : ℕ) : ℝ) + a + u) ^ (-(σ₀ + (2 * r : ℝ)))) u := by
        intro u hu
        rw [uIcc_of_le zero_le_one] at hu
        have hpos : (0 : ℝ) < ((1 + m : ℕ) : ℝ) + a + u := by
          have : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + m)
          linarith [hu.1]
        have h1' := ((hasDerivAt_id u).const_add (((1 + m : ℕ) : ℝ) + a)).rpow_const
          (Or.inl hpos.ne') (p := -α)
        have hdiv := (h1'.div_const α).neg
        simp only [id_eq] at hdiv
        convert hdiv using 1
        have hαne : α ≠ 0 := hα_pos.ne'
        rw [show -α - 1 = -(σ₀ + (2 * r : ℝ)) by dsimp [α]; ring]
        field_simp
      have hcont : ContinuousOn (fun u : ℝ ↦ (((1 + m : ℕ) : ℝ) + a + u) ^ (-(σ₀ + (2 * r : ℝ))))
          (uIcc (0 : ℝ) 1) := by
        refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
        rw [uIcc_of_le zero_le_one] at hu
        simp only [Pi.add_apply, id_eq]
        have : (1 : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + m)
        linarith [hu.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have hcast : ((1 + m : ℕ) : ℝ) + a + 1 = ((1 + m + 1 : ℕ) : ℝ) + a := by push_cast; ring
      rw [hcast, add_zero]; ring
    rw [intervalIntegral.integral_const_mul, heval] at h2
    exact h2.trans_eq (by ring)
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

private lemma differentiableOn_hurwitzEMMain {r : ℕ} {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (hurwitzEMMain r a) ({(1 : ℂ)}ᶜ : Set ℂ) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ha1 : ((1 + a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1 + a by linarith).ne'
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (a : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl ha0)
  have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ ((1 + a : ℝ) : ℂ) ^ (1 - s) / (s - 1)) {(1 : ℂ)}ᶜ :=
    ((differentiable_const (1 : ℂ) |>.sub differentiable_id).const_cpow
      (Or.inl ha1)).differentiableOn.div (differentiable_id.sub_const 1).differentiableOn
      fun s hs ↦ sub_ne_zero.mpr hs
  have h3 : Differentiable ℂ (fun s : ℂ ↦ (1 / 2 : ℂ) * ((1 + a : ℝ) : ℂ) ^ (-s)) :=
    (differentiable_id.neg.const_cpow (Or.inl ha1)).const_mul _
  have h4 : Differentiable ℂ (fun s : ℂ ↦ ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        Complex.ascPochhammer s (2 * k - 1) * ((1 + a : ℝ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))) := by
    refine Differentiable.fun_sum fun k _ ↦ ?_
    exact ((differentiable_ascPochhammer (2 * k - 1)).const_mul _).mul
      ((differentiable_id.add_const _).neg.const_cpow (Or.inl ha1))
  exact (((h1.differentiableOn.add h2).add h3.differentiableOn).add h4.differentiableOn).congr
    fun s _ ↦ hurwitzEMMain_def r a s

private lemma isPreconnected_halfPlane_diff_one (c : ℝ) (hc : c < 1) :
    IsPreconnected ({s : ℂ | c < s.re} \ {1}) := by
  let A : Set ℂ := {s : ℂ | c < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | 1 < s.re}
  let C : Set ℂ := {s : ℂ | c < s.re ∧ s.im < 0}
  let D : Set ℂ := {s : ℂ | c < s.re ∧ s.re < 1}
  have hA : IsPreconnected A := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    simp only [A, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hB : IsPreconnected B := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    simp only [B, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · nlinarith
  have hC : IsPreconnected C := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    simp only [C, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hD : IsPreconnected D := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    simp only [D, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | _
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hAB : IsPreconnected (A ∪ B) :=
    hA.union ((2 : ℂ) + I) (by simp [A]; linarith) (by simp [B]) hB
  have hABC : IsPreconnected ((A ∪ B) ∪ C) :=
    hAB.union ((2 : ℂ) - I) (Or.inr (by simp [B])) (by simp [C]; linarith) hC
  have hABCD : IsPreconnected (((A ∪ B) ∪ C) ∪ D) :=
    hABC.union (((c + 1) / 2 : ℝ) + I) (Or.inl (Or.inl (by simp [A]; linarith)))
      (by simp [D]; constructor <;> linarith) hD
  have heq : (((A ∪ B) ∪ C) ∪ D) = {s : ℂ | c < s.re} \ {1} := by
    ext s
    simp only [A, B, C, D, mem_union, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (((⟨hr, hi⟩ | hr) | ⟨hr, hi⟩) | ⟨hr, hlt⟩)
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨by linarith, fun h ↦ by rw [h, one_re] at hr; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_re] at hlt; linarith⟩
    · rintro ⟨hr, hne⟩
      rcases lt_trichotomy s.im 0 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hr, hi⟩)
      · rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
        · exact Or.inr ⟨hr, hlt⟩
        · exact absurd (Complex.ext (by simp [heq1]) (by simp [hi])) hne
        · exact Or.inl (Or.inl (Or.inr hgt))
      · exact Or.inl (Or.inl (Or.inl ⟨hr, hi⟩))
  rwa [← heq]

/-- Arbitrary-order Euler–Maclaurin representation of `hurwitzZeta (a : UnitAddCircle) s` for
`a ∈ (0, 1]`, `r ≥ 1`, `1 - 2r < s.re`, and `s ≠ 1`. -/
theorem hurwitzZeta_eq_em {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 - (2 * r : ℝ) < s.re) (hs1 : s ≠ 1) :
    hurwitzZeta (a : UnitAddCircle) s =
      hurwitzEMMain r a s -
        (Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s := by
  let U : Set ℂ := {s : ℂ | 1 - (2 * r : ℝ) < s.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hc_lt : 1 - (2 * r : ℝ) < 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hU_pre : IsPreconnected U := isPreconnected_halfPlane_diff_one _ hc_lt
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ hurwitzZeta (a : UnitAddCircle) z) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_hurwitzZeta _ hz.2).differentiableWithinAt) hU_open
  let g : ℂ → ℂ := fun z ↦
    hurwitzEMMain r a z -
      (Complex.ascPochhammer z (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a z
  have hsub_compl : U ⊆ ({(1 : ℂ)}ᶜ : Set ℂ) := fun _ hz ↦ hz.2
  have hg_diff : DifferentiableOn ℂ g U :=
    ((differentiableOn_hurwitzEMMain ha.1).mono hsub_compl).sub
      (((differentiable_ascPochhammer (2 * r)).div_const _).differentiableOn.mul
        ((differentiableOn_tsum_hurwitzEMCell_even hr ha.1.le).mono sdiff_subset))
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : (fun z : ℂ ↦ hurwitzZeta (a : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hurwitzZeta_eq_em_of_one_lt_re hr ha hz
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hg_an hU_pre h2U hev ⟨hs, hs1⟩

/-- Explicit order-`2 r` Euler–Maclaurin remainder bound for `hurwitzZeta (a : UnitAddCircle) s`
valid uniformly for `a ∈ (0, 1]`, `r ≥ 1`, `1 - 2 r < s.re`, and `s ≠ 1`. -/
theorem norm_hurwitzZeta_sub_hurwitzEMMain_le {r : ℕ} (hr : 1 ≤ r) {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) {s : ℂ} (hs : 1 - (2 * r : ℝ) < s.re) (hs1 : s ≠ 1) :
    ‖hurwitzZeta (a : UnitAddCircle) s - hurwitzEMMain r a s‖ ≤
      |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) * ‖Complex.ascPochhammer s (2 * r)‖ /
        ((s.re + (2 * r : ℝ) - 1) * (1 + a) ^ (s.re + (2 * r : ℝ) - 1)) := by
  have heq := hurwitzZeta_eq_em hr ha hs hs1
  have hsub : hurwitzZeta (a : UnitAddCircle) s - hurwitzEMMain r a s =
      -(Complex.ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, hurwitzEMCell (2 * r) (1 + m) a s := by
    linear_combination heq
  rw [hsub, norm_mul, norm_neg, norm_div, Complex.norm_natCast]
  have hrem := norm_tsum_hurwitzEMCell_even_le hr ha.1.le hs
  have h1 := mul_le_mul_of_nonneg_left hrem
    (div_nonneg (norm_nonneg (Complex.ascPochhammer s (2 * r)))
      (Nat.cast_nonneg ((2 * r).factorial)))
  exact h1.trans_eq (by ring)

/-- Special value of the Hurwitz zeta function at $s = 0$ for all $a \in (0, 1]$:
$\zeta(0, a) = 1 / 2 - a$. -/
theorem hurwitzZeta_zero_eq_half_sub {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    hurwitzZeta (a : UnitAddCircle) 0 = (1 / 2 : ℂ) - (a : ℂ) := by
  have h := hurwitzZeta_eq_em (r := 1) le_rfl ha (s := 0) (by norm_num) zero_ne_one
  have hpoch : Complex.ascPochhammer (0 : ℂ) 2 = 0 := by
    rw [Complex.ascPochhammer_succ, Complex.ascPochhammer_succ, Complex.ascPochhammer_zero]
    simp
  have hb2 : (bernoulli 2 : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  rw [h, hpoch, zero_div, zero_mul, sub_zero, hurwitzEMMain]
  simp only [Finset.Icc_self, Finset.sum_singleton, neg_zero, cpow_zero, sub_zero, cpow_one,
    mul_one, Complex.ascPochhammer_succ, Complex.ascPochhammer_zero, one_mul,
    Nat.factorial_two, hb2]
  simp only [zero_add, Nat.cast_zero, mul_zero, zero_mul]
  push_cast
  ring

end HurwitzZeta

