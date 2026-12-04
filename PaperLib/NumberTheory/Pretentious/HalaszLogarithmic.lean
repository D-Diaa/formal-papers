module

public import PaperLib.NumberTheory.Pretentious.HalaszTheorem

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic Halász Inequality and Pretentious Scale Monotonicity

Proves the logarithmic Halász inequality (`[GSPret, Lem. 4.3]`) for $1$-bounded completely
multiplicative functions $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$ by partial summation of
the Halász–Montgomery–Tenenbaum inequality (`PaperLib.NumberTheory.Pretentious.HalaszTheorem`),
together with Granville–Soundararajan scale monotonicity for
$(\log x)\exp(-\tfrac{1}{2}\mathbb{D}^2(f, g; x))$:

1. `Pretentious.exists_norm_sum_Icc_div_le_exp_neg_distanceSq_of_isMinOn` (and existential /
   `sInf` variants): for $x \ge 3$ and $T \ge 1$, setting
   $M = \min_{|t| \le T} \mathbb{D}^2(f, n^{it}; x)$,
   $$\left\|\sum_{1 \le n \le x} \frac{f(n)}{n}\right\|
     \le B (\log x) \left(e^{-M/2} + \frac{1}{T} + \frac{(\log\log x)^2}{\log x}\right).$$
2. `Pretentious.monotone_two_mul_mertensSecondSum_sub_distanceSq` and
   `Pretentious.exists_log_mul_exp_neg_half_distanceSq_mono`: monotonicity of
   $2 M_2(x) - \mathbb{D}^2(f, g; x)$ and the scale-comparison bound
   $(\log x)\exp(-\tfrac{1}{2}\mathbb{D}^2(f, g; x)) \le
     C(\log y)\exp(-\tfrac{1}{2}\mathbb{D}^2(f, g; y))$
   for $2 \le x \le y$.

## Main declarations

* `Pretentious.exists_norm_sum_Icc_div_le_exp_neg_distanceSq_of_isMinOn`
* `Pretentious.exists_norm_sum_Icc_div_le_exp_neg_distanceSq`
* `Pretentious.exists_norm_sum_Icc_div_le_exp_neg_distanceSq_sInf`
* `Pretentious.monotone_two_mul_mertensSecondSum_sub_distanceSq`
* `Pretentious.exists_log_mul_exp_neg_half_distanceSq_mono`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Pretentious

/-! ### Helper calculus and harmonic bounds -/

section Helpers

private lemma integral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / u = Real.log b - Real.log a := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt Real.log (1 / u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    exact (Real.hasDerivAt_log (ha.trans_le hu.1).ne').congr_deriv (by rw [one_div])
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / u) (Set.uIcc a b) :=
    continuousOn_const.div continuousOn_id fun u hu ↦ by
      rw [Set.uIcc_of_le hab] at hu; exact (ha.trans_le hu.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma integral_inv_mul_log_Ioc {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / (u * Real.log u) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun r : ℝ ↦ Real.log (Real.log r)) (1 / (u * Real.log u)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := ha.trans_le hu.1
    have hlog_pos : 0 < Real.log u := Real.log_pos hu1
    have h := (Real.hasDerivAt_log hlog_pos.ne').comp u
      (Real.hasDerivAt_log (zero_lt_one.trans hu1).ne')
    exact h.congr_deriv (by field_simp)
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (u * Real.log u)) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_id.mul ?_) fun u hu ↦ ?_
    · exact Real.continuousOn_log.mono fun u hu ↦ by
        rw [Set.uIcc_of_le hab] at hu
        exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans (ha.trans_le hu.1)).ne'
    · rw [Set.uIcc_of_le hab] at hu
      have hu1 : 1 < u := ha.trans_le hu.1
      exact mul_ne_zero (zero_lt_one.trans hu1).ne' (Real.log_pos hu1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma one_add_mul_exp_neg_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + y) * Real.exp (-y) ≤ (1 + x) * Real.exp (-x) := by
  have h1 : 1 + y ≤ (1 + x) * Real.exp (y - x) := by
    calc 1 + y = (1 + x) + (y - x) := by ring
      _ ≤ (1 + x) + (1 + x) * (y - x) := by nlinarith
      _ = (1 + x) * (1 + (y - x)) := by ring
      _ ≤ (1 + x) * Real.exp (y - x) := by
          gcongr; linarith [Real.add_one_le_exp (y - x)]
  calc (1 + y) * Real.exp (-y)
      ≤ ((1 + x) * Real.exp (y - x)) * Real.exp (-y) := by gcongr
    _ = (1 + x) * Real.exp (-x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma one_add_mul_self_mul_exp_neg_le {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) * r * Real.exp (-r) ≤ 20 * Real.exp (-(1 / 2) * r) := by
  have hre : r ≤ 4 * Real.exp (r / 4) := by linarith [Real.add_one_le_exp (r / 4)]
  have h1r : 1 + r ≤ 5 * Real.exp (r / 4) := by linarith [Real.add_one_le_exp (r / 4)]
  have hmul : (1 + r) * r ≤ 20 * Real.exp (r / 2) := by
    calc (1 + r) * r ≤ (5 * Real.exp (r / 4)) * (4 * Real.exp (r / 4)) := by gcongr
      _ = 20 * (Real.exp (r / 4) * Real.exp (r / 4)) := by ring
      _ = 20 * Real.exp (r / 2) := by rw [← Real.exp_add]; ring_nf
  calc (1 + r) * r * Real.exp (-r)
      ≤ (20 * Real.exp (r / 2)) * Real.exp (-r) := by gcongr
    _ = 20 * Real.exp (-(1 / 2) * r) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma log_log_three_ge : (1 / 24 : ℝ) ≤ Real.log (Real.log 3) := by
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hlog3_lt2 : Real.log 3 < 2 := by
    have h2 : (3 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h2
  have h1 : 1 - Real.exp 1 / 3 ≤ Real.log (3 / Real.exp 1) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1))
    rwa [inv_div] at this
  have hlog3_sub : (1 / 12 : ℝ) ≤ Real.log 3 - 1 := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith [show Real.exp 1 / 3 ≤ 2.72 / 3 by linarith]
  have h2 : 1 - (Real.log 3)⁻¹ ≤ Real.log (Real.log 3) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have h3 : (1 / 24 : ℝ) ≤ 1 - (Real.log 3)⁻¹ := by
    rw [show 1 - (Real.log 3)⁻¹ = (Real.log 3 - 1) / Real.log 3 by field_simp,
      le_div_iff₀ (by linarith)]
    linarith
  exact h3.trans h2

private lemma sum_Icc_one_div_le_log_add_one :
    ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1
  | 0, h => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have ih := sum_Icc_one_div_le_log_add_one (m + 1) hm1
    have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm2_pos hm_pos)
      rw [inv_div, Real.log_div hm2_pos.ne' hm_pos.ne'] at h1
      have hsub : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
          (1 : ℝ) / ((m + 2 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    linarith

private lemma norm_sum_Icc_div_le_integral_div_sq {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤
      1 + ∫ u in Set.Ioc (1 : ℝ) x, ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n‖ / u ^ 2 := by
  let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
  have hx_pos : 0 < x := by linarith
  let term : ℕ → ℝ → ℂ := fun n u ↦
    Set.indicator {u : ℝ | (n : ℝ) ≤ u} (fun u ↦ f n / (((u ^ 2 : ℝ) : ℝ) : ℂ)) u
  have hterm_int : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      IntegrableOn (term n) (Set.Ioc (1 : ℝ) x) volume := fun n _ ↦ by
    have hmeas : Measurable (term n) := Measurable.indicator
      (measurable_const.div (Complex.measurable_ofReal.comp (measurable_id.pow_const 2)))
      (measurableSet_le measurable_const measurable_id)
    have hdom : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc (1 : ℝ) x) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hu1 : 1 ≤ u ^ 2 := by nlinarith [hu.1]
    by_cases hnu : (n : ℝ) ≤ u
    · simp only [term]
      rw [Set.indicator_of_mem (show u ∈ {u : ℝ | (n : ℝ) ≤ u} from hnu),
        norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg u)]
      exact (div_le_one (by positivity : 0 < u ^ 2)).mpr ((hf n).trans hu1)
    · simp [term, hnu]
  have hpart_n : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      f n / (n : ℂ) = f n / (x : ℂ) + ∫ u in Set.Ioc (1 : ℝ) x, term n u := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hint : ∫ u in Set.Ioc (1 : ℝ) x,
        Set.indicator {u : ℝ | (n : ℝ) ≤ u} (fun u ↦ (1 : ℝ) / u ^ 2) u =
        1 / (n : ℝ) - 1 / x := by
      have hae : Set.indicator {u : ℝ | (n : ℝ) ≤ u} (fun u ↦ (1 : ℝ) / u ^ 2)
            =ᵐ[volume.restrict (Set.Ioc (1 : ℝ) x)]
          Set.indicator {u : ℝ | (n : ℝ) < u} (fun u ↦ (1 : ℝ) / u ^ 2) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
          (by simp : volume ({(n : ℝ)} : Set ℝ) = 0))] with u hu
        by_cases heq : u = (n : ℝ)
        · exact False.elim (hu heq)
        · simp [Set.indicator, lt_iff_le_and_ne, Ne.symm heq]
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator
        (measurableSet_lt measurable_const measurable_id : MeasurableSet {u : ℝ | (n : ℝ) < u})]
      have hinter : Set.Ioc (1 : ℝ) x ∩ {u : ℝ | (n : ℝ) < u} = Set.Ioc (n : ℝ) x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc]
        exact ⟨fun ⟨⟨_, hux⟩, hnu⟩ ↦ ⟨hnu, hux⟩,
          fun ⟨hnu, hux⟩ ↦ ⟨⟨hn1.trans_lt hnu, hux⟩, hnu⟩⟩
      rw [hinter, ← intervalIntegral.integral_of_le hnx]
      have hpow : ∫ u in (n : ℝ)..x, (1 : ℝ) / u ^ 2 = ∫ u in (n : ℝ)..x, u ^ (-2 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hnx] at hu
        have hu_pos : 0 < u := hn_pos.trans_le hu.1
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_natCast, one_div]
      rw [hpow, integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
        rcases Set.mem_uIcc.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith⟩)]
      norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; ring
    have hterm_eq : ∀ u : ℝ, term n u = f n *
        ((Set.indicator {u : ℝ | (n : ℝ) ≤ u} (fun u ↦ (1 : ℝ) / u ^ 2) u : ℝ) : ℂ) :=
      fun u ↦ by by_cases hnu : (n : ℝ) ≤ u <;> simp [term, hnu, div_eq_mul_inv]
    simp_rw [hterm_eq]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, hint]
    have hnc : (n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp; ring
  have hsum_id : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ) =
      S x / (x : ℂ) + ∫ u in Set.Ioc (1 : ℝ) x, S u / (((u ^ 2 : ℝ) : ℝ) : ℂ) := by
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n / (x : ℂ) + ∫ u in Set.Ioc (1 : ℝ) x, term n u) :=
          Finset.sum_congr rfl hpart_n
      _ = S x / (x : ℂ) + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∫ u in Set.Ioc (1 : ℝ) x, term n u := by
          rw [Finset.sum_add_distrib, Finset.sum_div]
      _ = S x / (x : ℂ) + ∫ u in Set.Ioc (1 : ℝ) x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, term n u := by
          rw [MeasureTheory.integral_finsetSum _ hterm_int]
      _ = S x / (x : ℂ) + ∫ u in Set.Ioc (1 : ℝ) x, S u / (((u ^ 2 : ℝ) : ℝ) : ℂ) := by
          congr 1
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hfl_le : ⌊u⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hu.2
          have hfilter : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, term n u =
              ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ u),
                f n / (((u ^ 2 : ℝ) : ℝ) : ℂ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            by_cases hnu : (n : ℝ) ≤ u <;> simp [term, hnu]
          have hsub_eq : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ u) =
              Finset.Icc 1 ⌊u⌋₊ := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨fun ⟨⟨h1, _⟩, hnu⟩ ↦ ⟨h1, (Nat.le_floor_iff (by linarith [hu.1])).mpr hnu⟩,
              fun ⟨h1, hnu⟩ ↦ ⟨⟨h1, hnu.trans hfl_le⟩,
                (Nat.le_floor_iff (by linarith [hu.1])).mp hnu⟩⟩
          rw [hfilter, hsub_eq, Finset.sum_div]
  have hSx_le : ‖S x / (x : ℂ)‖ ≤ 1 := by
    have h1 : ‖S x‖ ≤ (⌊x⌋₊ : ℝ) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans_eq (by simp)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, div_le_one hx_pos]
    exact h1.trans (Nat.floor_le hx_pos.le)
  have hint_norm : ‖∫ u in Set.Ioc (1 : ℝ) x, S u / (((u ^ 2 : ℝ) : ℝ) : ℂ)‖ ≤
      ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg u)]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖
      = ‖S x / (x : ℂ) + ∫ u in Set.Ioc (1 : ℝ) x, S u / (((u ^ 2 : ℝ) : ℝ) : ℂ)‖ := by
        rw [hsum_id]
    _ ≤ ‖S x / (x : ℂ)‖ + ‖∫ u in Set.Ioc (1 : ℝ) x, S u / (((u ^ 2 : ℝ) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 1 + ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 := add_le_add hSx_le hint_norm

end Helpers

/-! ### Logarithmic Halász inequality and scale monotonicity (`[GSPret, Lem. 4.3]`) -/

section LogarithmicHalasz

/-- **Logarithmic Halász inequality**: there exists an absolute constant $B > 0$ such that for every
$1$-bounded completely multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x \ge 3$,
$T \ge 1$, and minimizer $t_0 \in [-T, T]$ of $t \mapsto \mathbb{D}^2(f, n^{it}; x)$, setting
$M := \mathbb{D}^2(f, n^{it_0}; x)$,
$$\left\|\sum_{1 \le n \le x} \frac{f(n)}{n}\right\|
  \le B (\log x) \left(e^{-M/2} + \frac{1}{T} + \frac{(\log\log x)^2}{\log x}\right).$$ -/
theorem exists_norm_sum_Icc_div_le_exp_neg_distanceSq_of_isMinOn :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x T t₀ : ℝ}, 3 ≤ x → 1 ≤ T →
      t₀ ∈ Set.Icc (-T) T →
      IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀ →
        let M := distanceSq f (archTwist t₀) x
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤
          B * Real.log x *
            (Real.exp (-(1 / 2) * M) + 1 / T +
              (Real.log (Real.log x)) ^ 2 / Real.log x) := by
  obtain ⟨C_H, hCH, hHMT⟩ := exists_halasz_montgomery_tenenbaum
  obtain ⟨C_F, hCF, hfejer⟩ := exists_distanceSq_exp_ge_sub_log_div
  let B_exp : ℝ := 1 + 10 * C_H * Real.exp C_F
  let B_T : ℝ := max 4 (2 * C_H)
  let B_log : ℝ := max 3456 (2304 + C_H)
  refine ⟨max B_exp (max B_T B_log), by positivity, fun {f} hf_cm hf {x T t₀} hx hT ht₀ hmin ↦ ?_⟩
  intro M
  have hx_pos : 0 < x := by linarith
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; rw [distanceSq_def]
    exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₀ p)
  have hlog3_gt1 : 1 < Real.log 3 := by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this
  have hlogx_gt1 : 1 < Real.log x := hlog3_gt1.trans_le (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have hloglog_ge : 1 / 24 ≤ Real.log (Real.log x) :=
    log_log_three_ge.trans (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hx))
  have hloglog_nn : 0 ≤ Real.log (Real.log x) := by linarith
  have hterm_nn : 0 ≤ Real.exp (-(1 / 2) * M) + 1 / T +
      (Real.log (Real.log x)) ^ 2 / Real.log x := by positivity
  have hB_pos : 0 ≤ max B_exp (max B_T B_log) := by positivity
  have htriv_harm : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤ 2 * Real.log x := by
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum fun n hn ↦ by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (hf n) hn_pos.le
      _ ≤ Real.log (⌊x⌋₊ : ℝ) + 1 := sum_Icc_one_div_le_log_add_one ⌊x⌋₊ hfl1
      _ ≤ Real.log x + 1 := by gcongr; exact Nat.floor_le hx_pos.le
      _ ≤ 2 * Real.log x := by linarith
  by_cases hT2 : T < 2
  · have h12 : 1 / 2 < 1 / T := one_div_lt_one_div_of_lt (by positivity) hT2
    have h4 : 2 * Real.log x ≤ B_T * Real.log x * (1 / T) := by
      have hBT : 4 ≤ B_T := le_max_left _ _
      calc 2 * Real.log x = 4 * Real.log x * (1 / 2) := by ring
        _ ≤ B_T * Real.log x * (1 / T) := by gcongr
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖
        ≤ B_T * Real.log x * (1 / T) := htriv_harm.trans h4
      _ ≤ B_T * Real.log x *
            (Real.exp (-(1 / 2) * M) + 1 / T + (Real.log (Real.log x)) ^ 2 / Real.log x) := by
          gcongr; linarith [Real.exp_pos (-(1 / 2) * M),
            div_nonneg (sq_nonneg (Real.log (Real.log x))) hlogx_pos.le]
      _ ≤ max B_exp (max B_T B_log) * Real.log x *
            (Real.exp (-(1 / 2) * M) + 1 / T + (Real.log (Real.log x)) ^ 2 / Real.log x) := by
          gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  push Not at hT2
  by_cases hL3 : Real.log x ≤ 3
  · have h1_le : 1 ≤ 576 * (Real.log (Real.log x)) ^ 2 := by
      have : (1 / 576 : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
      linarith
    have h3456 : 2 * Real.log x ≤ B_log * Real.log x *
        ((Real.log (Real.log x)) ^ 2 / Real.log x) := by
      have hBL : 3456 ≤ B_log := le_max_left _ _
      rw [mul_assoc, mul_div_cancel₀ _ hlogx_pos.ne']
      nlinarith
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖
        ≤ B_log * Real.log x * ((Real.log (Real.log x)) ^ 2 / Real.log x) :=
          htriv_harm.trans h3456
      _ ≤ B_log * Real.log x *
            (Real.exp (-(1 / 2) * M) + 1 / T + (Real.log (Real.log x)) ^ 2 / Real.log x) := by
          gcongr; linarith [Real.exp_pos (-(1 / 2) * M), show (0 : ℝ) ≤ 1 / T by positivity]
      _ ≤ max B_exp (max B_T B_log) * Real.log x *
            (Real.exp (-(1 / 2) * M) + 1 / T + (Real.log (Real.log x)) ^ 2 / Real.log x) := by
          gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
  push Not at hL3
  set L : ℝ := Real.log x
  set U : ℝ := T / 2
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; linarith
  set V_star : ℝ := max 3 (L * Real.exp (-(1 / 2) * M))
  have hV_star_ge3 : 3 ≤ V_star := le_max_left _ _
  have hV_star_gt1 : 1 < V_star := by linarith
  have hV_star_le_L : V_star ≤ L := max_le hL3.le
    (mul_le_of_le_one_right hlogx_pos.le (Real.exp_le_one_iff.mpr (by linarith)))
  have hexpVs_ge1 : 1 ≤ Real.exp V_star := (Real.one_lt_exp_iff.mpr (by linarith)).le
  have hexpVs_ge3 : 3 ≤ Real.exp V_star := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (3 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith
    exact h3.trans (Real.exp_le_exp.mpr hV_star_ge3)
  have hexpVs_le_x : Real.exp V_star ≤ x :=
    (Real.exp_le_exp.mpr hV_star_le_L).trans_eq (Real.exp_log hx_pos)
  let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have hS_int : IntegrableOn (fun u : ℝ ↦ ‖S u‖ / u ^ 2) (Set.Ioc (1 : ℝ) x) volume := by
    refine ((continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦
      pow_ne_zero 2 (zero_lt_one.trans_le
        (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self : IntegrableOn (fun u : ℝ ↦ x / u ^ 2) (Set.Ioc 1 x) volume).mono'
      (hS_meas.norm.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖S u‖ ≤ (⌊u⌋₊ : ℝ) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans_eq (by simp)
    exact div_le_div_of_nonneg_right (h1.trans ((Nat.floor_le (by linarith [hu.1])).trans hu.2))
      (sq_nonneg u)
  have hpart := norm_sum_Icc_div_le_integral_div_sq hf (by linarith : (1 : ℝ) ≤ x)
  change ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤
    1 + ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 at hpart
  have hsplit : ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 =
      (∫ u in Set.Ioc (1 : ℝ) (Real.exp V_star), ‖S u‖ / u ^ 2) +
        ∫ u in Set.Ioc (Real.exp V_star) x, ‖S u‖ / u ^ 2 := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hexpVs_ge1 hexpVs_le_x,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hS_int.mono_set (Set.Ioc_subset_Ioc_right hexpVs_le_x))
        (hS_int.mono_set (Set.Ioc_subset_Ioc_left hexpVs_ge1))]
  have hlow_int : ∫ u in Set.Ioc (1 : ℝ) (Real.exp V_star), ‖S u‖ / u ^ 2 ≤ V_star := by
    have h1u : IntegrableOn (fun u : ℝ ↦ 1 / u) (Set.Ioc (1 : ℝ) (Real.exp V_star)) volume :=
      (continuousOn_const.div continuousOn_id fun u hu ↦
        (zero_lt_one.trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    calc ∫ u in Set.Ioc (1 : ℝ) (Real.exp V_star), ‖S u‖ / u ^ 2
        ≤ ∫ u in Set.Ioc (1 : ℝ) (Real.exp V_star), (1 : ℝ) / u := by
          refine MeasureTheory.setIntegral_mono_on
            (hS_int.mono_set (Set.Ioc_subset_Ioc_right hexpVs_le_x)) h1u measurableSet_Ioc
            fun u hu ↦ ?_
          have hu_pos : 0 < u := zero_lt_one.trans hu.1
          have h1 : ‖S u‖ ≤ (⌊u⌋₊ : ℝ) :=
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans_eq (by simp)
          calc ‖S u‖ / u ^ 2 ≤ u / u ^ 2 :=
                div_le_div_of_nonneg_right (h1.trans (Nat.floor_le hu_pos.le)) (sq_nonneg u)
            _ = 1 / u := by field_simp
      _ = V_star := by
          rw [integral_inv_Ioc zero_lt_one hexpVs_ge1, Real.log_exp, Real.log_one, sub_zero]
  let A_M : ℝ := C_H * (1 + M) * Real.exp C_F * Real.exp (-M) * L
  let A_U : ℝ := C_H / U
  let A_L : ℝ := C_H * Real.log L
  have hpt_hi : ∀ u ∈ Set.Ioc (Real.exp V_star) x,
      ‖S u‖ / u ^ 2 ≤ A_M * (1 / (u * Real.log u)) + A_U * (1 / u) +
        A_L * (1 / (u * Real.log u)) := fun u hu ↦ by
    have hu_ge3 : 3 ≤ u := hexpVs_ge3.trans hu.1.le
    have hu_pos : 0 < u := by linarith
    have hlog_u_ge : V_star ≤ Real.log u := by
      rw [← Real.log_exp V_star]; exact Real.log_le_log (Real.exp_pos _) hu.1.le
    have hlog_u_le : Real.log u ≤ L := Real.log_le_log hu_pos hu.2
    have hlog_u_pos : 0 < Real.log u := by linarith
    obtain ⟨t_u, ht_u, _, hu_bound⟩ := hHMT hf_cm hf hu_ge3 hU_ge1
    set M_u := distanceSq f (archTwist t_u) u
    have hMu_nn : 0 ≤ M_u := by
      dsimp only [M_u]; rw [distanceSq_def]
      exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t_u p)
    have hfe : M - Real.log (L / Real.log u) - C_F ≤ M_u := by
      have h1 := hfejer (fun p _ ↦ hf p) hx (by linarith : 2 ≤ Real.log u) hlog_u_le hT
        (abs_le.mpr (by simpa [U] using ht_u)) fun s hs ↦ hmin hs
      simpa only [Real.exp_log hu_pos] using h1
    set b : ℝ := max 0 (M - Real.log (L / Real.log u) - C_F)
    have hb_nn : 0 ≤ b := le_max_left _ _
    have hb_le_Mu : b ≤ M_u := max_le hMu_nn hfe
    have hb_le_M : b ≤ M := max_le hM_nn <| by
      have : 0 ≤ Real.log (L / Real.log u) :=
        Real.log_nonneg ((one_le_div hlog_u_pos).mpr hlog_u_le)
      linarith
    have hM_term : (1 + M_u) * Real.exp (-M_u) ≤
        (1 + M) * Real.exp C_F * (L / Real.log u) * Real.exp (-M) := by
      have h1 := one_add_mul_exp_neg_antitone hb_nn hb_le_Mu
      have h2 : M - Real.log (L / Real.log u) - C_F ≤ b := le_max_right _ _
      have h3 : Real.exp (-b) ≤ Real.exp C_F * (L / Real.log u) * Real.exp (-M) := by
        calc Real.exp (-b) ≤ Real.exp (-(M - Real.log (L / Real.log u) - C_F)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp C_F * Real.exp (Real.log (L / Real.log u)) * Real.exp (-M) := by
              rw [show -(M - Real.log (L / Real.log u) - C_F) =
                C_F + Real.log (L / Real.log u) + -M by ring, Real.exp_add, Real.exp_add]
          _ = Real.exp C_F * (L / Real.log u) * Real.exp (-M) := by
              rw [Real.exp_log (div_pos hlogx_pos hlog_u_pos)]
      calc (1 + M_u) * Real.exp (-M_u) ≤ (1 + b) * Real.exp (-b) := h1
        _ ≤ (1 + M) * (Real.exp C_F * (L / Real.log u) * Real.exp (-M)) :=
            mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by linarith)
        _ = (1 + M) * Real.exp C_F * (L / Real.log u) * Real.exp (-M) := by ring
    have hlog_log_u : Real.log (Real.log u) ≤ Real.log L :=
      Real.log_le_log hlog_u_pos hlog_u_le
    calc ‖S u‖ / u ^ 2 = (‖S u‖ / u) / u := by ring
      _ ≤ (C_H * ((1 + M_u) * Real.exp (-M_u) + 1 / U +
            Real.log (Real.log u) / Real.log u)) / u :=
          div_le_div_of_nonneg_right hu_bound hu_pos.le
      _ ≤ (C_H * ((1 + M) * Real.exp C_F * (L / Real.log u) * Real.exp (-M) +
            1 / U + Real.log L / Real.log u)) / u := by
          gcongr
      _ = A_M * (1 / (u * Real.log u)) + A_U * (1 / u) + A_L * (1 / (u * Real.log u)) := by
          dsimp only [A_M, A_U, A_L]; ring
  have h1u_int : IntegrableOn (fun u : ℝ ↦ 1 / u) (Set.Ioc (Real.exp V_star) x) volume :=
    (continuousOn_const.div continuousOn_id fun u hu ↦
      (by linarith [hexpVs_ge3, (Set.mem_Icc.mp hu).1] : (0 : ℝ) < u).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have h1ulog_int : IntegrableOn (fun u : ℝ ↦ 1 / (u * Real.log u))
      (Set.Ioc (Real.exp V_star) x) volume :=
    (continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun u hu ↦
      (by linarith [hexpVs_ge3, (Set.mem_Icc.mp hu).1] : (0 : ℝ) < u).ne')) fun u hu ↦ by
      have hu3 : 3 ≤ u := hexpVs_ge3.trans (Set.mem_Icc.mp hu).1
      exact mul_ne_zero (show id u ≠ 0 from (by linarith : (0 : ℝ) < u).ne')
        (Real.log_pos (by linarith)).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hhigh_int : ∫ u in Set.Ioc (Real.exp V_star) x, ‖S u‖ / u ^ 2 ≤
      10 * C_H * Real.exp C_F * L * Real.exp (-(1 / 2) * M) +
        2 * C_H * L * (1 / T) + C_H * L * ((Real.log L) ^ 2 / L) := by
    have hmono : ∫ u in Set.Ioc (Real.exp V_star) x, ‖S u‖ / u ^ 2 ≤
        ∫ u in Set.Ioc (Real.exp V_star) x,
          (A_M * (1 / (u * Real.log u)) + A_U * (1 / u) + A_L * (1 / (u * Real.log u))) :=
      MeasureTheory.setIntegral_mono_on (hS_int.mono_set (Set.Ioc_subset_Ioc_left hexpVs_ge1))
        ((h1ulog_int.const_mul A_M).add (h1u_int.const_mul A_U) |>.add
          (h1ulog_int.const_mul A_L)) measurableSet_Ioc hpt_hi
    have hadd1 := MeasureTheory.integral_add
      ((h1ulog_int.const_mul A_M).add (h1u_int.const_mul A_U)) (h1ulog_int.const_mul A_L)
    have hadd2 := MeasureTheory.integral_add (h1ulog_int.const_mul A_M) (h1u_int.const_mul A_U)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_inv_mul_log_Ioc (by linarith : 1 < Real.exp V_star) hexpVs_le_x,
      integral_inv_Ioc (by linarith) hexpVs_le_x, Real.log_exp] at hmono
    have hlog_LV : Real.log L - Real.log V_star ≤ (1 / 2) * M := by
      have h1 : L * Real.exp (-(1 / 2) * M) ≤ V_star := le_max_right _ _
      have h2 : L / V_star ≤ Real.exp ((1 / 2) * M) := by
        rw [div_le_iff₀ (by linarith)]
        calc L = L * Real.exp (-(1 / 2) * M) * Real.exp ((1 / 2) * M) := by
              rw [mul_assoc, ← Real.exp_add,
                show -(1 / 2 : ℝ) * M + 1 / 2 * M = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ V_star * Real.exp ((1 / 2) * M) := by gcongr
          _ = Real.exp ((1 / 2) * M) * V_star := mul_comm _ _
      rw [← Real.log_div hlogx_pos.ne' (by linarith)]
      simpa [Real.log_exp] using Real.log_le_log (div_pos hlogx_pos (by linarith)) h2
    have hlog_LV2 : Real.log L - Real.log V_star ≤ Real.log L := by
      linarith [Real.log_nonneg (by linarith : 1 ≤ V_star)]
    have hAM_le : A_M * (Real.log L - Real.log V_star) ≤
        10 * C_H * Real.exp C_F * L * Real.exp (-(1 / 2) * M) := by
      have hAM_nn : 0 ≤ A_M := by dsimp only [A_M]; positivity
      calc A_M * (Real.log L - Real.log V_star) ≤ A_M * ((1 / 2) * M) := by gcongr
        _ = (1 / 2) * C_H * Real.exp C_F * L * ((1 + M) * M * Real.exp (-M)) := by
            dsimp only [A_M]; ring
        _ ≤ (1 / 2) * C_H * Real.exp C_F * L * (20 * Real.exp (-(1 / 2) * M)) :=
            mul_le_mul_of_nonneg_left (one_add_mul_self_mul_exp_neg_le hM_nn) (by positivity)
        _ = 10 * C_H * Real.exp C_F * L * Real.exp (-(1 / 2) * M) := by ring
    have hAU_le : A_U * (L - V_star) ≤ 2 * C_H * L * (1 / T) := by
      have hAU_nn : 0 ≤ A_U := by dsimp only [A_U]; positivity
      calc A_U * (L - V_star) ≤ A_U * L := by gcongr; linarith
        _ = 2 * C_H * L * (1 / T) := by dsimp only [A_U, U]; ring
    have hAL_le : A_L * (Real.log L - Real.log V_star) ≤ C_H * L * ((Real.log L) ^ 2 / L) := by
      have hAL_nn : 0 ≤ A_L := by dsimp only [A_L]; positivity
      calc A_L * (Real.log L - Real.log V_star) ≤ A_L * Real.log L := by gcongr
        _ = C_H * (Real.log L) ^ 2 := by dsimp only [A_L]; ring
        _ = C_H * L * ((Real.log L) ^ 2 / L) := by field_simp
    linarith
  have h1_le : 1 ≤ 576 * L * ((Real.log L) ^ 2 / L) := by
    rw [mul_assoc, mul_div_cancel₀ _ hlogx_pos.ne']
    have : (1 / 576 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith
    linarith
  have hVs_le : V_star ≤ L * Real.exp (-(1 / 2) * M) +
      1728 * L * ((Real.log L) ^ 2 / L) := by
    have h3 : 3 ≤ 1728 * L * ((Real.log L) ^ 2 / L) := by linarith
    exact max_le (by linarith [mul_nonneg hlogx_pos.le (Real.exp_pos (-(1 / 2) * M)).le])
      (by linarith)
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖
      ≤ 1 + ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 := hpart
    _ ≤ 576 * L * ((Real.log L) ^ 2 / L) +
          ((∫ u in Set.Ioc (1 : ℝ) (Real.exp V_star), ‖S u‖ / u ^ 2) +
            ∫ u in Set.Ioc (Real.exp V_star) x, ‖S u‖ / u ^ 2) := by
        rw [hsplit]; gcongr
    _ ≤ 576 * L * ((Real.log L) ^ 2 / L) +
          (V_star + (10 * C_H * Real.exp C_F * L * Real.exp (-(1 / 2) * M) +
            2 * C_H * L * (1 / T) + C_H * L * ((Real.log L) ^ 2 / L))) := by gcongr
    _ ≤ 576 * L * ((Real.log L) ^ 2 / L) +
          ((L * Real.exp (-(1 / 2) * M) + 1728 * L * ((Real.log L) ^ 2 / L)) +
          (10 * C_H * Real.exp C_F * L * Real.exp (-(1 / 2) * M) +
            2 * C_H * L * (1 / T) + C_H * L * ((Real.log L) ^ 2 / L))) := by gcongr
    _ = B_exp * (L * Real.exp (-(1 / 2) * M)) + (2 * C_H) * (L * (1 / T)) +
          (2304 + C_H) * (L * ((Real.log L) ^ 2 / L)) := by
        dsimp only [B_exp]; ring
    _ ≤ max B_exp (max B_T B_log) * (L * Real.exp (-(1 / 2) * M)) +
          max B_exp (max B_T B_log) * (L * (1 / T)) +
          max B_exp (max B_T B_log) * (L * ((Real.log L) ^ 2 / L)) := by
        gcongr
        · exact le_max_left _ _
        · exact (le_max_right _ _ : 2 * C_H ≤ B_T).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact (le_max_right _ _ : 2304 + C_H ≤ B_log).trans
            ((le_max_right _ _).trans (le_max_right _ _))
    _ = max B_exp (max B_T B_log) * L *
          (Real.exp (-(1 / 2) * M) + 1 / T + (Real.log L) ^ 2 / L) := by ring

/-- **Logarithmic Halász inequality** (existential minimizer): for every $1$-bounded completely
multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x \ge 3$, and $T \ge 1$, there exists
$t_0 \in [-T, T]$ minimizing $t \mapsto \mathbb{D}^2(f, n^{it}; x)$ on $[-T, T]$ and satisfying
the logarithmic Halász bound. -/
theorem exists_norm_sum_Icc_div_le_exp_neg_distanceSq :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x T : ℝ}, 3 ≤ x → 1 ≤ T →
        ∃ t₀ ∈ Set.Icc (-T) T,
          IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀ ∧
          let M := distanceSq f (archTwist t₀) x
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤
            B * Real.log x *
              (Real.exp (-(1 / 2) * M) + 1 / T +
                (Real.log (Real.log x)) ^ 2 / Real.log x) := by
  obtain ⟨B, hB, hlog⟩ := exists_norm_sum_Icc_div_le_exp_neg_distanceSq_of_isMinOn
  refine ⟨B, hB, fun {f} hf_cm hf {x T} hx hT ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmin⟩ := exists_isMinOn_distanceSq_archTwist f x (by linarith : 0 ≤ T)
  exact ⟨t₀, ht₀, hmin, hlog hf_cm hf hx hT ht₀ hmin⟩

/-- **Logarithmic Halász inequality** (`sInf` form): for every $1$-bounded completely
multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x \ge 3$, and $T \ge 1$, setting
$M := \inf_{|t| \le T} \mathbb{D}^2(f, n^{it}; x)$,
$$\left\|\sum_{1 \le n \le x} \frac{f(n)}{n}\right\|
  \le B (\log x) \left(e^{-M/2} + \frac{1}{T} + \frac{(\log\log x)^2}{\log x}\right).$$ -/
theorem exists_norm_sum_Icc_div_le_exp_neg_distanceSq_sInf :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x T : ℝ}, 3 ≤ x → 1 ≤ T →
        let M := sInf ((fun t : ℝ ↦ distanceSq f (archTwist t) x) '' Set.Icc (-T) T)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤
          B * Real.log x *
            (Real.exp (-(1 / 2) * M) + 1 / T +
              (Real.log (Real.log x)) ^ 2 / Real.log x) := by
  obtain ⟨B, hB, hlog⟩ := exists_norm_sum_Icc_div_le_exp_neg_distanceSq
  refine ⟨B, hB, fun {f} hf_cm hf {x T} hx hT ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmin, hbound⟩ := hlog hf_cm hf hx hT
  have hM_eq := sInf_distanceSq_archTwist_eq_of_isMinOn ht₀ hmin
  intro M
  dsimp only [M]
  rwa [hM_eq]

/-- For any $f, g : \mathbb{N} \to \mathbb{C}$ that are $1$-bounded on primes,
$x \mapsto 2 M_2(x) - \mathbb{D}^2(f, g; x)$ is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_two_mul_mertensSecondSum_sub_distanceSq {f g : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) :
    Monotone (fun x : ℝ ↦ 2 * EulerProduct.mertensSecondSum x - distanceSq f g x) := by
  intro x y hxy
  have hsub : primesInRange 0 x ⊆ primesInRange 0 y :=
    primesInRange_subset_primesInRange le_rfl hxy
  have heq : ∀ z : ℝ, 2 * EulerProduct.mertensSecondSum z - distanceSq f g z =
      ∑ p ∈ primesInRange 0 z, (1 + (f p * starRingEnd ℂ (g p)).re) / (p : ℝ) := by
    intro z
    by_cases hz : 0 ≤ z
    · rw [EulerProduct.mertensSecondSum_eq, distanceSq_def, distanceSqOn_def,
        primesInRange_zero_eq_filter_Icc hz, ← Nat.primesLE_eq_filter_Icc_one,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    · have hp_empty : primesInRange 0 z = ∅ := by
        ext p; simp only [mem_primesInRange, Finset.notMem_empty, iff_false]
        rintro ⟨_, h0, hle⟩; linarith
      rw [EulerProduct.mertensSecondSum_of_lt_two (by linarith), distanceSq_def,
        distanceSqOn_def, hp_empty, Finset.sum_empty]; norm_num
  dsimp only
  rw [heq x, heq y]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
  have hpr := (mem_primesInRange.mp hp).1
  have hre : -1 ≤ (f p * starRingEnd ℂ (g p)).re := by
    have hnorm : ‖f p * starRingEnd ℂ (g p)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (hf p hpr) (hg p hpr) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)
  exact div_nonneg (by linarith) (Nat.cast_nonneg p)

/-- **Scale monotonicity for the logarithmic Halász bound**: there exists an absolute constant
$C > 0$ such that for all $f, g : \mathbb{N} \to \mathbb{C}$ that are $1$-bounded on primes and
$2 \le x \le y$,
$$(\log x) \exp\!\left(-\tfrac{1}{2}\mathbb{D}^2(f, g; x)\right)
  \le C (\log y) \exp\!\left(-\tfrac{1}{2}\mathbb{D}^2(f, g; y)\right).$$ -/
theorem exists_log_mul_exp_neg_half_distanceSq_mono :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : ℕ → ℂ},
      (∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) →
      ∀ {x y : ℝ}, 2 ≤ x → x ≤ y →
        Real.log x * Real.exp (-(1 / 2) * distanceSq f g x) ≤
          C * Real.log y * Real.exp (-(1 / 2) * distanceSq f g y) := by
  refine ⟨Real.exp 60, Real.exp_pos 60, fun {f g} hf hg {x y} hx hxy ↦ ?_⟩
  have hy : 2 ≤ y := hx.trans hxy
  have hmono := monotone_two_mul_mertensSecondSum_sub_distanceSq hf hg hxy
  have hm_y := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hy)).2
  have hm_x := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx)).1
  have hlog2_ge : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx_pos : 0 < Real.log x := (Real.log_pos one_lt_two).trans_le (Real.log_le_log two_pos hx)
  have hlogy_pos : 0 < Real.log y := hlogx_pos.trans_le (Real.log_le_log (by linarith) hxy)
  have h15x : 15 / Real.log x ≤ 30 := by
    have : 1 / 2 < Real.log x := hlog2_ge.trans_le (Real.log_le_log two_pos hx)
    rw [div_le_iff₀ hlogx_pos]; linarith
  have h15y : 15 / Real.log y ≤ 30 := by
    have : 1 / 2 < Real.log y := hlog2_ge.trans_le (Real.log_le_log two_pos hy)
    rw [div_le_iff₀ hlogy_pos]; linarith
  have hdiff : distanceSq f g y - distanceSq f g x ≤
      2 * (Real.log (Real.log y) - Real.log (Real.log x)) + 120 := by linarith
  have hhalf : -(1 / 2) * distanceSq f g x ≤
      60 + Real.log (Real.log y) - Real.log (Real.log x) - (1 / 2) * distanceSq f g y := by
    linarith
  have hexp : Real.exp (-(1 / 2) * distanceSq f g x) ≤
      Real.exp 60 * (Real.log y / Real.log x) * Real.exp (-(1 / 2) * distanceSq f g y) := by
    calc Real.exp (-(1 / 2) * distanceSq f g x)
        ≤ Real.exp (60 + Real.log (Real.log y) - Real.log (Real.log x) -
            (1 / 2) * distanceSq f g y) := Real.exp_le_exp.mpr hhalf
      _ = Real.exp 60 * Real.exp (Real.log (Real.log y) - Real.log (Real.log x)) *
            Real.exp (-(1 / 2) * distanceSq f g y) := by
          rw [show 60 + Real.log (Real.log y) - Real.log (Real.log x) -
              (1 / 2) * distanceSq f g y =
              60 + (Real.log (Real.log y) - Real.log (Real.log x)) +
              (-(1 / 2) * distanceSq f g y) by ring, Real.exp_add, Real.exp_add]
      _ = Real.exp 60 * (Real.log y / Real.log x) * Real.exp (-(1 / 2) * distanceSq f g y) := by
          rw [Real.exp_sub, Real.exp_log hlogy_pos, Real.exp_log hlogx_pos]
  calc Real.log x * Real.exp (-(1 / 2) * distanceSq f g x)
      ≤ Real.log x * (Real.exp 60 * (Real.log y / Real.log x) *
          Real.exp (-(1 / 2) * distanceSq f g y)) := by gcongr
    _ = Real.exp 60 * Real.log y * Real.exp (-(1 / 2) * distanceSq f g y) := by
        field_simp

end LogarithmicHalasz

end Pretentious
