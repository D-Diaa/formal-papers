module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Landen Iteration, Gauss AGM Duality, and the Sharp Hersch–Pfluger Bound

This module develops the elementary real-analytic backbone of the Hersch–Pfluger–Vuorinen
hyperbolic Schwarz–Pick distortion theorem without appealing to special-function libraries:

1. **Landen maps**: `landenDown t = (t / (1 + √(1 - t²)))²` and `landenUp r = 2 √r / (1 + r)` on
   `(0, 1)`, linked by the exact complementary-modulus identity
   `√(1 - (landenUp^[n] r)²) = landenDown^[n] (√(1 - r²))`.
2. **Grötzsch modulus via Landen iteration**:
   `grotzschMod t = ⨅ n, log (4 / landenDown^[n] t) / 2 ^ n`, satisfying the doubling identity
   `grotzschMod (landenDown t) = 2 * grotzschMod t`, positivity `log (1 / t) ≤ grotzschMod t`,
   and monotonicity of `t ↦ grotzschMod t / log (4 / t)` on `(0, 1)`.
3. **Gauss AGM invariance and duality**: via the elementary integral
   `agmIntegral a b = ∫ u in Ioi 0, 1 / √((u² + a²)(u² + b²))` and the algebraic substitution
   `v = (u - a b / u) / 2`, we prove `agmIntegral ((a + b) / 2) √(a b) = agmIntegral a b`,
   identify `grotzschMod t = (π / 2) * agmIntegral 1 t / agmIntegral 1 √(1 - t²)`, and deduce
   the Grötzsch duality law `grotzschMod t * grotzschMod √(1 - t²) = π² / 4`.
4. **Wang–Anderson–Vamanamurthy sharp estimate**: whenever `1 ≤ K` and
   `grotzschMod √(1 - r'²) ≤ K * grotzschMod √(1 - r²)` for `r, r' ∈ (0, 1)`,
   `tanh (artanh r' / 2) ≤ 2 ^ (1 - 1 / K) * tanh (artanh r / 2) ^ (1 / K)`.

## References

- J. Hersch and A. Pfluger, *C. R. Acad. Sci. Paris* **234** (1952), 43–45.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II §2 & §6, `doi:10.1007/978-3-642-65513-5`.
- G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Conformal Invariants, Inequalities, and
  Quasiconformal Maps*, Wiley, 1997, Ch. 5 & Ch. 10, `ISBN 978-0-471-59106-1`.
- P. Hariri, R. Klén, and M. Vuorinen, *Conformally Invariant Metrics and Quasiconformal
  Mappings*, Springer, 2020, Ch. 7 & Ch. 16, `doi:10.1007/978-3-030-32068-3`.
-/

public section

namespace PaperLib.Complex.DiskSchwarzPick

open Filter MeasureTheory Set Topology

/-! ### 1. Downward and Upward Landen Maps -/

/-- Downward Landen transformation `t ↦ (t / (1 + √(1 - t²)))²` on `(0, 1)`. -/
noncomputable def landenDown (t : ℝ) : ℝ :=
  (t / (1 + Real.sqrt (1 - t ^ 2))) ^ 2

/-- Upward Landen transformation `r ↦ 2 √r / (1 + r)` on `(0, 1)`. -/
noncomputable def landenUp (r : ℝ) : ℝ :=
  2 * Real.sqrt r / (1 + r)

/-- Unfolding lemma for `landenUp`. -/
theorem landenUp_def (r : ℝ) : landenUp r = 2 * Real.sqrt r / (1 + r) := by
  unfold landenUp; rfl

/-- Boundary value `landenDown 0 = 0`. -/
@[simp] theorem landenDown_zero : landenDown 0 = 0 := by
  unfold landenDown; norm_num

/-- Boundary value `landenUp 0 = 0`. -/
@[simp] theorem landenUp_zero : landenUp 0 = 0 := by
  unfold landenUp; norm_num

/-- Boundary value `landenUp 1 = 1`. -/
@[simp] theorem landenUp_one : landenUp 1 = 1 := by
  unfold landenUp; norm_num

/-- Grötzsch ring modulus `μ(t)` defined via the monotone downward Landen limit
`⨅ n, log (4 / landenDown^[n] t) / 2 ^ n`. -/
noncomputable def grotzschMod (t : ℝ) : ℝ :=
  ⨅ n : ℕ, Real.log (4 / landenDown^[n] t) / (2 : ℝ) ^ n

lemma landenDown_eq_sub_div_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    landenDown t = (1 - Real.sqrt (1 - t ^ 2)) / (1 + Real.sqrt (1 - t ^ 2)) := by
  have hsq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hpos : 0 < 1 + Real.sqrt (1 - t ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  unfold landenDown
  field_simp [hpos.ne']
  nlinarith [hsq]

lemma landenDown_pos {t : ℝ} (ht0 : 0 < t) : 0 < landenDown t := by
  unfold landenDown
  have hpos : 0 < 1 + Real.sqrt (1 - t ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  positivity

lemma landenDown_le_sq {t : ℝ} (ht0 : 0 ≤ t) : landenDown t ≤ t ^ 2 := by
  unfold landenDown
  have h1 : 1 ≤ 1 + Real.sqrt (1 - t ^ 2) := by linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have hdiv : t / (1 + Real.sqrt (1 - t ^ 2)) ≤ t := div_le_self ht0 h1
  have hnn : 0 ≤ t / (1 + Real.sqrt (1 - t ^ 2)) := div_nonneg ht0 (by linarith)
  exact pow_le_pow_left₀ hnn hdiv 2

lemma landenDown_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : landenDown t < 1 := by
  have hsq : t ^ 2 < 1 := by nlinarith
  exact (landenDown_le_sq ht0.le).trans_lt hsq

lemma landenDown_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : landenDown t ∈ Ioo (0 : ℝ) 1 :=
  ⟨landenDown_pos ht.1, landenDown_lt_one ht.1 ht.2⟩

lemma landenDown_iter_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    landenDown^[n] t ∈ Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact landenDown_mem_Ioo ih

lemma landenDown_iter_le_pow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    landenDown^[n] t ≤ t ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hnn : 0 ≤ landenDown^[n] t := (landenDown_iter_mem_Ioo ht n).1.le
    calc landenDown (landenDown^[n] t)
        ≤ (landenDown^[n] t) ^ 2 := landenDown_le_sq hnn
      _ ≤ (t ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ hnn ih 2
      _ = t ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

lemma monoOn_landenDown : MonotoneOn landenDown (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold landenDown
  have h1x : 0 < 1 + Real.sqrt (1 - x ^ 2) := by linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  have h1y : 0 < 1 + Real.sqrt (1 - y ^ 2) := by linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  have hsq : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hy.1]
  have hrt : 1 + Real.sqrt (1 - y ^ 2) ≤ 1 + Real.sqrt (1 - x ^ 2) := by
    linarith [Real.sqrt_le_sqrt hsq]
  have hdiv : x / (1 + Real.sqrt (1 - x ^ 2)) ≤ y / (1 + Real.sqrt (1 - y ^ 2)) :=
    div_le_div₀ hy.1.le hxy h1y hrt
  exact pow_le_pow_left₀ (div_nonneg hx.1.le h1x.le) hdiv 2

lemma monoOn_landenDown_iter (n : ℕ) : MonotoneOn (landenDown^[n]) (Ioo (0 : ℝ) 1) := by
  induction n with
  | zero => intro x _ y _ h; exact h
  | succ n ih =>
    intro x hx y hy hxy
    simp only [Function.iterate_succ_apply']
    exact monoOn_landenDown (landenDown_iter_mem_Ioo hx n) (landenDown_iter_mem_Ioo hy n)
      (ih hx hy hxy)

lemma landenUp_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : landenUp r ∈ Ioo (0 : ℝ) 1 := by
  unfold landenUp
  have hpos : 0 < 1 + r := by linarith [hr.1]
  have hrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hpos]
  have hrt_lt : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hr.2
  have hsq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.1.le
  nlinarith [sq_nonneg (1 - Real.sqrt r)]

lemma landenUp_iter_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    landenUp^[n] r ∈ Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact landenUp_mem_Ioo ih

lemma sqrt_one_sub_sq_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2]), ?_⟩
  rw [Real.sqrt_lt' one_pos]
  nlinarith [hr.1]

lemma sqrt_one_sub_sq_landenUp {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - (landenUp r) ^ 2) = landenDown (Real.sqrt (1 - r ^ 2)) := by
  have h1r : 0 < 1 + r := by linarith [hr.1]
  have h1sub : 0 ≤ 1 - r := by linarith [hr.2]
  have hsq_r : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.1.le
  have hlhs : 1 - (landenUp r) ^ 2 = ((1 - r) / (1 + r)) ^ 2 := by
    unfold landenUp
    field_simp [h1r.ne']
    nlinarith [hsq_r]
  rw [hlhs, Real.sqrt_sq (div_nonneg h1sub h1r.le)]
  have ht : Real.sqrt (1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hr
  rw [landenDown_eq_sub_div_add ht.1.le ht.2.le]
  have hsq_t : 1 - (Real.sqrt (1 - r ^ 2)) ^ 2 = r ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [hr.1, hr.2])]; ring
  rw [hsq_t, Real.sqrt_sq hr.1.le]

lemma sqrt_one_sub_sq_landenUp_iter {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    Real.sqrt (1 - (landenUp^[n] r) ^ 2) = landenDown^[n] (Real.sqrt (1 - r ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sqrt_one_sub_sq_landenUp (landenUp_iter_mem_Ioo hr n), ih]

lemma tendsto_landenDown_iter_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ landenDown^[n] t) atTop (𝓝 0) := by
  have hmono : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id
  have hpow : Tendsto (fun n : ℕ ↦ t ^ (2 ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).comp hmono
  exact squeeze_zero (fun n ↦ (landenDown_iter_mem_Ioo ht n).1.le)
    (fun n ↦ landenDown_iter_le_pow ht n) hpow

lemma tendsto_landenUp_iter_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ landenUp^[n] r) atTop (𝓝 1) := by
  have ht := sqrt_one_sub_sq_mem_Ioo hr
  have h0 : Tendsto (fun n ↦ Real.sqrt (1 - (landenUp^[n] r) ^ 2)) atTop (𝓝 0) := by
    simpa [sqrt_one_sub_sq_landenUp_iter hr] using tendsto_landenDown_iter_zero ht
  have hsq : Tendsto (fun n ↦ 1 - (landenUp^[n] r) ^ 2) atTop (𝓝 0) := by
    have h := (continuous_pow 2).tendsto 0 |>.comp h0
    simp only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0)] at h
    refine h.congr fun n ↦ ?_
    have hn := landenUp_iter_mem_Ioo hr n
    exact Real.sq_sqrt (by nlinarith [hn.1, hn.2])
  have h1 : Tendsto (fun n ↦ (landenUp^[n] r) ^ 2) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsq
    simpa using h
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (landenUp_iter_mem_Ioo hr n).1.le

/-! ### 2. Monotonicity, Doubling, and Ratio Antitonicity of `grotzschMod` -/

private lemma log_four_div_landenDown_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.log (4 / landenDown t) / 2 =
      Real.log (4 / t) + Real.log ((1 + Real.sqrt (1 - t ^ 2)) / 2) := by
  have h1 : 0 < 1 + Real.sqrt (1 - t ^ 2) := by linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have hrat : 4 / landenDown t = (2 * (1 + Real.sqrt (1 - t ^ 2)) / t) ^ 2 := by
    unfold landenDown; field_simp [ht.1.ne', h1.ne']; ring
  rw [hrat, Real.log_pow, Nat.cast_ofNat]
  have h2 : 2 * (1 + Real.sqrt (1 - t ^ 2)) / t =
      (4 / t) * ((1 + Real.sqrt (1 - t ^ 2)) / 2) := by ring
  rw [h2, Real.log_mul (div_pos (by norm_num) ht.1).ne' (div_pos h1 two_pos).ne']
  ring

private lemma antitone_log_four_div_landenDown_iter {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Antitone (fun n : ℕ ↦ Real.log (4 / landenDown^[n] t) / (2 : ℝ) ^ n) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hn := landenDown_iter_mem_Ioo ht n
  rw [Function.iterate_succ_apply', pow_succ, mul_comm ((2 : ℝ) ^ n) 2, ← div_div,
    log_four_div_landenDown_eq hn]
  have hrt_lt : Real.sqrt (1 - (landenDown^[n] t) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith [hn.1]
  have hlog_neg : Real.log ((1 + Real.sqrt (1 - (landenDown^[n] t) ^ 2)) / 2) ≤ 0 :=
    Real.log_nonpos (by linarith [Real.sqrt_nonneg (1 - (landenDown^[n] t) ^ 2)]) (by linarith)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hpow_pos.le

private lemma log_inv_le_log_four_div_landenDown_iter {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    Real.log (1 / t) ≤ Real.log (4 / landenDown^[n] t) / (2 : ℝ) ^ n := by
  have hn := landenDown_iter_mem_Ioo ht n
  have hle : landenDown^[n] t ≤ t ^ (2 ^ n) := landenDown_iter_le_pow ht n
  have h1 : (1 / t) ^ (2 ^ n) ≤ 4 / landenDown^[n] t := by
    rw [one_div_pow, one_div]
    calc (t ^ (2 ^ n))⁻¹ ≤ (landenDown^[n] t)⁻¹ := inv_anti₀ hn.1 hle
      _ = 1 / landenDown^[n] t := (one_div _).symm
      _ ≤ 4 / landenDown^[n] t := div_le_div_of_nonneg_right (by norm_num) hn.1.le
  have hpos : 0 < (1 / t) ^ (2 ^ n) := pow_pos (div_pos one_pos ht.1) _
  have hlog := Real.log_le_log hpos h1
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hlog
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (by linarith)

lemma tendsto_log_four_div_landenDown_iter {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.log (4 / landenDown^[n] t) / (2 : ℝ) ^ n) atTop
      (𝓝 (grotzschMod t)) := by
  have hbdd : BddBelow (range fun n : ℕ ↦ Real.log (4 / landenDown^[n] t) / (2 : ℝ) ^ n) :=
    ⟨Real.log (1 / t), by rintro _ ⟨n, rfl⟩; exact log_inv_le_log_four_div_landenDown_iter ht n⟩
  exact tendsto_atTop_ciInf (antitone_log_four_div_landenDown_iter ht) hbdd

lemma tendsto_log_inv_landenDown_iter {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n) atTop
      (𝓝 (grotzschMod t)) := by
  have hsub : Tendsto (fun n : ℕ ↦ Real.log 4 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds (x := Real.log 4) |>.mul h0
  have h := (tendsto_log_four_div_landenDown_iter ht).sub hsub
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  have hn := landenDown_iter_mem_Ioo ht n
  have h4 : 4 / landenDown^[n] t = 4 * (1 / landenDown^[n] t) := by ring
  rw [h4, Real.log_mul (by norm_num) (div_pos one_pos hn.1).ne']
  ring

lemma log_inv_le_grotzschMod {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 / t) ≤ grotzschMod t :=
  ge_of_tendsto (tendsto_log_four_div_landenDown_iter ht)
    (Eventually.of_forall fun n ↦ log_inv_le_log_four_div_landenDown_iter ht n)

lemma grotzschMod_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < grotzschMod t := by
  have h1 : 1 < 1 / t := (one_lt_div ht.1).mpr ht.2
  exact (Real.log_pos h1).trans_le (log_inv_le_grotzschMod ht)

lemma grotzschMod_landenDown {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    grotzschMod (landenDown t) = 2 * grotzschMod t := by
  have h1 := tendsto_log_four_div_landenDown_iter (landenDown_mem_Ioo ht)
  have h2 := ((tendsto_log_four_div_landenDown_iter ht).comp (tendsto_add_atTop_nat 1)).const_mul 2
  have h2' : Tendsto (fun n : ℕ ↦ Real.log (4 / landenDown^[n] (landenDown t)) / (2 : ℝ) ^ n)
      atTop (𝓝 (2 * grotzschMod t)) := by
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply, pow_succ]
    ring
  exact tendsto_nhds_unique h1 h2'

lemma antitoneOn_grotzschMod_div_log_four_div :
    AntitoneOn (fun t ↦ grotzschMod t / Real.log (4 / t)) (Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (4 / landenDown u) / (2 * Real.log (4 / u))
  have hg_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < g u := fun u hu ↦ by
    have hu1 : 1 < 4 / u := (one_lt_div hu.1).mpr (by linarith [hu.2])
    have hu2 : 1 < 4 / landenDown u :=
      (one_lt_div (landenDown_pos hu.1)).mpr (by linarith [landenDown_lt_one hu.1 hu.2])
    exact div_pos (Real.log_pos hu2) (mul_pos two_pos (Real.log_pos hu1))
  have hg_anti : AntitoneOn g (Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hlu : 0 < Real.log (4 / u) := Real.log_pos ((one_lt_div hu.1).mpr (by linarith [hu.2]))
    have hlv : 0 < Real.log (4 / v) := Real.log_pos ((one_lt_div hv.1).mpr (by linarith [hv.2]))
    have hg_eq : ∀ w ∈ Ioo (0 : ℝ) 1,
        g w = 1 + Real.log ((1 + Real.sqrt (1 - w ^ 2)) / 2) / Real.log (4 / w) := fun w hw ↦ by
      have hlw : 0 < Real.log (4 / w) := Real.log_pos ((one_lt_div hw.1).mpr (by linarith [hw.2]))
      dsimp only [g]
      rw [show Real.log (4 / landenDown w) / (2 * Real.log (4 / w)) =
          (Real.log (4 / landenDown w) / 2) / Real.log (4 / w) by ring,
        log_four_div_landenDown_eq hw, add_div, div_self hlw.ne']
    rw [hg_eq u hu, hg_eq v hv]
    have hsq : 1 - v ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hv.1]
    have hnum_le : Real.log ((1 + Real.sqrt (1 - v ^ 2)) / 2) ≤
        Real.log ((1 + Real.sqrt (1 - u ^ 2)) / 2) :=
      Real.log_le_log (by linarith [Real.sqrt_nonneg (1 - v ^ 2)])
        (by linarith [Real.sqrt_le_sqrt hsq])
    have hnum_neg : Real.log ((1 + Real.sqrt (1 - u ^ 2)) / 2) ≤ 0 := by
      have hrt : Real.sqrt (1 - u ^ 2) < 1 := by
        rw [Real.sqrt_lt' one_pos]; nlinarith [hu.1]
      exact Real.log_nonpos (by linarith [Real.sqrt_nonneg (1 - u ^ 2)]) (by linarith)
    have hden_le : Real.log (4 / v) ≤ Real.log (4 / u) :=
      Real.log_le_log (div_pos (by norm_num) hv.1)
        (div_le_div_of_nonneg_left (by norm_num) hu.1 huv)
    have hq1 : Real.log ((1 + Real.sqrt (1 - v ^ 2)) / 2) / Real.log (4 / v) ≤
        Real.log ((1 + Real.sqrt (1 - u ^ 2)) / 2) / Real.log (4 / v) :=
      div_le_div_of_nonneg_right hnum_le hlv.le
    have hq2 : Real.log ((1 + Real.sqrt (1 - u ^ 2)) / 2) / Real.log (4 / v) ≤
        Real.log ((1 + Real.sqrt (1 - u ^ 2)) / 2) / Real.log (4 / u) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left (inv_anti₀ hlv hden_le) hnum_neg
    linarith
  have hfin : ∀ n : ℕ,
      AntitoneOn (fun t ↦ (Real.log (4 / landenDown^[n] t) / (2 : ℝ) ^ n) / Real.log (4 / t))
        (Ioo (0 : ℝ) 1) := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy _
      have hlx : 0 < Real.log (4 / x) := Real.log_pos ((one_lt_div hx.1).mpr (by linarith [hx.2]))
      have hly : 0 < Real.log (4 / y) := Real.log_pos ((one_lt_div hy.1).mpr (by linarith [hy.2]))
      simp [div_self hlx.ne', div_self hly.ne']
    | succ n ih =>
      intro x hx y hy hxy
      dsimp only
      have hstep : ∀ w ∈ Ioo (0 : ℝ) 1,
          (Real.log (4 / landenDown^[n + 1] w) / (2 : ℝ) ^ (n + 1)) / Real.log (4 / w) =
            ((Real.log (4 / landenDown^[n] w) / (2 : ℝ) ^ n) / Real.log (4 / w)) *
              g (landenDown^[n] w) := fun w hw ↦ by
        have hwn := landenDown_iter_mem_Ioo hw n
        have hlw : 0 < Real.log (4 / w) := Real.log_pos ((one_lt_div hw.1).mpr (by linarith [hw.2]))
        have hlwn : 0 < Real.log (4 / landenDown^[n] w) :=
          Real.log_pos ((one_lt_div hwn.1).mpr (by linarith [hwn.2]))
        rw [Function.iterate_succ_apply', pow_succ]
        dsimp only [g]
        field_simp [hlw.ne', hlwn.ne']
      rw [hstep x hx, hstep y hy]
      have hxn := landenDown_iter_mem_Ioo hx n
      have hyn := landenDown_iter_mem_Ioo hy n
      have h1 := ih hx hy hxy
      have h2 := hg_anti hxn hyn (monoOn_landenDown_iter n hx hy hxy)
      have hpos_x : 0 ≤ (Real.log (4 / landenDown^[n] x) / (2 : ℝ) ^ n) / Real.log (4 / x) := by
        have hlx : 0 < Real.log (4 / x) := Real.log_pos ((one_lt_div hx.1).mpr (by linarith [hx.2]))
        have hlxn : 0 < Real.log (4 / landenDown^[n] x) :=
          Real.log_pos ((one_lt_div hxn.1).mpr (by linarith [hxn.2]))
        positivity
      exact mul_le_mul h1 h2 (hg_pos _ hyn).le hpos_x
  intro x hx y hy hxy
  exact le_of_tendsto_of_tendsto
    ((tendsto_log_four_div_landenDown_iter hy).div_const (Real.log (4 / y)))
    ((tendsto_log_four_div_landenDown_iter hx).div_const (Real.log (4 / x)))
    (Eventually.of_forall fun n ↦ hfin n hx hy hxy)

/-! ### 3. Gauss AGM Integral and Grötzsch Duality -/

/-- The elliptic integral `J(a, b) = ∫_{0}^{∞} du / √((u² + a²)(u² + b²))` for `a, b > 0`. -/
noncomputable def agmIntegral (a b : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2))

private lemma agmIntegrand_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous fun u : ℝ ↦ 1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by
  refine continuous_const.div (Real.continuous_sqrt.comp (by fun_prop)) fun u ↦ ?_
  exact (Real.sqrt_pos.mpr (mul_pos (by positivity) (by positivity))).ne'

private lemma agmIntegrand_integrableOn_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ 1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)))
      (Ioi (0 : ℝ)) volume := by
  let c : ℝ := min a b
  have hc : 0 < c := lt_min ha hb
  have hdom : IntegrableOn (fun u : ℝ ↦ (u ^ 2 + c ^ 2)⁻¹) (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) (Ioi (0 : ℝ)) volume := by
      have h : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      exact (h.integrableOn).congr_fun (fun u _ ↦ by ring_nf) measurableSet_Ioi
    have hcomp : IntegrableOn (fun u : ℝ ↦ ((c⁻¹ * u) ^ 2 + 1)⁻¹) (Ioi (0 : ℝ)) volume :=
      (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ ↦ (u ^ 2 + 1)⁻¹) 0 (inv_pos.mpr hc)).mpr
        (by simpa [mul_zero] using h1)
    have hsc : IntegrableOn (fun u : ℝ ↦ (c ^ 2)⁻¹ * ((c⁻¹ * u) ^ 2 + 1)⁻¹)
        (Ioi (0 : ℝ)) volume := hcomp.const_mul (c ^ 2)⁻¹
    refine hsc.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    field_simp [hc.ne']
  refine hdom.mono' (agmIntegrand_continuous ha hb).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (by positivity)]
  have hca : c ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hc.le (min_le_left a b) 2
  have hcb : c ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hc.le (min_le_right a b) 2
  have hprod : (u ^ 2 + c ^ 2) ^ 2 ≤ (u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg u]
  have hrt : u ^ 2 + c ^ 2 ≤ Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u ^ 2 + c ^ 2)]
    exact Real.sqrt_le_sqrt hprod
  rw [one_div]
  exact inv_anti₀ (by positivity) hrt

private lemma agmIntegral_scale {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    agmIntegral (c * a) (c * b) = c⁻¹ * agmIntegral a b := by
  unfold agmIntegral
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ 1 / Real.sqrt ((u ^ 2 + (c * a) ^ 2) * (u ^ 2 + (c * b) ^ 2))) 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  have h1 : (∫ u in Ioi (0 : ℝ),
      1 / Real.sqrt (((c * u) ^ 2 + (c * a) ^ 2) * ((c * u) ^ 2 + (c * b) ^ 2))) =
      c⁻¹ * ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt ((u ^ 2 + (c * a) ^ 2) * (u ^ 2 + (c * b) ^ 2)) :=
    hsub
  have h2 : (∫ u in Ioi (0 : ℝ),
      1 / Real.sqrt (((c * u) ^ 2 + (c * a) ^ 2) * ((c * u) ^ 2 + (c * b) ^ 2))) =
      (c ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hfac : ((c * u) ^ 2 + (c * a) ^ 2) * ((c * u) ^ 2 + (c * b) ^ 2) =
        (c ^ 2) ^ 2 * ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by ring
    rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hc.ne']
  have h3 := h1.symm.trans h2
  have h4 := congrArg (c * ·) h3
  simp only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h4
  rw [h4]
  field_simp [hc.ne']

private lemma agmIntegral_diag {a : ℝ} (ha : 0 < a) :
    agmIntegral a a = Real.pi / (2 * a) := by
  have h1 : agmIntegral 1 1 = Real.pi / 2 := by
    unfold agmIntegral
    have hEq : ∀ u ∈ Ioi (0 : ℝ),
        1 / Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + 1 ^ 2)) = 1 / (1 + u ^ 2) := fun u _ ↦ by
      rw [← sq, Real.sqrt_sq (by positivity)]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hEq]
    have hint1 : IntegrableOn (fun u : ℝ ↦ 1 / (1 + u ^ 2)) (Ioi (0 : ℝ)) volume := by
      simpa [one_div] using integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))
    have hftc : ∫ u in Ioi (0 : ℝ), 1 / (1 + u ^ 2) = Real.pi / 2 - Real.arctan 0 := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ Real.hasDerivAt_arctan u) hint1 ?_
      exact Real.tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds)
    rw [hftc, Real.arctan_zero, sub_zero]
  have hs := agmIntegral_scale ha one_pos one_pos
  simp only [mul_one, h1] at hs
  rw [hs]; ring

/-- Gauss's AGM invariance `J((a + b) / 2, √(a b)) = J(a, b)` via `v = (u - a b / u) / 2`. -/
lemma agmIntegral_agm_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmIntegral ((a + b) / 2) (Real.sqrt (a * b)) = agmIntegral a b := by
  let a₁ : ℝ := (a + b) / 2
  let b₁ : ℝ := Real.sqrt (a * b)
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hb₁_sq : b₁ ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  let g : ℝ → ℝ := fun v ↦ 1 / Real.sqrt ((v ^ 2 + a₁ ^ 2) * (v ^ 2 + b₁ ^ 2))
  let φ : ℝ → ℝ := fun u ↦ (u - a * b / u) / 2
  let φ' : ℝ → ℝ := fun u ↦ (1 + a * b / u ^ 2) / 2
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Ioi 0) u := fun u hu ↦ by
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun x : ℝ ↦ a * b * x⁻¹) (a * b * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu_ne).const_mul (a * b)
    have h2 : HasDerivAt φ (φ' u) u := by
      have hsub := (hasDerivAt_id u).sub h1 |>.div_const 2
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
      · simp [φ, div_eq_mul_inv]
      · simp only [φ']; field_simp [hu_ne]; ring
    exact h2.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro u hu v hv heq
    have hu' : 0 < u := hu
    have hv' : 0 < v := hv
    have h1 : u - a * b / u = v - a * b / v := by dsimp only [φ] at heq; linarith
    have h2 : (u - v) * (u * v + a * b) = 0 := by
      have h3 := congrArg (· * (u * v)) h1
      field_simp [hu'.ne', hv'.ne'] at h3
      nlinarith
    have hpos : 0 < u * v + a * b := by positivity
    nlinarith [(mul_eq_zero.mp h2).resolve_right hpos.ne']
  have hφ_img : φ '' Ioi (0 : ℝ) = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    let u : ℝ := v + Real.sqrt (v ^ 2 + a * b)
    have hu_pos : 0 < u := by
      have hlt : |v| < Real.sqrt (v ^ 2 + a * b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith [mul_pos ha hb])
      linarith [neg_abs_le v]
    refine ⟨u, hu_pos, ?_⟩
    have hsq : (Real.sqrt (v ^ 2 + a * b)) ^ 2 = v ^ 2 + a * b :=
      Real.sq_sqrt (by positivity)
    dsimp only [φ]
    field_simp [hu_pos.ne']
    dsimp only [u]
    nlinarith [hsq]
  have hφ'_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ φ' u := fun u hu ↦ by
    dsimp only [φ']; positivity
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
  rw [hφ_img, Measure.restrict_univ] at hchange
  have hpoint : ∀ u ∈ Ioi (0 : ℝ),
      |φ' u| • g (φ u) = 2 * (1 / Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2))) := fun u hu ↦ by
    have hu_pos : 0 < u := hu
    rw [abs_of_nonneg (hφ'_nn u hu), smul_eq_mul]
    have h1 : (φ u) ^ 2 + b₁ ^ 2 = ((u ^ 2 + a * b) / (2 * u)) ^ 2 := by
      dsimp only [φ]; rw [hb₁_sq]; field_simp [hu_pos.ne']; ring
    have h2 : (φ u) ^ 2 + a₁ ^ 2 = (u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2) / (4 * u ^ 2) := by
      dsimp only [φ, a₁]; field_simp [hu_pos.ne']; ring
    have hprod : ((φ u) ^ 2 + a₁ ^ 2) * ((φ u) ^ 2 + b₁ ^ 2) =
        ((u ^ 2 + a * b) / (4 * u ^ 2)) ^ 2 * ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) := by
      rw [h1, h2]; field_simp [hu_pos.ne']; ring
    dsimp only [g, φ']
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hden_ne : Real.sqrt ((u ^ 2 + a ^ 2) * (u ^ 2 + b ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum_ne : u ^ 2 + a * b ≠ 0 := by positivity
    field_simp [hu_pos.ne', hden_ne, hnum_ne]
    ring
  have hfull : ∫ v : ℝ, g v = 2 * agmIntegral a b := by
    rw [hchange, setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
    rfl
  have heven : ∫ v : ℝ, g v = 2 * agmIntegral a₁ b₁ := by
    have hg_int_pos : IntegrableOn g (Ioi (0 : ℝ)) volume := agmIntegrand_integrableOn_Ioi ha₁ hb₁
    have hg_even : ∀ v : ℝ, g (-v) = g v := fun v ↦ by simp [g]
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
    have hg_int_neg : IntegrableOn g (Iic (0 : ℝ)) volume := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
      have hneg_io : IntegrableOn g (Iio (0 : ℝ)) volume := by
        rw [← hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre]
        exact hg_int_pos.congr_fun (fun v _ ↦ (hg_even v).symm) measurableSet_Ioi
      exact hneg_io.congr_set_ae Iio_ae_eq_Iic.symm
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2
    have hsplit : (∫ v : ℝ, g v) = (∫ v in Iic (0 : ℝ), g v) + ∫ v in Ioi (0 : ℝ), g v := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hg_int_neg hg_int_pos,
        Iic_union_Ioi, Measure.restrict_univ]
    have hneg_eq : (∫ v in Iic (0 : ℝ), g v) = ∫ v in Ioi (0 : ℝ), g v := by
      have h := integral_comp_neg_Ioi (f := g) (0 : ℝ)
      rw [neg_zero] at h
      rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ hg_even v
    rw [hsplit, hneg_eq, two_mul]
    rfl
  linarith

private lemma agmIntegral_landen_step {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    agmIntegral 1 (landenDown t) =
      (1 + Real.sqrt (1 - t ^ 2)) * agmIntegral 1 t := by
  set b : ℝ := Real.sqrt (1 - t ^ 2)
  have hb_pos : 0 < b := (sqrt_one_sub_sq_mem_Ioo ht).1
  have hb_lt : b < 1 := (sqrt_one_sub_sq_mem_Ioo ht).2
  have hb_sq : b ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  let x : ℝ := (1 + b) / 2
  let y : ℝ := (1 - b) / 2
  have hx : 0 < x := by dsimp only [x]; linarith
  have hy : 0 < y := by dsimp only [y]; linarith
  have hxy_avg : (x + y) / 2 = 1 / 2 := by dsimp only [x, y]; ring
  have hxy_geo : Real.sqrt (x * y) = t / 2 := by
    have hmul : x * y = (t / 2) ^ 2 := by dsimp only [x, y]; nlinarith [hb_sq]
    rw [hmul, Real.sqrt_sq (by linarith [ht.1])]
  have hstep := agmIntegral_agm_step hx hy
  rw [hxy_avg, hxy_geo] at hstep
  have hhalf : agmIntegral (1 / 2) (t / 2) = 2 * agmIntegral 1 t := by
    have hs := agmIntegral_scale (by norm_num : (0 : ℝ) < 1 / 2) one_pos ht.1
    simp only [mul_one, one_div, inv_inv] at hs
    rw [show t / 2 = 2⁻¹ * t by ring, show (1 : ℝ) / 2 = 2⁻¹ by ring]
    exact hs
  have hscale : agmIntegral x y = x⁻¹ * agmIntegral 1 (landenDown t) := by
    have hy_eq : y = x * landenDown t := by
      rw [landenDown_eq_sub_div_add ht.1.le ht.2.le]
      dsimp only [x, y, b]
      field_simp [(by linarith : 1 + Real.sqrt (1 - t ^ 2) ≠ 0)]
    have hsc := agmIntegral_scale hx one_pos (landenDown_pos ht.1)
    rw [mul_one, ← hy_eq] at hsc
    exact hsc
  rw [hhalf, hscale] at hstep
  have hmul := congrArg (x * ·) hstep
  simp only [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at hmul
  rw [← hmul]
  dsimp only [x, b]
  ring

private lemma agmIntegral_one_asymptotic_upper {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    agmIntegral 1 ε ≤ Real.log (1 / ε) + 2 := by
  have hint := agmIntegrand_integrableOn_Ioi one_pos hε.1
  let f : ℝ → ℝ := fun u ↦ 1 / Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2))
  have h1 : ∫ u in Ioc (0 : ℝ) ε, f u ≤ 1 := by
    have hle : ∀ u ∈ Ioc (0 : ℝ) ε, f u ≤ 1 / ε := fun u _ ↦ by
      dsimp only [f]
      have hden : ε ≤ Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) :=
        calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.1.le).symm
          _ ≤ Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u, sq_nonneg ε])
      exact one_div_le_one_div_of_le hε.1 hden
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / ε : ℝ)) (Ioc (0 : ℝ) ε) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc ∫ u in Ioc (0 : ℝ) ε, f u
        ≤ ∫ _ in Ioc (0 : ℝ) ε, (1 / ε : ℝ) :=
          setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
            hconst measurableSet_Ioc hle
      _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hε.1.le, sub_zero,
            mul_one_div_cancel hε.1.ne']
  have h2 : ∫ u in Ioc ε 1, f u ≤ Real.log (1 / ε) := by
    have hle : ∀ u ∈ Ioc ε 1, f u ≤ u⁻¹ := fun u hu ↦ by
      have hu_pos : 0 < u := hε.1.trans hu.1
      dsimp only [f]
      have hden : u ≤ Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) :=
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
          _ ≤ Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u, sq_nonneg ε])
      rw [one_div]; exact inv_anti₀ hu_pos hden
    have hsub : Ioc ε 1 ⊆ Ioi (0 : ℝ) := fun u hu ↦ hε.1.trans hu.1
    have hint_inv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc ε 1) volume :=
      ((continuousOn_inv₀.mono fun u hu ↦ by
        rw [uIcc_of_le hε.2.le] at hu; exact (hε.1.trans_le hu.1).ne').intervalIntegrable).1
    calc ∫ u in Ioc ε 1, f u
        ≤ ∫ u in Ioc ε 1, u⁻¹ :=
          setIntegral_mono_on (hint.mono_set hsub) hint_inv measurableSet_Ioc hle
      _ = ∫ u in ε..1, u⁻¹ := (intervalIntegral.integral_of_le hε.2.le).symm
      _ = Real.log (1 / ε) := by rw [integral_inv_of_pos hε.1 one_pos]
  have h3 : ∫ u in Ioi (1 : ℝ), f u ≤ 1 := by
    have hle : ∀ u ∈ Ioi (1 : ℝ), f u ≤ u ^ (-2 : ℝ) := fun u hu ↦ by
      have hu_pos : 0 < u := zero_lt_one.trans hu
      dsimp only [f]
      have hden : u ^ 2 ≤ Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) :=
        calc u ^ 2 = Real.sqrt ((u ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg u)).symm
          _ ≤ Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u, sq_nonneg ε])
      rw [Real.rpow_neg hu_pos.le, Real.rpow_two, one_div]
      exact inv_anti₀ (sq_pos_of_pos hu_pos) hden
    have hint_pow : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    calc ∫ u in Ioi (1 : ℝ), f u
        ≤ ∫ u in Ioi (1 : ℝ), u ^ (-2 : ℝ) :=
          setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one))
            hint_pow measurableSet_Ioi hle
      _ = 1 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos]
          norm_num
  have hsplit1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hsplit2 : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) ε ∪ Ioc ε 1 :=
    (Ioc_union_Ioc_eq_Ioc hε.1.le hε.2.le).symm
  have hsub_ε1 : Ioc ε 1 ⊆ Ioi (0 : ℝ) := fun u hu ↦ hε.1.trans hu.1
  change ∫ u in Ioi (0 : ℝ), f u ≤ Real.log (1 / ε) + 2
  rw [hsplit1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    hsplit2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set hsub_ε1)]
  dsimp only [f] at h1 h2 h3
  linarith

private lemma agmIntegral_one_asymptotic_lower {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hεδ : ε < δ ^ 2) :
    Real.log (δ ^ 2 / ε) / (1 + δ ^ 2) ≤ agmIntegral 1 ε := by
  have h1 : ε / δ < δ := (div_lt_iff₀ hδ0).mpr (by nlinarith)
  have hε_pos : 0 < ε / δ := div_pos hε0 hδ0
  let f : ℝ → ℝ := fun u ↦ 1 / Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2))
  have hint := agmIntegrand_integrableOn_Ioi one_pos hε0
  have hsub : Ioc (ε / δ) δ ⊆ Ioi (0 : ℝ) := fun u hu ↦ hε_pos.trans hu.1
  have hle : ∀ u ∈ Ioc (ε / δ) δ, (1 + δ ^ 2)⁻¹ * u⁻¹ ≤ f u := fun u hu ↦ by
    have hu_pos : 0 < u := hε_pos.trans hu.1
    have hu_ge : ε / δ ≤ u := hu.1.le
    have hu_le : u ≤ δ := hu.2
    have hε_le : ε ≤ δ * u := by
      have := (div_le_iff₀ hδ0).mp hu_ge
      linarith
    have hprod : (u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2) ≤ ((1 + δ ^ 2) * u) ^ 2 := by
      have ha : u ^ 2 + 1 ^ 2 ≤ 1 + δ ^ 2 := by nlinarith
      have hb : u ^ 2 + ε ^ 2 ≤ (1 + δ ^ 2) * u ^ 2 := by nlinarith
      nlinarith [sq_nonneg u]
    have hrt : Real.sqrt ((u ^ 2 + 1 ^ 2) * (u ^ 2 + ε ^ 2)) ≤ (1 + δ ^ 2) * u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + δ ^ 2) * u)]
      exact Real.sqrt_le_sqrt hprod
    dsimp only [f]
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hrt
  have hint_inv : IntegrableOn (fun u : ℝ ↦ (1 + δ ^ 2)⁻¹ * u⁻¹) (Ioc (ε / δ) δ) volume :=
    (((continuousOn_inv₀.mono fun u hu ↦ by
      rw [uIcc_of_le h1.le] at hu
      exact (hε_pos.trans_le hu.1).ne').intervalIntegrable).1).const_mul _
  calc Real.log (δ ^ 2 / ε) / (1 + δ ^ 2)
      = (1 + δ ^ 2)⁻¹ * Real.log (δ / (ε / δ)) := by
        rw [div_div_eq_mul_div, ← sq, div_eq_inv_mul]
    _ = (1 + δ ^ 2)⁻¹ * ∫ u in (ε / δ)..δ, u⁻¹ := by
        rw [integral_inv_of_pos hε_pos hδ0]
    _ = ∫ u in Ioc (ε / δ) δ, (1 + δ ^ 2)⁻¹ * u⁻¹ := by
        rw [intervalIntegral.integral_of_le h1.le, integral_const_mul]
    _ ≤ ∫ u in Ioc (ε / δ) δ, f u :=
        setIntegral_mono_on hint_inv (hint.mono_set hsub) measurableSet_Ioc hle
    _ ≤ ∫ u in Ioi (0 : ℝ), f u :=
        setIntegral_mono_set hint (Eventually.of_forall fun u ↦ by positivity)
          (Eventually.of_forall fun u hu ↦ hsub hu)

private noncomputable def agmPair (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, Real.sqrt (1 - t ^ 2))
  | n + 1 =>
    let p := agmPair t n
    ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- **Grötzsch–AGM formula**: `grotzschMod t = (π / 2) * J(1, t) / J(1, √(1 - t²))`. -/
lemma grotzschMod_eq_pi_div_two_mul_agmIntegral {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    grotzschMod t = (Real.pi / 2) * agmIntegral 1 t / agmIntegral 1 (Real.sqrt (1 - t ^ 2)) := by
  let a : ℕ → ℝ := fun n ↦ (agmPair t n).1
  let b : ℕ → ℝ := fun n ↦ (agmPair t n).2
  have hab : ∀ n, 0 < b n ∧ b n < a n ∧
      Real.sqrt (1 - (b n / a n) ^ 2) = landenDown^[n] t := by
    intro n
    induction n with
    | zero =>
      have hrt := sqrt_one_sub_sq_mem_Ioo ht
      refine ⟨hrt.1, hrt.2, ?_⟩
      simp only [a, b, agmPair, Function.iterate_zero_apply, div_one]
      rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2]), sub_sub_cancel, Real.sqrt_sq ht.1.le]
    | succ n ih =>
      obtain ⟨hb0, hba, hratio⟩ := ih
      have ha0 : 0 < a n := hb0.trans hba
      have ha1 : a (n + 1) = (a n + b n) / 2 := rfl
      have hb1 : b (n + 1) = Real.sqrt (a n * b n) := rfl
      have hb1_pos : 0 < b (n + 1) := hb1 ▸ Real.sqrt_pos.mpr (mul_pos ha0 hb0)
      have hba1 : b (n + 1) < a (n + 1) := by
        rw [ha1, hb1]
        have hsq : (Real.sqrt (a n * b n)) ^ 2 = a n * b n := Real.sq_sqrt (mul_pos ha0 hb0).le
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne'),
          Real.sqrt_nonneg (a n * b n)]
      refine ⟨hb1_pos, hba1, ?_⟩
      rw [Function.iterate_succ_apply', ← hratio]
      have h1 : 1 - (b (n + 1) / a (n + 1)) ^ 2 = ((a n - b n) / (a n + b n)) ^ 2 := by
        rw [ha1, hb1]
        have hsq : (Real.sqrt (a n * b n)) ^ 2 = a n * b n := Real.sq_sqrt (mul_pos ha0 hb0).le
        field_simp [(by linarith : a n + b n ≠ 0)]
        nlinarith [hsq]
      rw [h1, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
      have htn := landenDown_iter_mem_Ioo ht n
      rw [hratio, landenDown_eq_sub_div_add htn.1.le htn.2.le]
      have hsq_r : 1 - (landenDown^[n] t) ^ 2 = (b n / a n) ^ 2 := by
        rw [← hratio, Real.sq_sqrt]
        · ring
        · have : b n / a n < 1 := (div_lt_one ha0).mpr hba
          nlinarith [div_nonneg hb0.le ha0.le]
      rw [hsq_r, Real.sqrt_sq (div_nonneg hb0.le ha0.le)]
      field_simp [ha0.ne']
  have hI_ab : ∀ n, agmIntegral (a n) (b n) = agmIntegral 1 (Real.sqrt (1 - t ^ 2)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (agmIntegral_agm_step ((hab n).1.trans (hab n).2.1) (hab n).1).trans ih
  have hI_ac : ∀ n, agmIntegral 1 (landenDown^[n] t) / (2 : ℝ) ^ n = a n * agmIntegral 1 t := by
    intro n
    induction n with
    | zero => simp [a, agmPair]
    | succ n ih =>
      have htn := landenDown_iter_mem_Ioo ht n
      have hratio := (hab n).2.2
      have ha0 : 0 < a n := (hab n).1.trans (hab n).2.1
      have hrt : Real.sqrt (1 - (landenDown^[n] t) ^ 2) = b n / a n := by
        rw [← hratio, Real.sq_sqrt]
        · rw [sub_sub_cancel, Real.sqrt_sq (div_nonneg (hab n).1.le ha0.le)]
        · have : b n / a n < 1 := (div_lt_one ha0).mpr (hab n).2.1
          nlinarith [div_nonneg (hab n).1.le ha0.le]
      rw [Function.iterate_succ_apply', agmIntegral_landen_step htn, hrt, pow_succ]
      have hstep : (1 + b n / a n) * agmIntegral 1 (landenDown^[n] t) / ((2 : ℝ) ^ n * 2) =
          ((1 + b n / a n) / 2) * (agmIntegral 1 (landenDown^[n] t) / (2 : ℝ) ^ n) := by ring
      rw [hstep, ih]
      have ha1 : a (n + 1) = (a n + b n) / 2 := rfl
      rw [ha1]
      field_simp [ha0.ne']
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun n ↦ by
    have ha1 : a (n + 1) = (a n + b n) / 2 := rfl
    rw [ha1]; linarith [(hab n).2.1]
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    have hb1 : b (n + 1) = Real.sqrt (a n * b n) := rfl
    calc b n = Real.sqrt (b n ^ 2) := (Real.sqrt_sq (hab n).1.le).symm
      _ ≤ Real.sqrt (a n * b n) := Real.sqrt_le_sqrt (by nlinarith [(hab n).1, (hab n).2.1])
      _ = b (n + 1) := hb1.symm
  have hdiff : ∀ n, a n - b n ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [a, b, agmPair, pow_zero]
      linarith [(sqrt_one_sub_sq_mem_Ioo ht).1]
    | succ n ih =>
      have hb_le_b1 : b n ≤ b (n + 1) := hb_mono (Nat.le_succ n)
      have ha1_eq : a (n + 1) = (a n + b n) / 2 := rfl
      calc a (n + 1) - b (n + 1)
          ≤ (a n + b n) / 2 - b n := by linarith
        _ = (a n - b n) / 2 := by ring
        _ ≤ (1 / 2) ^ n / 2 := by linarith
        _ = (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
  let L : ℝ := ⨅ n : ℕ, a n
  have ha_bdd : BddBelow (range a) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ((hab n).1.trans (hab n).2.1).le⟩
  have ha_lim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hL_pos : 0 < L := by
    have hb0_le : ∀ n, b 0 ≤ a n := fun n ↦ (hb_mono (Nat.zero_le n)).trans (hab n).2.1.le
    exact (hab 0).1.trans_le (le_ciInf hb0_le)
  have hb_lim : Tendsto b atTop (𝓝 L) := by
    have h0 : Tendsto (fun n ↦ a n - b n) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by linarith [(hab n).2.1]) hdiff
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa using ha_lim.sub h0
  have hL_val : L = Real.pi / (2 * agmIntegral 1 (Real.sqrt (1 - t ^ 2))) := by
    have hbound : ∀ n, Real.pi / (2 * a n) ≤ agmIntegral 1 (Real.sqrt (1 - t ^ 2)) ∧
        agmIntegral 1 (Real.sqrt (1 - t ^ 2)) ≤ Real.pi / (2 * b n) := fun n ↦ by
      rw [← hI_ab n, ← agmIntegral_diag ((hab n).1.trans (hab n).2.1),
        ← agmIntegral_diag (hab n).1]
      have ha0 : 0 < a n := (hab n).1.trans (hab n).2.1
      have hb0 : 0 < b n := (hab n).1
      have hba_sq : b n ^ 2 ≤ a n ^ 2 := by nlinarith [(hab n).2.1]
      constructor
      · refine setIntegral_mono_on (agmIntegrand_integrableOn_Ioi ha0 ha0)
          (agmIntegrand_integrableOn_Ioi ha0 hb0) measurableSet_Ioi fun u _ ↦ ?_
        rw [one_div, one_div]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      · refine setIntegral_mono_on (agmIntegrand_integrableOn_Ioi ha0 hb0)
          (agmIntegrand_integrableOn_Ioi hb0 hb0) measurableSet_Ioi fun u _ ↦ ?_
        rw [one_div, one_div]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have hle1 : Real.pi / (2 * L) ≤ agmIntegral 1 (Real.sqrt (1 - t ^ 2)) :=
      le_of_tendsto (tendsto_const_nhds.div (ha_lim.const_mul 2) (by positivity))
        (Eventually.of_forall fun n ↦ (hbound n).1)
    have hle2 : agmIntegral 1 (Real.sqrt (1 - t ^ 2)) ≤ Real.pi / (2 * L) :=
      ge_of_tendsto (tendsto_const_nhds.div (hb_lim.const_mul 2) (by positivity))
        (Eventually.of_forall fun n ↦ (hbound n).2)
    have heq : agmIntegral 1 (Real.sqrt (1 - t ^ 2)) = Real.pi / (2 * L) := le_antisymm hle2 hle1
    have hI_pos : 0 < agmIntegral 1 (Real.sqrt (1 - t ^ 2)) := by
      rw [heq]; positivity
    field_simp [hL_pos.ne', hI_pos.ne'] at heq ⊢
    linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦ agmIntegral 1 (landenDown^[n] t) / (2 : ℝ) ^ n) atTop
      (𝓝 (L * agmIntegral 1 t)) := by
    simp_rw [hI_ac]
    exact ha_lim.mul_const _
  have hle_top : L * agmIntegral 1 t ≤ grotzschMod t := by
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n +
        2 / (2 : ℝ) ^ n) atTop (𝓝 (grotzschMod t)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 2 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, inv_pow] using
          tendsto_const_nhds (x := (2 : ℝ)) |>.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      simpa using (tendsto_log_inv_landenDown_iter ht).add h0
    refine le_of_tendsto_of_tendsto hlim_rhs h2 (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hn := landenDown_iter_mem_Ioo ht n
    have hup := agmIntegral_one_asymptotic_upper hn
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← add_div]
    exact div_le_div_of_nonneg_right hup hpow.le
  have hge_bot : grotzschMod t ≤ L * agmIntegral 1 t := by
    have hfor_δ : ∀ δ : ℝ, 0 < δ → grotzschMod t / (1 + δ ^ 2) ≤ L * agmIntegral 1 t := by
      intro δ hδ
      have hev : ∀ᶠ n : ℕ in atTop, landenDown^[n] t < δ ^ 2 :=
        (tendsto_landenDown_iter_zero ht).eventually (gt_mem_nhds (sq_pos_of_pos hδ))
      have hlim_low : Tendsto (fun n : ℕ ↦
          (Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n + Real.log (δ ^ 2) / (2 : ℝ) ^ n) /
            (1 + δ ^ 2)) atTop (𝓝 (grotzschMod t / (1 + δ ^ 2))) := by
        have h0 : Tendsto (fun n : ℕ ↦ Real.log (δ ^ 2) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
          have hpow0 := tendsto_const_nhds (x := Real.log (δ ^ 2)) |>.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
          rw [mul_zero] at hpow0
          exact hpow0.congr fun n ↦ by rw [div_eq_mul_inv, inv_pow]
        have hsum := (tendsto_log_inv_landenDown_iter ht).add h0
        rw [add_zero] at hsum
        exact hsum.div_const (1 + δ ^ 2)
      refine le_of_tendsto_of_tendsto hlim_low hlim_rhs ?_
      filter_upwards [hev] with n hn_lt
      have hn := landenDown_iter_mem_Ioo ht n
      have hlow := agmIntegral_one_asymptotic_lower hn.1 hδ hn_lt
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlog : Real.log (δ ^ 2 / landenDown^[n] t) =
          Real.log (1 / landenDown^[n] t) + Real.log (δ ^ 2) := by
        rw [show δ ^ 2 / landenDown^[n] t = (1 / landenDown^[n] t) * δ ^ 2 by ring,
          Real.log_mul (div_pos one_pos hn.1).ne' (sq_pos_of_pos hδ).ne']
      rw [hlog] at hlow
      have hdiv := div_le_div_of_nonneg_right hlow hpow.le
      calc (Real.log (1 / landenDown^[n] t) / (2 : ℝ) ^ n + Real.log (δ ^ 2) / (2 : ℝ) ^ n) /
            (1 + δ ^ 2)
          = (Real.log (1 / landenDown^[n] t) + Real.log (δ ^ 2)) / (1 + δ ^ 2) / (2 : ℝ) ^ n := by
            ring
        _ ≤ agmIntegral 1 (landenDown^[n] t) / (2 : ℝ) ^ n := hdiv
    have htend : Tendsto (fun k : ℕ ↦ grotzschMod t / (1 + (1 / ((k : ℝ) + 1)) ^ 2)) atTop
        (𝓝 (grotzschMod t)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have hden : Tendsto (fun k : ℕ ↦ 1 + (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      have hdiv := (tendsto_const_nhds (x := grotzschMod t)).div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    exact le_of_tendsto htend
      (Eventually.of_forall fun k ↦ hfor_δ (1 / ((k : ℝ) + 1)) (by positivity))
  have heq : grotzschMod t = L * agmIntegral 1 t := le_antisymm hge_bot hle_top
  rw [heq, hL_val]
  ring

/-- **Grötzsch duality law**: `grotzschMod t * grotzschMod √(1 - t²) = π² / 4` on `(0, 1)`. -/
theorem grotzschMod_mul_compl {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    grotzschMod t * grotzschMod (Real.sqrt (1 - t ^ 2)) = Real.pi ^ 2 / 4 := by
  have ht' := sqrt_one_sub_sq_mem_Ioo ht
  have h1 := grotzschMod_eq_pi_div_two_mul_agmIntegral ht
  have h2 := grotzschMod_eq_pi_div_two_mul_agmIntegral ht'
  have hsq : Real.sqrt (1 - (Real.sqrt (1 - t ^ 2)) ^ 2) = t := by
    rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2]), sub_sub_cancel, Real.sqrt_sq ht.1.le]
  rw [hsq] at h2
  have hpos1 : 0 < agmIntegral 1 t := by
    have hg := grotzschMod_pos ht
    have hI2 : 0 ≤ agmIntegral 1 (Real.sqrt (1 - t ^ 2)) :=
      setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
    rw [h1] at hg
    by_contra hle
    push Not at hle
    have : (Real.pi / 2) * agmIntegral 1 t / agmIntegral 1 (Real.sqrt (1 - t ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) hI2
    linarith
  have hpos2 : 0 < agmIntegral 1 (Real.sqrt (1 - t ^ 2)) := by
    have hg := grotzschMod_pos ht'
    rw [h2] at hg
    by_contra hle
    push Not at hle
    have : (Real.pi / 2) * agmIntegral 1 (Real.sqrt (1 - t ^ 2)) / agmIntegral 1 t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) hpos1.le
    linarith
  rw [h1, h2]
  field_simp [hpos1.ne', hpos2.ne']
  norm_num

/-! ### 4. Sharp Hersch–Pfluger–Vuorinen Half-Hyperbolic Distortion Inequality -/

lemma tanh_half_artanh_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.tanh (Real.artanh r / 2) = r / (1 + Real.sqrt (1 - r ^ 2)) := by
  set s : ℝ := Real.tanh (Real.artanh r / 2)
  set s₀ : ℝ := r / (1 + Real.sqrt (1 - r ^ 2))
  have h1 : 0 < 1 + Real.sqrt (1 - r ^ 2) := by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
  have hs₀_pos : 0 < s₀ := div_pos hr.1 h1
  have hs₀_lt : s₀ < 1 := by
    dsimp only [s₀]
    rw [div_lt_one h1]
    linarith [hr.2, Real.sqrt_nonneg (1 - r ^ 2)]
  have hrt_sq : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith [hr.1, hr.2])
  have hdouble : 2 * s / (1 + s ^ 2) = r := by
    have hx := Real.tanh_artanh (show r ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hr.1], hr.2⟩)
    rw [show Real.artanh r = 2 * (Real.artanh r / 2) by ring] at hx
    have h2 : Real.tanh (2 * (Real.artanh r / 2)) = 2 * s / (1 + s ^ 2) := by
      dsimp only [s]
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        Real.sinh_two_mul, Real.cosh_two_mul]
      have hch : Real.cosh (Real.artanh r / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hden : Real.cosh (Real.artanh r / 2) ^ 2 + Real.sinh (Real.artanh r / 2) ^ 2 ≠ 0 := by
        positivity
      field_simp [hch, hden]
    linarith
  have hdouble₀ : 2 * s₀ / (1 + s₀ ^ 2) = r := by
    dsimp only [s₀]
    have hden : (1 + Real.sqrt (1 - r ^ 2)) ^ 2 + r ^ 2 ≠ 0 := by positivity
    have hsq2 : (1 + Real.sqrt (1 - r ^ 2)) ^ 2 + r ^ 2 =
        2 * (1 + Real.sqrt (1 - r ^ 2)) := by nlinarith [hrt_sq]
    field_simp [h1.ne', hden]
    rw [hsq2]
    ring
  have hs_pos : 0 < s := by
    dsimp only [s]
    have ha_pos : 0 < Real.artanh r := by
      have h := Real.artanh_le_artanh (by norm_num : (-1 : ℝ) < 0) hr.2 hr.1.le
      rw [Real.artanh_zero] at h
      refine lt_of_le_of_ne h fun h0 ↦ hr.1.ne ?_
      exact Real.artanh_injOn (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
        ⟨by linarith [hr.1], hr.2⟩ (Real.artanh_zero.trans h0)
    have hsinh_pos : 0 < Real.sinh (Real.artanh r / 2) := by
      rw [Real.sinh_eq]
      have hpos : 0 < Real.artanh r / 2 := half_pos ha_pos
      have he1 : 1 < Real.exp (Real.artanh r / 2) := Real.one_lt_exp_iff.mpr hpos
      have he2 : Real.exp (-(Real.artanh r / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh_pos (Real.cosh_pos _)
  have hs_lt : s < 1 := by
    dsimp only [s]
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  have hfac : (s - s₀) * (1 - s * s₀) = 0 := by
    have heq : 2 * s / (1 + s ^ 2) = 2 * s₀ / (1 + s₀ ^ 2) := hdouble.trans hdouble₀.symm
    have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    have h1s₀ : (1 : ℝ) + s₀ ^ 2 ≠ 0 := by positivity
    field_simp [h1s, h1s₀] at heq
    nlinarith
  have hprod_lt : s * s₀ < 1 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))

/-- **Wang–Anderson–Vamanamurthy sharp Hersch–Pfluger bound from complementary Grötzsch
comparison**: if `1 ≤ K` and `grotzschMod √(1 - r'²) ≤ K * grotzschMod √(1 - r²)` for
`r, r' ∈ (0, 1)`, then
`tanh (artanh r' / 2) ≤ 2 ^ (1 - 1 / K) * tanh (artanh r / 2) ^ (1 / K)`. -/
theorem tanh_half_artanh_le_of_grotzschMod_compl_le {K r r' : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (hM : grotzschMod (Real.sqrt (1 - r' ^ 2)) ≤ K * grotzschMod (Real.sqrt (1 - r ^ 2))) :
    Real.tanh (Real.artanh r' / 2) ≤
      (2 : ℝ) ^ (1 - 1 / K) * Real.tanh (Real.artanh r / 2) ^ (1 / K) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  rw [tanh_half_artanh_eq hr, tanh_half_artanh_eq hr']
  set s : ℝ := r / (1 + Real.sqrt (1 - r ^ 2))
  set s' : ℝ := r' / (1 + Real.sqrt (1 - r' ^ 2))
  have hs_pos : 0 < s := div_pos hr.1 (by linarith [Real.sqrt_nonneg (1 - r ^ 2)])
  have hs_lt : s < 1 := by
    have h1 : 0 < 1 + Real.sqrt (1 - r ^ 2) := by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
    rw [div_lt_one h1]; linarith [hr.2, Real.sqrt_nonneg (1 - r ^ 2)]
  have hs'_pos : 0 < s' := div_pos hr'.1 (by linarith [Real.sqrt_nonneg (1 - r' ^ 2)])
  have hs'_lt : s' < 1 := by
    have h1 : 0 < 1 + Real.sqrt (1 - r' ^ 2) := by linarith [Real.sqrt_nonneg (1 - r' ^ 2)]
    rw [div_lt_one h1]; linarith [hr'.2, Real.sqrt_nonneg (1 - r' ^ 2)]
  by_cases hss : s' ≤ s
  · have hpow_le : s ≤ s ^ (1 / K) := by
      calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
        _ ≤ s ^ (1 / K) :=
          Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt.le (div_le_one_of_le₀ hK hK_pos.le)
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - 1 / K) :=
      Real.one_le_rpow one_le_two (sub_nonneg.mpr (div_le_one_of_le₀ hK hK_pos.le))
    calc s' ≤ s := hss
      _ ≤ s ^ (1 / K) := hpow_le
      _ = 1 * s ^ (1 / K) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ (1 - 1 / K) * s ^ (1 / K) := by gcongr
  · push Not at hss
    have hMr : 0 < grotzschMod r := grotzschMod_pos hr
    have hMr' : 0 < grotzschMod r' := grotzschMod_pos hr'
    have hMc : 0 < grotzschMod (Real.sqrt (1 - r ^ 2)) :=
      grotzschMod_pos (sqrt_one_sub_sq_mem_Ioo hr)
    have hdual_r := grotzschMod_mul_compl hr
    have hdual_r' := grotzschMod_mul_compl hr'
    have hM_ge : (1 / K) * grotzschMod r ≤ grotzschMod r' := by
      have hmul : grotzschMod r * grotzschMod (Real.sqrt (1 - r ^ 2)) ≤
          K * grotzschMod r' * grotzschMod (Real.sqrt (1 - r ^ 2)) := by
        calc grotzschMod r * grotzschMod (Real.sqrt (1 - r ^ 2))
            = Real.pi ^ 2 / 4 := hdual_r
          _ = grotzschMod r' * grotzschMod (Real.sqrt (1 - r' ^ 2)) := hdual_r'.symm
          _ ≤ grotzschMod r' * (K * grotzschMod (Real.sqrt (1 - r ^ 2))) := by gcongr
          _ = K * grotzschMod r' * grotzschMod (Real.sqrt (1 - r ^ 2)) := by ring
      have hle : grotzschMod r ≤ K * grotzschMod r' := le_of_mul_le_mul_right hmul hMc
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ hK_pos).mpr (by linarith)
    have hs2_eq : s ^ 2 = landenDown r := rfl
    have hs'2_eq : s' ^ 2 = landenDown r' := rfl
    have hMs2 : grotzschMod (s ^ 2) = 2 * grotzschMod r := by
      rw [hs2_eq, grotzschMod_landenDown hr]
    have hMs'2 : grotzschMod (s' ^ 2) = 2 * grotzschMod r' := by
      rw [hs'2_eq, grotzschMod_landenDown hr']
    have hs2_mem : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs_pos, by nlinarith⟩
    have hs'2_mem : s' ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs'_pos, by nlinarith⟩
    have hanti := antitoneOn_grotzschMod_div_log_four_div hs2_mem hs'2_mem
      (pow_le_pow_left₀ hs_pos.le hss.le 2)
    have hl_s : 0 < Real.log (4 / s ^ 2) :=
      Real.log_pos ((one_lt_div hs2_mem.1).mpr (by linarith [hs2_mem.2]))
    have hl_s' : 0 < Real.log (4 / s' ^ 2) :=
      Real.log_pos ((one_lt_div hs'2_mem.1).mpr (by linarith [hs'2_mem.2]))
    have hlog_ge : (1 / K) * Real.log (4 / s ^ 2) ≤ Real.log (4 / s' ^ 2) := by
      have h1 : grotzschMod (s' ^ 2) * Real.log (4 / s ^ 2) ≤
          grotzschMod (s ^ 2) * Real.log (4 / s' ^ 2) :=
        (div_le_div_iff₀ hl_s' hl_s).mp hanti
      have h2 : (1 / K) * grotzschMod (s ^ 2) * Real.log (4 / s ^ 2) ≤
          grotzschMod (s ^ 2) * Real.log (4 / s' ^ 2) := by
        have hstep : (1 / K) * grotzschMod (s ^ 2) ≤ grotzschMod (s' ^ 2) := by
          rw [hMs2, hMs'2]; linarith
        exact (mul_le_mul_of_nonneg_right hstep hl_s.le).trans h1
      have hMs2_pos : 0 < grotzschMod (s ^ 2) := grotzschMod_pos hs2_mem
      have h3 : grotzschMod (s ^ 2) * ((1 / K) * Real.log (4 / s ^ 2)) ≤
          grotzschMod (s ^ 2) * Real.log (4 / s' ^ 2) := by linarith
      exact le_of_mul_le_mul_left h3 hMs2_pos
    have hlog2 : (1 / K) * Real.log (2 / s) ≤ Real.log (2 / s') := by
      have hsq1 : Real.log (4 / s ^ 2) = 2 * Real.log (2 / s) := by
        rw [show (4 : ℝ) / s ^ 2 = (2 / s) ^ 2 by ring, Real.log_pow, Nat.cast_ofNat]
      have hsq2 : Real.log (4 / s' ^ 2) = 2 * Real.log (2 / s') := by
        rw [show (4 : ℝ) / s' ^ 2 = (2 / s') ^ 2 by ring, Real.log_pow, Nat.cast_ofNat]
      rw [hsq1, hsq2] at hlog_ge
      linarith
    have hexp := Real.exp_le_exp.mpr hlog2
    rw [Real.exp_log (by positivity),
      show (1 / K) * Real.log (2 / s) = Real.log ((2 / s) ^ (1 / K)) by
        rw [Real.log_rpow (by positivity)],
      Real.exp_log (by positivity), Real.div_rpow two_pos.le hs_pos.le] at hexp
    have hcross : s' * (2 : ℝ) ^ (1 / K) ≤ 2 * s ^ (1 / K) := by
      have hmul := (div_le_div_iff₀ (Real.rpow_pos_of_pos hs_pos _) hs'_pos).mp hexp
      linarith
    have hpow2 : (2 : ℝ) ^ (1 - 1 / K) * (2 : ℝ) ^ (1 / K) = 2 := by
      rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
    have hfinal : s' * (2 : ℝ) ^ (1 / K) ≤
        ((2 : ℝ) ^ (1 - 1 / K) * s ^ (1 / K)) * (2 : ℝ) ^ (1 / K) := by
      calc s' * (2 : ℝ) ^ (1 / K)
          ≤ 2 * s ^ (1 / K) := hcross
        _ = ((2 : ℝ) ^ (1 - 1 / K) * (2 : ℝ) ^ (1 / K)) * s ^ (1 / K) := by rw [hpow2]
        _ = ((2 : ℝ) ^ (1 - 1 / K) * s ^ (1 / K)) * (2 : ℝ) ^ (1 / K) := by ring
    exact le_of_mul_le_mul_right hfinal (Real.rpow_pos_of_pos two_pos _)

end PaperLib.Complex.DiskSchwarzPick
