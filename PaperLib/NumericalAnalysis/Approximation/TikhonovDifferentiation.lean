module

public import PaperLib.NumericalAnalysis.Approximation.SmoothingSpline

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantitative Grid Transfer and 1D Interpolation Inequalities on $H^2(a, b; E)$

Quantitative uniform-grid transfer, one-dimensional Gagliardo--Nirenberg and Agmon interpolation
inequalities, and endpoint-vanishing integration by parts on the vector-valued interval Sobolev
space `SmoothingSpline.IntervalH2 a b E` taking values in a real Hilbert space $E$:

1. **Uniform partition `TikhonovDiff.uniformGrid`**:
   `(n + 1)`-point uniform grid $\mu_i = a + i (b - a) / n$ on $[a, b]$ with endpoint values,
   interval membership, strict monotonicity, and distinct-node existence for $n \ge 1$.
2. **Uniform-grid piecewise-linear $L^2$ transfer inequality**:
   `SmoothingSpline.IntervalH2.integral_eval_sq_le_uniformGrid` bounds the continuous $L^2$ energy
   $\int_a^b \|g(t)\|^2\,dt$ by $4(b - a)$ times the discrete grid sample average plus
   $\frac{1}{8}((b - a)/n)^4 \|g''\|_{L^2}^2$.
3. **Quantitative 1D Gagliardo--Nirenberg and Agmon inequalities**:
   `SmoothingSpline.IntervalH2.integral_deriv1_sq_le` bounds $\int_a^b \|g'(t)\|^2\,dt$ in terms
   of $\|g\|_{L^2}$ and $\|g''\|_{L^2}$, and `SmoothingSpline.IntervalH2.norm_deriv1_sq_le_agmon`
   bounds $\|g'(t)\|^2$ pointwise on $[a, b]$ via Fubini's theorem.
4. **Integration by parts with vanishing endpoint curvature**:
   `SmoothingSpline.IntervalH2.inner_deriv2_eq_neg_inner_deriv1` proves
   $\langle f'', g''\rangle_{L^2} = -\int_a^b \langle f_3(s), g'(s)\rangle\,ds$ whenever
   $f''(t) = \int_a^t f_3(s)\,ds$ a.e. and $\int_a^b f_3(s)\,ds = 0$.

## Main declarations

* `TikhonovDiff.uniformGrid`, `TikhonovDiff.uniformGrid_zero`, `TikhonovDiff.uniformGrid_last`,
  `TikhonovDiff.uniformGrid_mem_Icc`, `TikhonovDiff.uniformGrid_strictMono`,
  `TikhonovDiff.uniformGrid_exists_distinct`
* `SmoothingSpline.IntervalH2.integral_eval_sq_le_uniformGrid`
* `SmoothingSpline.IntervalH2.integral_deriv1_sq_le`
* `SmoothingSpline.IntervalH2.norm_deriv1_sq_le_agmon`
* `SmoothingSpline.IntervalH2.inner_deriv2_eq_neg_inner_deriv1`
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProductSpace ENNReal NNReal

/-! ### 1. Uniform Grid, Linear Interpolation Transfer, and 1D Interpolation Inequalities -/

namespace TikhonovDiff

/-- Uniform `(n + 1)`-point partition of `[a, b]`: `μ i = a + i * ((b - a) / n)`. -/
def uniformGrid (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  a + (i.val : ℝ) * ((b - a) / n)

theorem uniformGrid_def (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformGrid a b n i = a + (i.val : ℝ) * ((b - a) / n) := by rfl

@[simp, grind =]
theorem uniformGrid_zero (a b : ℝ) (n : ℕ) : uniformGrid a b n 0 = a := by
  simp [uniformGrid_def]

/-- Right endpoint identity `uniformGrid a b n (Fin.last n) = b` for `1 ≤ n`. -/
theorem uniformGrid_last (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    uniformGrid a b n (Fin.last n) = b := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uniformGrid_def, Fin.val_last]
  rw [mul_div_cancel₀ _ hn0, add_sub_cancel]

/-- Every node of `uniformGrid a b n` lies in `[a, b]` when `a ≤ b` and `1 ≤ n`. -/
theorem uniformGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    uniformGrid a b n i ∈ Icc a b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  have hi_le : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨?_, ?_⟩
  · rw [uniformGrid_def]
    linarith [mul_nonneg (Nat.cast_nonneg i.val) (div_nonneg hL hn_pos.le)]
  · rw [uniformGrid_def]
    have hmul : (i.val : ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) :=
      mul_le_mul_of_nonneg_right hi_le (div_nonneg hL hn_pos.le)
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    linarith

/-- `uniformGrid a b n` is strictly increasing when `a < b` and `1 ≤ n`. -/
theorem uniformGrid_strictMono {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (uniformGrid a b n) := by
  intro i j hij
  have hstep : 0 < (b - a) / n := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  rw [uniformGrid_def, uniformGrid_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep]

/-- For `a < b` and `1 ≤ n`, `uniformGrid a b n` contains at least two distinct nodes. -/
theorem uniformGrid_exists_distinct {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i j : Fin (n + 1), uniformGrid a b n i ≠ uniformGrid a b n j :=
  ⟨0, Fin.last n, (uniformGrid_strictMono hab hn (Fin.lt_def.mpr (by simp; omega))).ne⟩

end TikhonovDiff

namespace SmoothingSpline.IntervalH2

section CalculusHelpers

private lemma finiteMeasure_Ioc' (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma integrableOn_norm_deriv1_sq {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hab : a ≤ b) (g : IntervalH2 a b E) :
    IntegrableOn (fun t ↦ ‖g.deriv1 t‖ ^ 2) (Ioc a b) volume :=
  (((g.continuousOn_deriv1 hab).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_norm_eval_sq {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hab : a ≤ b) (g : IntervalH2 a b E) :
    IntegrableOn (fun t ↦ ‖g.eval t‖ ^ 2) (Ioc a b) volume :=
  (((g.continuousOn_eval hab).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_norm_deriv2_sq {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    (g : IntervalH2 a b E) :
    IntegrableOn (fun t ↦ ‖g.deriv2 t‖ ^ 2) (Ioc a b) volume :=
  (Lp.memLp g.deriv2).norm.integrable_sq

private lemma sq_setIntegral_le_volume_mul_setIntegral_sq {s : Set ℝ} (hs : MeasurableSet s)
    (hs_fin : volume s < ⊤) {φ : ℝ → ℝ} (hφ1 : IntegrableOn φ s volume)
    (hφ2 : IntegrableOn (fun t ↦ φ t ^ 2) s volume) :
    (∫ t in s, φ t) ^ 2 ≤ volume.real s * ∫ t in s, φ t ^ 2 := by
  by_cases hvol : volume.real s = 0
  · have hm : volume s = 0 := (measureReal_eq_zero_iff hs_fin.ne).mp hvol
    simp [hm]
  have hvol_pos : 0 < volume.real s :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol)
  set I1 := ∫ t in s, φ t
  set c := I1 / volume.real s
  have hnn : 0 ≤ ∫ t in s, (φ t - c) ^ 2 := setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hexp : ∫ t in s, (φ t - c) ^ 2 =
      (∫ t in s, φ t ^ 2) - 2 * c * I1 + c ^ 2 * volume.real s := by
    have heq : ∫ t in s, (φ t - c) ^ 2 =
        ∫ t in s, (φ t ^ 2 + (-(2 * c) * φ t + c ^ 2)) :=
      setIntegral_congr_fun hs fun t _ ↦ by ring
    have h23 : IntegrableOn (fun t ↦ -(2 * c) * φ t + c ^ 2) s volume :=
      (hφ1.const_mul (-(2 * c))).add (integrableOn_const (hs := hs_fin.ne))
    rw [heq, integral_add hφ2 h23,
      integral_add (hφ1.const_mul (-(2 * c))) (integrableOn_const (hs := hs_fin.ne)),
      MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul]
    simp only [I1, Measure.real]; ring
  rw [hexp] at hnn
  have hid : -2 * c * I1 + c ^ 2 * volume.real s = -(I1 ^ 2 / volume.real s) := by
    dsimp [c]; field_simp [hvol_pos.ne']; ring
  have hle : I1 ^ 2 / volume.real s ≤ ∫ t in s, φ t ^ 2 := by linarith
  exact (div_le_iff₀' hvol_pos).mp hle

private lemma sq_norm_convex_comb_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (u v : E) :
    ‖(1 - θ) • u + θ • v‖ ^ 2 ≤ (1 - θ) * ‖u‖ ^ 2 + θ * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real ((1 - θ) • u) (θ • v)
  have h2 : 2 * ⟪(1 - θ) • u, θ • v⟫_ℝ = 2 * θ * (1 - θ) * ⟪u, v⟫_ℝ := by
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hinner : 2 * ⟪u, v⟫_ℝ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    linarith [norm_sub_sq_real u v, sq_nonneg ‖u - v‖]
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
    Real.norm_of_nonneg hθ0, mul_pow, mul_pow]
  have hmul : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (sub_nonneg.mpr hθ1)
  nlinarith [mul_le_mul_of_nonneg_left hinner hmul]

private lemma sum_Ioc_partition {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → α}
    (hφ : IntervalIntegrable φ volume a b) :
    ∑ i : Fin n, ∫ t in TikhonovDiff.uniformGrid a b n i.castSucc..
        TikhonovDiff.uniformGrid a b n i.succ, φ t =
      ∫ t in a..b, φ t := by
  let μ := TikhonovDiff.uniformGrid a b n
  have hpart : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.range k, ∫ t in (a + (i : ℝ) * ((b - a) / n))..
          (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / n)), φ t =
        ∫ t in a..(a + (k : ℝ) * ((b - a) / n)), φ t := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      have hm1 : a + (k : ℝ) * ((b - a) / n) ∈ Icc a b :=
        TikhonovDiff.uniformGrid_mem_Icc hab hn ⟨k, by omega⟩
      have hm2 : a + ((k + 1 : ℕ) : ℝ) * ((b - a) / n) ∈ Icc a b :=
        TikhonovDiff.uniformGrid_mem_Icc hab hn ⟨k + 1, by omega⟩
      have hi1 : IntervalIntegrable φ volume a (a + (k : ℝ) * ((b - a) / n)) :=
        hφ.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hm1))
      have hi2 : IntervalIntegrable φ volume
          (a + (k : ℝ) * ((b - a) / n)) (a + ((k + 1 : ℕ) : ℝ) * ((b - a) / n)) := by
        refine hφ.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le]
        · exact Icc_subset_Icc hm1.1 hm2.2
        · have hstep : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
          push_cast; linarith
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hfin : ∑ i : Fin n, ∫ t in μ i.castSucc..μ i.succ, φ t =
      ∑ i ∈ Finset.range n, ∫ t in (a + (i : ℝ) * ((b - a) / n))..
        (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / n)), φ t := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ∫ t in (a + (i : ℝ) * ((b - a) / n))..
      (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / n)), φ t)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [μ, TikhonovDiff.uniformGrid_def, Fin.val_castSucc, Fin.val_succ]
  rw [hfin, hpart n le_rfl]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [mul_div_cancel₀ _ hn0]

private lemma norm_eval_sub_linearInterp_le {a b t₀ t₁ : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hab : a ≤ b) (ht₀ : a ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ b)
    (g : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    let h := t₁ - t₀
    let lin := ((t₁ - t) / h) • g.eval t₀ + ((t - t₀) / h) • g.eval t₁
    ‖g.eval t - lin‖ ≤
      ((t - t₀) * (t₁ - t) / h) * Real.sqrt h *
        Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2) := by
  intro h lin
  have hh_pos : 0 < h := sub_pos.mpr ht₀₁
  have hg1_int : IntervalIntegrable g.deriv1 volume a b := g.intervalIntegrable_deriv1 hab
  have hg1_sub {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      IntervalIntegrable g.deriv1 volume u v :=
    hg1_int.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))
  have ht_ab : t ∈ Icc a b := ⟨ht₀.trans ht.1, ht.2.trans ht₁⟩
  have ht₀_ab : t₀ ∈ Icc a b := ⟨ht₀, ht₀₁.le.trans ht₁⟩
  have ht₁_ab : t₁ ∈ Icc a b := ⟨ht₀.trans ht₀₁.le, ht₁⟩
  have hftc {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      g.eval v - g.eval u = ∫ r in u..v, g.deriv1 r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      ((g.continuousOn_eval hab).mono (Icc_subset_Icc hu.1 hv.2))
      (fun r hr ↦ g.hasDerivAt_eval hab ⟨hu.1.trans_lt hr.1, hr.2.trans_le hv.2⟩)
      (hg1_sub hu hv)).symm
  have h1 : g.eval t - g.eval t₀ = ∫ r in t₀..t, g.deriv1 r := hftc ht₀_ab ht_ab ht.1
  have h2 : g.eval t₁ - g.eval t = ∫ s in t..t₁, g.deriv1 s := hftc ht_ab ht₁_ab ht.2
  have hcoeff : (t₁ - t) / h + (t - t₀) / h = 1 := by
    dsimp [h]; field_simp [hh_pos.ne']; ring
  have herr_eq : g.eval t - lin =
      ((t₁ - t) / h) • (∫ r in t₀..t, g.deriv1 r) -
        ((t - t₀) / h) • (∫ s in t..t₁, g.deriv1 s) := by
    dsimp [lin]
    rw [← h1, ← h2]
    have hsplit : g.eval t = ((t₁ - t) / h + (t - t₀) / h) • g.eval t := by rw [hcoeff, one_smul]
    conv_lhs => rw [hsplit, add_smul]
    simp only [smul_sub]
    abel
  have hid : ((t₁ - t) • ∫ r in t₀..t, g.deriv1 r) - ((t - t₀) • ∫ s in t..t₁, g.deriv1 s) =
      ∫ r in t₀..t, ∫ s in t..t₁, (g.deriv1 r - g.deriv1 s) := by
    have hinner : ∀ r : ℝ, ∫ s in t..t₁, (g.deriv1 r - g.deriv1 s) =
        (t₁ - t) • g.deriv1 r - ∫ s in t..t₁, g.deriv1 s := fun r ↦ by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg1_sub ht_ab ht₁_ab),
        intervalIntegral.integral_const]
    simp_rw [hinner]
    have hsmul : IntervalIntegrable (fun r ↦ (t₁ - t) • g.deriv1 r) volume t₀ t :=
      (hg1_sub ht₀_ab ht_ab).smul (t₁ - t)
    rw [intervalIntegral.integral_sub hsmul intervalIntegrable_const,
      intervalIntegral.integral_smul, intervalIntegral.integral_const]
  have herr_dbl : g.eval t - lin =
      h⁻¹ • ∫ r in t₀..t, ∫ s in t..t₁, (g.deriv1 r - g.deriv1 s) := by
    rw [herr_eq, div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_sub, hid]
  have hg2_int_t01 : IntervalIntegrable g.deriv2 volume t₀ t₁ :=
    (g.intervalIntegrable_deriv2 hab).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le ht₀₁.le]; exact Icc_subset_Icc ht₀ ht₁)
  have hdiff_bound : ∀ r ∈ Icc t₀ t, ∀ s ∈ Icc t t₁,
      ‖g.deriv1 r - g.deriv1 s‖ ≤ Real.sqrt h * Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2) := by
    intro r hr s hs
    have hrs : r ≤ s := hr.2.trans hs.1
    have hr_ab : r ∈ Icc a b := ⟨ht₀.trans hr.1, hr.2.trans ht_ab.2⟩
    have hs_ab : s ∈ Icc a b := ⟨ht_ab.1.trans hs.1, hs.2.trans ht₁⟩
    have hdiff : g.deriv1 r - g.deriv1 s = -(∫ q in r..s, g.deriv2 q) := by
      rw [deriv1_def, deriv1_def]
      have hsub := intervalIntegral.integral_interval_sub_left
        (g.intervalIntegrable_deriv2_of_mem_Icc hab hs_ab)
        (g.intervalIntegrable_deriv2_of_mem_Icc hab hr_ab)
      rw [add_sub_add_left_eq_sub, ← neg_sub, hsub]
    have hnorm1 : ‖g.deriv1 r - g.deriv1 s‖ ≤ ∫ q in t₀..t₁, ‖g.deriv2 q‖ := by
      rw [hdiff, norm_neg]
      exact (intervalIntegral.norm_integral_le_integral_norm hrs).trans
        (intervalIntegral.integral_mono_interval hr.1 hrs (hs.2.trans le_rfl)
          (ae_of_all _ fun _ ↦ norm_nonneg _) hg2_int_t01.norm)
    have hcs : ∫ q in t₀..t₁, ‖g.deriv2 q‖ ≤
        Real.sqrt h * Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le ht₀₁.le]
      have h1 : IntegrableOn (fun q ↦ ‖g.deriv2 q‖) (Ioc t₀ t₁) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀₁.le).mp hg2_int_t01.norm
      have h2 : IntegrableOn (fun q ↦ ‖g.deriv2 q‖ ^ 2) (Ioc t₀ t₁) volume :=
        (integrableOn_norm_deriv2_sq g).mono_set (Ioc_subset_Ioc ht₀ ht₁)
      have hsq := sq_setIntegral_le_volume_mul_setIntegral_sq measurableSet_Ioc
        measure_Ioc_lt_top h1 h2
      rw [Real.volume_real_Ioc_of_le ht₀₁.le] at hsq
      have hsq2 : (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖) ^ 2 ≤
          (Real.sqrt h * Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hh_pos.le,
          Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
        exact hsq
      exact (sq_le_sq₀ (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
        (by positivity)).mp hsq2
    exact hnorm1.trans hcs
  set C := Real.sqrt h * Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2)
  have houter : ‖∫ r in t₀..t, ∫ s in t..t₁, (g.deriv1 r - g.deriv1 s)‖ ≤
      (t - t₀) * (t₁ - t) * C := by
    have hpt : ∀ r ∈ uIoc t₀ t, ‖∫ s in t..t₁, (g.deriv1 r - g.deriv1 s)‖ ≤ (t₁ - t) * C := by
      intro r hr
      rw [uIoc_of_le ht.1] at hr
      have hbd : ∀ s ∈ uIoc t t₁, ‖g.deriv1 r - g.deriv1 s‖ ≤ C := fun s hs ↦ by
        rw [uIoc_of_le ht.2] at hs
        exact hdiff_bound r ⟨hr.1.le, hr.2⟩ s ⟨hs.1.le, hs.2⟩
      simpa only [abs_of_nonneg (sub_nonneg.mpr ht.2), mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have h_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h_int
    exact h_int.trans_eq (by ring)
  rw [herr_dbl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  calc h⁻¹ * ‖∫ r in t₀..t, ∫ s in t..t₁, (g.deriv1 r - g.deriv1 s)‖
      ≤ h⁻¹ * ((t - t₀) * (t₁ - t) * C) :=
        mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hh_pos.le)
    _ = ((t - t₀) * (t₁ - t) / h) * Real.sqrt h *
          Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2) := by dsimp [C]; ring

/-- **Uniform-grid $L^2$ transfer inequality**: for any `g : IntervalH2 a b E` on `a < b` and any
`n ≥ 1`, the continuous `L²` energy `∫ t in Ioc a b, ‖g.eval t‖^2` is controlled by the discrete
grid sample average on `uniformGrid a b n` plus `((b - a)/n)^4 / 8 * ‖g.deriv2‖^2`. -/
theorem integral_eval_sq_le_uniformGrid {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    (g : IntervalH2 a b E) :
    ∫ t in Ioc a b, ‖g.eval t‖ ^ 2 ≤
      4 * (b - a) *
          ((∑ i : Fin (n + 1), ‖g.eval (TikhonovDiff.uniformGrid a b n i)‖ ^ 2) / (n + 1)) +
        ((b - a) / n) ^ 4 / 8 * ‖g.deriv2‖ ^ 2 := by
  let μ := TikhonovDiff.uniformGrid a b n
  set L := b - a
  set h := L / n
  have hL : 0 < L := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := div_pos hL hn_pos
  have hcell : ∀ i : Fin n, μ i.castSucc < μ i.succ := fun i ↦
    TikhonovDiff.uniformGrid_strictMono hab hn (Fin.castSucc_lt_succ (i := i))
  have hcell_len : ∀ i : Fin n, μ i.succ - μ i.castSucc = h := fun i ↦ by
    simp only [μ, TikhonovDiff.uniformGrid_def, Fin.val_castSucc, Fin.val_succ]; push_cast; ring
  have hcell_sub : ∀ i : Fin n, a ≤ μ i.castSucc ∧ μ i.succ ≤ b := fun i ↦
    ⟨(TikhonovDiff.uniformGrid_mem_Icc hab.le hn i.castSucc).1,
      (TikhonovDiff.uniformGrid_mem_Icc hab.le hn i.succ).2⟩
  have hg0_int : IntervalIntegrable (fun t ↦ ‖g.eval t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (integrableOn_norm_eval_sq hab.le g)
  have hg2_int : IntervalIntegrable (fun t ↦ ‖g.deriv2 t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (integrableOn_norm_deriv2_sq g)
  have hcell_bound : ∀ i : Fin n,
      ∫ t in μ i.castSucc..μ i.succ, ‖g.eval t‖ ^ 2 ≤
        h * (‖g.eval (μ i.castSucc)‖ ^ 2 + ‖g.eval (μ i.succ)‖ ^ 2) +
          (h ^ 4 / 8) * ∫ q in μ i.castSucc..μ i.succ, ‖g.deriv2 q‖ ^ 2 := by
    intro i
    set t₀ := μ i.castSucc
    set t₁ := μ i.succ
    have ht₀₁ : t₀ < t₁ := hcell i
    have ht_ab := hcell_sub i
    have hh_eq : t₁ - t₀ = h := hcell_len i
    let lin : ℝ → E := fun t ↦ ((t₁ - t) / h) • g.eval t₀ + ((t - t₀) / h) • g.eval t₁
    have hpt : ∀ t ∈ Ioc t₀ t₁, ‖g.eval t‖ ^ 2 ≤
        2 * (((t₁ - t) / h) * ‖g.eval t₀‖ ^ 2 + ((t - t₀) / h) * ‖g.eval t₁‖ ^ 2) +
          (h ^ 3 / 8) * ∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self ht
      have htri : ‖g.eval t‖ ^ 2 ≤ 2 * ‖lin t‖ ^ 2 + 2 * ‖g.eval t - lin t‖ ^ 2 := by
        have h1 : ‖g.eval t‖ ≤ ‖lin t‖ + ‖g.eval t - lin t‖ := by
          simpa using norm_add_le (lin t) (g.eval t - lin t)
        calc ‖g.eval t‖ ^ 2 ≤ (‖lin t‖ + ‖g.eval t - lin t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ 2 * ‖lin t‖ ^ 2 + 2 * ‖g.eval t - lin t‖ ^ 2 := by
              nlinarith [sq_nonneg (‖lin t‖ - ‖g.eval t - lin t‖)]
      have hθ0 : 0 ≤ (t - t₀) / h := div_nonneg (sub_nonneg.mpr ht_icc.1) hh_pos.le
      have hθ1 : (t - t₀) / h ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht_icc.2, hh_eq])
      have h1mθ : 1 - (t - t₀) / h = (t₁ - t) / h := by
        rw [← hh_eq]; field_simp [hh_pos.ne']; ring
      have hlin_sq : ‖lin t‖ ^ 2 ≤
          ((t₁ - t) / h) * ‖g.eval t₀‖ ^ 2 + ((t - t₀) / h) * ‖g.eval t₁‖ ^ 2 := by
        have hc := sq_norm_convex_comb_le hθ0 hθ1 (g.eval t₀) (g.eval t₁)
        rwa [h1mθ] at hc
      have herr := norm_eval_sub_linearInterp_le hab.le ht_ab.1 ht₀₁ ht_ab.2 g ht_icc
      rw [hh_eq] at herr
      have hquad : (t - t₀) * (t₁ - t) / h ≤ h / 4 := by
        rw [div_le_iff₀ hh_pos]
        have hsum : (t - t₀) + (t₁ - t) = h := by linarith [hh_eq]
        nlinarith [sq_nonneg ((t - t₀) - (t₁ - t))]
      have herr_sq : ‖g.eval t - lin t‖ ^ 2 ≤
          (h ^ 3 / 16) * ∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2 := by
        have hle : ‖g.eval t - lin t‖ ≤
            (h / 4) * Real.sqrt h * Real.sqrt (∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2) :=
          herr.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hquad (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hh_pos.le,
          Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)] at hsq
        nlinarith
      linarith
    have hcont_rhs : Continuous fun t ↦
        2 * (((t₁ - t) / h) * ‖g.eval t₀‖ ^ 2 + ((t - t₀) / h) * ‖g.eval t₁‖ ^ 2) +
          (h ^ 3 / 8) * ∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2 := by fun_prop
    have hint_lhs : IntervalIntegrable (fun t ↦ ‖g.eval t‖ ^ 2) volume t₀ t₁ :=
      hg0_int.mono_set
        (by rw [uIcc_of_le hab.le, uIcc_of_le ht₀₁.le]; exact Icc_subset_Icc ht_ab.1 ht_ab.2)
    rw [intervalIntegral.integral_of_le ht₀₁.le]
    have hm := setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀₁.le).mp hint_lhs)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀₁.le).mp
        (hcont_rhs.intervalIntegrable t₀ t₁)) measurableSet_Ioc hpt
    have heval_rhs : ∫ t in Ioc t₀ t₁,
        (2 * (((t₁ - t) / h) * ‖g.eval t₀‖ ^ 2 + ((t - t₀) / h) * ‖g.eval t₁‖ ^ 2) +
          (h ^ 3 / 8) * ∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2) =
        h * (‖g.eval t₀‖ ^ 2 + ‖g.eval t₁‖ ^ 2) +
          (h ^ 4 / 8) * ∫ q in t₀..t₁, ‖g.deriv2 q‖ ^ 2 := by
      set A := ‖g.eval t₀‖ ^ 2
      set B := ‖g.eval t₁‖ ^ 2
      set K := (h ^ 3 / 8) * ∫ q in Ioc t₀ t₁, ‖g.deriv2 q‖ ^ 2
      rw [← intervalIntegral.integral_of_le ht₀₁.le]
      have hd : ∀ x ∈ uIcc t₀ t₁, HasDerivAt
          (fun t ↦ -((t₁ - t) * (t₁ - t) / h) * A + ((t - t₀) * (t - t₀) / h) * B + K * (t - t₀))
          (2 * (((t₁ - x) / h) * A + ((x - t₀) / h) * B) + K) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t₁ - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub t₁
        have h2 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 x := by
          simpa using (hasDerivAt_id x).sub_const t₀
        have h1sq : HasDerivAt (fun t : ℝ ↦ (t₁ - t) * (t₁ - t))
            ((-1) * (t₁ - x) + (t₁ - x) * (-1)) x := h1.mul h1
        have h2sq : HasDerivAt (fun t : ℝ ↦ (t - t₀) * (t - t₀))
            (1 * (x - t₀) + (x - t₀) * 1) x := h2.mul h2
        convert (((h1sq.div_const h).neg.mul_const A).add
          ((h2sq.div_const h).mul_const B)).add (h2.const_mul K) using 1
        field_simp [hh_pos.ne']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_rhs.intervalIntegrable t₀ t₁)]
      dsimp [K]
      rw [← intervalIntegral.integral_of_le ht₀₁.le, hh_eq]
      field_simp [hh_pos.ne']; ring
    exact hm.trans_eq heval_rhs
  have hsum_cells : ∫ t in Ioc a b, ‖g.eval t‖ ^ 2 ≤
      h * ∑ i : Fin n, (‖g.eval (μ i.castSucc)‖ ^ 2 + ‖g.eval (μ i.succ)‖ ^ 2) +
        (h ^ 4 / 8) * ‖g.deriv2‖ ^ 2 := by
    calc ∫ t in Ioc a b, ‖g.eval t‖ ^ 2
        = ∫ t in a..b, ‖g.eval t‖ ^ 2 := (intervalIntegral.integral_of_le hab.le).symm
      _ = ∑ i : Fin n, ∫ t in μ i.castSucc..μ i.succ, ‖g.eval t‖ ^ 2 :=
          (sum_Ioc_partition hab.le hn hg0_int).symm
      _ ≤ ∑ i : Fin n, (h * (‖g.eval (μ i.castSucc)‖ ^ 2 + ‖g.eval (μ i.succ)‖ ^ 2) +
            (h ^ 4 / 8) * ∫ q in μ i.castSucc..μ i.succ, ‖g.deriv2 q‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcell_bound i
      _ = h * ∑ i : Fin n, (‖g.eval (μ i.castSucc)‖ ^ 2 + ‖g.eval (μ i.succ)‖ ^ 2) +
            (h ^ 4 / 8) * ∑ i : Fin n, ∫ q in μ i.castSucc..μ i.succ, ‖g.deriv2 q‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = h * ∑ i : Fin n, (‖g.eval (μ i.castSucc)‖ ^ 2 + ‖g.eval (μ i.succ)‖ ^ 2) +
            (h ^ 4 / 8) * ‖g.deriv2‖ ^ 2 := by
          rw [sum_Ioc_partition hab.le hn hg2_int, intervalIntegral.integral_of_le hab.le,
            ← g.norm_deriv2_sq_eq_integral]
  have hsum_nodes : ∑ i : Fin n, (‖g.eval (μ i.castSucc)‖ ^ 2 + ‖g.eval (μ i.succ)‖ ^ 2) ≤
      2 * ∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2 := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ‖g.eval (μ i.castSucc)‖ ^ 2 ≤
        ∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      linarith [sq_nonneg ‖g.eval (μ (Fin.last n))‖]
    have h2 : ∑ i : Fin n, ‖g.eval (μ i.succ)‖ ^ 2 ≤
        ∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2 := by
      rw [Fin.sum_univ_succ]
      linarith [sq_nonneg ‖g.eval (μ 0)‖]
    linarith
  have hgrid_scale : h * (2 * ∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2) ≤
      4 * L * ((∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2) / (n + 1)) := by
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hS : 0 ≤ ∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul : 2 * h * (n + 1) ≤ 4 * L := by
      dsimp [h]
      calc 2 * (L / n) * (n + 1) = 2 * L * ((n + 1) / n) := by ring
        _ ≤ 2 * L * 2 := by
            gcongr; exact (div_le_iff₀ hn_pos).mpr (by linarith)
        _ = 4 * L := by ring
    calc h * (2 * ∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2)
        = (2 * h * (n + 1)) * ((∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2) / (n + 1)) := by
          field_simp [hn1_pos.ne']
      _ ≤ (4 * L) * ((∑ j : Fin (n + 1), ‖g.eval (μ j)‖ ^ 2) / (n + 1)) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg hS hn1_pos.le)
  have hnodes' := mul_le_mul_of_nonneg_left hsum_nodes hh_pos.le
  dsimp only [μ] at hsum_cells hnodes' hgrid_scale
  linarith

private lemma continuousOn_shift_deriv2 {a b u v ℓ : ℝ} {E : Type*} [NormedAddCommGroup E]
    (hab : a ≤ b) (hℓ0 : 0 < ℓ) (hu : a ≤ u) (hv : v + ℓ ≤ b) (g : IntervalH2 a b E) :
    ContinuousOn (fun t ↦ ∫ q in t..(t + ℓ), ‖g.deriv2 q‖) (Icc u v) := by
  have hint_ab : IntegrableOn (fun q ↦ ‖g.deriv2 q‖) (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact IntegrableOn.congr_set_ae g.integrableOn_deriv2.norm Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun x ↦ ∫ q in a..x, ‖g.deriv2 q‖) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint_ab
  have heq : EqOn (fun t ↦ ∫ q in t..(t + ℓ), ‖g.deriv2 q‖)
      (fun t ↦ (∫ q in a..(t + ℓ), ‖g.deriv2 q‖) - ∫ q in a..t, ‖g.deriv2 q‖) (Icc u v) := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨hu.trans ht.1, ht.2.trans (by linarith)⟩
    have htl_ab : t + ℓ ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (intervalIntegral.integral_interval_sub_left
      ((g.intervalIntegrable_deriv2 hab).norm.mono_set
        (uIcc_subset_uIcc_left (Icc_subset_uIcc htl_ab)))
      ((g.intervalIntegrable_deriv2 hab).norm.mono_set
        (uIcc_subset_uIcc_left (Icc_subset_uIcc ht_ab)))).symm
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.sub ?_ (hprim.mono fun t ht ↦ ⟨hu.trans ht.1, ht.2.trans (by linarith)⟩)
  exact hprim.comp (by fun_prop : Continuous fun t : ℝ ↦ t + ℓ).continuousOn
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma integral_shift_deriv2_sq_le {a b u v ℓ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hab : a ≤ b) (hℓ0 : 0 < ℓ)
    (hu : a ≤ u) (hv : v + ℓ ≤ b) (g : IntervalH2 a b E) :
    ∫ t in Ioc u v, (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2 ≤ ℓ ^ 2 * ‖g.deriv2‖ ^ 2 := by
  have hpt : ∀ t ∈ Ioc u v,
      ENNReal.ofReal ((∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2) ≤
        ENNReal.ofReal ℓ *
          ∫⁻ q in Ioc a b,
            (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) := by
    intro t ht
    have ht_lo : a ≤ t := hu.trans ht.1.le
    have ht_hi : t + ℓ ≤ b := by linarith [ht.2, hv]
    have h1 : IntegrableOn (fun q ↦ ‖g.deriv2 q‖) (Ioc t (t + ℓ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        ((g.intervalIntegrable_deriv2 hab).norm.mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ht_lo ht_hi))
    have h2 : IntegrableOn (fun q ↦ ‖g.deriv2 q‖ ^ 2) (Ioc t (t + ℓ)) volume :=
      (integrableOn_norm_deriv2_sq g).mono_set (Ioc_subset_Ioc ht_lo ht_hi)
    have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq measurableSet_Ioc
      measure_Ioc_lt_top h1 h2
    rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left,
      ← intervalIntegral.integral_of_le (by linarith)] at hcs
    have hof : ENNReal.ofReal ((∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2) ≤
        ENNReal.ofReal ℓ * ENNReal.ofReal (∫ q in Ioc t (t + ℓ), ‖g.deriv2 q‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul hℓ0.le]
      exact ENNReal.ofReal_le_ofReal hcs
    have hlin : ENNReal.ofReal (∫ q in Ioc t (t + ℓ), ‖g.deriv2 q‖ ^ 2) =
        ∫⁻ q in Ioc a b,
          (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) := by
      rw [ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      congr 1; ext q
      by_cases hq : q ∈ Ioc t (t + ℓ)
      · have hq_ab : q ∈ Ioc a b := ⟨ht_lo.trans_lt hq.1, hq.2.trans ht_hi⟩
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq_ab]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq.1, hq.2⟩ h).symm
      · rw [Set.indicator_of_notMem hq]
        by_cases hq_ab : q ∈ Ioc a b
        · rw [Set.indicator_of_mem hq_ab]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2⟩ hq).symm
        · rw [Set.indicator_of_notMem hq_ab]
    rwa [hlin] at hof
  have hmeas_g2 : Measurable (fun q ↦ ENNReal.ofReal (‖g.deriv2 q‖ ^ 2)) :=
    ((Lp.stronglyMeasurable g.deriv2).norm.measurable.pow_const 2).ennreal_ofReal
  have hmeas_F : Measurable (fun p : ℝ × ℝ ↦
      if p.1 < p.2 ∧ p.2 ≤ p.1 + ℓ then ENNReal.ofReal (‖g.deriv2 p.2‖ ^ 2) else 0) :=
    Measurable.ite
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const)))
      (hmeas_g2.comp measurable_snd) measurable_const
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioc u v))
    (ν := volume.restrict (Ioc a b))
    (f := fun t q ↦ if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0)
    hmeas_F.aemeasurable
  have hinner_q : ∀ q : ℝ,
      (∫⁻ t in Ioc u v,
        if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) ≤
        ENNReal.ofReal ℓ * ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) := fun q ↦ by
    have hle : ∀ t,
        (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) ≤
          (Ico (q - ℓ) q).indicator (fun _ ↦ ENNReal.ofReal (‖g.deriv2 q‖ ^ 2)) t := by
      intro t
      split_ifs with h
      · have hmem : t ∈ Ico (q - ℓ) q := ⟨by linarith [h.2], h.1⟩
        rw [Set.indicator_of_mem hmem]
      · exact zero_le
    calc ∫⁻ t in Ioc u v,
          (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0)
        ≤ ∫⁻ t in Ioc u v,
            (Ico (q - ℓ) q).indicator (fun _ ↦ ENNReal.ofReal (‖g.deriv2 q‖ ^ 2)) t :=
          lintegral_mono hle
      _ ≤ ∫⁻ t, (Ico (q - ℓ) q).indicator (fun _ ↦ ENNReal.ofReal (‖g.deriv2 q‖ ^ 2)) t :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ℓ * ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) := by
          rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
            show q - (q - ℓ) = ℓ by ring, mul_comm]
  have hlin_bound : ∫⁻ t in Ioc u v, ENNReal.ofReal ((∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2) ≤
      ENNReal.ofReal (ℓ ^ 2 * ‖g.deriv2‖ ^ 2) := by
    calc ∫⁻ t in Ioc u v, ENNReal.ofReal ((∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2)
        ≤ ∫⁻ t in Ioc u v, ENNReal.ofReal ℓ *
            ∫⁻ q in Ioc a b,
              (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) :=
          setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ hpt)
      _ = ENNReal.ofReal ℓ * ∫⁻ t in Ioc u v,
            ∫⁻ q in Ioc a b,
              (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal ℓ * ∫⁻ q in Ioc a b,
            ∫⁻ t in Ioc u v,
              (if t < q ∧ q ≤ t + ℓ then ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) else 0) := by
          rw [hswap]
      _ ≤ ENNReal.ofReal ℓ *
            ∫⁻ q in Ioc a b, ENNReal.ofReal ℓ * ENNReal.ofReal (‖g.deriv2 q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (lintegral_mono hinner_q) zero_le
      _ = ENNReal.ofReal ℓ *
            (ENNReal.ofReal ℓ * ∫⁻ q in Ioc a b, ENNReal.ofReal (‖g.deriv2 q‖ ^ 2)) := by
          rw [lintegral_const_mul _ hmeas_g2]
      _ = ENNReal.ofReal (ℓ ^ 2 * ‖g.deriv2‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_deriv2_sq g)
            (ae_of_all _ fun _ ↦ sq_nonneg _), ← g.norm_deriv2_sq_eq_integral,
            ← mul_assoc, ← ENNReal.ofReal_mul hℓ0.le, ← sq,
            ← ENNReal.ofReal_mul (sq_nonneg ℓ)]
  have hint_sq : IntegrableOn (fun t ↦ (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2) (Ioc u v) volume :=
    (((continuousOn_shift_deriv2 hab hℓ0 hu hv g).pow 2).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact hlin_bound

private lemma integral_deriv1_sq_le_of_step {a b ℓ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a < b) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ (b - a) / 2) (g : IntervalH2 a b E) :
    ∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2 ≤
      (16 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) + 4 * ℓ ^ 2 * ‖g.deriv2‖ ^ 2 := by
  let c := (a + b) / 2
  have hc_eq : c = (a + b) / 2 := rfl
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have hg0_int : IntervalIntegrable (fun t ↦ ‖g.eval t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (integrableOn_norm_eval_sq hab.le g)
  have hg1_int : IntervalIntegrable (fun t ↦ ‖g.deriv1 t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (integrableOn_norm_deriv1_sq hab.le g)
  have hg1_ab := g.intervalIntegrable_deriv1 hab.le
  have hleft : ∫ t in Ioc a c, ‖g.deriv1 t‖ ^ 2 ≤
      (8 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) + 2 * ℓ ^ 2 * ‖g.deriv2‖ ^ 2 := by
    have hpt : ∀ t ∈ Ioc a c, ‖g.deriv1 t‖ ^ 2 ≤
        (4 / ℓ ^ 2) * (‖g.eval (t + ℓ)‖ ^ 2 + ‖g.eval t‖ ^ 2) +
          2 * (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hcb⟩
      have htl_icc : t + ℓ ∈ Icc a b := ⟨by linarith [ht.1], by dsimp [c] at ht; linarith [ht.2]⟩
      have hftc : g.eval (t + ℓ) - g.eval t = ∫ r in t..(t + ℓ), g.deriv1 r :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          ((g.continuousOn_eval hab.le).mono (Icc_subset_Icc ht_icc.1 htl_icc.2))
          (fun r hr ↦ g.hasDerivAt_eval hab.le ⟨ht_icc.1.trans_lt hr.1, hr.2.trans_le htl_icc.2⟩)
          (hg1_ab.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                               exact Icc_subset_Icc ht_icc.1 htl_icc.2))).symm
      have hdiff_id : g.eval (t + ℓ) - g.eval t - ℓ • g.deriv1 t =
          ∫ r in t..(t + ℓ), (g.deriv1 r - g.deriv1 t) := by
        rw [hftc, intervalIntegral.integral_sub
          (hg1_ab.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                               exact Icc_subset_Icc ht_icc.1 htl_icc.2))
          intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left]
      have hbd : ∀ r ∈ uIoc t (t + ℓ),
          ‖g.deriv1 r - g.deriv1 t‖ ≤ ∫ q in t..(t + ℓ), ‖g.deriv2 q‖ := by
        intro r hr
        rw [uIoc_of_le (by linarith)] at hr
        have hr_icc : r ∈ Icc a b := ⟨ht_icc.1.trans hr.1.le, hr.2.trans htl_icc.2⟩
        have hdiff_r : g.deriv1 r - g.deriv1 t = ∫ q in t..r, g.deriv2 q := by
          rw [deriv1_def, deriv1_def]
          have hsub := intervalIntegral.integral_interval_sub_left
            (g.intervalIntegrable_deriv2_of_mem_Icc hab.le hr_icc)
            (g.intervalIntegrable_deriv2_of_mem_Icc hab.le ht_icc)
          rw [add_sub_add_left_eq_sub, hsub]
        rw [hdiff_r]
        exact (intervalIntegral.norm_integral_le_integral_norm hr.1.le).trans
          (intervalIntegral.integral_mono_interval le_rfl hr.1.le hr.2
            (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((g.intervalIntegrable_deriv2 hab.le).norm.mono_set
              (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                  exact Icc_subset_Icc ht_icc.1 htl_icc.2)))
      have hint_norm : ‖∫ r in t..(t + ℓ), (g.deriv1 r - g.deriv1 t)‖ ≤
          ℓ * ∫ q in t..(t + ℓ), ‖g.deriv2 q‖ := by
        simpa only [abs_of_nonneg hℓ0.le, add_sub_cancel_left, mul_comm] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hℓ_mul : ℓ * ‖g.deriv1 t‖ ≤
          ‖g.eval (t + ℓ)‖ + ‖g.eval t‖ + ℓ * ∫ q in t..(t + ℓ), ‖g.deriv2 q‖ := by
        have hre : ℓ • g.deriv1 t =
            g.eval (t + ℓ) - g.eval t - ∫ r in t..(t + ℓ), (g.deriv1 r - g.deriv1 t) := by
          rw [← hdiff_id]; abel
        have h1 : ℓ * ‖g.deriv1 t‖ = ‖ℓ • g.deriv1 t‖ := by
          rw [norm_smul, Real.norm_of_nonneg hℓ0.le]
        rw [h1, hre]
        linarith [norm_sub_le (g.eval (t + ℓ) - g.eval t)
            (∫ r in t..(t + ℓ), (g.deriv1 r - g.deriv1 t)),
          norm_sub_le (g.eval (t + ℓ)) (g.eval t), hint_norm]
      have hnorm : ‖g.deriv1 t‖ ≤
          ℓ⁻¹ * (‖g.eval (t + ℓ)‖ + ‖g.eval t‖) + ∫ q in t..(t + ℓ), ‖g.deriv2 q‖ := by
        have hmul := mul_le_mul_of_nonneg_left hℓ_mul (inv_nonneg.mpr hℓ0.le)
        rw [← mul_assoc, inv_mul_cancel₀ hℓ0.ne', one_mul] at hmul
        linarith [show ℓ⁻¹ *
            (‖g.eval (t + ℓ)‖ + ‖g.eval t‖ + ℓ * ∫ q in t..(t + ℓ), ‖g.deriv2 q‖) =
          ℓ⁻¹ * (‖g.eval (t + ℓ)‖ + ‖g.eval t‖) + ∫ q in t..(t + ℓ), ‖g.deriv2 q‖ by
            field_simp [hℓ0.ne']]
      calc ‖g.deriv1 t‖ ^ 2
          ≤ (ℓ⁻¹ * (‖g.eval (t + ℓ)‖ + ‖g.eval t‖) + ∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ 2 * (ℓ⁻¹ * (‖g.eval (t + ℓ)‖ + ‖g.eval t‖)) ^ 2 +
              2 * (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2 := by
            nlinarith [sq_nonneg (ℓ⁻¹ * (‖g.eval (t + ℓ)‖ + ‖g.eval t‖) -
              ∫ q in t..(t + ℓ), ‖g.deriv2 q‖)]
        _ ≤ (4 / ℓ ^ 2) * (‖g.eval (t + ℓ)‖ ^ 2 + ‖g.eval t‖ ^ 2) +
              2 * (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2 := by
            have h2' : (‖g.eval (t + ℓ)‖ + ‖g.eval t‖) ^ 2 ≤
                2 * ‖g.eval (t + ℓ)‖ ^ 2 + 2 * ‖g.eval t‖ ^ 2 := by
              nlinarith [sq_nonneg (‖g.eval (t + ℓ)‖ - ‖g.eval t‖)]
            rw [mul_pow, inv_pow]
            have hmul := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 * (ℓ ^ 2)⁻¹)
            linarith [show 2 * (ℓ ^ 2)⁻¹ * (2 * ‖g.eval (t + ℓ)‖ ^ 2 + 2 * ‖g.eval t‖ ^ 2) =
              (4 / ℓ ^ 2) * (‖g.eval (t + ℓ)‖ ^ 2 + ‖g.eval t‖ ^ 2) by ring]
    have hi_lhs : IntegrableOn (fun t ↦ ‖g.deriv1 t‖ ^ 2) (Ioc a c) volume :=
      (integrableOn_norm_deriv1_sq hab.le g).mono_set (Ioc_subset_Ioc_right hcb)
    have hi_eval : IntegrableOn (fun t ↦ ‖g.eval t‖ ^ 2) (Ioc a c) volume :=
      (integrableOn_norm_eval_sq hab.le g).mono_set (Ioc_subset_Ioc_right hcb)
    have hi_eval_sh : IntegrableOn (fun t ↦ ‖g.eval (t + ℓ)‖ ^ 2) (Ioc a c) volume := by
      have hcont : ContinuousOn (fun t ↦ ‖g.eval (t + ℓ)‖ ^ 2) (Icc a c) :=
        ((g.continuousOn_eval hab.le).comp
          (by fun_prop : Continuous fun t : ℝ ↦ t + ℓ).continuousOn
          fun t ht ↦ ⟨by linarith [ht.1], by dsimp [c] at ht; linarith [ht.2]⟩).norm.pow 2
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi_sh2 : IntegrableOn (fun t ↦ (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2) (Ioc a c) volume :=
      (((continuousOn_shift_deriv2 hab.le hℓ0 le_rfl (by dsimp [c]; linarith) g).pow
        2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hi_sum : IntegrableOn (fun t ↦ ‖g.eval (t + ℓ)‖ ^ 2 + ‖g.eval t‖ ^ 2) (Ioc a c) volume :=
      hi_eval_sh.add hi_eval
    have hi_rhs : IntegrableOn (fun t ↦
        (4 / ℓ ^ 2) * (‖g.eval (t + ℓ)‖ ^ 2 + ‖g.eval t‖ ^ 2) +
          2 * (∫ q in t..(t + ℓ), ‖g.deriv2 q‖) ^ 2) (Ioc a c) volume :=
      (hi_sum.const_mul (4 / ℓ ^ 2)).add (hi_sh2.const_mul 2)
    have hm := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioc hpt
    rw [integral_add (hi_sum.const_mul _) (hi_sh2.const_mul 2),
      MeasureTheory.integral_const_mul, integral_add hi_eval_sh hi_eval,
      MeasureTheory.integral_const_mul] at hm
    have hsh_bound : ∫ t in Ioc a c, ‖g.eval (t + ℓ)‖ ^ 2 ≤ ∫ t in Ioc a b, ‖g.eval t‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_add_right (fun s ↦ ‖g.eval s‖ ^ 2) ℓ]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        (by linarith) (ae_of_all _ fun _ ↦ sq_nonneg _) hg0_int
    have h0_bound : ∫ t in Ioc a c, ‖g.eval t‖ ^ 2 ≤ ∫ t in Ioc a b, ‖g.eval t‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le hac, ← intervalIntegral.integral_of_le hab.le]
      exact intervalIntegral.integral_mono_interval le_rfl hac hcb
        (ae_of_all _ fun _ ↦ sq_nonneg _) hg0_int
    have h2_bound := integral_shift_deriv2_sq_le (v := c) hab.le hℓ0 le_rfl (by linarith) g
    have h48 : (4 / ℓ ^ 2) * ((∫ t in Ioc a b, ‖g.eval t‖ ^ 2) + ∫ t in Ioc a b, ‖g.eval t‖ ^ 2) =
        (8 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) := by ring
    nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4) (sq_nonneg ℓ)]
  have hright : ∫ t in Ioc c b, ‖g.deriv1 t‖ ^ 2 ≤
      (8 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) + 2 * ℓ ^ 2 * ‖g.deriv2‖ ^ 2 := by
    have hpt : ∀ t ∈ Ioc c b, ‖g.deriv1 t‖ ^ 2 ≤
        (4 / ℓ ^ 2) * (‖g.eval t‖ ^ 2 + ‖g.eval (t - ℓ)‖ ^ 2) +
          2 * (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Icc a b := ⟨hac.trans ht.1.le, ht.2⟩
      have htl_icc : t - ℓ ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hftc : g.eval t - g.eval (t - ℓ) = ∫ r in (t - ℓ)..t, g.deriv1 r :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          ((g.continuousOn_eval hab.le).mono (Icc_subset_Icc htl_icc.1 ht_icc.2))
          (fun r hr ↦ g.hasDerivAt_eval hab.le ⟨htl_icc.1.trans_lt hr.1, hr.2.trans_le ht_icc.2⟩)
          (hg1_ab.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                               exact Icc_subset_Icc htl_icc.1 ht_icc.2))).symm
      have hdiff_id : g.eval t - g.eval (t - ℓ) - ℓ • g.deriv1 t =
          ∫ r in (t - ℓ)..t, (g.deriv1 r - g.deriv1 t) := by
        rw [hftc, intervalIntegral.integral_sub
          (hg1_ab.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                               exact Icc_subset_Icc htl_icc.1 ht_icc.2))
          intervalIntegrable_const, intervalIntegral.integral_const, sub_sub_cancel]
      have hbd : ∀ r ∈ uIoc (t - ℓ) t,
          ‖g.deriv1 r - g.deriv1 t‖ ≤ ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖ := by
        intro r hr
        rw [uIoc_of_le (by linarith)] at hr
        have hr_icc : r ∈ Icc a b := ⟨htl_icc.1.trans hr.1.le, hr.2.trans ht_icc.2⟩
        have hdiff_r : g.deriv1 r - g.deriv1 t = -(∫ q in r..t, g.deriv2 q) := by
          rw [deriv1_def, deriv1_def]
          have hsub := intervalIntegral.integral_interval_sub_left
            (g.intervalIntegrable_deriv2_of_mem_Icc hab.le ht_icc)
            (g.intervalIntegrable_deriv2_of_mem_Icc hab.le hr_icc)
          rw [add_sub_add_left_eq_sub, ← neg_sub, hsub]
        rw [hdiff_r, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm hr.2).trans
          (intervalIntegral.integral_mono_interval hr.1.le hr.2 le_rfl
            (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((g.intervalIntegrable_deriv2 hab.le).norm.mono_set
              (by rw [uIcc_of_le hab.le, uIcc_of_le (by linarith)]
                  exact Icc_subset_Icc htl_icc.1 ht_icc.2)))
      have hint_norm : ‖∫ r in (t - ℓ)..t, (g.deriv1 r - g.deriv1 t)‖ ≤
          ℓ * ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖ := by
        simpa only [abs_of_nonneg hℓ0.le, sub_sub_cancel, mul_comm] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hℓ_mul : ℓ * ‖g.deriv1 t‖ ≤
          ‖g.eval t‖ + ‖g.eval (t - ℓ)‖ + ℓ * ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖ := by
        have hre : ℓ • g.deriv1 t =
            g.eval t - g.eval (t - ℓ) - ∫ r in (t - ℓ)..t, (g.deriv1 r - g.deriv1 t) := by
          rw [← hdiff_id]; abel
        have h1 : ℓ * ‖g.deriv1 t‖ = ‖ℓ • g.deriv1 t‖ := by
          rw [norm_smul, Real.norm_of_nonneg hℓ0.le]
        rw [h1, hre]
        linarith [norm_sub_le (g.eval t - g.eval (t - ℓ))
            (∫ r in (t - ℓ)..t, (g.deriv1 r - g.deriv1 t)),
          norm_sub_le (g.eval t) (g.eval (t - ℓ)), hint_norm]
      have hnorm : ‖g.deriv1 t‖ ≤
          ℓ⁻¹ * (‖g.eval t‖ + ‖g.eval (t - ℓ)‖) + ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖ := by
        have hmul := mul_le_mul_of_nonneg_left hℓ_mul (inv_nonneg.mpr hℓ0.le)
        rw [← mul_assoc, inv_mul_cancel₀ hℓ0.ne', one_mul] at hmul
        linarith [show ℓ⁻¹ *
            (‖g.eval t‖ + ‖g.eval (t - ℓ)‖ + ℓ * ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) =
          ℓ⁻¹ * (‖g.eval t‖ + ‖g.eval (t - ℓ)‖) + ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖ by
            field_simp [hℓ0.ne']]
      calc ‖g.deriv1 t‖ ^ 2
          ≤ (ℓ⁻¹ * (‖g.eval t‖ + ‖g.eval (t - ℓ)‖) + ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ 2 * (ℓ⁻¹ * (‖g.eval t‖ + ‖g.eval (t - ℓ)‖)) ^ 2 +
              2 * (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2 := by
            nlinarith [sq_nonneg (ℓ⁻¹ * (‖g.eval t‖ + ‖g.eval (t - ℓ)‖) -
              ∫ q in (t - ℓ)..t, ‖g.deriv2 q‖)]
        _ ≤ (4 / ℓ ^ 2) * (‖g.eval t‖ ^ 2 + ‖g.eval (t - ℓ)‖ ^ 2) +
              2 * (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2 := by
            have h2' : (‖g.eval t‖ + ‖g.eval (t - ℓ)‖) ^ 2 ≤
                2 * ‖g.eval t‖ ^ 2 + 2 * ‖g.eval (t - ℓ)‖ ^ 2 := by
              nlinarith [sq_nonneg (‖g.eval t‖ - ‖g.eval (t - ℓ)‖)]
            rw [mul_pow, inv_pow]
            have hmul := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 2 * (ℓ ^ 2)⁻¹)
            linarith [show 2 * (ℓ ^ 2)⁻¹ * (2 * ‖g.eval t‖ ^ 2 + 2 * ‖g.eval (t - ℓ)‖ ^ 2) =
              (4 / ℓ ^ 2) * (‖g.eval t‖ ^ 2 + ‖g.eval (t - ℓ)‖ ^ 2) by ring]
    have hi_lhs : IntegrableOn (fun t ↦ ‖g.deriv1 t‖ ^ 2) (Ioc c b) volume :=
      (integrableOn_norm_deriv1_sq hab.le g).mono_set (Ioc_subset_Ioc_left hac)
    have hi_eval : IntegrableOn (fun t ↦ ‖g.eval t‖ ^ 2) (Ioc c b) volume :=
      (integrableOn_norm_eval_sq hab.le g).mono_set (Ioc_subset_Ioc_left hac)
    have hi_eval_sh : IntegrableOn (fun t ↦ ‖g.eval (t - ℓ)‖ ^ 2) (Ioc c b) volume := by
      have hcont : ContinuousOn (fun t ↦ ‖g.eval (t - ℓ)‖ ^ 2) (Icc c b) :=
        ((g.continuousOn_eval hab.le).comp
          (by fun_prop : Continuous fun t : ℝ ↦ t - ℓ).continuousOn
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).norm.pow 2
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hcont_sh2 : ContinuousOn (fun t ↦ (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2) (Icc c b) := by
      have hc0 := (continuousOn_shift_deriv2 hab.le hℓ0 (u := c - ℓ) (v := b - ℓ)
        (by linarith) (by linarith) g).pow 2
      refine (hc0.comp (by fun_prop : Continuous fun t : ℝ ↦ t - ℓ).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t _ ↦ ?_
      dsimp; rw [sub_add_cancel]
    have hi_sh2 : IntegrableOn (fun t ↦ (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2) (Ioc c b) volume :=
      hcont_sh2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi_sum : IntegrableOn (fun t ↦ ‖g.eval t‖ ^ 2 + ‖g.eval (t - ℓ)‖ ^ 2) (Ioc c b) volume :=
      hi_eval.add hi_eval_sh
    have hi_rhs : IntegrableOn (fun t ↦
        (4 / ℓ ^ 2) * (‖g.eval t‖ ^ 2 + ‖g.eval (t - ℓ)‖ ^ 2) +
          2 * (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2) (Ioc c b) volume :=
      (hi_sum.const_mul (4 / ℓ ^ 2)).add (hi_sh2.const_mul 2)
    have hm := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioc hpt
    rw [integral_add (hi_sum.const_mul _) (hi_sh2.const_mul 2),
      MeasureTheory.integral_const_mul, integral_add hi_eval hi_eval_sh,
      MeasureTheory.integral_const_mul] at hm
    have hsh_bound : ∫ t in Ioc c b, ‖g.eval (t - ℓ)‖ ^ 2 ≤ ∫ t in Ioc a b, ‖g.eval t‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le hcb, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_comp_sub_right (fun s ↦ ‖g.eval s‖ ^ 2) ℓ]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        (by linarith) (ae_of_all _ fun _ ↦ sq_nonneg _) hg0_int
    have h0_bound : ∫ t in Ioc c b, ‖g.eval t‖ ^ 2 ≤ ∫ t in Ioc a b, ‖g.eval t‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le hcb, ← intervalIntegral.integral_of_le hab.le]
      exact intervalIntegral.integral_mono_interval hac hcb le_rfl
        (ae_of_all _ fun _ ↦ sq_nonneg _) hg0_int
    have h2_bound : ∫ t in Ioc c b, (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2 ≤
        ℓ ^ 2 * ‖g.deriv2‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le hcb,
        show (fun t ↦ (∫ q in (t - ℓ)..t, ‖g.deriv2 q‖) ^ 2) =
          fun t ↦ (fun s ↦ (∫ q in s..(s + ℓ), ‖g.deriv2 q‖) ^ 2) (t - ℓ) by
          ext t; dsimp; rw [sub_add_cancel],
        intervalIntegral.integral_comp_sub_right (fun s ↦ (∫ q in s..(s + ℓ), ‖g.deriv2 q‖) ^ 2) ℓ,
        intervalIntegral.integral_of_le (by linarith)]
      exact integral_shift_deriv2_sq_le hab.le hℓ0 (by linarith) (by linarith) g
    have h48 : (4 / ℓ ^ 2) * ((∫ t in Ioc a b, ‖g.eval t‖ ^ 2) + ∫ t in Ioc a b, ‖g.eval t‖ ^ 2) =
        (8 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) := by ring
    nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4) (sq_nonneg ℓ)]
  have hsplit : ∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2 =
      (∫ t in Ioc a c, ‖g.deriv1 t‖ ^ 2) + ∫ t in Ioc c b, ‖g.deriv1 t‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hac,
      ← intervalIntegral.integral_of_le hcb]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg1_int.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hac, hcb⟩)))
      (hg1_int.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hac, hcb⟩)))).symm
  have h816 : (8 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) +
      (8 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) =
      (16 / ℓ ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) := by ring
  linarith

/-- **Quantitative 1D Gagliardo--Nirenberg inequality on `[a, b]`**: for every
`g : IntervalH2 a b E` on `a < b`,
`∫ t in Ioc a b, ‖g.deriv1 t‖^2 ≤ 20 * √(∫ t in Ioc a b, ‖g.eval t‖^2) * ‖g.deriv2‖ +
64 / (b - a)^2 * (∫ t in Ioc a b, ‖g.eval t‖^2)`. -/
theorem integral_deriv1_sq_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a < b) (g : IntervalH2 a b E) :
    ∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2 ≤
      20 * Real.sqrt (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) * ‖g.deriv2‖ +
        (64 / (b - a) ^ 2) * (∫ t in Ioc a b, ‖g.eval t‖ ^ 2) := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  set I0 := ∫ t in Ioc a b, ‖g.eval t‖ ^ 2
  set I1 := ∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2
  set D2 := ‖g.deriv2‖
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hD2 : 0 ≤ D2 := norm_nonneg _
  by_cases hD0 : D2 = 0
  · have h := integral_deriv1_sq_le_of_step hab (by linarith : 0 < L / 2) le_rfl g
    have hD0' : ‖g.deriv2‖ = 0 := hD0
    rw [show (16 / (L / 2) ^ 2) = 64 / L ^ 2 by field_simp [hL.ne']; norm_num, hD0',
      zero_pow two_ne_zero, mul_zero, add_zero] at h
    simpa [I0, I1, D2, hD0] using h
  have hD_pos : 0 < D2 := lt_of_le_of_ne hD2 (Ne.symm hD0)
  by_cases hI00 : I0 = 0
  · have hI1_le : ∀ k : ℕ, I1 ≤ 4 * (min (L / 2) (1 / ((k : ℝ) + 1))) ^ 2 * D2 ^ 2 := fun k ↦ by
      have hℓ0 : 0 < min (L / 2) (1 / ((k : ℝ) + 1)) := lt_min (by linarith) (by positivity)
      have h := integral_deriv1_sq_le_of_step hab hℓ0 (min_le_left _ _) g
      simpa only [I0, hI00, mul_zero, zero_add] using h
    have htend : Tendsto (fun k : ℕ ↦ 4 * (min (L / 2) (1 / ((k : ℝ) + 1))) ^ 2 * D2 ^ 2)
        atTop (nhds 0) := by
      have ht1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht2 : Tendsto (fun k : ℕ ↦ min (L / 2) (1 / ((k : ℝ) + 1))) atTop
          (nhds (min (L / 2) 0)) := tendsto_const_nhds.min ht1
      rw [min_eq_right (by linarith)] at ht2
      simpa using ((ht2.pow 2).const_mul 4).mul_const (D2 ^ 2)
    have hI1_0 : I1 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall hI1_le)
    simpa [hI00] using hI1_0
  have hI0_pos : 0 < I0 := lt_of_le_of_ne hI0 (Ne.symm hI00)
  set r := Real.sqrt (Real.sqrt I0 / D2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hI0_pos) hD_pos)
  by_cases hr_le : r ≤ L / 2
  · have h := integral_deriv1_sq_le_of_step hab hr_pos hr_le g
    have hr2 : r ^ 2 = Real.sqrt I0 / D2 := Real.sq_sqrt (by positivity)
    have h1 : (16 / r ^ 2) * I0 = 16 * Real.sqrt I0 * D2 := by
      rw [hr2]
      have hs0 : Real.sqrt I0 ≠ 0 := (Real.sqrt_pos.mpr hI0_pos).ne'
      field_simp [hs0, hD_pos.ne']
      linarith [Real.sq_sqrt hI0]
    have h2 : 4 * r ^ 2 * D2 ^ 2 = 4 * Real.sqrt I0 * D2 := by
      rw [hr2]; field_simp [hD_pos.ne']
    rw [h1, h2] at h
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 64) (sq_nonneg L)]
  · push Not at hr_le
    have h := integral_deriv1_sq_le_of_step hab (by linarith : 0 < L / 2) le_rfl g
    have hL2 : (L / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hr_le.le 2
    rw [Real.sq_sqrt (by positivity)] at hL2
    have h2 : 4 * (L / 2) ^ 2 * D2 ^ 2 ≤ 4 * Real.sqrt I0 * D2 := by
      calc 4 * (L / 2) ^ 2 * D2 ^ 2 ≤ 4 * (Real.sqrt I0 / D2) * D2 ^ 2 := by gcongr
        _ = 4 * Real.sqrt I0 * D2 := by field_simp [hD_pos.ne']
    rw [show (16 / (L / 2) ^ 2) = 64 / L ^ 2 by field_simp [hL.ne']; norm_num] at h
    linarith [mul_nonneg (Real.sqrt_nonneg I0) hD2]

private lemma norm_deriv1_sq_sub_eq {a b s t : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a ≤ b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) (g : IntervalH2 a b E) :
    ‖g.deriv1 t‖ ^ 2 - ‖g.deriv1 s‖ ^ 2 = 2 * ∫ r in s..t, ⟪g.deriv1 r, g.deriv2 r⟫_ℝ := by
  have hdiff : g.deriv1 t - g.deriv1 s = ∫ r in s..t, g.deriv2 r := by
    rw [deriv1_def, deriv1_def]
    have hsub := intervalIntegral.integral_interval_sub_left
      (g.intervalIntegrable_deriv2_of_mem_Icc hab ht)
      (g.intervalIntegrable_deriv2_of_mem_Icc hab hs)
    rw [add_sub_add_left_eq_sub, hsub]
  have hg2_st : IntervalIntegrable g.deriv2 volume s t :=
    (g.intervalIntegrable_deriv2 hab).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2)
  have hg2_ioc : IntegrableOn g.deriv2 (Ioc s t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hg2_st
  have hg1_st : IntegrableOn g.deriv1 (Ioc s t) volume :=
    (((g.continuousOn_deriv1 hab).mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hsq_id : ‖g.deriv1 t‖ ^ 2 - ‖g.deriv1 s‖ ^ 2 =
      2 * ⟪g.deriv1 s, ∫ r in s..t, g.deriv2 r⟫_ℝ + ‖∫ r in s..t, g.deriv2 r‖ ^ 2 := by
    have hsum : g.deriv1 t = g.deriv1 s + ∫ r in s..t, g.deriv2 r := by rw [← hdiff]; abel
    rw [hsum, norm_add_sq_real]; ring
  have h1 : ⟪g.deriv1 s, ∫ r in s..t, g.deriv2 r⟫_ℝ = ∫ r in s..t, ⟪g.deriv1 s, g.deriv2 r⟫_ℝ := by
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ (g.deriv1 s)).intervalIntegral_comp_comm hg2_st).symm
  have hnorm_sq : ‖∫ r in s..t, g.deriv2 r‖ ^ 2 =
      ∫ r in Ioc s t, ∫ q in Ioc s t, ⟪g.deriv2 q, g.deriv2 r⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hst, ← real_inner_self_eq_norm_sq]
    have hpull1 : ⟪∫ r in Ioc s t, g.deriv2 r, ∫ x in Ioc s t, g.deriv2 x⟫_ℝ =
        ∫ q in Ioc s t, ⟪∫ r in Ioc s t, g.deriv2 r, g.deriv2 q⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ (∫ r in Ioc s t, g.deriv2 r)).integral_comp_comm hg2_ioc).symm
    rw [hpull1]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    have hpull2 : ⟪g.deriv2 q, ∫ r in Ioc s t, g.deriv2 r⟫_ℝ =
        ∫ r in Ioc s t, ⟪g.deriv2 q, g.deriv2 r⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ (g.deriv2 q)).integral_comp_comm hg2_ioc).symm
    rw [real_inner_comm, hpull2]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ real_inner_comm _ _)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ⟪g.deriv2 p.1, g.deriv2 p.2⟫_ℝ)
      ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) := by
    have hnorm_prod : Integrable (fun p : ℝ × ℝ ↦ ‖g.deriv2 p.1‖ * ‖g.deriv2 p.2‖)
        ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) :=
      (hg2_ioc.norm).mul_prod (hg2_ioc.norm)
    refine hnorm_prod.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hm : AEStronglyMeasurable (fun q ↦ g.deriv2 q) (volume.restrict (Ioc s t)) :=
        hg2_ioc.aestronglyMeasurable
      exact (hm.comp_fst).inner (hm.comp_snd)
    · rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (g.deriv2 p.1) (g.deriv2 p.2)
  have htri : ∫ r in Ioc s t, ∫ q in Ioc s t, ⟪g.deriv2 q, g.deriv2 r⟫_ℝ =
      2 * ∫ r in Ioc s t, ∫ q in Ioc s r, ⟪g.deriv2 q, g.deriv2 r⟫_ℝ := by
    let F : ℝ × ℝ → ℝ := fun p ↦ ⟪g.deriv2 p.1, g.deriv2 p.2⟫_ℝ
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then F p else 0
    let F₂ : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then F p else 0
    have hF₁_int : Integrable F₁ ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) :=
      hprod_int.indicator (measurableSet_le measurable_fst measurable_snd) |>.congr
        (ae_of_all _ fun p ↦ by
          by_cases h : p.1 ≤ p.2 <;> simp [F₁, F, Set.indicator, h])
    have hF₂_int : Integrable F₂ ((volume.restrict (Ioc s t)).prod (volume.restrict (Ioc s t))) :=
      hprod_int.indicator (measurableSet_lt measurable_snd measurable_fst) |>.congr
        (ae_of_all _ fun p ↦ by
          by_cases h : p.2 < p.1 <;> simp [F₂, F, Set.indicator, h])
    have hI₁_eq_I₂ : ∫ r in Ioc s t, ∫ q in Ioc s t, F₁ (q, r) =
        ∫ r in Ioc s t, ∫ q in Ioc s t, F₂ (q, r) := by
      have hswap : ∫ r in Ioc s t, ∫ q in Ioc s t, F₂ (q, r) =
          ∫ q in Ioc s t, ∫ r in Ioc s t, F₂ (q, r) :=
        (MeasureTheory.integral_integral_swap (f := fun q r ↦ F₂ (q, r)) hF₂_int).symm
      rw [hswap]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      have hdiff_ae : (fun r ↦ F₁ (r, q)) =ᵐ[volume.restrict (Ioc s t)] fun r ↦ F₂ (q, r) := by
        have hne : ∀ᵐ r ∂(volume.restrict (Ioc s t)), r ≠ q := by
          rw [ae_iff]; simp
        filter_upwards [hne] with r hr
        dsimp [F₁, F₂, F]
        rw [real_inner_comm]
        by_cases h : r < q
        · simp [h, h.le]
        · have h'' : ¬ r ≤ q := fun hle ↦ hr (hle.antisymm (le_of_not_gt h))
          simp [h, h'']
      exact MeasureTheory.integral_congr_ae hdiff_ae
    have hadd_prod : ∫ r in Ioc s t, ∫ q in Ioc s t, F (q, r) =
        (∫ r in Ioc s t, ∫ q in Ioc s t, F₁ (q, r)) +
          (∫ r in Ioc s t, ∫ q in Ioc s t, F₂ (q, r)) := by
      refine (MeasureTheory.integral_congr_ae ?_).trans
        (MeasureTheory.integral_add hF₁_int.integral_prod_right hF₂_int.integral_prod_right)
      filter_upwards [hF₁_int.prod_left_ae, hF₂_int.prod_left_ae] with r hr1 hr2
      have hsplit_q : ∀ q, F (q, r) = F₁ (q, r) + F₂ (q, r) := fun q ↦ by
        dsimp [F₁, F₂]; by_cases h : q ≤ r
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      simp_rw [hsplit_q]
      exact integral_add hr1 hr2
    have hF₁_ind : ∀ r ∈ Ioc s t,
        ∫ q in Ioc s t, F₁ (q, r) = ∫ q in Ioc s r, ⟪g.deriv2 q, g.deriv2 r⟫_ℝ := by
      intro r hr
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      by_cases hq : q ∈ Ioc s r
      · have hqt : q ∈ Ioc s t := ⟨hq.1, hq.2.trans hr.2⟩
        simp [F₁, F, hq, hqt, hq.2]
      · by_cases hqt : q ∈ Ioc s t
        · have hnot : ¬ q ≤ r := fun hle ↦ hq ⟨hqt.1, hle⟩
          simp [F₁, hq, hqt, hnot]
        · simp [hq, hqt]
    rw [hadd_prod, ← hI₁_eq_I₂, ← two_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc hF₁_ind
  have h2 : ∫ r in Ioc s t, ∫ q in Ioc s r, ⟪g.deriv2 q, g.deriv2 r⟫_ℝ =
      ∫ r in s..t, ⟪∫ q in s..r, g.deriv2 q, g.deriv2 r⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [intervalIntegral.integral_of_le hr.1.le, real_inner_comm]
    have hpull : ∫ q in Ioc s r, ⟪g.deriv2 r, g.deriv2 q⟫_ℝ =
        ⟪g.deriv2 r, ∫ q in Ioc s r, g.deriv2 q⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (g.deriv2 r)).integral_comp_comm (hg2_ioc.mono_set (Ioc_subset_Ioc_right hr.2))
    rw [← hpull]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun q ↦ real_inner_comm _ _)
  have hint_prod : IntervalIntegrable (fun r ↦ ⟪g.deriv1 r, g.deriv2 r⟫_ℝ) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hbd : IntegrableOn (fun r ↦ ‖g.deriv1 r‖ * ‖g.deriv2 r‖) (Ioc s t) volume := by
      have h1' : IntegrableOn (fun r ↦ ‖g.deriv1 r‖ ^ 2) (Ioc s t) volume :=
        (integrableOn_norm_deriv1_sq hab g).mono_set (Ioc_subset_Ioc hs.1 ht.2)
      have h2' : IntegrableOn (fun r ↦ ‖g.deriv2 r‖ ^ 2) (Ioc s t) volume :=
        (integrableOn_norm_deriv2_sq g).mono_set (Ioc_subset_Ioc hs.1 ht.2)
      have hsum : IntegrableOn (fun r ↦ (1 / 2 : ℝ) * (‖g.deriv1 r‖ ^ 2 + ‖g.deriv2 r‖ ^ 2))
          (Ioc s t) volume := (h1'.add h2').const_mul (1 / 2)
      refine Integrable.mono' hsum
        (hg1_st.aestronglyMeasurable.norm.mul hg2_ioc.aestronglyMeasurable.norm)
        (ae_of_all _ fun r ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖g.deriv1 r‖ - ‖g.deriv2 r‖)]
    exact Integrable.mono' hbd (hg1_st.aestronglyMeasurable.inner hg2_ioc.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (g.deriv1 r) (g.deriv2 r))
  have hg1_split : ∀ r ∈ uIoc s t,
      ⟪g.deriv1 r, g.deriv2 r⟫_ℝ =
        ⟪g.deriv1 s, g.deriv2 r⟫_ℝ + ⟪∫ q in s..r, g.deriv2 q, g.deriv2 r⟫_ℝ := by
    intro r hr
    rw [uIoc_of_le hst] at hr
    have hr_ab : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hdiff_r : g.deriv1 r = g.deriv1 s + ∫ q in s..r, g.deriv2 q := by
      rw [deriv1_def, deriv1_def]
      have hsub := intervalIntegral.integral_interval_sub_left
        (g.intervalIntegrable_deriv2_of_mem_Icc hab hr_ab)
        (g.intervalIntegrable_deriv2_of_mem_Icc hab hs)
      rw [← hsub]; abel
    rw [hdiff_r, inner_add_left]
  rw [hsq_id, h1, hnorm_sq, htri, h2]
  have hid_sum : ∫ r in s..t, ⟪g.deriv1 r, g.deriv2 r⟫_ℝ =
      (∫ r in s..t, ⟪g.deriv1 s, g.deriv2 r⟫_ℝ) +
        (∫ r in s..t, ⟪∫ q in s..r, g.deriv2 q, g.deriv2 r⟫_ℝ) := by
    have hint1 : IntervalIntegrable (fun r ↦ ⟪g.deriv1 s, g.deriv2 r⟫_ℝ) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
        ((innerSL ℝ (g.deriv1 s)).integrable_comp hg2_ioc)
    have hint2 : IntervalIntegrable (fun r ↦ ⟪∫ q in s..r, g.deriv2 q, g.deriv2 r⟫_ℝ)
        volume s t :=
      (hint_prod.sub hint1).congr (fun r hr ↦ by rw [hg1_split r hr]; ring)
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hg1_split)]
    exact intervalIntegral.integral_add hint1 hint2
  rw [hid_sum]; ring

/-- **Quantitative 1D Agmon inequality on `[a, b]`**: for any `g : IntervalH2 a b E` on `a < b` and
every `t ∈ [a, b]`,
`‖g.deriv1 t‖^2 ≤ (b - a)⁻¹ * ∫ r in Ioc a b, ‖g.deriv1 r‖^2 +
2 * √(∫ r in Ioc a b, ‖g.deriv1 r‖^2) * ‖g.deriv2‖`. -/
theorem norm_deriv1_sq_le_agmon {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a < b) (g : IntervalH2 a b E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖g.deriv1 t‖ ^ 2 ≤
      (b - a)⁻¹ * (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) +
        2 * Real.sqrt (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) * ‖g.deriv2‖ := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have h1 := integrableOn_norm_deriv1_sq hab.le g
  have h2 := integrableOn_norm_deriv2_sq g
  have hprod_int : IntegrableOn (fun r ↦ ‖g.deriv1 r‖ * ‖g.deriv2 r‖) (Ioc a b) volume := by
    have hsum : IntegrableOn (fun r ↦ (1 / 2 : ℝ) * (‖g.deriv1 r‖ ^ 2 + ‖g.deriv2 r‖ ^ 2))
        (Ioc a b) volume := (h1.add h2).const_mul (1 / 2)
    refine Integrable.mono' hsum
      (((((g.continuousOn_deriv1 hab.le).norm).aestronglyMeasurable measurableSet_Icc).mono_set
        Ioc_subset_Icc_self).mul (Lp.stronglyMeasurable g.deriv2).aestronglyMeasurable.norm)
      (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖g.deriv1 r‖ - ‖g.deriv2 r‖)]
  have hcs : ∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖ ≤
      Real.sqrt (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) * ‖g.deriv2‖ := by
    have hnn1 : 0 ≤ ∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖ :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq_le : (∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖) ^ 2 ≤
        (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) * ‖g.deriv2‖ ^ 2 := by
      rw [g.norm_deriv2_sq_eq_integral]
      by_cases hD0 : ∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2 = 0
      · have hae : ∀ᵐ r ∂(volume.restrict (Ioc a b)), ‖g.deriv2 r‖ = 0 := by
          have := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) h2).mp hD0
          filter_upwards [this] with r hr; simpa using hr
        have hz : ∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖ = 0 :=
          integral_eq_zero_of_ae (hae.mono fun r hr ↦ by simp [hr])
        rw [hz, zero_pow two_ne_zero, hD0, mul_zero]
      have hD_pos : 0 < ∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2 :=
        lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) (Ne.symm hD0)
      set α := (∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖) / ∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2
      have hquad : 0 ≤ ∫ r in Ioc a b, (‖g.deriv1 r‖ - α * ‖g.deriv2 r‖) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have hexp : ∫ r in Ioc a b, (‖g.deriv1 r‖ - α * ‖g.deriv2 r‖) ^ 2 =
          (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) -
            2 * α * (∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖) +
            α ^ 2 * (∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2) := by
        have heq : ∫ r in Ioc a b, (‖g.deriv1 r‖ - α * ‖g.deriv2 r‖) ^ 2 =
            ∫ r in Ioc a b,
              ((‖g.deriv1 r‖ ^ 2 - 2 * α * (‖g.deriv1 r‖ * ‖g.deriv2 r‖)) +
                α ^ 2 * ‖g.deriv2 r‖ ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
        have h12 : IntegrableOn
            (fun r ↦ ‖g.deriv1 r‖ ^ 2 - 2 * α * (‖g.deriv1 r‖ * ‖g.deriv2 r‖))
            (Ioc a b) volume := h1.sub (hprod_int.const_mul (2 * α))
        rw [heq, integral_add h12 (h2.const_mul (α ^ 2)),
          integral_sub h1 (hprod_int.const_mul (2 * α)), MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
      rw [hexp] at hquad
      have hid : -2 * α * (∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖) +
          α ^ 2 * (∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2) =
          -((∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖) ^ 2 /
            ∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2) := by
        dsimp [α]; field_simp [hD_pos.ne']; ring
      have hdiv : (∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖) ^ 2 /
          ∫ r in Ioc a b, ‖g.deriv2 r‖ ^ 2 ≤ ∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2 := by linarith
      exact (div_le_iff₀ hD_pos).mp hdiv
    refine (sq_le_sq₀ hnn1 (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
    exact hsq_le
  have hinner_sub_le : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      |∫ r in u..v, ⟪g.deriv1 r, g.deriv2 r⟫_ℝ| ≤ ∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖ := by
    intro u v hu hv huv
    rw [intervalIntegral.integral_of_le huv]
    have hnorm_le : |∫ r in Ioc u v, ⟪g.deriv1 r, g.deriv2 r⟫_ℝ| ≤
        ∫ r in Ioc u v, ‖g.deriv1 r‖ * ‖g.deriv2 r‖ := by
      have hi_uv : IntegrableOn (fun r ↦ ⟪g.deriv1 r, g.deriv2 r⟫_ℝ) (Ioc u v) volume :=
        Integrable.mono' (hprod_int.mono_set (Ioc_subset_Ioc hu.1 hv.2))
          (((((g.continuousOn_deriv1 hab.le).aestronglyMeasurable measurableSet_Icc).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2)))).inner
            ((Lp.stronglyMeasurable g.deriv2).aestronglyMeasurable.mono_set
              (Ioc_subset_Ioc hu.1 hv.2)))
          (ae_of_all _ fun r ↦ by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (g.deriv1 r) (g.deriv2 r))
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm
        (fun r : ℝ ↦ ⟪g.deriv1 r, g.deriv2 r⟫_ℝ)).trans ?_
      exact setIntegral_mono_on hi_uv.norm (hprod_int.mono_set (Ioc_subset_Ioc hu.1 hv.2))
        measurableSet_Ioc fun r _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (g.deriv1 r) (g.deriv2 r)
    exact hnorm_le.trans (setIntegral_mono_set hprod_int
      (ae_of_all _ fun r ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Filter.Eventually.of_forall (Ioc_subset_Ioc hu.1 hv.2)))
  have hpt : ∀ s ∈ Ioc a b, ‖g.deriv1 t‖ ^ 2 ≤
      ‖g.deriv1 s‖ ^ 2 + 2 * Real.sqrt (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) * ‖g.deriv2‖ := by
    intro s hs
    have hs_icc := Ioc_subset_Icc_self hs
    have hdiff_le : ‖g.deriv1 t‖ ^ 2 - ‖g.deriv1 s‖ ^ 2 ≤
        2 * ∫ r in Ioc a b, ‖g.deriv1 r‖ * ‖g.deriv2 r‖ := by
      rcases le_total s t with hst | hts
      · rw [norm_deriv1_sq_sub_eq hab.le hs_icc ht hst g]
        have h1' := (abs_le.mp (hinner_sub_le hs_icc ht hst)).2
        linarith
      · have hneg := norm_deriv1_sq_sub_eq hab.le ht hs_icc hts g
        have h1' := (abs_le.mp (hinner_sub_le ht hs_icc hts)).1
        linarith
    linarith
  have hint_const : IntegrableOn (fun _ ↦ ‖g.deriv1 t‖ ^ 2) (Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_rhs : IntegrableOn (fun s ↦
      ‖g.deriv1 s‖ ^ 2 + 2 * Real.sqrt (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) * ‖g.deriv2‖)
      (Ioc a b) volume :=
    h1.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hm := setIntegral_mono_on hint_const hint_rhs measurableSet_Ioc hpt
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
    integral_add h1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul] at hm
  have hmul : L * ‖g.deriv1 t‖ ^ 2 ≤
      (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) +
        L * (2 * Real.sqrt (∫ r in Ioc a b, ‖g.deriv1 r‖ ^ 2) * ‖g.deriv2‖) := hm
  have hdiv := div_le_div_of_nonneg_right hmul hL.le
  rw [mul_div_cancel_left₀ _ hL.ne', add_div, mul_div_cancel_left₀ _ hL.ne', div_eq_inv_mul]
    at hdiv
  exact hdiv

/-- **Integration by parts on `[a, b]` with vanishing endpoint curvature**: if `f3 ∈ L²(a, b; E)`
has zero integral `∫ s in a..b, f3 s = 0` and `f.deriv2 t = ∫ s in a..t, f3 s` a.e. on `(a, b]`,
then for every `g : IntervalH2 a b E`,
`⟪f.deriv2, g.deriv2⟫_ℝ = - ∫ s in Ioc a b, ⟪f3 s, g.deriv1 s⟫_ℝ`. -/
theorem inner_deriv2_eq_neg_inner_deriv1 {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a < b)
    {f3 : Lp E 2 (volume.restrict (Ioc a b))} (hbc : ∫ s in a..b, f3 s = 0)
    (f g : IntervalH2 a b E)
    (hf2 : ∀ᵐ t ∂(volume.restrict (Ioc a b)), f.deriv2 t = ∫ s in a..t, f3 s) :
    ⟪f.deriv2, g.deriv2⟫_ℝ = - ∫ s in Ioc a b, ⟪f3 s, g.deriv1 s⟫_ℝ := by
  have hf3_ioc : IntegrableOn f3 (Ioc a b) volume := (Lp.memLp f3).integrable one_le_two
  have hg2_ioc : IntegrableOn g.deriv2 (Ioc a b) volume := g.integrableOn_deriv2
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ⟪f3 p.1, g.deriv2 p.2⟫_ℝ)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have hbd : Integrable (fun p : ℝ × ℝ ↦ ‖f3 p.1‖ * ‖g.deriv2 p.2‖)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
      hf3_ioc.norm.mul_prod hg2_ioc.norm
    refine hbd.mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact ((Lp.stronglyMeasurable f3).aestronglyMeasurable.comp_fst).inner
        ((Lp.stronglyMeasurable g.deriv2).aestronglyMeasurable.comp_snd)
    · rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f3 p.1) (g.deriv2 p.2)
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then ⟪f3 p.1, g.deriv2 p.2⟫_ℝ else 0
  have hF_int : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    hprod_int.indicator (measurableSet_le measurable_fst measurable_snd) |>.congr
      (ae_of_all _ fun p ↦ by
        by_cases h : p.1 ≤ p.2 <;> simp [F, Set.indicator, h])
  have hinner_lhs : ⟪f.deriv2, g.deriv2⟫_ℝ =
      ∫ t in Ioc a b, ∫ s in Ioc a b, F (s, t) := by
    rw [L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hf2] with t ht hft
    rw [hft, intervalIntegral.integral_of_le ht.1.le, real_inner_comm]
    have hpull : ⟪g.deriv2 t, ∫ s in Ioc a t, f3 s⟫_ℝ = ∫ s in Ioc a t, ⟪g.deriv2 t, f3 s⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ (g.deriv2 t)).integral_comp_comm
          (hf3_ioc.mono_set (Ioc_subset_Ioc_right ht.2))).symm
    rw [hpull]
    simp_rw [real_inner_comm]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hs : s ∈ Ioc a t
    · have hs_ab : s ∈ Ioc a b := ⟨hs.1, hs.2.trans ht.2⟩
      simp [F, hs, hs_ab, hs.2]
    · by_cases hs_ab : s ∈ Ioc a b
      · have hnot : ¬ s ≤ t := fun hle ↦ hs ⟨hs_ab.1, hle⟩
        simp [F, hs, hs_ab, hnot]
      · simp [hs, hs_ab]
  have hswap : ∫ t in Ioc a b, ∫ s in Ioc a b, F (s, t) =
      ∫ s in Ioc a b, ∫ t in Ioc a b, F (s, t) :=
    (MeasureTheory.integral_integral_swap (f := fun s t ↦ F (s, t)) hF_int).symm
  have hpt : ∀ s ∈ Ioc a b, ∫ t in Ioc a b, F (s, t) =
      ⟪f3 s, g.deriv1 b⟫_ℝ - ⟪f3 s, g.deriv1 s⟫_ℝ := fun s hs ↦ by
    have hsub : ∫ t in Ioc a b, F (s, t) = ∫ t in Ioc s b, ⟪f3 s, g.deriv2 t⟫_ℝ := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      have hne : ∀ᵐ t ∂volume, t ≠ s := by rw [ae_iff]; simp
      refine MeasureTheory.integral_congr_ae (hne.mono fun t ht ↦ ?_)
      by_cases h1 : t ∈ Ioc a b
      · by_cases h2 : t ∈ Ioc s b
        · simp [F, h1, h2, h2.1.le]
        · have hnot : ¬ s ≤ t := fun hle ↦ h2 ⟨lt_of_le_of_ne hle ht.symm, h1.2⟩
          simp [F, h1, h2, hnot]
      · by_cases h2 : t ∈ Ioc s b
        · exfalso; exact h1 ⟨hs.1.trans h2.1, h2.2⟩
        · simp [h1, h2]
    have hg2_sb : g.deriv1 b - g.deriv1 s = ∫ t in s..b, g.deriv2 t := by
      rw [deriv1_def, deriv1_def]
      have hsub' := intervalIntegral.integral_interval_sub_left
        (g.intervalIntegrable_deriv2_of_mem_Icc hab.le ⟨hab.le, le_rfl⟩)
        (g.intervalIntegrable_deriv2_of_mem_Icc hab.le (Ioc_subset_Icc_self hs))
      rw [add_sub_add_left_eq_sub, hsub']
    have hpull : ∫ t in s..b, ⟪f3 s, g.deriv2 t⟫_ℝ = ⟪f3 s, ∫ t in s..b, g.deriv2 t⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (f3 s)).intervalIntegral_comp_comm
          ((g.intervalIntegrable_deriv2 hab.le).mono_set
            (by rw [uIcc_of_le hab.le, uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1.le le_rfl))
    rw [hsub, ← intervalIntegral.integral_of_le hs.2, hpull, ← hg2_sb, inner_sub_right]
  have h1_int : IntegrableOn (fun s ↦ ⟪f3 s, g.deriv1 b⟫_ℝ) (Ioc a b) volume :=
    ((innerSL ℝ (g.deriv1 b)).integrable_comp hf3_ioc).congr
      (ae_of_all _ fun s ↦ real_inner_comm _ _)
  have h2_int : IntegrableOn (fun s ↦ ⟪f3 s, g.deriv1 s⟫_ℝ) (Ioc a b) volume := by
    have hbd : IntegrableOn (fun s ↦ ‖f3 s‖ * ‖g.deriv1 s‖) (Ioc a b) volume := by
      have hsum : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (‖f3 s‖ ^ 2 + ‖g.deriv1 s‖ ^ 2))
          (Ioc a b) volume :=
        (((Lp.memLp f3).norm.integrable_sq).add (integrableOn_norm_deriv1_sq hab.le g)).const_mul
          (1 / 2)
      refine Integrable.mono' hsum
        ((Lp.stronglyMeasurable f3).aestronglyMeasurable.norm.mul
          ((((g.continuousOn_deriv1 hab.le).norm).aestronglyMeasurable measurableSet_Icc).mono_set
            Ioc_subset_Icc_self))
        (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖f3 s‖ - ‖g.deriv1 s‖)]
    exact Integrable.mono' hbd
      ((Lp.stronglyMeasurable f3).aestronglyMeasurable.inner
        (((g.continuousOn_deriv1 hab.le).aestronglyMeasurable measurableSet_Icc).mono_set
          Ioc_subset_Icc_self))
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (f3 s) (g.deriv1 s))
  have hint_sub : ∫ s in Ioc a b, ∫ t in Ioc a b, F (s, t) =
      (∫ s in Ioc a b, ⟪f3 s, g.deriv1 b⟫_ℝ) - ∫ s in Ioc a b, ⟪f3 s, g.deriv1 s⟫_ℝ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_sub h1_int h2_int]
  have hzero : ∫ s in Ioc a b, ⟪f3 s, g.deriv1 b⟫_ℝ = 0 := by
    have heq : ∫ s in Ioc a b, ⟪f3 s, g.deriv1 b⟫_ℝ = ⟪∫ s in a..b, f3 s, g.deriv1 b⟫_ℝ := by
      rw [intervalIntegral.integral_of_le hab.le, real_inner_comm]
      have hpull : ∫ s in Ioc a b, ⟪g.deriv1 b, f3 s⟫_ℝ =
          ⟪g.deriv1 b, ∫ s in Ioc a b, f3 s⟫_ℝ := by
        simpa only [innerSL_apply_apply] using
          (innerSL ℝ (g.deriv1 b)).integral_comp_comm hf3_ioc
      rw [← hpull]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ real_inner_comm _ _)
    rw [heq, hbc, inner_zero_left]
  rw [hinner_lhs, hswap, hint_sub, hzero, zero_sub]

end CalculusHelpers

end SmoothingSpline.IntervalH2
