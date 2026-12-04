module

public import PaperLib.Probability.ParabolicSPDE.SuperprocessCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Dyadic Grids, Continuous-Path Doob Maximal Inequality, and Stopped Quadratic Variation

This helper module provides reusable analytical and probabilistic tools for dyadic approximations
along continuous-path `L²` martingales:

* Elementary second- and third-order Taylor bounds for `x ↦ exp (-x)` on `[0, ∞)`:
  `abs_exp_neg_sub_linear_le`, `abs_exp_neg_sub_quad_le`.
* Dyadic grid points `dyadicPt` on `[a, b]`, dyadic partitioning of `nnvolume` integrals
  (`setIntegral_Ioc_dyadic_sum`), and modulus convergence (`tendsto_sup'_abs_sub_dyadicPt`).
* Continuous-path Doob `L²` maximal inequality (`dyadicSup`, `lintegral_sq_dyadicSup_le`).
* Uniform `L²` bound on stopped discrete quadratic variation (`integral_sq_stopped_sum_sq_le`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section DyadicTools

/-- Elementary second-order Taylor remainder bound for `x ↦ exp (-x)` on `[0, ∞)`. -/
lemma abs_exp_neg_sub_linear_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y) - Real.exp (-x) + Real.exp (-x) * (y - x)| ≤ (1 / 2 : ℝ) * (y - x) ^ 2 := by
  by_cases hxy : x ≤ y
  · set t := y - x
    have ht : 0 ≤ t := sub_nonneg.mpr hxy
    have hrew : Real.exp (-y) - Real.exp (-x) + Real.exp (-x) * (y - x) =
        Real.exp (-x) * (Real.exp (-t) - 1 + t) := by
      have : -y = -x + -t := by simp [t]; ring
      rw [this, Real.exp_add]; ring
    have h1 : 0 ≤ Real.exp (-t) - 1 + t := by
      have := Real.add_one_le_exp (-t); linarith
    have h2 : Real.exp (-t) - 1 + t ≤ (1 / 2 : ℝ) * t ^ 2 := by
      let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - (Real.exp (-s) - 1 + s)
      have hderiv : ∀ s ∈ Icc 0 t, 0 ≤ deriv φ s := by
        intro s _
        have hd : HasDerivAt φ (Real.exp (-s) - 1 + s) s := by
          have h1' : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) s s := by
            simpa using ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ))
          have h2' : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1 + s) (-Real.exp (-s) + 1) s := by
            have ha : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
              simpa using (hasDerivAt_neg s).exp
            exact (ha.sub_const (1 : ℝ)).add (hasDerivAt_id s)
          convert h1'.sub h2' using 1; ring
        rw [hd.deriv]
        have := Real.add_one_le_exp (-s); linarith
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (by fun_prop : Continuous φ).continuousOn
        (by fun_prop : Differentiable ℝ φ).differentiableOn
        (fun s hs ↦ hderiv s (interior_subset hs))
      have := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      simp only [φ, neg_zero, Real.exp_zero] at this; norm_num at this; linarith
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1]
    have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-x) * (Real.exp (-t) - 1 + t)
        ≤ 1 * ((1 / 2 : ℝ) * t ^ 2) := mul_le_mul hex h2 h1 zero_le_one
      _ = (1 / 2 : ℝ) * (y - x) ^ 2 := by simp [t]
  · set s := x - y
    have hs : 0 ≤ s := by linarith
    have hrew : Real.exp (-y) - Real.exp (-x) + Real.exp (-x) * (y - x) =
        Real.exp (-y) * (1 - Real.exp (-s) * (1 + s)) := by
      have : -x = -y + -s := by simp [s]; ring
      rw [this, Real.exp_add]; ring
    let ψ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-u) * (1 + u)
    have hψ_deriv : ∀ u, HasDerivAt ψ (Real.exp (-u) * u) u := fun u ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
      convert (hasDerivAt_const u (1 : ℝ)).sub (h1.mul h2) using 1; ring
    have h1 : 0 ≤ ψ s := by
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (by fun_prop : Continuous ψ).continuousOn
        (fun u _ ↦ (hψ_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hψ_deriv u).deriv]
          exact mul_nonneg (Real.exp_pos _).le hu.1.le)
      have := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
      simpa [ψ] using this
    have h2 : ψ s ≤ (1 / 2 : ℝ) * s ^ 2 := by
      let χ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 - ψ u
      have hχ_deriv : ∀ u, HasDerivAt χ (u * (1 - Real.exp (-u))) u := fun u ↦ by
        have ha : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) u u := by
          simpa using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
        convert ha.sub (hψ_deriv u) using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (by fun_prop : Continuous χ).continuousOn
        (fun u _ ↦ (hχ_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hχ_deriv u).deriv]
          exact mul_nonneg hu.1.le
            (by linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -u ≤ 0)]))
      have := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
      simp only [χ, ψ, neg_zero, Real.exp_zero] at this; norm_num at this; linarith
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1]
    have hey : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-y) * ψ s
        ≤ 1 * ((1 / 2 : ℝ) * s ^ 2) := mul_le_mul hey h2 h1 zero_le_one
      _ = (1 / 2 : ℝ) * (y - x) ^ 2 := by simp [s]; ring

/-- Elementary third-order Taylor remainder bound for `x ↦ exp (-x)` on `[0, ∞)`. -/
lemma abs_exp_neg_sub_quad_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-y) - Real.exp (-x) + Real.exp (-x) * (y - x) -
      (1 / 2 : ℝ) * Real.exp (-x) * (y - x) ^ 2| ≤ (1 / 6 : ℝ) * |y - x| ^ 3 := by
  by_cases hxy : x ≤ y
  · set t := y - x
    have ht : 0 ≤ t := sub_nonneg.mpr hxy
    have hrew : Real.exp (-y) - Real.exp (-x) + Real.exp (-x) * (y - x) -
        (1 / 2 : ℝ) * Real.exp (-x) * (y - x) ^ 2 =
        Real.exp (-x) * (Real.exp (-t) - 1 + t - (1 / 2 : ℝ) * t ^ 2) := by
      have : -y = -x + -t := by simp [t]; ring
      rw [this, Real.exp_add]; ring
    let g2 : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2 - (Real.exp (-u) - 1 + u)
    have hg2_nn : ∀ u ≥ 0, 0 ≤ g2 u := fun u hu ↦ by
      have h := abs_exp_neg_sub_linear_le (x := 0) (y := u) le_rfl hu
      simp only [neg_zero, Real.exp_zero, sub_zero, one_mul] at h
      dsimp only [g2]; linarith [(abs_le.mp h).2]
    have h3 : g2 t ≤ (1 / 6 : ℝ) * t ^ 3 := by
      let φ : ℝ → ℝ := fun u ↦ (1 / 6 : ℝ) * u ^ 3 - g2 u
      have hderiv : ∀ u, HasDerivAt φ (g2 u) u := fun u ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 3) ((1 / 2 : ℝ) * u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).const_mul (1 / 6 : ℝ) using 1; ring
        have h2 : HasDerivAt g2 (Real.exp (-u) - 1 + u) u := by
          have ha : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) u u := by
            simpa using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
          have hb : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) - 1 + u) (-Real.exp (-u) + 1) u := by
            have hbe : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
              simpa using (hasDerivAt_neg u).exp
            exact (hbe.sub_const (1 : ℝ)).add (hasDerivAt_id u)
          convert ha.sub hb using 1; ring
        convert h1.sub h2 using 1
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (by fun_prop : Continuous φ).continuousOn
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hderiv u).deriv]
          exact hg2_nn u hu.1.le)
      have := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      simp only [φ, g2, neg_zero, Real.exp_zero] at this; norm_num at this
      dsimp only [g2]; linarith
    have habs : |Real.exp (-t) - 1 + t - (1 / 2 : ℝ) * t ^ 2| = g2 t := by
      have : Real.exp (-t) - 1 + t - (1 / 2 : ℝ) * t ^ 2 = -g2 t := by dsimp only [g2]; ring
      rw [this, abs_neg, abs_of_nonneg (hg2_nn t ht)]
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _), habs, abs_of_nonneg ht]
    have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-x) * g2 t
        ≤ 1 * ((1 / 6 : ℝ) * t ^ 3) := mul_le_mul hex h3 (hg2_nn t ht) zero_le_one
      _ = (1 / 6 : ℝ) * t ^ 3 := one_mul _
  · set s := x - y
    have hs : 0 ≤ s := by linarith
    have hrew : Real.exp (-y) - Real.exp (-x) + Real.exp (-x) * (y - x) -
        (1 / 2 : ℝ) * Real.exp (-x) * (y - x) ^ 2 =
        Real.exp (-y) * (1 - Real.exp (-s) * (1 + s + (1 / 2 : ℝ) * s ^ 2)) := by
      have : -x = -y + -s := by simp [s]; ring
      rw [this, Real.exp_add]; ring
    let ψ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-u) * (1 + u + (1 / 2 : ℝ) * u ^ 2)
    have hψ_deriv : ∀ u, HasDerivAt ψ ((1 / 2 : ℝ) * Real.exp (-u) * u ^ 2) u := fun u ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u + (1 / 2 : ℝ) * u ^ 2) (1 + u) u := by
        have ha : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) u u := by
          simpa using (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
        exact ((hasDerivAt_id u).const_add (1 : ℝ)).add ha
      convert (hasDerivAt_const u (1 : ℝ)).sub (h1.mul h2) using 1; ring
    have h1 : 0 ≤ ψ s := by
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (by fun_prop : Continuous ψ).continuousOn
        (fun u _ ↦ (hψ_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by rw [(hψ_deriv u).deriv]; positivity)
      have := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
      simpa [ψ] using this
    have h2 : ψ s ≤ (1 / 6 : ℝ) * s ^ 3 := by
      let χ : ℝ → ℝ := fun u ↦ (1 / 6 : ℝ) * u ^ 3 - ψ u
      have hderiv : ∀ u, HasDerivAt χ ((1 / 2 : ℝ) * u ^ 2 * (1 - Real.exp (-u))) u := fun u ↦ by
        have ha : HasDerivAt (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 3) ((1 / 2 : ℝ) * u ^ 2) u := by
          convert (hasDerivAt_pow 3 u).const_mul (1 / 6 : ℝ) using 1; ring
        convert ha.sub (hψ_deriv u) using 1; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (by fun_prop : Continuous χ).continuousOn
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hderiv u).deriv]
          exact mul_nonneg (by positivity)
            (by linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -u ≤ 0)]))
      have := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
      simp only [χ, ψ, neg_zero, Real.exp_zero] at this; norm_num at this
      dsimp only [ψ]; linarith
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h1]
    have habs_s : |y - x| = s := by rw [abs_of_nonpos (by linarith)]; simp [s]
    have hey : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [habs_s]
    calc Real.exp (-y) * ψ s
        ≤ 1 * ((1 / 6 : ℝ) * s ^ 3) := mul_le_mul hey h2 h1 zero_le_one
      _ = (1 / 6 : ℝ) * s ^ 3 := one_mul _

/-- Dyadic grid point on `[a, b]` at level `k` and index `i`. -/
noncomputable def dyadicPt (a b : ℝ≥0) (k i : ℕ) : ℝ≥0 :=
  a + ((min i (2 ^ k) : ℕ) : ℝ≥0) / ((2 ^ k : ℕ) : ℝ≥0) * (b - a)

@[simp] lemma dyadicPt_zero (a b : ℝ≥0) (k : ℕ) : dyadicPt a b k 0 = a := by
  simp [dyadicPt]

lemma dyadicPt_end {a b : ℝ≥0} (hab : a ≤ b) (k : ℕ) :
    dyadicPt a b k (2 ^ k) = b := by
  simp [dyadicPt, add_tsub_cancel_of_le hab]

lemma dyadicPt_mono (a b : ℝ≥0) (k : ℕ) : Monotone (dyadicPt a b k) := by
  intro i j hij
  dsimp only [dyadicPt]
  gcongr

lemma le_dyadicPt (a b : ℝ≥0) (k i : ℕ) : a ≤ dyadicPt a b k i :=
  le_self_add

lemma dyadicPt_le {a b : ℝ≥0} (hab : a ≤ b) (k i : ℕ) : dyadicPt a b k i ≤ b := by
  calc dyadicPt a b k i ≤ dyadicPt a b k (2 ^ k) := by
        dsimp only [dyadicPt]
        have hmin : min i (2 ^ k) ≤ min (2 ^ k) (2 ^ k) := by simp
        gcongr
    _ = b := dyadicPt_end hab k

lemma dyadicPt_succ_two_mul (a b : ℝ≥0) (k i : ℕ) :
    dyadicPt a b (k + 1) (2 * i) = dyadicPt a b k i := by
  have h2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hmin : min (2 * i) (2 ^ (k + 1)) = 2 * min i (2 ^ k) := by
    rw [hpow, ← mul_min_of_nonneg _ _ (Nat.zero_le 2)]
  dsimp only [dyadicPt]
  rw [hmin, hpow]
  push_cast
  rw [mul_div_mul_left _ _ h2]

lemma dyadicPt_coe_sub {a b : ℝ≥0} (hab : a ≤ b) {k j : ℕ} (hj : j < 2 ^ k) :
    (dyadicPt a b k (j + 1) : ℝ) - (dyadicPt a b k j : ℝ) =
      ((b : ℝ) - (a : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
  have h1 : min (j + 1) (2 ^ k) = j + 1 := min_eq_left (Nat.succ_le_of_lt hj)
  have h2 : min j (2 ^ k) = j := min_eq_left hj.le
  dsimp only [dyadicPt]
  rw [h1, h2]
  push_cast [NNReal.coe_sub hab]
  ring

lemma dyadicPt_coe_eq {a b : ℝ≥0} (hab : a ≤ b) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    (dyadicPt a b k j : ℝ) =
      (a : ℝ) + (j : ℝ) / ((2 ^ k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) := by
  dsimp only [dyadicPt]
  rw [min_eq_left hj]
  push_cast [NNReal.coe_sub hab]
  rfl

lemma exists_dyadicPt_le_and_tendsto {a b r : ℝ≥0} (hab : a < b) (har : a ≤ r) (hrb : r ≤ b) :
    ∃ idx : ℕ → ℕ, (∀ k, dyadicPt a b k (idx k) ≤ r) ∧
      Tendsto (fun k ↦ dyadicPt a b k (idx k)) atTop (𝓝 r) := by
  have hba : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  let idx : ℕ → ℕ := fun k ↦
    min (Nat.floor (((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))))) (2 ^ k)
  refine ⟨idx, fun k ↦ ?_, ?_⟩
  · have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hfl : (idx k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) := by
      have hle : (idx k : ℝ) ≤
          (Nat.floor (((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))) : ℝ) :=
        Nat.cast_le.mpr (Nat.min_le_left _ _)
      exact hle.trans (Nat.floor_le (by
        have : (0 : ℝ) ≤ (r : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr har)
        positivity))
    rw [← NNReal.coe_le_coe, dyadicPt_coe_eq hab.le (min_le_right _ _)]
    have hdiv : (idx k : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ ((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
      rw [div_le_iff₀ hpos]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul
    linarith
  · rw [← NNReal.tendsto_coe]
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (((b : ℝ) - (a : ℝ)) / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, dyadicPt_coe_eq hab.le (min_le_right _ _)]
    have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hratio_le : ((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) ≤ 1 := by
      rw [div_le_one hba]; linarith [NNReal.coe_le_coe.mpr hrb]
    have hfl_le_2k : Nat.floor (((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))) ≤
        2 ^ k := Nat.floor_le_of_le (by nlinarith)
    have hidx : idx k =
        Nat.floor (((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))) :=
      min_eq_left hfl_le_2k
    have hfl1 : (idx k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) := by
      rw [hidx]
      exact Nat.floor_le (by
        have : (0 : ℝ) ≤ (r : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr har)
        positivity)
    have hfl2 : ((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) - 1 <
        (idx k : ℝ) := by
      rw [hidx]
      linarith [Nat.lt_floor_add_one
        (((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))))]
    have hupper : (a : ℝ) + (idx k : ℝ) / ((2 ^ k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ (r : ℝ) := by
      have : (idx k : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ ((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
        rw [div_le_iff₀ hpos]; linarith
      have := mul_le_mul_of_nonneg_right this hba.le
      rw [div_mul_cancel₀ _ hba.ne'] at this; linarith
    have hlower : (r : ℝ) - ((b : ℝ) - (a : ℝ)) / ((2 ^ k : ℕ) : ℝ) <
        (a : ℝ) + (idx k : ℝ) / ((2 ^ k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) := by
      have hdiv : ((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) - 1 / ((2 ^ k : ℕ) : ℝ) =
          (((2 ^ k : ℕ) : ℝ) * (((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) - 1) /
            ((2 ^ k : ℕ) : ℝ) := by
        field_simp [hpos.ne']
      have h1 : ((r : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) - 1 / ((2 ^ k : ℕ) : ℝ) <
          (idx k : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [hdiv]; exact div_lt_div_of_pos_right hfl2 hpos
      have := mul_lt_mul_of_pos_right h1 hba
      rw [sub_mul, div_mul_cancel₀ _ hba.ne', one_div_mul_eq_div] at this
      linarith
    have hpow_gt : ((b : ℝ) - (a : ℝ)) / ε < ((2 ^ k : ℕ) : ℝ) := by
      have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
      have hK_le : (K : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk.trans_lt hk2
      exact hK.trans hK_le
    have hstep_lt : ((b : ℝ) - (a : ℝ)) / ((2 ^ k : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp hpow_gt
      linarith
    rw [abs_lt]; constructor <;> linarith

/-- Dyadic running supremum of `|M|` on `[a, t]`, valued in `ℝ≥0∞`. -/
noncomputable def dyadicSup {Ω : Type*} (a b : ℝ≥0) (M : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (p : ℕ × ℕ) (_ : dyadicPt a b p.1 p.2 ≤ t), ENNReal.ofReal |M (dyadicPt a b p.1 p.2) ω|

@[simp] lemma dyadicSup_const_zero {Ω : Type*} (a b t : ℝ≥0) (ω : Ω) :
    dyadicSup a b (fun _ (_ : Ω) ↦ (0 : ℝ)) t ω = 0 := by
  simp [dyadicSup]

lemma measurable_dyadicSup {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hM_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r] (M r)) (hab : a ≤ b) (t : ℝ≥0) :
    Measurable[ℱ t] (dyadicSup a b M t) := by
  refine Measurable.iSup fun p ↦ Measurable.iSup fun hp ↦ ?_
  have hmem : dyadicPt a b p.1 p.2 ∈ Icc a b := ⟨le_dyadicPt a b p.1 p.2, dyadicPt_le hab p.1 p.2⟩
  exact (continuous_abs.measurable.comp
    ((hM_ad _ hmem).mono (ℱ.mono hp)).measurable).ennreal_ofReal

lemma dyadicSup_mono {Ω : Type*} {a b : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) : dyadicSup a b M s ω ≤ dyadicSup a b M t ω :=
  iSup₂_le fun p hp ↦ le_iSup₂_of_le p (hp.trans hst) le_rfl

lemma ofReal_abs_le_dyadicSup {Ω : Type*} {a b : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    {k i : ℕ} {t : ℝ≥0} (hpt : dyadicPt a b k i ≤ t) (ω : Ω) :
    ENNReal.ofReal |M (dyadicPt a b k i) ω| ≤ dyadicSup a b M t ω :=
  le_iSup₂_of_le (k, i) hpt le_rfl

lemma abs_le_of_dyadicSup_le {Ω : Type*} {a b : ℝ≥0} (hab : a < b) {M : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hcont : Continuous (fun r : ℝ≥0 ↦ M r ω))
    {t : ℝ≥0} (ht : t ∈ Icc a b) {K : ℝ} (hK : 0 ≤ K)
    (hsup : dyadicSup a b M t ω ≤ ENNReal.ofReal K) {r : ℝ≥0} (hr : r ∈ Icc a t) :
    |M r ω| ≤ K := by
  obtain ⟨idx, hle, hlim⟩ := exists_dyadicPt_le_and_tendsto hab hr.1 (hr.2.trans ht.2)
  have hlim_abs : Tendsto (fun k ↦ |M (dyadicPt a b k (idx k)) ω|) atTop (𝓝 |M r ω|) :=
    (hcont.abs.tendsto r).comp hlim
  refine le_of_tendsto hlim_abs (Eventually.of_forall fun k ↦ ?_)
  have h1 : ENNReal.ofReal |M (dyadicPt a b k (idx k)) ω| ≤ ENNReal.ofReal K :=
    (ofReal_abs_le_dyadicSup ((hle k).trans hr.2) ω).trans hsup
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp h1

/-- Continuous-path Doob `L²` maximal inequality for `dyadicSup a b M b`. -/
theorem lintegral_sq_dyadicSup_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ≥0} (hab : a ≤ b) {M : ℝ≥0 → Ω → ℝ}
    (hM_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r] (M r))
    (hM_ce : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P[M t | ℱ s] =ᵐ[P] M s)
    (hMb_L2 : MemLp (M b) 2 P) :
    ∫⁻ ω, (dyadicSup a b M b ω) ^ 2 ∂P ≤ ENNReal.ofReal (4 * ∫ ω, (M b ω) ^ 2 ∂P) := by
  let Mk : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ⨆ i ∈ Finset.range (2 ^ k + 1), ENNReal.ofReal |M (dyadicPt a b k i) ω|
  have hMk_mono : Monotone Mk := by
    intro k₁ k₂ hk ω
    induction hk with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans (iSup₂_le fun i hi ↦ ?_)
      have hi' : 2 * i ∈ Finset.range (2 ^ (m + 1) + 1) := by
        rw [Finset.mem_range] at hi ⊢
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      rw [← dyadicPt_succ_two_mul a b m i]
      exact le_iSup₂_of_le (2 * i) hi' le_rfl
  have hsup_eq : ∀ ω, dyadicSup a b M b ω = ⨆ k, Mk k ω := by
    intro ω
    apply le_antisymm
    · refine iSup₂_le fun ⟨k, i⟩ _ ↦ ?_
      refine le_iSup_of_le k ?_
      have hmin : min i (2 ^ k) ∈ Finset.range (2 ^ k + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right i (2 ^ k)))
      have hpt : dyadicPt a b k i = dyadicPt a b k (min i (2 ^ k)) := by simp [dyadicPt]
      rw [hpt]
      exact le_iSup₂_of_le (min i (2 ^ k)) hmin le_rfl
    · refine iSup_le fun k ↦ iSup₂_le fun i _ ↦ ?_
      exact le_iSup₂_of_le (k, i) (dyadicPt_le hab k i) le_rfl
  have hMk_meas : ∀ k, Measurable (Mk k) := fun k ↦
    Measurable.iSup fun i ↦ Measurable.iSup fun _ ↦
      (continuous_abs.measurable.comp
        ((hM_ad _ ⟨le_dyadicPt a b k i, dyadicPt_le hab k i⟩).mono (ℱ.le _)).measurable
        ).ennreal_ofReal
  have hsq_eq : (fun ω ↦ (dyadicSup a b M b ω) ^ 2) = fun ω ↦ ⨆ k, (Mk k ω) ^ 2 := by
    ext ω
    rw [hsup_eq ω]
    have hcont : Continuous (fun x : ℝ≥0∞ ↦ x ^ 2) := ENNReal.continuous_pow 2
    exact Monotone.map_iSup_of_continuousAt hcont.continuousAt
      (fun x y hxy ↦ pow_le_pow_left' hxy 2)
      (by simp)
  rw [hsq_eq, lintegral_iSup (fun k ↦ (hMk_meas k).pow_const 2)
    (fun k₁ k₂ hk ω ↦ pow_le_pow_left' (hMk_mono hk ω) 2)]
  refine iSup_le fun k ↦ ?_
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun i ↦ ℱ (dyadicPt a b k i)
      mono' := fun i j hij ↦ ℱ.mono (dyadicPt_mono a b k hij)
      le' := fun i ↦ ℱ.le _ }
  let Xk : ℕ → Ω → ℝ := fun i ω ↦ M (dyadicPt a b k i) ω
  have hXk_mart : Martingale Xk 𝒢 P := by
    refine ⟨fun i ↦ hM_ad _ ⟨le_dyadicPt a b k i, dyadicPt_le hab k i⟩, fun i j hij ↦ ?_⟩
    exact hM_ce (dyadicPt a b k i) (dyadicPt a b k j)
      (le_dyadicPt a b k i) (dyadicPt_mono a b k hij) (dyadicPt_le hab k j)
  have hdoob := hXk_mart.integral_sq_partialSups_norm_le (2 ^ k) (by
    simpa [Xk, dyadicPt_end hab k] using hMb_L2)
  have hMk_eq : ∀ ω, Mk k ω =
      ENNReal.ofReal (partialSups (fun i ω ↦ ‖Xk i ω‖) (2 ^ k) ω) := by
    intro ω
    apply le_antisymm
    · refine iSup₂_le fun i hi ↦ ENNReal.ofReal_le_ofReal ?_
      rw [← Real.norm_eq_abs, Pi.partialSups_apply]
      exact le_partialSups_of_le (f := fun i ↦ ‖Xk i ω‖)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · have hps_le : partialSups (fun i ↦ ‖Xk i ω‖) (2 ^ k) ≤
          ((Finset.range (2 ^ k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun i ↦ |M (dyadicPt a b k i) ω|)) := by
        refine partialSups_le _ _ _ fun i hi ↦ ?_
        rw [Real.norm_eq_abs]
        exact Finset.le_sup' (f := fun j ↦ |M (dyadicPt a b k j) ω|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun i ↦ |M (dyadicPt a b k i) ω|)
      calc ENNReal.ofReal (partialSups (fun i ω ↦ ‖Xk i ω‖) (2 ^ k) ω)
          ≤ ENNReal.ofReal |M (dyadicPt a b k j) ω| :=
            ENNReal.ofReal_le_ofReal (by rw [Pi.partialSups_apply, ← hj_eq]; exact hps_le)
        _ ≤ Mk k ω := le_iSup₂_of_le j hj le_rfl
  have hps_int : Integrable (fun ω ↦ (partialSups (fun i ω ↦ ‖Xk i ω‖) (2 ^ k) ω) ^ 2) P := by
    have hmem : ∀ i ≤ 2 ^ k, MemLp (fun ω ↦ ‖Xk i ω‖) 2 P := fun i hi ↦ by
      have hL2i : MemLp (Xk i) 2 P := by
        have hce := hXk_mart.condExp_ae_eq hi
        have hmb : MemLp (Xk (2 ^ k)) 2 P := by simpa [Xk, dyadicPt_end hab k] using hMb_L2
        exact (hmb.condExp one_le_two (m := 𝒢 i)).ae_eq hce
      exact hL2i.norm
    have hps_mem : ∀ n ≤ 2 ^ k, MemLp (partialSups (fun i ω ↦ ‖Xk i ω‖) n) 2 P := by
      intro n hn
      induction n with
      | zero => simpa [partialSups_zero] using hmem 0 (Nat.zero_le _)
      | succ m ih =>
        rw [show m + 1 = Order.succ m from rfl, partialSups_succ]
        have h1 := ih (Nat.le_of_succ_le hn)
        have h2 := hmem (m + 1) hn
        exact (h1.add h2).mono' (h1.aestronglyMeasurable.sup h2.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            have hn1 : 0 ≤ partialSups (fun i ω ↦ ‖Xk i ω‖) m ω := by
              rw [Pi.partialSups_apply]
              exact (norm_nonneg (Xk 0 ω)).trans
                (le_partialSups_of_le (f := fun i ↦ ‖Xk i ω‖) (Nat.zero_le m))
            have hn2 : 0 ≤ ‖Xk (m + 1) ω‖ := norm_nonneg _
            rw [Pi.sup_apply, Pi.add_apply, Real.norm_eq_abs,
              abs_of_nonneg (le_sup_of_le_left hn1)]
            have hsucc : ‖Xk (Order.succ m) ω‖ = ‖Xk (m + 1) ω‖ := rfl
            rw [hsucc]
            exact sup_le (by linarith) (by linarith))
    exact (hps_mem (2 ^ k) le_rfl).integrable_sq
  have hlin : ∫⁻ ω, (Mk k ω) ^ 2 ∂P =
      ENNReal.ofReal (∫ ω, (partialSups (fun i ω ↦ ‖Xk i ω‖) (2 ^ k) ω) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hps_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    have hnn : 0 ≤ partialSups (fun i ω ↦ ‖Xk i ω‖) (2 ^ k) ω := by
      rw [Pi.partialSups_apply]
      exact (norm_nonneg (Xk 0 ω)).trans
        (le_partialSups_of_le (f := fun i ↦ ‖Xk i ω‖) (Nat.zero_le (2 ^ k)))
    rw [hMk_eq ω, ← ENNReal.ofReal_pow hnn]
  rw [hlin]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Xk, dyadicPt_end hab k, Real.norm_eq_abs, sq_abs] using hdoob

/-- Elementary `L²` bound on the stopped discrete quadratic variation `∑ I_{j+1} (ΔN_j)^2`. -/
theorem integral_sq_stopped_sum_sq_le {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    {a b : ℝ≥0} (hab : a ≤ b) {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    {I : ℕ → Ω → ℝ}
    (hI_meas : ∀ j ≤ 2 ^ m, StronglyMeasurable[ℱ (dyadicPt a b m j)] (I j))
    (hI_val : ∀ j ω, I j ω = 0 ∨ I j ω = 1)
    (hI_anti : ∀ j ω, I (j + 1) ω ≤ I j ω)
    (hI_bd : ∀ j ≤ 2 ^ m, ∀ ω, I j ω = 1 →
      |superprocessTestMartingale X f (dyadicPt a b m j) ω -
        superprocessTestMartingale X f a ω| ≤ K) :
    let t := dyadicPt a b m
    let N := fun r ω ↦ superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
    let U := fun ω ↦ ∑ j ∈ Finset.range (2 ^ m), I (j + 1) ω * (N (t (j + 1)) ω - N (t j) ω) ^ 2
    Integrable (fun ω ↦ (U ω) ^ 2) P ∧
      ∫ ω, (U ω) ^ 2 ∂P ≤
        3 * K ^ 4 + 24 * K ^ 2 *
          ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P := by
  have : IsProbabilityMeasure P := hX.1
  have hmp := hX.2.2.2.2.2.2 f hf
  set L := 2 ^ m
  let t := dyadicPt a b m
  let N : ℝ≥0 → Ω → ℝ := fun r ω ↦
    superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
  let dN : ℕ → Ω → ℝ := fun j ω ↦ N (t (j + 1)) ω - N (t j) ω
  let T : Ω → ℝ := fun ω ↦
    I L ω * (N (t L) ω) ^ 2 + ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * (N (t j) ω) ^ 2
  let H : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range L, (I j ω * N (t j) ω) * dN j ω
  let B : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range L, ((I j ω - I (j + 1) ω) * N (t j) ω) * dN j ω
  let U : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range L, I (j + 1) ω * (dN j ω) ^ 2
  have hN0 : ∀ ω, N (t 0) ω = 0 := fun ω ↦ by simp [N, t, dyadicPt_zero]
  have hU_eq : ∀ ω, U ω = T ω - 2 * H ω + 2 * B ω := by
    intro ω
    have htele : ∑ j ∈ Finset.range L,
        (I (j + 1) ω * (N (t (j + 1)) ω) ^ 2 - I j ω * (N (t j) ω) ^ 2) =
        I L ω * (N (t L) ω) ^ 2 := by
      rw [Finset.sum_range_sub (fun j ↦ I j ω * (N (t j) ω) ^ 2) L, hN0 ω]; ring
    have hstep : ∀ j, I (j + 1) ω * (dN j ω) ^ 2 =
        (I (j + 1) ω * (N (t (j + 1)) ω) ^ 2 - I j ω * (N (t j) ω) ^ 2) +
        (I j ω - I (j + 1) ω) * (N (t j) ω) ^ 2 -
        2 * ((I j ω * N (t j) ω) * dN j ω) +
        2 * (((I j ω - I (j + 1) ω) * N (t j) ω) * dN j ω) := fun j ↦ by
      simp only [dN]; ring
    dsimp only [U, T, H, B]
    rw [Finset.sum_congr rfl (fun j _ ↦ hstep j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htele]
  have hIN_le : ∀ j ≤ L, ∀ ω, |I j ω * N (t j) ω| ≤ K := by
    intro j hj ω
    rcases hI_val j ω with h0 | h1
    · rw [h0, zero_mul, abs_zero]; exact hK
    · rw [h1, one_mul]; exact hI_bd j hj ω h1
  have hjump_nonneg : ∀ j ω, 0 ≤ I j ω - I (j + 1) ω := fun j ω ↦ sub_nonneg.mpr (hI_anti j ω)
  have hjump_val : ∀ j ω, I j ω - I (j + 1) ω = 0 ∨ I j ω - I (j + 1) ω = 1 := by
    intro j ω
    have ha := hI_anti j ω
    rcases hI_val j ω with h0 | h1 <;> rcases hI_val (j + 1) ω with h0' | h1'
    · left; linarith
    · exfalso; linarith
    · right; linarith
    · left; linarith
  have hjump_N_le : ∀ j < L, ∀ ω, |(I j ω - I (j + 1) ω) * N (t j) ω| ≤ K := by
    intro j hj ω
    rcases hjump_val j ω with h0 | h1
    · rw [h0, zero_mul, abs_zero]; exact hK
    · have hIj : I j ω = 1 := by
        rcases hI_val j ω with ha | hb
        · rcases hI_val (j + 1) ω with hc | hd <;> linarith
        · exact hb
      rw [h1, one_mul]; exact hI_bd j hj.le ω hIj
  have hI_le1 : ∀ j ω, I j ω ≤ 1 := fun j ω ↦ by rcases hI_val j ω with h | h <;> linarith
  have hI_nn : ∀ j ω, 0 ≤ I j ω := fun j ω ↦ by rcases hI_val j ω with h | h <;> linarith
  have hT_bd : ∀ ω, |T ω| ≤ K ^ 2 := by
    intro ω
    have hT_nn : 0 ≤ T ω := add_nonneg (mul_nonneg (hI_nn L ω) (sq_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hjump_nonneg j ω) (sq_nonneg _))
    rw [abs_of_nonneg hT_nn]
    have h1 : I L ω * (N (t L) ω) ^ 2 ≤ I L ω * K ^ 2 := by
      rcases hI_val L ω with h0 | h1
      · simp [h0]
      · rw [h1, one_mul, one_mul, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hI_bd L le_rfl ω h1) 2
    have h2 : ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * (N (t j) ω) ^ 2 ≤
        ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * K ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases hjump_val j ω with h0 | h1
      · simp [h0]
      · have hIj : I j ω = 1 := by
          rcases hI_val j ω with ha | hb
          · rcases hI_val (j + 1) ω with hc | hd <;> linarith
          · exact hb
        rw [h1, one_mul, one_mul, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hI_bd j (Finset.mem_range.mp hj).le ω hIj) 2
    have hsum_j : ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) = I 0 ω - I L ω := by
      have := Finset.sum_range_sub (fun j ↦ -I j ω) L
      simpa [sub_eq_add_neg, add_comm] using this
    calc T ω ≤ I L ω * K ^ 2 + ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) * K ^ 2 :=
          add_le_add h1 h2
      _ = I 0 ω * K ^ 2 := by rw [← Finset.sum_mul, hsum_j]; ring
      _ ≤ 1 * K ^ 2 := mul_le_mul_of_nonneg_right (hI_le1 0 ω) (sq_nonneg K)
      _ = K ^ 2 := one_mul _
  have hdN_L2 : ∀ j, MemLp (dN j) 2 P := fun j ↦ by
    have h1 : dN j = fun ω ↦ superprocessTestMartingale X f (t (j + 1)) ω -
        superprocessTestMartingale X f (t j) ω := by ext ω; simp [dN, N]
    rw [h1]
    exact (hmp.2.1 (t (j + 1))).1.sub (hmp.2.1 (t j)).1
  have hIN_meas : ∀ j ≤ L, StronglyMeasurable[ℱ (t j)] (fun ω ↦ I j ω * N (t j) ω) := fun j hj ↦
    (hI_meas j hj).mul ((hmp.1.stronglyAdapted (t j)).sub
      ((hmp.1.stronglyAdapted a).mono (ℱ.mono (le_dyadicPt a b m j))))
  have hH_term_L2 : ∀ j ∈ Finset.range L, MemLp (fun ω ↦ (I j ω * N (t j) ω) * dN j ω) 2 P := by
    intro j hj
    have hjL : j ≤ L := (Finset.mem_range.mp hj).le
    have h1 : MemLp (fun ω ↦ I j ω * N (t j) ω) ⊤ P :=
      memLp_top_of_bound ((hIN_meas j hjL).mono (ℱ.le _)).aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hIN_le j hjL ω)
    have hmul : MemLp (dN j * fun ω ↦ I j ω * N (t j) ω) 2 P := (hdN_L2 j).mul h1
    exact hmul.ae_eq (ae_of_all _ fun ω ↦ by simp [mul_comm])
  have hB_term_L2 : ∀ j ∈ Finset.range L,
      MemLp (fun ω ↦ ((I j ω - I (j + 1) ω) * N (t j) ω) * dN j ω) 2 P := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hmeas : StronglyMeasurable (fun ω ↦ (I j ω - I (j + 1) ω) * N (t j) ω) :=
      (((hI_meas j hjL.le).mono (ℱ.le _)).sub ((hI_meas (j + 1) hjL).mono (ℱ.le _))).mul
        (((hmp.1.stronglyAdapted (t j)).mono (ℱ.le _)).sub
          ((hmp.1.stronglyAdapted a).mono (ℱ.le _)))
    have h1 : MemLp (fun ω ↦ (I j ω - I (j + 1) ω) * N (t j) ω) ⊤ P :=
      memLp_top_of_bound hmeas.aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hjump_N_le j hjL ω)
    have hmul : MemLp (dN j * fun ω ↦ (I j ω - I (j + 1) ω) * N (t j) ω) 2 P := (hdN_L2 j).mul h1
    exact hmul.ae_eq (ae_of_all _ fun ω ↦ by simp [mul_comm])
  have hT_L2 : MemLp T 2 P := by
    have hT_meas : StronglyMeasurable T :=
      (((hI_meas L le_rfl).mono (ℱ.le _)).mul
        ((((hmp.1.stronglyAdapted (t L)).mono (ℱ.le _)).sub
          ((hmp.1.stronglyAdapted a).mono (ℱ.le _))).pow 2)).add
        (Finset.stronglyMeasurable_fun_sum (Finset.range L) fun j hj ↦
          (((hI_meas j (Finset.mem_range.mp hj).le).mono (ℱ.le _)).sub
            ((hI_meas (j + 1) (Finset.mem_range.mp hj)).mono (ℱ.le _))).mul
            ((((hmp.1.stronglyAdapted (t j)).mono (ℱ.le _)).sub
              ((hmp.1.stronglyAdapted a).mono (ℱ.le _))).pow 2))
    exact (memLp_top_of_bound hT_meas.aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hT_bd ω)).mono_exponent
      (by simp)
  have hH_L2 : MemLp H 2 P := memLp_finsetSum _ hH_term_L2
  have hB_L2 : MemLp B 2 P := memLp_finsetSum _ hB_term_L2
  have hU_L2 : MemLp U 2 P := by
    have hU' : U = fun ω ↦ T ω - 2 * H ω + 2 * B ω := funext hU_eq
    rw [hU']
    exact (hT_L2.sub (hH_L2.const_mul 2)).add (hB_L2.const_mul 2)
  have hsum_dN2 : ∑ j ∈ Finset.range L, ∫ ω, (dN j ω) ^ 2 ∂P =
      ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P := by
    have hterm : ∀ j ∈ Finset.range L, ∫ ω, (dN j ω) ^ 2 ∂P =
        ∫ ω, (superprocessQuadVar g X f (t (j + 1)) ω - superprocessQuadVar g X f (t j) ω) ∂P := by
      intro j _
      have heq := hX.integral_mul_sq_testMartingale_sub_eq hf
        (dyadicPt_mono a b m (Nat.le_succ j)) (W := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
        (C_W := 1) (fun _ ↦ by norm_num)
      simpa only [dN, N, sub_sub_sub_cancel_right, one_mul] using heq
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum (Finset.range L)
      (f := fun j ω ↦ superprocessQuadVar g X f (t (j + 1)) ω -
        superprocessQuadVar g X f (t j) ω)
      (fun j _ ↦ (hmp.2.1 (t (j + 1))).2.sub (hmp.2.1 (t j)).2)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_range_sub (fun j ↦ superprocessQuadVar g X f (t j) ω) L]
    simp only [t, L, dyadicPt_end hab m, dyadicPt_zero]
  have hT_sq : ∫ ω, (T ω) ^ 2 ∂P ≤ K ^ 4 := by
    have h := integral_mono hT_L2.integrable_sq (integrable_const (K ^ 4)) fun ω ↦ by
      have := pow_le_pow_left₀ (abs_nonneg (T ω)) (hT_bd ω) 2
      rw [sq_abs] at this; linarith
    simpa [integral_const, probReal_univ] using h
  have hH_sq : ∫ ω, (H ω) ^ 2 ∂P ≤
      K ^ 2 * ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P := by
    let termH : ℕ → Ω → ℝ := fun j ω ↦ (I j ω * N (t j) ω) * dN j ω
    have hcross : ∀ j ∈ Finset.range L, ∀ k ∈ Finset.range L, j < k →
        ∫ ω, termH j ω * termH k ω ∂P = 0 := by
      intro j hj k hk hjk
      have hj1_le_k : j + 1 ≤ k := Nat.succ_le_of_lt hjk
      have hW_meas : StronglyMeasurable[ℱ (t k)]
          (fun ω ↦ termH j ω * (I k ω * N (t k) ω)) := by
        have ht1 : t (j + 1) ≤ t k := dyadicPt_mono a b m hj1_le_k
        have ht0 : t j ≤ t k := dyadicPt_mono a b m hjk.le
        have hdN_eq : dN j = fun ω ↦ superprocessTestMartingale X f (t (j + 1)) ω -
            superprocessTestMartingale X f (t j) ω := by ext ω; simp [dN, N]
        have htermj : StronglyMeasurable[ℱ (t k)] (termH j) := by
          change StronglyMeasurable[ℱ (t k)] (fun ω ↦ (I j ω * N (t j) ω) * dN j ω)
          rw [hdN_eq]
          exact ((hIN_meas j (Finset.mem_range.mp hj).le).mono (ℱ.mono ht0)).mul
            (((hmp.1.stronglyAdapted (t (j + 1))).mono (ℱ.mono ht1)).sub
              ((hmp.1.stronglyAdapted (t j)).mono (ℱ.mono ht0)))
        exact htermj.mul (hIN_meas k (Finset.mem_range.mp hk).le)
      have hW_L2 : MemLp (fun ω ↦ termH j ω * (I k ω * N (t k) ω)) 2 P := by
        have hk_top : MemLp (fun ω ↦ I k ω * N (t k) ω) ⊤ P :=
          memLp_top_of_bound
            ((hIN_meas k (Finset.mem_range.mp hk).le).mono (ℱ.le _)).aestronglyMeasurable
            K (ae_of_all _ fun ω ↦ by
              simpa only [Real.norm_eq_abs] using hIN_le k (Finset.mem_range.mp hk).le ω)
        exact (hH_term_L2 j hj).mul hk_top
      have h0 := martingale_integral_mul_sub_eq_zero hmp.1 (dyadicPt_mono a b m (Nat.le_succ k))
        hW_meas (hW_L2.integrable_mul (hmp.2.1 (t (k + 1))).1)
        (hW_L2.integrable_mul (hmp.2.1 (t k)).1)
      convert h0 using 1
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [termH, dN, N]; ring
    have hexp : ∀ ω, (H ω) ^ 2 = ∑ j ∈ Finset.range L, (termH j ω) ^ 2 +
        ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
          if j = k then 0 else termH j ω * termH k ω := by
      intro ω
      dsimp only [H, termH]
      rw [sq, Finset.sum_mul]
      have hsplit : ∀ j ∈ Finset.range L,
          termH j ω * ∑ k ∈ Finset.range L, termH k ω =
          (termH j ω) ^ 2 + ∑ k ∈ Finset.range L,
            if j = k then 0 else termH j ω * termH k ω := by
        intro j hj
        rw [Finset.mul_sum]
        have h1 := Finset.add_sum_erase (Finset.range L) (fun k ↦ termH j ω * termH k ω) hj
        rw [← h1, sq]
        congr 1
        have hite : ∀ k, (if j = k then 0 else termH j ω * termH k ω) =
            if k ≠ j then termH j ω * termH k ω else 0 := fun k ↦ by
          by_cases h : j = k <;> simp [h, eq_comm]
        simp_rw [hite]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun k _ ↦ rfl
        ext k; simp [and_comm]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range L, (termH j ω) ^ 2) P :=
      integrable_finsetSum _ fun j hj ↦ (hH_term_L2 j hj).integrable_sq
    have hoff_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
        if j = k then 0 else termH j ω * termH k ω) P :=
      integrable_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ by
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ite_false]; exact (hH_term_L2 j hj).integrable_mul (hH_term_L2 k hk)
    rw [integral_congr_ae (ae_of_all _ hexp), integral_add hdiag_int hoff_int]
    have hoff_zero : ∫ ω, (∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
        if j = k then 0 else termH j ω * termH k ω) ∂P = 0 := by
      rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ by
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ite_false]; exact (hH_term_L2 j hj).integrable_mul (hH_term_L2 k hk)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [integral_finsetSum _ fun k hk ↦ by
        by_cases hjk : j = k
        · simp [hjk]
        · simp only [hjk, ite_false]; exact (hH_term_L2 j hj).integrable_mul (hH_term_L2 k hk)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hjk : j = k
      · simp [hjk]
      · simp only [hjk, ite_false]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · exact hcross j hj k hk hlt
        · simpa only [mul_comm] using hcross k hk j hj hgt
    rw [hoff_zero, add_zero, integral_finsetSum _ fun j hj ↦ (hH_term_L2 j hj).integrable_sq,
      ← hsum_dN2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hH_term_L2 j hj).integrable_sq ((hdN_L2 j).integrable_sq.const_mul _)
      fun ω ↦ ?_
    dsimp only [termH]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hIN_le j (Finset.mem_range.mp hj).le ω) 2
  have hB_sq : ∫ ω, (B ω) ^ 2 ∂P ≤
      K ^ 2 * ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P := by
    have hdisj : ∀ ω, (B ω) ^ 2 ≤ K ^ 2 * ∑ j ∈ Finset.range L, (dN j ω) ^ 2 := by
      intro ω
      have hdisj_cross : ∀ j k, j ≠ k → (I j ω - I (j + 1) ω) * (I k ω - I (k + 1) ω) = 0 := by
        intro j k hjk
        have hanti_I : Antitone (fun r ↦ I r ω) :=
          antitone_nat_of_succ_le (fun r ↦ hI_anti r ω)
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rcases hjump_val j ω with h0 | h1
          · rw [h0, zero_mul]
          · have hIj1 : I (j + 1) ω = 0 := by
              rcases hI_val j ω with ha | hb <;> rcases hI_val (j + 1) ω with hc | hd <;> linarith
            have hk_le : I k ω ≤ I (j + 1) ω := hanti_I (Nat.succ_le_of_lt hlt)
            have hIk0 : I k ω = 0 := le_antisymm (hk_le.trans hIj1.le) (hI_nn k ω)
            have hIk1 : I (k + 1) ω = 0 := le_antisymm ((hI_anti k ω).trans hIk0.le) (hI_nn _ ω)
            simp [hIk0, hIk1]
        · rcases hjump_val k ω with h0 | h1
          · rw [h0, mul_zero]
          · have hIk1 : I (k + 1) ω = 0 := by
              rcases hI_val k ω with ha | hb <;> rcases hI_val (k + 1) ω with hc | hd <;> linarith
            have hj_le : I j ω ≤ I (k + 1) ω := hanti_I (Nat.succ_le_of_lt hgt)
            have hIj0 : I j ω = 0 := le_antisymm (hj_le.trans hIk1.le) (hI_nn j ω)
            have hIj1 : I (j + 1) ω = 0 := le_antisymm ((hI_anti j ω).trans hIj0.le) (hI_nn _ ω)
            simp [hIj0, hIj1]
      have hsq_eq : (B ω) ^ 2 = ∑ j ∈ Finset.range L,
          ((I j ω - I (j + 1) ω) * N (t j) ω) ^ 2 * (dN j ω) ^ 2 := by
        dsimp only [B]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · ring
        · intro k _ hkj
          have hd0 := hdisj_cross j k hkj.symm
          calc ((I j ω - I (j + 1) ω) * N (t j) ω * dN j ω) *
                ((I k ω - I (k + 1) ω) * N (t k) ω * dN k ω)
              = ((I j ω - I (j + 1) ω) * (I k ω - I (k + 1) ω)) *
                  (N (t j) ω * dN j ω * N (t k) ω * dN k ω) := by ring
            _ = 0 := by rw [hd0, zero_mul]
        · intro hnot; exact absurd hj hnot
      rw [hsq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hjump_N_le j (Finset.mem_range.mp hj) ω) 2
    have hmon := integral_mono hB_L2.integrable_sq
      ((integrable_finsetSum _ fun j _ ↦ (hdN_L2 j).integrable_sq).const_mul (K ^ 2)) hdisj
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hdN_L2 j).integrable_sq,
      hsum_dN2] at hmon
    exact hmon
  refine ⟨hU_L2.integrable_sq, ?_⟩
  have hpoint : ∀ ω, (U ω) ^ 2 ≤ 3 * (T ω) ^ 2 + 12 * (H ω) ^ 2 + 12 * (B ω) ^ 2 := fun ω ↦ by
    rw [hU_eq ω]
    nlinarith [sq_nonneg (T ω + 2 * H ω), sq_nonneg (T ω - 2 * B ω), sq_nonneg (2 * H ω + 2 * B ω)]
  have hmon := integral_mono hU_L2.integrable_sq
    (((hT_L2.integrable_sq.const_mul 3).add (hH_L2.integrable_sq.const_mul 12)).add
      (hB_L2.integrable_sq.const_mul 12)) hpoint
  rw [integral_add' ((hT_L2.integrable_sq.const_mul 3).add (hH_L2.integrable_sq.const_mul 12))
    (hB_L2.integrable_sq.const_mul 12),
    integral_add' (hT_L2.integrable_sq.const_mul 3) (hH_L2.integrable_sq.const_mul 12),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmon
  linarith

/-- Partitioning `Ioc a b` into dyadic subintervals `Ioc (t_j) (t_{j+1})`. -/
lemma setIntegral_Ioc_dyadic_sum {a b : ℝ≥0} (hab : a ≤ b) (m : ℕ) {φ : ℝ≥0 → ℝ}
    (hφ : IntegrableOn φ (Ioc a b) nnvolume) :
    ∑ j ∈ Finset.range (2 ^ m), ∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
        φ r ∂nnvolume =
      ∫ r in Ioc a b, φ r ∂nnvolume := by
  have hrec : ∀ n ≤ 2 ^ m,
      ∑ j ∈ Finset.range n, ∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)), φ r ∂nnvolume =
        ∫ r in Ioc a (dyadicPt a b m n), φ r ∂nnvolume := by
    intro n hn
    induction n with
    | zero => simp [dyadicPt_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
      have h1 : a ≤ dyadicPt a b m k := le_dyadicPt a b m k
      have h2 : dyadicPt a b m k ≤ dyadicPt a b m (k + 1) := dyadicPt_mono a b m (Nat.le_succ k)
      have hunion : Ioc a (dyadicPt a b m k) ∪ Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1)) =
          Ioc a (dyadicPt a b m (k + 1)) := Ioc_union_Ioc_eq_Ioc h1 h2
      have hdisj : Disjoint (Ioc a (dyadicPt a b m k))
          (Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1))) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      have hsub1 : Ioc a (dyadicPt a b m k) ⊆ Ioc a b :=
        Ioc_subset_Ioc_right (dyadicPt_le hab m k)
      have hsub2 : Ioc (dyadicPt a b m k) (dyadicPt a b m (k + 1)) ⊆ Ioc a b :=
        Ioc_subset_Ioc h1 (dyadicPt_le hab m (k + 1))
      rw [← setIntegral_union hdisj measurableSet_Ioc (hφ.mono_set hsub1) (hφ.mono_set hsub2),
        hunion]
  simpa only [dyadicPt_end hab m] using hrec (2 ^ m) le_rfl

/-- Maximum dyadic increment of a continuous path on `[a, b]` tends to `0`. -/
lemma tendsto_sup'_abs_sub_dyadicPt {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) :
    Tendsto (fun m : ℕ ↦
      (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        (fun j ↦ |g (dyadicPt a b m (j + 1)) - g (dyadicPt a b m j)|)) atTop (𝓝 0) := by
  have hunif : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (((b : ℝ) - (a : ℝ)) / δ)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun j ↦
      |g (dyadicPt a b m (j + 1)) - g (dyadicPt a b m j)|)
      (Finset.mem_range.mpr (by positivity : 0 < 2 ^ m))))]
  refine (Finset.sup'_lt_iff _).mpr fun j hj ↦ ?_
  have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
  have hdist : dist (dyadicPt a b m (j + 1)) (dyadicPt a b m j) < δ := by
    rw [NNReal.dist_eq, dyadicPt_coe_sub hab hj_lt, abs_of_nonneg (by
      have : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
      positivity)]
    have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
    have hM_lt : (M : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm.trans_lt hm2
    have h1 := (div_lt_iff₀ hδ_pos).mp (hM.trans hM_lt)
    linarith
  have hmem1 : dyadicPt a b m (j + 1) ∈ Icc a b := ⟨le_dyadicPt a b m _, dyadicPt_le hab m _⟩
  have hmem0 : dyadicPt a b m j ∈ Icc a b := ⟨le_dyadicPt a b m _, dyadicPt_le hab m _⟩
  simpa [Real.dist_eq] using hδ _ hmem1 _ hmem0 hdist

/-- Elementary `L²` Cauchy–Schwarz inequality in `sqrt` form. -/
lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∫ ω, u ω * v ω ∂P ≤ Real.sqrt (∫ ω, (u ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂P) := by
  set A := ∫ ω, (u ω) ^ 2 ∂P
  set B := ∫ ω, (v ω) ^ 2 ∂P
  set C := ∫ ω, u ω * v ω ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * u ω - v ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * u ω - v ω) ^ 2 =
        t ^ 2 * (u ω) ^ 2 - 2 * t * (u ω * v ω) + (v ω) ^ 2 := fun ω ↦ by ring
    have h1 : Integrable (fun ω ↦ t ^ 2 * (u ω) ^ 2) P := hu.integrable_sq.const_mul _
    have h2 : Integrable (fun ω ↦ 2 * t * (u ω * v ω)) P := (hu.integrable_mul hv).const_mul _
    have h3 : Integrable (fun ω ↦ (v ω) ^ 2) P := hv.integrable_sq
    have h12 : Integrable (fun ω ↦ t ^ 2 * (u ω) ^ 2 - 2 * t * (u ω * v ω)) P := h1.sub h2
    rw [integral_congr_ae (ae_of_all _ hexp), integral_add h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have h := hquad ((B + 1) / (2 * C))
        rw [hA0, zero_mul, zero_sub] at h
        have hmul : 2 * C * ((B + 1) / (2 * C)) = B + 1 :=
          mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
        linarith
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := hquad (C / A)
      have h1 : A * (C / A) ^ 2 - 2 * C * (C / A) + B = B - C ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      rw [h1] at h
      have h2 : C ^ 2 / A ≤ B := by linarith
      simpa [mul_comm] using (div_le_iff₀ hA_pos).mp h2
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA_nn B

/-- Discrete Cauchy–Schwarz inequality on `Finset.range L`. -/
lemma finset_sum_abs_le_sqrt_mul_sqrt (L : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range L, |a j| ≤
      Real.sqrt (L : ℝ) * Real.sqrt (∑ j ∈ Finset.range L, (a j) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L) (fun _ ↦ (1 : ℝ)) (fun j ↦ |a j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hnn : 0 ≤ ∑ j ∈ Finset.range L, |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (Nat.cast_nonneg L)]
  exact Real.sqrt_le_sqrt hcs

/-- Bound on the discrete Taylor remainder expectation in the dyadic Itô expansion. -/
lemma abs_integral_mul_sum_rem_le
    {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hf_nn : ∀ x, 0 ≤ f x)
    {M2 : ℝ} (hM2_nn : 0 ≤ M2) (hM2 : ∀ x, |Δ f x| ≤ M2)
    {a b : ℝ≥0} (hab_lt : a < b) {K : ℝ} (hK : 0 < K) (m : ℕ)
    {Z : Ω → ℝ} {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    (hY_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ (X r ω).real Set.univ))
    (hΔ_path : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ measurePairing (Δ f) (X r ω)))
    {maxN maxD maxA : Ω → ℝ}
    (hmaxN_L2 : MemLp maxN 2 P) (hmaxD_L2 : MemLp maxD 2 P) (hmaxA_L2 : MemLp maxA 2 P)
    (hmaxN_ge : ∀ j ∈ Finset.range (2 ^ m), ∀ ω,
      |superprocessTestMartingale X f (dyadicPt a b m (j + 1)) ω -
        superprocessTestMartingale X f (dyadicPt a b m j) ω| ≤ maxN ω)
    (hmaxD_ge : ∀ j ∈ Finset.range (2 ^ m), ∀ ω,
      |∫ r in Ioc (dyadicPt a b m j) (dyadicPt a b m (j + 1)),
        measurePairing (Δ f) (X r ω) ∂nnvolume| ≤ maxD ω)
    (hmaxA_ge : ∀ j ∈ Finset.range (2 ^ m), ∀ ω,
      |measurePairing f (X (dyadicPt a b m (j + 1)) ω) -
        measurePairing f (X (dyadicPt a b m j) ω)| ≤ maxA ω)
    {IK : ℝ≥0 → Ω → ℝ}
    (hIK_meas : ∀ r, StronglyMeasurable[ℱ r] (IK r))
    (hIK_val : ∀ r ω, IK r ω = 0 ∨ IK r ω = 1)
    (hIK_anti : ∀ s t, s ≤ t → ∀ ω, IK t ω ≤ IK s ω)
    (hIK_Y : ∀ r ω, IK r ω = 1 →
      dyadicSup a b (fun s ω ↦ (X s ω).real Set.univ) r ω ≤ ENNReal.ofReal K)
    (hIK_N : ∀ r ω, IK r ω = 1 →
      dyadicSup a b (fun s ω ↦ superprocessTestMartingale X f s ω -
        superprocessTestMartingale X f a ω) r ω ≤ ENNReal.ofReal K)
    {Rem : ℕ → Ω → ℝ}
    (hRem_def : ∀ j ω, Rem j ω =
      let t := dyadicPt a b m
      let A := fun r ω ↦ measurePairing f (X r ω)
      let N := fun r ω ↦ superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
      let dA := A (t (j + 1)) ω - A (t j) ω
      let dN := N (t (j + 1)) ω - N (t j) ω
      let dD := ∫ r in Ioc (t j) (t (j + 1)), measurePairing (Δ f) (X r ω) ∂nnvolume
      let R3 := Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω) +
          Real.exp (-A (t j) ω) * dA - (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * dA ^ 2
      IK (t j) ω * Real.exp (-A (t j) ω) * (dN * dD) +
        (1 / 2 : ℝ) * IK (t j) ω * Real.exp (-A (t j) ω) * dD ^ 2 + IK (t j) ω * R3)
    (hRem_int : ∀ j ∈ Finset.range (2 ^ m), Integrable (fun ω ↦ Z ω * Rem j ω) P) :
    let δ : ℝ := ((b : ℝ) - (a : ℝ)) / ((2 ^ m : ℕ) : ℝ)
    |∫ ω, Z ω * ∑ j ∈ Finset.range (2 ^ m), Rem j ω ∂P| ≤
      C_Z * (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ *
          Real.sqrt (∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P) +
        (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
        (2 / 3 : ℝ) * Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) *
          Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 *
            ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P) +
        (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
        Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD ω) ^ 2 ∂P) +
        (1 / 2 : ℝ) * ∫ ω, (maxD ω) ^ 2 ∂P +
        ∫ ω, (maxA ω) ^ 2 ∂P) := by
  have : IsProbabilityMeasure P := hX.1
  have hab : a ≤ b := hab_lt.le
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab_lt)
  set L := 2 ^ m
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set δ : ℝ := ((b : ℝ) - (a : ℝ)) / (L : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let t := dyadicPt a b m
  let A : ℝ≥0 → Ω → ℝ := fun r ω ↦ measurePairing f (X r ω)
  let N : ℝ≥0 → Ω → ℝ := fun r ω ↦
    superprocessTestMartingale X f r ω - superprocessTestMartingale X f a ω
  let dA : ℕ → Ω → ℝ := fun j ω ↦ A (t (j + 1)) ω - A (t j) ω
  let dN : ℕ → Ω → ℝ := fun j ω ↦ N (t (j + 1)) ω - N (t j) ω
  let dD : ℕ → Ω → ℝ := fun j ω ↦
    ∫ r in Ioc (t j) (t (j + 1)), measurePairing (Δ f) (X r ω) ∂nnvolume
  let I : ℕ → Ω → ℝ := fun j ω ↦ IK (t j) ω
  let U : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range L, I (j + 1) ω * (dN j ω) ^ 2
  let S : Ω → ℝ := fun ω ↦ Real.sqrt (∑ j ∈ Finset.range L, (dN j ω) ^ 2)
  have hmp := hX.2.2.2.2.2.2 f hf
  have hA_nn : ∀ r ω, 0 ≤ A r ω := fun r ω ↦ measurePairing_nonneg hf_nn
  have hexp_pos : ∀ r ω, 0 < Real.exp (-A r ω) := fun r ω ↦ Real.exp_pos _
  have hexp_le1 : ∀ r ω, Real.exp (-A r ω) ≤ 1 := fun r ω ↦
    Real.exp_le_one_iff.mpr (by linarith [hA_nn r ω])
  have hI_nn : ∀ j ω, 0 ≤ I j ω := fun j ω ↦ by rcases hIK_val (t j) ω with h | h <;> linarith
  have hI_le1 : ∀ j ω, I j ω ≤ 1 := fun j ω ↦ by rcases hIK_val (t j) ω with h | h <;> linarith
  have hI_anti : ∀ j ω, I (j + 1) ω ≤ I j ω := fun j ω ↦
    hIK_anti (t j) (t (j + 1)) (dyadicPt_mono a b m (Nat.le_succ j)) ω
  have hU_bound := integral_sq_stopped_sum_sq_le hX hf hab hK.le m (I := I)
    (fun j _ ↦ hIK_meas (t j)) (fun j ω ↦ hIK_val (t j) ω) hI_anti
    (fun j _ ω hIj ↦ by
      have h1 := (ofReal_abs_le_dyadicSup (M := N) (k := m) (i := j) le_rfl ω).trans
        (hIK_N (t j) ω hIj)
      exact (ENNReal.ofReal_le_ofReal_iff hK.le).mp h1)
  have hdN_L2 : ∀ j, MemLp (dN j) 2 P := fun j ↦ by
    have h1 : dN j = fun ω ↦ superprocessTestMartingale X f (t (j + 1)) ω -
        superprocessTestMartingale X f (t j) ω := by ext ω; simp [dN, N]
    rw [h1]
    exact (hmp.2.1 (t (j + 1))).1.sub (hmp.2.1 (t j)).1
  have hU_L2 : MemLp U 2 P := by
    have hU_meas : AEStronglyMeasurable U P := by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range L) fun j _ ↦ ?_
      have h1 : AEStronglyMeasurable (I (j + 1)) P :=
        ((hIK_meas (t (j + 1))).mono (ℱ.le _)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun ω ↦ (dN j ω) ^ 2) P :=
        (hdN_L2 j).aestronglyMeasurable.pow 2
      exact h1.mul h2
    exact (memLp_two_iff_integrable_sq hU_meas).mpr hU_bound.1
  have hsum_dN2_eq : ∫ ω, (∑ j ∈ Finset.range L, (dN j ω) ^ 2) ∂P =
      ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ (hdN_L2 j).integrable_sq]
    have hterm : ∀ j ∈ Finset.range L, ∫ ω, (dN j ω) ^ 2 ∂P =
        ∫ ω, (superprocessQuadVar g X f (t (j + 1)) ω - superprocessQuadVar g X f (t j) ω) ∂P := by
      intro j _
      have heq := hX.integral_mul_sq_testMartingale_sub_eq hf
        (dyadicPt_mono a b m (Nat.le_succ j)) (W := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
        (C_W := 1) (fun _ ↦ by norm_num)
      simpa only [dN, N, sub_sub_sub_cancel_right, one_mul] using heq
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum (Finset.range L)
      (f := fun j ω ↦ superprocessQuadVar g X f (t (j + 1)) ω -
        superprocessQuadVar g X f (t j) ω)
      (fun j _ ↦ (hmp.2.1 (t (j + 1))).2.sub (hmp.2.1 (t j)).2)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_range_sub (fun j ↦ superprocessQuadVar g X f (t j) ω) L]
    simp only [t, L, dyadicPt_end hab m, dyadicPt_zero]
  have hS_L2 : MemLp S 2 P := by
    have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range L, (dN j ω) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range L) fun j _ ↦
        (hdN_L2 j).aestronglyMeasurable.pow 2
    have hS_meas : AEStronglyMeasurable S P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hsum_meas
    refine (memLp_two_iff_integrable_sq hS_meas).mpr ?_
    have hsq : (fun ω ↦ (S ω) ^ 2) = fun ω ↦ ∑ j ∈ Finset.range L, (dN j ω) ^ 2 := by
      ext ω; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsq]
    exact integrable_finsetSum _ fun j _ ↦ (hdN_L2 j).integrable_sq
  -- Pointwise a.e. domination of `|Z * ∑ Rem|`
  let G : Ω → ℝ := fun ω ↦
    C_Z * ((M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ) * S ω +
      (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
      (2 / 3 : ℝ) * (maxN ω * U ω) +
      (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
      maxN ω * maxD ω +
      (1 / 2 : ℝ) * (maxD ω) ^ 2 +
      (maxA ω) ^ 2)
  have hae_dom : ∀ᵐ ω ∂P, |Z ω * ∑ j ∈ Finset.range L, Rem j ω| ≤ G ω := by
    filter_upwards [hY_path, hΔ_path] with ω hωY hωΔ
    have hhint : IntegrableOn (fun r ↦ measurePairing (Δ f) (X r ω)) (Ioc (0 : ℝ≥0) b) nnvolume :=
      (hωΔ.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hmaxN_nn : 0 ≤ maxN ω := by
      have h0 : 0 ∈ Finset.range L := Finset.mem_range.mpr (by positivity)
      exact (abs_nonneg _).trans (hmaxN_ge 0 h0 ω)
    have hmaxD_nn : 0 ≤ maxD ω := by
      have h0 : 0 ∈ Finset.range L := Finset.mem_range.mpr (by positivity)
      exact (abs_nonneg _).trans (hmaxD_ge 0 h0 ω)
    have hsum_jump : ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) ≤ 1 := by
      have h1 : ∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω) = I 0 ω - I L ω := by
        have := Finset.sum_range_sub (fun j ↦ -I j ω) L
        simpa [sub_eq_add_neg, add_comm] using this
      rw [h1]; linarith [hI_le1 0 ω, hI_nn L ω]
    have hterm_le : ∀ j ∈ Finset.range L, |Rem j ω| ≤
        (M2 * K * δ) * |dN j ω| +
        (1 / 2 : ℝ) * (M2 * K * δ) ^ 2 +
        (2 / 3 : ℝ) * (maxN ω * (I (j + 1) ω * (dN j ω) ^ 2)) +
        (2 / 3 : ℝ) * (M2 * K * δ) ^ 3 +
        (I j ω - I (j + 1) ω) * (maxN ω * maxD ω + (1 / 2 : ℝ) * (maxD ω) ^ 2 +
          (maxA ω) ^ 2) := by
      intro j hj
      have hj_lt : j < L := Finset.mem_range.mp hj
      have hdA_eq : dA j ω = dN j ω + dD j ω := by
        have hle := dyadicPt_mono a b m (Nat.le_succ j)
        have hunion : Ioc (0 : ℝ≥0) (t j) ∪ Ioc (t j) (t (j + 1)) = Ioc (0 : ℝ≥0) (t (j + 1)) :=
          Ioc_union_Ioc_eq_Ioc bot_le hle
        have h1 := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hhint.mono_set (Ioc_subset_Ioc_right (dyadicPt_le hab m j)))
          (hhint.mono_set (Ioc_subset_Ioc bot_le (dyadicPt_le hab m (j + 1))))
        rw [hunion] at h1
        simp only [dA, dN, dD, A, N, superprocessTestMartingale_def]; linarith
      set R3j := Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω) +
          Real.exp (-A (t j) ω) * dA j ω - (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dA j ω) ^ 2
      have hR3_quad : |R3j| ≤ (1 / 6 : ℝ) * |dA j ω| ^ 3 :=
        abs_exp_neg_sub_quad_le (hA_nn (t j) ω) (hA_nn (t (j + 1)) ω)
      have hR3_lin : |R3j| ≤ (dA j ω) ^ 2 := by
        have h1 := abs_exp_neg_sub_linear_le (hA_nn (t j) ω) (hA_nn (t (j + 1)) ω)
        have h2 : |(1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dA j ω) ^ 2| ≤
            (1 / 2 : ℝ) * (dA j ω) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_pos (hexp_pos (t j) ω), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hexp_le1 (t j) ω) (by norm_num)).trans
              (by rw [mul_one]))
            (sq_nonneg _)
        have htri : |R3j| ≤
            |Real.exp (-A (t (j + 1)) ω) - Real.exp (-A (t j) ω) +
              Real.exp (-A (t j) ω) * dA j ω| +
            |(1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dA j ω) ^ 2| := abs_sub _ _
        calc |R3j| ≤ (1 / 2 : ℝ) * (dA j ω) ^ 2 + (1 / 2 : ℝ) * (dA j ω) ^ 2 :=
              htri.trans (add_le_add h1 h2)
          _ = (dA j ω) ^ 2 := by ring
      have hsplit : Rem j ω =
          (I (j + 1) ω * Real.exp (-A (t j) ω) * (dN j ω * dD j ω) +
            (1 / 2 : ℝ) * I (j + 1) ω * Real.exp (-A (t j) ω) * (dD j ω) ^ 2 +
            I (j + 1) ω * R3j) +
          (I j ω - I (j + 1) ω) * (Real.exp (-A (t j) ω) * (dN j ω * dD j ω) +
            (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dD j ω) ^ 2 + R3j) := by
        rw [hRem_def j ω]; dsimp only [I, A, N, dA, dN, dD, R3j]; ring
      have hpart1 : |I (j + 1) ω * Real.exp (-A (t j) ω) * (dN j ω * dD j ω) +
            (1 / 2 : ℝ) * I (j + 1) ω * Real.exp (-A (t j) ω) * (dD j ω) ^ 2 +
            I (j + 1) ω * R3j| ≤
          (M2 * K * δ) * |dN j ω| + (1 / 2 : ℝ) * (M2 * K * δ) ^ 2 +
          (2 / 3 : ℝ) * (maxN ω * (I (j + 1) ω * (dN j ω) ^ 2)) +
          (2 / 3 : ℝ) * (M2 * K * δ) ^ 3 := by
        rcases hIK_val (t (j + 1)) ω with h0 | h1
        · have hI0 : I (j + 1) ω = 0 := h0
          rw [hI0]; simp only [zero_mul, mul_zero, zero_add, abs_zero]
          positivity
        · have hI1 : I (j + 1) ω = 1 := h1
          have hdD_le : |dD j ω| ≤ M2 * K * δ := by
            have hsupY := hIK_Y (t (j + 1)) ω h1
            have hbd_r : ∀ r ∈ Ioc (t j) (t (j + 1)),
                ‖measurePairing (Δ f) (X r ω)‖ ≤ M2 * K := fun r hr ↦ by
              have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
              have hr_mem : r ∈ Icc a (t (j + 1)) := ⟨(le_dyadicPt a b m j).trans hr.1.le, hr.2⟩
              have ht1_mem : t (j + 1) ∈ Icc a b := ⟨le_dyadicPt a b m _, dyadicPt_le hab m _⟩
              have hY_le : (X r ω).real Set.univ ≤ K :=
                (le_abs_self _).trans (abs_le_of_dyadicSup_le hab_lt hωY ht1_mem hK.le hsupY hr_mem)
              rw [Real.norm_eq_abs]
              exact (measurePairing_abs_le hM2).trans (mul_le_mul_of_nonneg_left hY_le hM2_nn)
            have hnorm := norm_setIntegral_le_of_norm_le_const
              (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top) hbd_r
            rw [Real.norm_eq_abs, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal,
              NNReal.coe_sub (dyadicPt_mono a b m (Nat.le_succ j)), dyadicPt_coe_sub hab hj_lt]
              at hnorm
            exact hnorm.trans (by rw [mul_comm])
          have ha1 : |I (j + 1) ω * Real.exp (-A (t j) ω) * (dN j ω * dD j ω)| ≤
              (M2 * K * δ) * |dN j ω| := by
            rw [hI1, one_mul, abs_mul, abs_mul, abs_of_pos (hexp_pos (t j) ω)]
            calc Real.exp (-A (t j) ω) * (|dN j ω| * |dD j ω|)
                ≤ 1 * (|dN j ω| * (M2 * K * δ)) :=
                  mul_le_mul (hexp_le1 (t j) ω) (mul_le_mul_of_nonneg_left hdD_le (abs_nonneg _))
                    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
              _ = (M2 * K * δ) * |dN j ω| := by ring
          have ha2 : |(1 / 2 : ℝ) * I (j + 1) ω * Real.exp (-A (t j) ω) * (dD j ω) ^ 2| ≤
              (1 / 2 : ℝ) * (M2 * K * δ) ^ 2 := by
            rw [hI1, mul_one, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_pos (hexp_pos (t j) ω), abs_of_nonneg (sq_nonneg _)]
            have hsqD : (dD j ω) ^ 2 ≤ (M2 * K * δ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdD_le 2
            calc (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dD j ω) ^ 2
                ≤ ((1 / 2 : ℝ) * 1) * (M2 * K * δ) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le1 (t j) ω) (by norm_num)) hsqD
                    (sq_nonneg _) (by norm_num)
              _ = (1 / 2 : ℝ) * (M2 * K * δ) ^ 2 := by ring
          have ha3 : |I (j + 1) ω * R3j| ≤
              (2 / 3 : ℝ) * (maxN ω * (I (j + 1) ω * (dN j ω) ^ 2)) +
              (2 / 3 : ℝ) * (M2 * K * δ) ^ 3 := by
            rw [hI1, one_mul, one_mul]
            have hcub : |dA j ω| ^ 3 ≤ 4 * (|dN j ω| ^ 3 + |dD j ω| ^ 3) := by
              have htri : |dA j ω| ≤ |dN j ω| + |dD j ω| := by rw [hdA_eq]; exact abs_add_le _ _
              have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 3
              have hdiff : 0 ≤ 3 * (|dN j ω| + |dD j ω|) * (|dN j ω| - |dD j ω|) ^ 2 :=
                mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
                  (sq_nonneg _)
              have halg : (|dN j ω| + |dD j ω|) ^ 3 ≤ 4 * (|dN j ω| ^ 3 + |dD j ω| ^ 3) := by
                have heq : 4 * (|dN j ω| ^ 3 + |dD j ω| ^ 3) - (|dN j ω| + |dD j ω|) ^ 3 =
                    3 * (|dN j ω| + |dD j ω|) * (|dN j ω| - |dD j ω|) ^ 2 := by ring
                exact sub_nonneg.mp (heq ▸ hdiff)
              exact hpow.trans halg
            have hN3 : |dN j ω| ^ 3 ≤ maxN ω * (dN j ω) ^ 2 := by
              have hNle : |dN j ω| ≤ maxN ω := by
                simpa only [dN, N, sub_sub_sub_cancel_right] using hmaxN_ge j hj ω
              calc |dN j ω| ^ 3 = |dN j ω| * |dN j ω| ^ 2 := by ring
                _ = |dN j ω| * (dN j ω) ^ 2 := by rw [sq_abs]
                _ ≤ maxN ω * (dN j ω) ^ 2 := mul_le_mul_of_nonneg_right hNle (sq_nonneg _)
            have hD3 : |dD j ω| ^ 3 ≤ (M2 * K * δ) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) hdD_le 3
            calc |R3j| ≤ (1 / 6 : ℝ) * |dA j ω| ^ 3 := hR3_quad
              _ ≤ (1 / 6 : ℝ) * (4 * (|dN j ω| ^ 3 + |dD j ω| ^ 3)) :=
                mul_le_mul_of_nonneg_left hcub (by norm_num)
              _ ≤ (1 / 6 : ℝ) * (4 * (maxN ω * (dN j ω) ^ 2 + (M2 * K * δ) ^ 3)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (add_le_add hN3 hD3) (by norm_num)) (by norm_num)
              _ = (2 / 3 : ℝ) * (maxN ω * (dN j ω) ^ 2) + (2 / 3 : ℝ) * (M2 * K * δ) ^ 3 := by ring
          calc |I (j + 1) ω * Real.exp (-A (t j) ω) * (dN j ω * dD j ω) +
                (1 / 2 : ℝ) * I (j + 1) ω * Real.exp (-A (t j) ω) * (dD j ω) ^ 2 +
                I (j + 1) ω * R3j|
              ≤ |I (j + 1) ω * Real.exp (-A (t j) ω) * (dN j ω * dD j ω)| +
                |(1 / 2 : ℝ) * I (j + 1) ω * Real.exp (-A (t j) ω) * (dD j ω) ^ 2| +
                |I (j + 1) ω * R3j| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ ((M2 * K * δ) * |dN j ω| + (1 / 2 : ℝ) * (M2 * K * δ) ^ 2) +
                ((2 / 3 : ℝ) * (maxN ω * (I (j + 1) ω * (dN j ω) ^ 2)) +
                  (2 / 3 : ℝ) * (M2 * K * δ) ^ 3) := add_le_add (add_le_add ha1 ha2) ha3
            _ = (M2 * K * δ) * |dN j ω| + (1 / 2 : ℝ) * (M2 * K * δ) ^ 2 +
                (2 / 3 : ℝ) * (maxN ω * (I (j + 1) ω * (dN j ω) ^ 2)) +
                (2 / 3 : ℝ) * (M2 * K * δ) ^ 3 := by ring
      have hpart2 : |(I j ω - I (j + 1) ω) * (Real.exp (-A (t j) ω) * (dN j ω * dD j ω) +
            (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dD j ω) ^ 2 + R3j)| ≤
          (I j ω - I (j + 1) ω) * (maxN ω * maxD ω + (1 / 2 : ℝ) * (maxD ω) ^ 2 +
            (maxA ω) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hI_anti j ω))]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hI_anti j ω))
        have hNle : |dN j ω| ≤ maxN ω := by
          simpa only [dN, N, sub_sub_sub_cancel_right] using hmaxN_ge j hj ω
        have hDle : |dD j ω| ≤ maxD ω := hmaxD_ge j hj ω
        have hAle : |dA j ω| ≤ maxA ω := hmaxA_ge j hj ω
        have hb1 : |Real.exp (-A (t j) ω) * (dN j ω * dD j ω)| ≤ maxN ω * maxD ω := by
          rw [abs_mul, abs_mul, abs_of_pos (hexp_pos (t j) ω)]
          calc Real.exp (-A (t j) ω) * (|dN j ω| * |dD j ω|)
              ≤ 1 * (maxN ω * maxD ω) := mul_le_mul (hexp_le1 (t j) ω)
                (mul_le_mul hNle hDle (abs_nonneg _) hmaxN_nn) (by positivity) zero_le_one
            _ = maxN ω * maxD ω := one_mul _
        have hb2 : |(1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dD j ω) ^ 2| ≤
            (1 / 2 : ℝ) * (maxD ω) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_pos (hexp_pos (t j) ω), abs_of_nonneg (sq_nonneg _)]
          have hsqD : (dD j ω) ^ 2 ≤ (maxD ω) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDle 2
          calc (1 / 2 : ℝ) * Real.exp (-A (t j) ω) * (dD j ω) ^ 2
              ≤ ((1 / 2 : ℝ) * 1) * (maxD ω) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le1 (t j) ω) (by norm_num)) hsqD
                  (sq_nonneg _) (by norm_num)
            _ = (1 / 2 : ℝ) * (maxD ω) ^ 2 := by ring
        have hb3 : |R3j| ≤ (maxA ω) ^ 2 := by
          calc |R3j| ≤ (dA j ω) ^ 2 := hR3_lin
            _ = |dA j ω| ^ 2 := (sq_abs _).symm
            _ ≤ (maxA ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAle 2
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hb1 hb2) hb3)
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
    have hsum_le : |∑ j ∈ Finset.range L, Rem j ω| ≤
        (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ) * S ω +
        (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
        (2 / 3 : ℝ) * (maxN ω * U ω) +
        (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
        maxN ω * maxD ω +
        (1 / 2 : ℝ) * (maxD ω) ^ 2 +
        (maxA ω) ^ 2 := by
      have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at h1
      have hcs : ∑ j ∈ Finset.range L, |dN j ω| ≤ Real.sqrt (L : ℝ) * S ω :=
        finset_sum_abs_le_sqrt_mul_sqrt L (fun j ↦ dN j ω)
      have hcoeff1 : M2 * K * δ * Real.sqrt (L : ℝ) =
          M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ := by
        have hsq : δ * Real.sqrt (L : ℝ) = Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ := by
          rw [← Real.sqrt_mul hba_pos.le]
          have h1' : ((b : ℝ) - (a : ℝ)) * δ = δ ^ 2 * (L : ℝ) := by
            simp only [δ]; field_simp [hL_pos.ne']
          rw [h1', Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
        linarith [show M2 * K * (δ * Real.sqrt (L : ℝ)) =
          M2 * K * (Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ) by rw [hsq]]
      have ht1 : M2 * K * δ * ∑ j ∈ Finset.range L, |dN j ω| ≤
          M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ * S ω := by
        calc M2 * K * δ * ∑ j ∈ Finset.range L, |dN j ω|
            ≤ M2 * K * δ * (Real.sqrt (L : ℝ) * S ω) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = M2 * K * δ * Real.sqrt (L : ℝ) * S ω := by ring
          _ = M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ * S ω := by rw [hcoeff1]
      have ht2 : (1 / 2 : ℝ) * ((L : ℝ) * (M2 * K * δ) ^ 2) =
          (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ := by
        simp only [δ]; field_simp [hL_pos.ne']
      have ht4 : (2 / 3 : ℝ) * ((L : ℝ) * (M2 * K * δ) ^ 3) =
          (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 := by
        simp only [δ]; field_simp [hL_pos.ne']
      have ht5 : (∑ j ∈ Finset.range L, (I j ω - I (j + 1) ω)) *
          (maxN ω * maxD ω + (1 / 2 : ℝ) * (maxD ω) ^ 2 + (maxA ω) ^ 2) ≤
          maxN ω * maxD ω + (1 / 2 : ℝ) * (maxD ω) ^ 2 + (maxA ω) ^ 2 := by
        have hnn : 0 ≤ maxN ω * maxD ω + (1 / 2 : ℝ) * (maxD ω) ^ 2 + (maxA ω) ^ 2 := by
          positivity
        calc _ ≤ 1 * (maxN ω * maxD ω + (1 / 2 : ℝ) * (maxD ω) ^ 2 + (maxA ω) ^ 2) :=
              mul_le_mul_of_nonneg_right hsum_jump hnn
          _ = _ := one_mul _
      have ht3 : ∑ j ∈ Finset.range L, I (j + 1) ω * (dN j ω) ^ 2 = U ω := rfl
      rw [ht2, ht4, ht3] at h1
      exact (h1.trans (add_le_add (add_le_add (add_le_add (add_le_add ht1 le_rfl) le_rfl) le_rfl)
        ht5)).trans (le_of_eq (by ring))
    rw [abs_mul]
    exact mul_le_mul (hCZ ω) hsum_le (abs_nonneg _) hCZ_nn
  -- Integrate the domination bound
  let f1 : Ω → ℝ := fun ω ↦ (M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ) * S ω
  let f2 : Ω → ℝ := fun _ ↦ (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ
  let f3 : Ω → ℝ := fun ω ↦ (2 / 3 : ℝ) * (maxN ω * U ω)
  let f4 : Ω → ℝ := fun _ ↦ (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2
  let f5 : Ω → ℝ := fun ω ↦ maxN ω * maxD ω
  let f6 : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (maxD ω) ^ 2
  let f7 : Ω → ℝ := fun ω ↦ (maxA ω) ^ 2
  have h1_int : Integrable f1 P := (hS_L2.integrable one_le_two).const_mul _
  have h2_int : Integrable f2 P := integrable_const _
  have h3_int : Integrable f3 P := (hmaxN_L2.integrable_mul hU_L2).const_mul _
  have h4_int : Integrable f4 P := integrable_const _
  have h5_int : Integrable f5 P := hmaxN_L2.integrable_mul hmaxD_L2
  have h6_int : Integrable f6 P := hmaxD_L2.integrable_sq.const_mul _
  have h7_int : Integrable f7 P := hmaxA_L2.integrable_sq
  have hG_int : Integrable G P :=
    ((((((h1_int.add h2_int).add h3_int).add h4_int).add h5_int).add h6_int).add h7_int).const_mul
      C_Z
  have hZsum_int : Integrable (fun ω ↦ Z ω * ∑ j ∈ Finset.range L, Rem j ω) P :=
    (integrable_finsetSum _ hRem_int).congr (ae_of_all _ fun ω ↦ by dsimp only; rw [Finset.mul_sum])
  have hle_G : |∫ ω, Z ω * ∑ j ∈ Finset.range L, Rem j ω ∂P| ≤ ∫ ω, G ω ∂P :=
    abs_integral_le_integral_abs.trans (integral_mono_ae hZsum_int.abs hG_int hae_dom)
  have hG_eval : ∫ ω, G ω ∂P =
      C_Z * ((M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ) * ∫ ω, S ω ∂P +
        (1 / 2 : ℝ) * (M2 * K) ^ 2 * ((b : ℝ) - (a : ℝ)) * δ +
        (2 / 3 : ℝ) * ∫ ω, maxN ω * U ω ∂P +
        (2 / 3 : ℝ) * (M2 * K) ^ 3 * ((b : ℝ) - (a : ℝ)) * δ ^ 2 +
        ∫ ω, maxN ω * maxD ω ∂P +
        (1 / 2 : ℝ) * ∫ ω, (maxD ω) ^ 2 ∂P +
        ∫ ω, (maxA ω) ^ 2 ∂P) := by
    change ∫ ω, C_Z * ((((((f1 + f2) + f3) + f4) + f5) + f6) + f7) ω ∂P = _
    rw [integral_const_mul,
      integral_add' (((((h1_int.add h2_int).add h3_int).add h4_int).add h5_int).add h6_int) h7_int,
      integral_add' ((((h1_int.add h2_int).add h3_int).add h4_int).add h5_int) h6_int,
      integral_add' (((h1_int.add h2_int).add h3_int).add h4_int) h5_int,
      integral_add' ((h1_int.add h2_int).add h3_int) h4_int,
      integral_add' (h1_int.add h2_int) h3_int,
      integral_add' h1_int h2_int]
    dsimp only [f1, f2, f3, f4, f5, f6, f7]
    rw [integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hCS_S : ∫ ω, S ω ∂P ≤
      Real.sqrt (∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P) := by
    have h1 := integral_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ)) hS_L2
    simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at h1
    have hsqS : (fun ω ↦ (S ω) ^ 2) = fun ω ↦ ∑ j ∈ Finset.range L, (dN j ω) ^ 2 := by
      ext ω; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsqS, hsum_dN2_eq] at h1
    exact h1
  have hCS_NU : ∫ ω, maxN ω * U ω ∂P ≤
      Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) *
        Real.sqrt (3 * K ^ 4 + 24 * K ^ 2 *
          ∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P) := by
    refine (integral_mul_le_sqrt_mul_sqrt hmaxN_L2 hU_L2).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU_bound.2) (Real.sqrt_nonneg _)
  have hCS_ND : ∫ ω, maxN ω * maxD ω ∂P ≤
      Real.sqrt (∫ ω, (maxN ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (maxD ω) ^ 2 ∂P) :=
    integral_mul_le_sqrt_mul_sqrt hmaxN_L2 hmaxD_L2
  rw [hG_eval] at hle_G
  refine hle_G.trans (mul_le_mul_of_nonneg_left ?_ hCZ_nn)
  have h1' : M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ * ∫ ω, S ω ∂P ≤
      M2 * K * Real.sqrt ((b : ℝ) - (a : ℝ)) * Real.sqrt δ *
        Real.sqrt (∫ ω, (superprocessQuadVar g X f b ω - superprocessQuadVar g X f a ω) ∂P) :=
    mul_le_mul_of_nonneg_left hCS_S (by positivity)
  linarith


end DyadicTools

end ProbabilityTheory
