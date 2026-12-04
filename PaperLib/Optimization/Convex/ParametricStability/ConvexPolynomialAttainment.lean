module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attainment of Convex Polynomial Programs (Belousov–Klatte Theorem)

This module proves the **Belousov–Klatte Frank–Wolfe-type theorem (2002)** for convex polynomial
programs on `Fin n → ℝ`:

- **Univariate convex polynomial recession dichotomy**: any univariate real polynomial `q` that is
  convex on `ℝ` and bounded above on `[0, ∞)` has `q.natDegree ≤ 1` and linear coefficient `≤ 0`
  (`PaperLib.Optimization.exists_linear_of_convexOn_polynomial_bddAbove_Ici`).
- **Multivariate convex polynomial ray affinity**: if `p : MvPolynomial (Fin n) ℝ` has convex
  evaluation on `ℝⁿ` and is bounded above along a single ray `{x₀ + t • d | t ≥ 0}`, then there
  exists a global constant `c ≤ 0` such that `eval (y + t • d) p = eval y p + c * t` for every
  `y : Fin n → ℝ` and every `t : ℝ`
  (`PaperLib.Optimization.exists_affine_along_dir_of_convexOn_mvPolynomial`).
- **Belousov–Klatte attainment theorem**: for convex multivariate polynomials
  `f : MvPolynomial (Fin n) ℝ` and `g : Fin s → MvPolynomial (Fin n) ℝ`, if the feasible set
  `K = {x : Fin n → ℝ | ∀ i, MvPolynomial.eval x (g i) ≤ 0}` is nonempty and `eval · f` is
  bounded below on `K`, then `eval · f` attains its global minimum on `K`
  (`PaperLib.Optimization.exists_isMinOn_convex_mvPolynomial`).
- **Sharpness witnesses**: a nontrivial quartic-constrained convex polynomial program attaining its
  minimum on a non-polyhedral unbounded domain, and a non-polynomial convex rational witness
  `x ↦ (x + 1)⁻¹` on `[0, ∞)` showing that polynomiality cannot be omitted.

## Main declarations

- `PaperLib.Optimization.rayPoly`, `PaperLib.Optimization.eval_rayPoly`,
  `PaperLib.Optimization.exists_linear_of_convexOn_polynomial_bddAbove_Ici`,
  `PaperLib.Optimization.exists_affine_along_dir_of_convexOn_mvPolynomial`.
- `PaperLib.Optimization.exists_isMinOn_convex_mvPolynomial`.
- `PaperLib.Optimization.exists_nontrivial_convex_mvPolynomial_attainment`,
  `PaperLib.Optimization.exists_nonpolynomial_convex_not_attained`.
-/

public section

open Filter Set Topology
open scoped Polynomial

namespace PaperLib.Optimization

/-! ### Continuity of multivariate polynomial evaluation and ray restrictions -/

section RayPolynomial

/-- Continuity of `x ↦ MvPolynomial.eval x p` on `Fin n → ℝ`. -/
theorem continuous_eval_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q := by
      ext x; exact map_add (MvPolynomial.eval x) p q
    rw [this]
    exact hp.add hq
  | mul_X p i hp =>
    have : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i := by
      ext x; simp [map_mul, MvPolynomial.eval_X]
    rw [this]
    exact hp.mul (continuous_apply i)

/-- The univariate polynomial `t ↦ MvPolynomial.eval (x + t • d) p` obtained by restricting a
multivariate polynomial `p : MvPolynomial (Fin n) ℝ` to the line `t ↦ x + t • d`. -/
@[expose] noncomputable def rayPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x d : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (d i) * Polynomial.X) p

/-- Definitional equality for `PaperLib.Optimization.rayPoly`. -/
theorem rayPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x d : Fin n → ℝ) :
    rayPoly p x d =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (d i) * Polynomial.X) p := rfl

/-- Evaluating `rayPoly p x d` at `t : ℝ` equals `MvPolynomial.eval (x + t • d) p`. -/
@[simp, grind =]
theorem eval_rayPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x d : Fin n → ℝ) (t : ℝ) :
    (rayPoly p x d).eval t = MvPolynomial.eval (x + t • d) p := by
  rw [rayPoly_def]
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, hp, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm (d i) t]

/-- Auxiliary lemma: a univariate real polynomial `q` whose evaluation is convex on `ℝ` and
bounded above on `[0, ∞)` is affine with nonpositive slope: `q.eval t = q.eval 0 + c * t` for some
`c ≤ 0`. -/
theorem exists_linear_of_convexOn_polynomial_bddAbove_Ici (q : ℝ[X])
    (hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ q.eval t))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → q.eval t ≤ M) :
    ∃ c : ℝ, c ≤ 0 ∧ ∀ t : ℝ, q.eval t = q.eval 0 + c * t := by
  obtain ⟨M, hM⟩ := hbdd
  have hdeg : q.natDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hk2 : 2 ≤ q.natDegree := hgt
    have hq_ne : q ≠ 0 := by
      intro h0
      simp [h0] at hk2
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    let k : ℕ := q.natDegree
    have hk_pos : 0 < k := by omega
    have hlim_q : Tendsto (fun t : ℝ ↦ q.eval t / t ^ k) atTop (𝓝 q.leadingCoeff) := by
      have hsum : ∀ t : ℝ, t ≠ 0 →
          q.eval t / t ^ k = ∑ j ∈ Finset.range (k + 1), q.coeff j * t ^ j / t ^ k := by
        intro t _
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self k), Finset.sum_div]
      have htend_term : ∀ j ∈ Finset.range (k + 1),
          Tendsto (fun t : ℝ ↦ q.coeff j * t ^ j / t ^ k) atTop
            (𝓝 (if j = k then q.coeff k else 0)) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjeq : j = k
        · subst hjeq
          simp only [↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hpow_ne : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
          rw [mul_div_cancel_right₀ _ hpow_ne]
        · simp only [hjeq, ↓reduceIte]
          have hjlt : j < k := lt_of_le_of_ne hjk hjeq
          have hpow_atTop : Tendsto (fun t : ℝ ↦ t ^ (k - j)) atTop atTop :=
            tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hjlt)
          have hdiv0 : Tendsto (fun t : ℝ ↦ q.coeff j / t ^ (k - j)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hpow_atTop
          refine hdiv0.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hk_eq : k = j + (k - j) := (Nat.add_sub_cancel' hjk).symm
          conv_rhs => rw [hk_eq, pow_add]
          field_simp [pow_ne_zero j ht.ne', pow_ne_zero (k - j) ht.ne']
      have hlim_sum : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range (k + 1), q.coeff j * t ^ j / t ^ k)
          atTop (𝓝 (∑ j ∈ Finset.range (k + 1), if j = k then q.coeff k else 0)) := by
        have hgen : ∀ S : Finset ℕ, (∀ j ∈ S, Tendsto (fun t : ℝ ↦ q.coeff j * t ^ j / t ^ k)
            atTop (𝓝 (if j = k then q.coeff k else 0))) →
            Tendsto (fun t : ℝ ↦ ∑ j ∈ S, q.coeff j * t ^ j / t ^ k) atTop
              (𝓝 (∑ j ∈ S, if j = k then q.coeff k else 0)) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            simp
          | @insert a s has ih =>
            intro hstep
            have ha := hstep a (Finset.mem_insert_self a s)
            have hs := ih (fun j hj ↦ hstep j (Finset.mem_insert_of_mem hj))
            simpa [Finset.sum_insert has] using ha.add hs
        exact hgen (Finset.range (k + 1)) htend_term
      have hsum_val : (∑ j ∈ Finset.range (k + 1), if j = k then q.coeff k else 0) =
          q.leadingCoeff := by
        rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k (fun _ ↦ q.coeff k)]
        have hkmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        simp only [hkmem, ↓reduceIte]
        exact Polynomial.coeff_natDegree
      rw [hsum_val] at hlim_sum
      refine hlim_sum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hsum t ht.ne').symm
    rcases lt_or_gt_of_ne hlc_ne with hlc_neg | hlc_pos
    · -- Leading coefficient negative with degree ≥ 2 contradicts `q(2 t) - 2 q(t) + q(0) ≥ 0`.
      let r : ℝ[X] :=
        q.comp (Polynomial.C 2 * Polynomial.X) - Polynomial.C 2 * q + Polynomial.C (q.eval 0)
      have hr_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ r.eval t := by
        intro t _
        have hmid := hconv.2 (Set.mem_univ (2 * t)) (Set.mem_univ (0 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul, mul_zero, add_zero] at hmid
        have harg : (1 / 2 : ℝ) * (2 * t) = t := by ring
        rw [harg] at hmid
        have hev : r.eval t = q.eval (2 * t) - 2 * q.eval t + q.eval 0 := by
          simp [r, Polynomial.eval_comp]
        linarith
      have h2k : (2 : ℝ) < (2 : ℝ) ^ k := by
        have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) hk2
        norm_num at hpow ⊢
        linarith
      have hlim_q2 : Tendsto (fun t : ℝ ↦ q.eval (2 * t) / t ^ k) atTop
          (𝓝 ((2 : ℝ) ^ k * q.leadingCoeff)) := by
        have hcomp : Tendsto (fun t : ℝ ↦ q.eval (2 * t) / (2 * t) ^ k) atTop
            (𝓝 q.leadingCoeff) :=
          hlim_q.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        have hmul := hcomp.const_mul ((2 : ℝ) ^ k)
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [mul_pow]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [h2ne, pow_ne_zero k ht.ne']
      have hlim_const : Tendsto (fun t : ℝ ↦ q.eval 0 / t ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk_pos.ne')
      have hlim_r : Tendsto (fun t : ℝ ↦ r.eval t / t ^ k) atTop
          (𝓝 (((2 : ℝ) ^ k - 2) * q.leadingCoeff)) := by
        have hcomb := (hlim_q2.sub (hlim_q.const_mul 2)).add hlim_const
        have hval : (2 : ℝ) ^ k * q.leadingCoeff - 2 * q.leadingCoeff + 0 =
            ((2 : ℝ) ^ k - 2) * q.leadingCoeff := by ring
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        have hev : r.eval t = q.eval (2 * t) - 2 * q.eval t + q.eval 0 := by
          simp [r, Polynomial.eval_comp]
        rw [hev]
        ring
      have hneg_lim : ((2 : ℝ) ^ k - 2) * q.leadingCoeff < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hlc_neg
      have hev_neg : ∀ᶠ t : ℝ in atTop, r.eval t / t ^ k < 0 :=
        hlim_r.eventually (Iio_mem_nhds hneg_lim)
      obtain ⟨t, ht_pos, ht_neg⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev_neg).exists
      have hnonneg : 0 ≤ r.eval t / t ^ k :=
        div_nonneg (hr_nonneg t ht_pos.le) (pow_nonneg ht_pos.le k)
      linarith
    · -- Leading coefficient positive with degree ≥ 2 contradicts boundedness above on `[0, ∞)`.
      have hev_pos : ∀ᶠ t : ℝ in atTop, q.leadingCoeff / 2 < q.eval t / t ^ k :=
        hlim_q.eventually (Ioi_mem_nhds (half_lt_self hlc_pos))
      have hpow_atTop : Tendsto (fun t : ℝ ↦ t ^ k) atTop atTop :=
        tendsto_pow_atTop hk_pos.ne'
      have hev_big : ∀ᶠ t : ℝ in atTop, (max 0 M + 1) / (q.leadingCoeff / 2) < t ^ k :=
        hpow_atTop.eventually_gt_atTop _
      obtain ⟨t, ⟨ht_pos, ht_q⟩, ht_big⟩ :=
        (((eventually_gt_atTop (0 : ℝ)).and hev_pos).and hev_big).exists
      have htk_pos : 0 < t ^ k := pow_pos ht_pos k
      have hqt_gt : (q.leadingCoeff / 2) * t ^ k < q.eval t :=
        (lt_div_iff₀ htk_pos).mp ht_q
      have hmul_gt : max 0 M + 1 < (q.leadingCoeff / 2) * t ^ k := by
        have h := mul_lt_mul_of_pos_left ht_big (half_pos hlc_pos)
        rwa [mul_div_cancel₀ _ (half_pos hlc_pos).ne'] at h
      linarith [hM t ht_pos.le, le_max_right (0 : ℝ) M]
  have hlin : ∀ t : ℝ, q.eval t = q.coeff 0 + q.coeff 1 * t := by
    intro t
    rw [Polynomial.eval_eq_sum_range' (by omega : q.natDegree < 2), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [mul_comm]
  have h0 : q.eval 0 = q.coeff 0 := by simp [hlin 0]
  have hc_nonpos : q.coeff 1 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let t : ℝ := max 0 ((M - q.coeff 0 + 1) / q.coeff 1)
    have ht_nn : 0 ≤ t := le_max_left _ _
    have hle := hM t ht_nn
    rw [hlin t] at hle
    have hge : (M - q.coeff 0 + 1) / q.coeff 1 ≤ t := le_max_right _ _
    have hmul : M - q.coeff 0 + 1 ≤ q.coeff 1 * t := by
      have := mul_le_mul_of_nonneg_left hge hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  exact ⟨q.coeff 1, hc_nonpos, fun t ↦ by rw [h0, hlin t]⟩

/-- **Belousov–Klatte ray affinity lemma**: if `p : MvPolynomial (Fin n) ℝ` has convex evaluation
on `ℝⁿ` and is bounded above along a ray `{x₀ + t • d | t ≥ 0}`, then there exists a global
constant `c ≤ 0` such that `eval (y + t • d) p = eval y p + c * t` for all `y : Fin n → ℝ` and
`t : ℝ`. -/
theorem exists_affine_along_dir_of_convexOn_mvPolynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p))
    {x₀ d : Fin n → ℝ}
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → MvPolynomial.eval (x₀ + t • d) p ≤ M) :
    ∃ c : ℝ, c ≤ 0 ∧ ∀ (y : Fin n → ℝ) (t : ℝ),
      MvPolynomial.eval (y + t • d) p = MvPolynomial.eval y p + c * t := by
  have hray_conv : ∀ y : Fin n → ℝ, ConvexOn ℝ Set.univ (fun t : ℝ ↦ (rayPoly p y d).eval t) := by
    intro y
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    simp only [eval_rayPoly, smul_eq_mul]
    have harg : y + (a * t₁ + b * t₂) • d = a • (y + t₁ • d) + b • (y + t₂ • d) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc y i + (a * t₁ + b * t₂) * d i
          = (a + b) * y i + (a * t₁ + b * t₂) * d i := by rw [hab, one_mul]
        _ = a * (y i + t₁ * d i) + b * (y i + t₂ * d i) := by ring
    rw [harg]
    exact hp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hbdd₀ : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → (rayPoly p x₀ d).eval t ≤ M := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, fun t ht ↦ by simpa [eval_rayPoly] using hM t ht⟩
  obtain ⟨c, hc_nonpos, hc_eq⟩ :=
    exists_linear_of_convexOn_polynomial_bddAbove_Ici (rayPoly p x₀ d) (hray_conv x₀) hbdd₀
  have hc_eval : ∀ t : ℝ, MvPolynomial.eval (x₀ + t • d) p = MvPolynomial.eval x₀ p + c * t := by
    intro t
    have h := hc_eq t
    simp only [eval_rayPoly, zero_smul, add_zero] at h
    exact h
  -- Helper: linear upper bound transfers from any basepoint `u` to any other basepoint `v`.
  have htransfer : ∀ (u v : Fin n → ℝ) (c_u : ℝ),
      (∀ t : ℝ, MvPolynomial.eval (u + t • d) p = MvPolynomial.eval u p + c_u * t) →
      ∀ t : ℝ, 0 ≤ t → MvPolynomial.eval (v + t • d) p ≤ MvPolynomial.eval v p + c_u * t := by
    intro u v c_u hu t _
    let γ : ℝ → Fin n → ℝ := fun ε ↦ (1 - ε) • v + ε • u + t • d
    have hγ_le : ∀ ε : ℝ, 0 < ε → ε < 1 →
        MvPolynomial.eval (γ ε) p ≤
          (1 - ε) * MvPolynomial.eval v p + ε * MvPolynomial.eval u p + c_u * t := by
      intro ε hε0 hε1
      have harg : γ ε = (1 - ε) • v + ε • (u + (t / ε) • d) := by
        ext i
        simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hε0.ne']
        ring
      rw [harg]
      have hconv_step := hp.2 (Set.mem_univ v) (Set.mem_univ (u + (t / ε) • d))
        (sub_nonneg.mpr hε1.le) hε0.le (by ring)
      simp only [smul_eq_mul] at hconv_step
      rw [hu (t / ε)] at hconv_step
      have hcancel : ε * (MvPolynomial.eval u p + c_u * (t / ε)) =
          ε * MvPolynomial.eval u p + c_u * t := by
        field_simp [hε0.ne']
      linarith
    have hlim_γ : Tendsto (fun k : ℕ ↦ γ (1 / (k + 2 : ℝ))) atTop (𝓝 (v + t • d)) := by
      have hε_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / (k + 2 : ℝ)) • v) atTop (𝓝 ((1 - 0 : ℝ) • v)) :=
        (tendsto_const_nhds.sub hε_zero).smul tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 2 : ℝ)) • u) atTop (𝓝 ((0 : ℝ) • u)) :=
        hε_zero.smul tendsto_const_nhds
      simpa [γ] using (h1.add h2).add tendsto_const_nhds
    have hlim_lhs : Tendsto (fun k : ℕ ↦ MvPolynomial.eval (γ (1 / (k + 2 : ℝ))) p) atTop
        (𝓝 (MvPolynomial.eval (v + t • d) p)) :=
      ((continuous_eval_mvPolynomial p).tendsto _).comp hlim_γ
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        (1 - (1 : ℝ) / (k + 2 : ℝ)) * MvPolynomial.eval v p +
          ((1 : ℝ) / (k + 2 : ℝ)) * MvPolynomial.eval u p + c_u * t) atTop
        (𝓝 (MvPolynomial.eval v p + c_u * t)) := by
      have hε_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / (k + 2 : ℝ)) * MvPolynomial.eval v p) atTop
          (𝓝 ((1 - 0 : ℝ) * MvPolynomial.eval v p)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hε_zero).mul tendsto_const_nhds
      have h2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (k + 2 : ℝ)) * MvPolynomial.eval u p) atTop
          (𝓝 ((0 : ℝ) * MvPolynomial.eval u p)) :=
        hε_zero.mul tendsto_const_nhds
      simpa using (h1.add h2).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun k ↦ ?_)
    have hpos : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    have hlt1 : (1 : ℝ) / (k + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < k + 2)]
      linarith
    exact hγ_le (1 / (k + 2 : ℝ)) hpos hlt1
  refine ⟨c, hc_nonpos, fun y t ↦ ?_⟩
  have hy_bdd : ∃ M : ℝ, ∀ s : ℝ, 0 ≤ s → (rayPoly p y d).eval s ≤ M := by
    refine ⟨MvPolynomial.eval y p, fun s hs ↦ ?_⟩
    rw [eval_rayPoly]
    have hle := htransfer x₀ y c hc_eval s hs
    nlinarith
  obtain ⟨c_y, _, hcy_eq⟩ :=
    exists_linear_of_convexOn_polynomial_bddAbove_Ici (rayPoly p y d) (hray_conv y) hy_bdd
  have hcy_eval : ∀ s : ℝ, MvPolynomial.eval (y + s • d) p = MvPolynomial.eval y p + c_y * s := by
    intro s
    have h := hcy_eq s
    simp only [eval_rayPoly, zero_smul, add_zero] at h
    exact h
  have hcy_le_c : c_y ≤ c := by
    have h1 := htransfer x₀ y c hc_eval 1 zero_le_one
    rw [hcy_eval 1] at h1
    linarith
  have hc_le_cy : c ≤ c_y := by
    have h2 := htransfer y x₀ c_y hcy_eval 1 zero_le_one
    rw [hc_eval 1] at h2
    linarith
  have hceq : c_y = c := le_antisymm hcy_le_c hc_le_cy
  rw [hcy_eval t, hceq]

end RayPolynomial

/-! ### Coordinate restriction and Belousov–Klatte attainment -/

section Attainment

/-- Restrict a multivariate polynomial in `m + 1` variables to the coordinate hyperplane
`{x | x j₀ = 0}`, yielding a polynomial in `m` variables. -/
noncomputable def restrictCoordZero {m : ℕ} (j₀ : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) ℝ) : MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (j₀.insertNth (0 : MvPolynomial (Fin m) ℝ) MvPolynomial.X) p

private lemma eval_restrictCoordZero {m : ℕ} (j₀ : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) ℝ) (y : Fin m → ℝ) :
    MvPolynomial.eval y (restrictCoordZero j₀ p) = MvPolynomial.eval (j₀.insertNth 0 y) p := by
  rw [restrictCoordZero]
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    congr 1
    refine Fin.succAboveCases j₀ ?_ ?_ i
    · simp
    · intro k
      simp

private lemma insertNth_zero_linear {m : ℕ} (j₀ : Fin (m + 1)) (a b : ℝ) (y₁ y₂ : Fin m → ℝ) :
    j₀.insertNth (0 : ℝ) (a • y₁ + b • y₂) =
      a • j₀.insertNth (0 : ℝ) y₁ + b • j₀.insertNth (0 : ℝ) y₂ := by
  ext i
  refine Fin.succAboveCases j₀ ?_ ?_ i
  · simp
  · intro k
    simp

private lemma convexOn_eval_restrictCoordZero {m : ℕ} (j₀ : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) ℝ)
    (hp : ConvexOn ℝ Set.univ (fun x : Fin (m + 1) → ℝ ↦ MvPolynomial.eval x p)) :
    ConvexOn ℝ Set.univ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (restrictCoordZero j₀ p)) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [eval_restrictCoordZero]
  rw [insertNth_zero_linear]
  exact hp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma isMinOn_of_bounded_subseq_poly {n : ℕ} {K : Set (Fin n → ℝ)} (hK_closed : IsClosed K)
    (f : MvPolynomial (Fin n) ℝ) (hbdd : BddBelow ((fun x ↦ MvPolynomial.eval x f) '' K))
    {x : ℕ → Fin n → ℝ} (hxK : ∀ k, x k ∈ K)
    (hx_lim : Tendsto (fun k ↦ MvPolynomial.eval (x k) f) atTop
      (𝓝 (sInf ((fun y ↦ MvPolynomial.eval y f) '' K))))
    (hx_bdd : ∃ R : ℝ, ∀ N : ℕ, ∃ k ≥ N, ‖x k‖ ≤ R) :
    ∃ xStar ∈ K, IsMinOn (fun y ↦ MvPolynomial.eval y f) K xStar := by
  obtain ⟨R, hR⟩ := hx_bdd
  choose φ_step hφ_ge hφ_norm using hR
  let φ : ℕ → ℕ := Nat.rec (φ_step 0) (fun _ prev ↦ φ_step (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (φ k + 1))
  have hφ_mem (k : ℕ) : x (φ k) ∈ K ∩ Metric.closedBall (0 : Fin n → ℝ) R := by
    refine ⟨hxK (φ k), Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    cases k with
    | zero => exact hφ_norm 0
    | succ m => exact hφ_norm (φ m + 1)
  have hcomp : IsCompact (K ∩ Metric.closedBall (0 : Fin n → ℝ) R) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).inter_left hK_closed
  obtain ⟨xStar, hxStar_mem, ψ, hψ_mono, hx_conv⟩ := hcomp.tendsto_subseq hφ_mem
  have hf_conv : Tendsto (fun k ↦ MvPolynomial.eval (x (φ (ψ k))) f) atTop
      (𝓝 (MvPolynomial.eval xStar f)) :=
    ((continuous_eval_mvPolynomial f).tendsto xStar).comp hx_conv
  have hf_inf : Tendsto (fun k ↦ MvPolynomial.eval (x (φ (ψ k))) f) atTop
      (𝓝 (sInf ((fun y ↦ MvPolynomial.eval y f) '' K))) :=
    hx_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hf_eq : MvPolynomial.eval xStar f = sInf ((fun y ↦ MvPolynomial.eval y f) '' K) :=
    tendsto_nhds_unique hf_conv hf_inf
  refine ⟨xStar, hxStar_mem.1, fun y hy ↦ ?_⟩
  change MvPolynomial.eval xStar f ≤ MvPolynomial.eval y f
  rw [hf_eq]
  exact csInf_le hbdd ⟨y, hy, rfl⟩

/-- **Belousov–Klatte Frank–Wolfe-type theorem for convex polynomial programs (2002)**:
if `f : MvPolynomial (Fin n) ℝ` and `g : Fin s → MvPolynomial (Fin n) ℝ` are convex on `ℝⁿ`, and
the feasible set `K = {x | ∀ i, MvPolynomial.eval x (g i) ≤ 0}` is nonempty on which `eval · f`
is bounded below, then `eval · f` attains its global minimum on `K`. -/
theorem exists_isMinOn_convex_mvPolynomial :
    ∀ {n s : ℕ} (f : MvPolynomial (Fin n) ℝ) (g : Fin s → MvPolynomial (Fin n) ℝ),
      ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x f) →
      (∀ i : Fin s, ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (g i))) →
      ({x : Fin n → ℝ | ∀ i : Fin s, MvPolynomial.eval x (g i) ≤ 0}).Nonempty →
      BddBelow ((fun x : Fin n → ℝ ↦ MvPolynomial.eval x f) ''
        {x : Fin n → ℝ | ∀ i : Fin s, MvPolynomial.eval x (g i) ≤ 0}) →
      ∃ xStar ∈ {x : Fin n → ℝ | ∀ i : Fin s, MvPolynomial.eval x (g i) ≤ 0},
        IsMinOn (fun x : Fin n → ℝ ↦ MvPolynomial.eval x f)
          {x : Fin n → ℝ | ∀ i : Fin s, MvPolynomial.eval x (g i) ≤ 0} xStar
  | 0, s, f, g, _, _, ⟨x₀, hx₀⟩, _ =>
    ⟨x₀, hx₀, fun y _ ↦ by
      have : y = x₀ := Subsingleton.elim y x₀
      rw [this]
      exact le_rfl⟩
  | m + 1, s, f, g, hf_conv, hg_conv, hK_ne, hbdd => by
    let K : Set (Fin (m + 1) → ℝ) := {x | ∀ i : Fin s, MvPolynomial.eval x (g i) ≤ 0}
    have hK_closed : IsClosed K := by
      have heq : K = ⋂ i : Fin s, {x | MvPolynomial.eval x (g i) ≤ 0} := by
        ext x; simp [K]
      rw [heq]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_eval_mvPolynomial (g i)) continuous_const
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have himg_ne : ((fun x ↦ MvPolynomial.eval x f) '' K).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    obtain ⟨u_seq, _, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf himg_ne hbdd
    choose x hxK hxf using fun k ↦ hu_mem k
    have hx_lim : Tendsto (fun k ↦ MvPolynomial.eval (x k) f) atTop
        (𝓝 (sInf ((fun y ↦ MvPolynomial.eval y f) '' K))) := by
      simpa only [hxf] using hu_lim
    by_cases hx_bdd : ∃ R : ℝ, ∀ N : ℕ, ∃ k ≥ N, ‖x k‖ ≤ R
    · exact isMinOn_of_bounded_subseq_poly hK_closed f hbdd hxK hx_lim hx_bdd
    · push Not at hx_bdd
      have hx_atTop : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
        tendsto_atTop.mpr fun R ↦ by
          obtain ⟨N, hN⟩ := hx_bdd R
          exact eventually_atTop.mpr ⟨N, fun k hk ↦ (hN k hk).le⟩
      have hdiff_atTop : Tendsto (fun k ↦ ‖x k - x₀‖) atTop atTop := by
        refine tendsto_atTop_mono (fun k ↦ ?_)
          (hx_atTop.atTop_add (tendsto_const_nhds (x := -‖x₀‖)))
        have htri := norm_sub_norm_le (x k) x₀
        linarith
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdiff_atTop.eventually_gt_atTop 0)
      let x' : ℕ → Fin (m + 1) → ℝ := fun k ↦ x (k + N₀)
      have hx'_K (k : ℕ) : x' k ∈ K := hxK (k + N₀)
      have hx'_pos (k : ℕ) : 0 < ‖x' k - x₀‖ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hx'_atTop : Tendsto (fun k ↦ ‖x' k - x₀‖) atTop atTop :=
        hdiff_atTop.comp (tendsto_add_atTop_nat N₀)
      have hx'_flim : Tendsto (fun k ↦ MvPolynomial.eval (x' k) f) atTop
          (𝓝 (sInf ((fun y ↦ MvPolynomial.eval y f) '' K))) :=
        hx_lim.comp (tendsto_add_atTop_nat N₀)
      let u : ℕ → Fin (m + 1) → ℝ := fun k ↦ ‖x' k - x₀‖⁻¹ • (x' k - x₀)
      have hu_sphere (k : ℕ) : u k ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (hx'_pos k).ne']
      obtain ⟨d, hd_sphere, φ, hφ_mono, hu_conv⟩ :=
        (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).tendsto_subseq hu_sphere
      have hd_norm : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd_sphere
      have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd_norm
      have hφ_atTop : Tendsto (fun k ↦ ‖x' (φ k) - x₀‖) atTop atTop :=
        hx'_atTop.comp hφ_mono.tendsto_atTop
      have hφ_flim : Tendsto (fun k ↦ MvPolynomial.eval (x' (φ k)) f) atTop
          (𝓝 (sInf ((fun y ↦ MvPolynomial.eval y f) '' K))) :=
        hx'_flim.comp hφ_mono.tendsto_atTop
      -- Along the ray `x₀ + t • d` (`t ≥ 0`), every `g i` is `≤ 0` and `f` is `≤ eval x₀ f`.
      have hray_g : ∀ i : Fin s, ∀ t : ℝ, 0 ≤ t → MvPolynomial.eval (x₀ + t • d) (g i) ≤ 0 := by
        intro i t ht
        have hlim_pt : Tendsto (fun k ↦ x₀ + t • u (φ k)) atTop (𝓝 (x₀ + t • d)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.smul hu_conv)
        have hlim_val : Tendsto (fun k ↦ MvPolynomial.eval (x₀ + t • u (φ k)) (g i)) atTop
            (𝓝 (MvPolynomial.eval (x₀ + t • d) (g i))) :=
          ((continuous_eval_mvPolynomial (g i)).tendsto _).comp hlim_pt
        refine le_of_tendsto hlim_val ?_
        filter_upwards [hφ_atTop.eventually_ge_atTop t] with k hk
        let lam : ℝ := t / ‖x' (φ k) - x₀‖
        have hpos : 0 < ‖x' (φ k) - x₀‖ := hx'_pos (φ k)
        have hlam0 : 0 ≤ lam := div_nonneg ht hpos.le
        have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr hk
        have hcomb : x₀ + t • u (φ k) = (1 - lam) • x₀ + lam • x' (φ k) := by
          ext j
          simp only [u, lam, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hpos.ne']
          ring
        rw [hcomb]
        have hstep := (hg_conv i).2 (Set.mem_univ x₀) (Set.mem_univ (x' (φ k)))
          (sub_nonneg.mpr hlam1) hlam0 (by ring)
        simp only [smul_eq_mul] at hstep
        have h0le : MvPolynomial.eval x₀ (g i) ≤ 0 := hx₀ i
        have hkle : MvPolynomial.eval (x' (φ k)) (g i) ≤ 0 := hx'_K (φ k) i
        nlinarith
      have hray_f : ∀ t : ℝ, 0 ≤ t →
          MvPolynomial.eval (x₀ + t • d) f ≤ MvPolynomial.eval x₀ f := by
        intro t ht
        have hlim_pt : Tendsto (fun k ↦ x₀ + t • u (φ k)) atTop (𝓝 (x₀ + t • d)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.smul hu_conv)
        have hlim_val : Tendsto (fun k ↦ MvPolynomial.eval (x₀ + t • u (φ k)) f) atTop
            (𝓝 (MvPolynomial.eval (x₀ + t • d) f)) :=
          ((continuous_eval_mvPolynomial f).tendsto _).comp hlim_pt
        have hlam_zero : Tendsto (fun k ↦ t / ‖x' (φ k) - x₀‖) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hφ_atTop
        have hlim_rhs : Tendsto (fun k ↦
            (1 - t / ‖x' (φ k) - x₀‖) * MvPolynomial.eval x₀ f +
              (t / ‖x' (φ k) - x₀‖) * MvPolynomial.eval (x' (φ k)) f) atTop
            (𝓝 (MvPolynomial.eval x₀ f)) := by
          have h1 : Tendsto (fun k ↦ (1 - t / ‖x' (φ k) - x₀‖) * MvPolynomial.eval x₀ f) atTop
              (𝓝 ((1 - 0 : ℝ) * MvPolynomial.eval x₀ f)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_zero).mul tendsto_const_nhds
          have h2 := hlam_zero.mul hφ_flim
          simpa using h1.add h2
        refine le_of_tendsto_of_tendsto hlim_val hlim_rhs ?_
        filter_upwards [hφ_atTop.eventually_ge_atTop t] with k hk
        let lam : ℝ := t / ‖x' (φ k) - x₀‖
        have hpos : 0 < ‖x' (φ k) - x₀‖ := hx'_pos (φ k)
        have hlam0 : 0 ≤ lam := div_nonneg ht hpos.le
        have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr hk
        have hcomb : x₀ + t • u (φ k) = (1 - lam) • x₀ + lam • x' (φ k) := by
          ext j
          simp only [u, lam, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hpos.ne']
          ring
        rw [hcomb]
        simpa only [smul_eq_mul] using hf_conv.2 (Set.mem_univ x₀) (Set.mem_univ (x' (φ k)))
          (sub_nonneg.mpr hlam1) hlam0 (by ring)
      -- Apply the ray affinity lemma to every `g i` and to `f`.
      have hg_aff : ∀ i : Fin s, ∃ c : ℝ, c ≤ 0 ∧ ∀ (y : Fin (m + 1) → ℝ) (t : ℝ),
          MvPolynomial.eval (y + t • d) (g i) = MvPolynomial.eval y (g i) + c * t :=
        fun i ↦ exists_affine_along_dir_of_convexOn_mvPolynomial (g i) (hg_conv i)
          ⟨0, hray_g i⟩
      choose cg hcg_nonpos hcg_eq using hg_aff
      obtain ⟨cf, hcf_nonpos, hcf_eq⟩ :=
        exists_affine_along_dir_of_convexOn_mvPolynomial f hf_conv
          ⟨MvPolynomial.eval x₀ f, hray_f⟩
      -- Since `f` is bounded below on `K` and `x₀ + t • d ∈ K` for `t ≥ 0`, `cf = 0`.
      have hcf_zero : cf = 0 := by
        refine le_antisymm hcf_nonpos ?_
        by_contra hneg
        push Not at hneg
        obtain ⟨B, hB⟩ := hbdd
        let t : ℝ := max 0 ((B - MvPolynomial.eval x₀ f - 1) / cf)
        have ht_nn : 0 ≤ t := le_max_left _ _
        have hmem_ray : x₀ + t • d ∈ K := fun i ↦ hray_g i t ht_nn
        have hge : B ≤ MvPolynomial.eval (x₀ + t • d) f := hB ⟨x₀ + t • d, hmem_ray, rfl⟩
        rw [hcf_eq x₀ t] at hge
        have htle : (B - MvPolynomial.eval x₀ f - 1) / cf ≤ t := le_max_right _ _
        have hmul : cf * t ≤ B - MvPolynomial.eval x₀ f - 1 := by
          have := mul_le_mul_of_nonpos_left htle hneg.le
          rwa [mul_div_cancel₀ _ hneg.ne] at this
        linarith
      have hf_inv : ∀ (y : Fin (m + 1) → ℝ) (t : ℝ),
          MvPolynomial.eval (y + t • d) f = MvPolynomial.eval y f := by
        intro y t
        rw [hcf_eq y t, hcf_zero, zero_mul, add_zero]
      -- Pick a coordinate `j₀` with `d j₀ ≠ 0` and reduce to `m` variables on `{y | y j₀ = 0}`.
      have hex_coord : ∃ j₀ : Fin (m + 1), d j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex_coord
      classical
      let f' : MvPolynomial (Fin m) ℝ := restrictCoordZero j₀ f
      let g' : Fin s → MvPolynomial (Fin m) ℝ :=
        fun i ↦ if cg i = 0 then restrictCoordZero j₀ (g i) else 0
      let K' : Set (Fin m → ℝ) := {y | ∀ i : Fin s, MvPolynomial.eval y (g' i) ≤ 0}
      have hf'_conv : ConvexOn ℝ Set.univ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y f') :=
        convexOn_eval_restrictCoordZero j₀ f hf_conv
      have hg'_conv : ∀ i : Fin s,
          ConvexOn ℝ Set.univ (fun y : Fin m → ℝ ↦ MvPolynomial.eval y (g' i)) := by
        intro i
        dsimp [g']
        split_ifs
        · exact convexOn_eval_restrictCoordZero j₀ (g i) (hg_conv i)
        · simpa only [map_zero] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ Set.univ)
      -- Projection `K → K'` preserving objective value.
      have hproj : ∀ z ∈ K, ∃ y ∈ K', MvPolynomial.eval y f' = MvPolynomial.eval z f := by
        intro z hzK
        let t : ℝ := z j₀ / d j₀
        let w : Fin (m + 1) → ℝ := z - t • d
        have hw_j₀ : w j₀ = 0 := by
          simp only [w, t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hj₀, sub_self]
        let y : Fin m → ℝ := j₀.removeNth w
        have hy_ins : j₀.insertNth (0 : ℝ) y = w := by
          have := Fin.insertNth_self_removeNth j₀ w
          rwa [hw_j₀] at this
        have hz_eq : j₀.insertNth (0 : ℝ) y + t • d = z := by
          rw [hy_ins]
          simp [w]
        refine ⟨y, fun i ↦ ?_, ?_⟩
        · dsimp [g']
          split_ifs with hci
          · rw [eval_restrictCoordZero]
            have hgi := hcg_eq i (j₀.insertNth 0 y) t
            rw [hz_eq, hci, zero_mul, add_zero] at hgi
            rw [← hgi]
            exact hzK i
          · simp
        · rw [eval_restrictCoordZero, ← hf_inv (j₀.insertNth 0 y) t, hz_eq]
      -- Lifting `K' → K` preserving objective value.
      have hlift : ∀ y ∈ K', ∃ z ∈ K, MvPolynomial.eval z f = MvPolynomial.eval y f' := by
        intro y hyK'
        let t : ℝ := ∑ i : Fin s,
          if cg i < 0 then max 0 (MvPolynomial.eval (j₀.insertNth 0 y) (g i) / (-cg i)) else 0
        refine ⟨j₀.insertNth 0 y + t • d, fun i ↦ ?_, ?_⟩
        · rw [hcg_eq i (j₀.insertNth 0 y) t]
          rcases eq_or_lt_of_le (hcg_nonpos i) with hci0 | hci_neg
          · have hgi' : MvPolynomial.eval y (g' i) ≤ 0 := hyK' i
            dsimp [g'] at hgi'
            simp only [hci0, ↓reduceIte, eval_restrictCoordZero] at hgi'
            rw [hci0, zero_mul, add_zero]
            exact hgi'
          · have hterm_le :
                max 0 (MvPolynomial.eval (j₀.insertNth 0 y) (g i) / (-cg i)) ≤ t := by
              have hnn : ∀ j ∈ (Finset.univ : Finset (Fin s)),
                  (0 : ℝ) ≤ if cg j < 0 then
                    max 0 (MvPolynomial.eval (j₀.insertNth 0 y) (g j) / (-cg j)) else 0 := by
                intro j _
                split_ifs
                · exact le_max_left _ _
                · exact le_rfl
              have hsingle := Finset.single_le_sum hnn (Finset.mem_univ i)
              simpa [t, hci_neg] using hsingle
            have hdiv_le : MvPolynomial.eval (j₀.insertNth 0 y) (g i) / (-cg i) ≤ t :=
              (le_max_right _ _).trans hterm_le
            have hpos : 0 < -cg i := neg_pos.mpr hci_neg
            have hmul : MvPolynomial.eval (j₀.insertNth 0 y) (g i) ≤ t * (-cg i) :=
              (div_le_iff₀ hpos).mp hdiv_le
            linarith
        · rw [hf_inv, eval_restrictCoordZero]
      have hK'_ne : K'.Nonempty := by
        obtain ⟨y₀, hy₀, _⟩ := hproj x₀ hx₀
        exact ⟨y₀, hy₀⟩
      have hbdd' : BddBelow ((fun y : Fin m → ℝ ↦ MvPolynomial.eval y f') '' K') := by
        obtain ⟨B, hB⟩ := hbdd
        refine ⟨B, ?_⟩
        rintro _ ⟨y, hyK', rfl⟩
        obtain ⟨z, hzK, hzeq⟩ := hlift y hyK'
        dsimp only
        rw [← hzeq]
        exact hB ⟨z, hzK, rfl⟩
      obtain ⟨yStar, hyStarK', hyStar_min⟩ :=
        exists_isMinOn_convex_mvPolynomial f' g' hf'_conv hg'_conv hK'_ne hbdd'
      obtain ⟨zStar, hzStarK, hzStar_eq⟩ := hlift yStar hyStarK'
      refine ⟨zStar, hzStarK, fun z hzK ↦ ?_⟩
      change MvPolynomial.eval zStar f ≤ MvPolynomial.eval z f
      obtain ⟨y, hyK', hy_eq⟩ := hproj z hzK
      rw [hzStar_eq, ← hy_eq]
      exact hyStar_min hyK'

end Attainment

/-! ### Nontrivial and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness on `Fin 2 → ℝ`: minimizing the convex polynomial `x₀² - 2 x₀ + x₁²`
over the unbounded non-polyhedral convex polynomial set `{x | x₀⁴ - x₁ ≤ 0}` attains its global
minimum at a feasible point in `ℝ²`. -/
theorem exists_nontrivial_convex_mvPolynomial_attainment :
    ∃ (f : MvPolynomial (Fin 2) ℝ) (g : Fin 1 → MvPolynomial (Fin 2) ℝ),
      ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x f) ∧
      (∀ i : Fin 1, ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (g i))) ∧
      (∃ xStar ∈ {x : Fin 2 → ℝ | ∀ i : Fin 1, MvPolynomial.eval x (g i) ≤ 0},
        IsMinOn (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x f)
          {x : Fin 2 → ℝ | ∀ i : Fin 1, MvPolynomial.eval x (g i) ≤ 0} xStar) := by
  let f : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2
  let g : Fin 1 → MvPolynomial (Fin 2) ℝ :=
    fun _ ↦ MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1
  have hf_conv : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x f) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, map_add, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff :
        a * (x 0 ^ 2 - 2 * x 0 + x 1 ^ 2) + b * (y 0 ^ 2 - 2 * y 0 + y 1 ^ 2) -
          ((a * x 0 + b * y 0) ^ 2 - 2 * (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ^ 2) =
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    have hnn : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hg_conv : ∀ i : Fin 1,
      ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x (g i)) := by
    intro _
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, map_sub, map_pow, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    -- `t ↦ t⁴` is convex: `a x⁴ + b y⁴ - (a x + b y)⁴ ≥ 0`.
    have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
      have hdiff : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        ring
      have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hpow4 : (a * x 0 + b * y 0) ^ 4 ≤ a * x 0 ^ 4 + b * y 0 ^ 4 := by
      have h1 : ((a * x 0 + b * y 0) ^ 2) ^ 2 ≤ (a * x 0 ^ 2 + b * y 0 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have h2 : (a * x 0 ^ 2 + b * y 0 ^ 2) ^ 2 ≤ a * (x 0 ^ 2) ^ 2 + b * (y 0 ^ 2) ^ 2 := by
        have hdiff : a * (x 0 ^ 2) ^ 2 + b * (y 0 ^ 2) ^ 2 - (a * x 0 ^ 2 + b * y 0 ^ 2) ^ 2 =
            a * b * (x 0 ^ 2 - y 0 ^ 2) ^ 2 := by
          have hb' : b = 1 - a := by linarith
          subst hb'
          ring
        have hnn : 0 ≤ a * b * (x 0 ^ 2 - y 0 ^ 2) ^ 2 :=
          mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        linarith
      have h3 : (a * x 0 + b * y 0) ^ 4 = ((a * x 0 + b * y 0) ^ 2) ^ 2 := by ring
      have h4 : a * x 0 ^ 4 + b * y 0 ^ 4 = a * (x 0 ^ 2) ^ 2 + b * (y 0 ^ 2) ^ 2 := by ring
      linarith
    linarith
  have hne : ({x : Fin 2 → ℝ | ∀ i : Fin 1, MvPolynomial.eval x (g i) ≤ 0}).Nonempty :=
    ⟨0, fun _ ↦ by simp [g]⟩
  have hbdd : BddBelow ((fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x f) ''
      {x : Fin 2 → ℝ | ∀ i : Fin 1, MvPolynomial.eval x (g i) ≤ 0}) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simp only [f, map_add, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
  exact ⟨f, g, hf_conv, hg_conv,
    exists_isMinOn_convex_mvPolynomial f g hf_conv hg_conv hne hbdd⟩

/-- Sharpness witness: the non-polynomial function `x ↦ (x + 1)⁻¹` on `[0, ∞)` is convex,
continuous, and bounded below by `0`, yet fails to attain its infimum on the closed convex
polyhedron `[0, ∞)`, showing polynomiality is essential in `exists_isMinOn_convex_mvPolynomial`. -/
theorem exists_nonpolynomial_convex_not_attained :
    ∃ f : ℝ → ℝ,
      ConvexOn ℝ (Set.Ici 0) f ∧
      BddBelow (f '' Set.Ici 0) ∧
      ∀ x ∈ Set.Ici (0 : ℝ), ¬ IsMinOn f (Set.Ici 0) x := by
  refine ⟨fun x ↦ (x + 1)⁻¹, ?_, ⟨0, ?_⟩, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
    have hx1 : 0 < x + 1 := by linarith
    have hy1 : 0 < y + 1 := by linarith
    have hcomb1 : 0 < a * x + b * y + 1 := by nlinarith
    simp only [smul_eq_mul]
    rw [inv_le_iff_one_le_mul₀' hcomb1]
    have hdiff :
        (a * x + b * y + 1) * (a * (x + 1)⁻¹ + b * (y + 1)⁻¹) - 1 =
        a * b * ((x - y) ^ 2 / ((x + 1) * (y + 1))) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      field_simp [hx1.ne', hy1.ne']
      ring
    have hnn : 0 ≤ a * b * ((x - y) ^ 2 / ((x + 1) * (y + 1))) :=
      mul_nonneg (mul_nonneg ha hb) (div_nonneg (sq_nonneg _) (mul_pos hx1 hy1).le)
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    exact inv_nonneg.mpr (by linarith [Set.mem_Ici.mp hx])
  · intro x hx hmin
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hx1 : 0 < x + 1 := by linarith
    have hle : (x + 1)⁻¹ ≤ ((x + 1) + 1)⁻¹ := hmin (Set.mem_Ici.mpr (by linarith))
    have hlt : ((x + 1) + 1)⁻¹ < (x + 1)⁻¹ := inv_strictAnti₀ hx1 (by linarith)
    linarith

end Witnesses

end PaperLib.Optimization
