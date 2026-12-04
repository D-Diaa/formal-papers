module

public import PaperLib.Combinatorics.Additive.HypercubeSumset.RealVarBounds

import PaperLib.Combinatorics.Additive.HypercubeSumset.RealVarReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Real-Variable BKMP Inequality

This module proves the Brown–Keane–Moran–Pearce (Landau–Logan–Shepp) real-variable inequality
`Real.bkmp_ineq`: for `1 ≤ r` and every antitone tuple `x : Fin r → ℝ` with values in `[0, 1]`,
$$
  1 \le \sum_{j = 0}^{r}
    \left(\prod_{i < j} x_i \prod_{i \ge j} (1 - x_i)\right)^{\frac{\log(r + 1)}{r \log 2}}.
$$
It first establishes the vertex-endpoint inequality `bkmp_stepB_end` and the intermediate-count
inequality `bkmp_stepB_I2`, and then combines them with the reduction lemmas from
`PaperLib.Combinatorics.Additive.HypercubeSumset.RealVarReduction` to conclude
`Real.bkmp_ineq`, along with equality and sharpness witnesses.

## Main declarations

* `Real.bkmp_ineq`: the real-variable BKMP / Landau–Logan–Shepp inequality for `1 ≤ r`.
* `Real.bkmp_ineq_half_witness`: equality attainment witness at `r = 2`, `x = (1 / 2, 1 / 2)`.
* `Real.bkmp_ineq_not_antitone_counterexample`: failure when `Antitone x` is dropped (`x = (0, 1)`).
* `Real.bkmp_ineq_exponent_sharp_counterexample`: strict failure for any exponent `γ > bkmpExp 2`.
-/

@[expose] public section

namespace Real

private lemma one_add_rpow_le_rpow_one_add {u p : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ p) :
    1 + u ^ p ≤ (1 + u) ^ p := by
  have h1 : 1 ≤ (1 + u) ^ (p - 1) := Real.one_le_rpow (by linarith) (by linarith)
  have h2 : u ^ (p - 1) ≤ (1 + u) ^ (p - 1) :=
    Real.rpow_le_rpow hu (by linarith) (by linarith)
  have heq : (1 + u) ^ p = (1 + u) ^ (p - 1) * 1 + (1 + u) ^ (p - 1) * u := by
    rw [← mul_add, ← Real.rpow_add_one (by linarith)]; congr 1; ring
  have hup : u ^ (p - 1) * u = u ^ p := by
    rcases eq_or_lt_of_le hu with rfl | hu0
    · rw [Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
    · rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
  nlinarith

private noncomputable def bkmpG (r : ℕ) (t : ℝ) : ℝ :=
  (1 + t * (1 + t ^ pExp (r - 1)) ^ (((r : ℝ) - 1) / pExp (r - 1))) /
    (1 + t ^ pExp r) ^ ((r : ℝ) / pExp r)

private noncomputable def bkmpP (r : ℕ) (t : ℝ) : ℝ :=
  1 + (r : ℝ) * t ^ pExp (r - 1) - ((r : ℝ) - 1) * t ^ pExp r

private noncomputable def bkmpDg (r : ℕ) (t : ℝ) : ℝ :=
  bkmpP r t - (r : ℝ) * t ^ (pExp r - 1) *
    (1 + t ^ pExp (r - 1)) ^ (1 - ((r : ℝ) - 1) / pExp (r - 1))

private noncomputable def bkmpL (r : ℕ) (t : ℝ) : ℝ :=
  Real.log (bkmpP r t) - Real.log (r : ℝ) - (pExp r - 1) * Real.log t +
    (((r : ℝ) - 1) / pExp (r - 1) - 1) * Real.log (1 + t ^ pExp (r - 1))

private noncomputable def bkmpNL (r : ℕ) (t : ℝ) : ℝ :=
  let p := pExp r; let q := pExp (r - 1);
  (-(p - 1) + (2 * (r : ℝ) - ((r : ℝ) + 1) * p + ((r : ℝ) - 1) * q) * t ^ q +
    (r : ℝ) * ((r : ℝ) - p) * t ^ (2 * q) - ((r : ℝ) - 1) * t ^ p -
    ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ (p + q))

private lemma bkmpG_zero {r : ℕ} (hr : 2 ≤ r) : bkmpG r 0 = 1 := by
  have hp0 := pExp_pos (by omega : 1 ≤ r)
  have hq0 := pExp_pos (by omega : 1 ≤ r - 1)
  simp [bkmpG, hp0.ne', hq0.ne']

private lemma bkmpG_one {r : ℕ} (hr : 2 ≤ r) : bkmpG r 1 = 1 := by
  have h1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by push_cast [(by omega : 1 ≤ r)]; ring
  have hq2 : (2 : ℝ) ^ (((r : ℝ) - 1) / pExp (r - 1)) = (r : ℝ) := by
    simpa [h1'] using two_pow_div_pExp (n := r - 1) (by omega)
  have hp2 : (2 : ℝ) ^ ((r : ℝ) / pExp r) = (r : ℝ) + 1 := two_pow_div_pExp (n := r) (by omega)
  simp only [bkmpG, Real.one_rpow, one_mul]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, hq2, hp2, add_comm 1 (r : ℝ), div_self (by positivity)]

private lemma bkmpL_one {r : ℕ} (hr : 2 ≤ r) : bkmpL r 1 = 0 := by
  have h1' : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by push_cast [(by omega : 1 ≤ r)]; ring
  have hq2 := congrArg Real.log (two_pow_div_pExp (n := r - 1) (by omega))
  rw [Real.log_rpow (by norm_num), h1', sub_add_cancel] at hq2
  simp only [bkmpL, bkmpP, Real.one_rpow, mul_one, Real.log_one, mul_zero, sub_zero]
  rw [show (1 : ℝ) + (r : ℝ) - ((r : ℝ) - 1) = 2 by ring,
    show (1 : ℝ) + 1 = 2 by norm_num]
  linarith

private lemma bkmp_stepB_g_deriv {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht0 : 0 < t) :
    let p := pExp r; let q := pExp (r - 1)
    let α := ((r : ℝ) - 1) / q; let β := (r : ℝ) / p
    HasDerivAt (bkmpG r)
      ((1 + t ^ p) ^ (β - 1) * (1 + t ^ q) ^ (α - 1) * bkmpDg r t /
        ((1 + t ^ p) ^ β) ^ 2) t := by
  intro p q α β
  have hp0 := pExp_pos (by omega : 1 ≤ r)
  have hq0 := pExp_pos (by omega : 1 ≤ r - 1)
  have hpne : p ≠ 0 := hp0.ne'; have hqne : q ≠ 0 := hq0.ne'
  have h1q : 0 < 1 + t ^ q := by positivity
  have h1p : 0 < 1 + t ^ p := by positivity
  have htp := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p)).const_add 1
  have htq := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := q)).const_add 1
  have hnum_d : HasDerivAt (fun s : ℝ ↦ 1 + s * (1 + s ^ q) ^ α)
      ((1 + t ^ q) ^ (α - 1) * (1 + (r : ℝ) * t ^ q)) t := by
    refine ((hasDerivAt_id t).mul
      ((Real.hasDerivAt_rpow_const (Or.inl h1q.ne') (p := α)).comp t htq)
        |>.const_add 1).congr_deriv ?_
    have h1 : (1 + t ^ q) ^ α = (1 + t ^ q) ^ (α - 1) * (1 + t ^ q) := by
      rw [← Real.rpow_add_one h1q.ne']; congr 1; ring
    have h2 : t * t ^ (q - 1) = t ^ q := by
      rw [← Real.rpow_one_add' ht0.le (by linarith : 1 + (q - 1) ≠ 0)]; congr 1; ring
    simp only [one_mul]
    calc
      (1 + t ^ q) ^ α + t * (α * (1 + t ^ q) ^ (α - 1) * (q * t ^ (q - 1)))
          = (1 + t ^ q) ^ (α - 1) * (1 + t ^ q + (α * q) * (t * t ^ (q - 1))) := by rw [h1]; ring
      _ = (1 + t ^ q) ^ (α - 1) * (1 + (r : ℝ) * t ^ q) := by
          rw [h2]; simp only [α]; field_simp [hqne]; ring
  have hden_d : HasDerivAt (fun s : ℝ ↦ (1 + s ^ p) ^ β)
      ((r : ℝ) * (1 + t ^ p) ^ (β - 1) * t ^ (p - 1)) t := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl h1p.ne') (p := β)).comp t htp).congr_deriv ?_
    simp only [β]; field_simp [hpne]
  refine (hnum_d.div hden_d (Real.rpow_pos_of_pos h1p β).ne').congr_deriv ?_
  congr 1
  have hden_eq : (1 + t ^ p) ^ β = (1 + t ^ p) ^ (β - 1) * (1 + t ^ p) := by
    rw [← Real.rpow_add_one h1p.ne']; congr 1; ring
  have hq_exp : (1 + t ^ q) ^ (α - 1) * (1 + t ^ q) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add h1q]; simp
  have hq_split : 1 + t * (1 + t ^ q) ^ α =
      (1 + t ^ q) ^ (α - 1) * ((1 + t ^ q) ^ (1 - α) + t * (1 + t ^ q)) := by
    have h1 : (1 + t ^ q) ^ α = (1 + t ^ q) ^ (α - 1) * (1 + t ^ q) := by
      rw [← Real.rpow_add_one h1q.ne']; congr 1; ring
    rw [mul_add, hq_exp, mul_left_comm, ← h1]
  have ht_p : t ^ (p - 1) * t = t ^ p := by rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
  conv_lhs => rw [hden_eq, hq_split]
  dsimp only [bkmpDg, bkmpP]
  calc
    (1 + t ^ q) ^ (α - 1) * (1 + (r : ℝ) * t ^ q) * ((1 + t ^ p) ^ (β - 1) * (1 + t ^ p)) -
          (1 + t ^ q) ^ (α - 1) * ((1 + t ^ q) ^ (1 - α) + t * (1 + t ^ q)) *
            ((r : ℝ) * (1 + t ^ p) ^ (β - 1) * t ^ (p - 1))
        = (1 + t ^ p) ^ (β - 1) * (1 + t ^ q) ^ (α - 1) *
            ((1 + (r : ℝ) * t ^ q) * (1 + t ^ p) -
              (r : ℝ) * t ^ (p - 1) * (1 + t ^ q) ^ (1 - α) -
              (r : ℝ) * (t ^ (p - 1) * t) * (1 + t ^ q)) := by ring
    _ = (1 + t ^ p) ^ (β - 1) * (1 + t ^ q) ^ (α - 1) *
          (1 + (r : ℝ) * t ^ q - ((r : ℝ) - 1) * t ^ p -
            (r : ℝ) * t ^ (p - 1) * (1 + t ^ q) ^ (1 - α)) := by rw [ht_p]; ring

private lemma bkmp_stepB_L_deriv {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht0 : 0 < t)
    (hPt : 0 < bkmpP r t) :
    HasDerivAt (bkmpL r) (bkmpNL r t / (t * (1 + t ^ pExp (r - 1)) * bkmpP r t)) t := by
  set p := pExp r; set q := pExp (r - 1); set α := ((r : ℝ) - 1) / q
  have hq0 := pExp_pos (by omega : 1 ≤ r - 1)
  have h1q : 0 < 1 + t ^ q := by positivity
  have hP_d : HasDerivAt (bkmpP r)
      ((r : ℝ) * q * t ^ (q - 1) - ((r : ℝ) - 1) * p * t ^ (p - 1)) t := by
    convert (((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := q)).const_mul
      (r : ℝ)).const_add 1).sub ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
        (p := p)).const_mul ((r : ℝ) - 1)) using 1
    · funext s; simp [bkmpP, p, q]
    · ring
  have htq := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := q)).const_add 1
  refine (((hP_d.log hPt.ne').sub (hasDerivAt_const t _)).sub
    ((Real.hasDerivAt_log ht0.ne').const_mul (p - 1))).add
    ((htq.log h1q.ne').const_mul (α - 1)) |>.congr_deriv ?_
  have htq1 : t ^ (q - 1) * t = t ^ q := by rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
  have htp1 : t ^ (p - 1) * t = t ^ p := by rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
  have ht2q : t ^ (2 * q) = t ^ q * t ^ q := by rw [← Real.rpow_add ht0]; congr 1; ring
  have htpq : t ^ (p + q) = t ^ p * t ^ q := Real.rpow_add ht0 p q
  have hαq : (α - 1) * q = (r : ℝ) - 1 - q := by
    dsimp only [α]; rw [sub_mul, div_mul_cancel₀ _ hq0.ne', one_mul]
  have htne := ht0.ne'; have h1qne := h1q.ne'; have hPne := hPt.ne'
  rw [eq_div_iff (mul_pos (mul_pos ht0 h1q) hPt).ne']
  calc
    (((r : ℝ) * q * t ^ (q - 1) - ((r : ℝ) - 1) * p * t ^ (p - 1)) / bkmpP r t - 0 -
          (p - 1) * t⁻¹ + (α - 1) * (q * t ^ (q - 1) / (1 + t ^ q))) *
        (t * (1 + t ^ q) * bkmpP r t)
        = ((r : ℝ) * q * (t ^ (q - 1) * t) - ((r : ℝ) - 1) * p * (t ^ (p - 1) * t)) *
            (1 + t ^ q) - (p - 1) * (1 + t ^ q) * bkmpP r t +
            ((α - 1) * q) * (t ^ (q - 1) * t) * bkmpP r t := by field_simp; ring
    _ = bkmpNL r t := by
        dsimp only [bkmpNL, bkmpP]; rw [htq1, htp1, hαq, ht2q, htpq]; ring

private lemma bkmpDg_L_iff {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht0 : 0 < t) (hPt : 0 < bkmpP r t) :
    (0 < bkmpDg r t ↔ 0 < bkmpL r t) ∧ (0 ≤ bkmpDg r t ↔ 0 ≤ bkmpL r t) := by
  set p := pExp r; set q := pExp (r - 1); set α := ((r : ℝ) - 1) / q
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hden_d : 0 < (r : ℝ) * t ^ (p - 1) * (1 + t ^ q) ^ (1 - α) := by positivity
  have hlog_eq : bkmpL r t =
      Real.log (bkmpP r t / ((r : ℝ) * t ^ (p - 1) * (1 + t ^ q) ^ (1 - α))) := by
    rw [Real.log_div hPt.ne' hden_d.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul hrpos.ne' (by positivity), Real.log_rpow ht0, Real.log_rpow (by positivity)]
    dsimp only [bkmpL]; ring
  rw [hlog_eq]
  dsimp only [bkmpDg]
  exact ⟨by rw [Real.log_pos_iff (div_pos hPt hden_d).le, one_lt_div hden_d, sub_pos],
    by rw [Real.log_nonneg_iff (div_pos hPt hden_d), one_le_div hden_d, sub_nonneg]⟩

private lemma bkmpL_continuousOn {r : ℕ} (hr : 2 ≤ r) {a b : ℝ} (ha : 0 < a)
    (hP : ∀ t ∈ Set.Icc a b, 0 < bkmpP r t) : ContinuousOn (bkmpL r) (Set.Icc a b) := by
  have hp0 := pExp_pos (by omega : 1 ≤ r)
  have hq0 := pExp_pos (by omega : 1 ≤ r - 1)
  have hPc : ContinuousOn (bkmpP r) (Set.Icc a b) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.rpow_const
      fun _ ↦ Or.inr hq0.le))).sub (continuous_const.mul (continuous_id.rpow_const
      fun _ ↦ Or.inr hp0.le))).continuousOn
  exact (((hPc.log fun t ht ↦ (hP t ht).ne').sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.log fun t ht ↦ (ha.trans_le ht.1).ne'))).add
    (continuousOn_const.mul ((continuousOn_const.add (continuous_id.rpow_const
      fun _ ↦ Or.inr hq0.le).continuousOn).log fun t ht ↦ by
      have ht0 : 0 < t := ha.trans_le ht.1
      exact (add_pos zero_lt_one (Real.rpow_pos_of_pos ht0 _)).ne'))

private lemma bkmpNL_mono_Ioc {r : ℕ} (hr : 2 ≤ r) :
    MonotoneOn (fun t ↦ bkmpNL r t / t ^ pExp (r - 1)) (Set.Ioc 0 1) := by
  set p := pExp r; set q := pExp (r - 1)
  set c2 : ℝ := 2 * (r : ℝ) - ((r : ℝ) + 1) * p + ((r : ℝ) - 1) * q
  have hp0 : 0 < p := pExp_pos (by omega)
  have hq0 : 0 < q := pExp_pos (by omega)
  have h1p : 1 < p := one_lt_pExp hr
  have hqp : q < p := by
    simpa [q, p, Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      pExp_strictMono (r := r - 1) (by omega)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let ψ : ℝ → ℝ := fun t ↦ -(p - 1) * t ^ (-q) + c2 + (r : ℝ) * ((r : ℝ) - p) * t ^ q -
    ((r : ℝ) - 1) * t ^ (p - q) - ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ p
  have hψ_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, bkmpNL r t / t ^ q = ψ t := fun t ht ↦ by
    have ht0 := ht.1
    have h1 : t ^ (-q) * t ^ q = 1 := by rw [← Real.rpow_add ht0]; simp
    have h2 : t ^ q * t ^ q = t ^ (2 * q) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h3 : t ^ (p - q) * t ^ q = t ^ p := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h4 : t ^ p * t ^ q = t ^ (p + q) := (Real.rpow_add ht0 p q).symm
    rw [div_eq_iff (Real.rpow_pos_of_pos ht0 q).ne']; dsimp only [bkmpNL, ψ, c2]
    conv_rhs => rw [sub_mul, sub_mul, add_mul, add_mul]; simp only [mul_assoc, h1, h2, h3, h4]
    ring
  have hψ_mono : MonotoneOn ψ (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · have hne : ∀ t ∈ Set.Ioc (0 : ℝ) 1, id t ≠ 0 := fun _ h ↦ h.1.ne'
      exact (((((continuousOn_const.mul (continuousOn_id.rpow_const fun t h ↦
        Or.inl (hne t h))).add continuousOn_const).add (continuousOn_const.mul
        (continuousOn_id.rpow_const fun t h ↦ Or.inl (hne t h)))).sub
        (continuousOn_const.mul (continuousOn_id.rpow_const fun t h ↦ Or.inl (hne t h)))).sub
        (continuousOn_const.mul (continuousOn_id.rpow_const fun t h ↦ Or.inl (hne t h))))
    · intro t ht; rw [interior_Ioc] at ht; have ht0 := ht.1
      exact ((((((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -q)).const_mul
        (-(p - 1))).add (hasDerivAt_const t c2)).add
        ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := q)).const_mul
          ((r : ℝ) * ((r : ℝ) - p)))).sub
        ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p - q)).const_mul
          ((r : ℝ) - 1))).sub
        ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p)).const_mul
          (((r : ℝ) - 1) * ((r : ℝ) - q)))).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht; have ht0 := ht.1; have ht1 := ht.2
      have hd : HasDerivAt ψ (q * (p - 1) * t ^ (-q - 1) +
          q * (r : ℝ) * ((r : ℝ) - p) * t ^ (q - 1) -
          (p - q) * ((r : ℝ) - 1) * t ^ (p - q - 1) -
          p * ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ (p - 1)) t := by
        refine ((((((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -q)).const_mul
          (-(p - 1))).add (hasDerivAt_const t c2)).add
          ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := q)).const_mul
            ((r : ℝ) * ((r : ℝ) - p)))).sub
          ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p - q)).const_mul
            ((r : ℝ) - 1))).sub
          ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p)).const_mul
            (((r : ℝ) - 1) * ((r : ℝ) - q)))).congr_deriv ?_; ring
      rw [hd.deriv]
      have h1 := mul_le_mul (by simpa [p, q] using pExp_const_v2 hr)
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith : -q - 1 ≤ p - q - 1))
        (Real.rpow_pos_of_pos ht0 _).le (mul_nonneg hq0.le (by linarith))
      have h2 := mul_le_mul (by simpa [p, q] using pExp_const_v3 hr)
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith : q - 1 ≤ p - 1))
        (Real.rpow_pos_of_pos ht0 _).le
        (mul_nonneg (mul_nonneg hq0.le (by linarith)) (by linarith [pExp_lt_self hr]))
      linarith
  intro a ha b hb hab; dsimp only; rw [hψ_eq a ha, hψ_eq b hb]; exact hψ_mono ha hb hab

private lemma bkmpNL_anti_Ici {r : ℕ} (hr : 2 ≤ r) :
    AntitoneOn (fun t ↦ bkmpNL r t / t ^ (2 * pExp (r - 1))) (Set.Ici 1) := by
  set p := pExp r; set q := pExp (r - 1)
  set c2 : ℝ := 2 * (r : ℝ) - ((r : ℝ) + 1) * p + ((r : ℝ) - 1) * q
  have hp0 : 0 < p := pExp_pos (by omega)
  have hq0 : 0 < q := pExp_pos (by omega)
  have h1p : 1 < p := one_lt_pExp hr
  have hqp : q < p := by
    simpa [q, p, Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      pExp_strictMono (r := r - 1) (by omega)
  have hp2q : p < 2 * q := pExp_lt_two_mul_prev hr
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let ψ : ℝ → ℝ := fun t ↦ -(p - 1) * t ^ (-2 * q) + c2 * t ^ (-q) +
    (r : ℝ) * ((r : ℝ) - p) - ((r : ℝ) - 1) * t ^ (p - 2 * q) -
    ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ (p - q)
  have hψ_eq : ∀ t ∈ Set.Ici (1 : ℝ), bkmpNL r t / t ^ (2 * q) = ψ t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have h1 : t ^ (-2 * q) * t ^ (2 * q) = 1 := by rw [← Real.rpow_add ht0]; simp
    have h2 : t ^ (-q) * t ^ (2 * q) = t ^ q := by rw [← Real.rpow_add ht0]; congr 1; ring
    have h3 : t ^ (p - 2 * q) * t ^ (2 * q) = t ^ p := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h4 : t ^ (p - q) * t ^ (2 * q) = t ^ (p + q) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [div_eq_iff (Real.rpow_pos_of_pos ht0 (2 * q)).ne']; dsimp only [bkmpNL, ψ, c2]
    conv_rhs => rw [sub_mul, sub_mul, add_mul, add_mul]; simp only [mul_assoc, h1, h2, h3, h4]
    ring
  have hψ_anti : AntitoneOn ψ (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · have hne : ∀ t ∈ Set.Ici (1 : ℝ), id t ≠ 0 :=
        fun _ h ↦ by dsimp; linarith [Set.mem_Ici.mp h]
      exact (((((continuousOn_const.mul (continuousOn_id.rpow_const fun t h ↦
        Or.inl (hne t h))).add (continuousOn_const.mul (continuousOn_id.rpow_const fun t h ↦
        Or.inl (hne t h)))).add continuousOn_const).sub (continuousOn_const.mul
        (continuousOn_id.rpow_const fun t h ↦ Or.inl (hne t h)))).sub
        (continuousOn_const.mul (continuousOn_id.rpow_const fun t h ↦ Or.inl (hne t h))))
    · intro t ht; rw [interior_Ici] at ht; have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      exact ((((((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -2 * q)).const_mul
        (-(p - 1))).add ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -q)).const_mul
          c2)).add (hasDerivAt_const t _)).sub
        ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p - 2 * q)).const_mul
          ((r : ℝ) - 1))).sub
        ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p - q)).const_mul
          (((r : ℝ) - 1) * ((r : ℝ) - q)))).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith
      have hd : HasDerivAt ψ (2 * q * (p - 1) * t ^ (-2 * q - 1) - q * c2 * t ^ (-q - 1) +
          (2 * q - p) * ((r : ℝ) - 1) * t ^ (p - 2 * q - 1) -
          (p - q) * ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ (p - q - 1)) t := by
        refine ((((((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -2 * q)).const_mul
          (-(p - 1))).add ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -q)).const_mul
            c2)).add (hasDerivAt_const t _)).sub
          ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p - 2 * q)).const_mul
            ((r : ℝ) - 1))).sub
          ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := p - q)).const_mul
            (((r : ℝ) - 1) * ((r : ℝ) - q)))).congr_deriv ?_; ring
      rw [hd.deriv]
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos ht0 (2 * q + 1))
      rw [zero_mul]
      have h1 : t ^ (-2 * q - 1) * t ^ (2 * q + 1) = 1 := by rw [← Real.rpow_add ht0]; simp
      have h2 : t ^ (-q - 1) * t ^ (2 * q + 1) = t ^ q := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have h3 : t ^ (p - 2 * q - 1) * t ^ (2 * q + 1) = t ^ p := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have h4 : t ^ (p - q - 1) * t ^ (2 * q + 1) = t ^ (p + q) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hfac : (2 * q * (p - 1) * t ^ (-2 * q - 1) - q * c2 * t ^ (-q - 1) +
            (2 * q - p) * ((r : ℝ) - 1) * t ^ (p - 2 * q - 1) -
            (p - q) * ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ (p - q - 1)) * t ^ (2 * q + 1) =
          2 * q * (p - 1) - q * c2 * t ^ q + (2 * q - p) * ((r : ℝ) - 1) * t ^ p -
            (p - q) * ((r : ℝ) - 1) * ((r : ℝ) - q) * t ^ (p + q) := by
        rw [sub_mul, add_mul, sub_mul]; simp only [mul_assoc, h1, h2, h3, h4]; ring
      rw [hfac]
      have ham : t ^ p ≤ (q / p) * t ^ q + ((p - q) / p) * t ^ (p + q) := by
        have hw : q / p + (p - q) / p = 1 := by
          rw [← add_div, add_sub_cancel, div_self hp0.ne']
        have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hq0.le hp0.le)
          (div_nonneg (by linarith) hp0.le) (Real.rpow_pos_of_pos ht0 q).le
          (Real.rpow_pos_of_pos ht0 (p + q)).le hw
        have hexp : q * (q / p) + (p + q) * ((p - q) / p) = p := by
          have := hp0.ne'; field_simp; ring
        refine le_trans ?_ hgm
        rw [← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, hexp]
      have hc4 : 2 * q * (p - 1) + (2 * q - p) * ((r : ℝ) - 1) * (q / p) ≤ q * c2 := by
        simpa [p, q, c2] using pExp_const_v4 hr
      have hc5 : 2 * q - p ≤ p * ((r : ℝ) - q) := by simpa [p, q] using pExp_const_v5 hr
      have hcoef1 : 2 * q * (p - 1) +
          ((2 * q - p) * ((r : ℝ) - 1) * (q / p) - q * c2) * t ^ q ≤ 0 := by
        have hneg : (2 * q - p) * ((r : ℝ) - 1) * (q / p) - q * c2 ≤ -(2 * q * (p - 1)) := by
          linarith
        have hprod := mul_le_mul_of_nonpos_left (Real.one_le_rpow ht1 hq0.le)
          (by nlinarith [hq0, h1p] : -(2 * q * (p - 1)) ≤ 0)
        nlinarith [mul_le_mul_of_nonneg_right hneg (Real.rpow_pos_of_pos ht0 q).le]
      have hcoef2 : (2 * q - p) * ((r : ℝ) - 1) * ((p - q) / p) -
          (p - q) * ((r : ℝ) - 1) * ((r : ℝ) - q) ≤ 0 := by
        have hpne := hp0.ne'
        rw [show (2 * q - p) * ((r : ℝ) - 1) * ((p - q) / p) -
            (p - q) * ((r : ℝ) - 1) * ((r : ℝ) - q) =
          ((p - q) * ((r : ℝ) - 1) / p) * (2 * q - p - p * ((r : ℝ) - q)) by field_simp]
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (mul_nonneg (by linarith only [hqp]) (by linarith only [hr2])) hp0.le)
          (by linarith only [hc5])
      have h1' := mul_le_mul_of_nonneg_left ham
        (mul_nonneg (by linarith only [hp2q] : 0 ≤ 2 * q - p)
          (by linarith only [hr2] : 0 ≤ (r : ℝ) - 1))
      have h2' := mul_nonpos_of_nonpos_of_nonneg hcoef2 (Real.rpow_pos_of_pos ht0 (p + q)).le
      rw [mul_add] at h1'
      have h1a : (2 * q - p) * ((r : ℝ) - 1) * (q / p * t ^ q) =
          ((2 * q - p) * ((r : ℝ) - 1) * (q / p)) * t ^ q := by ring
      have h1b : (2 * q - p) * ((r : ℝ) - 1) * ((p - q) / p * t ^ (p + q)) =
          ((2 * q - p) * ((r : ℝ) - 1) * ((p - q) / p)) * t ^ (p + q) := by ring
      linarith only [hcoef1, h1', h2', h1a, h1b]
  intro a ha b hb hab; dsimp only; rw [hψ_eq a ha, hψ_eq b hb]; exact hψ_anti ha hb hab

private lemma bkmp_stepB_end {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u ^ pExp r) ^ ((r : ℝ) / pExp r) ≤
      1 + u * (1 + u ^ pExp (r - 1)) ^ (((r : ℝ) - 1) / pExp (r - 1)) := by
  set p := pExp r; set q := pExp (r - 1)
  have hp0 : 0 < p := pExp_pos (by omega)
  have hq0 : 0 < q := pExp_pos (by omega)
  have hqp : q < p := by
    simpa [q, p, Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      pExp_strictMono (r := r - 1) (by omega)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  let α : ℝ := ((r : ℝ) - 1) / q; let β : ℝ := (r : ℝ) / p
  have hα0 : 0 < α := div_pos (by linarith) hq0
  have hβ0 : 0 < β := div_pos (by positivity) hp0
  have hden_pos : ∀ t : ℝ, 0 ≤ t → 0 < (1 + t ^ p) ^ β :=
    fun t ht ↦ Real.rpow_pos_of_pos (by positivity) _
  suffices h1 : 1 ≤ bkmpG r u by
    change 1 ≤ _ / (1 + u ^ p) ^ β at h1; rwa [one_le_div (hden_pos u hu)] at h1
  rcases eq_or_lt_of_le hu with rfl | hu0
  · rw [bkmpG_zero hr]
  have hg_cont : ContinuousOn (bkmpG r) (Set.Ici 0) :=
    (continuous_const.add (continuous_id.mul ((continuous_const.add
      (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le)).rpow_const
        fun _ ↦ Or.inr hα0.le))).continuousOn.div
      ((continuous_const.add (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).rpow_const
        fun _ ↦ Or.inr hβ0.le).continuousOn
      (fun t ht ↦ (hden_pos t ht).ne')
  let g' : ℝ → ℝ := fun t ↦
    (1 + t ^ p) ^ (β - 1) * (1 + t ^ q) ^ (α - 1) * bkmpDg r t / ((1 + t ^ p) ^ β) ^ 2
  have hg'_pos_iff :
      ∀ t, 0 < t → (0 < g' t ↔ 0 < bkmpDg r t) ∧ (0 ≤ g' t ↔ 0 ≤ bkmpDg r t) :=
    fun t ht ↦ by
      have hc : 0 < (1 + t ^ p) ^ (β - 1) * (1 + t ^ q) ^ (α - 1) / ((1 + t ^ p) ^ β) ^ 2 := by
        have := hden_pos t ht.le; positivity
      rw [show g' t =
          ((1 + t ^ p) ^ (β - 1) * (1 + t ^ q) ^ (α - 1) / ((1 + t ^ p) ^ β) ^ 2) *
          bkmpDg r t by dsimp only [g']; ring]
      exact ⟨mul_pos_iff_of_pos_left hc, mul_nonneg_iff_of_pos_left hc⟩
  rcases le_or_gt u 1 with hu1 | hu1
  · have hP_Ioc : ∀ t, 0 < t → t ≤ 1 → 0 < bkmpP r t := fun t ht0 ht1 ↦ by
      have hle : t ^ p ≤ t ^ q := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hqp.le
      dsimp only [bkmpP]; nlinarith [Real.rpow_pos_of_pos ht0 q]
    have hsign01 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        x ≤ y → 0 < g' y → 0 ≤ g' x := fun x hx y hy hxy hgy ↦ by
      have hLy : 0 < bkmpL r y := (bkmpDg_L_iff hr hy.1 (hP_Ioc y hy.1 hy.2.le)).1.mp
        ((hg'_pos_iff y hy.1).1.mp hgy)
      suffices hLx : 0 ≤ bkmpL r x from
        (hg'_pos_iff x hx.1).2.mpr ((bkmpDg_L_iff hr hx.1 (hP_Ioc x hx.1 hx.2.le)).2.mpr hLx)
      by_contra! hLx
      have hxy_lt : x < y := lt_of_le_of_ne hxy (fun h ↦ by subst h; linarith)
      have hLc := bkmpL_continuousOn hr hx.1 fun t ht ↦ hP_Ioc t (hx.1.trans_le ht.1) ht.2
      obtain ⟨c₁, hc₁, hfc₁⟩ := exists_hasDerivAt_eq_slope (bkmpL r)
        (fun t ↦ bkmpNL r t / (t * (1 + t ^ q) * bkmpP r t)) hxy_lt
        (hLc.mono (Set.Icc_subset_Icc_right hy.2.le)) (fun t ht ↦ bkmp_stepB_L_deriv hr
          (hx.1.trans ht.1) (hP_Ioc t (hx.1.trans ht.1) (ht.2.le.trans hy.2.le)))
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_hasDerivAt_eq_slope (bkmpL r)
        (fun t ↦ bkmpNL r t / (t * (1 + t ^ q) * bkmpP r t)) hy.2
        (hLc.mono (Set.Icc_subset_Icc_left hxy_lt.le)) (fun t ht ↦ bkmp_stepB_L_deriv hr
          (hx.1.trans (hxy_lt.trans ht.1)) (hP_Ioc t (hx.1.trans (hxy_lt.trans ht.1)) ht.2.le))
      have hc₁_pos : 0 < bkmpNL r c₁ / c₁ ^ q := by
        have hc₁0 := hx.1.trans hc₁.1
        have hP1 := hP_Ioc c₁ hc₁0 (hc₁.2.le.trans hy.2.le)
        have hd1 : 0 < bkmpNL r c₁ / (c₁ * (1 + c₁ ^ q) * bkmpP r c₁) := by
          rw [hfc₁]; exact div_pos (by linarith) (by linarith)
        exact div_pos ((div_pos_iff_of_pos_right (by positivity)).mp hd1)
          (Real.rpow_pos_of_pos hc₁0 q)
      have hc₂_neg : bkmpNL r c₂ / c₂ ^ q < 0 := by
        have hc₂0 := hx.1.trans (hxy_lt.trans hc₂.1)
        have hP2 := hP_Ioc c₂ hc₂0 hc₂.2.le
        have hd2 : bkmpNL r c₂ / (c₂ * (1 + c₂ ^ q) * bkmpP r c₂) < 0 := by
          rw [hfc₂, bkmpL_one hr]; exact div_neg_of_neg_of_pos (by linarith) (by linarith [hy.2])
        have hNL2 : bkmpNL r c₂ < 0 := by_contra fun h ↦ by
          push Not at h
          linarith [div_nonneg h (by positivity : 0 ≤ c₂ * (1 + c₂ ^ q) * bkmpP r c₂)]
        exact div_neg_of_neg_of_pos hNL2 (Real.rpow_pos_of_pos hc₂0 q)
      have := bkmpNL_mono_Ioc hr ⟨hx.1.trans hc₁.1, hc₁.2.le.trans hy.2.le⟩
        ⟨hx.1.trans (hxy_lt.trans hc₂.1), hc₂.2.le⟩ (hc₁.2.le.trans hc₂.1.le)
      linarith
    have hmin := min_le_of_sign_change (by norm_num : (0 : ℝ) ≤ 1)
      (hg_cont.mono Set.Icc_subset_Ici_self)
      (fun t ht ↦ bkmp_stepB_g_deriv hr ht.1) hsign01 u ⟨hu, hu1⟩
    rwa [bkmpG_zero hr, bkmpG_one hr, min_self] at hmin
  · have hP_anti : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y →
        bkmpP r y / y ^ q ≤ bkmpP r x / x ^ q := fun x y hx0 hxy ↦ by
      have hEq :
          ∀ t, 0 < t → bkmpP r t / t ^ q = t ^ (-q) + (r : ℝ) - ((r : ℝ) - 1) * t ^ (p - q) :=
        fun t ht ↦ by
          have h1 : t ^ (-q) * t ^ q = 1 := by rw [← Real.rpow_add ht]; simp
          have h2 : t ^ (p - q) * t ^ q = t ^ p := by rw [← Real.rpow_add ht]; congr 1; ring
          rw [div_eq_iff (Real.rpow_pos_of_pos ht q).ne']; dsimp only [bkmpP]
          calc
            1 + (r : ℝ) * t ^ q - ((r : ℝ) - 1) * t ^ p
                = 1 + (r : ℝ) * t ^ q - ((r : ℝ) - 1) * (t ^ (p - q) * t ^ q) := by rw [h2]
            _ = (t ^ (-q) + (r : ℝ) - ((r : ℝ) - 1) * t ^ (p - q)) * t ^ q := by
                conv_rhs => rw [sub_mul, add_mul, h1, mul_assoc]
      rw [hEq x hx0, hEq y (hx0.trans_le hxy)]
      have h1 := Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith : -q ≤ 0)
      have h2 := Real.rpow_le_rpow hx0.le hxy (by linarith : 0 ≤ p - q)
      linarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)]
    have hsign_Ioi : ∀ x ∈ Set.Ioi (1 : ℝ), ∀ y ∈ Set.Ioi (1 : ℝ),
        x ≤ y → 0 < g' y → 0 ≤ g' x := fun x hx y hy hxy hgy ↦ by
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
      have hDy : 0 < bkmpDg r y := (hg'_pos_iff y hy0).1.mp hgy
      have hPy : 0 < bkmpP r y := by
        dsimp only [bkmpDg] at hDy
        linarith [(by positivity : 0 < (r : ℝ) * y ^ (p - 1) * (1 + y ^ q) ^ (1 - α))]
      have hP_Icc : ∀ t ∈ Set.Icc (1 : ℝ) y, 0 < bkmpP r t := fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 q)).mp
          ((div_pos hPy (Real.rpow_pos_of_pos hy0 q)).trans_le (hP_anti ht0 ht.2))
      have hLy : 0 < bkmpL r y := (bkmpDg_L_iff hr hy0 hPy).1.mp hDy
      suffices hLx : 0 ≤ bkmpL r x from
        (hg'_pos_iff x hx0).2.mpr ((bkmpDg_L_iff hr hx0 (hP_Icc x ⟨hx.le, hxy⟩)).2.mpr hLx)
      by_contra! hLx
      have hLc := bkmpL_continuousOn hr (a := 1) (b := y) (by norm_num) hP_Icc
      obtain ⟨c₁, hc₁, hfc₁⟩ := exists_hasDerivAt_eq_slope (bkmpL r)
        (fun t ↦ bkmpNL r t / (t * (1 + t ^ q) * bkmpP r t)) hx
        (hLc.mono (Set.Icc_subset_Icc_right hxy))
        (fun t ht ↦ bkmp_stepB_L_deriv hr (by linarith [ht.1])
          (hP_Icc t ⟨ht.1.le, ht.2.le.trans hxy⟩))
      have hxy_lt : x < y := lt_of_le_of_ne hxy (fun h ↦ by subst h; linarith)
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_hasDerivAt_eq_slope (bkmpL r)
        (fun t ↦ bkmpNL r t / (t * (1 + t ^ q) * bkmpP r t)) hxy_lt
        (hLc.mono (Set.Icc_subset_Icc_left hx.le))
        (fun t ht ↦ bkmp_stepB_L_deriv hr (by linarith [Set.mem_Ioi.mp hx, ht.1])
          (hP_Icc t ⟨hx.le.trans ht.1.le, ht.2.le⟩))
      have hc₁_neg : bkmpNL r c₁ / c₁ ^ (2 * q) < 0 := by
        have hc₁0 : 0 < c₁ := by linarith [hc₁.1]
        have hP1 := hP_Icc c₁ ⟨hc₁.1.le, hc₁.2.le.trans hxy⟩
        have hd1 : bkmpNL r c₁ / (c₁ * (1 + c₁ ^ q) * bkmpP r c₁) < 0 := by
          rw [hfc₁, bkmpL_one hr]
          exact div_neg_of_neg_of_pos (by linarith) (by linarith [hc₁.1, hc₁.2])
        have hNL1 : bkmpNL r c₁ < 0 := by_contra fun h ↦ by
          push Not at h
          linarith [div_nonneg h (by positivity : 0 ≤ c₁ * (1 + c₁ ^ q) * bkmpP r c₁)]
        exact div_neg_of_neg_of_pos hNL1 (Real.rpow_pos_of_pos hc₁0 (2 * q))
      have hc₂_pos : 0 < bkmpNL r c₂ / c₂ ^ (2 * q) := by
        have hc₂0 : 0 < c₂ := by linarith [Set.mem_Ioi.mp hx, hc₂.1]
        have hP2 := hP_Icc c₂ ⟨hx.le.trans hc₂.1.le, hc₂.2.le⟩
        have hd2 : 0 < bkmpNL r c₂ / (c₂ * (1 + c₂ ^ q) * bkmpP r c₂) := by
          rw [hfc₂]; exact div_pos (by linarith) (by linarith)
        exact div_pos ((div_pos_iff_of_pos_right (by positivity)).mp hd2)
          (Real.rpow_pos_of_pos hc₂0 (2 * q))
      have := bkmpNL_anti_Ici hr hc₁.1.le (hx.le.trans hc₂.1.le) (hc₁.2.le.trans hc₂.1.le)
      linarith
    have hlim : Filter.Tendsto (bkmpG r) Filter.atTop (nhds 1) := by
      have hg_eq : ∀ᶠ t in Filter.atTop,
          bkmpG r t = (t ^ (-r : ℝ) + (1 + t ^ (-q)) ^ α) / (1 + t ^ (-p)) ^ β := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have hnum_eq :
            1 + t * (1 + t ^ q) ^ α = t ^ (r : ℝ) * (t ^ (-r : ℝ) + (1 + t ^ (-q)) ^ α) := by
          have h1 : t ^ (r : ℝ) * t ^ (-r : ℝ) = 1 := by rw [← Real.rpow_add ht]; simp
          have htq_eq : 1 + t ^ q = t ^ q * (1 + t ^ (-q)) := by
            rw [mul_add, mul_one, ← Real.rpow_add ht]; simp; ring
          have hqne := hq0.ne'
          have hr_eq : (r : ℝ) = 1 + q * α := by simp only [α]; field_simp; ring
          have h2 : t * (1 + t ^ q) ^ α = t ^ (r : ℝ) * (1 + t ^ (-q)) ^ α := by
            rw [htq_eq, Real.mul_rpow (Real.rpow_pos_of_pos ht q).le (by positivity),
              ← Real.rpow_mul ht.le, hr_eq, Real.rpow_add ht, Real.rpow_one]; ring
          rw [mul_add, h1, h2]
        have hden_eq : (1 + t ^ p) ^ β = t ^ (r : ℝ) * (1 + t ^ (-p)) ^ β := by
          have htp_eq : 1 + t ^ p = t ^ p * (1 + t ^ (-p)) := by
            rw [mul_add, mul_one, ← Real.rpow_add ht]; simp; ring
          have hpne := hp0.ne'
          have hr_eq : p * β = (r : ℝ) := by simp only [β]; field_simp
          rw [htp_eq, Real.mul_rpow (Real.rpow_pos_of_pos ht p).le (by positivity),
            ← Real.rpow_mul ht.le, hr_eq]
        dsimp only [bkmpG]
        rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht (r : ℝ)).ne']
      rw [Filter.tendsto_congr' hg_eq]
      have hnum_lim : Filter.Tendsto (fun t : ℝ ↦ t ^ (-r : ℝ) + (1 + t ^ (-q)) ^ α)
          Filter.atTop (nhds (0 + (1 + 0 : ℝ) ^ α)) :=
        (tendsto_rpow_neg_atTop (by positivity)).add
          ((tendsto_const_nhds.add (tendsto_rpow_neg_atTop hq0)).rpow_const (Or.inl (by norm_num)))
      have hden_lim : Filter.Tendsto (fun t : ℝ ↦ (1 + t ^ (-p)) ^ β)
          Filter.atTop (nhds ((1 + 0 : ℝ) ^ β)) :=
        (tendsto_const_nhds.add (tendsto_rpow_neg_atTop hp0)).rpow_const (Or.inl (by norm_num))
      simpa [Pi.div_def] using hnum_lim.div hden_lim (by norm_num)
    have hmin := min_le_of_sign_change_Ici (hg_cont.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
      (fun t ht ↦ bkmp_stepB_g_deriv hr (by linarith [Set.mem_Ioi.mp ht]))
      hlim hsign_Ioi u hu1.le
    rwa [bkmpG_one hr, min_self] at hmin

private lemma bkmp_stepB_I2 {r : ℕ} (hr : 2 ≤ r) {s : ℕ} (hs : s ≤ r - 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (1 + u ^ pExp r) ^ (((s : ℝ) + 1) / pExp r) ≤
      1 + u * (1 + u ^ pExp (r - 1)) ^ ((s : ℝ) / pExp (r - 1)) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Nat.cast_zero, zero_add, zero_div, Real.rpow_zero, mul_one]
    have hp0 := pExp_pos (by omega : 1 ≤ r)
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hp0,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact one_add_rpow_le_rpow_one_add hu0.le (one_lt_pExp hr).le
  · rcases eq_or_lt_of_le hr with rfl | hr3
    · have : s = 1 := by omega
      subst this
      simpa [one_div, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using
        bkmp_stepB_end (r := 2) (by omega) hu0.le
    · set p := pExp r; set q := pExp (r - 1)
      have hp0 := pExp_pos (by omega : 1 ≤ r)
      have hq0 := pExp_pos (by omega : 1 ≤ r - 1)
      have hqp : q < p := by
        simpa [q, p, Nat.sub_add_cancel (by omega : 1 ≤ r)] using
          pExp_strictMono (r := r - 1) (by omega)
      set a := (1 + u ^ q) ^ (1 / q); set b := (1 + u ^ p) ^ (1 / p)
      have ha1 : 1 < a :=
        Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hu0 q]) (by positivity)
      have hb1 : 1 < b :=
        Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hu0 p]) (by positivity)
      have hba : b ≤ a := (Real.rpow_le_rpow (by positivity)
        (by linarith [Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hqp.le]) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.rpow_pos_of_pos hu0 q])
          (one_div_le_one_div_of_le hq0 hqp.le))
      let H : ℝ → ℝ := fun t ↦ (1 + u * a ^ t) / b ^ (t + 1)
      have hderiv : ∀ t : ℝ, HasDerivAt H
          ((u * a ^ t * Real.log (a / b) - Real.log b) / b ^ (t + 1)) t := fun t ↦ by
        have ha_e : ∀ z, a ^ z = Real.exp (z * Real.log a) := fun z ↦ by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm]
        have hb_e : ∀ z, b ^ (z + 1) = Real.exp ((z + 1) * Real.log b) := fun z ↦ by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm]
        have ha_d : HasDerivAt (fun z ↦ 1 + u * a ^ z) (u * (a ^ t * Real.log a)) t := by
          simp_rw [ha_e]
          exact (((((hasDerivAt_id t).mul_const (Real.log a)).exp).congr_deriv
            (by simp [← ha_e])).const_mul u).const_add 1
        have hb_d : HasDerivAt (fun z ↦ b ^ (z + 1)) (b ^ (t + 1) * Real.log b) t := by
          simp_rw [hb_e]
          exact ((((hasDerivAt_id t).add_const 1).mul_const (Real.log b)).exp).congr_deriv
            (by simp [← hb_e])
        refine (ha_d.div hb_d (Real.rpow_pos_of_pos (by linarith) _).ne').congr_deriv ?_
        have hbne : b ^ (t + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        rw [Real.log_div (by linarith) (by linarith)]; field_simp; ring
      have hH_anti : AntitoneOn H (Set.Iic ((r : ℝ) - 1)) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic ((r : ℝ) - 1))
        · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
        · exact fun t _ ↦ (hderiv t).hasDerivWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          have hat : a ^ t ≤ (1 + u ^ q) ^ (((r : ℝ) - 1) / q) := by
            have har : a ^ ((r : ℝ) - 1) = (1 + u ^ q) ^ (((r : ℝ) - 1) / q) := by
              rw [← Real.rpow_mul (by positivity)]; congr 1; ring
            rw [← har]; exact Real.rpow_le_rpow_of_exponent_le ha1.le ht.le
          have h1 : u * a ^ t * Real.log (a / b) ≤
              u * (1 + u ^ q) ^ (((r : ℝ) - 1) / q) * Real.log (a / b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hat hu0.le)
              (Real.log_nonneg ((one_le_div (by linarith)).mpr hba))
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [const_H_u_log_bound hr3 hu0 hu1])
            (Real.rpow_pos_of_pos (by linarith) _).le
      have hsr : (s : ℝ) ≤ (r : ℝ) - 1 := by
        have h1 : (s : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hs
        have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by push_cast [(by omega : 1 ≤ r)]; ring
        linarith
      have hHs : H ((r : ℝ) - 1) ≤ H (s : ℝ) := hH_anti hsr (Set.mem_Iic.mpr le_rfl) hsr
      have hEnd : 1 ≤ H ((r : ℝ) - 1) := by
        have hb_pos : 0 < b ^ (((r : ℝ) - 1) + 1) := Real.rpow_pos_of_pos (by linarith) _
        have ha_eq : a ^ ((r : ℝ) - 1) = (1 + u ^ q) ^ (((r : ℝ) - 1) / q) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        have hb_eq : b ^ (((r : ℝ) - 1) + 1) = (1 + u ^ p) ^ ((r : ℝ) / p) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        dsimp only [H]; rw [one_le_div hb_pos, ha_eq, hb_eq]; exact bkmp_stepB_end hr hu0.le
      have ha_s : a ^ (s : ℝ) = (1 + u ^ q) ^ ((s : ℝ) / q) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      have hb_s : b ^ ((s : ℝ) + 1) = (1 + u ^ p) ^ (((s : ℝ) + 1) / p) := by
        rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      have h1_le : 1 ≤ H (s : ℝ) := hEnd.trans hHs
      dsimp only [H] at h1_le
      rwa [one_le_div (Real.rpow_pos_of_pos (by linarith) _), ha_s, hb_s] at h1_le

private lemma bkmp_le_half_step {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ y : Fin r → ℝ, Antitone y → (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ bkmpSum r y)
    (x : Fin (r + 1) → ℝ) (hx_anti : Antitone x) (hx_pos : ∀ i, 0 < x i)
    (hx_lt : ∀ i, x i < 1) (hx0_half : x 0 ≤ 1 / 2) :
    1 ≤ bkmpSum (r + 1) x := by
  set p := pExp (r + 1); set q := pExp r
  have hp0 : 0 < p := pExp_pos (by omega)
  have hq0 : 0 < q := pExp_pos hr
  let y : Fin (r + 1) → ℝ := fun i ↦ (x i / (1 - x i)) ^ (1 / p)
  have hy_pos : ∀ i, 0 < y i := fun i ↦
    Real.rpow_pos_of_pos (div_pos (hx_pos i) (sub_pos.mpr (hx_lt i))) _
  have hy_anti : Antitone y := by
    intro i j hij
    refine Real.rpow_le_rpow (div_pos (hx_pos j) (sub_pos.mpr (hx_lt j))).le ?_ (by positivity)
    rw [div_le_div_iff₀ (sub_pos.mpr (hx_lt j)) (sub_pos.mpr (hx_lt i))]
    have := hx_anti hij
    nlinarith
  have hy0_le : y 0 ≤ 1 := by
    refine Real.rpow_le_one (div_pos (hx_pos 0) (sub_pos.mpr (hx_lt 0))).le ?_ (by positivity)
    rw [div_le_one (sub_pos.mpr (hx_lt 0))]
    linarith
  have hx_eq : ∀ i, x i = y i ^ p / (1 + y i ^ p) := fun i ↦ by
    have hpow : y i ^ p = x i / (1 - x i) := by
      dsimp only [y]
      rw [← Real.rpow_mul (div_pos (hx_pos i) (sub_pos.mpr (hx_lt i))).le,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1x : 1 - x i ≠ 0 := (sub_pos.mpr (hx_lt i)).ne'
    rw [hpow]; field_simp; ring
  have hsum_eq : bkmpSum (r + 1) x * (∏ i : Fin (r + 1), (1 + y i ^ p) ^ (1 / p)) =
      1 + y 0 * ∑ k : Fin (r + 1), ∏ i : Fin r, if i.val < k.val then y i.succ else 1 := by
    have hx_fun : x = fun i ↦ y i ^ p / (1 + y i ^ p) := funext hx_eq
    conv_lhs => rw [hx_fun]
    rw [bkmpSum_mul_prod (by omega : 1 ≤ r + 1) hy_pos, Fin.sum_univ_succ]
    congr 1
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        Nat.succ_lt_succ_iff]
  let z : Fin r → ℝ := fun i ↦ y i.succ ^ q / (1 + y i.succ ^ q)
  have hz_anti : Antitone z := by
    intro i j hij
    have hyij : y j.succ ≤ y i.succ := hy_anti (Fin.succ_le_succ_iff.mpr hij)
    have hpow : y j.succ ^ q ≤ y i.succ ^ q := Real.rpow_le_rpow (hy_pos _).le hyij hq0.le
    have h1j : 0 < 1 + y j.succ ^ q := by linarith [Real.rpow_pos_of_pos (hy_pos j.succ) q]
    have h1i : 0 < 1 + y i.succ ^ q := by linarith [Real.rpow_pos_of_pos (hy_pos i.succ) q]
    dsimp only [z]
    rw [div_le_div_iff₀ h1j h1i]
    nlinarith
  have hz_mem : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hq_nn : 0 ≤ y i.succ ^ q := Real.rpow_nonneg (hy_pos i.succ).le q
    have h1 : 0 < 1 + y i.succ ^ q := by linarith
    exact ⟨div_nonneg hq_nn h1.le, (div_le_one h1).mpr (by linarith)⟩
  have hih := ih z hz_anti hz_mem
  have hprod_q_le : ∏ i : Fin r, (1 + y i.succ ^ q) ^ (1 / q) ≤
      ∑ k : Fin (r + 1), ∏ i : Fin r, if i.val < k.val then y i.succ else 1 := by
    have hpos_p : 0 < ∏ i : Fin r, (1 + y i.succ ^ q) ^ (1 / q) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
        (by linarith [Real.rpow_pos_of_pos (hy_pos i.succ) q]) _
    calc
      ∏ i : Fin r, (1 + y i.succ ^ q) ^ (1 / q)
          ≤ bkmpSum r z * ∏ i : Fin r, (1 + y i.succ ^ q) ^ (1 / q) :=
          le_mul_of_one_le_left hpos_p.le hih
      _ = ∑ k : Fin (r + 1), ∏ i : Fin r, if i.val < k.val then y i.succ else 1 :=
          bkmpSum_mul_prod hr (fun i ↦ hy_pos i.succ)
  have hD_pos : 0 < (1 + y 0 ^ p) ^ (1 / p) * ∏ i : Fin r, (1 + y i.succ ^ p) ^ (1 / p) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (hy_pos 0) p]) _)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
        (by linarith [Real.rpow_pos_of_pos (hy_pos i.succ) p]) _)
  have hD_eq : ∏ i : Fin (r + 1), (1 + y i ^ p) ^ (1 / p) =
      (1 + y 0 ^ p) ^ (1 / p) * ∏ i : Fin r, (1 + y i.succ ^ p) ^ (1 / p) :=
    Fin.prod_univ_succ _
  have hw_mem : ∀ i : Fin r, y i.succ ∈ Set.Icc (0 : ℝ) (y 0) :=
    fun i ↦ ⟨(hy_pos _).le, hy_anti (Fin.zero_le _)⟩
  obtain ⟨s, hs, hstep⟩ := bkmp_reduce_to_vertices hr (hy_pos 0) hy0_le (fun i ↦ y i.succ) hw_mem
  have hI2 := bkmp_stepB_I2 (r := r + 1) (by omega) (by omega : s ≤ r + 1 - 1) (hy_pos 0) hy0_le
  have h1_step : 1 ≤ (1 + y 0 * ∏ i : Fin r, (1 + y i.succ ^ q) ^ (1 / q)) /
      ((1 + y 0 ^ p) ^ (1 / p) * ∏ i : Fin r, (1 + y i.succ ^ p) ^ (1 / p)) := by
    have hden_s : 0 < (1 + y 0 ^ p) ^ (((s : ℝ) + 1) / p) :=
      Real.rpow_pos_of_pos (by linarith [Real.rpow_pos_of_pos (hy_pos 0) p]) _
    have hs_ge : 1 ≤ (1 + y 0 * (1 + y 0 ^ q) ^ ((s : ℝ) / q)) /
        (1 + y 0 ^ p) ^ (((s : ℝ) + 1) / p) :=
      (one_le_div hden_s).mpr (by simpa [p, q] using hI2)
    exact hs_ge.trans hstep
  rw [one_le_div hD_pos, ← hD_eq] at h1_step
  have hmul_le : 1 + y 0 * ∏ i : Fin r, (1 + y i.succ ^ q) ^ (1 / q) ≤
      bkmpSum (r + 1) x * ∏ i : Fin (r + 1), (1 + y i ^ p) ^ (1 / p) := by
    rw [hsum_eq]
    linarith [mul_le_mul_of_nonneg_left hprod_q_le (hy_pos 0).le]
  exact (le_mul_iff_one_le_left (hD_eq ▸ hD_pos)).mp (h1_step.trans hmul_le)

private lemma bkmpSum_ge_one (r : ℕ) (hr : 1 ≤ r) :
    ∀ x : Fin r → ℝ, Antitone x → (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ bkmpSum r x := by
  induction r using Nat.strong_induction_on with
  | ind r ih_strong =>
    intro x hx_anti hx_mem
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [bkmpSum_def, bkmpExp_eq_inv_pExp 1, pExp_one, inv_one, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.lt_irrefl, ↓reduceIte, Fin.prod_univ_one,
        Nat.zero_lt_succ, Real.rpow_one]
      ring_nf; exact le_rfl
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hr1 : 1 ≤ r := by omega
      have ih_sub : ∀ m, 1 ≤ m → m ≤ r → ∀ y : Fin m → ℝ, Antitone y →
          (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ bkmpSum m y :=
        fun m hm hmr ↦ ih_strong m (Nat.lt_succ_of_le hmr) hm
      have ih := ih_sub r hr1 le_rfl
      by_cases hx0_one : x 0 = 1
      · exact bkmpSum_drop_first hr1 ih x hx_anti hx_mem hx0_one
      · by_cases hxl_zero : x (Fin.last r) = 0
        · let x' : Fin (r + 1) → ℝ := fun i ↦ 1 - x i.rev
          have hx'_anti : Antitone x' := fun i j hij ↦ by
            dsimp only [x']
            linarith [hx_anti (Fin.rev_le_rev.mpr hij)]
          have hx'_mem : ∀ i, x' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
            ⟨sub_nonneg.mpr (hx_mem _).2, sub_le_self 1 (hx_mem _).1⟩
          have hx'0 : x' 0 = 1 := by
            have hrev0 : (Fin.rev (0 : Fin (r + 1))) = Fin.last r := by
              ext; simp
            simp [x', hrev0, hxl_zero]
          rw [← bkmpSum_reflect (r + 1) x]
          exact bkmpSum_drop_first hr1 ih x' hx'_anti hx'_mem hx'0
        · have hx_pos : ∀ i, 0 < x i := fun i ↦
            lt_of_le_of_ne (hx_mem i).1 fun h ↦ hxl_zero <|
              le_antisymm ((hx_anti (Fin.le_last i)).trans h.symm.le) (hx_mem (Fin.last r)).1
          have hx_lt : ∀ i, x i < 1 := fun i ↦
            lt_of_le_of_ne (hx_mem i).2 fun h ↦ hx0_one <|
              le_antisymm (hx_mem 0).2 (h.symm.le.trans (hx_anti (Fin.zero_le i)))
          by_cases hx0_half : x 0 ≤ 1 / 2
          · exact bkmp_le_half_step hr1 ih x hx_anti hx_pos hx_lt hx0_half
          · by_cases hxl_half : 1 / 2 ≤ x (Fin.last r)
            · let x' : Fin (r + 1) → ℝ := fun i ↦ 1 - x i.rev
              have hx'_anti : Antitone x' := fun i j hij ↦ by
                dsimp only [x']
                linarith [hx_anti (Fin.rev_le_rev.mpr hij)]
              have hx'_pos : ∀ i, 0 < x' i := fun i ↦ sub_pos.mpr (hx_lt _)
              have hx'_lt : ∀ i, x' i < 1 := fun i ↦ by dsimp only [x']; linarith [hx_pos i.rev]
              have hx'0_half : x' 0 ≤ 1 / 2 := by
                have hrev0 : (Fin.rev (0 : Fin (r + 1))) = Fin.last r := by
                  ext; simp
                dsimp only [x']; rw [hrev0]; linarith
              rw [← bkmpSum_reflect (r + 1) x]
              exact bkmp_le_half_step hr1 ih x' hx'_anti hx'_pos hx'_lt hx'0_half
            · push Not at hx0_half hxl_half
              exact bkmpSum_middle_step hr1 ih_sub x hx_anti hx_pos hx_lt hx0_half hxl_half

/-- The Brown–Keane–Moran–Pearce (Landau–Logan–Shepp) real-variable inequality: for `1 ≤ r` and
any antitone tuple `x : Fin r → ℝ` taking values in `[0, 1]`,
`1 ≤ ∑ j : Fin (r + 1), (∏ i : Fin r, if i.val < j.val then x i else 1 - x i) ^ γ`, where
`γ = log (r + 1) / (r * log 2)`. -/
theorem bkmp_ineq (r : ℕ) (hr : 1 ≤ r) (x : Fin r → ℝ) (hx_anti : Antitone x)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ∑ j : Fin (r + 1), (∏ i : Fin r, if i.val < j.val then x i else 1 - x i) ^
      (Real.log ((r : ℝ) + 1) / ((r : ℝ) * Real.log 2)) := by
  simpa only [bkmpSum_def, bkmpExp_def] using bkmpSum_ge_one r hr x hx_anti hx_mem

/-- Non-vacuity and equality witness for `Real.bkmp_ineq` at `r = 2` and `x = (1 / 2, 1 / 2)`. -/
theorem bkmp_ineq_half_witness :
    ∑ j : Fin 3, (∏ i : Fin 2, if i.val < j.val then (1 / 2 : ℝ) else 1 - 1 / 2) ^
      (Real.log 3 / (2 * Real.log 2)) = 1 := by
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / pExp 2) = 3 := by
    have h := two_pow_div_pExp (n := 2) (by omega)
    norm_num at h
    exact h
  have hexp : Real.log 3 / (2 * Real.log 2) = (pExp 2)⁻¹ := by
    have h := bkmpExp_eq_inv_pExp 2
    rw [bkmpExp_def] at h
    norm_num at h
    exact h
  have hpow : (1 / 4 : ℝ) ^ (pExp 2)⁻¹ = 1 / 3 := by
    have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ := by norm_num
    rw [h4, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (pExp 2)⁻¹ = (2 : ℝ) / pExp 2 by ring, h2]
    norm_num
  rw [Fin.sum_univ_three]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl,
    ↓reduceIte, Nat.zero_lt_succ, Nat.one_lt_two, Nat.not_lt_zero]
  norm_num only
  rw [hexp, hpow]
  norm_num

/-- Counterexample showing `Antitone x` cannot be dropped from `Real.bkmp_ineq`:
at `r = 2` and `x = ![0, 1]`, all terms vanish and the sum is `0 < 1`. -/
theorem bkmp_ineq_not_antitone_counterexample :
    (∀ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∑ j : Fin 3, (∏ i : Fin 2, if i.val < j.val then (![0, 1] : Fin 2 → ℝ) i
      else 1 - (![0, 1] : Fin 2 → ℝ) i) ^ (Real.log 3 / (2 * Real.log 2)) < 1 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hpos : (0 : ℝ) < Real.log 3 / (2 * Real.log 2) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  rw [Fin.sum_univ_three]
  simp [Fin.prod_univ_two, Real.zero_rpow hpos.ne']

/-- Sharpness counterexample showing the exponent `Real.log (r + 1) / (r * Real.log 2)` in
`Real.bkmp_ineq` cannot be increased: at `r = 2`, `x = fun _ ↦ 1 / 2`, any `γ > bkmpExp 2`
yields a sum strictly less than `1`. -/
theorem bkmp_ineq_exponent_sharp_counterexample {γ : ℝ}
    (hγ : Real.log 3 / (2 * Real.log 2) < γ) :
    ∑ j : Fin 3, (∏ i : Fin 2, if i.val < j.val then (1 / 2 : ℝ) else 1 - 1 / 2) ^ γ < 1 := by
  have hpow : (1 / 4 : ℝ) ^ γ < (1 / 4 : ℝ) ^ (Real.log 3 / (2 * Real.log 2)) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hγ
  have hsum_eq : ∀ e : ℝ,
      ∑ j : Fin 3, (∏ i : Fin 2, if i.val < j.val then (1 / 2 : ℝ) else 1 - 1 / 2) ^ e =
        3 * (1 / 4 : ℝ) ^ e := fun e ↦ by
    rw [Fin.sum_univ_three]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl,
      ↓reduceIte, Nat.zero_lt_succ, Nat.one_lt_two, Nat.not_lt_zero]
    norm_num only
    ring
  calc
    ∑ j : Fin 3, (∏ i : Fin 2, if i.val < j.val then (1 / 2 : ℝ) else 1 - 1 / 2) ^ γ
        = 3 * (1 / 4 : ℝ) ^ γ := hsum_eq γ
    _ < 3 * (1 / 4 : ℝ) ^ (Real.log 3 / (2 * Real.log 2)) := by linarith
    _ = ∑ j : Fin 3, (∏ i : Fin 2, if i.val < j.val then (1 / 2 : ℝ) else 1 - 1 / 2) ^
          (Real.log 3 / (2 * Real.log 2)) := (hsum_eq _).symm
    _ = 1 := bkmp_ineq_half_witness

end Real
