module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Askey Divided-Difference Residual Transform

This module introduces and studies the integral transform
$$Q_\alpha(z) = \int_0^1 \frac{\alpha}{2} w^{-1/2} (1 + \sqrt{w})^{-(\alpha + 1)}\,\mathrm{d}u,
  \qquad w = 1 - u + uz,$$
which satisfies the divided-difference identity $(1 - z)\,Q_\alpha(z) = (1 + \sqrt{z})^{-\alpha} -
2^{-\alpha}$ for $z > 0$.

## Main declarations

* `ProbabilityTheory.askeyResidualTransform`: the integral transform $Q_\alpha(z)$.
* `ProbabilityTheory.one_sub_mul_askeyResidualTransform`: $(1 - z)\,Q_\alpha(z) =
  (1 + \sqrt{z})^{-\alpha} - 2^{-\alpha}$ for $z > 0$.
* `ProbabilityTheory.isCompletelyMonotoneOnIoi_askeyResidualTransform`: complete monotonicity
  of $Q_\alpha$ on $(0, \infty)$ for $\alpha \ge 0$.
* `ProbabilityTheory.askeyResidualTransform_le`: uniform bound $Q_\alpha(z) \le \alpha$ on
  $(0, \infty)$.
* `ProbabilityTheory.abs_iteratedDeriv_askeyResidualTransform_le`: asymptotic bound
  $|Q_\alpha^{(k)}(z)| \le D_k z^{1/2 - k}$ for $z \in (0, 1]$ and $k \ge 1$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

section Helpers

private lemma contDiffAt_rpow_const_of_ne {p x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ t ^ p) x :=
  contDiffAt_id.rpow_const_of_ne hx

private lemma iteratedDeriv_rpow_const (p : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ p) x =
      (∏ i ∈ Finset.range n, (p - (i : ℝ))) * x ^ (p - (n : ℝ)) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hev : deriv (fun t : ℝ ↦ t ^ p) =ᶠ[𝓝 x] fun t : ℝ ↦ p * t ^ (p - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t (ht : t ≠ 0)
      exact (Real.hasDerivAt_rpow_const (Or.inl ht)).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_const_mul p (contDiffAt_rpow_const_of_ne hx n), ih (p - 1)]
    have hprod : p * ∏ i ∈ Finset.range n, (p - 1 - (i : ℝ)) =
        ∏ i ∈ Finset.range (n + 1), (p - (i : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    calc p * ((∏ i ∈ Finset.range n, (p - 1 - (i : ℝ))) * x ^ (p - 1 - (n : ℝ)))
        = (p * ∏ i ∈ Finset.range n, (p - 1 - (i : ℝ))) * x ^ (p - 1 - (n : ℝ)) := by ring
      _ = (∏ i ∈ Finset.range (n + 1), (p - (i : ℝ))) * x ^ (p - ((n + 1 : ℕ) : ℝ)) := by
          rw [hprod]; congr 2; push_cast; ring

private lemma contDiffOn_of_forall_derivOn {U : Set ℝ} (hU : IsOpen U) :
    ∀ (n : ℕ) (f : ℝ → ℝ),
      (∀ k : ℕ, ∀ x ∈ U, ∃ f', HasDerivAt (iteratedDeriv k f) f' x) →
      ContDiffOn ℝ n f U := by
  have hgen : ∀ (n k : ℕ) (f : ℝ → ℝ),
      (∀ j : ℕ, ∀ x ∈ U, ∃ f', HasDerivAt (iteratedDeriv j f) f' x) →
      ContDiffOn ℝ n (iteratedDeriv k f) U := by
    intro n
    induction n with
    | zero =>
      intro k f hderiv
      rw [Nat.cast_zero, contDiffOn_zero]
      intro x hx
      obtain ⟨f', hf'⟩ := hderiv k x hx
      exact hf'.continuousAt.continuousWithinAt
    | succ n ih =>
      intro k f hderiv
      rw [Nat.cast_add_one, contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun x hx ↦ ?_, fun h ↦ by simp at h, ?_⟩
      · obtain ⟨f', hf'⟩ := hderiv k x hx
        exact hf'.differentiableAt.differentiableWithinAt
      · rw [← iteratedDeriv_succ]
        exact ih (k + 1) f hderiv
  intro n f hderiv
  simpa using hgen n 0 f hderiv

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n k : ℕ} {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hkn : k ≤ n) (hcd : ContDiffOn ℝ n f U) :
    ContinuousOn (iteratedDeriv k f) U := by
  have hwithin : ContinuousOn (iteratedDerivWithin k f U) U :=
    hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hkn) hU.uniqueDiffOn
  exact hwithin.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen hU hx).symm

private noncomputable def fBeta (β w : ℝ) : ℝ :=
  (1 + Real.sqrt w) ^ (-β)

private noncomputable def qIntegrand (α w : ℝ) : ℝ :=
  (α / 2) * w ^ (-(1 / 2 : ℝ)) * fBeta (α + 1) w

private lemma fBeta_nonneg (β w : ℝ) : 0 ≤ fBeta β w :=
  Real.rpow_nonneg (by positivity) _

private lemma fBeta_le_one {β w : ℝ} (hβ : 0 ≤ β) : fBeta β w ≤ 1 := by
  dsimp [fBeta]
  have h1 : 1 ≤ 1 + Real.sqrt w := le_add_of_nonneg_right (Real.sqrt_nonneg w)
  calc (1 + Real.sqrt w) ^ (-β)
      ≤ 1 ^ (-β) := Real.rpow_le_rpow_of_nonpos one_pos h1 (neg_nonpos.mpr hβ)
    _ = 1 := Real.one_rpow _

private lemma contDiffAt_fBeta_of_pos (β : ℝ) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ContDiffAt ℝ n (fBeta β) w :=
  (contDiffAt_const.add ((contDiffAt_id : ContDiffAt ℝ n id w).sqrt hw.ne')).rpow_const_of_ne
    (by positivity)

private lemma fBeta_isCompletelyMonotoneOnIoi {β : ℝ} (hβ : 0 ≤ β) :
    TauCeti.IsCompletelyMonotoneOnIoi (fBeta β) := by
  have hbern : TauCeti.IsBernsteinFunction (fun t : ℝ ↦ 1 + t ^ (1 / 2 : ℝ)) :=
    (TauCeti.isBernsteinFunction_rpow (by norm_num) (by norm_num)).const_add zero_le_one
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi
      ((fun u : ℝ ↦ u ^ (-β)) ∘ (fun t : ℝ ↦ 1 + t ^ (1 / 2 : ℝ))) :=
    (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hβ).comp_isBernsteinFunction
      hbern fun t ht ↦ add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg ht.le _)
  refine hcm.congr fun t _ ↦ ?_
  dsimp [Function.comp_apply, fBeta]
  rw [Real.sqrt_eq_rpow]

private lemma hasDerivAt_fBeta_of_pos (β : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fBeta β) (-(β / 2) * w ^ (-(1 / 2 : ℝ)) * fBeta (β + 1) w) w := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt w)) w := Real.hasDerivAt_sqrt hw.ne'
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt t) (1 / (2 * Real.sqrt w)) w :=
    hsqrt.const_add 1
  have h1p : 0 < 1 + Real.sqrt w := by positivity
  have hpow := (Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1p.ne')).comp w hbase
  refine hpow.congr_deriv ?_
  have hrw : (w ^ (-(1 / 2 : ℝ))) = (Real.sqrt w)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hw.le]
  dsimp only [fBeta]
  rw [show -β - 1 = -(β + 1) by ring, hrw]
  ring

private lemma deriv_fBeta_eq_neg_qIntegrand (α : ℝ) {w : ℝ} (hw : 0 < w) :
    deriv (fBeta α) w = -qIntegrand α w := by
  rw [(hasDerivAt_fBeta_of_pos α hw).deriv, qIntegrand]
  ring

private lemma qIntegrand_isCompletelyMonotoneOnIoi {α : ℝ} (hα : 0 ≤ α) :
    TauCeti.IsCompletelyMonotoneOnIoi (qIntegrand α) := by
  have hcm := fBeta_isCompletelyMonotoneOnIoi hα
  have hneg_deriv_cm : TauCeti.IsCompletelyMonotoneOnIoi (fun t : ℝ ↦ -deriv (fBeta α) t) := by
    have hcd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ -deriv (fBeta α) t) (Set.Ioi 0) :=
      (hcm.contDiffOn.deriv_of_isOpen isOpen_Ioi (by simp)).neg
    refine ⟨hcd, fun n t ht ↦ ?_⟩
    have hev_neg : (fun x : ℝ ↦ -deriv (fBeta α) x) = -(deriv (fBeta α)) := rfl
    rw [hev_neg, iteratedDeriv_neg, ← iteratedDeriv_succ']
    have hsign := hcm.neg_one_pow_mul_iteratedDeriv_nonneg (n + 1) ht
    rw [pow_succ] at hsign
    linarith
  refine hneg_deriv_cm.congr fun t ht ↦ ?_
  dsimp only
  rw [deriv_fBeta_eq_neg_qIntegrand α ht, neg_neg]

private lemma iteratedDeriv_qIntegrand_eq_neg_iteratedDeriv_succ_fBeta
    (α : ℝ) (k : ℕ) {w : ℝ} (hw : 0 < w) :
    iteratedDeriv k (qIntegrand α) w = -iteratedDeriv (k + 1) (fBeta α) w := by
  have hev : qIntegrand α =ᶠ[𝓝 w] -(deriv (fBeta α)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hw] with t ht
    change qIntegrand α t = -deriv (fBeta α) t
    rw [deriv_fBeta_eq_neg_qIntegrand α ht, neg_neg]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_neg, ← iteratedDeriv_succ']

private lemma abs_iteratedDeriv_succ_fBeta_le (k : ℕ) :
    ∀ (β : ℝ), 0 ≤ β → ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      |iteratedDeriv (k + 1) (fBeta β) w| ≤ C * w ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hβ
    let D : ℕ → ℝ := fun j ↦
      if hj : j < k then (ih j hj (β + 1) (by positivity)).choose else 1
    have hD_nonneg (j : ℕ) : 0 ≤ D j := by
      dsimp only [D]
      split_ifs with hj
      · exact (ih j hj (β + 1) (by positivity)).choose_spec.1
      · exact zero_le_one
    have hD_spec (j : ℕ) (hj : j < k) (w : ℝ) (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
        |iteratedDeriv (j + 1) (fBeta (β + 1)) w| ≤ D j * w ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
      simp only [D, hj, ↓reduceDIte]
      exact (ih j hj (β + 1) (by positivity)).choose_spec.2 w hw
    let A : ℕ → ℝ := fun i ↦ |∏ r ∈ Finset.range i, (-(1 / 2 : ℝ) - (r : ℝ))|
    let C : ℝ := (β / 2) * ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * A i * (if i = k then 1 else D (k - i - 1))
    have hC0 : 0 ≤ C := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ?_
      split_ifs
      · exact zero_le_one
      · exact hD_nonneg _
    refine ⟨C, hC0, fun w hw ↦ ?_⟩
    have hw0 : 0 < w := hw.1
    have hw1 : w ≤ 1 := hw.2
    have hev : deriv (fBeta β) =ᶠ[𝓝 w]
        fun t : ℝ ↦ -(β / 2) * (t ^ (-(1 / 2 : ℝ)) * fBeta (β + 1) t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hw0] with t ht
      rw [(hasDerivAt_fBeta_of_pos β ht).deriv]
      ring
    have hcd_pow : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) w :=
      contDiffAt_rpow_const_of_ne hw0.ne' k
    have hcd_f : ContDiffAt ℝ k (fBeta (β + 1)) w := contDiffAt_fBeta_of_pos (β + 1) hw0 k
    have hprod_fn :
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * fBeta (β + 1) t) =
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) * fBeta (β + 1) := rfl
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k,
      iteratedDeriv_const_mul (-(β / 2)) (hcd_pow.mul hcd_f), hprod_fn,
      iteratedDeriv_mul hcd_pow hcd_f]
    have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
        |(k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) w *
            iteratedDeriv (k - i) (fBeta (β + 1)) w| ≤
          ((k.choose i : ℝ) * A i * (if i = k then 1 else D (k - i - 1))) *
            w ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
      rw [Finset.mem_range] at hi
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        iteratedDeriv_rpow_const (-(1 / 2 : ℝ)) i hw0.ne', abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hw0.le _)]
      change (k.choose i : ℝ) * (A i * w ^ (-(1 / 2 : ℝ) - (i : ℝ))) *
          |iteratedDeriv (k - i) (fBeta (β + 1)) w| ≤ _
      by_cases hik : i = k
      · subst hik
        simp only [Nat.sub_self, iteratedDeriv_zero, ↓reduceIte, mul_one]
        have hle1 : |fBeta (β + 1) w| ≤ 1 := by
          rw [abs_of_nonneg (fBeta_nonneg _ _)]
          exact fBeta_le_one (by positivity)
        calc (i.choose i : ℝ) * (A i * w ^ (-(1 / 2 : ℝ) - (i : ℝ))) * |fBeta (β + 1) w|
            ≤ (i.choose i : ℝ) * (A i * w ^ (-(1 / 2 : ℝ) - (i : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = (i.choose i : ℝ) * A i * w ^ (-(1 / 2 : ℝ) - (i : ℝ)) := by ring
      · have hik_lt : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik
        have hsub_pos : 0 < k - i := Nat.sub_pos_of_lt hik_lt
        let j : ℕ := k - i - 1
        have hj_eq : k - i = j + 1 := (Nat.sub_add_cancel hsub_pos).symm
        have hj_lt : j < k := by dsimp [j]; omega
        have hsub_le := hD_spec j hj_lt w hw
        rw [← hj_eq] at hsub_le
        have hpow_le :
            w ^ (-(1 / 2 : ℝ) - (i : ℝ)) * w ^ (-(1 / 2 : ℝ) - (j : ℝ)) ≤
              w ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
          rw [← Real.rpow_add hw0]
          have hexp : (-(1 / 2 : ℝ) - (i : ℝ)) + (-(1 / 2 : ℝ) - (j : ℝ)) = -(k : ℝ) := by
            have hij : i + j + 1 = k := by dsimp [j]; omega
            rw [← hij]
            push_cast
            ring
          rw [hexp]
          exact Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
        calc (k.choose i : ℝ) * (A i * w ^ (-(1 / 2 : ℝ) - (i : ℝ))) *
              |iteratedDeriv (k - i) (fBeta (β + 1)) w|
            ≤ (k.choose i : ℝ) * (A i * w ^ (-(1 / 2 : ℝ) - (i : ℝ))) *
                (D j * w ^ (-(1 / 2 : ℝ) - (j : ℝ))) :=
              mul_le_mul_of_nonneg_left hsub_le (by positivity)
          _ = (k.choose i : ℝ) * A i * D j *
                (w ^ (-(1 / 2 : ℝ) - (i : ℝ)) * w ^ (-(1 / 2 : ℝ) - (j : ℝ))) := by ring
          _ ≤ (k.choose i : ℝ) * A i * D j * w ^ (-(1 / 2 : ℝ) - (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_le
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hD_nonneg j))
          _ = (k.choose i : ℝ) * A i * (if i = k then 1 else D (k - i - 1)) *
                w ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by simp [hik, j]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc (β / 2) * |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          iteratedDeriv i (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) w *
          iteratedDeriv (k - i) (fBeta (β + 1)) w|
        ≤ (β / 2) * ∑ i ∈ Finset.range (k + 1), |(k.choose i : ℝ) *
            iteratedDeriv i (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) w *
            iteratedDeriv (k - i) (fBeta (β + 1)) w| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (β / 2) * ∑ i ∈ Finset.range (k + 1),
            ((k.choose i : ℝ) * A i * (if i = k then 1 else D (k - i - 1))) *
              w ^ (-(1 / 2 : ℝ) - (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = C * w ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
          rw [← Finset.sum_mul]; dsimp [C]; ring

end Helpers

namespace ProbabilityTheory

/-- Integral residual transform
$$Q_\alpha(z) = \int_0^1 \frac{\alpha}{2} w^{-1/2} (1 + \sqrt{w})^{-(\alpha + 1)}\,\mathrm{d}u,
  \qquad w = 1 - u + uz.$$ -/
noncomputable def askeyResidualTransform (α z : ℝ) : ℝ :=
  ∫ u : ℝ in (0 : ℝ)..1,
    (α / 2) * (1 - u + u * z) ^ (-(1 / 2 : ℝ)) *
      (1 + Real.sqrt (1 - u + u * z)) ^ (-(α + 1))

/-- Definitional unfolding of `ProbabilityTheory.askeyResidualTransform`. -/
theorem askeyResidualTransform_def (α z : ℝ) :
    askeyResidualTransform α z =
      ∫ u : ℝ in (0 : ℝ)..1,
        (α / 2) * (1 - u + u * z) ^ (-(1 / 2 : ℝ)) *
          (1 + Real.sqrt (1 - u + u * z)) ^ (-(α + 1)) := by
  unfold askeyResidualTransform; rfl

private lemma askeyResidualTransform_eq_integral_qIntegrand (α z : ℝ) :
    askeyResidualTransform α z = ∫ u : ℝ in (0 : ℝ)..1, qIntegrand α (1 - u + u * z) := by
  unfold askeyResidualTransform qIntegrand fBeta; rfl

private lemma one_sub_add_mul_ge_min {u z : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    min (1 : ℝ) z ≤ 1 - u + u * z := by
  have h1 : (1 - u) * min (1 : ℝ) z ≤ (1 - u) * 1 :=
    mul_le_mul_of_nonneg_left (min_le_left 1 z) (sub_nonneg.mpr hu.2)
  have h2 : u * min (1 : ℝ) z ≤ u * z :=
    mul_le_mul_of_nonneg_left (min_le_right 1 z) hu.1
  linarith

private lemma one_sub_add_mul_le_max {u z : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    1 - u + u * z ≤ max (1 : ℝ) z := by
  have h1 : (1 - u) * 1 ≤ (1 - u) * max (1 : ℝ) z :=
    mul_le_mul_of_nonneg_left (le_max_left 1 z) (sub_nonneg.mpr hu.2)
  have h2 : u * z ≤ u * max (1 : ℝ) z :=
    mul_le_mul_of_nonneg_left (le_max_right 1 z) hu.1
  linarith

private lemma continuousOn_qIntegrand_comp {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) (k : ℕ) :
    ContinuousOn (fun u : ℝ ↦ u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z))
      (Set.Icc 0 1) := by
  have hcm := qIntegrand_isCompletelyMonotoneOnIoi hα
  have hcd_k : ContDiffOn ℝ k (qIntegrand α) (Set.Ioi 0) :=
    hcm.contDiffOn.of_le (by simp)
  have hcont_it : ContinuousOn (iteratedDeriv k (qIntegrand α)) (Set.Ioi 0) :=
    continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioi le_rfl hcd_k
  have hcomp : ContinuousOn (fun u : ℝ ↦ iteratedDeriv k (qIntegrand α) (1 - u + u * z))
      (Set.Icc 0 1) := by
    refine hcont_it.comp (by fun_prop) fun u hu ↦ ?_
    exact lt_of_lt_of_le (lt_min one_pos hz) (one_sub_add_mul_ge_min hu)
  exact (continuous_pow k).continuousOn.mul hcomp

private lemma hasDerivAt_qDeriv {α : ℝ} (hα : 0 ≤ α) (k : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    HasDerivAt
      (fun z : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..1,
        u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z))
      (∫ u : ℝ in (0 : ℝ)..1,
        u ^ (k + 1) * iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z₀))
      z₀ := by
  let s : Set ℝ := Metric.ball z₀ (z₀ / 2)
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (half_pos hz₀)
  let m₀ : ℝ := min (1 : ℝ) (z₀ / 2)
  let M₀ : ℝ := max (1 : ℝ) (3 * z₀ / 2)
  have hm₀ : 0 < m₀ := lt_min one_pos (half_pos hz₀)
  have hcm := qIntegrand_isCompletelyMonotoneOnIoi hα
  have hcont_it : ContinuousOn (iteratedDeriv (k + 1) (qIntegrand α)) (Set.Icc m₀ M₀) := by
    have hcd_k1 : ContDiffOn ℝ (k + 1 : ℕ) (qIntegrand α) (Set.Ioi 0) :=
      hcm.contDiffOn.of_le (by simp)
    have hcont_ioi : ContinuousOn (iteratedDeriv (k + 1) (qIntegrand α)) (Set.Ioi 0) :=
      continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioi le_rfl hcd_k1
    exact hcont_ioi.mono fun _ hw ↦ lt_of_lt_of_le hm₀ hw.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_it
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable
        (fun u : ℝ ↦ u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z))
        (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs] with z hz
    have hz_pos : 0 < z := by
      have hdist := abs_sub_lt_iff.mp (Metric.mem_ball.mp hz)
      linarith
    rw [Set.uIoc_of_le zero_le_one]
    exact ((continuousOn_qIntegrand_comp hα hz_pos k).mono Set.Ioc_subset_Icc_self
      |>.aestronglyMeasurable measurableSet_Ioc)
  have hF_int :
      IntervalIntegrable
        (fun u : ℝ ↦ u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z₀)) volume 0 1 :=
    (continuousOn_qIntegrand_comp hα hz₀ k).intervalIntegrable_of_Icc zero_le_one
  have hF'_meas :
      AEStronglyMeasurable
        (fun u : ℝ ↦ u ^ (k + 1) * iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z₀))
        (volume.restrict (Set.uIoc 0 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact ((continuousOn_qIntegrand_comp hα hz₀ (k + 1)).mono Set.Ioc_subset_Icc_self
      |>.aestronglyMeasurable measurableSet_Ioc)
  have hw_mem {u z : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ s) :
      1 - u + u * z ∈ Set.Icc m₀ M₀ := by
    have hdist := abs_sub_lt_iff.mp (Metric.mem_ball.mp hz)
    have hz_lo : z₀ / 2 ≤ z := by linarith
    have hz_hi : z ≤ 3 * z₀ / 2 := by linarith
    exact ⟨le_trans (min_le_min_left 1 hz_lo) (one_sub_add_mul_ge_min hu),
      le_trans (one_sub_add_mul_le_max hu) (max_le_max_left 1 hz_hi)⟩
  have h_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ s,
      ‖u ^ (k + 1) * iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z)‖ ≤ B := by
    refine Eventually.of_forall fun u hu z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hu_le : ‖u ^ (k + 1)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg hu.1.le _)]
      exact pow_le_one₀ hu.1.le hu.2
    have hBd := hB (1 - u + u * z) (hw_mem hu_cc hz)
    rw [norm_mul]
    calc ‖u ^ (k + 1)‖ * ‖iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z)‖
        ≤ 1 * ‖iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z)‖ :=
          mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
      _ = ‖iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z)‖ := one_mul _
      _ ≤ B := hBd
  have h_diff : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ s,
      HasDerivAt (fun x : ℝ ↦ u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * x))
        (u ^ (k + 1) * iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z)) z := by
    refine Eventually.of_forall fun u hu z hz ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hw_pos : 0 < 1 - u + u * z :=
      lt_of_lt_of_le hm₀ (hw_mem ⟨hu.1.le, hu.2⟩ hz).1
    have hcd_k : ContDiffAt ℝ (k + 1 : ℕ) (qIntegrand α) (1 - u + u * z) :=
      (hcm.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds hw_pos)).of_le (by simp)
    have hdiff_it : HasDerivAt (iteratedDeriv k (qIntegrand α))
        (iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z)) (1 - u + u * z) := by
      rw [iteratedDeriv_succ]
      have huniq : UniqueDiffOn ℝ (insert (1 - u + u * z) (Set.univ : Set ℝ)) := by simp
      have hwithin : DifferentiableWithinAt ℝ
          (iteratedDerivWithin k (qIntegrand α) Set.univ) Set.univ (1 - u + u * z) :=
        hcd_k.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_self k) huniq
      have hdiff_at : DifferentiableAt ℝ (iteratedDeriv k (qIntegrand α)) (1 - u + u * z) := by
        simpa only [iteratedDerivWithin_univ] using hwithin.differentiableAt Filter.univ_mem
      exact hdiff_at.hasDerivAt
    have harg : HasDerivAt (fun x : ℝ ↦ 1 - u + u * x) u z := by
      simpa using ((hasDerivAt_id z).const_mul u).const_add (1 - u)
    have hcomp := (hdiff_it.comp z harg).const_mul (u ^ k)
    refine hcomp.congr_deriv ?_
    rw [pow_succ']
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma iteratedDeriv_askeyResidualTransform_eq {α : ℝ} (hα : 0 ≤ α) :
    ∀ (k : ℕ) {z : ℝ}, 0 < z →
      iteratedDeriv k (askeyResidualTransform α) z =
        ∫ u : ℝ in (0 : ℝ)..1, u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z) := by
  intro k
  induction k with
  | zero =>
    intro z _
    simp [askeyResidualTransform_eq_integral_qIntegrand]
  | succ k ih =>
    intro z hz
    have hev : iteratedDeriv k (askeyResidualTransform α) =ᶠ[𝓝 z]
        fun x : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..1,
          u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
      exact ih hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_qDeriv hα k hz).deriv

/-- Complete monotonicity of `askeyResidualTransform α` on $(0, \infty)$ for $\alpha \ge 0$. -/
theorem isCompletelyMonotoneOnIoi_askeyResidualTransform {α : ℝ} (hα : 0 ≤ α) :
    TauCeti.IsCompletelyMonotoneOnIoi (askeyResidualTransform α) := by
  have hcm := qIntegrand_isCompletelyMonotoneOnIoi hα
  have hderiv : ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ),
      ∃ f', HasDerivAt (iteratedDeriv k (askeyResidualTransform α)) f' z := by
    intro k z hz
    refine ⟨∫ u : ℝ in (0 : ℝ)..1,
        u ^ (k + 1) * iteratedDeriv (k + 1) (qIntegrand α) (1 - u + u * z), ?_⟩
    have hev : iteratedDeriv k (askeyResidualTransform α) =ᶠ[𝓝 z]
        fun x : ℝ ↦ ∫ u : ℝ in (0 : ℝ)..1,
          u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with x hx
      exact iteratedDeriv_askeyResidualTransform_eq hα k hx
    exact (hasDerivAt_qDeriv hα k hz).congr_of_eventuallyEq hev
  have hcd : ContDiffOn ℝ ∞ (askeyResidualTransform α) (Set.Ioi 0) := by
    rw [contDiffOn_infty]
    exact fun n ↦ contDiffOn_of_forall_derivOn isOpen_Ioi n (askeyResidualTransform α) hderiv
  refine ⟨hcd, fun k z hz ↦ ?_⟩
  rw [iteratedDeriv_askeyResidualTransform_eq hα k hz, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ ?_
  have hw_pos : 0 < 1 - u + u * z := lt_of_lt_of_le (lt_min one_pos hz) (one_sub_add_mul_ge_min hu)
  have hsign := hcm.neg_one_pow_mul_iteratedDeriv_nonneg k hw_pos
  calc 0 ≤ u ^ k * ((-1 : ℝ) ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)) :=
        mul_nonneg (pow_nonneg hu.1 _) hsign
    _ = (-1 : ℝ) ^ k * (u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)) := by ring

/-- Nonnegativity of `askeyResidualTransform α` on $(0, \infty)$ for $\alpha \ge 0$. -/
theorem askeyResidualTransform_nonneg {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    0 ≤ askeyResidualTransform α z :=
  (isCompletelyMonotoneOnIoi_askeyResidualTransform hα).nonneg hz

/-- Divided-difference identity:
$(1 - z)\,Q_\alpha(z) = (1 + \sqrt{z})^{-\alpha} - 2^{-\alpha}$ for all $z > 0$. -/
theorem one_sub_mul_askeyResidualTransform {α z : ℝ} (hz : 0 < z) :
    (1 - z) * askeyResidualTransform α z = (1 + Real.sqrt z) ^ (-α) - (2 : ℝ) ^ (-α) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ fBeta α (1 - t + t * z))
        ((1 - z) * qIntegrand α (1 - u + u * z)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hw_pos : 0 < 1 - u + u * z :=
      lt_of_lt_of_le (lt_min one_pos hz) (one_sub_add_mul_ge_min hu)
    have harg : HasDerivAt (fun t : ℝ ↦ 1 - t + t * z) (-(1 - z)) u := by
      have hid := hasDerivAt_id u
      have h1 := ((hasDerivAt_const u (1 : ℝ)).sub hid).add (hid.mul_const z)
      refine h1.congr_deriv ?_
      ring
    have hf := (hasDerivAt_fBeta_of_pos α hw_pos).comp u harg
    refine hf.congr_deriv ?_
    dsimp only [qIntegrand]
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (1 - z) * qIntegrand α (1 - u + u * z)) volume 0 1 := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - z) * qIntegrand α (1 - u + u * z))
        (Set.Icc 0 1) := by
      refine continuousOn_const.mul ?_
      have hq : ContinuousOn (qIntegrand α) (Set.Ioi 0) :=
        ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ (ht : 0 < _) ↦
          Or.inl ht.ne')).mul ((continuousOn_const.add Real.continuous_sqrt.continuousOn).rpow_const
            fun x _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg x)).ne'))
      exact hq.comp (by fun_prop) fun u hu ↦
        lt_of_lt_of_le (lt_min one_pos hz) (one_sub_add_mul_ge_min hu)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  rw [askeyResidualTransform_eq_integral_qIntegrand, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [fBeta, one_add_one_eq_two]

/-- Uniform upper bound $Q_\alpha(z) \le \alpha$ for $\alpha \ge 0$ and $z > 0$. -/
theorem askeyResidualTransform_le {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    askeyResidualTransform α z ≤ α := by
  have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ qIntegrand α (1 - u + u * z)) volume 0 1 := by
    simpa using continuousOn_qIntegrand_comp hα hz 0 |>.intervalIntegrable_of_Icc zero_le_one
  have hint_beta :
      IntervalIntegrable (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)
      one_pos ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hint_base : IntervalIntegrable (fun t : ℝ ↦ (α / 2) * t ^ (1 / 2 - 1 : ℝ)) volume 0 1 := by
    have hfun : (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1)) =
        fun t : ℝ ↦ t ^ (1 / 2 - 1 : ℝ) := by
      ext t; simp
    rw [hfun] at hint_beta
    exact hint_beta.const_mul (α / 2)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ (α / 2) * (1 - u) ^ (1 / 2 - 1 : ℝ)) volume 0 1 := by
    have hcomp := hint_base.comp_sub_left 1
    simpa using hcomp.symm
  have hle : (∫ u : ℝ in (0 : ℝ)..1, qIntegrand α (1 - u + u * z)) ≤
      ∫ u : ℝ in (0 : ℝ)..1, (α / 2) * (1 - u) ^ (1 / 2 - 1 : ℝ) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lhs hint_rhs ?_
    have hae_ne : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Icc 0 1)), u ≠ 1 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with u hu hu1
    have h1mu : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
    have hle_w : 1 - u ≤ 1 - u + u * z := le_add_of_nonneg_right (mul_nonneg hu.1 hz.le)
    have hrpow : (1 - u + u * z) ^ (-(1 / 2 : ℝ)) ≤ (1 - u) ^ (1 / 2 - 1 : ℝ) := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos h1mu hle_w (by norm_num)
    have hf1 : fBeta (α + 1) (1 - u + u * z) ≤ 1 := fBeta_le_one (by positivity)
    have hα2 : 0 ≤ α / 2 := div_nonneg hα zero_le_two
    dsimp only [qIntegrand]
    calc (α / 2) * (1 - u + u * z) ^ (-(1 / 2 : ℝ)) * fBeta (α + 1) (1 - u + u * z)
        ≤ (α / 2) * (1 - u + u * z) ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hf1 (mul_nonneg hα2 (Real.rpow_nonneg (by linarith) _))
      _ = (α / 2) * (1 - u + u * z) ^ (-(1 / 2 : ℝ)) := mul_one _
      _ ≤ (α / 2) * (1 - u) ^ (1 / 2 - 1 : ℝ) := mul_le_mul_of_nonneg_left hrpow hα2
  have hrhs_eq : (∫ u : ℝ in (0 : ℝ)..1, (α / 2) * (1 - u) ^ (1 / 2 - 1 : ℝ)) = α := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (1 / 2 - 1 : ℝ)) 1, sub_zero, sub_self]
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 1)
      (by norm_num) one_pos
    simp only [sub_self, Real.rpow_zero, mul_one] at hbeta
    rw [hbeta, ProbabilityTheory.beta_one_right (by norm_num)]
    ring
  exact hle.trans_eq hrhs_eq

/-- Derivative growth bound on $(0, 1]$: for $\alpha \ge 0$ and $k \ge 1$, there exists
$D \ge 0$ such that $|Q_\alpha^{(k)}(z)| \le D\,z^{1/2 - k}$ for all $z \in (0, 1]$. -/
theorem abs_iteratedDeriv_askeyResidualTransform_le {α : ℝ} (hα : 0 ≤ α)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      |iteratedDeriv k (askeyResidualTransform α) z| ≤ D * z ^ (1 / 2 - (k : ℝ)) := by
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨C, hC0, hC⟩ := abs_iteratedDeriv_succ_fBeta_le (m + 1) α hα
  have hC' : ∀ w ∈ Set.Ioc (0 : ℝ) 1,
      |iteratedDeriv k (qIntegrand α) w| ≤ C * w ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
    intro w hw
    rw [iteratedDeriv_qIntegrand_eq_neg_iteratedDeriv_succ_fBeta α k hw.1, abs_neg, hm_eq]
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hC w hw
  have hk_half : (0 : ℝ) < (k : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let D : ℝ := max (C * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ))) (C * (2 / ((k : ℝ) - 1 / 2)))
  refine ⟨D, le_trans (by positivity) (le_max_left _ _), fun z hz ↦ ?_⟩
  have hz0 : 0 < z := hz.1
  have hz1 : z ≤ 1 := hz.2
  rw [iteratedDeriv_askeyResidualTransform_eq hα k hz0]
  have hint_lhs : IntervalIntegrable
      (fun u : ℝ ↦ u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)) volume 0 1 :=
    continuousOn_qIntegrand_comp hα hz0 k |>.intervalIntegrable_of_Icc zero_le_one
  have hint_abs : IntervalIntegrable
      (fun u : ℝ ↦ |u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)|) volume 0 1 :=
    hint_lhs.abs
  have hnorm : |∫ u : ℝ in (0 : ℝ)..1,
        u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)| ≤
      ∫ u : ℝ in (0 : ℝ)..1, |u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun u : ℝ ↦ u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)) zero_le_one
  by_cases hz_half : 1 / 2 ≤ z
  · have hmono : (∫ u : ℝ in (0 : ℝ)..1,
          |u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)|) ≤
        ∫ _ : ℝ in (0 : ℝ)..1, C * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_abs
        intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hw_lo : 1 / 2 ≤ 1 - u + u * z :=
        le_trans (le_min (by norm_num) hz_half) (one_sub_add_mul_ge_min hu)
      have hw_hi : 1 - u + u * z ≤ 1 :=
        le_trans (one_sub_add_mul_le_max hu) (max_le le_rfl hz1)
      have hw_mem : 1 - u + u * z ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, hw_hi⟩
      have hu_le : u ^ k ≤ 1 := pow_le_one₀ hu.1 hu.2
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 _)]
      have hexp_le : (-(1 / 2 : ℝ) - (k : ℝ)) ≤ 0 := by
        linarith [show (0 : ℝ) ≤ k by positivity]
      have hw_rpow : (1 - u + u * z) ^ (-(1 / 2 : ℝ) - (k : ℝ)) ≤
          (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hw_lo hexp_le
      calc u ^ k * |iteratedDeriv k (qIntegrand α) (1 - u + u * z)|
          ≤ 1 * (C * (1 - u + u * z) ^ (-(1 / 2 : ℝ) - (k : ℝ))) :=
            mul_le_mul hu_le (hC' _ hw_mem) (abs_nonneg _) zero_le_one
        _ ≤ C * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hw_rpow hC0
    have hz_ge1 : 1 ≤ z ^ (1 / 2 - (k : ℝ)) := by
      have hexp : 1 / 2 - (k : ℝ) ≤ 0 := by linarith
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 - (k : ℝ)) := (Real.one_rpow _).symm
        _ ≤ z ^ (1 / 2 - (k : ℝ)) := Real.rpow_le_rpow_of_nonpos hz0 hz1 hexp
    have hconst : (∫ _ : ℝ in (0 : ℝ)..1, C * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ))) =
        C * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by simp
    calc |∫ u : ℝ in (0 : ℝ)..1, u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)|
        ≤ C * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := hnorm.trans (hmono.trans_eq hconst)
      _ ≤ D * 1 := by
          rw [mul_one]
          exact le_max_left _ (C * (2 / ((k : ℝ) - 1 / 2)))
      _ ≤ D * z ^ (1 / 2 - (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hz_ge1 (le_trans (by positivity) (le_max_left _ _))
  · push Not at hz_half
    have hint_rhs : IntervalIntegrable
        (fun u : ℝ ↦ C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))) volume 0 1 := by
      have hcont : ContinuousOn
          (fun u : ℝ ↦ C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))) (Set.Icc 0 1) := by
        refine continuousOn_const.mul (((continuous_const.sub (continuous_const.mul
          continuous_id)).continuousOn).rpow_const fun u hu ↦ Or.inl ?_)
        change 1 - (1 - z) * u ≠ 0
        have hw_eq : 1 - (1 - z) * u = 1 - u + u * z := by ring
        rw [hw_eq]
        exact (lt_of_lt_of_le (lt_min one_pos hz0) (one_sub_add_mul_ge_min hu)).ne'
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have hmono : (∫ u : ℝ in (0 : ℝ)..1,
          |u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)|) ≤
        ∫ u : ℝ in (0 : ℝ)..1, C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_abs hint_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hw_lo : 0 < 1 - u + u * z :=
        lt_of_lt_of_le (lt_min one_pos hz0) (one_sub_add_mul_ge_min hu)
      have hw_hi : 1 - u + u * z ≤ 1 :=
        le_trans (one_sub_add_mul_le_max hu) (max_le le_rfl hz1)
      have hw_mem : 1 - u + u * z ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw_lo, hw_hi⟩
      have hw_eq : 1 - (1 - z) * u = 1 - u + u * z := by ring
      rw [hw_eq, abs_mul, abs_of_nonneg (pow_nonneg hu.1 _)]
      calc u ^ k * |iteratedDeriv k (qIntegrand α) (1 - u + u * z)|
          ≤ 1 * (C * (1 - u + u * z) ^ (-(1 / 2 : ℝ) - (k : ℝ))) :=
            mul_le_mul (pow_le_one₀ hu.1 hu.2) (hC' _ hw_mem) (abs_nonneg _) zero_le_one
        _ = C * (1 - u + u * z) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := one_mul _
    have h1mz : 1 / 2 < 1 - z := by linarith
    have hden_pos : 0 < ((k : ℝ) - 1 / 2) * (1 - z) := mul_pos hk_half (by linarith)
    have hderiv_G : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun t : ℝ ↦ C * ((1 - (1 - z) * t) ^ (1 / 2 - (k : ℝ)) / (((k : ℝ) - 1 / 2) * (1 - z))))
          (C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hw_eq : 1 - (1 - z) * u = 1 - u + u * z := by ring
      have hw_pos : 0 < 1 - (1 - z) * u := by
        rw [hw_eq]
        exact lt_of_lt_of_le (lt_min one_pos hz0) (one_sub_add_mul_ge_min hu)
      have harg : HasDerivAt (fun t : ℝ ↦ 1 - (1 - z) * t) (-(1 - z)) u := by
        simpa using ((hasDerivAt_id u).const_mul (1 - z)).const_sub 1
      have hpow := (Real.hasDerivAt_rpow_const (p := 1 / 2 - (k : ℝ))
        (Or.inl hw_pos.ne')).comp u harg
      refine ((hpow.div_const (((k : ℝ) - 1 / 2) * (1 - z))).const_mul C).congr_deriv ?_
      rw [show (1 / 2 - (k : ℝ)) - 1 = -(1 / 2 : ℝ) - (k : ℝ) by ring]
      have hnum : (1 / 2 - (k : ℝ)) * -(1 - z) = ((k : ℝ) - 1 / 2) * (1 - z) := by ring
      calc C * ((1 / 2 - (k : ℝ)) * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ)) * -(1 - z) /
            (((k : ℝ) - 1 / 2) * (1 - z)))
          = C * (((1 / 2 - (k : ℝ)) * -(1 - z)) / (((k : ℝ) - 1 / 2) * (1 - z)) *
              (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))) := by ring
        _ = C * (1 * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))) := by
              rw [hnum, div_self hden_pos.ne']
        _ = C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ)) := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G hint_rhs
    have hrhs_le : (∫ u : ℝ in (0 : ℝ)..1, C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ))) ≤
        C * (2 / ((k : ℝ) - 1 / 2)) * z ^ (1 / 2 - (k : ℝ)) := by
      rw [hftc]
      simp only [mul_one, mul_zero, sub_zero, Real.one_rpow]
      have hsub_z : 1 - (1 - z) = z := by ring
      rw [hsub_z]
      calc C * (z ^ (1 / 2 - (k : ℝ)) / (((k : ℝ) - 1 / 2) * (1 - z))) -
            C * (1 / (((k : ℝ) - 1 / 2) * (1 - z)))
          ≤ C * (z ^ (1 / 2 - (k : ℝ)) / (((k : ℝ) - 1 / 2) * (1 - z))) - 0 :=
            sub_le_sub_left (by positivity) _
        _ = (C / (((k : ℝ) - 1 / 2) * (1 - z))) * z ^ (1 / 2 - (k : ℝ)) := by ring
        _ ≤ (C * (2 / ((k : ℝ) - 1 / 2))) * z ^ (1 / 2 - (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
            have hfrac_le : (1 : ℝ) / (((k : ℝ) - 1 / 2) * (1 - z)) ≤ 2 / ((k : ℝ) - 1 / 2) := by
              rw [div_le_div_iff₀ hden_pos hk_half]
              nlinarith
            calc C / (((k : ℝ) - 1 / 2) * (1 - z))
                = C * ((1 : ℝ) / (((k : ℝ) - 1 / 2) * (1 - z))) := by ring
              _ ≤ C * (2 / ((k : ℝ) - 1 / 2)) := mul_le_mul_of_nonneg_left hfrac_le hC0
    calc |∫ u : ℝ in (0 : ℝ)..1, u ^ k * iteratedDeriv k (qIntegrand α) (1 - u + u * z)|
        ≤ ∫ u : ℝ in (0 : ℝ)..1, C * (1 - (1 - z) * u) ^ (-(1 / 2 : ℝ) - (k : ℝ)) :=
          hnorm.trans hmono
      _ ≤ (C * (2 / ((k : ℝ) - 1 / 2))) * z ^ (1 / 2 - (k : ℝ)) := hrhs_le
      _ ≤ D * z ^ (1 / 2 - (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz0.le _)

end ProbabilityTheory

end
