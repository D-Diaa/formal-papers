module

public import PaperLib.Analysis.SpecialFunctions.SlitLerchTranscendent
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Regularized Integral, Series, and Hypergeometric Bridges for `Complex.lerchZeta`

This module establishes three analytic bridge identities for the canonical slit-plane
Hurwitz–Lerch transcendent `Complex.lerchZeta` ($\Phi(z, s, v)$):

1. **Regularization-order invariance**: `Complex.lerchZeta_eq_regIntegral_of_add_pos`, showing that
   for $z \notin [1, \infty)$, $\mathrm{Re}(v) > 0$, and any $m \in \mathbb{N}$ with
   $\mathrm{Re}(s + m) > 0$,
   $$\Phi(z, s, v)
     = \frac{(-1)^m}{\Gamma(s + m)} \int_0^\infty t^{s + m - 1}
         \frac{\partial^m}{\partial t^m}
         \!\left(\frac{e^{-v t}}{1 - z e^{-t}}\right) \mathrm{d}t.$$
2. **Disk series coincidence**: `Complex.lerchZeta_eq_hurwitzLerchZeta`, identifying
   `Complex.lerchZeta z s v` with `hurwitzLerchZeta z s v` on the open unit disk $\|z\| < 1$ for
   all $s \in \mathbb{C}$ and $v \notin -\mathbb{N}$.
3. **Hypergeometric specialization**: `Complex.lerchZeta_one_eq_ordinaryHypergeometric`, expressing
   $\Phi(z, 1, v) = v^{-1}\,{}_2F_1(1, v; v + 1; z)$ on $\|z\| < 1$ for $v \notin -\mathbb{N}$.

All arguments use standard Lean axioms.

## Main declarations

* `Complex.lerchZeta_eq_regIntegral_of_add_pos`
* `Complex.lerchZeta_eq_hurwitzLerchZeta`
* `Complex.lerchZeta_one_eq_ordinaryHypergeometric`
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Complex

private lemma add_natCast_ne_zero_of_re_pos {v : ℂ} (hv : 0 < v.re) (n : ℕ) : v + n ≠ 0 :=
  fun h ↦ by
    have hr := congrArg re h; simp only [add_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_exp_neg_mul_ofReal (v : ℂ) (t : ℝ) :
    ‖Complex.exp (-v * t)‖ = Real.exp (-(v.re * t)) := by
  rw [norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private lemma continuousOn_ofReal_cpow_Ioi (a : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ a) (Set.Ioi 0) :=
  continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
    continuousAt_ofReal_cpow_const t a (Or.inr ht.ne')

private lemma exists_lower_bound_exp_sub {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * Real.exp t ≤ ‖Complex.exp t - z‖ := by
  let δ₀ : ℝ := if z.im ≠ 0 then |z.im| else 1 - z.re
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with him
    · exact abs_pos.mpr him
    · linarith [lt_of_not_ge fun hge ↦ mt (mem_ofReal_Ici_one_iff z).mpr hz
        ⟨not_ne_iff.mp him, hge⟩]
  have hδ₀_le : ∀ t : ℝ, 0 ≤ t → δ₀ ≤ ‖Complex.exp t - z‖ := fun t ht ↦ by
    dsimp only [δ₀]; split_ifs with him
    · simpa [exp_ofReal_im] using abs_im_le_norm (Complex.exp t - z)
    · exact (sub_le_sub_right (Real.one_le_exp ht) z.re).trans
        (by simpa [exp_ofReal_re] using re_le_norm (Complex.exp t - z))
  let T₀ : ℝ := Real.log (2 * (‖z‖ + 1))
  refine ⟨min (δ₀ * Real.exp (-T₀)) (1 / 2),
    lt_min (mul_pos hδ₀_pos (Real.exp_pos _)) (by norm_num), fun t ht ↦ ?_⟩
  rcases le_or_gt t T₀ with htT | htT
  · exact (mul_le_mul (min_le_left _ _) (Real.exp_le_exp.mpr htT) (Real.exp_pos _).le
      (by positivity)).trans ((by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] : _ = δ₀).le.trans (hδ₀_le t ht))
  · have hexp_ge : 2 * (‖z‖ + 1) ≤ Real.exp t :=
      (Real.exp_log (by linarith [norm_nonneg z] : 0 < 2 * (‖z‖ + 1))) ▸ Real.exp_le_exp.mpr htT.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
      ((by linarith : (1 / 2) * Real.exp t ≤ Real.exp t - ‖z‖).trans
        (by simpa [norm_exp_ofReal] using norm_sub_norm_le (Complex.exp t) z))

private lemma norm_one_sub_mul_exp_neg_ge {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ ‖1 - z * Complex.exp (-t)‖ := by
  obtain ⟨c, hc, hb⟩ := exists_lower_bound_exp_sub hz; refine ⟨c, hc, fun t ht ↦ ?_⟩
  have hnorm : Real.exp t * ‖1 - z * Complex.exp (-t)‖ = ‖Complex.exp t - z‖ := by
    rw [← norm_exp_ofReal, ← norm_mul, mul_sub, mul_one, mul_left_comm, ← exp_add,
      add_neg_cancel, exp_zero, mul_one]
  exact le_of_mul_le_mul_left (hnorm.symm ▸ by simpa [mul_comm] using hb t ht) (Real.exp_pos t)

private noncomputable def lerchKernel (z v : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-v * t) * (1 - z * Complex.exp (-t)) ^ (-(n : ℤ))

private def lerchOpen (z : ℂ) : Set ℝ := {t : ℝ | 1 - z * Complex.exp (-t) ≠ 0}

private lemma isOpen_lerchOpen (z : ℂ) : IsOpen (lerchOpen z) := isOpen_ne.preimage (by fun_prop)

private lemma Ici_subset_lerchOpen {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    Set.Ici (0 : ℝ) ⊆ lerchOpen z := fun t ht h0 ↦ by
  obtain ⟨c, hc, hb⟩ := norm_one_sub_mul_exp_neg_ge hz
  have := hb t ht; rw [show 1 - z * Complex.exp (-t) = 0 from h0, norm_zero] at this; linarith

private lemma hasDerivAt_lerchKernel (z v : ℂ) (n : ℕ) {t : ℝ} (ht : t ∈ lerchOpen z) :
    HasDerivAt (lerchKernel z v n)
      (((n : ℂ) - v) * lerchKernel z v n t - (n : ℂ) * lerchKernel z v (n + 1) t) t := by
  set w : ℂ := 1 - z * Complex.exp (-t); have hφ_ne : w ≠ 0 := ht
  have hexp_d : HasDerivAt (fun u : ℝ ↦ Complex.exp (-v * u)) (Complex.exp (-v * t) * (-v)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.const_mul (-v)).cexp
  have hφ_d : HasDerivAt (fun u : ℝ ↦ 1 - z * Complex.exp (-u)) (z * Complex.exp (-t)) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.neg.cexp).const_mul z).const_sub (1 : ℂ)
  have hzpow_d : HasDerivAt (fun u : ℝ ↦ (1 - z * Complex.exp (-u)) ^ (-(n : ℤ)))
      (((-(n : ℤ) : ℂ) * w ^ (-(n : ℤ) - 1)) * (z * Complex.exp (-t))) t := by
    refine (((hφ_d.pow n).inv (pow_ne_zero n hφ_ne)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [zpow_neg, zpow_natCast])).congr_deriv ?_
    change -((n : ℂ) * w ^ (n - 1) * (z * Complex.exp (-t))) / (w ^ n) ^ 2 = _
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    field_simp [hφ_ne, pow_ne_zero n hφ_ne]
    cases n <;> simp only [CharP.cast_eq_zero, zero_mul, neg_zero, Nat.add_sub_cancel,
      pow_succ'] <;> push_cast <;> ring
  refine (hexp_d.mul hzpow_d).congr_deriv ?_
  have hpow_rel : w ^ (-(n : ℤ) - 1) * (z * Complex.exp (-t)) =
      w ^ (-((n + 1 : ℕ) : ℤ)) - w ^ (-(n : ℤ)) := by
    rw [show z * Complex.exp (-t) = 1 - w by dsimp [w]; ring, mul_sub, mul_one,
      show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, ← zpow_add_one₀ hφ_ne,
      show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]
  change (Complex.exp (-v * t) * (-v)) * w ^ (-(n : ℤ)) +
    Complex.exp (-v * t) * (((-(n : ℤ) : ℂ) * w ^ (-(n : ℤ) - 1)) * (z * Complex.exp (-t))) =
    ((n : ℂ) - v) * (Complex.exp (-v * t) * w ^ (-(n : ℤ))) -
      (n : ℂ) * (Complex.exp (-v * t) * w ^ (-((n + 1 : ℕ) : ℤ)))
  rw [mul_assoc (-(n : ℤ) : ℂ), hpow_rel]; push_cast; ring

private lemma contDiffOn_lerchKernel (z v : ℂ) (n : ℕ) :
    ContDiffOn ℝ ∞ (lerchKernel z v n) (lerchOpen z) := by
  rw [show lerchKernel z v n = fun t : ℝ ↦ Complex.exp (-v * t) *
      ((1 - z * Complex.exp (-t)) ^ n)⁻¹ from funext fun _ ↦ by simp [lerchKernel, zpow_neg]]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).contDiffOn.mul
    (((contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff.neg.cexp)).pow
      n).contDiffOn.inv fun _ ht ↦ pow_ne_zero n ht)

private lemma iteratedDeriv_lerchKernel_succ (z v : ℂ) (k n : ℕ) {t : ℝ} (ht : t ∈ lerchOpen z) :
    iteratedDeriv (k + 1) (lerchKernel z v n) t =
      ((n : ℂ) - v) * iteratedDeriv k (lerchKernel z v n) t -
        (n : ℂ) * iteratedDeriv k (lerchKernel z v (n + 1)) t := by
  have hev : deriv (lerchKernel z v n) =ᶠ[𝓝 t] fun u : ℝ ↦
      ((n : ℂ) - v) * lerchKernel z v n u - (n : ℂ) * lerchKernel z v (n + 1) u := by
    filter_upwards [(isOpen_lerchOpen z).mem_nhds ht] with u hu using
      (hasDerivAt_lerchKernel z v n hu).deriv
  have hcd (m : ℕ) : ContDiffAt ℝ (k : ℕ∞ω) (lerchKernel z v m) t :=
    ((contDiffOn_lerchKernel z v m).contDiffAt ((isOpen_lerchOpen z).mem_nhds ht)).of_le
      (by exact_mod_cast le_top)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
    iteratedDeriv_fun_sub (contDiffAt_const.mul (hcd n)) (contDiffAt_const.mul (hcd (n + 1))),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private noncomputable def lerchBound (c : ℝ) (v : ℂ) : ℕ → ℕ → ℝ
  | 0, n => c⁻¹ ^ n
  | k + 1, n => ‖(n : ℂ) - v‖ * lerchBound c v k n + (n : ℝ) * lerchBound c v k (n + 1)

private lemma norm_iteratedDeriv_lerchKernel_le {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) {t : ℝ}, 0 ≤ t →
      ‖iteratedDeriv k (lerchKernel z v n) t‖ ≤ lerchBound c v k n * Real.exp (-v.re * t) := by
  obtain ⟨c, hc, hb⟩ := norm_one_sub_mul_exp_neg_ge hz
  refine ⟨c, hc, fun k ↦ ?_⟩; induction k with
  | zero =>
    intro n t ht; rw [iteratedDeriv_zero, lerchKernel, lerchBound, norm_mul,
      norm_exp_neg_mul_ofReal, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow, mul_comm (Real.exp _),
      neg_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc (hb t ht)) n)
      (Real.exp_pos _).le
  | succ k ih =>
    intro n t ht; rw [iteratedDeriv_lerchKernel_succ z v k n (Ici_subset_lerchOpen hz ht)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_natCast, lerchBound, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih n ht) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ih (n + 1) ht) (Nat.cast_nonneg _))

private noncomputable def lerchIntegralStep (z s v : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m / Complex.Gamma (s + m) *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * iteratedDeriv m (lerchKernel z v 1) t

private lemma continuousOn_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (m : ℕ) :
    ContinuousOn (iteratedDeriv m (lerchKernel z v 1)) (Set.Ici 0) :=
  (((contDiffOn_lerchKernel z v 1).continuousOn_iteratedDerivWithin (m := m)
    (by exact_mod_cast le_top) (isOpen_lerchOpen z).uniqueDiffOn).congr fun _ ht ↦
      (iteratedDerivWithin_of_isOpen (isOpen_lerchOpen z) ht).symm).mono (Ici_subset_lerchOpen hz)

private lemma hasDerivAt_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (iteratedDeriv m (lerchKernel z v 1))
      (iteratedDeriv (m + 1) (lerchKernel z v 1) t) t := by
  have hnhds := (isOpen_lerchOpen z).mem_nhds (Ici_subset_lerchOpen hz ht)
  simpa only [iteratedDeriv_succ] using ((((contDiffOn_lerchKernel z v 1
    ).differentiableOn_iteratedDerivWithin (m := m)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))
    (isOpen_lerchOpen z).uniqueDiffOn).differentiableAt hnhds).congr_of_eventuallyEq (by
    filter_upwards [hnhds] with u hu using (iteratedDerivWithin_of_isOpen (isOpen_lerchOpen z)
      hu).symm)).hasDerivAt

private lemma integrableOn_lerchStepIntegrand {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m : ℕ} (hsm : 0 < s.re + m) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s + m - 1) * iteratedDeriv m (lerchKernel z v 1) t)
      (Set.Ioi 0) := by
  obtain ⟨c, _, hb⟩ := norm_iteratedDeriv_lerchKernel_le hz v
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hsm hv).const_mul
    (lerchBound c v m 1)).mono' (((continuousOn_ofReal_cpow_Ioi _).mul
      ((continuousOn_iteratedDeriv_lerchKernel hz v m).mono
        Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, add_re, natCast_re, one_re, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hb m 1 ht.le)
    (Real.rpow_pos_of_pos ht _).le

private lemma lerchIntegralStep_succ {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m : ℕ} (hsm : 0 < s.re + m) :
    lerchIntegralStep z s v m = lerchIntegralStep z s v (m + 1) := by
  obtain ⟨c, _, hb⟩ := norm_iteratedDeriv_lerchKernel_le hz v
  let fm : ℝ → ℂ := iteratedDeriv m (lerchKernel z v 1)
  let fm1 : ℝ → ℂ := iteratedDeriv (m + 1) (lerchKernel z v 1)
  have hint_m := integrableOn_lerchStepIntegrand hz hv hsm
  have hcast : s + ((m + 1 : ℕ) : ℂ) = s + m + 1 := by push_cast; ring
  have hint_m1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s + m) * fm1 t) (Set.Ioi 0) :=
    (integrableOn_lerchStepIntegrand hz hv (m := m + 1) (by push_cast; linarith)).congr_fun
      (fun _ _ ↦ by dsimp only [fm1]; rw [hcast, add_sub_cancel_right]) measurableSet_Ioi
  have hsm_ne : s + m ≠ 0 := fun h0 ↦ by
    have hr := congrArg re h0; simp only [add_re, natCast_re, zero_re] at hr; linarith
  have h_zero : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (s + m) * fm t) (𝓝[>] 0) (𝓝 0) := by
    have hc0 := (continuousAt_ofReal_cpow_const 0 (s + m) (Or.inl (by simp [hsm]))).tendsto
    rw [ofReal_zero, zero_cpow hsm_ne] at hc0
    simpa using (hc0.mono_left nhdsWithin_le_nhds).mul ((continuousOn_iteratedDeriv_lerchKernel hz
      v m 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have h_top : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (s + m) * fm R) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ ↦
        lerchBound c v m 1 * (R ^ (s.re + m) * Real.exp (-(v.re * R)))) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_cpow_eq_rpow_re_of_pos hR, add_re,
        natCast_re, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hb m 1 hR.le)
        (Real.rpow_pos_of_pos hR _).le)
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re + m) v.re hv).const_mul _)
  have hibp := MeasureTheory.integral_Ioi_deriv_mul_eq_sub (a := (0 : ℝ))
    (u := fun t : ℝ ↦ (t : ℂ) ^ (s + m)) (u' := fun t : ℝ ↦ (s + m) * (t : ℂ) ^ (s + m - 1))
    (v := fm) (v' := fm1)
    (fun t ht ↦ by simpa using (HasDerivAt.cpow_const (hasDerivAt_id' (t : ℂ))
      (ofReal_mem_slitPlane.2 ht) (c := s + m)).comp_ofReal)
    (fun _ ht ↦ hasDerivAt_iteratedDeriv_lerchKernel hz v m ht.le)
    (IntegrableOn.congr_fun ((hint_m.const_mul (s + m)).add hint_m1)
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi) h_zero h_top
  have hrel : (s + m) * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * fm t =
      -∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m) * fm1 t := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← integral_const_mul, ← integral_add (hint_m.const_mul _) hint_m1]
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring).trans
      (hibp.trans (sub_zero (0 : ℂ)))
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ) - 1) * fm1 t =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m) * fm1 t :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [hcast, add_sub_cancel_right]
  change (-1 : ℂ) ^ m / Complex.Gamma (s + m) *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * fm t =
    (-1 : ℂ) ^ (m + 1) / Complex.Gamma (s + ((m + 1 : ℕ) : ℂ)) *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ) - 1) * fm1 t
  rw [hint_eq, hcast, Gamma_add_one _ hsm_ne, pow_succ]
  field_simp [hsm_ne, Gamma_ne_zero_of_re_pos (s := s + m) (by rw [add_re, natCast_re]; exact hsm)]
  linear_combination hrel

private lemma lerchIntegralStep_eq {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m₁ m₂ : ℕ}
    (hm₁ : 0 < s.re + m₁) (hm₂ : 0 < s.re + m₂) :
    lerchIntegralStep z s v m₁ = lerchIntegralStep z s v m₂ := by
  suffices hle : ∀ {a b : ℕ}, a ≤ b → 0 < s.re + a →
      lerchIntegralStep z s v a = lerchIntegralStep z s v b by
    exact (le_total m₁ m₂).elim (fun h ↦ hle h hm₁) fun h ↦ (hle h hm₂).symm
  intro a b hab ha; induction b with
  | zero => obtain rfl := Nat.le_zero.mp hab; rfl
  | succ b ih =>
    exact (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ rfl) fun hlt ↦
      have hab' := Nat.lt_succ_iff.mp hlt
      (ih hab').trans (lerchIntegralStep_succ hz hv
        (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab']))

private lemma pos_add_floor_neg_re_succ (s : ℂ) :
    0 < s.re + ((Nat.floor (-s.re) + 1 : ℕ) : ℝ) := by
  push_cast; rcases le_or_gt 0 (-s.re) with h | h
  · linarith [Nat.lt_floor_add_one (-s.re)]
  · rw [Nat.floor_of_nonpos h.le]; push_cast; linarith

/-- Regularized Mellin–Laplace integral representation of `Complex.lerchZeta`: for
$z \notin [1, \infty)$, $\mathrm{Re}(v) > 0$, and every $m \in \mathbb{N}$ with
$\mathrm{Re}(s + m) > 0$,
$$\Phi(z, s, v)
  = \frac{(-1)^m}{\Gamma(s + m)}
    \int_0^{\infty} t^{s + m - 1}
    \frac{\partial^m}{\partial t^m}
    \!\left(\frac{e^{-v t}}{1 - z e^{-t}}\right)\,\mathrm{d}t.$$ -/
theorem lerchZeta_eq_regIntegral_of_add_pos {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re)
    {m : ℕ} (hm : 0 < (s + (m : ℂ)).re) :
    lerchZeta z s v =
      ((-1 : ℂ) ^ m / Complex.Gamma (s + (m : ℂ))) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) *
          iteratedDeriv m
            (fun u : ℝ ↦ Complex.exp (-v * (u : ℂ)) / (1 - z * Complex.exp (-(u : ℂ)))) t := by
  have hz1 : z ≠ 1 := fun h ↦ hz ⟨1, le_rfl, by simp [h]⟩
  have hv_ne : ∀ n : ℕ, v + (n : ℂ) ≠ 0 := add_natCast_ne_zero_of_re_pos hv
  let m₀ : ℕ := Nat.floor (-s.re) + 1
  have hdef : lerchZeta z s v = lerchIntegralStep z s v m₀ := by
    classical
    rw [lerchZeta_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hz1 h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hz, hv_ne⟩))]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv))]
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.cast_zero, add_zero, zero_add,
      one_mul]
    rfl
  have hker : lerchKernel z v 1 =
      fun u : ℝ ↦ Complex.exp (-v * (u : ℂ)) / (1 - z * Complex.exp (-(u : ℂ))) := by
    ext u; simp [lerchKernel, div_eq_mul_inv]
  have hm' : 0 < s.re + m := by simpa [add_re, natCast_re] using hm
  rw [hdef, lerchIntegralStep_eq hz hv (pos_add_floor_neg_re_succ s) hm', lerchIntegralStep, hker]

/-- Coincidence of `Complex.lerchZeta` with `hurwitzLerchZeta` on the open unit disk $\|z\| < 1$
for all $s \in \mathbb{C}$ and $v \notin -\mathbb{N}$. -/
theorem lerchZeta_eq_hurwitzLerchZeta {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) {v : ℂ}
    (hv : ∀ n : ℕ, v + (n : ℂ) ≠ 0) :
    lerchZeta z s v = hurwitzLerchZeta z s v := by
  have hv_ne : ∀ n : ℕ, (n : ℂ) + v ≠ 0 := fun n ↦ by rw [add_comm]; exact hv n
  refine (hasSum_lerchZeta hz hv |>.congr_fun fun n ↦ ?_).unique
    (hasSum_hurwitzLerchZeta_of_norm_lt_one hz s hv_ne)
  rw [add_comm v (n : ℂ), cpow_neg, div_eq_mul_inv, mul_comm]

/-- Hypergeometric specialization of `Complex.lerchZeta` at $s = 1$: for $\|z\| < 1$ and
$v \notin -\mathbb{N}$, $\Phi(z, 1, v) = v^{-1}\,{}_2F_1(1, v; v + 1; z)$. -/
theorem lerchZeta_one_eq_ordinaryHypergeometric {z : ℂ} (hz : ‖z‖ < 1) {v : ℂ}
    (hv : ∀ n : ℕ, v + (n : ℂ) ≠ 0) :
    lerchZeta z 1 v = v⁻¹ * ordinaryHypergeometric 1 v (v + 1) z := by
  have hv0 : v ≠ 0 := by simpa using hv 0
  have hv_ne : ∀ n : ℕ, (n : ℂ) + v ≠ 0 := fun n ↦ by rw [add_comm]; exact hv n
  rw [lerchZeta_eq_hurwitzLerchZeta hz 1 hv,
    hurwitzLerchZeta_of_forall_add_ne_zero z 1 hv_ne,
    ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hpoch_ne : (ascPochhammer ℂ n).eval (v + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    have h1 := hv_ne (k + 1)
    push_cast at h1
    exact h1 (by linear_combination hk)
  have hpoch_succ : v * (ascPochhammer ℂ n).eval (v + 1) =
      (ascPochhammer ℂ n).eval v * (v + (n : ℂ)) :=
    ascPochhammer_eval_succ n v
  have hfac_ne : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hvn_ne : (n : ℂ) + v ≠ 0 := hv_ne n
  rw [cpow_one, ascPochhammer_eval_one, smul_eq_mul]
  field_simp [hv0, hpoch_ne, hfac_ne, hvn_ne]
  linear_combination z ^ n * hpoch_succ

end Complex
