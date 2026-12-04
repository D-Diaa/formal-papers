module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ExponentialSum.OscillatoryIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Truncated Poisson Summation and van der Corput B-Process

Truncated Poisson summation with explicit logarithmic error and the quantitative van der Corput
$B$-process stationary-phase conversion for exponential sums $\sum_{M < n \le N} e(f(n))$, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `CircleMethod.norm_sum_Ioc_stdExp_sub_sum_integral_le_of_monotoneOn`,
  `CircleMethod.norm_sum_Ioc_stdExp_sub_sum_integral_le_of_antitoneOn`: truncated Poisson
  summation for monotone and antitone derivatives on $[M, N]$.
- `CircleMethod.norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le`: van der Corput $B$-process
  stationary-phase conversion for $C^4$ phases.

## Main declarations

- `CircleMethod.norm_sum_Ioc_stdExp_sub_sum_integral_le_of_monotoneOn`
- `CircleMethod.norm_sum_Ioc_stdExp_sub_sum_integral_le_of_antitoneOn`
- `CircleMethod.norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le`
-/

public section

open scoped BigOperators Real

namespace CircleMethod

section TruncatedPoisson

private lemma sum_Icc_int_eq_range {α : Type*} [AddCommMonoid α] {a b : ℤ} (_ : a ≤ b)
    (f : ℤ → α) :
    ∑ ν ∈ Finset.Icc a b, f ν = ∑ j ∈ Finset.range ((b - a).toNat + 1), f (a + j) :=
  (Finset.sum_nbij' (fun j : ℕ ↦ a + j) (fun ν : ℤ ↦ (ν - a).toNat)
    (fun _ h ↦ by simp at h ⊢; omega) (fun _ h ↦ by simp at h ⊢; omega) (fun _ _ ↦ by omega)
    (fun _ h ↦ by simp at h; omega) fun _ _ ↦ rfl).symm

private lemma sum_range_mul_sub_eq' (c : ℕ → ℝ) (v : ℕ → ℂ) : ∀ m : ℕ,
    ∑ j ∈ Finset.range (m + 1), (c j : ℂ) * (v (j + 1) - v j) = (c m : ℂ) * v (m + 1) -
      (c 0 : ℂ) * v 0 - ∑ j ∈ Finset.range m, ((c (j + 1) - c j : ℝ) : ℂ) * v (j + 1)
  | 0 => by simp [mul_sub]
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_mul_sub_eq' c v m, Finset.sum_range_succ]
      push_cast; ring

private lemma norm_sum_range_mul_sub_le {m : ℕ} {c : ℕ → ℝ} {v : ℕ → ℂ} {K : ℝ}
    (hc : ∀ j < m, c j ≤ c (j + 1)) (hv : ∀ j ≤ m + 1, ‖v j‖ ≤ K) :
    ‖∑ j ∈ Finset.range (m + 1), (c j : ℂ) * (v (j + 1) - v j)‖ ≤
      (|c m| + |c 0| + (c m - c 0)) * K := by
  rw [sum_range_mul_sub_eq']
  have hpt (k j : ℕ) (hj : j ≤ m + 1) : ‖(c k : ℂ) * v j‖ ≤ |c k| * K := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hv j hj
  have hsum : ‖∑ j ∈ Finset.range m, ((c (j + 1) - c j : ℝ) : ℂ) * v (j + 1)‖ ≤ (c m - c 0) * K :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ (c (j + 1) - c j) * K) fun j hj ↦ by
      have hnn := sub_nonneg.mpr (hc j (Finset.mem_range.mp hj))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hv _ (by have := Finset.mem_range.mp hj; omega)) hnn
    ).trans_eq (by rw [← Finset.sum_mul, Finset.sum_range_sub c m]))
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hpt m _ le_rfl) (hpt 0 0 (Nat.zero_le _)))) hsum)).trans_eq (by ring)

private lemma norm_integral_ofReal_mul_deriv_le_of_monotoneOn {a b K : ℝ} {h : ℝ → ℝ}
    {F F' : ℝ → ℂ} (hab : a ≤ b) (hh_cont : ContinuousOn h (Set.Icc a b))
    (hh_mono : MonotoneOn h (Set.Icc a b)) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ K) :
    ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (|h a| + |h b| + (h b - h a)) * K := by
  have hK_nn : 0 ≤ K := (norm_nonneg (F a)).trans (hK a ⟨le_rfl, hab⟩)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero, sub_self, add_zero]; positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hM_nn : 0 ≤ M := (norm_nonneg (F' a)).trans (hM a ⟨le_rfl, hab⟩)
  have hε' : 0 < ε / ((b - a) * (M + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont) _ hε'
  set n : ℕ := ⌈(b - a) / δ⌉₊ + 1; have hn : (0 : ℝ) < n := by positivity
  have hstep : (b - a) / (n : ℝ) < δ := (div_lt_iff₀ hn).mpr ((div_lt_iff₀ hδ_pos).mp
    ((Nat.le_ceil _).trans_lt (by dsimp [n]; norm_cast; omega)) |>.trans_eq (mul_comm _ _))
  let x : ℕ → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / n)
  have hxn : x n = b := by dsimp [x]; field_simp [hn.ne']; ring
  have hxd (j : ℕ) : x (j + 1) - x j = (b - a) / n := by dsimp [x]; push_cast; ring
  have hxl (j : ℕ) : x j ≤ x (j + 1) := by linarith [hxd j, div_pos (sub_pos.mpr hlt) hn]
  have hxm {j : ℕ} (hj : j ≤ n) : x j ∈ Set.Icc a b := ⟨le_add_of_nonneg_right (by positivity), by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj)
      (div_pos (sub_pos.mpr hlt) hn).le; rw [mul_div_cancel₀ _ hn.ne'] at this; dsimp [x]; linarith⟩
  have hsub {j : ℕ} (hj : j < n) : Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b :=
    Set.uIcc_of_le (hxl j) ▸ Set.Icc_subset_Icc (hxm hj.le).1 (hxm hj).2
  have hint (j) (hj : j < n) : IntervalIntegrable (fun t ↦ (h t : ℂ) * F' t)
      MeasureTheory.volume (x j) (x (j + 1)) := ((Complex.continuous_ofReal.comp_continuousOn
    (hh_cont.mono (hsub hj))).mul (hF'_cont.mono (hsub hj))).intervalIntegrable
  let S : ℂ := ∑ j ∈ Finset.range n, (h (x j) : ℂ) * (F (x (j + 1)) - F (x j))
  have herr : ‖(∫ t in a..b, (h t : ℂ) * F' t) - S‖ ≤ ε := by
    rw [show a = x 0 by simp [x], ← hxn, ← intervalIntegral.sum_integral_adjacent_intervals hint,
      show S = ∑ j ∈ Finset.range n, ∫ t in x j..x (j + 1), (h (x j) : ℂ) * F' t from
        Finset.sum_congr rfl fun j hj ↦ by
          have hl := Finset.mem_range.mp hj
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hxl j)
              (hF_cont.mono (Set.uIcc_of_le (hxl j) ▸ hsub hl)) (fun t ht ↦ hF_deriv t
                ⟨(hxm hl.le).1.trans_lt ht.1, ht.2.trans_le (hxm hl).2⟩)
              (hF'_cont.mono (hsub hl)).intervalIntegrable], ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']))
    have hl := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (hint j hl)
      ((hF'_cont.mono (hsub hl)).intervalIntegrable.const_mul _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ε / ((b - a) * (M + 1)) * (M + 1)) fun t ht ↦ ?_).trans_eq (by
      rw [abs_of_nonneg (sub_nonneg.mpr (hxl j)), hxd]
      field_simp [(sub_pos.mpr hlt).ne', (by linarith : M + 1 ≠ 0), hn.ne'])
    rw [Set.uIoc_of_le (hxl j)] at ht
    have htm : t ∈ Set.Icc a b := ⟨(hxm hl.le).1.trans ht.1.le, ht.2.trans (hxm hl).2⟩
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by simpa [Real.dist_eq] using (hδ t htm (x j) (hxm hl.le)
      ((Real.dist_eq t (x j) ▸ abs_of_nonneg (sub_nonneg.mpr ht.1.le)).symm ▸
        (sub_le_sub_right ht.2 _).trans_lt (hxd j ▸ hstep))).le)
      ((hM t htm).trans (by linarith)) (norm_nonneg _) hε'.le
  have hS : ‖S‖ ≤ (|h a| + |h b| + (h b - h a)) * K := by
    have hb := norm_sum_range_mul_sub_le (m := n - 1) (c := fun j ↦ h (x j)) (v := fun j ↦ F (x j))
      (fun j _ ↦ hh_mono (hxm (by omega)) (hxm (by omega)) (hxl j))
        (fun j hj ↦ hK _ (hxm (by omega)))
    have hle : h (x (n - 1)) ≤ h b :=
      hh_mono (hxm (Nat.sub_le _ _)) ⟨hab, le_rfl⟩ (hxn ▸ by simpa [n] using hxl (n - 1))
    have hadd : |h (x (n - 1))| + h (x (n - 1)) ≤ |h b| + h b := by
      rcases le_total 0 (h (x (n - 1))) with hh | hh <;>
        [rw [abs_of_nonneg hh, abs_of_nonneg (hh.trans hle)]; rw [abs_of_nonpos hh]] <;>
        linarith [neg_le_abs (h b)]
    rw [show n - 1 + 1 = n by omega, show x 0 = a by simp [x]] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) hK_nn)
  simpa [sub_add_cancel] using (norm_add_le S _).trans (add_le_add hS herr)

private lemma norm_integral_ofReal_mul_deriv_le_of_antitoneOn {a b K : ℝ} {h : ℝ → ℝ}
    {F F' : ℝ → ℂ} (hab : a ≤ b) (hh_cont : ContinuousOn h (Set.Icc a b))
    (hh_anti : AntitoneOn h (Set.Icc a b)) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ K) :
    ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (|h a| + |h b| + (h a - h b)) * K := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, intervalIntegral.integral_neg, norm_neg,
    abs_neg, neg_sub_neg] using norm_integral_ofReal_mul_deriv_le_of_monotoneOn hab hh_cont.neg
    (fun _ hx _ hy hxy ↦ neg_le_neg (hh_anti hx hy hxy)) hF_cont hF_deriv hF'_cont hK

private lemma hasSum_sawtooth_integral_zero_one {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    HasSum (fun m : ℤ ↦ (-1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) *
        ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * φ t)
      (∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) * φ t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let L : (ℝ → ℂ) → AddCircle (1 : ℝ) → ℂ := AddCircle.liftIoc (1 : ℝ) 0
  let f₀ : ℝ → ℂ := fun t ↦ ((t - 1 / 2 : ℝ) : ℂ)
  have mkLp {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1)) :
      MeasureTheory.MemLp (L ψ) 2 AddCircle.haarAddCircle := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
    have hs : Set.Ioc (0 : ℝ) (0 + 1) ⊆ Set.Icc (0 : ℝ) 1 := by simp [Set.Ioc_subset_Icc_self]
    exact ((MeasureTheory.memLp_const C).mono' ((hψ.aestronglyMeasurable measurableSet_Icc
      ).mono_measure (MeasureTheory.Measure.restrict_mono hs le_rfl)) (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        exact hC x (hs hx))).memLp_liftIoc.haarAddCircle
  simpa only [show ∀ m : ℤ, fourierCoeff (L f₀) m = -1 / (2 * (Real.pi : ℂ) * Complex.I * m) by
      intro m; rw [fourierCoeff_liftIoc_eq, show fourierCoeffOn (lt_add_of_pos_right (0 : ℝ)
        zero_lt_one) f₀ m = bernoulliFourierCoeff 1 m by
        simp [bernoulliFourierCoeff, bernoulliFun_one, f₀], bernoulliFourierCoeff_eq one_ne_zero]
      simp,
    show ∀ m : ℤ, fourierCoeff (L φ) (0 - m) = ∫ t in (0 : ℝ)..1, stdExp (m * t) * φ t by
      intro m; rw [zero_sub, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
      simp only [zero_add, sub_zero, div_one, one_smul, neg_neg, smul_eq_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [fourier_coe_apply, stdExp_def]; congr 2; push_cast; ring,
    show fourierCoeff (L f₀ * L φ) 0 = ∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) * φ t by
      rw [fourierCoeff_eq_intervalIntegral _ 0 0]
      simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, Pi.mul_apply]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have ht' : t ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa [Set.uIoc_of_le zero_le_one] using ht
      dsimp [L]; rw [AddCircle.liftIoc_coe_apply ht', AddCircle.liftIoc_coe_apply ht']
    ] using (mkLp (ψ := f₀) (by fun_prop)).hasSum_fourierCoeff_mul (mkLp hφ) 0

private lemma hasSum_eulerMaclaurin_unit {n : ℤ} {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (n : ℝ) ((n : ℝ) + 1)))
    (hg_deriv : ∀ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (n : ℝ) ((n : ℝ) + 1))) :
    HasSum (fun m : ℤ ↦ -(m : ℂ)⁻¹ *
        ∫ x in (n : ℝ)..((n : ℝ) + 1), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x))
      ((stdExp (g (n : ℝ)) + stdExp (g ((n : ℝ) + 1))) / 2 -
        ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x)) := by
  let c2 : ℂ := 2 * (Real.pi : ℂ) * Complex.I; let v : ℝ → ℂ := fun t ↦ stdExp (g ((n : ℝ) + t))
  let v' : ℝ → ℂ := fun t ↦ c2 * (g' ((n : ℝ) + t) : ℂ) * stdExp (g ((n : ℝ) + t))
  have hsh : ∀ t ∈ Set.Icc (0 : ℝ) 1, (n : ℝ) + t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hv : ContinuousOn v (Set.Icc (0 : ℝ) 1) :=
    continuous_stdExp.comp_continuousOn (hg_cont.comp (by fun_prop) hsh)
  have hv' : ContinuousOn v' (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_const (c := c2)).mul (Complex.continuous_ofReal.comp_continuousOn
      (hg'_cont.comp (by fun_prop) hsh))).mul hv
  have hrhs : ∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) * v' t =
      (stdExp (g (n : ℝ)) + stdExp (g ((n : ℝ) + 1))) / 2 -
        ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : ℂ)) (v := v) (v' := v') (u' := fun _ ↦ 1)
        (by fun_prop) (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hv)
        (fun t _ ↦ ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).ofReal_comp) (fun t ht ↦ by
          simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
          exact ((hasDerivAt_stdExp _).scomp t ((hg_deriv _ ⟨by linarith [ht.1],
            by linarith [ht.2]⟩).comp t ((hasDerivAt_id' t).const_add (n : ℝ)) |>.congr_deriv
            (by ring))).congr_deriv (by rw [Complex.real_smul]; dsimp [v', c2]; ring))
        intervalIntegrable_const (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hv').intervalIntegrable,
      show (∫ t in (0 : ℝ)..1, (1 : ℂ) * v t) = ∫ t in (0 : ℝ)..1, v t by simp,
      show ∫ t in (0 : ℝ)..1, v t = ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x) by
        simpa [v] using intervalIntegral.integral_comp_add_left (fun x ↦ stdExp (g x)) (n : ℝ)
          (a := (0 : ℝ)) (b := 1)]
    dsimp [v]; rw [add_zero]; push_cast; ring
  refine (hrhs ▸ hasSum_sawtooth_integral_zero_one hv').congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have hint : ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * v' t = c2 *
      ∫ x in (n : ℝ)..((n : ℝ) + 1), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x) := by
    rw [show ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * v' t = ∫ t in (0 : ℝ)..1, c2 *
        ((g' ((n : ℝ) + t) : ℂ) * stdExp (g ((n : ℝ) + t) + (m : ℝ) * ((n : ℝ) + t))) from
        intervalIntegral.integral_congr fun t _ ↦ by
          have hper : stdExp ((m : ℝ) * t) = stdExp ((m : ℝ) * ((n : ℝ) + t)) := by
            rw [show (m : ℝ) * ((n : ℝ) + t) = (m : ℝ) * t + ((m * n : ℤ) : ℝ) by
              push_cast; ring, stdExp_add_intCast]
          dsimp [v']; rw [hper, stdExp_add]; ring, intervalIntegral.integral_const_mul]
    congr 1; simpa using intervalIntegral.integral_comp_add_left
      (fun x ↦ (g' x : ℂ) * stdExp (g x + (m : ℝ) * x)) (n : ℝ) (a := (0 : ℝ)) (b := 1)
  rw [hint, ← mul_assoc]; congr 1; dsimp [c2]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hm]

private lemma hasSum_eulerMaclaurin_int {M N : ℤ} {g g' : ℝ → ℝ} (hMN : M ≤ N)
    (hg_cont : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)))
    (hg_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (M : ℝ) (N : ℝ))) :
    HasSum (fun m : ℤ ↦ -(m : ℂ)⁻¹ *
        ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x))
      ((∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) -
        (stdExp (g (M : ℝ)) + stdExp (g (N : ℝ))) / 2 -
        ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) := by
  set k : ℕ := (N - M).toNat; let x : ℕ → ℝ := fun j ↦ (M : ℝ) + (j : ℝ)
  have hx0 : x 0 = (M : ℝ) := by simp [x]
  have hxk : x k = (N : ℝ) := by dsimp [x, k]; exact_mod_cast (by omega : M + (N - M).toNat = N)
  have hx1 (j : ℕ) : x (j + 1) = x j + 1 := by dsimp [x]; push_cast; ring
  have hx_sub {j : ℕ} (hj : j < k) : Set.Icc (x j) (x j + 1) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
    Set.Icc_subset_Icc (by dsimp [x]; linarith)
      (by dsimp [x, k]; exact_mod_cast (by omega : M + (j : ℤ) + 1 ≤ N))
  have hi_adj (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc (M : ℝ) (N : ℝ))) :
      ∑ j ∈ Finset.range k, ∫ t in x j..x (j + 1), F t = ∫ t in (M : ℝ)..(N : ℝ), F t :=
    hx0 ▸ hxk ▸ intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ (hF.mono
      (by rw [Set.uIcc_of_le (by rw [hx1]; linarith), hx1]; exact hx_sub hj)).intervalIntegrable
  have hsum : HasSum (fun m : ℤ ↦ ∑ j ∈ Finset.range k, -(m : ℂ)⁻¹ *
        ∫ t in x j..x (j + 1), (g' t : ℂ) * stdExp (g t + (m : ℝ) * t))
      (∑ j ∈ Finset.range k, ((stdExp (g (x j)) + stdExp (g (x (j + 1)))) / 2 -
        ∫ t in x j..x (j + 1), stdExp (g t))) := hasSum_sum fun j hj ↦ by
    have hlt := Finset.mem_range.mp hj; have hsub := hx_sub hlt; dsimp [k] at hlt
    have hxe : x j = ((M + (j : ℤ) : ℤ) : ℝ) := by dsimp [x]; push_cast; ring
    rw [hx1 j, hxe]; rw [hxe] at hsub
    exact hasSum_eulerMaclaurin_unit (hg_cont.mono hsub) (fun t ht ↦ hg_deriv t
      ⟨(by exact_mod_cast (by omega : M ≤ M + (j : ℤ)) : (M : ℝ) ≤ _).trans_lt ht.1,
       ht.2.trans_le (by exact_mod_cast (by omega : M + (j : ℤ) + 1 ≤ N))⟩) (hg'_cont.mono hsub)
  have havg (r : ℕ) : ∑ j ∈ Finset.range r, (stdExp (g (x j)) + stdExp (g (x (j + 1)))) / 2 =
      (∑ j ∈ Finset.range (r + 1), stdExp (g (x j))) - (stdExp (g (x 0)) + stdExp (g (x r))) / 2 :=
    Nat.rec (by simp) (fun r ih ↦ by
      rw [Finset.sum_range_succ _ r, ih, Finset.sum_range_succ _ (r + 1)]; ring) r
  have hIcc_eq : ∑ j ∈ Finset.range (k + 1), stdExp (g (x j)) =
      ∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ)) := by
    rw [sum_Icc_int_eq_range hMN]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [x]; push_cast; ring
  rw [Finset.sum_sub_distrib, havg k, hIcc_eq, hx0, hxk,
    hi_adj (fun x ↦ stdExp (g x)) (continuous_stdExp.comp_continuousOn hg_cont)] at hsum
  refine hsum.congr_fun fun m ↦ ?_; rw [← Finset.mul_sum]; congr 1
  exact (hi_adj _ ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
    (continuous_stdExp.comp_continuousOn (hg_cont.add (by fun_prop))))).symm

private lemma hasSum_inv_sub_add_harmonic : ∀ K : ℕ,
    HasSum (fun j : ℕ ↦ if j = 0 then (0 : ℝ) else 1 / (j : ℝ) - 1 / ((j + K : ℕ) : ℝ))
      (harmonic K : ℝ)
  | 0 => by simp [hasSum_zero]
  | K + 1 => by
    have hpart (N : ℕ) : ∑ j ∈ Finset.range (N + 1), (if j = 0 then (0 : ℝ) else
        1 / ((j + K : ℕ) : ℝ) - 1 / ((j + (K + 1) : ℕ) : ℝ)) =
        1 / ((K + 1 : ℕ) : ℝ) - 1 / ((N + (K + 1) : ℕ) : ℝ) := Nat.rec (by simp) (fun N ih ↦ by
      rw [Finset.sum_range_succ, ih, ite_eq_right_iff.mpr (by omega)]; push_cast; ring) N
    have hstep : HasSum (fun j : ℕ ↦ if j = 0 then (0 : ℝ) else 1 / ((j + K : ℕ) : ℝ) -
        1 / ((j + (K + 1) : ℕ) : ℝ)) (1 / ((K + 1 : ℕ) : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ by
        split_ifs; · rfl
        · exact sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
            (by exact_mod_cast (by omega : j + K ≤ j + (K + 1)))),
        ← Filter.tendsto_add_atTop_iff_nat 1, ← sub_zero (1 / ((K + 1 : ℕ) : ℝ))]
      exact (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat K))).congr' (Filter.Eventually.of_forall fun N ↦ by
          have := (hpart N).symm; push_cast at this ⊢; convert this using 2
          simp only [one_div, Function.comp_apply, Nat.cast_add]; ring)
    simpa only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div] using
      ((hasSum_inv_sub_add_harmonic K).add hstep).congr_fun fun j ↦ by
        split_ifs <;> simp [sub_eq_add_neg]

private lemma norm_eulerMaclaurin_tail_term_le {M N : ℤ} {g g' : ℝ → ℝ}
    (hMN : (M : ℝ) ≤ (N : ℝ)) (hg_cont : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)))
    (hg_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (M : ℝ) (N : ℝ)))
    (hg'_ord : MonotoneOn g' (Set.Icc (M : ℝ) (N : ℝ)) ∨ AntitoneOn g' (Set.Icc (M : ℝ) (N : ℝ)))
    (hg'_nn : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ g' x)
    {m : ℤ} {s c a_val : ℝ} (hs : s = 1 ∨ s = -1) (hc : 0 < c) (hm : (m : ℝ) = s * c)
    (hden : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < c + s * g' x)
    (ha_val : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), g' x / (c + s * g' x) ≤ a_val) :
    ‖-(m : ℂ)⁻¹ * ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x)‖ ≤
      a_val / (Real.pi * c) := by
  let c2 : ℂ := 2 * (Real.pi : ℂ) * Complex.I; let h : ℝ → ℝ := fun x ↦ g' x / (c + s * g' x)
  let F : ℝ → ℂ := fun x ↦ stdExp (g x + (m : ℝ) * x) / c2
  let F' : ℝ → ℂ := fun x ↦ ((g' x + (m : ℝ) : ℝ) : ℂ) * stdExp (g x + (m : ℝ) * x)
  have hh : ContinuousOn h (Set.Icc (M : ℝ) (N : ℝ)) :=
    hg'_cont.div (continuousOn_const.add (continuousOn_const.mul hg'_cont))
      fun x hx ↦ (hden x hx).ne'
  have he : ContinuousOn (fun x ↦ stdExp (g x + (m : ℝ) * x)) (Set.Icc (M : ℝ) (N : ℝ)) :=
    continuous_stdExp.comp_continuousOn
      (hg_cont.add ((continuousOn_const (c := (m : ℝ))).mul continuousOn_id))
  have hFd : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt F (F' x) x := fun x hx ↦
    (((hasDerivAt_stdExp _).scomp x ((hg_deriv x hx).add
      (by simpa using (hasDerivAt_id x).const_mul (m : ℝ)))).div_const _).congr_deriv
      (by rw [Complex.real_smul]; dsimp [F', c2]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hF' : ContinuousOn F' (Set.Icc (M : ℝ) (N : ℝ)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hg'_cont.add (continuousOn_const (c := (m : ℝ))))).mul he
  have hFn : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ‖F x‖ ≤ (2 * Real.pi)⁻¹ := fun _ _ ↦ by
    simp [F, c2, norm_stdExp, abs_of_pos Real.pi_pos]
  have hint_bd : ‖∫ x in (M : ℝ)..(N : ℝ), (h x : ℂ) * F' x‖ ≤ a_val / Real.pi := by
    have hpi (v : ℝ) (hv : v ≤ a_val) : 2 * v * (2 * Real.pi)⁻¹ ≤ a_val / Real.pi :=
      (by field_simp [Real.pi_ne_zero] : 2 * v * (2 * Real.pi)⁻¹ = v / Real.pi).trans_le
        (div_le_div_of_nonneg_right hv Real.pi_pos.le)
    rcases hg'_ord with ho | ho <;> [have hb := norm_integral_ofReal_mul_deriv_le_of_monotoneOn
      hMN hh (fun x hx y hy hxy ↦ by
        dsimp [h]; rw [div_le_div_iff₀ (hden x hx) (hden y hy)]; nlinarith [ho hx hy hxy])
      (he.div_const _) hFd hF' hFn; have hb := norm_integral_ofReal_mul_deriv_le_of_antitoneOn
      hMN hh (fun x hx y hy hxy ↦ by
        dsimp [h]; rw [div_le_div_iff₀ (hden y hy) (hden x hx)]; nlinarith [ho hx hy hxy])
      (he.div_const _) hFd hF' hFn] <;>
    · rw [abs_of_nonneg (div_nonneg (hg'_nn _ ⟨le_rfl, hMN⟩) (hden _ ⟨le_rfl, hMN⟩).le),
        abs_of_nonneg (div_nonneg (hg'_nn _ ⟨hMN, le_rfl⟩) (hden _ ⟨hMN, le_rfl⟩).le)] at hb
      first | exact hb.trans (by linarith [hpi (h (N : ℝ)) (ha_val _ ⟨hMN, le_rfl⟩)])
            | exact hb.trans (by linarith [hpi (h (M : ℝ)) (ha_val _ ⟨le_rfl, hMN⟩)])
  have hint_eq : ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x) =
      (s : ℂ) * ∫ x in (M : ℝ)..(N : ℝ), (h x : ℂ) * F' x := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hMN] at hx; dsimp [h, F']
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; apply Complex.ofReal_inj.mpr
    have hid := (div_mul_cancel₀ (g' x) (hden x hx).ne').symm
    rcases hs with rfl | rfl <;> rw [hm] <;> linear_combination hid
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  rw [hint_eq, norm_mul, norm_neg, norm_inv, Complex.norm_intCast, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, hs_abs, show |(m : ℝ)| = c by
      rw [hm, abs_mul, hs_abs, one_mul, abs_of_pos hc], one_mul]
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by ring)

private lemma norm_sum_Ioc_stdExp_sub_sum_integral_le_aux {M N : ℤ} {f f' : ℝ → ℝ}
    (hMN : M ≤ N) (hf_cont : ContinuousOn f (Set.Icc (M : ℝ) (N : ℝ)))
    (hf_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc (M : ℝ) (N : ℝ))) {k : ℤ} {K : ℕ} (hK1 : 1 ≤ K)
    (hg'_nn : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ f' x - (k : ℝ))
    (hg'_lt_K : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), f' x - (k : ℝ) < (K : ℝ))
    (hK_le : (K : ℝ) ≤ |f' (N : ℝ) - f' (M : ℝ)| + 2)
    (hord : MonotoneOn f' (Set.Icc (M : ℝ) (N : ℝ)) ∨ AntitoneOn f' (Set.Icc (M : ℝ) (N : ℝ))) :
    ‖(∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ Finset.Icc k (k + (K : ℤ)),
          ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)‖ ≤
      2 + Real.log (|f' (N : ℝ) - f' (M : ℝ)| + 2) := by
  have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN
  let g : ℝ → ℝ := fun x ↦ f x - (k : ℝ) * x; let g' : ℝ → ℝ := fun x ↦ f' x - (k : ℝ)
  have hg_cont : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) :=
    hf_cont.sub ((continuousOn_const (c := (k : ℝ))).mul continuousOn_id)
  have hg'_cont : ContinuousOn g' (Set.Icc (M : ℝ) (N : ℝ)) :=
    hf'_cont.sub (continuousOn_const (c := (k : ℝ)))
  have hg_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x := fun x hx ↦
    (hf_deriv x hx).sub (by simpa using (hasDerivAt_id x).const_mul (k : ℝ))
  have hg'_ord : MonotoneOn g' (Set.Icc (M : ℝ) (N : ℝ)) ∨
      AntitoneOn g' (Set.Icc (M : ℝ) (N : ℝ)) := hord.imp
    (fun h _ hx _ hy hxy ↦ sub_le_sub_right (h hx hy hxy) _)
    (fun h _ hx _ hy hxy ↦ sub_le_sub_right (h hx hy hxy) _)
  let term : ℤ → ℂ := fun m ↦
    -(m : ℂ)⁻¹ * ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x)
  let tail : ℤ → ℂ := fun m ↦ if -(K : ℤ) ≤ m ∧ m ≤ 0 then 0 else term m
  have htail_hasSum : HasSum tail ((∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) -
      (stdExp (g (M : ℝ)) + stdExp (g (N : ℝ))) / 2 - (∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) -
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (-1), term m) := by
    have hsub : HasSum (fun m : ℤ ↦ if -(K : ℤ) ≤ m ∧ m ≤ -1 then term m else 0)
        (∑ m ∈ Finset.Icc (-(K : ℤ)) (-1), term m) :=
      (hasSum_sum fun j _ ↦ hasSum_ite_eq j (term j)).congr_fun fun m ↦ by
        simpa only [Finset.mem_Icc, eq_comm] using
          (Finset.sum_ite_eq' (Finset.Icc (-(K : ℤ)) (-1)) m term).symm
    refine ((hasSum_eulerMaclaurin_int hMN hg_cont hg_deriv hg'_cont).sub hsub).congr_fun
      fun m ↦ ?_
    dsimp [tail]; rcases eq_or_ne m 0 with rfl | hm0; · simp [term]
    split_ifs <;> first | exact (sub_self _).symm | exact (sub_zero _).symm | omega
  let c2pi : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hstd_pt (μ z : ℤ) : stdExp (g (z : ℝ) - (μ : ℝ) * (z : ℝ)) = stdExp (f (z : ℝ)) := by
    rw [show g (z : ℝ) - (μ : ℝ) * (z : ℝ) = f (z : ℝ) + ((-(k + μ) * z : ℤ) : ℝ) by
      dsimp [g]; push_cast; ring, stdExp_add_intCast]
  have hsum_neg_split : ∑ m ∈ Finset.Icc (-(K : ℤ)) (-1), term m =
      (∑ ν ∈ Finset.Icc 1 K, ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x - (ν : ℝ) * x)) +
        ∑ ν ∈ Finset.Icc 1 K, (ν : ℂ)⁻¹ * (stdExp (f (N : ℝ)) - stdExp (f (M : ℝ))) / c2pi := by
    rw [← Finset.sum_nbij' (s := Finset.Icc 1 K) (t := Finset.Icc (-(K : ℤ)) (-1))
      (fun ν : ℕ ↦ -(ν : ℤ)) (fun m : ℤ ↦ (-m).toNat)
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h ⊢; omega) (fun _ _ ↦ by simp)
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h; omega) (fun _ _ ↦ rfl),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_; have hν1 := (Finset.mem_Icc.mp hν).1
    have hsu : ContinuousOn (fun x ↦ g x - (ν : ℝ) * x) (Set.Icc (M : ℝ) (N : ℝ)) :=
      hg_cont.sub ((continuousOn_const (c := (ν : ℝ))).mul continuousOn_id)
    have hig : IntervalIntegrable (fun x ↦ (g' x : ℂ) * stdExp (g x - (ν : ℝ) * x))
        MeasureTheory.volume (M : ℝ) (N : ℝ) := (Set.uIcc_of_le hMN_R ▸
      ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
        (continuous_stdExp.comp_continuousOn hsu))).intervalIntegrable
    have hie : IntervalIntegrable (fun x ↦ stdExp (g x - (ν : ℝ) * x))
        MeasureTheory.volume (M : ℝ) (N : ℝ) :=
      (Set.uIcc_of_le hMN_R ▸ (continuous_stdExp.comp_continuousOn hsu)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hMN_R
      ((continuous_stdExp.comp_continuousOn hsu).div_const c2pi) (fun x hx ↦
        (((hasDerivAt_stdExp _).scomp x ((hg_deriv x hx).fun_sub
          (((hasDerivAt_id' x).const_mul (ν : ℝ)).congr_deriv (by ring)))).div_const
          _).congr_deriv (by rw [Complex.real_smul]; dsimp [c2pi]; push_cast
                             field_simp [Real.pi_ne_zero, Complex.I_ne_zero]))
      (hig.sub (hie.const_mul (ν : ℂ)))
    rw [intervalIntegral.integral_sub hig (hie.const_mul _), intervalIntegral.integral_const_mul,
      Function.comp_apply, Function.comp_apply,
      show stdExp (g (M : ℝ) - (ν : ℝ) * (M : ℝ)) = stdExp (f (M : ℝ)) by
        simpa using hstd_pt (ν : ℤ) M,
      show stdExp (g (N : ℝ) - (ν : ℝ) * (N : ℝ)) = stdExp (f (N : ℝ)) by
        simpa using hstd_pt (ν : ℤ) N, ← sub_div] at hftc
    dsimp [term]; rw [show -((-(ν : ℤ) : ℤ) : ℂ)⁻¹ = (ν : ℂ)⁻¹ by push_cast; simp,
      show ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + ((-(ν : ℤ) : ℤ) : ℝ) * x) =
        ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x - (ν : ℝ) * x) from
        intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring_nf,
      sub_eq_iff_eq_add.mp hftc, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul, mul_div_assoc']; ring
  have hsum_int_eq : (∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) +
        ∑ ν ∈ Finset.Icc 1 K, ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x - (ν : ℝ) * x) =
      ∑ ν ∈ Finset.Icc k (k + (K : ℤ)), ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x) := by
    rw [show Finset.Icc k (k + (K : ℤ)) = insert k (Finset.Icc (k + 1) (k + (K : ℤ))) by
        ext; simp; omega, Finset.sum_insert (by simp)]
    exact congrArg₂ (· + ·) rfl (Finset.sum_nbij' (fun ν : ℕ ↦ k + (ν : ℤ))
      (fun μ : ℤ ↦ (μ - k).toNat) (fun _ h ↦ by simp only [Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h ⊢; omega) (fun _ _ ↦ by simp)
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h; omega)
      fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by congr 1; dsimp [g]; push_cast; ring)
  let a_seq : ℕ → ℝ := fun j ↦ if j = 0 then 0 else 1 / (j : ℝ) - 1 / ((j + K : ℕ) : ℝ)
  let b : ℤ → ℝ := fun m ↦ if 1 ≤ m then (1 / Real.pi) * a_seq m.toNat
    else if m ≤ -(K : ℤ) - 1 then (1 / Real.pi) * a_seq ((-m).toNat - K) else 0
  have hterm_le (m : ℤ) : ‖tail m‖ ≤ b m := by
    dsimp [tail, b]; by_cases hm_mid : -(K : ℤ) ≤ m ∧ m ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mid h, norm_zero]; split_ifs <;> first | rfl | omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_mid]
    rcases lt_or_gt_of_ne (by omega : m ≠ 0) with hm_neg | hm_pos
    · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega)]
      set ν : ℕ := (-m).toNat; set j : ℕ := ν - K; have hν_gt : K < ν := by zify; omega
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hνj : (ν : ℝ) = j + K := by exact_mod_cast (show ν = j + K by omega)
      have hden : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < (ν : ℝ) + (-1 : ℝ) * g' x := fun x hx ↦ by
        linarith [hg'_lt_K x hx, (Nat.cast_lt (α := ℝ).mpr hν_gt)]
      refine (norm_eulerMaclaurin_tail_term_le hMN_R hg_cont hg_deriv hg'_cont hg'_ord hg'_nn
        (m := m) (a_val := (K : ℝ) / (j : ℝ)) (Or.inr rfl) (Nat.cast_pos.mpr (by omega))
        (by rw [show m = -(ν : ℤ) by omega]; push_cast; ring) hden fun x hx ↦ by
          rw [div_le_div_iff₀ (hden x hx) hj_pos]
          nlinarith [hg'_nn x hx, hg'_lt_K x hx, (by positivity : (0 : ℝ) ≤ K), hνj]).trans_eq ?_
      dsimp [a_seq]; rw [ite_eq_right_iff.mpr (by omega), show j + K = ν by omega, hνj]
      field_simp [Real.pi_ne_zero, hj_pos.ne', (by positivity : (j : ℝ) + K ≠ 0)]; ring
    · rw [ite_eq_left_iff.mpr (fun _ ↦ by omega)]
      set ν : ℕ := m.toNat; have hν1 : 1 ≤ ν := by zify; omega
      have hνK_pos : (0 : ℝ) < ((ν + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 < (ν : ℝ) + (1 : ℝ) * g' x := fun x hx ↦ by
        linarith [hg'_nn x hx, (Nat.cast_pos.mpr hν1 : (0 : ℝ) < ν)]
      refine (norm_eulerMaclaurin_tail_term_le hMN_R hg_cont hg_deriv hg'_cont hg'_ord hg'_nn
        (m := m) (a_val := (K : ℝ) / ((ν + K : ℕ) : ℝ)) (Or.inl rfl) (Nat.cast_pos.mpr hν1)
        (by rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m)]; push_cast; ring) hden fun x hx ↦ by
          rw [div_le_div_iff₀ (hden x hx) hνK_pos]; push_cast
          nlinarith [hg'_nn x hx, hg'_lt_K x hx, (by positivity : (0 : ℝ) ≤ ν)]).trans_eq ?_
      dsimp [a_seq]; rw [ite_eq_right_iff.mpr (by omega)]
      field_simp [Real.pi_ne_zero, hνK_pos.ne', (Nat.cast_pos.mpr hν1 : (0 : ℝ) < ν).ne']
      push_cast; ring
  have ha_hasSum := (hasSum_inv_sub_add_harmonic K).mul_left (1 / Real.pi)
  have hb_nat : HasSum (fun j : ℕ ↦ b (j : ℤ)) ((1 / Real.pi) * (harmonic K : ℝ)) :=
    ha_hasSum.congr_fun fun j ↦ by dsimp [b, a_seq]; by_cases hj0 : j = 0 <;> simp [hj0]
  have hb_neg : HasSum (fun j : ℕ ↦ b (-(j : ℤ))) ((1 / Real.pi) * (harmonic K : ℝ)) := by
    rw [← hasSum_nat_add_iff' K, Finset.sum_eq_zero (fun x hx ↦ by
      have := Finset.mem_range.mp hx; dsimp [b]; split_ifs <;> first | rfl | omega), sub_zero]
    refine ha_hasSum.congr_fun fun j ↦ ?_; dsimp [b, a_seq]
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    · simp only [← Int.natCast_add, neg_neg, Int.toNat_natCast, add_tsub_cancel_right]
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega),
        ite_eq_right_iff.mpr (by omega)]
  have hb_int := summable_int_iff_summable_nat_and_neg.mpr ⟨hb_nat.summable, hb_neg.summable⟩
  have htail_le_tsum : ‖∑' m : ℤ, tail m‖ ≤ (2 / Real.pi) * (harmonic K : ℝ) := by
    have hb0 : b 0 = 0 := by simp [b]
    have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hb_int
    refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hterm_le hb_int).trans_eq ?_)
    rw [tsum_int_eq_zero_add_tsum_pnat hb_int, hb0, zero_add,
      tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ ↦ b (n : ℤ)) (by simpa using hb0),
      tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ ↦ b (-(n : ℤ))) (by simpa using hb0),
      hb_nat.tsum_eq, hb_neg.tsum_eq]; ring
  have hstd0 (z : ℤ) : stdExp (g (z : ℝ)) = stdExp (f (z : ℝ)) := by simpa using hstd_pt 0 z
  have hdiff_eq : (∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ Finset.Icc k (k + (K : ℤ)), ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x) =
      (∑' m : ℤ, tail m) + (stdExp (f (N : ℝ)) - stdExp (f (M : ℝ))) / 2 +
        ((harmonic K : ℝ) : ℂ) * (stdExp (f (N : ℝ)) - stdExp (f (M : ℝ))) / c2pi := by
    have hts := htail_hasSum.tsum_eq
    have hIcc : ∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ)) =
        stdExp (f (M : ℝ)) + ∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ)) := by
      rw [show Finset.Icc M N = insert M (Finset.Ioc M N) by ext; simp; omega,
        Finset.sum_insert (by simp), hstd0 M]
      exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ hstd0 n)
    have hharm_C : ∑ ν ∈ Finset.Icc 1 K, (ν : ℂ)⁻¹ = ((harmonic K : ℝ) : ℂ) := by
      have hq' := congrArg (Rat.cast : ℚ → ℂ) (harmonic_eq_sum_Icc (n := K))
      push_cast at hq'; exact hq'.symm
    rw [hIcc, hstd0 M, hstd0 N, hsum_neg_split, ← Finset.sum_div, ← Finset.sum_mul, hharm_C] at hts
    rw [hts, ← hsum_int_eq]; ring
  have hdiff2 : ‖stdExp (f (N : ℝ)) - stdExp (f (M : ℝ))‖ ≤ 2 := by
    linarith [norm_sub_le (stdExp (f (N : ℝ))) (stdExp (f (M : ℝ))),
      norm_stdExp (f (N : ℝ)), norm_stdExp (f (M : ℝ))]
  have hharm_nn : (0 : ℝ) ≤ (harmonic K : ℝ) := Rat.cast_nonneg.mpr
    (harmonic_eq_sum_Icc (n := K) ▸ Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hbd_harm : ‖((harmonic K : ℝ) : ℂ) * (stdExp (f (N : ℝ)) - stdExp (f (M : ℝ))) / c2pi‖ ≤
      (harmonic K : ℝ) / Real.pi := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hharm_nn,
      show ‖c2pi‖ = 2 * Real.pi by simp [c2pi, abs_of_pos Real.pi_pos]]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff2 hharm_nn)
      (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])
  rw [hdiff_eq]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by
    linarith [show ‖(stdExp (f (N : ℝ)) - stdExp (f (M : ℝ))) / 2‖ ≤ 1 by
        rw [norm_div, Complex.norm_ofNat]; linarith,
      mul_le_mul ((div_le_one Real.pi_pos).mpr Real.pi_gt_three.le) (harmonic_le_one_add_log K)
        (by positivity) (by positivity),
      Real.log_le_log (by positivity : (0 : ℝ) < K) hK_le,
      show (2 / Real.pi) * (harmonic K : ℝ) + (harmonic K : ℝ) / Real.pi =
        (3 / Real.pi) * (harmonic K : ℝ) by ring])

/-- **Truncated Poisson summation for monotone derivatives**: if $M \le N$ are integers and
$f \in C([M, N]) \cap C^1(M, N)$ has continuous monotone derivative $f'$ on $[M, N]$, then
$$\left|\sum_{M < n \le N} e(f(n)) -
  \sum_{\nu = \lfloor f'(M) \rfloor}^{\lfloor f'(N) \rfloor + 1}
  \int_M^N e(f(x) - \nu x)\, dx\right| \le 2 + \log\bigl(f'(N) - f'(M) + 2\bigr).$$ -/
theorem norm_sum_Ioc_stdExp_sub_sum_integral_le_of_monotoneOn {M N : ℤ} {f f' : ℝ → ℝ}
    (hMN : M ≤ N) (hf_cont : ContinuousOn f (Set.Icc (M : ℝ) (N : ℝ)))
    (hf_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc (M : ℝ) (N : ℝ)))
    (hf'_mono : MonotoneOn f' (Set.Icc (M : ℝ) (N : ℝ))) :
    ‖(∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ Finset.Icc ⌊f' (M : ℝ)⌋ (⌊f' (N : ℝ)⌋ + 1),
          ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)‖ ≤
      2 + Real.log (f' (N : ℝ) - f' (M : ℝ) + 2) := by
  have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN; let k : ℤ := ⌊f' (M : ℝ)⌋
  have hg'_nn : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ f' x - (k : ℝ) := fun x hx ↦
    sub_nonneg.mpr ((Int.floor_le _).trans (hf'_mono ⟨le_rfl, hMN_R⟩ hx hx.1))
  set K : ℕ := ⌊f' (N : ℝ) - (k : ℝ)⌋₊ + 1
  have hdiff_nn : 0 ≤ f' (N : ℝ) - f' (M : ℝ) :=
    sub_nonneg.mpr (hf'_mono ⟨le_rfl, hMN_R⟩ ⟨hMN_R, le_rfl⟩ hMN_R)
  have hres := norm_sum_Ioc_stdExp_sub_sum_integral_le_aux hMN hf_cont hf_deriv hf'_cont
    (by omega : 1 ≤ K) hg'_nn (fun x hx ↦ (sub_le_sub_right (hf'_mono hx ⟨hMN_R, le_rfl⟩ hx.2) _)
      |>.trans_lt (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _))
    (by have := Nat.floor_le (hg'_nn (N : ℝ) ⟨hMN_R, le_rfl⟩); have :=
      Int.sub_one_lt_floor (f' (M : ℝ))
        rw [abs_of_nonneg hdiff_nn]; dsimp [K]; push_cast; linarith) (Or.inl hf'_mono)
  have hfl := Int.natCast_floor_eq_floor (hg'_nn (N : ℝ) ⟨hMN_R, le_rfl⟩)
  have hsub := Int.floor_sub_intCast (f' (N : ℝ)) k
  rw [show k + (K : ℤ) = ⌊f' (N : ℝ)⌋ + 1 by dsimp [K] at hfl ⊢; omega,
    abs_of_nonneg hdiff_nn] at hres; exact hres

/-- **Truncated Poisson summation for antitone derivatives**: if $M \le N$ are integers and
$f \in C([M, N]) \cap C^1(M, N)$ has continuous antitone derivative $f'$ on $[M, N]$, then
$$\left|\sum_{M < n \le N} e(f(n)) -
  \sum_{\nu = \lfloor f'(N) \rfloor}^{\lfloor f'(M) \rfloor + 1}
  \int_M^N e(f(x) - \nu x)\, dx\right| \le 2 + \log\bigl(f'(M) - f'(N) + 2\bigr).$$ -/
theorem norm_sum_Ioc_stdExp_sub_sum_integral_le_of_antitoneOn {M N : ℤ} {f f' : ℝ → ℝ}
    (hMN : M ≤ N) (hf_cont : ContinuousOn f (Set.Icc (M : ℝ) (N : ℝ)))
    (hf_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc (M : ℝ) (N : ℝ)))
    (hf'_anti : AntitoneOn f' (Set.Icc (M : ℝ) (N : ℝ))) :
    ‖(∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ Finset.Icc ⌊f' (N : ℝ)⌋ (⌊f' (M : ℝ)⌋ + 1),
          ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)‖ ≤
      2 + Real.log (f' (M : ℝ) - f' (N : ℝ) + 2) := by
  have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN; let k : ℤ := ⌊f' (N : ℝ)⌋
  have hg'_nn : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ f' x - (k : ℝ) := fun x hx ↦
    sub_nonneg.mpr ((Int.floor_le _).trans (hf'_anti hx ⟨hMN_R, le_rfl⟩ hx.2))
  set K : ℕ := ⌊f' (M : ℝ) - (k : ℝ)⌋₊ + 1
  have habs : |f' (N : ℝ) - f' (M : ℝ)| = f' (M : ℝ) - f' (N : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hf'_anti ⟨le_rfl, hMN_R⟩ ⟨hMN_R, le_rfl⟩ hMN_R))]; ring
  have hres := norm_sum_Ioc_stdExp_sub_sum_integral_le_aux hMN hf_cont hf_deriv hf'_cont
    (by omega : 1 ≤ K) hg'_nn (fun x hx ↦ (sub_le_sub_right (hf'_anti ⟨le_rfl, hMN_R⟩ hx hx.1) _)
      |>.trans_lt (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _))
    (by have := Nat.floor_le (hg'_nn (M : ℝ) ⟨le_rfl, hMN_R⟩); have :=
      Int.sub_one_lt_floor (f' (N : ℝ))
        rw [habs]; dsimp [K]; push_cast; linarith) (Or.inr hf'_anti)
  have hfl := Int.natCast_floor_eq_floor (hg'_nn (M : ℝ) ⟨le_rfl, hMN_R⟩)
  have hsub := Int.floor_sub_intCast (f' (M : ℝ)) k
  rw [show k + (K : ℤ) = ⌊f' (M : ℝ)⌋ + 1 by dsimp [K] at hfl ⊢; omega, habs] at hres; exact hres

private lemma const_sign_of_continuousOn_Ioo' {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨ (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have := (hbd x hx).1; rw [hz, abs_zero] at this; linarith
  let x₀ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hsame : ∀ x ∈ Set.Ioo a b, 0 < f x * f x₀ := fun x hx ↦ by
    by_contra! hle; have hsub := Set.ordConnected_Ioo.uIcc_subset hx hx₀
    have hneg := mul_neg_iff.mp (lt_of_le_of_ne hle (mul_ne_zero (hne x hx) (hne x₀ hx₀)))
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hf.mono hsub) (hneg.elim
      (fun h ↦ Set.mem_uIcc.mpr (Or.inr ⟨h.2.le, h.1.le⟩))
      fun h ↦ Set.mem_uIcc.mpr (Or.inl ⟨h.1.le, h.2.le⟩))
    exact hne z (hsub hz) hz0
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with _ | _
  · exact Or.inr fun x hx ↦ by
      have := hbd x hx
      rw [abs_of_neg ((mul_pos_iff.mp (hsame x hx)).resolve_left fun h ↦ by linarith [h.2]).1]
        at this
      exact ⟨by linarith, by linarith⟩
  · exact Or.inl fun x hx ↦ by
      have := hbd x hx
      rwa [abs_of_pos ((mul_pos_iff.mp (hsame x hx)).resolve_right fun h ↦ by linarith [h.2]).1]
        at this

private lemma sum_Icc_min_inv_le {k₁ k₂ : ℤ} {d : ℤ → ℝ} {lam α c : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hc : 0 ≤ c) (hcard : ((k₂ - k₁ + 1 : ℤ) : ℝ) ≤ c + 2)
    (hd_pos : ∀ ν ∈ Finset.Icc k₁ k₂, 0 < d ν)
    (hstep : (∀ ν ∈ Finset.Icc k₁ k₂, ((ν - k₁ : ℤ) : ℝ) < α * lam * d ν) ∨
      (∀ ν ∈ Finset.Icc k₁ k₂, ((k₂ - ν : ℤ) : ℝ) < α * lam * d ν)) :
    ∑ ν ∈ Finset.Icc k₁ k₂, min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d ν)) ≤
      2 * lam ^ (-(1 / 2 : ℝ)) + α * (2 + Real.log (c + 2)) := by
  have hlog_pos : 0 ≤ 2 + Real.log (c + 2) := add_nonneg zero_le_two (Real.log_nonneg (by linarith))
  rcases lt_or_ge k₂ k₁ with hlt | _
  · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.sum_empty]; positivity
  set K : ℕ := (k₂ - k₁).toNat + 1; have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ c + 2 := by
    have : (K : ℝ) = ((k₂ - k₁ + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (K : ℤ) = _)
    linarith
  have hsum_inv : ∑ r ∈ Finset.Ico 1 K, (r : ℝ)⁻¹ ≤ 2 + Real.log (c + 2) := by
    have hlog_K := Real.log_le_log (by positivity : (0 : ℝ) < K) hK_le
    rcases eq_or_lt_of_le hK1 with h1 | _; · rw [← h1]; simp; linarith
    rw [show Finset.Ico 1 K = Finset.Icc 1 (K - 1) by ext; simp; omega,
      show ∑ r ∈ Finset.Icc 1 (K - 1), (r : ℝ)⁻¹ = (harmonic (K - 1) : ℝ) by
        rw [harmonic_eq_sum_Icc]; simp]
    linarith [harmonic_le_one_add_log (K - 1), Real.log_le_log
      (by exact_mod_cast (show 0 < K - 1 by omega) : (0 : ℝ) < (K - 1 : ℕ))
      (by exact_mod_cast Nat.sub_le K 1 : ((K - 1 : ℕ) : ℝ) ≤ K)]
  have h_inl (d' : ℤ → ℝ) (hd' : ∀ ν ∈ Finset.Icc k₁ k₂, 0 < d' ν)
      (hinc : ∀ ν ∈ Finset.Icc k₁ k₂, ((ν - k₁ : ℤ) : ℝ) < α * lam * d' ν) :
      ∑ ν ∈ Finset.Icc k₁ k₂, min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d' ν)) ≤
        2 * lam ^ (-(1 / 2 : ℝ)) + α * (2 + Real.log (c + 2)) := by
    rw [← Finset.sum_nbij' (s := Finset.range K) (t := Finset.Icc k₁ k₂)
      (fun j : ℕ ↦ k₁ + j) (fun ν : ℤ ↦ (ν - k₁).toNat)
      (fun _ h ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at h ⊢; omega)
      (fun _ h ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at h ⊢; omega) (fun _ _ ↦ by omega)
      (fun _ h ↦ by simp only [Finset.mem_Icc] at h; omega) (fun _ _ ↦ rfl),
      show Finset.range K = insert 0 (Finset.Ico 1 K) by ext; simp; omega,
      Finset.sum_insert (by simp)]
    have h0 := min_le_left (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d' (k₁ + (0 : ℕ))))
    have htail : ∑ j ∈ Finset.Ico 1 K, min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * d' (k₁ + j))) ≤
        α * (2 + Real.log (c + 2)) := (Finset.sum_le_sum (g := fun j : ℕ ↦ α * (j : ℝ)⁻¹)
      fun j hj ↦ (min_le_right _ _).trans <| by
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1
        have hmem : k₁ + (j : ℤ) ∈ Finset.Icc k₁ k₂ := by
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega
        have hdj := hd' _ hmem; have hstep_j := hinc _ hmem
        simp only [add_sub_cancel_left, Int.cast_natCast] at hstep_j
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hj_pos]
        linarith [mul_assoc α lam (d' (k₁ + ↑j))]).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_inv hα.le)
    linarith
  rcases hstep with hinc | hdec; · exact h_inl d hd_pos hinc
  rw [← Finset.sum_nbij' (s := Finset.Icc k₁ k₂) (t := Finset.Icc k₁ k₂)
    (fun ν ↦ k₁ + k₂ - ν) (fun ν ↦ k₁ + k₂ - ν)
    (fun _ h ↦ by simp only [Finset.mem_Icc] at h ⊢; omega)
    (fun _ h ↦ by simp only [Finset.mem_Icc] at h ⊢; omega)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)]
  exact h_inl (fun ν ↦ d (k₁ + k₂ - ν))
    (fun _ h ↦ hd_pos _ (by simp only [Finset.mem_Icc] at h ⊢; omega)) fun ν h ↦ by
      simpa only [show k₂ - (k₁ + k₂ - ν) = ν - k₁ by ring] using
        hdec (k₁ + k₂ - ν) (by simp only [Finset.mem_Icc] at h ⊢; omega)

private lemma norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le_pos
    {M N : ℤ} {f f' f'' f''' f'''' : ℝ → ℝ} {lam α M₃ M₄ : ℝ}
    (hMN_lt : M < N) (hlam : 0 < lam) (hα : 1 ≤ α) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hf_cont : ContinuousOn f (Set.Icc (M : ℝ) (N : ℝ)))
    (hf_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc (M : ℝ) (N : ℝ)))
    (hf'_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f' (f'' x) x)
    (hf''_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f'' (f''' x) x)
    (hf'''_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f''' (f'''' x) x)
    (hf''''_cont : ContinuousOn f'''' (Set.Ioo (M : ℝ) (N : ℝ)))
    (hbd2 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), lam ≤ f'' x ∧ f'' x ≤ α * lam)
    (hbd3 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), |f''' x| ≤ M₃)
    (hbd4 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), |f'''' x| ≤ M₄) :
    let S_crit := Finset.Icc (⌊f' (M : ℝ)⌋ + 1) (⌈f' (N : ℝ)⌉ - 1)
    let xCrit : ℤ → ℝ := fun ν ↦ Function.invFunOn f' (Set.Ioo (M : ℝ) (N : ℝ)) (ν : ℝ)
    ‖(∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + (1 / 8 : ℝ))‖ ≤
      16 * lam ^ (-(1 / 2 : ℝ)) +
        (2 * α + 1) * (2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2)) +
        (α * lam * ((N : ℝ) - (M : ℝ)) + 1) *
          (M₃ / lam ^ 2 + ((N : ℝ) - (M : ℝ)) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) := by
  intro S_crit xCrit
  have hMN := hMN_lt.le; have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN
  have hlen_nn : 0 ≤ (N : ℝ) - (M : ℝ) := sub_nonneg.mpr hMN_R
  have hmvt_le {u v : ℝ} (hMu : (M : ℝ) ≤ u) (huv : u ≤ v) (hvN : v ≤ (N : ℝ)) :
      f' v - f' u ≤ α * lam * (v - u) := by
    rcases eq_or_lt_of_le huv with rfl | hlt; · simp
    obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope f' hlt (hf'_cont.mono
      (Set.Icc_subset_Icc hMu hvN)) fun x hx ↦ (hf'_deriv x
        (Set.Ioo_subset_Ioo hMu hvN hx)).differentiableAt.differentiableWithinAt
    rw [(hf'_deriv ξ (Set.Ioo_subset_Ioo hMu hvN hξ)).deriv] at hs
    exact (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hs.symm ▸
      mul_le_mul_of_nonneg_right (hbd2 ξ (Set.Ioo_subset_Ioo hMu hvN hξ)).2 (by linarith)
  have hf'_mono : StrictMonoOn f' (Set.Icc (M : ℝ) (N : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf'_cont fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hf'_deriv x hx).deriv]; linarith [(hbd2 x hx).1]
  have hba_le := hmvt_le le_rfl hMN_R le_rfl
  let S_all := Finset.Icc ⌊f' (M : ℝ)⌋ (⌊f' (N : ℝ)⌋ + 1)
  have hdiff_nn : 0 ≤ f' (N : ℝ) - f' (M : ℝ) :=
    sub_nonneg.mpr (hf'_mono.monotoneOn ⟨le_rfl, hMN_R⟩ ⟨hMN_R, le_rfl⟩ hMN_R)
  have hpoisson : ‖(∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
      ∑ ν ∈ S_all, ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)‖ ≤
      2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2) :=
    (norm_sum_Ioc_stdExp_sub_sum_integral_le_of_monotoneOn hMN hf_cont hf_deriv hf'_cont
      hf'_mono.monotoneOn).trans (add_le_add_right (Real.log_le_log (by linarith) (by linarith)) 2)
  have hS_sub : S_crit ⊆ S_all := fun ν hν ↦ by
    simp only [S_crit, S_all, Finset.mem_Icc] at hν ⊢
    have := Int.ceil_le_floor_add_one (f' (N : ℝ)); omega
  have hbd_sdiff : ‖∑ ν ∈ S_all \ S_crit, ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)‖ ≤
      12 * lam ^ (-(1 / 2 : ℝ)) := by
    have hsub : S_all \ S_crit ⊆ {⌊f' (M : ℝ)⌋, ⌊f' (N : ℝ)⌋, ⌊f' (N : ℝ)⌋ + 1} := fun ν hν ↦ by
      simp only [Finset.mem_sdiff, S_all, S_crit, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton] at hν ⊢; have := Int.floor_le_ceil (f' (N : ℝ)); omega
    have hcard : ((S_all \ S_crit).card : ℝ) ≤ 3 := by
      have c1 := Finset.card_insert_le ⌊f' (N : ℝ)⌋ {⌊f' (N : ℝ)⌋ + 1}
      have c2 := Finset.card_insert_le ⌊f' (M : ℝ)⌋ {⌊f' (N : ℝ)⌋, ⌊f' (N : ℝ)⌋ + 1}
      simp only [Finset.card_singleton] at c1 c2
      exact_mod_cast (Finset.card_le_card hsub).trans (by omega)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := S_all \ S_crit)
      (g := fun _ ↦ 4 * lam ^ (-(1 / 2 : ℝ))) fun ν _ ↦
        norm_intervalIntegral_stdExp_le_of_second_deriv (f := fun x ↦ f x - (ν : ℝ) * x)
          (f' := fun x ↦ f' x - (ν : ℝ)) (f'' := f'') hMN_R hlam
          (hf_cont.sub (continuousOn_const.mul continuousOn_id))
          (fun x hx ↦ (hf_deriv x hx).sub (((hasDerivAt_id x).const_mul _).congr_deriv (by ring)))
          (hf'_cont.sub continuousOn_const) (fun x hx ↦ (hf'_deriv x hx).sub_const _)
          fun x hx ↦ by have := (hbd2 x hx).1; rw [abs_of_nonneg (by linarith)]; exact this).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)))
  have hxCrit_prop : ∀ ν ∈ S_crit,
      xCrit ν ∈ Set.Ioo (M : ℝ) (N : ℝ) ∧ f' (xCrit ν) = (ν : ℝ) := fun ν hν ↦ by
    rw [Finset.mem_Icc] at hν
    obtain ⟨x, hx, hx_eq⟩ := intermediate_value_Ioo hMN_R hf'_cont
      ⟨(Int.lt_floor_add_one _).trans_le (by exact_mod_cast hν.1),
        (by exact_mod_cast hν.2 : (ν : ℝ) ≤ ⌈f' (N : ℝ)⌉ - 1).trans_lt
          (by linarith [Int.ceil_lt_add_one (f' (N : ℝ))])⟩
    exact ⟨Function.invFunOn_mem ⟨x, hx, hx_eq⟩,
      by dsimp [xCrit]; rw [← hx_eq]; exact Function.invFunOn_apply_eq hx⟩
  have hsp_each : ∀ ν ∈ S_crit,
      ‖(∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)) -
          ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + (1 / 8 : ℝ))‖ ≤
        min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (xCrit ν - (M : ℝ)))) +
          min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * ((N : ℝ) - xCrit ν))) +
          (M₃ / lam ^ 2 + ((N : ℝ) - (M : ℝ)) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) := by
    intro ν hν; obtain ⟨hx_mem, hfx⟩ := hxCrit_prop ν hν
    have hf''_pos : 0 ≤ f'' (xCrit ν) := by linarith [(hbd2 _ hx_mem).1]
    rw [show ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + (1 / 8 : ℝ)) =
        stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν +
          if 0 ≤ f'' (xCrit ν) then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) /
          (Real.sqrt |f'' (xCrit ν)| : ℂ) by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hf''_pos h, Real.rpow_neg (abs_nonneg _),
        ← Real.sqrt_eq_rpow, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv]]
    exact (norm_intervalIntegral_stdExp_stationaryPhase_sub_le (f := fun x ↦ f x - (ν : ℝ) * x)
      (f' := fun x ↦ f' x - (ν : ℝ)) (f'' := f'') (f''' := f''') (f'''' := f'''') hx_mem hlam
      hM₃ hM₄ (hf_cont.sub (continuousOn_const.mul continuousOn_id))
      (fun x hx ↦ (hf_deriv x hx).sub (((hasDerivAt_id x).const_mul _).congr_deriv (by ring)))
      (fun x hx ↦ (hf'_deriv x hx).sub_const _) hf''_deriv hf'''_deriv hf''''_cont (by simp [hfx])
      (fun x hx ↦ by have := (hbd2 x hx).1; rw [abs_of_nonneg (by linarith)]; exact this)
      hbd3 hbd4).trans_eq (by ring)
  have hk_card : ((⌈f' (N : ℝ)⌉ - 1 - (⌊f' (M : ℝ)⌋ + 1) + 1 : ℤ) : ℝ) ≤
      α * lam * ((N : ℝ) - (M : ℝ)) + 2 := by
    have := Int.lt_floor_add_one (f' (M : ℝ)); have := Int.ceil_lt_add_one (f' (N : ℝ))
    push_cast; linarith
  have hS_card : (S_crit.card : ℝ) ≤ α * lam * ((N : ℝ) - (M : ℝ)) + 1 := by
    by_cases hne : ⌈f' (N : ℝ)⌉ - 1 < ⌊f' (M : ℝ)⌋ + 1
    · dsimp [S_crit]; rw [Finset.Icc_eq_empty (not_le.mpr hne), Finset.card_empty]
      simp only [Nat.cast_zero]; positivity
    push Not at hne
    have h1 : (S_crit.card : ℝ) = ((⌈f' (N : ℝ)⌉ - 1 - (⌊f' (M : ℝ)⌋ + 1) + 1 : ℤ) : ℝ) := by
      exact_mod_cast (show (S_crit.card : ℤ) = ⌈f' (N : ℝ)⌉ - 1 - (⌊f' (M : ℝ)⌋ + 1) + 1 by
        dsimp [S_crit]; rw [Int.card_Icc]; omega)
    have := Int.lt_floor_add_one (f' (M : ℝ)); have := Int.ceil_lt_add_one (f' (N : ℝ))
    rw [h1]; push_cast; linarith
  have htailL : ∑ ν ∈ S_crit, min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * (xCrit ν - (M : ℝ)))) ≤
      2 * lam ^ (-(1 / 2 : ℝ)) + α * (2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2)) :=
    sum_Icc_min_inv_le hlam (by linarith) (by positivity) hk_card
      (fun ν hν ↦ sub_pos.mpr (hxCrit_prop ν hν).1.1) (Or.inl fun ν hν ↦ by
        obtain ⟨hx, hfx⟩ := hxCrit_prop ν hν; have := hmvt_le le_rfl hx.1.le hx.2.le
        have : ((ν - (⌊f' (M : ℝ)⌋ + 1) : ℤ) : ℝ) < (ν : ℝ) - f' (M : ℝ) := by
          push_cast; linarith [Int.lt_floor_add_one (f' (M : ℝ))]
        linarith [hfx])
  have htailR : ∑ ν ∈ S_crit, min (2 * lam ^ (-(1 / 2 : ℝ))) (1 / (lam * ((N : ℝ) - xCrit ν))) ≤
      2 * lam ^ (-(1 / 2 : ℝ)) + α * (2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2)) :=
    sum_Icc_min_inv_le hlam (by linarith) (by positivity) hk_card
      (fun ν hν ↦ sub_pos.mpr (hxCrit_prop ν hν).1.2) (Or.inr fun ν hν ↦ by
        obtain ⟨hx, hfx⟩ := hxCrit_prop ν hν; have := hmvt_le hx.1.le hx.2.le le_rfl
        have : ((⌈f' (N : ℝ)⌉ - 1 - ν : ℤ) : ℝ) < f' (N : ℝ) - (ν : ℝ) := by
          push_cast; linarith [Int.ceil_lt_add_one (f' (N : ℝ))]
        linarith [hfx])
  have hsp_sum : ‖(∑ ν ∈ S_crit, ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)) -
      ∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + (1 / 8 : ℝ))‖ ≤
      4 * lam ^ (-(1 / 2 : ℝ)) + 2 * α * (2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2)) +
        (α * lam * ((N : ℝ) - (M : ℝ)) + 1) *
          (M₃ / lam ^ 2 + ((N : ℝ) - (M : ℝ)) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hsp_each).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hS_card (by positivity :
      0 ≤ M₃ / lam ^ 2 + ((N : ℝ) - (M : ℝ)) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3))]
  rw [show (∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
      ∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + (1 / 8 : ℝ)) =
      ((∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ S_all, ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)) +
      ((∑ ν ∈ S_crit, ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x)) -
        ∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + (1 / 8 : ℝ))) +
      ∑ ν ∈ S_all \ S_crit, ∫ x in (M : ℝ)..(N : ℝ), stdExp (f x - (ν : ℝ) * x) by
    rw [← Finset.sum_sdiff hS_sub]; ring]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- **Van der Corput $B$-process stationary-phase conversion**: for a $C^4$ phase $f$ on $[M, N]$
($M \le N \in \mathbb{Z}$) with $\lambda \le |f''(x)| \le \alpha \lambda$, $|f'''(x)| \le M_3$,
and $|f^{(4)}(x)| \le M_4$ on $(M, N)$, writing $[a, b]$ for the image range of $f'$ on $[M, N]$
and $x_\nu \in (M, N)$ for the unique stationary point with $f'(x_\nu) = \nu$,
$$\left|\sum_{M < n \le N} e(f(n)) - \sum_{a < \nu < b} |f''(x_\nu)|^{-1/2}
  e\bigl(f(x_\nu) - \nu x_\nu \pm \tfrac{1}{8}\bigr)\right|$$
is bounded explicitly by $16 \lambda^{-1/2} +
(2\alpha + 1)\bigl(2 + \log(\alpha\lambda(N - M) + 2)\bigr) +
(\alpha\lambda(N - M) + 1)\bigl(M_3 \lambda^{-2} +
(N - M)(M_4 \lambda^{-2} + M_3^2 \lambda^{-3})\bigr)$. -/
theorem norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le
    {M N : ℤ} {f f' f'' f''' f'''' : ℝ → ℝ} {lam α M₃ M₄ : ℝ}
    (hMN : M ≤ N) (hlam : 0 < lam) (hα : 1 ≤ α) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (hf_cont : ContinuousOn f (Set.Icc (M : ℝ) (N : ℝ)))
    (hf_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc (M : ℝ) (N : ℝ)))
    (hf'_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f' (f'' x) x)
    (hf''_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f'' (f''' x) x)
    (hf'''_deriv : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), HasDerivAt f''' (f'''' x) x)
    (hf''''_cont : ContinuousOn f'''' (Set.Ioo (M : ℝ) (N : ℝ)))
    (hbd2 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), lam ≤ |f'' x| ∧ |f'' x| ≤ α * lam)
    (hbd3 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), |f''' x| ≤ M₃)
    (hbd4 : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), |f'''' x| ≤ M₄) :
    let a := min (f' (M : ℝ)) (f' (N : ℝ))
    let b := max (f' (M : ℝ)) (f' (N : ℝ))
    let S_crit := Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1)
    let xCrit : ℤ → ℝ := fun ν ↦ Function.invFunOn f' (Set.Ioo (M : ℝ) (N : ℝ)) (ν : ℝ)
    let σ₂ : ℝ := if f' (M : ℝ) ≤ f' (N : ℝ) then (1 / 8 : ℝ) else -(1 / 8 : ℝ)
    ‖(∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + σ₂)‖ ≤
      16 * lam ^ (-(1 / 2 : ℝ)) +
        (2 * α + 1) * (2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2)) +
        (α * lam * ((N : ℝ) - (M : ℝ)) + 1) *
          (M₃ / lam ^ 2 + ((N : ℝ) - (M : ℝ)) * (M₄ / lam ^ 2 + M₃ ^ 2 / lam ^ 3)) := by
  intro a b S_crit xCrit σ₂
  have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN
  have hlen_nn : 0 ≤ (N : ℝ) - (M : ℝ) := sub_nonneg.mpr hMN_R
  have h0 : 0 ≤ α * lam * ((N : ℝ) - (M : ℝ)) := by positivity
  have hlog2_nn : 0 ≤ 2 + Real.log (α * lam * ((N : ℝ) - (M : ℝ)) + 2) :=
    add_nonneg zero_le_two (Real.log_nonneg (by linarith))
  rcases eq_or_lt_of_le hMN with rfl | hMN_lt
  · have hS_emp : S_crit = ∅ := Finset.Icc_eq_empty (not_le.mpr (by
      dsimp [a, b]; rw [min_self, max_self]; have := Int.ceil_le_floor_add_one (f' (M : ℝ)); omega))
    rw [Finset.Ioc_self, Finset.sum_empty, hS_emp, Finset.sum_empty, sub_zero, norm_zero]
    positivity
  have hMN_R_lt : (M : ℝ) < (N : ℝ) := Int.cast_lt.mpr hMN_lt
  rcases const_sign_of_continuousOn_Ioo' hMN_R_lt hlam
      (fun x hx ↦ (hf''_deriv x hx).continuousAt.continuousWithinAt) hbd2 with hpos | hneg
  · have hMN_f : f' (M : ℝ) ≤ f' (N : ℝ) :=
      (strictMonoOn_of_deriv_pos (convex_Icc _ _) hf'_cont fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hf'_deriv x hx).deriv]
        linarith [(hpos x hx).1]).monotoneOn ⟨le_rfl, hMN_R⟩ ⟨hMN_R, le_rfl⟩ hMN_R
    rw [show S_crit = Finset.Icc (⌊f' (M : ℝ)⌋ + 1) (⌈f' (N : ℝ)⌉ - 1) by
        dsimp [S_crit, a, b]; rw [min_eq_left hMN_f, max_eq_right hMN_f],
      show σ₂ = (1 / 8 : ℝ) from ite_eq_left_iff.mpr fun h ↦ absurd hMN_f h]
    exact norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le_pos hMN_lt hlam hα hM₃ hM₄ hf_cont
      hf_deriv hf'_cont hf'_deriv hf''_deriv hf'''_deriv hf''''_cont hpos hbd3 hbd4
  · have hbd_neg := norm_sum_Ioc_stdExp_sub_stationaryPhase_sum_le_pos hMN_lt hlam hα hM₃ hM₄
      hf_cont.neg (fun x hx ↦ (hf_deriv x hx).neg) hf'_cont.neg (fun x hx ↦ (hf'_deriv x hx).neg)
      (fun x hx ↦ (hf''_deriv x hx).neg) (fun x hx ↦ (hf'''_deriv x hx).neg) hf''''_cont.neg
      (fun x hx ↦ ⟨by change lam ≤ -f'' x; linarith [(hneg x hx).2],
        by change -f'' x ≤ α * lam; linarith [(hneg x hx).1]⟩)
      (fun x hx ↦ by simpa using hbd3 x hx) (fun x hx ↦ by simpa using hbd4 x hx)
    have hf'_anti : StrictAntiOn f' (Set.Icc (M : ℝ) (N : ℝ)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hf'_cont fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hf'_deriv x hx).deriv]; linarith [(hneg x hx).2]
    have hNM_f := hf'_anti ⟨le_rfl, hMN_R⟩ ⟨hMN_R, le_rfl⟩ hMN_R_lt
    have ha_eq : a = f' (N : ℝ) := min_eq_right hNM_f.le
    have hb_eq : b = f' (M : ℝ) := max_eq_left hNM_f.le
    have hσ_eq : σ₂ = -(1 / 8 : ℝ) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hNM_f)
    let S_g := Finset.Icc (⌊(-f') (M : ℝ)⌋ + 1) (⌈(-f') (N : ℝ)⌉ - 1)
    let xCrit_g : ℤ → ℝ := fun μ ↦ Function.invFunOn (-f') (Set.Ioo (M : ℝ) (N : ℝ)) (μ : ℝ)
    have hsum1 : ∑ n ∈ Finset.Ioc M N, stdExp ((-f) (n : ℝ)) =
        star (∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) := by
      rw [eq_comm, star_sum]; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp _
    have hsum2 : ∑ μ ∈ S_g, ((|(-f'') (xCrit_g μ)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp ((-f) (xCrit_g μ) - (μ : ℝ) * xCrit_g μ + (1 / 8 : ℝ)) =
        star (∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + σ₂)) := by
      rw [eq_comm, star_sum]
      refine Finset.sum_nbij' (fun ν : ℤ ↦ -ν) (fun μ : ℤ ↦ -μ)
        (fun ν hν ↦ by simp only [S_crit, S_g, Pi.neg_apply, Int.floor_neg, Int.ceil_neg,
          ha_eq, hb_eq, Finset.mem_Icc] at hν ⊢; omega)
        (fun μ hμ ↦ by simp only [S_crit, S_g, Pi.neg_apply, Int.floor_neg, Int.ceil_neg,
          ha_eq, hb_eq, Finset.mem_Icc] at hμ ⊢; omega)
        (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun ν hν ↦ ?_
      rw [Finset.mem_Icc, ha_eq, hb_eq] at hν
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hMN_R hf'_cont
        (show (ν : ℝ) ∈ Set.Ioo (f' (N : ℝ)) (f' (M : ℝ)) from
          ⟨(Int.lt_floor_add_one (f' (N : ℝ))).trans_le (by exact_mod_cast hν.1),
            (by exact_mod_cast hν.2 : (ν : ℝ) ≤ ⌈f' (M : ℝ)⌉ - 1).trans_lt
              (by linarith [Int.ceil_lt_add_one (f' (M : ℝ))])⟩)
      have hxg_eq : xCrit_g (-ν) = xCrit ν := hf'_anti.injOn
        (Set.Ioo_subset_Icc_self (Function.invFunOn_mem ⟨x, hx,
          show (-f') x = ((-ν : ℤ) : ℝ) by simp [hfx]⟩))
        (Set.Ioo_subset_Icc_self (Function.invFunOn_mem ⟨x, hx, hfx⟩)) (by
          have hx1 : (-f') (xCrit_g (-ν)) = ((-ν : ℤ) : ℝ) := by
            dsimp [xCrit_g]; rw [← show (-f') x = ((-ν : ℤ) : ℝ) by simp [hfx]]
            exact Function.invFunOn_apply_eq (f := -f') hx
          have hx2 : f' (xCrit ν) = (ν : ℝ) := by
            dsimp [xCrit]; rw [← hfx]; exact Function.invFunOn_apply_eq hx
          simp only [Pi.neg_apply, Int.cast_neg] at hx1; linarith)
      rw [hxg_eq, Pi.neg_apply, abs_neg, star_mul, star_stdExp, Complex.star_def,
        Complex.conj_ofReal, mul_comm, hσ_eq]; congr 2; simp; ring
    rw [show (∑ n ∈ Finset.Ioc M N, stdExp (f (n : ℝ))) -
        ∑ ν ∈ S_crit, ((|f'' (xCrit ν)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          stdExp (f (xCrit ν) - (ν : ℝ) * xCrit ν + σ₂) =
        star ((∑ n ∈ Finset.Ioc M N, stdExp ((-f) (n : ℝ))) -
          ∑ μ ∈ S_g, ((|(-f'') (xCrit_g μ)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            stdExp ((-f) (xCrit_g μ) - (μ : ℝ) * xCrit_g μ + (1 / 8 : ℝ))) by
        rw [star_sub, hsum1, hsum2, star_star, star_star], norm_star]
    exact hbd_neg

end TruncatedPoisson

end CircleMethod

end
