module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Van der Corput Exponential Sum-to-Integral Approximation and Major-Arc Weyl Sums

This module proves van der Corput's exponential sum-to-integral approximation under standard Lean
axioms via
Titchmarsh's sawtooth $L^2$ Fourier expansion and monotone-multiplier oscillatory integral bounds,
together with its sharp $O(q)$ major-arc approximation for degree-$k$ Weyl sums.

For $C^1$ real phases $g$ on $[A, B]$ with monotone derivative $0 \le g' \le 1/2$, we obtain the
explicit bound $|\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n)) - \int_A^B e(g(x))\, dx|
\le 4$, along with twice-differentiable, negative-slope, and half-open
`Finset.Ioc ⌊A⌋ ⌊B⌋` variants. Decomposing a degree-$k$ Weyl sum $f_k(a/q + \beta; X)$ ($k \ge 2$,
$q \ge 1$) into residue classes modulo $q$ yields the $O(q)$ major-arc approximation error
$|f_k(a/q + \beta; X) - q^{-1} S_k(q, a)\, v_k(\beta; X)| \le 4 q$ throughout
$|\beta| \le (2 k q X^{k - 1})^{-1}$.

## Main declarations

- `CircleMethod.norm_sum_Icc_stdExp_sub_integral_le`,
  `CircleMethod.exists_vanDerCorput_sum_sub_integral_bound`: van der Corput sum-to-integral
  approximation for monotone derivatives in $[0, 1/2]$.
- `CircleMethod.norm_sum_Icc_stdExp_sub_integral_le_of_twice_deriv`,
  `CircleMethod.exists_vanDerCorput_twice_deriv_bound`: twice-differentiable variant.
- `CircleMethod.norm_sum_Icc_stdExp_sub_integral_le_of_antitoneOn`,
  `CircleMethod.exists_vanDerCorput_neg_deriv_bound`: negative-slope variant.
- `CircleMethod.norm_sum_Ioc_stdExp_sub_integral_le`,
  `CircleMethod.norm_sum_Ioc_stdExp_sub_integral_le_of_antitoneOn`,
  `CircleMethod.exists_vanDerCorput_Ioc_bound`: half-open index-set variants.
- `CircleMethod.norm_weylSum_sub_major_approx_le_of_le`,
  `CircleMethod.exists_weylSum_major_approx_const`: major-arc Weyl sum approximation ($O(q)$).
- `CircleMethod.norm_sum_Icc_stdExp_sq_div_four_sub_integral_le`,
  `CircleMethod.norm_weylSum_two_four_three_sub_major_approx_le`: non-vacuity witnesses.
-/

public section

namespace CircleMethod

/-! ### Monotone-multiplier oscillatory integral bound -/

section MonotoneOscillatory

private lemma sum_range_mul_sub_eq (c : ℕ → ℝ) (v : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (c j : ℂ) * (v (j + 1) - v j) =
      (c m : ℂ) * v (m + 1) - (c 0 : ℂ) * v 0 -
        ∑ j ∈ Finset.range m, ((c (j + 1) - c j : ℝ) : ℂ) * v (j + 1) := by
  induction m with
  | zero => simp [mul_sub]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; ring

private lemma abs_add_self_mono {u v : ℝ} (huv : u ≤ v) : |u| + u ≤ |v| + v := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]; linarith
  · rw [abs_of_nonpos hu]; linarith [neg_le_abs v]

private lemma norm_integral_ofReal_mul_deriv_le_of_monotoneOn
    {a b K : ℝ} {h : ℝ → ℝ} {F F' : ℝ → ℂ} (hab : a ≤ b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_mono : MonotoneOn h (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ K) :
    ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (|h a| + |h b| + (h b - h a)) * K := by
  have hK_nn : 0 ≤ K := (norm_nonneg (F a)).trans (hK a ⟨le_rfl, hab⟩)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero, sub_self, add_zero]; positivity
  set L : ℝ := b - a; have hL_pos : 0 < L := sub_pos.mpr hlt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (F' a)).trans (hM a ⟨le_rfl, hab⟩)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε'_pos : 0 < ε / (L * (M + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont) (ε / (L * (M + 1))) hε'_pos
  set m : ℕ := ⌈L / δ⌉₊; set n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hstep_pos : 0 < L / (n : ℝ) := div_pos hL_pos hn_pos
  have hstep_lt : L / (n : ℝ) < δ := by
    have hlt_n : L / δ < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (L / δ)) (by dsimp [n]; norm_cast; omega)
    rw [div_lt_iff₀ hn_pos]; rwa [div_lt_iff₀ hδ_pos, mul_comm] at hlt_n
  let x : ℕ → ℝ := fun j ↦ a + (j : ℝ) * (L / n)
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by dsimp [x, L]; field_simp [hn_pos.ne']; ring
  have hx_mem : ∀ j ≤ n, x j ∈ Set.Icc a b := fun j hj ↦ by
    dsimp [x, L]
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hj) hstep_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul; exact ⟨by nlinarith [hstep_pos], by linarith⟩
  have hx_diff : ∀ j, x (j + 1) - x j = L / (n : ℝ) := fun j ↦ by dsimp [x]; push_cast; ring
  have hx_le : ∀ j, x j ≤ x (j + 1) := fun j ↦ by linarith [hx_diff j]
  have hsub_j : ∀ j < n, Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := fun j hj ↦ by
    rw [Set.uIcc_of_le (hx_le j)]; exact Set.Icc_subset_Icc (hx_mem j hj.le).1 (hx_mem (j + 1) hj).2
  have hint_sub : ∀ j < n, IntervalIntegrable (fun t ↦ (h t : ℂ) * F' t)
      MeasureTheory.volume (x j) (x (j + 1)) := fun j hj ↦
    ((Complex.continuous_ofReal.comp_continuousOn (hh_cont.mono (hsub_j j hj))).mul
      (hF'_cont.mono (hsub_j j hj))).intervalIntegrable
  have hint_F' : ∀ j < n, IntervalIntegrable F' MeasureTheory.volume (x j) (x (j + 1)) :=
    fun j hj ↦ (hF'_cont.mono (hsub_j j hj)).intervalIntegrable
  let S : ℂ := ∑ j ∈ Finset.range n, (h (x j) : ℂ) * (F (x (j + 1)) - F (x j))
  have herr_le : ‖(∫ t in a..b, (h t : ℂ) * F' t) - S‖ ≤ ε := by
    have hI : ∫ t in a..b, (h t : ℂ) * F' t =
        ∑ j ∈ Finset.range n, ∫ t in x j..x (j + 1), (h t : ℂ) * F' t := by
      rw [← hx0, ← hxn]; exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
    have hS : S = ∑ j ∈ Finset.range n, ∫ t in x j..x (j + 1), (h (x j) : ℂ) * F' t :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_lt : j < n := Finset.mem_range.mp hj
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hF_deriv t (hsub_j j hj_lt ht)) (hint_F' j hj_lt)]
    rw [hI, hS, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε / (n : ℝ)) fun j hj ↦
      ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_pos.ne']))
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (hint_sub j hj_lt) ((hint_F' j hj_lt).const_mul _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x j) (b := x (j + 1))
      (f := fun t ↦ (h t : ℂ) * F' t - (h (x j) : ℂ) * F' t)
      (C := ε / (L * (M + 1)) * (M + 1)) fun t ht ↦ by
        rw [Set.uIoc_of_le (hx_le j)] at ht
        have ht_mem : t ∈ Set.Icc a b :=
          ⟨(hx_mem j hj_lt.le).1.trans ht.1.le, ht.2.trans (hx_mem (j + 1) hj_lt).2⟩
        have hdist : dist t (x j) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          exact (sub_le_sub_right ht.2 (x j)).trans_lt (by rw [hx_diff]; exact hstep_lt)
        have hh_diff : |h t - h (x j)| < ε / (L * (M + 1)) := by
          simpa [Real.dist_eq] using hδ t ht_mem (x j) (hx_mem j hj_lt.le) hdist
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hh_diff.le ((hM t ht_mem).trans (by linarith)) (norm_nonneg _) hε'_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr (hx_le j)), hx_diff] at hbd
    have hM1 : M + 1 ≠ 0 := by linarith
    exact hbd.trans_eq (by field_simp [hL_pos.ne', hM1, hn_pos.ne'])
  have hS_le : ‖S‖ ≤ (|h a| + |h b| + (h b - h a)) * K := by
    have habel : S = (h (x m) : ℂ) * F b - (h a : ℂ) * F a -
        ∑ j ∈ Finset.range m, ((h (x (j + 1)) - h (x j) : ℝ) : ℂ) * F (x (j + 1)) := by
      dsimp [S]
      rw [show n = m + 1 from rfl, sum_range_mul_sub_eq (fun j ↦ h (x j)) (fun j ↦ F (x j)) m,
        hx0, show x (m + 1) = b from hxn]
    have hnorm_sum :
        ‖∑ j ∈ Finset.range m, ((h (x (j + 1)) - h (x j) : ℝ) : ℂ) * F (x (j + 1))‖ ≤
          (h (x m) - h a) * K := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun j ↦ (h (x (j + 1)) - h (x j)) * K) fun j hj ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, Finset.sum_range_sub (fun j ↦ h (x j)) m, hx0]))
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hh_le : h (x j) ≤ h (x (j + 1)) :=
        hh_mono (hx_mem j (by omega)) (hx_mem (j + 1) (by omega)) (hx_le j)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hh_le)]
      exact mul_le_mul_of_nonneg_left (hK (x (j + 1)) (hx_mem (j + 1) (by omega)))
        (sub_nonneg.mpr hh_le)
    have hxm_le_b : h (x m) ≤ h b :=
      hh_mono (hx_mem m (Nat.le_succ m)) ⟨hab, le_rfl⟩ (hxn ▸ hx_le m)
    have h1 : ‖(h (x m) : ℂ) * F b - (h a : ℂ) * F a‖ ≤ |h (x m)| * K + |h a| * K := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · exact mul_le_mul_of_nonneg_left (hK b ⟨hab, le_rfl⟩) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hK a ⟨le_rfl, hab⟩) (abs_nonneg _)
    have htri : ‖S‖ ≤ (|h (x m)| + |h a| + (h (x m) - h a)) * K := by
      rw [habel]; have h2 := (norm_sub_le _ _).trans (add_le_add h1 hnorm_sum); linarith
    exact htri.trans (mul_le_mul_of_nonneg_right (by linarith [abs_add_self_mono hxm_le_b]) hK_nn)
  rw [show ∫ t in a..b, (h t : ℂ) * F' t = S + ((∫ t in a..b, (h t : ℂ) * F' t) - S) by ring]
  exact (norm_add_le _ _).trans (add_le_add hS_le herr_le)

private lemma norm_integral_ofReal_mul_deriv_le_of_antitoneOn
    {a b K : ℝ} {h : ℝ → ℝ} {F F' : ℝ → ℂ} (hab : a ≤ b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_anti : AntitoneOn h (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) (hK : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ K) :
    ‖∫ x in a..b, (h x : ℂ) * F' x‖ ≤ (|h a| + |h b| + (h a - h b)) * K := by
  have hneg := norm_integral_ofReal_mul_deriv_le_of_monotoneOn (h := fun x ↦ -h x) hab hh_cont.neg
    (fun x hx y hy hxy ↦ neg_le_neg (hh_anti hx hy hxy)) hF_deriv hF'_cont hK
  have hrew : (∫ x in a..b, ((-h x : ℝ) : ℂ) * F' x) = -(∫ x in a..b, (h x : ℂ) * F' x) := by
    simp_rw [Complex.ofReal_neg, neg_mul]; exact intervalIntegral.integral_neg
  rw [hrew, norm_neg, abs_neg, abs_neg, show -h b - -h a = h a - h b by ring] at hneg
  exact hneg

end MonotoneOscillatory

/-! ### Sawtooth Fourier expansion and Euler--Maclaurin representation -/

section SawtoothFourier

private lemma memLp_two_Ioc_zero_one_of_continuousOn {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.MemLp φ 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hsub : Set.Ioc (0 : ℝ) (0 + 1) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [zero_add]; exact Set.Ioc_subset_Icc_self
  refine (MeasureTheory.memLp_const C).mono'
    ((hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono hsub le_rfl)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx; exact hC x (hsub hx)

private lemma hasSum_sawtooth_integral_zero_one {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) :
    HasSum (fun m : ℤ ↦ (-1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) *
        ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * φ t)
      (∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) * φ t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f₀ : ℝ → ℂ := fun t ↦ ((t - 1 / 2 : ℝ) : ℂ)
  have hf : MeasureTheory.MemLp (AddCircle.liftIoc (1 : ℝ) 0 f₀) 2 AddCircle.haarAddCircle :=
    (memLp_two_Ioc_zero_one_of_continuousOn (by dsimp [f₀]; fun_prop)).memLp_liftIoc.haarAddCircle
  have hg : MeasureTheory.MemLp (AddCircle.liftIoc (1 : ℝ) 0 φ) 2 AddCircle.haarAddCircle :=
    (memLp_two_Ioc_zero_one_of_continuousOn hφ).memLp_liftIoc.haarAddCircle
  have hmul := hf.hasSum_fourierCoeff_mul hg 0
  have hcf : ∀ m : ℤ, fourierCoeff (AddCircle.liftIoc (1 : ℝ) 0 f₀) m =
      -1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) := fun m ↦ by
    have hbf : fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) zero_lt_one) f₀ m =
        bernoulliFourierCoeff 1 m := by
      simp only [bernoulliFourierCoeff, bernoulliFun_one, zero_add, f₀]
    rw [fourierCoeff_liftIoc_eq, hbf, bernoulliFourierCoeff_eq one_ne_zero m]; simp
  have hcg : ∀ m : ℤ, fourierCoeff (AddCircle.liftIoc (1 : ℝ) 0 φ) (0 - m) =
      ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * φ t := fun m ↦ by
    rw [zero_sub, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, div_one, one_smul, neg_neg, smul_eq_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fourier_coe_apply, stdExp_def]; congr 2; push_cast; ring
  have hcfg : fourierCoeff (AddCircle.liftIoc (1 : ℝ) 0 f₀ * AddCircle.liftIoc (1 : ℝ) 0 φ) 0 =
      ∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) * φ t := by
    rw [fourierCoeff_eq_intervalIntegral _ 0 0]
    simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, Pi.mul_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using ht
    rw [AddCircle.liftIoc_coe_apply ht', AddCircle.liftIoc_coe_apply ht']
  simp_rw [hcf, hcg, hcfg] at hmul; exact hmul

private lemma hasSum_eulerMaclaurin_unit {n : ℤ} {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (n : ℝ) ((n : ℝ) + 1))) :
    HasSum (fun m : ℤ ↦ -(m : ℂ)⁻¹ *
        ∫ x in (n : ℝ)..((n : ℝ) + 1), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x))
      ((stdExp (g (n : ℝ)) + stdExp (g ((n : ℝ) + 1))) / 2 -
        ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x)) := by
  let u : ℝ → ℂ := fun t ↦ ((t - 1 / 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ stdExp (g ((n : ℝ) + t))
  let v' : ℝ → ℂ := fun t ↦
    2 * (Real.pi : ℂ) * Complex.I * (g' ((n : ℝ) + t) : ℂ) * stdExp (g ((n : ℝ) + t))
  have hshift : ∀ t ∈ Set.Icc (0 : ℝ) 1, (n : ℝ) + t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u 1 t := fun t _ ↦ by
    simpa [u] using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).ofReal_comp
  have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h2 : HasDerivAt (fun s : ℝ ↦ g ((n : ℝ) + s)) (g' ((n : ℝ) + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (n : ℝ)
      simpa [Function.comp_def, mul_one] using (hg_deriv ((n : ℝ) + t) (hshift t ht)).comp t h1
    refine ((hasDerivAt_stdExp (g ((n : ℝ) + t))).scomp t h2).congr_deriv ?_
    rw [Complex.real_smul]; dsimp [v']; ring
  have hg_cont : ContinuousOn (fun t : ℝ ↦ g ((n : ℝ) + t)) (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    ((hg_deriv ((n : ℝ) + t) (hshift t ht)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hv'_cont : ContinuousOn v' (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hg'_cont.comp (continuous_const.add continuous_id).continuousOn hshift))).mul
      (continuous_stdExp.comp_continuousOn hg_cont)
  have hrhs_eq : ∫ t in (0 : ℝ)..1, ((t - 1 / 2 : ℝ) : ℂ) * v' t =
      (stdExp (g (n : ℝ)) + stdExp (g ((n : ℝ) + 1))) / 2 -
        ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x) := by
    change ∫ t in (0 : ℝ)..1, u t * v' t = _
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv intervalIntegrable_const
        (by rw [Set.uIcc_of_le zero_le_one]; exact hv'_cont : ContinuousOn v' _).intervalIntegrable,
      show (∫ t in (0 : ℝ)..1, (1 : ℂ) * v t) = ∫ t in (0 : ℝ)..1, v t by simp,
      show ∫ t in (0 : ℝ)..1, v t = ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x) by
        simpa [v] using intervalIntegral.integral_comp_add_left (fun x ↦ stdExp (g x)) (n : ℝ)
          (a := (0 : ℝ)) (b := 1)]
    dsimp [u, v]; rw [add_zero]; push_cast; ring
  have hsum := hasSum_sawtooth_integral_zero_one hv'_cont
  rw [hrhs_eq] at hsum; refine hsum.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp
  · have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hshift_int : ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * v' t =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ∫ x in (n : ℝ)..((n : ℝ) + 1), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x) := by
      rw [show ∫ t in (0 : ℝ)..1, stdExp ((m : ℝ) * t) * v' t =
          ∫ t in (0 : ℝ)..1, (2 * (Real.pi : ℂ) * Complex.I) *
            ((g' ((n : ℝ) + t) : ℂ) * stdExp (g ((n : ℝ) + t) + (m : ℝ) * ((n : ℝ) + t))) from
          intervalIntegral.integral_congr fun t _ ↦ by
            have hper : stdExp ((m : ℝ) * t) = stdExp ((m : ℝ) * ((n : ℝ) + t)) := by
              rw [show (m : ℝ) * ((n : ℝ) + t) = (m : ℝ) * t + ((m * n : ℤ) : ℝ) by push_cast; ring,
                stdExp_add_intCast]
            dsimp [v']; rw [hper, stdExp_add]; ring,
        intervalIntegral.integral_const_mul]
      congr 1
      simpa using intervalIntegral.integral_comp_add_left
        (fun x ↦ (g' x : ℂ) * stdExp (g x + (m : ℝ) * x)) (n : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [hshift_int, ← mul_assoc]; congr 1; field_simp [h2pi_ne, hm_ne]

private lemma sum_Ico_avg_eq (f : ℤ → ℂ) {M N : ℤ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, (f n + f (n + 1)) / 2 =
      (∑ n ∈ Finset.Icc M N, f n) - (f M + f N) / 2 := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hMN; clear hMN
  induction k with
  | zero => simp
  | succ k ih =>
    have hIco : Finset.Ico M (M + ((k + 1 : ℕ) : ℤ)) =
        insert (M + (k : ℤ)) (Finset.Ico M (M + (k : ℤ))) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIcc : Finset.Icc M (M + ((k + 1 : ℕ) : ℤ)) =
        insert (M + ((k + 1 : ℕ) : ℤ)) (Finset.Icc M (M + (k : ℤ))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih, hIcc,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show M + (k : ℤ) + 1 = M + ((k + 1 : ℕ) : ℤ) by push_cast; ring]; ring

private lemma sum_Ico_integral_unit {M N : ℤ} (hMN : M ≤ N) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (M : ℝ) (N : ℝ))) :
    ∑ n ∈ Finset.Ico M N, ∫ x in (n : ℝ)..((n : ℝ) + 1), f x = ∫ x in (M : ℝ)..(N : ℝ), f x := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hMN; clear hMN
  induction k with
  | zero => simp
  | succ k ih =>
    have hIco : Finset.Ico M (M + ((k + 1 : ℕ) : ℤ)) =
        insert (M + (k : ℤ)) (Finset.Ico M (M + (k : ℤ))) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsub1 : Set.Icc (M : ℝ) ((M + (k : ℤ) : ℤ) : ℝ) ⊆
        Set.Icc (M : ℝ) ((M + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
      Set.Icc_subset_Icc_right (by push_cast; linarith)
    have hsub2 : Set.Icc ((M + (k : ℤ) : ℤ) : ℝ) (((M + (k : ℤ) : ℤ) : ℝ) + 1) ⊆
        Set.Icc (M : ℝ) ((M + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
      Set.Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith)
    rw [hIco, Finset.sum_insert (by simp), ih (hf.mono hsub1), add_comm,
      show ((M + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((M + (k : ℤ) : ℤ) : ℝ) + 1 by push_cast; ring]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.mono (by rw [Set.uIcc_of_le (by push_cast; linarith)]; exact hsub1)).intervalIntegrable
      (hf.mono (by rw [Set.uIcc_of_le (by linarith)]; exact hsub2)).intervalIntegrable

private lemma hasSum_eulerMaclaurin_int {M N : ℤ} {g g' : ℝ → ℝ} (hMN : M ≤ N)
    (hg_deriv : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (M : ℝ) (N : ℝ))) :
    HasSum (fun m : ℤ ↦ -(m : ℂ)⁻¹ *
        ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x))
      ((∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) -
        (stdExp (g (M : ℝ)) + stdExp (g (N : ℝ))) / 2 -
        ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) := by
  have hg_cont : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  have hsum := hasSum_sum (s := Finset.Ico M N) fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hsub : Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    exact hasSum_eulerMaclaurin_unit (fun x hx ↦ hg_deriv x (hsub hx)) (hg'_cont.mono hsub)
  have hrhs : ∑ n ∈ Finset.Ico M N, ((stdExp (g (n : ℝ)) + stdExp (g ((n : ℝ) + 1))) / 2 -
      ∫ x in (n : ℝ)..((n : ℝ) + 1), stdExp (g x)) =
      (∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) -
        (stdExp (g (M : ℝ)) + stdExp (g (N : ℝ))) / 2 -
        ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x) := by
    rw [Finset.sum_sub_distrib, sum_Ico_integral_unit hMN (f := fun x ↦ stdExp (g x))
      (continuous_stdExp.comp_continuousOn hg_cont)]
    have havg := sum_Ico_avg_eq (fun n : ℤ ↦ stdExp (g (n : ℝ))) hMN
    simp only [Int.cast_add, Int.cast_one] at havg; rw [havg]
  rw [hrhs] at hsum; refine hsum.congr_fun fun m ↦ ?_; rw [← Finset.mul_sum]; congr 1
  exact (sum_Ico_integral_unit hMN ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
    (continuous_stdExp.comp_continuousOn
      (hg_cont.add (continuousOn_const.mul continuousOn_id))))).symm

end SawtoothFourier

/-! ### Tail bound and van der Corput's sum-to-integral approximation -/

section VanDerCorput

private lemma norm_fourier_term_le {M N : ℤ} {g g' : ℝ → ℝ} (hMN : M ≤ N)
    (hg_deriv : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (M : ℝ) (N : ℝ)))
    (hg'_range : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ g' x ∧ g' x ≤ 1 / 2)
    (hg'_mono : MonotoneOn g' (Set.Icc (M : ℝ) (N : ℝ))) {m : ℤ} (hm : m ≠ 0) :
    ‖-(m : ℂ)⁻¹ * ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x)‖ ≤
      1 / (2 * Real.pi * |(m : ℝ)| * (|(m : ℝ)| - 1 / 2)) := by
  have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN
  have hm_abs_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hdenom_pos : 0 < |(m : ℝ)| - 1 / 2 := by linarith
  have h2eq : 2 * (1 / (2 * (|(m : ℝ)| - 1 / 2))) = 1 / (|(m : ℝ)| - 1 / 2) := by
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, ← one_div]
  have hhalf_eq : (1 / (2 * (|(m : ℝ)| - 1 / 2))) * (|(m : ℝ)| - 1 / 2) = 1 / 2 := by
    rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hdenom_pos.ne', mul_one, ← one_div]
  let h : ℝ → ℝ := fun x ↦ g' x / (g' x + (m : ℝ))
  let F : ℝ → ℂ := fun x ↦ stdExp (g x + (m : ℝ) * x) / (2 * (Real.pi : ℂ) * Complex.I)
  let F' : ℝ → ℂ := fun x ↦ ((g' x + (m : ℝ) : ℝ) : ℂ) * stdExp (g x + (m : ℝ) * x)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hF_deriv : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt F (F' x) x := fun x hx ↦ by
    have hphase : HasDerivAt (fun t : ℝ ↦ g t + (m : ℝ) * t) (g' x + (m : ℝ)) x :=
      (hg_deriv x hx).add (by simpa using (hasDerivAt_id x).const_mul (m : ℝ))
    refine (((hasDerivAt_stdExp (g x + (m : ℝ) * x)).scomp x hphase).div_const _).congr_deriv ?_
    rw [Complex.real_smul]; dsimp [F']; field_simp [h2pi_ne]
  have hg_cont : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Set.Icc (M : ℝ) (N : ℝ)) :=
    (Complex.continuous_ofReal.comp_continuousOn (hg'_cont.add continuousOn_const)).mul
      (continuous_stdExp.comp_continuousOn (hg_cont.add (continuousOn_const.mul continuousOn_id)))
  have hF_norm : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), ‖F x‖ ≤ (2 * Real.pi)⁻¹ := fun x _ ↦ by
    dsimp [F]
    rw [norm_div, norm_stdExp, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, one_div]
  have hden_ne : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), g' x + (m : ℝ) ≠ 0 := fun x hx ↦ by
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith [(hg'_range x hx).2]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith [(hg'_range x hx).1]
  have hh_cont : ContinuousOn h (Set.Icc (M : ℝ) (N : ℝ)) :=
    hg'_cont.div (hg'_cont.add continuousOn_const) hden_ne
  have hint_eq : ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x) =
      ∫ x in (M : ℝ)..(N : ℝ), (h x : ℂ) * F' x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hMN_R] at hx; dsimp [h, F']
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hden_ne x hx)]
  have hM_mem : (M : ℝ) ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨le_rfl, hMN_R⟩
  have hN_mem : (N : ℝ) ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨hMN_R, le_rfl⟩
  have hq_nn : 0 ≤ 1 / (2 * (|(m : ℝ)| - 1 / 2)) := by positivity
  have hint_le : ‖∫ x in (M : ℝ)..(N : ℝ), (h x : ℂ) * F' x‖ ≤
      (1 / (|(m : ℝ)| - 1 / 2)) * (2 * Real.pi)⁻¹ := by
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hm_abs : |(m : ℝ)| = -(m : ℝ) := abs_of_neg (by linarith)
      have hbd := norm_integral_ofReal_mul_deriv_le_of_antitoneOn hMN_R hh_cont
        (fun x hx y hy hxy ↦ by
          have hdx : g' x + (m : ℝ) < 0 := by linarith [(hg'_range x hx).2]
          have hdy : g' y + (m : ℝ) < 0 := by linarith [(hg'_range y hy).2]
          have := hg'_mono hx hy hxy; dsimp [h]
          rw [← neg_div_neg_eq (g' y), ← neg_div_neg_eq (g' x),
            div_le_div_iff₀ (neg_pos.mpr hdy) (neg_pos.mpr hdx)]; nlinarith)
        hF_deriv hF'_cont hF_norm
      have hnp : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), h x ≤ 0 := fun x hx ↦
        div_nonpos_of_nonneg_of_nonpos (hg'_range x hx).1 (by linarith [(hg'_range x hx).2])
      have hN_ge : -(1 / (2 * (|(m : ℝ)| - 1 / 2))) ≤ h (N : ℝ) := by
        have hdenN : |(m : ℝ)| - 1 / 2 ≤ -(g' (N : ℝ) + (m : ℝ)) := by
          linarith [(hg'_range _ hN_mem).2, hm_abs]
        dsimp [h]
        rw [← neg_div_neg_eq (g' (N : ℝ)), neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hdenN hq_nn, (hg'_range _ hN_mem).2]
      refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [abs_of_nonpos (hnp _ hM_mem), abs_of_nonpos (hnp _ hN_mem)]; linarith
    · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_pos (by linarith)
      have hbd := norm_integral_ofReal_mul_deriv_le_of_monotoneOn hMN_R hh_cont
        (fun x hx y hy hxy ↦ by
          have hdx : 0 < g' x + (m : ℝ) := by linarith [(hg'_range x hx).1]
          have hdy : 0 < g' y + (m : ℝ) := by linarith [(hg'_range y hy).1]
          have := hg'_mono hx hy hxy; dsimp [h]; rw [div_le_div_iff₀ hdx hdy]; nlinarith)
        hF_deriv hF'_cont hF_norm
      have hnn : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ h x := fun x hx ↦
        div_nonneg (hg'_range x hx).1 (by linarith [(hg'_range x hx).1])
      have hN_le : h (N : ℝ) ≤ 1 / (2 * (|(m : ℝ)| - 1 / 2)) := by
        have hdenN : |(m : ℝ)| - 1 / 2 ≤ g' (N : ℝ) + (m : ℝ) := by
          linarith [(hg'_range _ hN_mem).1, hm_abs]
        dsimp [h]; rw [div_le_iff₀ (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hdenN hq_nn, (hg'_range _ hN_mem).2]
      refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [abs_of_nonneg (hnn _ hM_mem), abs_of_nonneg (hnn _ hN_mem)]; linarith
  rw [hint_eq, norm_mul, norm_neg, norm_inv, Complex.norm_intCast]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  have hm_abs_ne : |(m : ℝ)| ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero, hm_abs_ne, hdenom_pos.ne']

private lemma hasSum_telescope_bound :
    HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else if k = 1 then 2
        else 1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) 3 := by
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 2 else 1 / ((k : ℝ) - 1) - 1 / (k : ℝ)
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by
    dsimp [c]; split_ifs with h0 h1
    · exact le_rfl
    · norm_num
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hc_nn, ← Filter.tendsto_add_atTop_iff_nat 2]
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 2), c k = 3 - 1 / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    induction N with
    | zero => simp [c, Finset.sum_range_succ]; norm_num
    | succ N ih =>
      have hcN : c (N + 2) = 1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) := by
        simp only [c, show N + 2 ≠ 0 by omega, show N + 2 ≠ 1 by omega, ↓reduceIte]; push_cast; ring
      rw [Finset.sum_range_succ, ih, hcN]; ring
  simp_rw [hpartial]
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0))
  simpa using tendsto_const_nhds.sub hinv

private lemma summable_and_tsum_inv_mul_sub_half_le :
    let b : ℤ → ℝ :=
      fun m ↦ if m = 0 then 0 else 1 / (2 * Real.pi * |(m : ℝ)| * (|(m : ℝ)| - 1 / 2))
    Summable b ∧ ∑' m : ℤ, b m ≤ 1 := by
  intro b
  let c : ℕ → ℝ :=
    fun k ↦ if k = 0 then 0 else if k = 1 then 2 else 1 / ((k : ℝ) - 1) - 1 / (k : ℝ)
  have hc_sum : HasSum c 3 := hasSum_telescope_bound
  have hb_nn : ∀ m : ℤ, 0 ≤ b m := fun m ↦ by
    dsimp [b]; split_ifs with hm
    · exact le_rfl
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hpos : 0 < |(m : ℝ)| - 1 / 2 := by linarith
      have := Real.pi_pos; positivity
  have hb_le_c : ∀ k : ℕ, b (k : ℤ) ≤ (2 * Real.pi)⁻¹ * c k := fun k ↦ by
    dsimp [b, c]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [Nat.cast_one, one_ne_zero, ↓reduceIte]; field_simp [Real.pi_ne_zero]; norm_num
      · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        simp only [Int.natCast_ne_zero.mpr hk0, hk0, hk1, ↓reduceIte, Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) by
            field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring,
          ← one_div, one_div_mul_one_div, ← mul_assoc]
        have hpi := Real.pi_pos; have hkm : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have h2pik : 0 < 2 * Real.pi * (k : ℝ) := by positivity
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hb_nat : Summable (fun k : ℕ ↦ b (k : ℤ)) :=
    Summable.of_nonneg_of_le (fun k ↦ hb_nn k) hb_le_c (hc_sum.summable.mul_left _)
  have hb_even : b.Even := fun m ↦ by dsimp [b]; simp only [neg_eq_zero, Int.cast_neg, abs_neg]
  have hb_int : Summable b :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hb_nat, by simpa [hb_even _] using hb_nat⟩
  refine ⟨hb_int, ?_⟩
  have hb0 : b 0 = 0 := by simp [b]
  have hnat_le : ∑' k : ℕ, b (k : ℤ) ≤ (2 * Real.pi)⁻¹ * 3 :=
    (hb_nat.tsum_le_tsum hb_le_c (hc_sum.summable.mul_left _)).trans_eq
      (by rw [tsum_mul_left, hc_sum.tsum_eq])
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hb_even hb_int, hb0, zero_add, nsmul_eq_mul,
    Nat.cast_ofNat, tsum_pnat_eq_tsum_of_eq_zero (f := fun k : ℕ ↦ b (k : ℤ)) (by simpa using hb0)]
  have h3_le : 3 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.pi_gt_three.le
  calc 2 * ∑' k : ℕ, b (k : ℤ) ≤ 2 * ((2 * Real.pi)⁻¹ * 3) := by linarith
    _ = 3 / Real.pi := by field_simp [Real.pi_ne_zero]
    _ ≤ 1 := h3_le

private lemma norm_sum_Icc_stdExp_sub_integral_int_le {M N : ℤ} {g g' : ℝ → ℝ} (hMN : M ≤ N)
    (hg_deriv : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (M : ℝ) (N : ℝ)))
    (hg'_range : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ), 0 ≤ g' x ∧ g' x ≤ 1 / 2)
    (hg'_mono : MonotoneOn g' (Set.Icc (M : ℝ) (N : ℝ))) :
    ‖(∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) - ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)‖ ≤ 2 := by
  let term : ℤ → ℂ := fun m ↦
    -(m : ℂ)⁻¹ * ∫ x in (M : ℝ)..(N : ℝ), (g' x : ℂ) * stdExp (g x + (m : ℝ) * x)
  let b : ℤ → ℝ := fun m ↦
    if m = 0 then 0 else 1 / (2 * Real.pi * |(m : ℝ)| * (|(m : ℝ)| - 1 / 2))
  have hsum := hasSum_eulerMaclaurin_int hMN hg_deriv hg'_cont
  obtain ⟨hb_sum, hb_le⟩ := summable_and_tsum_inv_mul_sub_half_le
  have hterm_le : ∀ m : ℤ, ‖term m‖ ≤ b m := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [term, b]
    · simp only [term, b, hm, ↓reduceIte]
      exact norm_fourier_term_le hMN hg_deriv hg'_cont hg'_range hg'_mono hm
  have hnorm_sum : Summable (fun m : ℤ ↦ ‖term m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hb_sum
  have htail_le : ‖∑' m : ℤ, term m‖ ≤ 1 :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum hterm_le hb_sum).trans hb_le)
  have hbd_le : ‖(stdExp (g (M : ℝ)) + stdExp (g (N : ℝ))) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (stdExp (g (M : ℝ))) (stdExp (g (N : ℝ))),
      norm_stdExp (g (M : ℝ)), norm_stdExp (g (N : ℝ))]
  rw [show (∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) - ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x) =
      (stdExp (g (M : ℝ)) + stdExp (g (N : ℝ))) / 2 + ∑' m : ℤ, term m by rw [hsum.tsum_eq]; ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma norm_intervalIntegral_stdExp_le {u v : ℝ} (huv : u ≤ v) (g : ℝ → ℝ) :
    ‖∫ x in u..v, stdExp (g x)‖ ≤ v - u := by
  simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (f := fun x ↦ stdExp (g x)) (C := 1) fun x _ ↦ (norm_stdExp _).le

private lemma intervalIntegrable_stdExp_sub {A B u v : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc A B)) (hAu : A ≤ u) (huv : u ≤ v) (hvB : v ≤ B) :
    IntervalIntegrable (fun x ↦ stdExp (g x)) MeasureTheory.volume u v :=
  (continuous_stdExp.comp_continuousOn
    (hg_cont.mono (Set.uIcc_of_le huv ▸ Set.Icc_subset_Icc hAu hvB))).intervalIntegrable

private lemma norm_sum_stdExp_sub_integral_neg (S : Finset ℤ) (a b : ℝ) (g : ℝ → ℝ) :
    ‖(∑ n ∈ S, stdExp (-g (n : ℝ))) - ∫ x in a..b, stdExp (-g x)‖ =
      ‖(∑ n ∈ S, stdExp (g (n : ℝ))) - ∫ x in a..b, stdExp (g x)‖ := by
  have hint : ∫ x in a..b, stdExp (-g x) = star (∫ x in a..b, stdExp (g x)) := by
    simp_rw [show ∀ x : ℝ, stdExp (-g x) = starRingEnd ℂ (stdExp (g x)) from
      fun x ↦ (star_stdExp (g x)).symm, Complex.star_def]
    rcases le_total a b with hab | hba
    · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_conj]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm b a,
        intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
        integral_conj, map_neg]
  rw [show (∑ n ∈ S, stdExp (-g (n : ℝ))) - ∫ x in a..b, stdExp (-g x) =
      star ((∑ n ∈ S, stdExp (g (n : ℝ))) - ∫ x in a..b, stdExp (g x)) by
      rw [star_sub, star_sum, ← hint]; congr 1
      exact Finset.sum_congr rfl fun n _ ↦ (star_stdExp (g (n : ℝ))).symm, norm_star]

/-- Van der Corput's sum-to-integral approximation with explicit constant $4$: if $g$ is
differentiable on $[A, B]$ ($A \le B$) with continuous monotone derivative $g'$ satisfying
$0 \le g'(x) \le 1/2$, then
$$\Bigl|\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n)) - \int_A^B e(g(x))\, dx\Bigr|
\le 4.$$ -/
theorem norm_sum_Icc_stdExp_sub_integral_le {A B : ℝ} {g g' : ℝ → ℝ} (hAB : A ≤ B)
    (hg_deriv : ∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc A B))
    (hg'_range : ∀ x ∈ Set.Icc A B, 0 ≤ g' x ∧ g' x ≤ 1 / 2)
    (hg'_mono : MonotoneOn g' (Set.Icc A B)) :
    ‖(∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ 4 := by
  set M : ℤ := ⌈A⌉; set N : ℤ := ⌊B⌋
  have hg_cont : ContinuousOn g (Set.Icc A B) :=
    fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  by_cases hMN : M ≤ N
  · have hAM : A ≤ (M : ℝ) := Int.le_ceil A; have hNB : (N : ℝ) ≤ B := Int.floor_le B
    have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN
    have hsub : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc A B := Set.Icc_subset_Icc hAM hNB
    have hsplit : ∫ x in A..B, stdExp (g x) =
        (∫ x in A..(M : ℝ), stdExp (g x)) + (∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) +
          ∫ x in (N : ℝ)..B, stdExp (g x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_stdExp_sub hg_cont le_rfl hAM (hMN_R.trans hNB))
          (intervalIntegrable_stdExp_sub hg_cont hAM hMN_R hNB),
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_stdExp_sub hg_cont le_rfl (hAM.trans hMN_R) hNB)
          (intervalIntegrable_stdExp_sub hg_cont (hAM.trans hMN_R) hNB le_rfl)]
    have hmain := norm_sum_Icc_stdExp_sub_integral_int_le hMN
      (fun x hx ↦ hg_deriv x (hsub hx)) (hg'_cont.mono hsub)
      (fun x hx ↦ hg'_range x (hsub hx)) (hg'_mono.mono hsub)
    have h1 : ‖∫ x in A..(M : ℝ), stdExp (g x)‖ ≤ 1 :=
      (norm_intervalIntegral_stdExp_le hAM g).trans (by linarith [Int.ceil_lt_add_one A])
    have h2 : ‖∫ x in (N : ℝ)..B, stdExp (g x)‖ ≤ 1 :=
      (norm_intervalIntegral_stdExp_le hNB g).trans (by linarith [Int.lt_floor_add_one B])
    rw [show (∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x) =
        ((∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) - ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) -
          (∫ x in A..(M : ℝ), stdExp (g x)) - ∫ x in (N : ℝ)..B, stdExp (g x) by rw [hsplit]; ring]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)
  · have hNM_R : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show N + 1 ≤ M by omega)
    rw [Finset.Icc_eq_empty hMN, Finset.sum_empty, zero_sub, norm_neg]
    exact (norm_intervalIntegral_stdExp_le hAB g).trans
      (by linarith [Int.ceil_lt_add_one A, Int.lt_floor_add_one B])

/-- Van der Corput's sum-to-integral lemma: there exists an absolute constant $C > 0$ such that
for every $A \le B$ and differentiable $g$ on $[A, B]$ with continuous monotone derivative
$g'$ in $[0, 1/2]$, $\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n))$ approximates
$\int_A^B e(g(x))\, dx$ within $C$. -/
theorem exists_vanDerCorput_sum_sub_integral_bound :
    ∃ C > 0, ∀ {A B : ℝ} {g g' : ℝ → ℝ}, A ≤ B →
      (∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x) → ContinuousOn g' (Set.Icc A B) →
      (∀ x ∈ Set.Icc A B, 0 ≤ g' x ∧ g' x ≤ 1 / 2) → MonotoneOn g' (Set.Icc A B) →
      ‖(∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ C :=
  ⟨4, by norm_num, fun hAB h1 h2 h3 h4 ↦ norm_sum_Icc_stdExp_sub_integral_le hAB h1 h2 h3 h4⟩

/-- Twice-differentiable van der Corput sum-to-integral bound with explicit constant $4$: if $g$ is
twice differentiable on $[A, B]$ ($A \le B$) with $0 \le g' \le 1/2$ and $g'' \ge 0$, then
$\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n))$ differs from $\int_A^B e(g(x))\, dx$ by
at most $4$. -/
theorem norm_sum_Icc_stdExp_sub_integral_le_of_twice_deriv {A B : ℝ} {g g' g'' : ℝ → ℝ}
    (hAB : A ≤ B)
    (hg : ∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x ∧ HasDerivAt g' (g'' x) x ∧
      0 ≤ g' x ∧ g' x ≤ 1 / 2 ∧ 0 ≤ g'' x) :
    ‖(∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ 4 := by
  have hg'_cont : ContinuousOn g' (Set.Icc A B) :=
    fun x hx ↦ (hg x hx).2.1.continuousAt.continuousWithinAt
  have hg'_mono : MonotoneOn g' (Set.Icc A B) :=
    monotoneOn_of_deriv_nonneg (convex_Icc A B) hg'_cont
      (fun x hx ↦ (hg x (interior_subset hx)).2.1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg x (interior_subset hx)).2.1.deriv]; exact (hg x (interior_subset hx)).2.2.2.2)
  exact norm_sum_Icc_stdExp_sub_integral_le hAB (fun x hx ↦ (hg x hx).1) hg'_cont
    (fun x hx ↦ ⟨(hg x hx).2.2.1, (hg x hx).2.2.2.1⟩) hg'_mono

/-- Twice-differentiable van der Corput sum-to-integral lemma: there exists an absolute constant
$C > 0$ such that for every $A \le B$ and twice-differentiable $g$ on $[A, B]$ with
$0 \le g' \le 1/2$ and $g'' \ge 0$, $\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n))$
approximates $\int_A^B e(g(x))\, dx$ within $C$. -/
theorem exists_vanDerCorput_twice_deriv_bound :
    ∃ C > 0, ∀ {A B : ℝ} {g g' g'' : ℝ → ℝ}, A ≤ B →
      (∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x ∧ HasDerivAt g' (g'' x) x ∧
        0 ≤ g' x ∧ g' x ≤ 1 / 2 ∧ 0 ≤ g'' x) →
      ‖(∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ C :=
  ⟨4, by norm_num, fun hAB hg ↦ norm_sum_Icc_stdExp_sub_integral_le_of_twice_deriv hAB hg⟩

/-- Negative-slope conjugate of van der Corput's sum-to-integral bound with explicit constant $4$:
for $A \le B$ and differentiable $g$ on $[A, B]$ with continuous antitone derivative
$-1/2 \le g' \le 0$, $\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n))$ differs from
$\int_A^B e(g(x))\, dx$ by at most $4$. -/
theorem norm_sum_Icc_stdExp_sub_integral_le_of_antitoneOn {A B : ℝ} {g g' : ℝ → ℝ} (hAB : A ≤ B)
    (hg_deriv : ∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc A B))
    (hg'_range : ∀ x ∈ Set.Icc A B, -1 / 2 ≤ g' x ∧ g' x ≤ 0)
    (hg'_anti : AntitoneOn g' (Set.Icc A B)) :
    ‖(∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ 4 := by
  rw [← norm_sum_stdExp_sub_integral_neg]
  exact norm_sum_Icc_stdExp_sub_integral_le hAB (g := fun x ↦ -g x) (g' := fun x ↦ -g' x)
    (fun x hx ↦ (hg_deriv x hx).neg) hg'_cont.neg
    (fun x hx ↦ ⟨by linarith [(hg'_range x hx).2], by linarith [(hg'_range x hx).1]⟩)
    (fun x hx y hy hxy ↦ neg_le_neg (hg'_anti hx hy hxy))

/-- Negative-slope van der Corput sum-to-integral lemma: there exists an absolute constant $C > 0$
such that for every $A \le B$ and differentiable $g$ on $[A, B]$ with continuous antitone
derivative $-1/2 \le g' \le 0$, $\sum_{n = \lceil A \rceil}^{\lfloor B \rfloor} e(g(n))$
approximates $\int_A^B e(g(x))\, dx$ within $C$. -/
theorem exists_vanDerCorput_neg_deriv_bound :
    ∃ C > 0, ∀ {A B : ℝ} {g g' : ℝ → ℝ}, A ≤ B →
      (∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x) → ContinuousOn g' (Set.Icc A B) →
      (∀ x ∈ Set.Icc A B, -1 / 2 ≤ g' x ∧ g' x ≤ 0) → AntitoneOn g' (Set.Icc A B) →
      ‖(∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ C :=
  ⟨4, by norm_num, fun hAB h1 h2 h3 h4 ↦
    norm_sum_Icc_stdExp_sub_integral_le_of_antitoneOn hAB h1 h2 h3 h4⟩

/-- Half-open (`Finset.Ioc ⌊A⌋ ⌊B⌋`) van der Corput sum-to-integral bound with explicit constant
$4$ for monotone derivatives in $[0, 1/2]$. -/
theorem norm_sum_Ioc_stdExp_sub_integral_le {A B : ℝ} {g g' : ℝ → ℝ} (hAB : A ≤ B)
    (hg_deriv : ∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc A B))
    (hg'_range : ∀ x ∈ Set.Icc A B, 0 ≤ g' x ∧ g' x ≤ 1 / 2)
    (hg'_mono : MonotoneOn g' (Set.Icc A B)) :
    ‖(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ 4 := by
  by_cases hA_int : (⌊A⌋ : ℝ) = A
  · set M : ℤ := ⌊A⌋; set N : ℤ := ⌊B⌋
    have hMN : M ≤ N := Int.floor_mono hAB; have hMN_R : (M : ℝ) ≤ (N : ℝ) := Int.cast_le.mpr hMN
    have hNB : (N : ℝ) ≤ B := Int.floor_le B
    have hg_cont : ContinuousOn g (Set.Icc A B) :=
      fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
    have hsub : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc A B := Set.Icc_subset_Icc hA_int.ge hNB
    have hsum_eq : ∑ n ∈ Finset.Ioc M N, stdExp (g (n : ℝ)) =
        (∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) - stdExp (g (M : ℝ)) := by
      have hIcc : Finset.Icc M N = insert M (Finset.Ioc M N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    have hint_split : ∫ x in A..B, stdExp (g x) =
        (∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) + ∫ x in (N : ℝ)..B, stdExp (g x) := by
      rw [← hA_int]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_stdExp_sub hg_cont hA_int.ge hMN_R hNB)
        (intervalIntegrable_stdExp_sub hg_cont (hA_int.ge.trans hMN_R) hNB le_rfl)).symm
    have hmain := norm_sum_Icc_stdExp_sub_integral_int_le hMN
      (fun x hx ↦ hg_deriv x (hsub hx)) (hg'_cont.mono hsub)
      (fun x hx ↦ hg'_range x (hsub hx)) (hg'_mono.mono hsub)
    have htail : ‖∫ x in (N : ℝ)..B, stdExp (g x)‖ ≤ 1 :=
      (norm_intervalIntegral_stdExp_le hNB g).trans (by linarith [Int.lt_floor_add_one B])
    rw [hsum_eq, hint_split, show ((∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) -
        stdExp (g (M : ℝ))) -
        ((∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) + ∫ x in (N : ℝ)..B, stdExp (g x)) =
        ((∑ n ∈ Finset.Icc M N, stdExp (g (n : ℝ))) - ∫ x in (M : ℝ)..(N : ℝ), stdExp (g x)) -
        stdExp (g (M : ℝ)) - ∫ x in (N : ℝ)..B, stdExp (g x) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (by rw [norm_stdExp]; linarith)
  · have hlt : (⌊A⌋ : ℝ) < A := lt_of_le_of_ne (Int.floor_le A) hA_int
    have hceil : ⌈A⌉ = ⌊A⌋ + 1 := Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; exact (Int.lt_floor_add_one A).le⟩
    rw [show Finset.Ioc ⌊A⌋ ⌊B⌋ = Finset.Icc ⌈A⌉ ⌊B⌋ by
      rw [hceil]; ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    exact norm_sum_Icc_stdExp_sub_integral_le hAB hg_deriv hg'_cont hg'_range hg'_mono

/-- Negative-slope half-open (`Finset.Ioc ⌊A⌋ ⌊B⌋`) van der Corput sum-to-integral bound with
explicit constant $4$ for antitone derivatives in $[-1/2, 0]$. -/
theorem norm_sum_Ioc_stdExp_sub_integral_le_of_antitoneOn {A B : ℝ} {g g' : ℝ → ℝ} (hAB : A ≤ B)
    (hg_deriv : ∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc A B))
    (hg'_range : ∀ x ∈ Set.Icc A B, -1 / 2 ≤ g' x ∧ g' x ≤ 0)
    (hg'_anti : AntitoneOn g' (Set.Icc A B)) :
    ‖(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ 4 := by
  rw [← norm_sum_stdExp_sub_integral_neg]
  exact norm_sum_Ioc_stdExp_sub_integral_le hAB (g := fun x ↦ -g x) (g' := fun x ↦ -g' x)
    (fun x hx ↦ (hg_deriv x hx).neg) hg'_cont.neg
    (fun x hx ↦ ⟨by linarith [(hg'_range x hx).2], by linarith [(hg'_range x hx).1]⟩)
    (fun x hx y hy hxy ↦ neg_le_neg (hg'_anti hx hy hxy))

/-- Half-open van der Corput sum-to-integral lemma over `Finset.Ioc ⌊A⌋ ⌊B⌋`: there exists an
absolute constant $C > 0$ such that for every $A \le B$ and differentiable $g$ on $[A, B]$ with
continuous monotone derivative $g'$ in $[0, 1/2]$, the exponential sum over
$(\lfloor A \rfloor, \lfloor B \rfloor] \cap \mathbb{Z}$ approximates $\int_A^B e(g(x))\, dx$
within $C$. -/
theorem exists_vanDerCorput_Ioc_bound :
    ∃ C > 0, ∀ {A B : ℝ} {g g' : ℝ → ℝ}, A ≤ B →
      (∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x) → ContinuousOn g' (Set.Icc A B) →
      (∀ x ∈ Set.Icc A B, 0 ≤ g' x ∧ g' x ≤ 1 / 2) → MonotoneOn g' (Set.Icc A B) →
      ‖(∑ n ∈ Finset.Ioc ⌊A⌋ ⌊B⌋, stdExp (g (n : ℝ))) - ∫ x in A..B, stdExp (g x)‖ ≤ C :=
  ⟨4, by norm_num, fun hAB h1 h2 h3 h4 ↦ norm_sum_Ioc_stdExp_sub_integral_le hAB h1 h2 h3 h4⟩

end VanDerCorput

/-! ### Sharp $O(q)$ major-arc Weyl sum approximation and witnesses -/

section MajorArcWeyl

private lemma floor_neg_div_eq_neg_one {q r : ℕ} (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    ⌊-(r : ℝ) / (q : ℝ)⌋ = -1 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Int.floor_eq_iff]; push_cast
  refine ⟨by rw [le_div_iff₀ hq_pos]; linarith [Nat.cast_le (α := ℝ).mpr hrq], ?_⟩
  rw [neg_add_cancel, div_lt_iff₀ hq_pos, zero_mul]
  linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]

private lemma weylSum_eq_sum_residue_Ioc {k X q : ℕ} (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    weylSum k X ((a : ℝ) / q + β) =
      ∑ r ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∑ n ∈ Finset.Ioc ⌊-(r : ℝ) / (q : ℝ)⌋ ⌊((X : ℝ) - r) / (q : ℝ)⌋,
          stdExp (β * ((q : ℝ) * (n : ℝ) + r) ^ k) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  set idx : Finset (Σ _r : ℕ, ℤ) :=
    (Finset.Icc 1 q).sigma fun r ↦ Finset.Ioc ⌊-(r : ℝ) / (q : ℝ)⌋ ⌊((X : ℝ) - r) / (q : ℝ)⌋
  rw [weylSum_def, show ∑ r ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∑ n ∈ Finset.Ioc ⌊-(r : ℝ) / (q : ℝ)⌋ ⌊((X : ℝ) - r) / (q : ℝ)⌋,
          stdExp (β * ((q : ℝ) * (n : ℝ) + r) ^ k) =
      ∑ p ∈ idx, stdExp ((a : ℝ) * (p.1 : ℝ) ^ k / q) *
        stdExp (β * ((q : ℝ) * (p.2 : ℝ) + p.1) ^ k) by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma]]
  refine (Finset.sum_nbij (fun p : Σ _r : ℕ, ℤ ↦ q * p.2.toNat + p.1) ?_ ?_ ?_ ?_).symm
  · rintro ⟨r, n⟩ hp
    simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hr1, hrq⟩, hn_lo, hn_hi⟩
    rw [floor_neg_div_eq_neg_one hq hr1 hrq] at hn_lo; have hn0 : 0 ≤ n := by omega
    have hle_mul : (q : ℝ) * (n : ℝ) + r ≤ X := by
      linarith [(le_div_iff₀ hq_pos).mp (Int.le_floor.mp hn_hi)]
    have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hnat_eq : ((q * n.toNat + r : ℕ) : ℝ) = (q : ℝ) * (n : ℝ) + r := by push_cast; rw [hn_cast]
    exact Finset.mem_Icc.mpr ⟨by dsimp only; omega,
      by dsimp only; exact_mod_cast (hnat_eq.trans_le hle_mul)⟩
  · rintro ⟨r₁, n₁⟩ hp₁ ⟨r₂, n₂⟩ hp₂ heq
    dsimp only at heq
    simp only [idx, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp₁ hp₂
    rw [floor_neg_div_eq_neg_one hq hp₁.1.1 hp₁.1.2] at hp₁
    rw [floor_neg_div_eq_neg_one hq hp₂.1.1 hp₂.1.2] at hp₂
    have hr_sub : q * n₁.toNat + (r₁ - 1) = q * n₂.toNat + (r₂ - 1) := by omega
    have hmod : r₁ - 1 = r₂ - 1 := by
      rw [← Nat.mod_eq_of_lt (show r₁ - 1 < q by omega), ← Nat.mul_add_mod q n₁.toNat, hr_sub,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hr_eq : r₁ = r₂ := by omega
    have hn_nat : n₁.toNat = n₂.toNat := Nat.eq_of_mul_eq_mul_left hq (by omega)
    have hn_eq : n₁ = n₂ := by omega
    subst hr_eq; subst hn_eq; rfl
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    let r : ℕ := (m - 1) % q + 1; let k₀ : ℕ := (m - 1) / q; let n : ℤ := (k₀ : ℤ)
    have hnt : n.toNat = k₀ := Int.toNat_natCast k₀
    have hr1 : 1 ≤ r := by omega
    have hrq : r ≤ q := by have := Nat.mod_lt (m - 1) hq; omega
    have hmq : q * n.toNat + r = m := by
      rw [hnt]; dsimp [r, k₀]; have := Nat.div_add_mod (m - 1) q; omega
    refine ⟨⟨r, n⟩, ?_, hmq⟩
    simp only [idx, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc,
      floor_neg_div_eq_neg_one hq hr1 hrq]
    refine ⟨⟨hr1, hrq⟩, by dsimp [n]; omega, Int.le_floor.mpr ?_⟩
    rw [le_div_iff₀ hq_pos]
    have hleR : ((q * n.toNat + r : ℕ) : ℝ) ≤ X := by exact_mod_cast hmq.trans_le hm.2
    have hnat_eq : ((q * n.toNat + r : ℕ) : ℝ) = (q : ℝ) * (n : ℝ) + r := by
      rw [hnt]; dsimp [n]; push_cast; rfl
    linarith
  · rintro ⟨r, n⟩ hp
    simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hp
    rw [floor_neg_div_eq_neg_one hq hp.1.1 hp.1.2] at hp; have hn0 : 0 ≤ n := by omega
    set m : ℕ := q * n.toNat + r
    have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hm_eq : (m : ℝ) = (q : ℝ) * (n : ℝ) + r := by dsimp [m]; push_cast; rw [hn_cast]
    have hmod : (m : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(n.toNat : ℤ), by dsimp [m]; ring⟩
    rcases Int.modEq_iff_dvd.mp (hmod.pow k) with ⟨t, ht⟩
    have hm_pow : (m : ℝ) ^ k = (r : ℝ) ^ k - (q : ℝ) * (t : ℝ) := by
      linarith [show (r : ℝ) ^ k - (m : ℝ) ^ k = (q : ℝ) * (t : ℝ) by exact_mod_cast ht]
    have harg : ((a : ℝ) / q + β) * (m : ℝ) ^ k =
        ((a : ℝ) * (r : ℝ) ^ k / q + β * ((q : ℝ) * (n : ℝ) + r) ^ k) - ((a * t : ℤ) : ℝ) := by
      rw [← hm_eq]
      have h1 : ((a : ℝ) / q) * (m : ℝ) ^ k = (a : ℝ) * (r : ℝ) ^ k / q - ((a * t : ℤ) : ℝ) := by
        rw [hm_pow]; push_cast; field_simp [hq_ne]
      linarith
    rw [harg, stdExp_sub_intCast, stdExp_add]

/-- Sharp major-arc approximation for degree-$k$ Weyl sums with explicit error $4 q$: for $k \ge 2$,
$q \ge 1$, and $|\beta| \le (2 k q X^{k - 1})^{-1}$,
$$\Bigl|f_k\Bigl(\frac{a}{q} + \beta; X\Bigr) - q^{-1} S_k(q, a)\, v_k(\beta; X)\Bigr| \le 4 q.$$ -/
theorem norm_weylSum_sub_major_approx_le_of_le {k X q : ℕ} {a : ℤ} {β : ℝ}
    (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hβ : |β| ≤ 1 / (2 * (k : ℝ) * (q : ℝ) * (X : ℝ) ^ (k - 1))) :
    ‖weylSum k X ((a : ℝ) / q + β) -
      (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k X β‖ ≤ 4 * (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  rcases eq_or_ne X 0 with rfl | hX0
  · simp only [weylSum_zero_bound, weylOscIntegral_zero_bound, mul_zero, sub_self, norm_zero]
    positivity
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hden_pos : 0 < (k : ℝ) * (q : ℝ) * (X : ℝ) ^ (k - 1) := by positivity
  have hβ_mul : |β| * ((k : ℝ) * (q : ℝ) * (X : ℝ) ^ (k - 1)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hβ hden_pos.le).trans_eq (by field_simp [hden_pos.ne'])
  have hosc_eq : ∀ r : ℕ, (q : ℂ)⁻¹ * weylOscIntegral k X β =
      ∫ x in (-(r : ℝ) / (q : ℝ))..(((X : ℝ) - r) / (q : ℝ)),
        stdExp (β * ((q : ℝ) * x + r) ^ k) := fun r ↦ by
    rw [weylOscIntegral_def,
      intervalIntegral.integral_comp_mul_add (fun y : ℝ ↦ stdExp (β * y ^ k)) hq_ne (r : ℝ),
      show (q : ℝ) * (-(r : ℝ) / (q : ℝ)) + (r : ℝ) = 0 by field_simp [hq_ne]; ring,
      show (q : ℝ) * (((X : ℝ) - r) / (q : ℝ)) + (r : ℝ) = (X : ℝ) by field_simp [hq_ne]; ring,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [weylSum_eq_sum_residue_Ioc hq a β, completeModSum_def,
    show (q : ℂ)⁻¹ * (∑ r ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q)) *
      weylOscIntegral k X β = ∑ r ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ((q : ℂ)⁻¹ * weylOscIntegral k X β) by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun r _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]))
  rw [hosc_eq r, ← mul_sub, norm_mul, norm_stdExp, one_mul]
  set A : ℝ := -(r : ℝ) / (q : ℝ); set B : ℝ := ((X : ℝ) - r) / (q : ℝ)
  have hAB : A ≤ B := div_le_div_of_nonneg_right (by linarith) hq_pos.le
  let g : ℝ → ℝ := fun x ↦ β * ((q : ℝ) * x + r) ^ k
  let g' : ℝ → ℝ := fun x ↦ β * (k : ℝ) * (q : ℝ) * ((q : ℝ) * x + r) ^ (k - 1)
  have hlin : ∀ x ∈ Set.Icc A B, 0 ≤ (q : ℝ) * x + r ∧ (q : ℝ) * x + r ≤ X := fun x hx ↦
    ⟨by linarith [(div_le_iff₀ hq_pos).mp hx.1], by linarith [(le_div_iff₀ hq_pos).mp hx.2]⟩
  have hg_deriv : ∀ x ∈ Set.Icc A B, HasDerivAt g (g' x) x := fun x _ ↦
    (((by simpa using ((hasDerivAt_id x).const_mul (q : ℝ)).add_const (r : ℝ) :
      HasDerivAt (fun t : ℝ ↦ (q : ℝ) * t + r) (q : ℝ) x).pow k).const_mul β).congr_deriv
      (by dsimp [g']; ring)
  have hg'_cont : ContinuousOn g' (Set.Icc A B) := by dsimp [g']; fun_prop
  have hpow_bd : ∀ x ∈ Set.Icc A B,
      |β| * (k : ℝ) * (q : ℝ) * ((q : ℝ) * x + r) ^ (k - 1) ≤ 1 / 2 := fun x hx ↦ by
    obtain ⟨hl, hu⟩ := hlin x hx
    calc |β| * (k : ℝ) * (q : ℝ) * ((q : ℝ) * x + r) ^ (k - 1)
        ≤ |β| * (k : ℝ) * (q : ℝ) * (X : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu (k - 1)) (by positivity)
      _ = |β| * ((k : ℝ) * (q : ℝ) * (X : ℝ) ^ (k - 1)) := by ring
      _ ≤ 1 / 2 := hβ_mul
  rcases le_total 0 β with hβ0 | hβ0
  · refine norm_sum_Ioc_stdExp_sub_integral_le hAB hg_deriv hg'_cont
      (fun x hx ↦ ⟨by dsimp [g']; have := (hlin x hx).1; positivity,
        by simpa [g', abs_of_nonneg hβ0] using hpow_bd x hx⟩)
      (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hlin x hx).1 (by nlinarith) (k - 1)) (by positivity))
  · have hnegβ : 0 ≤ -β := neg_nonneg.mpr hβ0
    refine norm_sum_Ioc_stdExp_sub_integral_le_of_antitoneOn hAB hg_deriv hg'_cont
      (fun x hx ↦ by
        have h1 := hpow_bd x hx; rw [abs_of_nonpos hβ0] at h1
        have hnn : 0 ≤ (-β) * (k : ℝ) * (q : ℝ) * ((q : ℝ) * x + r) ^ (k - 1) := by
          have := (hlin x hx).1; positivity
        dsimp [g']; exact ⟨by linarith, by linarith⟩)
      (fun x hx y hy hxy ↦ by
        have h1 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hlin x hx).1 (show (q : ℝ) * x + r ≤ (q : ℝ) * y + r by nlinarith)
            (k - 1)) (show 0 ≤ (-β) * (k : ℝ) * (q : ℝ) by positivity)
        dsimp [g']; linarith)

/-- Major-arc Weyl sum approximation with $O(q)$ error: there exists an absolute constant $C > 0$
such that for all $k \ge 2$, $q \ge 1$, $X \in \mathbb{N}$, $a \in \mathbb{Z}$, and
$|\beta| \le (2 k q X^{k - 1})^{-1}$,
$$\Bigl|f_k\Bigl(\frac{a}{q} + \beta; X\Bigr) - q^{-1} S_k(q, a)\, v_k(\beta; X)\Bigr| \le C q.$$ -/
theorem exists_weylSum_major_approx_const :
    ∃ C > 0, ∀ {k X q : ℕ} {a : ℤ} {β : ℝ},
      2 ≤ k → 1 ≤ q → |β| ≤ 1 / (2 * (k : ℝ) * (q : ℝ) * (X : ℝ) ^ (k - 1)) →
        ‖weylSum k X ((a : ℝ) / q + β) -
          (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k X β‖ ≤ C * (q : ℝ) :=
  ⟨4, by norm_num, fun hk hq hβ ↦ norm_weylSum_sub_major_approx_le_of_le hk hq hβ⟩

/-- Non-vacuity witness for van der Corput's sum-to-integral bound: the curved quadratic phase
$g(x) = x^2 / 4$ on $[0, 1]$ satisfies $0 \le g'(x) = x / 2 \le 1/2$ and $g''(x) = 1/2 \ge 0$, so
its exponential sum differs from $\int_0^1 e(x^2 / 4)\, dx$ by at most $4$. -/
theorem norm_sum_Icc_stdExp_sq_div_four_sub_integral_le :
    ‖(∑ n ∈ Finset.Icc ⌈(0 : ℝ)⌉ ⌊(1 : ℝ)⌋, stdExp (((n : ℝ) ^ 2) / 4)) -
      ∫ x in (0 : ℝ)..1, stdExp (x ^ 2 / 4)‖ ≤ 4 := by
  refine norm_sum_Icc_stdExp_sub_integral_le_of_twice_deriv (g := fun x : ℝ ↦ x ^ 2 / 4)
    (g' := fun x ↦ x / 2) (g'' := fun _ ↦ 1 / 2) zero_le_one fun x hx ↦ ?_
  refine ⟨?_, ?_, by linarith [hx.1], by linarith [hx.2], by norm_num⟩
  · exact ((hasDerivAt_pow 2 x).div_const (4 : ℝ)).congr_deriv (by ring)
  · simpa using (hasDerivAt_id x).div_const (2 : ℝ)

/-- Non-vacuity witness for the $O(q)$ major-arc Weyl sum approximation at $k = 2$, $X = 4$,
$q = 3$, $a = 1$, and $\beta = 1 / 48$. -/
theorem norm_weylSum_two_four_three_sub_major_approx_le :
    ‖weylSum 2 4 ((1 : ℝ) / 3 + 1 / 48) -
      (3 : ℂ)⁻¹ * completeModSum 2 3 1 * weylOscIntegral 2 4 (1 / 48)‖ ≤ 12 := by
  have h := norm_weylSum_sub_major_approx_le_of_le (k := 2) (X := 4) (q := 3) (a := 1)
    (β := 1 / 48) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Int.cast_one, Nat.cast_ofNat] using h.trans (by norm_num)

end MajorArcWeyl

end CircleMethod
