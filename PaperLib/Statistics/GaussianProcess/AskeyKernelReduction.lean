module

public import PaperLib.Statistics.GaussianProcess.CompactlySupportedCorrelation

import PaperLib.Statistics.GaussianProcess.EuclidHat
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Askey Kernel Reduction and Odd-Dimension Membership

This module establishes the Euclid's-hat scale-mixture reduction criterion for critical-exponent
Askey correlations and solves the odd-dimension case $d = 2m + 1$:

1. `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_of_kernel_rep`: reduces
   `askeyCorrelation 1 (((d : ℝ) + 1) / 2) ∈ Φ_d` ($d \ge 2$) to a nonnegative kernel identity
   $$(1 - \sqrt{z})^{(d-1)/2} = c_d (1 - z)^{(d-1)/2} + \int_z^1 (y - z)^{(d-1)/2} g_d(y)\,dy$$
   on $(0, 1)$ with $c_d \ge 0$, $g_d \ge 0$ continuous on $(0, 1)$, and $s^{d+1} g_d(s^2)$
   integrable on $(0, 1)$.
2. `ProbabilityTheory.isIsotropicCorrelation_askeyCorrelation_odd`: establishes
   `askeyCorrelation a ((m : ℝ) + 1) ∈ Φ_{2m + 1}` for all $m \in \mathbb{N}$ and $a > 0$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

section Helpers

private lemma contDiffAt_rpow_const_of_ne {p x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ t ^ p) x :=
  contDiffAt_id.rpow_const_of_ne hx

private lemma continuousOn_iteratedDeriv_of_contDiffOn {n k : ℕ} {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hkn : k ≤ n) (hcd : ContDiffOn ℝ n f U) :
    ContinuousOn (iteratedDeriv k f) U := by
  have hwithin : ContinuousOn (iteratedDerivWithin k f U) U :=
    hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hkn) hU.uniqueDiffOn
  exact hwithin.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen hU hx).symm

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

private lemma iteratedDeriv_one_sub_pow (n m : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ m) x =
      if n ≤ m then (-1 : ℝ) ^ n * (m.descFactorial n : ℝ) * (1 - x) ^ (m - n) else 0 := by
  induction n generalizing m x with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero =>
      have hnot : ¬ (n + 1 ≤ 0) := by omega
      simp only [pow_zero, hnot, ↓reduceIte]
      have hderiv : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) * (1 : ℝ) := by
        ext t; simp [deriv_const]
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, zero_mul]
    | succ m =>
      have hderiv : deriv (fun t : ℝ ↦ (1 - t) ^ (m + 1)) =
          fun t : ℝ ↦ -((m + 1 : ℕ) : ℝ) * (1 - t) ^ m := by
        ext t
        have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have hpow := (hasDerivAt_pow (m + 1) (1 - t)).comp t hsub
        refine (hpow.congr_deriv ?_).deriv
        push_cast; ring
      have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t) ^ m) x :=
        ((contDiff_const.sub contDiff_id).pow m).contDiffAt
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul (-((m + 1 : ℕ) : ℝ)) hcd, ih m x]
      by_cases hnm : n ≤ m
      · have hsucc : n + 1 ≤ m + 1 := Nat.succ_le_succ hnm
        simp only [hnm, hsucc, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
        have hdesc : ((m + 1).descFactorial (n + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.descFactorial n : ℝ) := by
          exact_mod_cast Nat.succ_descFactorial_succ m n
        rw [hdesc, pow_succ]
        ring
      · have hnot : ¬ (n + 1 ≤ m + 1) := fun h ↦ hnm (Nat.succ_le_succ_iff.mp h)
        simp [hnm, hnot]

private lemma intervalIntegral_triangle_swap {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → ℝ}
    (hint : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b)))) :
    (∫ s in a..b, ∫ v in a..s, K s v) = ∫ v in a..b, ∫ s in v..b, K s v := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry F) hint
  have hrow_ae : ∀ᵐ s ∂μ, Integrable (fun v : ℝ ↦ F (s, v)) μ :=
    (MeasureTheory.integrable_prod_iff hint.aestronglyMeasurable).mp hint |>.1
  have hcol_ae : ∀ᵐ v ∂μ, Integrable (fun s : ℝ ↦ F (s, v)) μ :=
    (MeasureTheory.integrable_prod_iff' hint.aestronglyMeasurable).mp hint |>.1
  have hlhs_eq :
      (∫ s in a..b, ∫ v in a..s, K s v) = ∫ s : ℝ, (∫ v : ℝ, F (s, v) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hrow_ae, ae_restrict_mem measurableSet_Ioo] with s hs_int hs_mem
    have has : a ≤ s := hs_mem.1.le
    have hsb : s ≤ b := hs_mem.2.le
    have hIoo : IntegrableOn (fun v : ℝ ↦ F (s, v)) (Set.Ioo a b) volume := hs_int
    have hint_as : IntervalIntegrable (fun v : ℝ ↦ F (s, v)) volume a s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le has).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_right hsb))
    have hint_sb : IntervalIntegrable (fun v : ℝ ↦ F (s, v)) volume s b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_left has))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_as hint_sb
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hadd
    have hleft : (∫ v in a..s, F (s, v)) = ∫ v in a..s, K s v := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with v hv
      rw [Set.uIoc_of_le has] at hv
      simp [F, hv.2]
    have hright : (∫ v in s..b, F (s, v)) = 0 := by
      have hcongr : (∫ v in s..b, F (s, v)) = ∫ _ in s..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with v hv
        rw [Set.uIoc_of_le hsb] at hv
        simp [F, not_le.mpr hv.1]
      rw [hcongr, intervalIntegral.integral_zero]
    change (∫ v in a..s, K s v) = ∫ v in Set.Ioo a b, F (s, v)
    rw [← hadd, hleft, hright, add_zero]
  have hrhs_eq :
      (∫ v in a..b, ∫ s in v..b, K s v) = ∫ v : ℝ, (∫ s : ℝ, F (s, v) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hcol_ae, ae_restrict_mem measurableSet_Ioo] with v hv_int hv_mem
    have hav : a ≤ v := hv_mem.1.le
    have hvb : v ≤ b := hv_mem.2.le
    have hIoo : IntegrableOn (fun s : ℝ ↦ F (s, v)) (Set.Ioo a b) volume := hv_int
    have hint_av : IntervalIntegrable (fun s : ℝ ↦ F (s, v)) volume a v :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hav).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_right hvb))
    have hint_vb : IntervalIntegrable (fun s : ℝ ↦ F (s, v)) volume v b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hvb).mpr
        (hIoo.mono_set (Set.Ioo_subset_Ioo_left hav))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_av hint_vb
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hadd
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ v := ae_iff.mpr (by simp)
    have hleft : (∫ s in a..v, F (s, v)) = 0 := by
      have hcongr : (∫ s in a..v, F (s, v)) = ∫ _ in a..v, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with s hne_s hs
        rw [Set.uIoc_of_le hav] at hs
        have hlt : s < v := lt_of_le_of_ne hs.2 hne_s
        simp [F, not_le.mpr hlt]
      rw [hcongr, intervalIntegral.integral_zero]
    have hright : (∫ s in v..b, F (s, v)) = ∫ s in v..b, K s v := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le hvb] at hs
      simp [F, hs.1.le]
    change (∫ s in v..b, K s v) = ∫ s in Set.Ioo a b, F (s, v)
    rw [← hadd, hleft, zero_add, hright]
  exact hlhs_eq.trans (hswap.trans hrhs_eq.symm)

private lemma integrable_triangle_of_bound_left {a b : ℝ} {K : ℝ → ℝ → ℝ}
    {B : ℝ → ℝ} (hmeas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))))
    (hB_int : IntegrableOn B (Set.Ioo a b) volume)
    (hbd : ∀ s ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, v ≤ s → ‖K s v‖ ≤ B s) :
    Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0)
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hB_prod : Integrable (fun p : ℝ × ℝ ↦ B p.1) (μ.prod μ) := by
    have hB_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ B p.1) (μ.prod μ) :=
      hB_int.aestronglyMeasurable.comp_fst
    refine (MeasureTheory.integrable_prod_iff hB_meas).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun s ↦ integrable_const (B s)
    · have heq : (fun s : ℝ ↦ ∫ _ : ℝ, ‖B s‖ ∂μ) = fun s : ℝ ↦ μ.real Set.univ * ‖B s‖ := by
        ext s; simp [integral_const, smul_eq_mul]
      rw [heq]
      exact hB_int.norm.const_mul (μ.real Set.univ)
  have hind_eq : (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0) =
      ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (Function.uncurry K) := by
    ext p; simp [Set.indicator_apply, Function.uncurry]
  have hind_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0) (μ.prod μ) := by
    rw [hind_eq]
    exact hmeas.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  refine hB_prod.mono' hind_meas ?_
  have hae_mem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Set.Ioo a b ×ˢ Set.Ioo a b := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  filter_upwards [hae_mem] with p hp
  by_cases hle : p.2 ≤ p.1
  · simp only [hle, ↓reduceIte]
    exact hbd p.1 hp.1 p.2 hp.2 hle
  · simp only [hle, ↓reduceIte, norm_zero]
    exact le_trans (norm_nonneg _) (hbd p.1 hp.1 p.1 hp.1 le_rfl)

end Helpers

namespace ProbabilityTheory

section ScaleMixtureReduction

private lemma euclidHatNormConst_pos' (d : ℕ) :
    0 < ∫ u : ℝ in (0 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  have hpos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  have hIcc : IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2))
      (Set.Icc (0 : ℝ) 1) volume := by
    have hIoo := TauCeti.integrableOn_Ioo_one_sub_sq_rpow hpos
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (-1 : ℝ) 1 :=
      Set.Ioo_subset_Ioo (by norm_num) le_rfl
    exact ((hIoo.mono_set hsub).congr_fun
      (fun u _ ↦ by congr 1; ring) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hIcc
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) volume 0 (1 / 2) :=
    hIcc.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2))
      volume (1 / 2) 1 :=
    hIcc.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2))
      (Set.Icc 0 (1 / 2)) := by
    refine (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun u hu ↦ Or.inl ?_
    change 1 - u ^ 2 ≠ 0
    nlinarith [hu.1, hu.2]
  have hpos_left : 0 < ∫ u : ℝ in (0 : ℝ)..(1 / 2), (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    refine intervalIntegral.integral_pos (by norm_num) hcont (fun u hu ↦ ?_)
      ⟨(0 : ℝ), ⟨le_rfl, by norm_num⟩, by simp⟩
    exact Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hu.1, hu.2])) _
  have hnonneg_right : 0 ≤ ∫ u : ℝ in (1 / 2 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
    exact Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hu.1, hu.2])) _
  linarith

/-- **Scale-mixture reduction for critical-exponent Askey correlations**: for $d \ge 2$,
`askeyCorrelation 1 (((d : ℝ) + 1) / 2)` belongs to $\Phi_d$ whenever
$(1 - \sqrt{z})^{(d-1)/2} = c_d (1 - z)^{(d-1)/2} + \int_z^1 (y - z)^{(d-1)/2} g_d(y)\,dy$ on
$(0, 1)$ with $c_d \ge 0$, $g_d \ge 0$ continuous on $(0, 1)$, and $s^{d+1} g_d(s^2)$ integrable on
$(0, 1)$. -/
theorem isIsotropicCorrelation_askeyCorrelation_of_kernel_rep
    {d : ℕ} (hd : 2 ≤ d) (c_d : ℝ) (hc_d : 0 ≤ c_d) (g_d : ℝ → ℝ)
    (hg_nonneg : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g_d y)
    (hg_cont : ContinuousOn g_d (Set.Ioo (0 : ℝ) 1))
    (hw_int : IntegrableOn (fun s : ℝ ↦ s ^ (d + 1) * g_d (s ^ 2)) (Set.Ioo (0 : ℝ) 1) volume)
    (hker : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (1 - Real.sqrt z) ^ (((d : ℝ) - 1) / 2) =
        c_d * (1 - z) ^ (((d : ℝ) - 1) / 2) +
          ∫ y : ℝ in z..1, (y - z) ^ (((d : ℝ) - 1) / 2) * g_d y) :
    IsIsotropicCorrelation d (askeyCorrelation 1 (((d : ℝ) + 1) / 2)) := by
  let τ : ℝ := ((d : ℝ) + 1) / 2
  have hτ_pos : 0 < τ := by positivity
  let Id : ℝ := ∫ u : ℝ in (0 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)
  have hId_pos : 0 < Id := euclidHatNormConst_pos' d
  let c₀ : ℝ := τ * Id * c_d
  have hc₀ : 0 ≤ c₀ := by positivity
  let w : ℝ → ℝ := fun s ↦ ((d : ℝ) + 1) * Id * (s ^ (d + 1) * g_d (s ^ 2))
  have hw_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w s := fun s hs ↦ by
    have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hs.1.le _) (hg_nonneg _ hs2))
  have hw_int' : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume :=
    hw_int.const_mul (((d : ℝ) + 1) * Id)
  refine isIsotropicCorrelation_euclidHat_scaleMixture
    (continuousOn_askeyCorrelation 1 hτ_pos)
    (askeyCorrelation_zero 1 τ) hc₀ hw_nonneg hw_int' fun r hr ↦ ?_
  have hpos_r_rep : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      askeyCorrelation 1 τ x =
        c₀ * euclidHatCorrelation d 1 x +
          ∫ s : ℝ in Set.Ioo (0 : ℝ) 1, euclidHatCorrelation d 1 (x / s) * w s := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    rw [askeyCorrelation_of_mem_Icc zero_lt_one τ ⟨hx0.le, hx1.le⟩, div_one]
    have hhat_x : c₀ * euclidHatCorrelation d 1 x =
        τ * ∫ v : ℝ in x..1, c_d * (1 - v ^ 2) ^ (((d : ℝ) - 1) / 2) := by
      rw [euclidHatCorrelation_of_mem_Icc d ⟨hx0.le, hx1.le⟩, div_one,
        intervalIntegral.integral_const_mul]
      change τ * Id * c_d * ((∫ u : ℝ in x..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) / Id) = _
      field_simp [hId_pos.ne']
    have hhat_div (s : ℝ) (hs : s ∈ Set.Ioo x 1) :
        euclidHatCorrelation d 1 (x / s) * w s =
          ((d : ℝ) + 1) * s * g_d (s ^ 2) *
            ∫ v : ℝ in x..s, (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2) := by
      have hs0 : 0 < s := lt_trans hx0 hs.1
      have hxs : x / s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx0.le hs0.le, (div_le_one hs0).mpr hs.1.le⟩
      rw [euclidHatCorrelation_of_mem_Icc d hxs, div_one]
      have hsub := intervalIntegral.integral_comp_div
        (fun u : ℝ ↦ (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) hs0.ne' (a := x) (b := s)
      rw [div_self hs0.ne', smul_eq_mul] at hsub
      have hint_eq : (∫ u : ℝ in (x / s)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) =
          s⁻¹ * ∫ v : ℝ in x..s, (1 - (v / s) ^ 2) ^ (((d : ℝ) - 1) / 2) := by
        rw [hsub, inv_mul_cancel_left₀ hs0.ne']
      have hcongr_v : (∫ v : ℝ in x..s, (1 - (v / s) ^ 2) ^ (((d : ℝ) - 1) / 2)) =
          s ^ (-((d : ℝ) - 1)) * ∫ v : ℝ in x..s, (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le hs.1.le] at hv
        have hfac : 1 - (v / s) ^ 2 = (s ^ 2)⁻¹ * (s ^ 2 - v ^ 2) := by
          field_simp [hs0.ne']
        have hnn : 0 ≤ s ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2, hx0]
        rw [hfac, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg s)) hnn, Real.inv_rpow (sq_nonneg s),
          ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_neg hs0.le]
        congr 2
        push_cast
        ring
      have hspow : s⁻¹ * s ^ (-((d : ℝ) - 1)) * s ^ (d + 1) = s := by
        rw [← Real.rpow_neg_one s, ← Real.rpow_natCast s (d + 1),
          ← Real.rpow_add hs0, ← Real.rpow_add hs0]
        have hexp : (-1 : ℝ) + -((d : ℝ) - 1) + ((d + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hexp, Real.rpow_one]
      change ((∫ u : ℝ in (x / s)..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)) / Id) * w s = _
      rw [hint_eq, hcongr_v]
      dsimp only [w]
      calc (s⁻¹ * (s ^ (-((d : ℝ) - 1)) * ∫ v : ℝ in x..s, (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2)) /
            Id) * (((d : ℝ) + 1) * Id * (s ^ (d + 1) * g_d (s ^ 2)))
          = ((d : ℝ) + 1) * (s⁻¹ * s ^ (-((d : ℝ) - 1)) * s ^ (d + 1)) * g_d (s ^ 2) *
              (Id / Id) * ∫ v : ℝ in x..s, (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2) := by ring
        _ = ((d : ℝ) + 1) * s * g_d (s ^ 2) *
              ∫ v : ℝ in x..s, (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2) := by
            rw [hspow, div_self hId_pos.ne', mul_one]
    let K : ℝ → ℝ → ℝ := fun s v ↦
      ((d : ℝ) + 1) * s * g_d (s ^ 2) * (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2)
    have hK_int : Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K p.1 p.2 else 0)
        ((volume.restrict (Set.Ioo x 1)).prod (volume.restrict (Set.Ioo x 1))) := by
      have hsub_oo : Set.Ioo x 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_left hx0.le
      have hsg_int : IntegrableOn (fun s : ℝ ↦ s * g_d (s ^ 2)) (Set.Ioo x 1) volume := by
        have hcont_s : ContinuousOn (fun s : ℝ ↦ s * g_d (s ^ 2)) (Set.Ioo x 1) := by
          refine continuousOn_id.mul
            (hg_cont.comp (continuous_pow 2).continuousOn fun s hs ↦ ?_)
          exact ⟨sq_pos_of_pos (lt_trans hx0 hs.1), by nlinarith [hs.1, hs.2, hx0]⟩
        refine (hw_int.mono_set hsub_oo).const_mul (x ^ (-(d : ℝ))) |>.mono'
          (hcont_s.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_pos : 0 < s := lt_trans hx0 hs.1
        have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs_pos, by nlinarith [hs.1, hs.2]⟩
        have hg_nn : 0 ≤ g_d (s ^ 2) := hg_nonneg _ hs2
        rw [Real.norm_of_nonneg (mul_nonneg hs_pos.le hg_nn)]
        have hpow_le : x ^ (d : ℝ) ≤ s ^ (d : ℝ) :=
          Real.rpow_le_rpow hx0.le hs.1.le (Nat.cast_nonneg d)
        have hinv_le : s ^ (-(d : ℝ)) ≤ x ^ (-(d : ℝ)) := by
          rw [Real.rpow_neg hs_pos.le, Real.rpow_neg hx0.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hx0 d) hpow_le
        have hmul_eq : s * g_d (s ^ 2) = s ^ (-(d : ℝ)) * (s ^ (d + 1) * g_d (s ^ 2)) := by
          rw [← Real.rpow_natCast s (d + 1), ← mul_assoc, ← Real.rpow_add hs_pos]
          congr 2; push_cast; ring_nf; rw [Real.rpow_one]
        rw [hmul_eq]
        exact mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (pow_nonneg hs_pos.le _) hg_nn)
      have hK_meas : AEStronglyMeasurable (Function.uncurry K)
          ((volume.restrict (Set.Ioo x 1)).prod (volume.restrict (Set.Ioo x 1))) := by
        have hcont_K : ContinuousOn (Function.uncurry K) (Set.Ioo x 1 ×ˢ Set.Ioo x 1) := by
          have hcont_g : ContinuousOn (fun p : ℝ × ℝ ↦ g_d (p.1 ^ 2))
              (Set.Ioo x 1 ×ˢ Set.Ioo x 1) :=
            hg_cont.comp ((continuous_pow 2).comp continuous_fst).continuousOn fun p hp ↦
              ⟨sq_pos_of_pos (lt_trans hx0 hp.1.1), by nlinarith [hp.1.1, hp.1.2]⟩
          have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have hcont_r : ContinuousOn
              (fun p : ℝ × ℝ ↦ (p.1 ^ 2 - p.2 ^ 2) ^ (((d : ℝ) - 1) / 2))
              (Set.Ioo x 1 ×ˢ Set.Ioo x 1) :=
            (((continuous_pow 2).comp continuous_fst).sub
              ((continuous_pow 2).comp continuous_snd)).continuousOn.rpow_const
                fun _ _ ↦ Or.inr (by linarith)
          exact ((continuousOn_const.mul continuousOn_fst).mul hcont_g).mul hcont_r
        rw [Measure.prod_restrict]
        exact hcont_K.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      refine integrable_triangle_of_bound_left hK_meas (hsg_int.const_mul ((d : ℝ) + 1))
        fun s hs v hv hvs ↦ ?_
      have hs_pos : 0 < s := lt_trans hx0 hs.1
      have hs2 : s ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs_pos, by nlinarith [hs.1, hs.2]⟩
      have hv_pos : 0 < v := lt_trans hx0 hv.1
      have hdiff_nn : 0 ≤ s ^ 2 - v ^ 2 := by nlinarith [hvs, hv_pos, hs_pos]
      have hdiff_le1 : s ^ 2 - v ^ 2 ≤ 1 := by nlinarith [hs.2, sq_nonneg v]
      have hexp_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hrpow_le1 : (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2) ≤ 1 :=
        Real.rpow_le_one hdiff_nn hdiff_le1 hexp_nn
      dsimp only [K]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hs_pos.le)
        (hg_nonneg _ hs2)) (Real.rpow_nonneg hdiff_nn _))]
      calc ((d : ℝ) + 1) * s * g_d (s ^ 2) * (s ^ 2 - v ^ 2) ^ (((d : ℝ) - 1) / 2)
          ≤ ((d : ℝ) + 1) * s * g_d (s ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le1
              (mul_nonneg (mul_nonneg (by positivity) hs_pos.le) (hg_nonneg _ hs2))
        _ = ((d : ℝ) + 1) * (s * g_d (s ^ 2)) := by ring
    have hint_w_prod : IntegrableOn
        (fun s : ℝ ↦ euclidHatCorrelation d 1 (x / s) * w s)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hhat_cont : ContinuousOn
          (fun s : ℝ ↦ euclidHatCorrelation d 1 (x / s))
          (Set.Ioo (0 : ℝ) 1) :=
        (continuousOn_euclidHatCorrelation d zero_lt_one).comp
          (continuousOn_const.div continuousOn_id fun s hs ↦ hs.1.ne')
          fun s hs ↦ div_nonneg hx0.le hs.1.le
      refine hw_int'.mono' ((hhat_cont.aestronglyMeasurable measurableSet_Ioo).mul
        hw_int'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (euclidHatCorrelation_nonneg d zero_lt_one _),
        abs_of_nonneg (hw_nonneg s hs)]
      exact mul_le_of_le_one_left (hw_nonneg s hs)
        (euclidHatCorrelation_le_one d zero_lt_one _)
    have hint_0x : IntervalIntegrable
        (fun s : ℝ ↦ euclidHatCorrelation d 1 (x / s) * w s) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx0.le).mpr
        (hint_w_prod.mono_set (Set.Ioo_subset_Ioo_right hx1.le))
    have hint_x1 : IntervalIntegrable
        (fun s : ℝ ↦ euclidHatCorrelation d 1 (x / s) * w s) volume x 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx1.le).mpr
        (hint_w_prod.mono_set (Set.Ioo_subset_Ioo_left hx0.le))
    have hsplit_w :
        (∫ s : ℝ in Set.Ioo (0 : ℝ) 1,
          euclidHatCorrelation d 1 (x / s) * w s) =
          ∫ s in x..1, ∫ v in x..s, K s v := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_add_adjacent_intervals hint_0x hint_x1]
      have h0x_zero :
          (∫ s in (0 : ℝ)..x, euclidHatCorrelation d 1 (x / s) * w s) = 0 := by
        have hcongr :
            (∫ s in (0 : ℝ)..x, euclidHatCorrelation d 1 (x / s) * w s) =
              ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [Set.uIoc_of_le hx0.le] at hs
          have hge : 1 ≤ x / s := (one_le_div hs.1).mpr hs.2
          rw [euclidHatCorrelation_of_ge d zero_lt_one hge, zero_mul]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [h0x_zero, zero_add]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_s : ∀ᵐ s : ℝ ∂volume, s ≠ x ∧ s ≠ 1 :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [hae_s] with s ⟨hnex, hne1⟩ hs
      rw [Set.uIoc_of_le hx1.le] at hs
      have hs_Ioo : s ∈ Set.Ioo x 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hne1⟩
      rw [hhat_div s hs_Ioo, ← intervalIntegral.integral_const_mul]
    rw [hsplit_w, intervalIntegral_triangle_swap hx1.le hK_int]
    have hinner_v :
        (∫ v in x..1, ∫ s in v..1, K s v) =
          τ * ∫ v in x..1, ∫ y in (v ^ 2)..1, (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_v : ∀ᵐ v : ℝ ∂volume, v ≠ x ∧ v ≠ 1 :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [hae_v] with v ⟨_, _⟩ hv
      rw [Set.uIoc_of_le hx1.le] at hv
      have hv0 : 0 ≤ v := le_trans hx0.le hv.1.le
      have hsq_eq := TauCeti.intervalIntegral.integral_comp_sq_mul hv0 zero_le_one
        (fun y : ℝ ↦ (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y)
      rw [one_pow] at hsq_eq
      rw [← hsq_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [K, τ]
      ring
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hint_cd : IntervalIntegrable (fun v : ℝ ↦ c_d * (1 - v ^ 2) ^ (((d : ℝ) - 1) / 2))
        volume x 1 := by
      have hcont : ContinuousOn (fun v : ℝ ↦ c_d * (1 - v ^ 2) ^ (((d : ℝ) - 1) / 2))
          (Set.Icc x 1) :=
        continuousOn_const.mul ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (by linarith))
      exact hcont.intervalIntegrable_of_Icc hx1.le
    have hint_y : IntervalIntegrable
        (fun v : ℝ ↦ ∫ y in (v ^ 2)..1, (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y) volume x 1 := by
      have hcol_int : Integrable (fun v : ℝ ↦ ∫ s : ℝ,
          (if v ≤ s then K s v else 0) ∂(volume.restrict (Set.Ioo x 1)))
          (volume.restrict (Set.Ioo x 1)) := hK_int.integral_prod_right
      have hcol_ae :=
        (MeasureTheory.integrable_prod_iff' hK_int.aestronglyMeasurable).mp hK_int |>.1
      have hcongr_v : IntegrableOn
          (fun v : ℝ ↦ τ * ∫ y in (v ^ 2)..1, (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y)
          (Set.Ioo x 1) volume := by
        refine hcol_int.congr ?_
        filter_upwards [hcol_ae, ae_restrict_mem measurableSet_Ioo] with v hv_int hv
        have hv0 : 0 ≤ v := le_trans hx0.le hv.1.le
        have hvb : v ≤ 1 := hv.2.le
        have hv_Ioo : IntegrableOn (fun s : ℝ ↦ if v ≤ s then K s v else 0)
            (Set.Ioo x 1) volume := hv_int
        have hv_av : IntervalIntegrable (fun s : ℝ ↦ if v ≤ s then K s v else 0) volume x v :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1.le).mpr
            (hv_Ioo.mono_set (Set.Ioo_subset_Ioo_right hvb))
        have hv_vb : IntervalIntegrable (fun s : ℝ ↦ if v ≤ s then K s v else 0) volume v 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hvb).mpr
            (hv_Ioo.mono_set (Set.Ioo_subset_Ioo_left hv.1.le))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hv_av hv_vb
        rw [intervalIntegral.integral_of_le hx1.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo] at hadd
        have hne : ∀ᵐ s : ℝ ∂volume, s ≠ v := ae_iff.mpr (by simp)
        have hleft : (∫ s in x..v, if v ≤ s then K s v else 0) = 0 := by
          have h0 : (∫ s in x..v, if v ≤ s then K s v else 0) = ∫ _ in x..v, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [hne] with s hnes hs
            rw [Set.uIoc_of_le hv.1.le] at hs
            simp [not_le.mpr (lt_of_le_of_ne hs.2 hnes)]
          rw [h0, intervalIntegral.integral_zero]
        have hright : (∫ s in v..1, if v ≤ s then K s v else 0) = ∫ s in v..1, K s v := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [Set.uIoc_of_le hvb] at hs
          simp [hs.1.le]
        have hsq := TauCeti.intervalIntegral.integral_comp_sq_mul hv0 zero_le_one
          (fun y : ℝ ↦ (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y)
        rw [one_pow] at hsq
        have hKeq : (∫ s in v..1, K s v) =
            τ * ∫ y in (v ^ 2)..1, (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y := by
          rw [← hsq, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          dsimp only [K, τ]; ring
        change (∫ s in Set.Ioo x 1, if v ≤ s then K s v else 0) = _
        rw [← hadd, hleft, zero_add, hright, hKeq]
      have hcongr_v' : IntegrableOn
          (fun v : ℝ ↦ τ⁻¹ * (τ *
            ∫ y in (v ^ 2)..1, (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y))
          (Set.Ioo x 1) volume := hcongr_v.const_mul τ⁻¹
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx1.le).mpr
        (hcongr_v'.congr_fun
          (fun v _ ↦ by simp [inv_mul_cancel_left₀ hτ_pos.ne']) measurableSet_Ioo)
    rw [hhat_x, hinner_v, ← mul_add, ← intervalIntegral.integral_add hint_cd hint_y]
    have hker_v :
        (∫ v in x..1, (c_d * (1 - v ^ 2) ^ (((d : ℝ) - 1) / 2) +
            ∫ y in (v ^ 2)..1, (y - v ^ 2) ^ (((d : ℝ) - 1) / 2) * g_d y)) =
          ∫ v in x..1, (1 - v) ^ (((d : ℝ) - 1) / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae_v : ∀ᵐ v : ℝ ∂volume, v ≠ x ∧ v ≠ 1 :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [hae_v] with v ⟨_, hne1⟩ hv
      rw [Set.uIoc_of_le hx1.le] at hv
      have hv0 : 0 < v := lt_trans hx0 hv.1
      have hv1 : v < 1 := lt_of_le_of_ne hv.2 hne1
      have hv2 : v ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hv0, by nlinarith⟩
      have hk := (hker (v ^ 2) hv2).symm
      rwa [Real.sqrt_sq hv0.le] at hk
    rw [hker_v]
    have hderiv_v : ∀ v ∈ Set.uIcc x 1,
        HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ τ) (τ * (1 - v) ^ (((d : ℝ) - 1) / 2)) v := by
      intro v _
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
      have hτ1 : 1 ≤ τ := by dsimp [τ]; linarith
      have hpow := (Real.hasDerivAt_rpow_const (p := τ) (Or.inr hτ1)).comp v hsub
      refine hpow.neg.congr_deriv ?_
      have hexp : τ - 1 = ((d : ℝ) - 1) / 2 := by dsimp [τ]; ring
      rw [hexp]
      ring
    have hint_rhs : IntervalIntegrable (fun v : ℝ ↦ τ * (1 - v) ^ (((d : ℝ) - 1) / 2))
        volume x 1 := by
      have hcont : ContinuousOn (fun v : ℝ ↦ τ * (1 - v) ^ (((d : ℝ) - 1) / 2)) (Set.Icc x 1) :=
        continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (by linarith))
      exact hcont.intervalIntegrable_of_Icc hx1.le
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hint_rhs]
    simp [Real.zero_rpow hτ_pos.ne']
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [askeyCorrelation_zero 1 τ]
    let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hseq_mem (k : ℕ) : seq k ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [seq]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith [show (0 : ℝ) ≤ k by positivity]
    have hseq_tend : Tendsto seq atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (.of_forall fun k ↦ (hseq_mem k).1)
      have ht0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (ht0.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
      simp [seq]; ring
    have hlhs_tend : Tendsto (fun k : ℕ ↦ askeyCorrelation 1 τ (seq k)) atTop (𝓝 1) := by
      have hc := (continuousOn_askeyCorrelation 1 hτ_pos).continuousWithinAt
        (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      have hct := hc.tendsto
      rw [askeyCorrelation_zero 1 τ] at hct
      exact hct.comp (hseq_tend.mono_right (nhdsWithin_mono 0 fun _ hx ↦ hx.le))
    have hc₀_tend : Tendsto (fun k : ℕ ↦ c₀ * euclidHatCorrelation d 1 (seq k))
        atTop (𝓝 (c₀ * euclidHatCorrelation d 1 0)) := by
      have hc := (continuousOn_euclidHatCorrelation d zero_lt_one).continuousWithinAt
        (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      exact (hc.tendsto.comp
        (hseq_tend.mono_right (nhdsWithin_mono 0 fun _ hx ↦ hx.le))).const_mul c₀
    have hint_tend : Tendsto (fun k : ℕ ↦
          ∫ s : ℝ in Set.Ioo (0 : ℝ) 1, euclidHatCorrelation d 1 (seq k / s) * w s)
        atTop (𝓝 (∫ s : ℝ in Set.Ioo (0 : ℝ) 1, euclidHatCorrelation d 1 (0 / s) * w s)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence w ?_ ?_ hw_int' ?_
      · refine Eventually.of_forall fun k ↦ ?_
        have hhat_cont : ContinuousOn
            (fun s : ℝ ↦ euclidHatCorrelation d 1 (seq k / s))
            (Set.Ioo (0 : ℝ) 1) :=
          (continuousOn_euclidHatCorrelation d zero_lt_one).comp
            (continuousOn_const.div continuousOn_id fun s hs ↦ hs.1.ne')
            fun s hs ↦ div_nonneg (hseq_mem k).1.le hs.1.le
        exact (hhat_cont.aestronglyMeasurable measurableSet_Ioo).mul hw_int'.aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (euclidHatCorrelation_nonneg d zero_lt_one _),
          abs_of_nonneg (hw_nonneg s hs)]
        exact mul_le_of_le_one_left (hw_nonneg s hs)
          (euclidHatCorrelation_le_one d zero_lt_one _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hdiv : Tendsto (fun k : ℕ ↦ seq k / s) atTop (𝓝[Set.Ici 0] (0 / s)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have ht0 : Tendsto seq atTop (𝓝 0) :=
              hseq_tend.mono_left le_rfl |>.mono_right nhdsWithin_le_nhds
            simpa [zero_div] using ht0.div_const s
          · exact Eventually.of_forall fun k ↦ div_nonneg (hseq_mem k).1.le hs.1.le
        have hc := (continuousOn_euclidHatCorrelation d zero_lt_one).continuousWithinAt
          (div_nonneg le_rfl hs.1.le : (0 / s) ∈ Set.Ici 0)
        exact (hc.tendsto.comp hdiv).mul_const (w s)
    have hrhs_tend := hc₀_tend.add hint_tend
    have heq_seq : ∀ k : ℕ,
        askeyCorrelation 1 τ (seq k) =
          c₀ * euclidHatCorrelation d 1 (seq k) +
            ∫ s : ℝ in Set.Ioo (0 : ℝ) 1, euclidHatCorrelation d 1 (seq k / s) * w s :=
      fun k ↦ hpos_r_rep (seq k) (hseq_mem k)
    exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ (heq_seq k).symm)
  · by_cases hr1 : r < 1
    · exact hpos_r_rep r ⟨hr_pos, hr1⟩
    · push Not at hr1
      rw [askeyCorrelation_of_gt zero_lt_one hτ_pos hr1,
        euclidHatCorrelation_of_ge d zero_lt_one hr1, mul_zero, zero_add]
      symm
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hge : 1 ≤ r / s := (one_le_div hs.1).mpr (hs.2.le.trans hr1)
      simp [euclidHatCorrelation_of_ge d zero_lt_one hge]

end ScaleMixtureReduction

section OddDimension

private noncomputable def hOdd (m : ℕ) (y : ℝ) : ℝ :=
  (1 - Real.sqrt y) ^ m

private noncomputable def qOdd (m : ℕ) (y : ℝ) : ℝ :=
  (1 + Real.sqrt y) ^ (-(m : ℝ))

private noncomputable def gOdd (m : ℕ) (y : ℝ) : ℝ :=
  ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * iteratedDeriv (m + 1) (hOdd m) y

private lemma qOdd_isCompletelyMonotoneOnIoi (m : ℕ) :
    TauCeti.IsCompletelyMonotoneOnIoi (qOdd m) := by
  have hbern : TauCeti.IsBernsteinFunction (fun t : ℝ ↦ 1 + t ^ (1 / 2 : ℝ)) :=
    (TauCeti.isBernsteinFunction_rpow (by norm_num) (by norm_num)).const_add zero_le_one
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi
      ((fun u : ℝ ↦ u ^ (-(m : ℝ))) ∘ (fun t : ℝ ↦ 1 + t ^ (1 / 2 : ℝ))) :=
    (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (Nat.cast_nonneg m)).comp_isBernsteinFunction
      hbern fun t ht ↦ add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg ht.le _)
  refine hcm.congr fun t ht ↦ ?_
  dsimp [Function.comp_apply, qOdd]
  rw [Real.sqrt_eq_rpow]

private lemma contDiffAt_hOdd_of_pos (m : ℕ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ContDiffAt ℝ n (hOdd m) y :=
  (contDiffAt_const.sub (contDiffAt_id.sqrt hy.ne')).pow m

private lemma contDiffAt_qOdd_of_pos (m : ℕ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ContDiffAt ℝ n (qOdd m) y :=
  (contDiffAt_const.add (contDiffAt_id.sqrt hy.ne')).rpow_const_of_ne (by positivity)

private lemma hOdd_eq_mul_qOdd (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    hOdd m y = (1 - y) ^ m * qOdd m y := by
  have h1p : 0 < 1 + Real.sqrt y := by positivity
  have hmul : (1 - Real.sqrt y) * (1 + Real.sqrt y) = 1 - y := by
    nlinarith [Real.mul_self_sqrt hy]
  dsimp [hOdd, qOdd]
  calc (1 - Real.sqrt y) ^ m
      = ((1 - Real.sqrt y) * (1 + Real.sqrt y)) ^ m * ((1 + Real.sqrt y) ^ m)⁻¹ := by
          rw [mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m h1p.ne'), mul_one]
    _ = (1 - y) ^ m * (1 + Real.sqrt y) ^ (-(m : ℝ)) := by
          rw [hmul, Real.rpow_neg h1p.le, Real.rpow_natCast]

private lemma gOdd_nonneg (m : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ gOdd m y := by
  have hcm := qOdd_isCompletelyMonotoneOnIoi m
  have hev : hOdd m =ᶠ[𝓝 y] fun t : ℝ ↦ (1 - t) ^ m * qOdd m t := by
    filter_upwards [isOpen_Ioi.mem_nhds hy.1] with t (ht : 0 < t)
    exact hOdd_eq_mul_qOdd m ht.le
  have hmul_fn :
      (fun t : ℝ ↦ (1 - t) ^ m * qOdd m t) = (fun t : ℝ ↦ (1 - t) ^ m) * qOdd m := rfl
  have hpoly_cd : ContDiffAt ℝ (m + 1) (fun t : ℝ ↦ (1 - t) ^ m) y :=
    ((contDiff_const.sub contDiff_id).pow m).contDiffAt
  rw [gOdd, hev.iteratedDeriv_eq (m + 1), hmul_fn,
    iteratedDeriv_mul hpoly_cd (contDiffAt_qOdd_of_pos m hy.1 (m + 1))]
  have hnum : 0 ≤ (-1 : ℝ) ^ (m + 1) * ∑ i ∈ Finset.range (m + 1 + 1),
      ((m + 1).choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ (1 - t) ^ m) y *
        iteratedDeriv (m + 1 - i) (qOdd m) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [iteratedDeriv_one_sub_pow i m y]
    split_ifs with him
    · have hsign : (-1 : ℝ) ^ (m + 1) *
          (((m + 1).choose i : ℝ) * ((-1 : ℝ) ^ i * (m.descFactorial i : ℝ) * (1 - y) ^ (m - i)) *
            iteratedDeriv (m + 1 - i) (qOdd m) y) =
          ((m + 1).choose i : ℝ) * (m.descFactorial i : ℝ) * (1 - y) ^ (m - i) *
            ((-1 : ℝ) ^ (m + 1 - i) * iteratedDeriv (m + 1 - i) (qOdd m) y) := by
        have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ (m + 1 - i) := by
          have hk : m + 1 = (m + 1 - i) + i := by omega
          nth_rw 1 [hk, pow_add]
          rw [mul_assoc, ← pow_add, show i + i = 2 * i by ring, pow_mul]
          norm_num
        calc (-1 : ℝ) ^ (m + 1) * (((m + 1).choose i : ℝ) *
              ((-1 : ℝ) ^ i * (m.descFactorial i : ℝ) * (1 - y) ^ (m - i)) *
                iteratedDeriv (m + 1 - i) (qOdd m) y)
            = ((m + 1).choose i : ℝ) * (m.descFactorial i : ℝ) * (1 - y) ^ (m - i) *
                (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ i) *
                  iteratedDeriv (m + 1 - i) (qOdd m) y) := by ring
          _ = _ := by rw [hpow]
      rw [hsign]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (sub_nonneg.mpr hy.2.le) _))
        (hcm.neg_one_pow_mul_iteratedDeriv_nonneg (m + 1 - i) hy.1)
    · simp
  rw [div_mul_eq_mul_div]
  exact div_nonneg hnum (Nat.cast_nonneg _)

private lemma gOdd_continuousOn (m : ℕ) : ContinuousOn (gOdd m) (Set.Ioo (0 : ℝ) 1) := by
  have hcd : ContDiffOn ℝ (m + 1 + 1) (hOdd m) (Set.Ioi 0) := fun y hy ↦
    (contDiffAt_hOdd_of_pos m hy (m + 1 + 1)).contDiffWithinAt
  have hcont_it : ContinuousOn (iteratedDeriv (m + 1) (hOdd m)) (Set.Ioi 0) :=
    continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioi (Nat.le_succ (m + 1)) hcd
  exact continuousOn_const.mul (hcont_it.mono Set.Ioo_subset_Ioi_self)

private lemma gOdd_integrableOn (m : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (2 * m + 2) * gOdd m (s ^ 2)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (2 * m + 2) * gOdd m (s ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
    (continuous_pow (2 * m + 2)).continuousOn.mul
      ((gOdd_continuousOn m).comp (continuous_pow 2).continuousOn fun s hs ↦
        ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩)
  let C : ℝ := (1 / (m.factorial : ℝ)) * ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℝ) * |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))|
  refine (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs0
  have hev : hOdd m =ᶠ[𝓝 (s ^ 2)]
      fun y : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * (-1 : ℝ) ^ k) * y ^ ((k : ℝ) / 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs2] with y (hy : 0 < y)
    rw [hOdd, sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) k, ← Real.rpow_mul hy.le]
    ring_nf
  have hit_eq : iteratedDeriv (m + 1) (hOdd m) (s ^ 2) =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (-1 : ℝ) ^ k) *
        (∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))) *
        (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) := by
    rw [hev.iteratedDeriv_eq (m + 1)]
    have hsum := iteratedDeriv_sum (𝕜 := ℝ) (I := Finset.range (m + 1)) (x := s ^ 2)
      (f := fun k (y : ℝ) ↦ ((m.choose k : ℝ) * (-1 : ℝ) ^ k) * y ^ ((k : ℝ) / 2))
      fun k _ ↦ contDiffAt_const.mul (contDiffAt_rpow_const_of_ne hs2.ne' (m + 1))
    have hfn_eq :
        (fun y : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * (-1 : ℝ) ^ k) * y ^ ((k : ℝ) / 2)) =
        ∑ k ∈ Finset.range (m + 1),
          fun y : ℝ ↦ ((m.choose k : ℝ) * (-1 : ℝ) ^ k) * y ^ ((k : ℝ) / 2) :=
      (Finset.sum_fn (Finset.range (m + 1))
        (fun k (y : ℝ) ↦ ((m.choose k : ℝ) * (-1 : ℝ) ^ k) * y ^ ((k : ℝ) / 2))).symm
    rw [hfn_eq, hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul _ (contDiffAt_rpow_const_of_ne hs2.ne' (m + 1)),
      iteratedDeriv_rpow_const ((k : ℝ) / 2) (m + 1) hs2.ne']
    ring
  have hterm_le (k : ℕ) :
      s ^ (2 * m + 2) * |((m.choose k : ℝ) * (-1 : ℝ) ^ k) *
          (∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))) *
          (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))| ≤
        (m.choose k : ℝ) * |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))| := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.rpow_nonneg hs2.le _)]
    have hpow_s : s ^ (2 * m + 2) * (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) = s ^ k := by
      rw [← Real.rpow_natCast s (2 * m + 2), ← Real.rpow_natCast s 2,
        ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
      have hexp : ((2 * m + 2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) =
          (k : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hsk_le : s ^ k ≤ 1 := pow_le_one₀ hs0.le hs1.le
    calc s ^ (2 * m + 2) * ((m.choose k : ℝ) *
          |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))| *
          (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)))
        = (m.choose k : ℝ) * |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))| *
            (s ^ (2 * m + 2) * (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))) := by ring
      _ = (m.choose k : ℝ) * |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))| * s ^ k := by
            rw [hpow_s]
      _ ≤ (m.choose k : ℝ) * |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))| * 1 :=
            mul_le_mul_of_nonneg_left hsk_le (by positivity)
      _ = (m.choose k : ℝ) * |∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))| := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0.le _), gOdd, abs_mul,
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _), hit_eq]
  calc s ^ (2 * m + 2) * ((1 / (m.factorial : ℝ)) *
        |∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (-1 : ℝ) ^ k) *
          (∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))) *
          (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))|)
      = (1 / (m.factorial : ℝ)) * (s ^ (2 * m + 2) *
          |∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (-1 : ℝ) ^ k) *
            (∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))) *
            (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))|) := by ring
    _ ≤ (1 / (m.factorial : ℝ)) * (s ^ (2 * m + 2) * ∑ k ∈ Finset.range (m + 1),
          |((m.choose k : ℝ) * (-1 : ℝ) ^ k) *
            (∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))) *
            (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hs0.le _))
          (by positivity)
    _ = (1 / (m.factorial : ℝ)) * ∑ k ∈ Finset.range (m + 1),
          s ^ (2 * m + 2) * |((m.choose k : ℝ) * (-1 : ℝ) ^ k) *
            (∏ i ∈ Finset.range (m + 1), ((k : ℝ) / 2 - (i : ℝ))) *
            (s ^ 2) ^ ((k : ℝ) / 2 - ((m + 1 : ℕ) : ℝ))| := by
        rw [Finset.mul_sum]
    _ ≤ C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_le k) (by positivity)

private lemma odd_kernel_rep (m : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - Real.sqrt z) ^ (m : ℝ) =
      (2 : ℝ) ^ (-(m : ℝ)) * (1 - z) ^ (m : ℝ) +
        ∫ y : ℝ in z..1, (y - z) ^ (m : ℝ) * gOdd m y := by
  have hz1 : z ≤ 1 := hz.2.le
  let B : ℕ → ℝ → ℝ := fun j y ↦
    ((z - y) ^ j / (j.factorial : ℝ)) * iteratedDeriv (j + 1) (hOdd m) y
  let P : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range (m + 1), ((z - y) ^ j / (j.factorial : ℝ)) *
    iteratedDeriv j (hOdd m) y
  have hderiv : ∀ y ∈ Set.uIcc z 1, HasDerivAt P (-((y - z) ^ m * gOdd m y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hz1] at hy
    have hy0 : 0 < y := lt_of_lt_of_le hz.1 hy.1
    have hterm : ∀ j ∈ Finset.range (m + 1),
        HasDerivAt (fun t : ℝ ↦ ((z - t) ^ j / (j.factorial : ℝ)) * iteratedDeriv j (hOdd m) t)
          (if j = 0 then B 0 y else B j y - B (j - 1) y) y := by
      intro j _
      have hcd_j : ContDiffAt ℝ (j + 1) (hOdd m) y := contDiffAt_hOdd_of_pos m hy0 (j + 1)
      have hdiff_j :
          HasDerivAt (iteratedDeriv j (hOdd m)) (iteratedDeriv (j + 1) (hOdd m) y) y := by
        rw [iteratedDeriv_succ]
        have huniq : UniqueDiffOn ℝ (insert y (Set.univ : Set ℝ)) := by simp
        have hwithin :
            DifferentiableWithinAt ℝ (iteratedDerivWithin j (hOdd m) Set.univ) Set.univ y :=
          hcd_j.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
            (by exact_mod_cast Nat.lt_succ_self j) huniq
        have hdiff_at : DifferentiableAt ℝ (iteratedDeriv j (hOdd m)) y := by
          simpa only [iteratedDerivWithin_univ] using hwithin.differentiableAt Filter.univ_mem
        exact hdiff_at.hasDerivAt
      cases j with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte, B]
        simpa using hdiff_j
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hsub : HasDerivAt (fun t : ℝ ↦ z - t) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub z
        have hpow : HasDerivAt (fun t : ℝ ↦ (z - t) ^ (k + 1) / ((k + 1).factorial : ℝ))
            (-((z - y) ^ k / (k.factorial : ℝ))) y := by
          have hp := ((hasDerivAt_pow (k + 1) (z - y)).comp y hsub).div_const
            (((k + 1).factorial : ℝ))
          refine hp.congr_deriv ?_
          have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ k
          have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hfac, Nat.add_sub_cancel]
          field_simp [hk0, hk1]
        have hmul := hpow.mul hdiff_j
        refine hmul.congr_deriv ?_
        dsimp only [B]
        ring
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have htele : (∑ k ∈ Finset.range m, (B (k + 1) y - B k y)) = B m y - B 0 y :=
      Finset.sum_range_sub (fun k ↦ B k y) m
    rw [htele, sub_add_cancel]
    dsimp only [B, gOdd]
    have hsub_neg : z - y = -(y - z) := by ring
    have hpow_neg : -((-1 : ℝ) ^ m) = (-1 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    rw [hsub_neg, neg_eq_neg_one_mul, mul_pow]
    calc (((-1 : ℝ) ^ m * (y - z) ^ m) / (m.factorial : ℝ)) *
          iteratedDeriv (m + 1) (hOdd m) y
        = -((y - z) ^ m * (((-((-1 : ℝ) ^ m)) / (m.factorial : ℝ)) *
            iteratedDeriv (m + 1) (hOdd m) y)) := by ring
      _ = -((y - z) ^ m * (((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            iteratedDeriv (m + 1) (hOdd m) y)) := by rw [hpow_neg]
  have hint : IntervalIntegrable (fun y : ℝ ↦ -((y - z) ^ m * gOdd m y)) volume z 1 := by
    have hcont : ContinuousOn (fun y : ℝ ↦ -((y - z) ^ m * gOdd m y)) (Set.Icc z 1) := by
      have hcd : ContDiffOn ℝ (m + 1 + 1) (hOdd m) (Set.Ioi 0) := fun y hy ↦
        (contDiffAt_hOdd_of_pos m hy (m + 1 + 1)).contDiffWithinAt
      have hg_cont : ContinuousOn (gOdd m) (Set.Icc z 1) :=
        continuousOn_const.mul ((continuousOn_iteratedDeriv_of_contDiffOn isOpen_Ioi
          (Nat.le_succ (m + 1)) hcd).mono fun _ hy ↦ lt_of_lt_of_le hz.1 hy.1)
      exact ((continuous_id.sub continuous_const).pow m).continuousOn.mul hg_cont |>.neg
    exact hcont.intervalIntegrable_of_Icc hz1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg] at hftc
  have hPz : P z = (1 - Real.sqrt z) ^ m := by
    dsimp only [P]
    rw [Finset.sum_eq_single 0]
    · simp [hOdd]
    · intro j _ hj0
      simp [sub_self, zero_pow hj0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hnot
  have hP1 : P 1 = (2 : ℝ) ^ (-(m : ℝ)) * (1 - z) ^ m := by
    have hderiv_at_1 (j : ℕ) (_ : j ≤ m) :
        iteratedDeriv j (hOdd m) 1 =
          if j = m then (-1 : ℝ) ^ m * (m.factorial : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) else 0 := by
      have hev : hOdd m =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ (1 - t) ^ m * qOdd m t := by
        filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t (ht : 0 < t)
        exact hOdd_eq_mul_qOdd m ht.le
      have hmul_fn :
          (fun t : ℝ ↦ (1 - t) ^ m * qOdd m t) = (fun t : ℝ ↦ (1 - t) ^ m) * qOdd m := rfl
      have hpoly_cd : ContDiffAt ℝ j (fun t : ℝ ↦ (1 - t) ^ m) 1 :=
        ((contDiff_const.sub contDiff_id).pow m).contDiffAt
      rw [hev.iteratedDeriv_eq j, hmul_fn,
        iteratedDeriv_mul hpoly_cd (contDiffAt_qOdd_of_pos m zero_lt_one j)]
      have hterm_1 : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ (1 - t) ^ m) 1 *
            iteratedDeriv (j - i) (qOdd m) 1 =
            if j = m ∧ i = m then (-1 : ℝ) ^ m * (m.factorial : ℝ) * (2 : ℝ) ^ (-(m : ℝ))
            else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [iteratedDeriv_one_sub_pow i m 1, sub_self]
        by_cases hij : i = m
        · subst hij
          have hjm : j = i := by omega
          subst hjm
          simp [qOdd, one_add_one_eq_two, Nat.descFactorial_self]
        · have him : i < m := by omega
          have hne0 : m - i ≠ 0 := by omega
          simp [him.le, hne0, hij]
      rw [Finset.sum_congr rfl hterm_1]
      by_cases hjm : j = m
      · subst hjm
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnot
      · simp [hjm]
    dsimp only [P]
    rw [Finset.sum_eq_single m]
    · rw [hderiv_at_1 m le_rfl]
      simp only [↓reduceIte]
      have hhm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hneg : z - 1 = -(1 - z) := by ring
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc ((z - 1) ^ m / (m.factorial : ℝ)) *
            ((-1 : ℝ) ^ m * (m.factorial : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))
          = ((z - 1) ^ m * (-1 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ))) *
              ((m.factorial : ℝ) / (m.factorial : ℝ)) := by ring
        _ = ((-(1 - z)) ^ m * (-1 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ))) * 1 := by
              rw [hneg, div_self hhm]
        _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) * (1 - z) ^ m := by
              rw [neg_eq_neg_one_mul, mul_pow]; ring
        _ = (2 : ℝ) ^ (-(m : ℝ)) * (1 - z) ^ m := by rw [hsq, one_mul]
    · intro j hj hjm
      rw [Finset.mem_range] at hj
      rw [hderiv_at_1 j (Nat.lt_succ_iff.mp hj), ite_eq_right_iff.mpr (fun h ↦ absurd h hjm),
        mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  have heq_int : (∫ y : ℝ in z..1, (y - z) ^ (m : ℝ) * gOdd m y) =
      ∫ y : ℝ in z..1, (y - z) ^ m * gOdd m y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Real.rpow_natCast]
  rw [heq_int, Real.rpow_natCast, Real.rpow_natCast, hftc, hPz, hP1]
  ring

/-- **Odd-dimension critical Askey correlation membership**: for all $m \in \mathbb{N}$ and
$a > 0$, `askeyCorrelation a ((m : ℝ) + 1) ∈ Φ_{2m + 1}`. -/
theorem isIsotropicCorrelation_askeyCorrelation_odd (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IsIsotropicCorrelation (2 * m + 1) (askeyCorrelation a ((m : ℝ) + 1)) := by
  have hunit : IsIsotropicCorrelation (2 * m + 1) (askeyCorrelation 1 ((m : ℝ) + 1)) := by
    cases m with
    | zero =>
      simpa using isIsotropicCorrelation_askeyCorrelation_one zero_lt_one le_rfl
    | succ k =>
      have hd : 2 ≤ 2 * (k + 1) + 1 := by omega
      have hexp : (((2 * (k + 1) + 1 : ℕ) : ℝ) - 1) / 2 = ((k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      have htau : (((2 * (k + 1) + 1 : ℕ) : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [← htau]
      refine isIsotropicCorrelation_askeyCorrelation_of_kernel_rep hd
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) (by positivity) (gOdd (k + 1))
        (fun y hy ↦ gOdd_nonneg (k + 1) hy) (gOdd_continuousOn (k + 1)) ?_ ?_
      · simpa [show (2 * (k + 1) + 1) + 1 = 2 * (k + 1) + 2 by ring] using
          gOdd_integrableOn (k + 1)
      · intro z hz
        rw [hexp]
        exact odd_kernel_rep (k + 1) hz
  have heq : askeyCorrelation a ((m : ℝ) + 1) =
      fun r ↦ askeyCorrelation 1 ((m : ℝ) + 1) (r / a) := by
    ext r
    simp only [askeyCorrelation_def, div_one]
    congr 3
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_right (div_nonpos_of_nonpos_of_nonneg hr ha.le), zero_div]
    · rw [max_eq_left hr, max_eq_left (div_nonneg hr ha.le)]
  rw [heq]
  exact hunit.comp_div_const ha

end OddDimension

end ProbabilityTheory

end
