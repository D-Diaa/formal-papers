/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.CommutatorExpansion.AlmostAnalytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Helffer–Sjöstrand Integral Representation

This module proves the scalar Helffer–Sjöstrand representation theorem and its iterated-resolvent
derivatives for compactly supported smooth functions on `ℝ`, including affine rescalings
`λ ↦ s * λ + a` needed for unbounded self-adjoint operators on Hilbert spaces.

## Main declarations

* `HelfferSjostrand.scalar_helfferSjostrand`: Cauchy–Pompeiu / Helffer–Sjöstrand representation
  `-(1 / π) ∫_ℝ ∫_ℝ ∂_z̄ f̃_m(x, y) / (x + iy - λ) dy dx = f(λ)` for `1 ≤ m` and `f ∈ C_c^{m+1}(ℝ)`.
* `HelfferSjostrand.scalar_helfferSjostrand_pow`: iterated resolvent representation
  `-(1 / π) ∫_ℝ ∫_ℝ ∂_z̄ f̃_m(x, y) (x + iy - λ)^{-(k+1)} dy dx = (1 / k!) f^{(k)}(λ)`
  for `k + 1 ≤ m`.
* `HelfferSjostrand.scalar_helfferSjostrand_rescaled_pow`,
  `HelfferSjostrand.scalar_helfferSjostrand_ofReal_rescaled_pow`: affine-rescaled iterated
  resolvent identities for `s ≠ 0` and real-valued `f : ℝ → ℝ`.

## Source correspondence

* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
* W. Hunziker and I. M. Sigal (2000), *Time-dependent scattering theory of $n$-body quantum
  systems*, Rev. Math. Phys. 12(8), 1033–1084, Appendix B.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace HelfferSjostrand

section PoissonKernel

private lemma continuous_range_sum {X : Type*} [TopologicalSpace X] (n : ℕ)
    (g : ℕ → X → ℂ) (hg : ∀ j ∈ Finset.range n, Continuous (g j)) :
    Continuous (fun x : X ↦ ∑ j ∈ Finset.range n, g j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hg j (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).add
      (hg n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma deriv_hsCutoff_eq_zero_of_two_le_abs {y : ℝ} (hy : 2 ≤ |y|) :
    deriv hsCutoff y = 0 := by
  rcases eq_or_lt_of_le hy with h2 | hgt
  · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp h2.symm with rfl | rfl
    · have ht_arg : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h1
      have ht : Tendsto (fun n : ℕ ↦ deriv hsCutoff ((2 : ℝ) + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (deriv hsCutoff 2)) :=
        continuous_deriv_hsCutoff.continuousAt.tendsto.comp ht_arg
      have h0 : ∀ n : ℕ, deriv hsCutoff ((2 : ℝ) + 1 / ((n : ℝ) + 1)) = 0 := fun n ↦
        deriv_hsCutoff_eq_zero_of_two_lt_abs (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_pos (by linarith)]
          linarith)
      simp_rw [h0] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    · have ht_arg : Tendsto (fun n : ℕ ↦ (-2 : ℝ) - 1 / ((n : ℝ) + 1))
          atTop (𝓝 (-2 : ℝ)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (-2 : ℝ))).sub h1
      have ht : Tendsto (fun n : ℕ ↦ deriv hsCutoff ((-2 : ℝ) - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (deriv hsCutoff (-2))) :=
        continuous_deriv_hsCutoff.continuousAt.tendsto.comp ht_arg
      have h0 : ∀ n : ℕ, deriv hsCutoff ((-2 : ℝ) - 1 / ((n : ℝ) + 1)) = 0 := fun n ↦
        deriv_hsCutoff_eq_zero_of_two_lt_abs (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hneg : (-2 : ℝ) - 1 / ((n : ℝ) + 1) < 0 := by linarith
          rw [abs_of_neg hneg]
          linarith)
      simp_rw [h0] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
  · exact deriv_hsCutoff_eq_zero_of_two_lt_abs hgt

private lemma dbarAlmostAnalyticExt_eq_zero_of_two_le_abs (m : ℕ) (f : ℝ → ℂ) (x : ℝ) {y : ℝ}
    (hy : 2 ≤ |y|) : dbarAlmostAnalyticExt m f x y = 0 := by
  rw [dbarAlmostAnalyticExt_def, hsCutoff_eq_zero_of_two_le_abs hy,
    deriv_hsCutoff_eq_zero_of_two_le_abs hy, Complex.ofReal_zero]
  ring

private lemma intervalIntegral_eps_div_sq_add_sq (lam R eps : ℝ) (hR : 0 ≤ R) (heps : 0 < eps) :
    (∫ x in -(R + 1)..(R + 1), eps / ((x - lam) ^ 2 + eps ^ 2)) =
      Real.arctan ((R + 1 - lam) / eps) - Real.arctan (-(R + 1 + lam) / eps) := by
  have hle : -(R + 1) ≤ R + 1 := by linarith
  have hcont : Continuous (fun x : ℝ ↦ eps / ((x - lam) ^ 2 + eps ^ 2)) :=
    continuous_const.div ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const)
      fun x ↦ by positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.arctan ((x - lam) / eps)) (a := -(R + 1)) (b := R + 1)
    (fun x _ ↦ ?_) (hcont.intervalIntegrable _ _)
  · have harg : (-(R + 1) - lam) / eps = -(R + 1 + lam) / eps := by ring
    rwa [harg] at hftc
  · have hd_lin : HasDerivAt (fun x : ℝ ↦ (x - lam) / eps) (1 / eps) x := by
      simpa using ((hasDerivAt_id x).sub_const lam).div_const eps
    convert hd_lin.arctan using 1
    have heps0 : eps ≠ 0 := heps.ne'
    field_simp [heps0]
    ring

private lemma tendsto_arctan_sub_arctan_pi (lam R : ℝ) (hlam : |lam| ≤ R) :
    Tendsto
      (fun n : ℕ ↦
        Real.arctan ((R + 1 - lam) / (1 / ((n : ℝ) + 2))) -
          Real.arctan (-(R + 1 + lam) / (1 / ((n : ℝ) + 2))))
      atTop (𝓝 Real.pi) := by
  have h1_pos : 0 < R + 1 - lam := by linarith [(abs_le.mp hlam).2]
  have h2_pos : 0 < R + 1 + lam := by linarith [(abs_le.mp hlam).1]
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have ht1 : Tendsto (fun n : ℕ ↦ (R + 1 - lam) / (1 / ((n : ℝ) + 2))) atTop atTop := by
    have heq : (fun n : ℕ ↦ (R + 1 - lam) / (1 / ((n : ℝ) + 2))) =
        fun n : ℕ ↦ (R + 1 - lam) * ((n : ℝ) + 2) := by
      ext n; rw [div_eq_mul_inv, one_div, inv_inv]
    rw [heq]
    exact Tendsto.const_mul_atTop h1_pos hnat
  have ht2 : Tendsto (fun n : ℕ ↦ -(R + 1 + lam) / (1 / ((n : ℝ) + 2))) atTop atBot := by
    have heq : (fun n : ℕ ↦ -(R + 1 + lam) / (1 / ((n : ℝ) + 2))) =
        fun n : ℕ ↦ -((R + 1 + lam) * ((n : ℝ) + 2)) := by
      ext n; rw [div_eq_mul_inv, one_div, inv_inv, neg_mul]
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop h2_pos hnat)
  have harc1 := (Real.tendsto_arctan_atTop.comp ht1).mono_right nhdsWithin_le_nhds
  have harc2 := (Real.tendsto_arctan_atBot.comp ht2).mono_right nhdsWithin_le_nhds
  have hsub := harc1.sub harc2
  have hpi : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
  rw [hpi] at hsub
  exact hsub

end PoissonKernel

section StripLimit

private lemma tendsto_strip_integral_double {F : ℝ → ℝ → ℂ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure ℝ).prod volume))
    (hFy_meas : ∀ x : ℝ, AEStronglyMeasurable (fun y : ℝ ↦ F x y) volume)
    (M : ℝ) (hM : 0 ≤ M) (hF_bound : ∀ (x : ℝ) {y : ℝ}, y ≠ 0 → ‖F x y‖ ≤ M)
    (R : ℝ) (hR : 0 < R)
    (hsupp_x : ∀ x y : ℝ, R + 1 ≤ |x| → F x y = 0)
    (hsupp_y : ∀ x y : ℝ, 2 ≤ |y| → F x y = 0) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x in -(R + 1)..(R + 1),
          ((∫ y in -2..-(1 / ((n : ℝ) + 2)), F x y) +
            (∫ y in (1 / ((n : ℝ) + 2))..2, F x y)))
      atTop (𝓝 (∫ x : ℝ, ∫ y : ℝ, F x y)) := by
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
  have heps_lt1 : ∀ n : ℕ, eps n < 1 := fun n ↦ by
    dsimp [eps]
    rw [div_lt_one (by positivity)]
    linarith
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hae_y : ∀ᵐ y : ℝ ∂volume, y ≠ 0 :=
    ae_iff.mpr (by simp [ne_eq])
  let I_n : ℕ → ℝ → ℂ := fun n x ↦
    (∫ y in -2..-(eps n), F x y) + (∫ y in (eps n)..2, F x y)
  have hI_meas : ∀ n : ℕ, AEStronglyMeasurable (I_n n)
      ((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))) := by
    intro n
    have hsub : ∀ a b : ℝ, a ≤ b →
        AEStronglyMeasurable (fun x : ℝ ↦ ∫ y in a..b, F x y)
          ((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))) := by
      intro a b hab
      have hint_ind : AEStronglyMeasurable
          (Set.indicator (Set.univ ×ˢ Set.Ioc a b) (Function.uncurry F))
          ((volume : Measure ℝ).prod volume) :=
        hF_meas.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
      have hprod := hint_ind.integral_prod_right'
      have heq : (fun x : ℝ ↦ ∫ y in a..b, F x y) =
          fun x : ℝ ↦ ∫ y : ℝ,
            Set.indicator (Set.univ ×ˢ Set.Ioc a b) (Function.uncurry F) (x, y) := by
        ext x
        rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Set.Ioc a b
        · simp [hy]
        · simp [hy]
      rw [heq]
      exact hprod.restrict
    exact (hsub (-2) (-(eps n)) (by linarith [heps_lt1 n])).add
      (hsub (eps n) 2 (by linarith [heps_lt1 n]))
  have hI_bound : ∀ n : ℕ, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))),
      ‖I_n n x‖ ≤ 4 * M := by
    intro n
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hb1 : ‖∫ y in -2..-(eps n), F x y‖ ≤ M * |-(eps n) - (-2)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Set.uIoc_of_le (by linarith [heps_lt1 n])] at hy
      exact hF_bound x (by linarith [hy.2, heps_pos n])
    have hb2 : ‖∫ y in (eps n)..2, F x y‖ ≤ M * |2 - eps n| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Set.uIoc_of_le (by linarith [heps_lt1 n])] at hy
      exact hF_bound x (by linarith [hy.1, heps_pos n])
    have hlen1 : |-(eps n) - (-2)| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [heps_lt1 n])]
      linarith [heps_pos n]
    have hlen2 : |2 - eps n| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [heps_lt1 n])]
      linarith [heps_pos n]
    calc ‖I_n n x‖
        ≤ ‖∫ y in -2..-(eps n), F x y‖ + ‖∫ y in (eps n)..2, F x y‖ := norm_add_le _ _
      _ ≤ M * |-(eps n) - (-2)| + M * |2 - eps n| := add_le_add hb1 hb2
      _ ≤ M * 2 + M * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hlen1 hM) (mul_le_mul_of_nonneg_left hlen2 hM)
      _ = 4 * M := by ring
  have hI_lim : ∀ x : ℝ, Tendsto (fun n ↦ I_n n x) atTop (𝓝 (∫ y : ℝ, F x y)) := by
    intro x
    have hFy_int : Integrable (fun y : ℝ ↦ F x y) volume := by
      have hB : Integrable (Set.indicator (Set.Icc (-2 : ℝ) 2) (fun _ : ℝ ↦ M)) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      refine hB.mono' (hFy_meas x) ?_
      filter_upwards [hae_y] with y hy0
      by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_mem hy]
        exact hF_bound x hy0
      · have hy2 : 2 < |y| := not_le.mp fun h ↦ hy (abs_le.mp h)
        rw [Set.indicator_of_notMem hy, hsupp_y x y hy2.le, norm_zero]
    let S : ℕ → Set ℝ := fun n ↦ Set.Icc (-2 : ℝ) (-(eps n)) ∪ Set.Icc (eps n) 2
    have hS_meas : ∀ n : ℕ, MeasurableSet (S n) :=
      fun n ↦ measurableSet_Icc.union measurableSet_Icc
    have hS_eq : ∀ n : ℕ, I_n n x = ∫ y : ℝ, Set.indicator (S n) (fun y ↦ F x y) y := by
      intro n
      have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-(eps n))) (Set.Icc (eps n) 2) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1, heps_pos n]
      dsimp [I_n, S]
      rw [intervalIntegral.integral_of_le (by linarith [heps_lt1 n]),
        intervalIntegral.integral_of_le (by linarith [heps_lt1 n]),
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
        ← setIntegral_union hdisj measurableSet_Icc
          hFy_int.integrableOn hFy_int.integrableOn,
        integral_indicator (measurableSet_Icc.union measurableSet_Icc)]
    simp_rw [hS_eq]
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ ‖F x y‖)
      (fun n ↦ (hFy_meas x).indicator (hS_meas n)) hFy_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ S n <;> simp [hy]) ?_
    filter_upwards [hae_y] with y hy0
    by_cases hy2 : |y| ≤ 2
    · have hex : ∃ N : ℕ, eps N < |y| := by
        have hpos : 0 < |y| := abs_pos.mpr hy0
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp heps_tend).2 |y| hpos)
        exact ⟨N, hN N le_rfl⟩
      obtain ⟨N, hN⟩ := hex
      have hev : ∀ n : ℕ, N ≤ n → Set.indicator (S n) (fun t ↦ F x t) y = F x y := by
        intro n hn
        have hn_lt : eps n < |y| := by
          have hle : eps n ≤ eps N := by
            dsimp [eps]
            gcongr
          linarith
        refine Set.indicator_of_mem ?_ _
        rcases le_or_gt 0 y with hy_nonneg | hy_neg
        · rw [abs_of_nonneg hy_nonneg] at hn_lt hy2
          exact Or.inr ⟨hn_lt.le, hy2⟩
        · rw [abs_of_neg hy_neg] at hn_lt hy2
          exact Or.inl ⟨by linarith, by linarith⟩
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩)
    · have hzero_y : F x y = 0 := hsupp_y x y (not_le.mp hy2).le
      have h0_seq : (fun n : ℕ ↦ Set.indicator (S n) (fun t ↦ F x t) y) = fun _ ↦ 0 := by
        ext n
        by_cases hyS : y ∈ S n
        · simp [hyS, hzero_y]
        · simp [hyS]
      rw [h0_seq, hzero_y]
      exact tendsto_const_nhds
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1)))
    (fun _ ↦ 4 * M) hI_meas
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    hI_bound (Filter.Eventually.of_forall hI_lim)
  have hleR : -(R + 1) ≤ R + 1 := by linarith
  have houter_eq : (∫ x in -(R + 1)..(R + 1), ∫ y : ℝ, F x y) = ∫ x : ℝ, ∫ y : ℝ, F x y := by
    have hsupp_outer : Function.support (fun x : ℝ ↦ ∫ y : ℝ, F x y) ⊆
        Set.Icc (-(R + 1)) (R + 1) := by
      intro x hx
      by_contra hnot
      have hxR : R + 1 ≤ |x| := (not_le.mp fun h ↦ hnot (abs_le.mp h)).le
      have h0 : (∫ y : ℝ, F x y) = 0 := by
        simp [hsupp_x x _ hxR]
      exact hx h0
    rw [intervalIntegral.integral_of_le hleR, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      by_contra h0; exact hx (hsupp_outer h0)
  have hdom1 : Tendsto
      (fun n : ℕ ↦ ∫ x in -(R + 1)..(R + 1), I_n n x)
      atTop (𝓝 (∫ x in -(R + 1)..(R + 1), ∫ y : ℝ, F x y)) := by
    simpa only [intervalIntegral.integral_of_le hleR] using hdom
  rw [houter_eq] at hdom1
  exact hdom1

end StripLimit

section ScalarHelfferSjostrand

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hsupp : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hsupp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma exists_radius_tsupport_subset_Icc {f : ℝ → ℂ} (hsupp : HasCompactSupport f)
    (lam : ℝ) :
    ∃ R : ℝ, 0 < R ∧ |lam| ≤ R ∧ tsupport f ⊆ Set.Icc (-R) R := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max (max R₀ |lam|) 1, by positivity,
    (le_max_right R₀ |lam|).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx0 : |x| ≤ R₀ := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hx
  exact abs_le.mp (hx0.trans ((le_max_left R₀ |lam|).trans (le_max_left _ _)))

private lemma exists_bound_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hsupp : HasCompactSupport f) (j : ℕ) (hj : j ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C := by
  have hc : Continuous (iteratedDeriv j f) := hf.continuous_iteratedDeriv j (Nat.cast_le.mpr hj)
  obtain ⟨C, hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv hsupp j).norm
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC (Set.mem_range_self x)).trans (le_max_left _ _)⟩

private lemma almostAnalyticExt_sub_self_bound {m : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (x y : ℝ), |y| ≤ 1 →
      ‖almostAnalyticExt m f x y - f x‖ ≤ C₁ * |y| := by
  have hB : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (j ≤ m + 1 → ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C) := by
    intro j
    by_cases hj : j ≤ m + 1
    · obtain ⟨C, h1, h2⟩ := exists_bound_iteratedDeriv hf hsupp j hj
      exact ⟨C, h1, fun _ ↦ h2⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose C hC_nonneg hC using hB
  let C₁ : ℝ := ∑ j ∈ Finset.range m, C (j + 1)
  have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun j _ ↦ hC_nonneg (j + 1)
  refine ⟨C₁, hC₁_nonneg, fun x y hy ↦ ?_⟩
  rw [almostAnalyticExt_def, hsCutoff_eq_one_of_abs_le_one hy, Complex.ofReal_one, one_mul,
    Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_le : j + 1 ≤ m + 1 :=
    (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (Nat.le_succ m)
  have hIy : ‖I * (y : ℂ)‖ = |y| := by
    simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hpow_le : |y| ^ (j + 1) ≤ |y| := by
    rw [pow_succ']
    calc |y| * |y| ^ j
        ≤ |y| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy) (abs_nonneg y)
      _ = |y| := mul_one _
  have hfac_ge : (1 : ℝ) ≤ ((Nat.factorial (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j + 1)
  have hdiv_le : |y| ^ (j + 1) / ((Nat.factorial (j + 1) : ℕ) : ℝ) ≤ |y| / 1 :=
    div_le_div₀ (abs_nonneg y) hpow_le zero_lt_one hfac_ge
  calc ‖((I * (y : ℂ)) ^ (j + 1) / (Nat.factorial (j + 1) : ℂ)) *
          iteratedDeriv (j + 1) f x‖
      = (|y| ^ (j + 1) / ((Nat.factorial (j + 1) : ℕ) : ℝ)) *
          ‖iteratedDeriv (j + 1) f x‖ := by
        simp only [norm_mul, norm_div, norm_pow, hIy, Complex.norm_natCast]
    _ ≤ (|y| / 1) * C (j + 1) :=
        mul_le_mul hdiv_le (hC (j + 1) hj_le x) (norm_nonneg _) (by positivity)
    _ = C (j + 1) * |y| := by ring

private lemma boundary_split_identity (A_neg A_pos : ℂ) (x lam eps : ℝ) (heps : 0 < eps) :
    I * A_neg * ((x : ℂ) + I * (-eps : ℝ) - (lam : ℂ))⁻¹ ^ 1 -
      I * A_pos * ((x : ℂ) + I * (eps : ℝ) - (lam : ℂ))⁻¹ ^ 1 =
    (I * ((x - lam : ℝ) : ℂ) * (A_neg - A_pos) -
      (eps : ℂ) * (A_neg + A_pos)) /
      (((x - lam) ^ 2 + eps ^ 2 : ℝ) : ℂ) := by
  rw [pow_one, pow_one]
  push_cast
  let w : ℂ := (x : ℂ) - (lam : ℂ)
  let e : ℂ := (eps : ℂ)
  have hden1 : w - I * e ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp [w, e, heps.ne'] at him
  have hden2 : w + I * e ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp [w, e, heps.ne'] at him
  have hmul : (w - I * e) * (w + I * e) = w ^ 2 + e ^ 2 := by
    linear_combination -e ^ 2 * Complex.I_mul_I
  have hinv1 : (w + I * -e)⁻¹ = (w + I * e) / (w ^ 2 + e ^ 2) := by
    have hneg : w + I * -e = w - I * e := by ring
    rw [hneg, ← hmul]
    field_simp [hden1, hden2]
  have hinv2 : (w + I * e)⁻¹ = (w - I * e) / (w ^ 2 + e ^ 2) := by
    rw [← hmul]
    field_simp [hden1, hden2]
  have hrew1 : (x : ℂ) + I * -e - (lam : ℂ) = w + I * -e := by dsimp [w]; ring
  have hrew2 : (x : ℂ) + I * e - (lam : ℂ) = w + I * e := by dsimp [w]; ring
  have hrew3 : ((x : ℂ) - (lam : ℂ)) ^ 2 + e ^ 2 = w ^ 2 + e ^ 2 := by dsimp [w]
  rw [hrew1, hrew2, hrew3, hinv1, hinv2]
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  congr 1
  linear_combination (A_neg + A_pos) * e * Complex.I_mul_I

/-- Order-`m` (`1 ≤ m`) scalar Helffer–Sjöstrand representation for `f ∈ C_c^{m+1}(ℝ)`:
`-(1 / π) ∫_ℝ ∫_ℝ ∂_z̄ f̃_m(x, y) / (x + iy - λ) dy dx = f(λ)`. -/
theorem scalar_helfferSjostrand {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (hsupp : HasCompactSupport f) (lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ x : ℝ, ∫ y : ℝ,
        dbarAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) =
      f lam := by
  obtain ⟨R, hR_pos, hlamR, hsuppR⟩ := exists_radius_tsupport_subset_Icc hsupp lam
  have hleR : -(R + 1) ≤ R + 1 := by linarith
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
  have heps_lt1 : ∀ n : ℕ, eps n < 1 := fun n ↦ by
    dsimp [eps]; rw [div_lt_one (by positivity)]; linarith
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  let F : ℝ → ℝ → ℂ := fun x y ↦
    dbarAlmostAnalyticExt m f x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure ℝ).prod volume) :=
    aestronglyMeasurable_dbarAlmostAnalyticExt_div_pow hf lam
  have hFy_meas : ∀ x : ℝ, AEStronglyMeasurable (fun y : ℝ ↦ F x y) volume := by
    intro x
    refine Measurable.aestronglyMeasurable ?_
    refine ((continuous_dbarAlmostAnalyticExt hf).comp
      (continuous_const.prodMk continuous_id)).measurable.mul ?_
    exact (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub
      continuous_const).measurable.inv.pow_const 1)
  obtain ⟨M, hM_nonneg, hM⟩ := exists_bound_dbarAlmostAnalyticExt_mul_inv_pow (p := 1) hm hf hsupp
  have hF_bound : ∀ (x : ℝ) {y : ℝ}, y ≠ 0 → ‖F x y‖ ≤ M := by
    intro x y hy
    have him : |((x : ℂ) + I * (y : ℂ) - (lam : ℂ)).im| = |y| := by simp
    have hden_ge : |y| ≤ ‖(x : ℂ) + I * (y : ℂ) - (lam : ℂ)‖ :=
      him ▸ Complex.abs_im_le_norm _
    have hinv_le : ‖((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹‖ ≤ |y|⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (abs_pos.mpr hy) hden_ge
    calc ‖F x y‖
        = ‖dbarAlmostAnalyticExt m f x y‖ *
            ‖((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹‖ ^ 1 := by
          dsimp [F]; rw [norm_mul, norm_pow]
      _ ≤ ‖dbarAlmostAnalyticExt m f x y‖ * (|y|⁻¹) ^ 1 := by gcongr
      _ ≤ M := hM x hy
  have hF_supp_x : ∀ x y : ℝ, R + 1 ≤ |x| → F x y = 0 := by
    intro x y hxR
    have hx_not : x ∉ tsupport f := fun hx ↦ by
      rcases le_abs.mp hxR with hx_pos | hx_neg <;>
        linarith [hR_pos, (hsuppR hx).1, (hsuppR hx).2]
    simp [F, dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport m hx_not y]
  have hF_supp_y : ∀ x y : ℝ, 2 ≤ |y| → F x y = 0 := by
    intro x y hy2
    simp [F, dbarAlmostAnalyticExt_eq_zero_of_two_le_abs m f x hy2]
  have hstrip : ∀ n : ℕ,
      (∫ x in -(R + 1)..(R + 1),
        ((∫ y in -2..-(eps n), (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
            ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1) +
          (∫ y in (eps n)..2, (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
            ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1))) =
      ∫ x in -(R + 1)..(R + 1),
        (I * almostAnalyticExt m f x (-(eps n)) *
            ((x : ℂ) + I * (-(eps n) : ℝ) - (lam : ℂ))⁻¹ ^ 1 -
          I * almostAnalyticExt m f x (eps n) *
            ((x : ℂ) + I * (eps n : ℝ) - (lam : ℂ))⁻¹ ^ 1) := by
    intro n
    refine strip_integral_dbar_div_pow 0 (almostAnalyticExt m f)
      (dxAlmostAnalyticExt m f) (dyAlmostAnalyticExt m f)
      (by
        rw [show Function.uncurry (almostAnalyticExt m f) = fun p : ℝ × ℝ ↦
            (hsCutoff p.2 : ℂ) * ∑ j ∈ Finset.range (m + 1),
              ((I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f p.1 from
          funext fun p ↦ almostAnalyticExt_def m f p.1 p.2]
        have hχ : Continuous (fun p : ℝ × ℝ ↦ (hsCutoff p.2 : ℂ)) :=
          Complex.continuous_ofReal.comp (hsCutoff_continuous.comp continuous_snd)
        exact hχ.mul (continuous_range_sum (m + 1)
          (fun j (p : ℝ × ℝ) ↦
            ((I * (p.2 : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f p.1)
          fun j hj ↦
            (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow j
              ).div_const _).mul
              ((hf.continuous_iteratedDeriv j (Nat.cast_le.mpr
                ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)))).comp
                continuous_fst)))
      (continuous_dxAlmostAnalyticExt hf) (continuous_dyAlmostAnalyticExt hf)
      (fun x y ↦ hasDerivAt_almostAnalyticExt_fst hf x y)
      (fun x y ↦ hasDerivAt_almostAnalyticExt_snd m f x y)
      lam R (eps n) hR_pos.le (heps_pos n) (heps_lt1 n)
      (fun y ↦ ⟨almostAnalyticExt_eq_zero_of_notMem_tsupport m (fun hx ↦ by
          linarith [hR_pos, (hsuppR hx).1]) y,
        almostAnalyticExt_eq_zero_of_notMem_tsupport m (fun hx ↦ by
          linarith [hR_pos, (hsuppR hx).2]) y⟩)
      (fun x ↦ ⟨almostAnalyticExt_eq_zero_of_two_le_abs m f x (by norm_num),
        almostAnalyticExt_eq_zero_of_two_le_abs m f x (by norm_num)⟩)
  have hLHS_tend : Tendsto
      (fun n : ℕ ↦
        ∫ x in -(R + 1)..(R + 1),
          ((∫ y in -2..-(eps n), (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
              ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1) +
            (∫ y in (eps n)..2, (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
              ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1)))
      atTop (𝓝 (2 * ∫ x : ℝ, ∫ y : ℝ, F x y)) := by
    have hcongr : ∀ n : ℕ,
        (∫ x in -(R + 1)..(R + 1),
          ((∫ y in -2..-(eps n), (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
              ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1) +
            (∫ y in (eps n)..2, (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
              ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1))) =
        2 * ∫ x in -(R + 1)..(R + 1),
          ((∫ y in -2..-(eps n), F x y) + (∫ y in (eps n)..2, F x y)) := by
      intro n
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have heq_xy : ∀ y : ℝ,
          (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
            ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1 = 2 * F x y := by
        intro y
        dsimp [F]
        rw [← two_mul_dbarAlmostAnalyticExt_eq]
        ring
      rw [intervalIntegral.integral_congr (fun y _ ↦ heq_xy y),
        intervalIntegral.integral_congr (fun y _ ↦ heq_xy y),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
    simp_rw [hcongr]
    exact (tendsto_strip_integral_double hF_meas hFy_meas M hM_nonneg hF_bound
      R hR_pos hF_supp_x hF_supp_y).const_mul 2
  obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := almostAnalyticExt_sub_self_bound hf hsupp
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ :=
    exists_bound_iteratedDeriv hf hsupp 1 (Nat.succ_le_succ (Nat.zero_le m))
  have hLip : ∀ x : ℝ, ‖f x - f lam‖ ≤ C₂ * |x - lam| := by
    intro x
    have h1m : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) + 1 := le_add_of_nonneg_left bot_le
    have hdiff : ∀ t : ℝ, DifferentiableAt ℝ f t :=
      fun t ↦ (hf.of_le h1m).differentiable one_ne_zero t
    have hderiv_b : ∀ t : ℝ, ‖deriv f t‖ ≤ C₂ := by
      intro t
      simpa [iteratedDeriv_one] using hC₂ t
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (fun t _ ↦ hdiff t) (fun t _ ↦ hderiv_b t)
      convex_univ (Set.mem_univ lam) (Set.mem_univ x)
  let G₁ : ℕ → ℝ → ℂ := fun n x ↦
    (I * ((x - lam : ℝ) : ℂ) *
        (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)) -
      (eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
        (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))) /
      (((x - lam) ^ 2 + (eps n) ^ 2 : ℝ) : ℂ)
  have hG₁_cont : ∀ n : ℕ, Continuous (G₁ n) := by
    intro n
    have hden_ne : ∀ x : ℝ, (((x - lam) ^ 2 + (eps n) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      fun x ↦ Complex.ofReal_ne_zero.mpr
        (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (heps_pos n))))
    have hA_cont : ∀ y : ℝ, Continuous (fun x : ℝ ↦ almostAnalyticExt m f x y) := by
      intro y
      simp_rw [almostAnalyticExt_def]
      exact continuous_const.mul (continuous_range_sum (m + 1)
        (fun j (x : ℝ) ↦ ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x)
        fun j hj ↦ continuous_const.mul (hf.continuous_iteratedDeriv j (Nat.cast_le.mpr
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)))))
    have hf_cont : Continuous f := hf.continuous
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const)) hden_ne
    have hterm_a : Continuous (fun x : ℝ ↦
        I * ((x - lam : ℝ) : ℂ) *
          (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n))) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const))).mul
        ((hA_cont (-(eps n))).sub (hA_cont (eps n))))
    have hterm_b : Continuous (fun x : ℝ ↦
        (eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
          (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))) :=
      continuous_const.mul
        ((((hA_cont (-(eps n))).sub hf_cont).add ((hA_cont (eps n)).sub hf_cont)).add
          ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℂ)).mul
            (hf_cont.sub (continuous_const : Continuous fun _ : ℝ ↦ f lam))))
    exact hterm_a.sub hterm_b
  have hG₁_meas : ∀ n : ℕ, AEStronglyMeasurable (G₁ n)
      ((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))) :=
    fun n ↦ (hG₁_cont n).aestronglyMeasurable
  have hG₁_bound : ∀ n : ℕ, ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))),
      ‖G₁ n x‖ ≤ 4 * C₁ + 2 * C₂ := by
    intro n
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have he := heps_pos n
    have he1 := (heps_lt1 n).le
    have hden_pos : 0 < (x - lam) ^ 2 + (eps n) ^ 2 := by positivity
    have hdiff_A : ‖almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)‖ ≤
        2 * C₁ * eps n := by
      have h1 := hC₁ x (-(eps n)) (by rw [abs_neg, abs_of_pos he]; exact he1)
      have h2 := hC₁ x (eps n) (by rw [abs_of_pos he]; exact he1)
      rw [abs_neg, abs_of_pos he] at h1
      rw [abs_of_pos he] at h2
      calc ‖almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)‖
          = ‖(almostAnalyticExt m f x (-(eps n)) - f x) -
              (almostAnalyticExt m f x (eps n) - f x)‖ := by ring_nf
        _ ≤ ‖almostAnalyticExt m f x (-(eps n)) - f x‖ +
              ‖almostAnalyticExt m f x (eps n) - f x‖ := norm_sub_le _ _
        _ ≤ C₁ * eps n + C₁ * eps n := add_le_add h1 h2
        _ = 2 * C₁ * eps n := by ring
    have h1_e : ‖almostAnalyticExt m f x (-(eps n)) - f x‖ ≤ C₁ * eps n := by
      simpa [abs_of_pos he] using hC₁ x (-(eps n)) (by rw [abs_neg, abs_of_pos he]; exact he1)
    have h2_e : ‖almostAnalyticExt m f x (eps n) - f x‖ ≤ C₁ * eps n := by
      simpa [abs_of_pos he] using hC₁ x (eps n) (by rw [abs_of_pos he]; exact he1)
    have hnum_le :
        ‖I * ((x - lam : ℝ) : ℂ) *
            (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)) -
          (eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
            (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))‖ ≤
        (4 * C₁ + 2 * C₂) * ((x - lam) ^ 2 + (eps n) ^ 2) := by
      have hcross : |x - lam| * eps n ≤ (x - lam) ^ 2 + (eps n) ^ 2 := by
        nlinarith [sq_abs (x - lam)]
      have hsq : (eps n) ^ 2 ≤ (x - lam) ^ 2 + (eps n) ^ 2 := by
        linarith [sq_nonneg (x - lam)]
      have ht1 : ‖I * ((x - lam : ℝ) : ℂ) *
          (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n))‖ ≤
          2 * C₁ * ((x - lam) ^ 2 + (eps n) ^ 2) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |x - lam| * ‖almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)‖
            ≤ |x - lam| * (2 * C₁ * eps n) :=
              mul_le_mul_of_nonneg_left hdiff_A (abs_nonneg _)
          _ = 2 * C₁ * (|x - lam| * eps n) := by ring
          _ ≤ 2 * C₁ * ((x - lam) ^ 2 + (eps n) ^ 2) :=
              mul_le_mul_of_nonneg_left hcross (by positivity)
      have ht2 : ‖(eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
            (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))‖ ≤
          (2 * C₁ + 2 * C₂) * ((x - lam) ^ 2 + (eps n) ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
        have hbr12 : ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x)‖ ≤
            ‖almostAnalyticExt m f x (-(eps n)) - f x‖ +
              ‖almostAnalyticExt m f x (eps n) - f x‖ := norm_add_le _ _
        have hbr123 : ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam)‖ ≤
            ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x)‖ + ‖(2 : ℂ) * (f x - f lam)‖ :=
          norm_add_le _ _
        have hbr2 : ‖(2 : ℂ) * (f x - f lam)‖ = 2 * ‖f x - f lam‖ := by
          rw [norm_mul, Complex.norm_ofNat]
        have hbr : ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam)‖ ≤
            2 * C₁ * eps n + 2 * C₂ * |x - lam| := by
          calc ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
                  (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam)‖
              ≤ ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
                    (almostAnalyticExt m f x (eps n) - f x)‖ +
                  ‖(2 : ℂ) * (f x - f lam)‖ := hbr123
            _ ≤ (‖almostAnalyticExt m f x (-(eps n)) - f x‖ +
                    ‖almostAnalyticExt m f x (eps n) - f x‖) +
                  2 * ‖f x - f lam‖ := by
                rw [hbr2]
                exact add_le_add hbr12 le_rfl
            _ ≤ (C₁ * eps n + C₁ * eps n) + 2 * (C₂ * |x - lam|) :=
                add_le_add (add_le_add h1_e h2_e) (mul_le_mul_of_nonneg_left (hLip x) (by norm_num))
            _ = 2 * C₁ * eps n + 2 * C₂ * |x - lam| := by ring
        calc eps n * ‖(almostAnalyticExt m f x (-(eps n)) - f x) +
                (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam)‖
            ≤ eps n * (2 * C₁ * eps n + 2 * C₂ * |x - lam|) :=
              mul_le_mul_of_nonneg_left hbr he.le
          _ = 2 * C₁ * (eps n) ^ 2 + 2 * C₂ * (|x - lam| * eps n) := by ring
          _ ≤ 2 * C₁ * ((x - lam) ^ 2 + (eps n) ^ 2) +
                2 * C₂ * ((x - lam) ^ 2 + (eps n) ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
                (mul_le_mul_of_nonneg_left hcross (by positivity))
          _ = (2 * C₁ + 2 * C₂) * ((x - lam) ^ 2 + (eps n) ^ 2) := by ring
      calc ‖I * ((x - lam : ℝ) : ℂ) *
              (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)) -
            (eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))‖
          ≤ ‖I * ((x - lam : ℝ) : ℂ) *
              (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n))‖ +
            ‖(eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))‖ := norm_sub_le _ _
        _ ≤ 2 * C₁ * ((x - lam) ^ 2 + (eps n) ^ 2) +
              (2 * C₁ + 2 * C₂) * ((x - lam) ^ 2 + (eps n) ^ 2) := add_le_add ht1 ht2
        _ = (4 * C₁ + 2 * C₂) * ((x - lam) ^ 2 + (eps n) ^ 2) := by ring
    dsimp [G₁]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    exact div_le_of_le_mul₀ hden_pos.le (by positivity) hnum_le
  have hG₁_lim : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))),
      Tendsto (fun n ↦ G₁ n x) atTop (𝓝 0) := by
    have hae_lam : ∀ᵐ x : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1))),
        x ≠ lam :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [ne_eq]))
    filter_upwards [hae_lam] with x hx_ne
    have hA_cont : Continuous (fun y : ℝ ↦ almostAnalyticExt m f x y) := by
      simp_rw [almostAnalyticExt_def]
      exact (Complex.continuous_ofReal.comp hsCutoff_continuous).mul (continuous_range_sum (m + 1)
        (fun j (y : ℝ) ↦ ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x)
        fun j _ ↦ (((continuous_const.mul Complex.continuous_ofReal).pow j).div_const _).mul
          continuous_const)
    have hA_neg : Tendsto (fun n : ℕ ↦ almostAnalyticExt m f x (-(eps n))) atTop (𝓝 (f x)) := by
      have h0 : almostAnalyticExt m f x (-0) = f x := by simp
      rw [← h0]
      exact hA_cont.continuousAt.tendsto.comp heps_tend.neg
    have hA_pos : Tendsto (fun n : ℕ ↦ almostAnalyticExt m f x (eps n)) atTop (𝓝 (f x)) := by
      have h0 : almostAnalyticExt m f x 0 = f x := almostAnalyticExt_zero_right m f x
      rw [← h0]
      exact hA_cont.continuousAt.tendsto.comp heps_tend
    have hden_ne : (((x - lam) ^ 2 + (0 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hsub : x - lam ≠ 0 := sub_ne_zero.mpr hx_ne
      exact_mod_cast (by positivity : (x - lam) ^ 2 + (0 : ℝ) ^ 2 ≠ 0)
    have hden_tend : Tendsto (fun n : ℕ ↦ (((x - lam) ^ 2 + (eps n) ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (((x - lam) ^ 2 + (0 : ℝ) ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (heps_tend.pow 2))
    have hnum_tend : Tendsto
        (fun n : ℕ ↦
          I * ((x - lam : ℝ) : ℂ) *
              (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)) -
            (eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
              (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam)))
        atTop (𝓝 0) := by
      have heps_c : Tendsto (fun n : ℕ ↦ (eps n : ℂ)) atTop (𝓝 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp heps_tend
      have h1 : Tendsto (fun n : ℕ ↦ I * ((x - lam : ℝ) : ℂ) *
          (almostAnalyticExt m f x (-(eps n)) - almostAnalyticExt m f x (eps n)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := I * ((x - lam : ℝ) : ℂ))).mul (hA_neg.sub hA_pos)
      have h2 : Tendsto (fun n : ℕ ↦ (eps n : ℂ) * ((almostAnalyticExt m f x (-(eps n)) - f x) +
          (almostAnalyticExt m f x (eps n) - f x) + (2 : ℂ) * (f x - f lam))) atTop (𝓝 0) := by
        simpa using heps_c.mul (((hA_neg.sub tendsto_const_nhds).add
          (hA_pos.sub tendsto_const_nhds)).add tendsto_const_nhds)
      simpa using h1.sub h2
    have hdiv_t : Tendsto (fun n : ℕ ↦ G₁ n x) atTop
        (𝓝 ((0 : ℂ) / (((x - lam) ^ 2 + (0 : ℝ) ^ 2 : ℝ) : ℂ))) :=
      hnum_tend.div hden_tend hden_ne
    rw [zero_div] at hdiv_t
    exact hdiv_t
  have hG₁_int_tend : Tendsto (fun n : ℕ ↦ ∫ x in -(R + 1)..(R + 1), G₁ n x) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure ℝ).restrict (Set.Ioc (-(R + 1)) (R + 1)))
      (fun _ ↦ 4 * C₁ + 2 * C₂) hG₁_meas
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      hG₁_bound hG₁_lim
    simpa only [intervalIntegral.integral_of_le hleR, integral_zero] using hdom
  have hRHS_tend : Tendsto
      (fun n : ℕ ↦
        ∫ x in -(R + 1)..(R + 1),
          (I * almostAnalyticExt m f x (-(eps n)) *
              ((x : ℂ) + I * (-(eps n) : ℝ) - (lam : ℂ))⁻¹ ^ 1 -
            I * almostAnalyticExt m f x (eps n) *
              ((x : ℂ) + I * (eps n : ℝ) - (lam : ℂ))⁻¹ ^ 1))
      atTop (𝓝 (-2 * (Real.pi : ℂ) * f lam)) := by
    have hcongr_rhs : ∀ n : ℕ,
        (∫ x in -(R + 1)..(R + 1),
          (I * almostAnalyticExt m f x (-(eps n)) *
              ((x : ℂ) + I * (-(eps n) : ℝ) - (lam : ℂ))⁻¹ ^ 1 -
            I * almostAnalyticExt m f x (eps n) *
              ((x : ℂ) + I * (eps n : ℝ) - (lam : ℂ))⁻¹ ^ 1)) =
        (∫ x in -(R + 1)..(R + 1), G₁ n x) +
          (-2 * f lam) * ((∫ x in -(R + 1)..(R + 1),
            eps n / ((x - lam) ^ 2 + (eps n) ^ 2)) : ℝ) := by
      intro n
      have hsplit_n : ∀ x : ℝ,
          I * almostAnalyticExt m f x (-(eps n)) *
              ((x : ℂ) + I * (-(eps n) : ℝ) - (lam : ℂ))⁻¹ ^ 1 -
            I * almostAnalyticExt m f x (eps n) *
              ((x : ℂ) + I * (eps n : ℝ) - (lam : ℂ))⁻¹ ^ 1 =
          G₁ n x + (-2 * f lam) * ((eps n / ((x - lam) ^ 2 + (eps n) ^ 2) : ℝ) : ℂ) := by
        intro x
        rw [boundary_split_identity _ _ x lam (eps n) (heps_pos n)]
        dsimp [G₁]
        push_cast
        have hden : (((x - lam : ℝ) : ℂ) ^ 2 + ((eps n : ℝ) : ℂ) ^ 2) ≠ 0 := by
          exact_mod_cast (by positivity : (x - lam) ^ 2 + (eps n) ^ 2 ≠ 0)
        field_simp [hden]
        ring
      have hi1 : IntervalIntegrable (G₁ n) volume (-(R + 1)) (R + 1) :=
        (hG₁_cont n).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun x : ℝ ↦ (-2 * f lam) * ((eps n / ((x - lam) ^ 2 + (eps n) ^ 2) : ℝ) : ℂ))
          volume (-(R + 1)) (R + 1) := by
        refine (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.div ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const)
            fun x ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
              (sq_pos_of_pos (heps_pos n)))))).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr (fun x _ ↦ hsplit_n x),
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]
    simp_rw [hcongr_rhs]
    have harc_tend : Tendsto
        (fun n : ℕ ↦ ((∫ x in -(R + 1)..(R + 1), eps n / ((x - lam) ^ 2 + (eps n) ^ 2) : ℝ) : ℂ))
        atTop (𝓝 (Real.pi : ℂ)) := by
      have hreal : Tendsto
          (fun n : ℕ ↦ ∫ x in -(R + 1)..(R + 1), eps n / ((x - lam) ^ 2 + (eps n) ^ 2))
          atTop (𝓝 Real.pi) := by
        have heq_arc : ∀ n : ℕ,
            (∫ x in -(R + 1)..(R + 1), eps n / ((x - lam) ^ 2 + (eps n) ^ 2)) =
            Real.arctan ((R + 1 - lam) / eps n) - Real.arctan (-(R + 1 + lam) / eps n) :=
          fun n ↦ intervalIntegral_eps_div_sq_add_sq lam R (eps n) hR_pos.le (heps_pos n)
        simp_rw [heq_arc]
        exact tendsto_arctan_sub_arctan_pi lam R hlamR
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hlim_eq : (0 : ℂ) + (-2 * f lam) * (Real.pi : ℂ) = -2 * (Real.pi : ℂ) * f lam := by ring
    simpa only [hlim_eq] using hG₁_int_tend.add (harc_tend.const_mul (-2 * f lam))
  have hLHS_eq_RHS :
      (fun n : ℕ ↦
        ∫ x in -(R + 1)..(R + 1),
          ((∫ y in -2..-(eps n), (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
              ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1) +
            (∫ y in (eps n)..2, (dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y) *
              ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ 1))) =
      fun n : ℕ ↦
        ∫ x in -(R + 1)..(R + 1),
          (I * almostAnalyticExt m f x (-(eps n)) *
              ((x : ℂ) + I * (-(eps n) : ℝ) - (lam : ℂ))⁻¹ ^ 1 -
            I * almostAnalyticExt m f x (eps n) *
              ((x : ℂ) + I * (eps n : ℝ) - (lam : ℂ))⁻¹ ^ 1) :=
    funext hstrip
  rw [hLHS_eq_RHS] at hLHS_tend
  have h2int : 2 * ∫ x : ℝ, ∫ y : ℝ, F x y = -2 * (Real.pi : ℂ) * f lam :=
    tendsto_nhds_unique hLHS_tend hRHS_tend
  have hdiv_eq :
      (∫ x : ℝ, ∫ y : ℝ, dbarAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))) =
      ∫ x : ℝ, ∫ y : ℝ, F x y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    simp [F, div_eq_mul_inv]
  rw [hdiv_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc -(1 / (Real.pi : ℂ)) * ∫ x : ℝ, ∫ y : ℝ, F x y
      = -(1 / (2 * (Real.pi : ℂ))) * (2 * ∫ x : ℝ, ∫ y : ℝ, F x y) := by ring
    _ = -(1 / (2 * (Real.pi : ℂ))) * (-2 * (Real.pi : ℂ) * f lam) := by rw [h2int]
    _ = f lam := by field_simp [hpi]

private lemma integral_prod_dbar_eq {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) (lam : ℝ) :
    (∫ p : ℝ × ℝ,
      dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)) =
    ∫ x : ℝ, ∫ y : ℝ,
      dbarAlmostAnalyticExt m f x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) :=
  MeasureTheory.integral_prod _ (integrable_dbarAlmostAnalyticExt_div_pow hkm hf hsupp lam)

private lemma hasDerivAt_integral_dbar_div_pow {m k : ℕ} (hkm : k + 2 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) (lam : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ p : ℝ × ℝ,
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (t : ℂ))⁻¹ ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * ∫ p : ℝ × ℝ,
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2))
      lam := by
  rw [hasDerivAt_iff_tendsto_slope]
  let Q : ℝ → ℝ × ℝ → ℂ := fun t p ↦ (t - lam)⁻¹ •
    (dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (t : ℂ))⁻¹ ^ (k + 1) -
      dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1))
  have hslope_eq : ∀ᶠ t in 𝓝[≠] lam,
      slope (fun u : ℝ ↦ ∫ p : ℝ × ℝ,
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (u : ℂ))⁻¹ ^ (k + 1))
        lam t =
      ∫ p : ℝ × ℝ, Q t p := by
    refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
    have hint_t : Integrable (fun p : ℝ × ℝ ↦
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (t : ℂ))⁻¹ ^ (k + 1))
        volume :=
      integrable_dbarAlmostAnalyticExt_div_pow (by omega : k + 1 ≤ m) hf hsupp t
    have hint_l : Integrable (fun p : ℝ × ℝ ↦
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1))
        volume :=
      integrable_dbarAlmostAnalyticExt_div_pow (by omega : k + 1 ≤ m) hf hsupp lam
    rw [slope_def_module, ← integral_sub hint_t hint_l, ← integral_smul]
  have hQ_meas : ∀ᶠ t in 𝓝[≠] lam,
      AEStronglyMeasurable (Q t) ((volume : Measure ℝ).prod volume) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (t : ℂ))⁻¹ ^ (k + 1))
        ((volume : Measure ℝ).prod volume) :=
      aestronglyMeasurable_dbarAlmostAnalyticExt_div_pow hf t
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1))
        ((volume : Measure ℝ).prod volume) :=
      aestronglyMeasurable_dbarAlmostAnalyticExt_div_pow hf lam
    exact (hm1.sub hm2).const_smul (t - lam)⁻¹
  obtain ⟨R, _, _, hsuppR⟩ := exists_radius_tsupport_subset_Icc hsupp lam
  obtain ⟨M, hM_nonneg, hM⟩ := exists_bound_dbarAlmostAnalyticExt_mul_inv_pow hkm hf hsupp
  let bound : ℝ × ℝ → ℝ :=
    Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-2 : ℝ) 2) (fun _ ↦ ((k + 1 : ℕ) : ℝ) * M)
  have hbound_int : Integrable bound ((volume : Measure ℝ).prod volume) := by
    refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_const ?_)
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hzero : (volume : Measure ℝ).prod volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    have hset : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
    rw [hset, Measure.prod_prod, measure_singleton, mul_zero]
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.2 ≠ 0 :=
    ae_iff.mpr (by simp [ne_eq, hzero])
  have hQ_bound : ∀ᶠ t in 𝓝[≠] lam, ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      ‖Q t p‖ ≤ bound p := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have ht_ne : ((t - lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht)
    filter_upwards [hae] with ⟨x, y⟩ hy
    let z : ℂ := (x : ℂ) + I * (y : ℂ)
    have hzt : z - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp [z, hy] at him
    have hzl : z - (lam : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp [z, hy] at him
    have hsub_inv : (z - (t : ℂ))⁻¹ - (z - (lam : ℂ))⁻¹ =
        ((t - lam : ℝ) : ℂ) * ((z - (t : ℂ))⁻¹ * (z - (lam : ℂ))⁻¹) := by
      field_simp [hzt, hzl]
      push_cast
      ring
    have hQ_eq : Q t (x, y) = dbarAlmostAnalyticExt m f x y *
        ∑ j ∈ Finset.range (k + 1),
          (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j) := by
      have hgeom := geom_sum₂_mul ((z - (t : ℂ))⁻¹) ((z - (lam : ℂ))⁻¹) (k + 1)
      have hmul_sum :
          ((z - (t : ℂ))⁻¹ * (z - (lam : ℂ))⁻¹) *
            ∑ j ∈ Finset.range (k + 1),
              (z - (t : ℂ))⁻¹ ^ j * (z - (lam : ℂ))⁻¹ ^ (k - j) =
          ∑ j ∈ Finset.range (k + 1),
            (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub_eq : k - j + 1 = k + 1 - j := by omega
        calc ((z - (t : ℂ))⁻¹ * (z - (lam : ℂ))⁻¹) *
              ((z - (t : ℂ))⁻¹ ^ j * (z - (lam : ℂ))⁻¹ ^ (k - j))
            = ((z - (t : ℂ))⁻¹ ^ j * (z - (t : ℂ))⁻¹) *
                ((z - (lam : ℂ))⁻¹ ^ (k - j) * (z - (lam : ℂ))⁻¹) := by ring
          _ = (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k - j + 1) := by
              rw [← pow_succ, ← pow_succ]
          _ = (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j) := by
              rw [hsub_eq]
      have ht_neC : (t : ℂ) - (lam : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ht
      dsimp only [Q]
      rw [Complex.real_smul, ← mul_sub (dbarAlmostAnalyticExt m f x y), ← hgeom, hsub_inv]
      push_cast
      calc (((t : ℂ) - (lam : ℂ))⁻¹ * (dbarAlmostAnalyticExt m f x y *
              ((∑ j ∈ Finset.range (k + 1),
                  (z - (t : ℂ))⁻¹ ^ j * (z - (lam : ℂ))⁻¹ ^ (k - j)) *
                (((t : ℂ) - (lam : ℂ)) * ((z - (t : ℂ))⁻¹ * (z - (lam : ℂ))⁻¹)))))
          = (((t : ℂ) - (lam : ℂ))⁻¹ * ((t : ℂ) - (lam : ℂ))) *
              (dbarAlmostAnalyticExt m f x y * (((z - (t : ℂ))⁻¹ * (z - (lam : ℂ))⁻¹) *
                ∑ j ∈ Finset.range (k + 1),
                  (z - (t : ℂ))⁻¹ ^ j * (z - (lam : ℂ))⁻¹ ^ (k - j))) := by ring
        _ = 1 * (dbarAlmostAnalyticExt m f x y *
              ∑ j ∈ Finset.range (k + 1),
                (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j)) := by
            rw [inv_mul_cancel₀ ht_neC, hmul_sum]
        _ = _ := one_mul _
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hinv_t : ‖(z - (t : ℂ))⁻¹‖ ≤ |y|⁻¹ := by
      have him : |(z - (t : ℂ)).im| = |y| := by simp [z]
      rw [norm_inv]
      exact inv_anti₀ hy_pos (him ▸ Complex.abs_im_le_norm _)
    have hinv_l : ‖(z - (lam : ℂ))⁻¹‖ ≤ |y|⁻¹ := by
      have him : |(z - (lam : ℂ)).im| = |y| := by simp [z]
      rw [norm_inv]
      exact inv_anti₀ hy_pos (him ▸ Complex.abs_im_le_norm _)
    have hsum_le :
        ‖∑ j ∈ Finset.range (k + 1),
          (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j)‖ ≤
        ((k + 1 : ℕ) : ℝ) * (|y|⁻¹) ^ (k + 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ j ∈ Finset.range (k + 1),
          ‖(z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j)‖ ≤
          (|y|⁻¹) ^ (k + 2) := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : j + 1 + (k + 1 - j) = k + 2 := by omega
        calc ‖(z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j)‖
            = ‖(z - (t : ℂ))⁻¹‖ ^ (j + 1) * ‖(z - (lam : ℂ))⁻¹‖ ^ (k + 1 - j) := by
              rw [norm_mul, norm_pow, norm_pow]
          _ ≤ (|y|⁻¹) ^ (j + 1) * (|y|⁻¹) ^ (k + 1 - j) := by gcongr
          _ = (|y|⁻¹) ^ (j + 1 + (k + 1 - j)) := (pow_add _ _ _).symm
          _ = (|y|⁻¹) ^ (k + 2) := by rw [hexp]
      calc ∑ j ∈ Finset.range (k + 1),
              ‖(z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j)‖
          ≤ ∑ _j ∈ Finset.range (k + 1), (|y|⁻¹) ^ (k + 2) := Finset.sum_le_sum hterm_le
        _ = ((k + 1 : ℕ) : ℝ) * (|y|⁻¹) ^ (k + 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [bound]
    by_cases hp : (x, y) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hp]
      calc ‖Q t (x, y)‖
          = ‖dbarAlmostAnalyticExt m f x y‖ *
              ‖∑ j ∈ Finset.range (k + 1),
                (z - (t : ℂ))⁻¹ ^ (j + 1) * (z - (lam : ℂ))⁻¹ ^ (k + 1 - j)‖ := by
            rw [hQ_eq, norm_mul]
        _ ≤ ‖dbarAlmostAnalyticExt m f x y‖ * (((k + 1 : ℕ) : ℝ) * (|y|⁻¹) ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ = ((k + 1 : ℕ) : ℝ) * (‖dbarAlmostAnalyticExt m f x y‖ * (|y|⁻¹) ^ (k + 2)) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * M :=
            mul_le_mul_of_nonneg_left (hM x hy) (Nat.cast_nonneg _)
    · rw [Set.indicator_of_notMem hp]
      have h0 : dbarAlmostAnalyticExt m f x y = 0 := by
        rcases not_and_or.mp hp with hx_not | hy_not
        · exact dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport m
            (fun h ↦ hx_not (hsuppR h)) y
        · exact dbarAlmostAnalyticExt_eq_zero_of_two_lt_abs m f x
            (not_le.mp fun h ↦ hy_not (abs_le.mp h))
      simp [Q, h0]
  have hQ_lim : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      Tendsto (fun t ↦ Q t p) (𝓝[≠] lam)
        (𝓝 (dbarAlmostAnalyticExt m f p.1 p.2 *
          (((k + 1 : ℕ) : ℂ) * ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2)))) := by
    filter_upwards [hae] with ⟨x, y⟩ hy
    let g : ℝ → ℂ := fun u ↦ ((x : ℂ) + I * (y : ℂ) - (u : ℂ))⁻¹ ^ (k + 1)
    have hzl : (x : ℂ) + I * (y : ℂ) - (lam : ℂ) ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp [hy] at him
    have hden : HasDerivAt (fun u : ℝ ↦ (x : ℂ) + I * (y : ℂ) - (u : ℂ)) (-1) lam := by
      simpa [Pi.sub_def, Function.comp_def, Complex.ofRealCLM_apply] using
        (hasDerivAt_const lam ((x : ℂ) + I * (y : ℂ))).sub
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt lam (hasDerivAt_id lam))
    have hpow : HasDerivAt g
        (((k + 1 : ℕ) : ℂ) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2)) lam := by
      convert (hden.inv hzl).pow (k + 1) using 1
      simp only [Pi.inv_apply, Nat.add_sub_cancel, neg_neg, one_div, ← inv_pow]
      ring
    have hQ_slope : (fun t ↦ Q t (x, y)) =
        fun t ↦ dbarAlmostAnalyticExt m f x y * slope g lam t := by
      ext t
      dsimp [Q, g]
      rw [slope_def_module, ← mul_sub, mul_smul_comm, Complex.real_smul]
    rw [hQ_slope]
    exact tendsto_const_nhds.mul hpow.tendsto_slope
  have hdom := tendsto_integral_filter_of_dominated_convergence
    bound hQ_meas hQ_bound hbound_int hQ_lim
  have hlim_eq :
      (∫ a : ℝ × ℝ, dbarAlmostAnalyticExt m f a.1 a.2 *
        (((k + 1 : ℕ) : ℂ) * ((a.1 : ℂ) + I * (a.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2))
        ∂((volume : Measure ℝ).prod volume)) =
      ((k + 1 : ℕ) : ℂ) * ∫ p : ℝ × ℝ,
        dbarAlmostAnalyticExt m f p.1 p.2 *
          ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    ring
  rw [hlim_eq] at hdom
  exact hdom.congr' (hslope_eq.mono fun _ ht ↦ ht.symm)

/-- Iterated-resolvent Helffer–Sjöstrand identity: for `k + 1 ≤ m` and `f ∈ C_c^{m+1}(ℝ)`,
`-(1 / π) ∫_ℝ ∫_ℝ ∂_z̄ f̃_m(x, y) (x + iy - λ)^{-(k+1)} dy dx = (k!)⁻¹ f^{(k)}(λ)`. -/
theorem scalar_helfferSjostrand_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) (lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ x : ℝ, ∫ y : ℝ,
        dbarAlmostAnalyticExt m f x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) =
      (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f lam := by
  induction k generalizing lam with
  | zero =>
    simpa [div_eq_mul_inv] using scalar_helfferSjostrand hkm hf hsupp lam
  | succ k ih =>
    have hkm' : k + 1 ≤ m := by omega
    have hderiv_int := hasDerivAt_integral_dbar_div_pow hkm hf hsupp lam
    have hG1 : HasDerivAt
        (fun t : ℝ ↦ -(1 / (Real.pi : ℂ)) * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (t : ℂ))⁻¹ ^ (k + 1))
        (-(1 / (Real.pi : ℂ)) * (((k + 1 : ℕ) : ℂ) * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt m f p.1 p.2 *
            ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2)))
        lam :=
      hderiv_int.const_mul _
    have hG_eq :
        (fun t : ℝ ↦ -(1 / (Real.pi : ℂ)) * ∫ p : ℝ × ℝ,
          dbarAlmostAnalyticExt m f p.1 p.2 * ((p.1 : ℂ) + I * (p.2 : ℂ) - (t : ℂ))⁻¹ ^ (k + 1)) =
        fun t : ℝ ↦ (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f t := by
      ext t
      rw [integral_prod_dbar_eq hkm' hf hsupp t]
      exact ih hkm' t
    have hlt : (k : WithTop ℕ∞) < ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : k < m + 1)
    have hf_k : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f lam) lam := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv k hlt lam).hasDerivAt
    have hG2 : HasDerivAt (fun t : ℝ ↦ (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f t)
        ((Nat.factorial k : ℂ)⁻¹ * iteratedDeriv (k + 1) f lam) lam :=
      hf_k.const_mul _
    rw [hG_eq] at hG1
    have huniq := hG1.unique hG2
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [← integral_prod_dbar_eq hkm hf hsupp lam]
    calc -(1 / (Real.pi : ℂ)) * ∫ p : ℝ × ℝ,
            dbarAlmostAnalyticExt m f p.1 p.2 *
              ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2)
        = ((k + 1 : ℕ) : ℂ)⁻¹ * (-(1 / (Real.pi : ℂ)) * (((k + 1 : ℕ) : ℂ) * ∫ p : ℝ × ℝ,
            dbarAlmostAnalyticExt m f p.1 p.2 *
              ((p.1 : ℂ) + I * (p.2 : ℂ) - (lam : ℂ))⁻¹ ^ (k + 2))) := by
          field_simp [hk_ne]
      _ = ((k + 1 : ℕ) : ℂ)⁻¹ * ((Nat.factorial k : ℂ)⁻¹ * iteratedDeriv (k + 1) f lam) := by
          rw [huniq]
      _ = (Nat.factorial (k + 1) : ℂ)⁻¹ * iteratedDeriv (k + 1) f lam := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc]
          ring

/-- Affine-rescaled iterated resolvent Helffer–Sjöstrand identity: for `s ≠ 0` and `k + 1 ≤ m`,
`-(1 / π) ∫_ℝ ∫_ℝ ∂_z̄ f̃_m(x, y) (s (x + iy) + a - λ)^{-(k+1)} dy dx =
(k! s^{k+1})⁻¹ f^{(k)}((λ - a) / s)`. -/
theorem scalar_helfferSjostrand_rescaled_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0)
    (a lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ x : ℝ, ∫ y : ℝ,
        dbarAlmostAnalyticExt m f x y *
          ((s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) =
      ((Nat.factorial k : ℂ)⁻¹ * (s : ℂ)⁻¹ ^ (k + 1)) *
        iteratedDeriv k f ((lam - a) / s) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hfac : ∀ x y : ℝ,
      ((s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) =
      (s : ℂ)⁻¹ ^ (k + 1) *
        ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1) := by
    intro x y
    have hlin : (s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ) =
        (s : ℂ) * ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ)) := by
      push_cast
      field_simp [hsC]
      ring
    rw [hlin, mul_inv, mul_pow]
  have hint :
      (∫ x : ℝ, ∫ y : ℝ,
        dbarAlmostAnalyticExt m f x y *
          ((s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)) =
      (s : ℂ)⁻¹ ^ (k + 1) * ∫ x : ℝ, ∫ y : ℝ,
        dbarAlmostAnalyticExt m f x y *
          ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1) := by
    have hpull : ∀ x : ℝ,
        (∫ y : ℝ,
          dbarAlmostAnalyticExt m f x y *
            ((s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)) =
        (s : ℂ)⁻¹ ^ (k + 1) * ∫ y : ℝ,
          dbarAlmostAnalyticExt m f x y *
            ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1) := by
      intro x
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hfac x y]
      ring
    simp_rw [hpull, integral_const_mul]
  rw [hint]
  have hbase := scalar_helfferSjostrand_pow hkm hf hsupp ((lam - a) / s)
  calc -(1 / (Real.pi : ℂ)) * ((s : ℂ)⁻¹ ^ (k + 1) * ∫ x : ℝ, ∫ y : ℝ,
          dbarAlmostAnalyticExt m f x y *
            ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1))
      = (s : ℂ)⁻¹ ^ (k + 1) * (-(1 / (Real.pi : ℂ)) * ∫ x : ℝ, ∫ y : ℝ,
          dbarAlmostAnalyticExt m f x y *
            ((x : ℂ) + I * (y : ℂ) - (((lam - a) / s : ℝ) : ℂ))⁻¹ ^ (k + 1)) := by ring
    _ = (s : ℂ)⁻¹ ^ (k + 1) *
          ((Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k f ((lam - a) / s)) := by rw [hbase]
    _ = ((Nat.factorial k : ℂ)⁻¹ * (s : ℂ)⁻¹ ^ (k + 1)) *
          iteratedDeriv k f ((lam - a) / s) := by ring

private lemma iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    let df : ℝ → ℝ := deriv f
    have hderiv : deriv (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ (df t : ℂ) := by
      ext t
      by_cases hf' : DifferentiableAt ℝ f t
      · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf'.hasDerivAt).deriv
      · have hnot : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (f u : ℂ)) t := by
          intro hC
          have hre : DifferentiableAt ℝ (fun u : ℝ ↦ Complex.re (f u : ℂ)) t :=
            Complex.reCLM.differentiableAt.comp t hC
          exact hf' (by simpa using hre)
        dsimp only [df]
        rw [deriv_zero_of_not_differentiableAt hf', deriv_zero_of_not_differentiableAt hnot,
          Complex.ofReal_zero]
    rw [hderiv, ih df x]

/-- Real-valued affine-rescaled iterated resolvent Helffer–Sjöstrand identity for
`f ∈ C_c^{m+1}(ℝ, ℝ)`. -/
theorem scalar_helfferSjostrand_ofReal_rescaled_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0)
    (a lam : ℝ) :
    -(1 / (Real.pi : ℂ)) * ∫ x : ℝ, ∫ y : ℝ,
        dbarAlmostAnalyticExt m (fun t : ℝ ↦ (f t : ℂ)) x y *
          ((s : ℂ) * ((x : ℂ) + I * (y : ℂ)) + (a : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1) =
      ((Nat.factorial k : ℂ)⁻¹ * (s : ℂ)⁻¹ ^ (k + 1)) *
        ((iteratedDeriv k f ((lam - a) / s) : ℝ) : ℂ) := by
  have hfC : ContDiff ℝ (m + 1) (fun t : ℝ ↦ (f t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hsuppC : HasCompactSupport (fun t : ℝ ↦ (f t : ℂ)) :=
    hsupp.comp_left Complex.ofReal_zero
  rw [← iteratedDeriv_ofReal k f ((lam - a) / s)]
  exact scalar_helfferSjostrand_rescaled_pow hkm hfC hsuppC hs a lam

end ScalarHelfferSjostrand

end HelfferSjostrand
