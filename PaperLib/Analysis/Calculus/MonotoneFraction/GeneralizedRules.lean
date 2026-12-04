module

public import PaperLib.Analysis.Calculus.MonotoneFraction.HigherOrder

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Calculus.MonotoneFraction.Basic

/-!
# Generalized Gromov and L'Hôpital Monotonicity Rules for Higher Orders

This module establishes the generalized Gromov monotonicity theorem for higher-order
antiderivatives (`PaperLib.MeasureTheory.higherAntideriv`) and the generalized L'Hôpital
monotonicity rule for higher-order derivatives and Taylor remainders
(`PaperLib.MonotoneFraction.taylorRemWithin`), providing both the integral-reduction proof from
generalized Gromov (together with its reverse implication for continuous integrands) and an
independent purely differential-calculus proof via iterated Cauchy mean-value identities, followed
by concrete exponential non-vacuity witnesses across all orders `n ≥ 1`.

## Main results

* `PaperLib.MonotoneFraction.gen_gromov_monotoneOn`,
  `PaperLib.MonotoneFraction.gen_gromov_strictMonoOn`,
  `PaperLib.MonotoneFraction.gen_gromov_antitoneOn`,
  `PaperLib.MonotoneFraction.gen_gromov_strictAntiOn`: generalized Gromov monotonicity theorem for
  higher-order antiderivatives.
* `PaperLib.MonotoneFraction.gen_lhopital_monotoneOn`,
  `PaperLib.MonotoneFraction.gen_lhopital_strictMonoOn`,
  `PaperLib.MonotoneFraction.gen_lhopital_antitoneOn`,
  `PaperLib.MonotoneFraction.gen_lhopital_strictAntiOn`: generalized L'Hôpital monotonicity rule
  for higher-order derivatives deduced from generalized Gromov.
* `PaperLib.MonotoneFraction.gen_lhopital_monotoneOn_calculus`,
  `PaperLib.MonotoneFraction.gen_lhopital_strictMonoOn_calculus`: independent purely
  differential-calculus proofs of the generalized L'Hôpital rule via iterated Cauchy mean-value
  identities.
* `PaperLib.MonotoneFraction.gen_gromov_continuousOn_monotoneOn_of_gen_lhopital`,
  `PaperLib.MonotoneFraction.gen_gromov_continuousOn_strictMonoOn_of_gen_lhopital`,
  `PaperLib.MonotoneFraction.gromov_ereal_continuousOn_monotoneOn_of_lhopital`,
  `PaperLib.MonotoneFraction.gromov_ereal_continuousOn_strictMonoOn_of_lhopital`: reverse
  deductions of the continuous-integrand Gromov theorems on `ℝ` (`n ≥ 1`) and `EReal` (`n = 1`)
  from L'Hôpital's rule.

## References

* I. Pinelis, *L'Hospital Rules for Monotonicity and the Wilker–Anglesio Inequality*,
  Amer. Math. Monthly 111 (2004), no. 10, 905–909, doi:10.1080/00029890.2004.11920156.
* G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Monotonicity Rules in Calculus*,
  Amer. Math. Monthly 113 (2006), no. 9, 805–816, doi:10.1080/00029890.2006.11920367.
* J. Cheeger, M. Gromov, and M. Taylor, *Finite propagation speed, kernel estimates for functions
  of the Laplace operator, and the geometry of complete Riemannian manifolds*, J. Differential
  Geom. 17 (1982), no. 1, 15–53, doi:10.4310/jdg/1214436699.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2018,
  doi:10.1007/978-3-319-78337-6.
* D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013, doi:10.1007/978-1-4614-6956-8.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib PaperLib.MeasureTheory PaperLib.EReal

namespace PaperLib.MonotoneFraction

/-! ### 1. Generalized Gromov monotonicity theorem for higher-order antiderivatives -/

section GeneralizedGromov

private lemma measurable_sign_pow_sub (c : ℝ) (k : ℕ) :
    Measurable fun t : ℝ ↦ (Real.sign (t - c)) ^ k := by
  have hsign : Measurable Real.sign :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  exact (hsign.comp (measurable_id.sub_const c)).pow_const k

private lemma locallyIntegrableOn_sign_twist {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ}
    {h : ℝ → ℝ} (hh : ContinuousOn h I) (k : ℕ) :
    LocallyIntegrableOn (fun t ↦ (Real.sign (t - c)) ^ k * h t) I := by
  refine (MeasureTheory.locallyIntegrableOn_iff_Icc hI).mpr fun a b ha hb _ ↦ ?_
  have hh_int : Integrable h (volume.restrict (Set.Icc a b)) :=
    (hh.mono (hI.ordConnected.out ha hb)).integrableOn_compact isCompact_Icc
  refine Integrable.mono hh_int
    (((measurable_sign_pow_sub c k).aestronglyMeasurable).mul hh_int.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_pow]
  have hle : ‖Real.sign (t - c)‖ ≤ 1 := by
    rcases Real.sign_apply_eq (t - c) with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  calc ‖Real.sign (t - c)‖ ^ k * ‖h t‖ ≤ 1 ^ k * ‖h t‖ := by gcongr
    _ = ‖h t‖ := by simp

private lemma integral_sign_twist_eq {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ I \ {c}) :
    (∫ t in c..x, (Real.sign (t - c)) ^ k * higherAntideriv k f c t) =
      (Real.sign (x - c)) ^ k * higherAntideriv (k + 1) f c x := by
  rw [← MeasureTheory.integral_higherAntideriv hI hc hf hk hx.1,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne c] with t htc ht_mem
  have htsign : Real.sign (t - c) = Real.sign (x - c) := by
    rcases lt_or_gt_of_ne hx.2 with hlt | hgt
    · rw [Set.uIoc_of_ge hlt.le] at ht_mem
      rw [Real.sign_of_neg (sub_neg.mpr (lt_of_le_of_ne ht_mem.2 htc)),
        Real.sign_of_neg (sub_neg.mpr hlt)]
    · rw [Set.uIoc_of_le hgt.le] at ht_mem
      rw [Real.sign_of_pos (sub_pos.mpr ht_mem.1), Real.sign_of_pos (sub_pos.mpr hgt)]
  rw [htsign]

private lemma sign_pow_ne_zero {r : ℝ} (hr : r ≠ 0) (k : ℕ) : (Real.sign r) ^ k ≠ 0 :=
  pow_ne_zero k (mt Real.sign_eq_zero_iff.mp hr)

/-- **Generalized Gromov monotonicity theorem (`MonotoneOn`)**: if `1 ≤ n`, `I ⊆ ℝ` is convex,
`c ∈ I`, `f, g : ℝ → ℝ` are locally integrable on `I`, `g` has almost-everywhere constant strict
sign on `I`, and `f / g` is monotone outside a Lebesgue-null set, then
`x ↦ higherAntideriv n f c x / higherAntideriv n g c x` is monotone on `I \ {c}`. -/
theorem gen_gromov_monotoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ MonotoneOn (fun t ↦ f t / g t) (I \ N)) :
    MonotoneOn (fun x ↦ higherAntideriv n f c x / higherAntideriv n g c x) (I \ {c}) := by
  have hpos_case : ∀ {F G : ℝ → ℝ}, LocallyIntegrableOn F I → LocallyIntegrableOn G I →
      (∀ᵐ t ∂volume.restrict I, 0 < G t) →
      (∃ N : Set ℝ, volume N = 0 ∧ MonotoneOn (fun t ↦ F t / G t) (I \ N)) →
      MonotoneOn (fun x ↦ higherAntideriv n F c x / higherAntideriv n G c x) (I \ {c}) := by
    intro F G hF_int hG_int hG_pos hFG_mono
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      simpa [higherAntideriv_one] using
        gromov_monotoneOn hI hc hF_int hG_int (Or.inl hG_pos) hFG_mono
    | succ j ih =>
      set k := j + 1
      have hk1 : 1 ≤ k := Nat.succ_pos j
      let f_tw : ℝ → ℝ := fun t ↦ (Real.sign (t - c)) ^ k * higherAntideriv k F c t
      let g_tw : ℝ → ℝ := fun t ↦ (Real.sign (t - c)) ^ k * higherAntideriv k G c t
      have hf_tw_int :=
        locallyIntegrableOn_sign_twist (c := c) hI (continuousOn_higherAntideriv hI hc hF_int hk1) k
      have hg_tw_int :=
        locallyIntegrableOn_sign_twist (c := c) hI (continuousOn_higherAntideriv hI hc hG_int hk1) k
      have hg_tw_pos : ∀ᵐ t ∂volume.restrict I, 0 < g_tw t := by
        rw [ae_restrict_iff' hI.ordConnected.measurableSet]
        filter_upwards [volume.ae_ne c] with t htc htI
        exact MeasureTheory.sign_pow_mul_higherAntideriv_pos_of_ae_pos hI hc hG_int hG_pos hk1
          ⟨htI, htc⟩
      have htw_mono : MonotoneOn (fun t ↦ f_tw t / g_tw t) (I \ {c}) :=
        (ih hk1).congr fun t ht ↦ by
          simp [f_tw, g_tw, mul_div_mul_left _ _ (sign_pow_ne_zero (sub_ne_zero.mpr ht.2) k)]
      refine (gromov_monotoneOn hI hc hf_tw_int hg_tw_int (Or.inl hg_tw_pos)
        ⟨{c}, measure_singleton c, htw_mono⟩).congr fun x hx ↦ ?_
      dsimp only
      rw [integral_sign_twist_eq hI hc hF_int hk1 hx, integral_sign_twist_eq hI hc hG_int hk1 hx,
        mul_div_mul_left _ _ (sign_pow_ne_zero (sub_ne_zero.mpr hx.2) k)]
  rcases hg_sign with hpos | hneg
  · exact hpos_case hf_int hg_int hpos hmono
  · rcases hmono with ⟨N, hN, hfg⟩
    exact (hpos_case hf_int.neg hg_int.neg (hneg.mono fun _ ht ↦ neg_pos.mpr ht)
      ⟨N, hN, hfg.congr fun t _ ↦ by simp [neg_div_neg_eq]⟩).congr
      fun x _ ↦ by simp [neg_div_neg_eq]

/-- **Generalized Gromov monotonicity theorem (`StrictMonoOn`)**: if `1 ≤ n`, `I ⊆ ℝ` is convex,
`c ∈ I`, `f, g : ℝ → ℝ` are locally integrable on `I`, `g` has almost-everywhere constant strict
sign on `I`, and `f / g` is strictly monotone outside a Lebesgue-null set, then
`x ↦ higherAntideriv n f c x / higherAntideriv n g c x` is strictly monotone on `I \ {c}`. -/
theorem gen_gromov_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hmono : ∃ N : Set ℝ, volume N = 0 ∧ StrictMonoOn (fun t ↦ f t / g t) (I \ N)) :
    StrictMonoOn (fun x ↦ higherAntideriv n f c x / higherAntideriv n g c x) (I \ {c}) := by
  have hpos_case : ∀ {F G : ℝ → ℝ}, LocallyIntegrableOn F I → LocallyIntegrableOn G I →
      (∀ᵐ t ∂volume.restrict I, 0 < G t) →
      (∃ N : Set ℝ, volume N = 0 ∧ StrictMonoOn (fun t ↦ F t / G t) (I \ N)) →
      StrictMonoOn (fun x ↦ higherAntideriv n F c x / higherAntideriv n G c x) (I \ {c}) := by
    intro F G hF_int hG_int hG_pos hFG_mono
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      simpa [higherAntideriv_one] using
        gromov_strictMonoOn hI hc hF_int hG_int (Or.inl hG_pos) hFG_mono
    | succ j ih =>
      set k := j + 1
      have hk1 : 1 ≤ k := Nat.succ_pos j
      let f_tw : ℝ → ℝ := fun t ↦ (Real.sign (t - c)) ^ k * higherAntideriv k F c t
      let g_tw : ℝ → ℝ := fun t ↦ (Real.sign (t - c)) ^ k * higherAntideriv k G c t
      have hf_tw_int :=
        locallyIntegrableOn_sign_twist (c := c) hI (continuousOn_higherAntideriv hI hc hF_int hk1) k
      have hg_tw_int :=
        locallyIntegrableOn_sign_twist (c := c) hI (continuousOn_higherAntideriv hI hc hG_int hk1) k
      have hg_tw_pos : ∀ᵐ t ∂volume.restrict I, 0 < g_tw t := by
        rw [ae_restrict_iff' hI.ordConnected.measurableSet]
        filter_upwards [volume.ae_ne c] with t htc htI
        exact MeasureTheory.sign_pow_mul_higherAntideriv_pos_of_ae_pos hI hc hG_int hG_pos hk1
          ⟨htI, htc⟩
      have htw_mono : StrictMonoOn (fun t ↦ f_tw t / g_tw t) (I \ {c}) :=
        (ih hk1).congr fun t ht ↦ by
          simp [f_tw, g_tw, mul_div_mul_left _ _ (sign_pow_ne_zero (sub_ne_zero.mpr ht.2) k)]
      refine (gromov_strictMonoOn hI hc hf_tw_int hg_tw_int (Or.inl hg_tw_pos)
        ⟨{c}, measure_singleton c, htw_mono⟩).congr fun x hx ↦ ?_
      dsimp only
      rw [integral_sign_twist_eq hI hc hF_int hk1 hx, integral_sign_twist_eq hI hc hG_int hk1 hx,
        mul_div_mul_left _ _ (sign_pow_ne_zero (sub_ne_zero.mpr hx.2) k)]
  rcases hg_sign with hpos | hneg
  · exact hpos_case hf_int hg_int hpos hmono
  · rcases hmono with ⟨N, hN, hfg⟩
    exact (hpos_case hf_int.neg hg_int.neg (hneg.mono fun _ ht ↦ neg_pos.mpr ht)
      ⟨N, hN, hfg.congr fun t _ ↦ by simp [neg_div_neg_eq]⟩).congr
      fun x _ ↦ by simp [neg_div_neg_eq]

/-- **Generalized Gromov monotonicity theorem (`AntitoneOn`)**. -/
theorem gen_gromov_antitoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ AntitoneOn (fun t ↦ f t / g t) (I \ N)) :
    AntitoneOn (fun x ↦ higherAntideriv n f c x / higherAntideriv n g c x) (I \ {c}) := by
  rcases hanti with ⟨N, hN, hfg⟩
  have h := gen_gromov_monotoneOn hI hc hn hf_int.neg hg_int hg_sign
    ⟨N, hN, fun s hs t ht hst ↦ by
      simp only [Pi.neg_apply, neg_div, neg_le_neg_iff]; exact hfg hs ht hst⟩
  intro x hx y hy hxy
  simpa [higherAntideriv_neg, neg_div] using h hx hy hxy

/-- **Generalized Gromov monotonicity theorem (`StrictAntiOn`)**. -/
theorem gen_gromov_strictAntiOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_int : LocallyIntegrableOn f I) (hg_int : LocallyIntegrableOn g I)
    (hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < g t) ∨ (∀ᵐ t ∂volume.restrict I, g t < 0))
    (hanti : ∃ N : Set ℝ, volume N = 0 ∧ StrictAntiOn (fun t ↦ f t / g t) (I \ N)) :
    StrictAntiOn (fun x ↦ higherAntideriv n f c x / higherAntideriv n g c x) (I \ {c}) := by
  rcases hanti with ⟨N, hN, hfg⟩
  have h := gen_gromov_strictMonoOn hI hc hn hf_int.neg hg_int hg_sign
    ⟨N, hN, fun s hs t ht hst ↦ by
      simp only [Pi.neg_apply, neg_div, neg_lt_neg_iff]; exact hfg hs ht hst⟩
  intro x hx y hy hxy
  simpa [higherAntideriv_neg, neg_div] using h hx hy hxy

end GeneralizedGromov

/-! ### 2. Generalized L'Hôpital rule via Generalized Gromov and reverse continuous deductions -/

section GeneralizedLHopital

private lemma locallyIntegrableOn_of_ratio_monotoneOn {I : Set ℝ} (hI : Convex ℝ I)
    {n : ℕ} {f g : ℝ → ℝ}
    (hg_int : LocallyIntegrableOn (iteratedDerivWithin n g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    LocallyIntegrableOn (iteratedDerivWithin n f I) I := by
  refine (MeasureTheory.locallyIntegrableOn_iff_Icc hI).mpr fun a b ha hb hab ↦ ?_
  have hsub : Set.Icc a b ⊆ I := hI.ordConnected.out ha hb
  set q : ℝ → ℝ := fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x
  have hq_mono : MonotoneOn q (Set.Icc a b) := hmono.mono hsub
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Icc a b)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hq_mono).aestronglyMeasurable
  have hg_ab : Integrable (iteratedDerivWithin n g I) (volume.restrict (Set.Icc a b)) :=
    hg_int.integrableOn_compact_subset hsub isCompact_Icc
  set C := max ‖q a‖ ‖q b‖
  have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) (le_max_left _ _)
  have hprod : Integrable (fun x ↦ q x * iteratedDerivWithin n g I x)
      (volume.restrict (Set.Icc a b)) := by
    refine Integrable.mono (hg_ab.const_mul C) (hq_meas.mul hg_ab.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hnorm_q : ‖q x‖ ≤ C := by
      simp only [Real.norm_eq_abs, C, abs_le]
      exact ⟨(neg_le_neg (le_max_left |q a| |q b|)).trans
          ((neg_abs_le (q a)).trans (hq_mono ⟨le_rfl, hab⟩ hx hx.1)),
        (hq_mono hx ⟨hab, le_rfl⟩ hx.2).trans
          ((le_abs_self (q b)).trans (le_max_right |q a| |q b|))⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hC_nonneg]
    exact mul_le_mul_of_nonneg_right hnorm_q (norm_nonneg _)
  refine hprod.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun x hx ↦ div_mul_cancel₀ _ (hg_ne x (hsub hx))

/-- **Generalized L'Hôpital monotonicity rule (`MonotoneOn`, via Generalized Gromov)**: if
`1 ≤ n`, `I ⊆ ℝ` is convex, `c ∈ I`, `f, g : ℝ → ℝ` are `n`-times differentiable on `I`,
`iteratedDerivWithin n g I` never vanishes on `I`, and
`x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x` is monotone on `I`, then
`x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x` is monotone on `I \ {c}`. -/
theorem gen_lhopital_monotoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    MonotoneOn (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
      (I \ {c}) := by
  have hg_int := locallyIntegrableOn_iteratedDerivWithin_of_forall_ne_zero hI hn hg_diff hg_ne
  have hf_int := locallyIntegrableOn_of_ratio_monotoneOn hI hg_int hg_ne hmono
  have hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < iteratedDerivWithin n g I t) ∨
      (∀ᵐ t ∂volume.restrict I, iteratedDerivWithin n g I t < 0) :=
    (iteratedDerivWithin_pos_or_neg_of_forall_ne_zero hI hn hg_diff hg_ne).imp
      (ae_restrict_of_forall_mem hI.ordConnected.measurableSet)
      (ae_restrict_of_forall_mem hI.ordConnected.measurableSet)
  refine (gen_gromov_monotoneOn hI hc hn hf_int hg_int hg_sign
    ⟨∅, measure_empty, by simpa using hmono⟩).congr fun x hx ↦ ?_
  dsimp only
  rw [taylorRemWithin_eq_higherAntideriv hI hc hn hf_diff hf_int hx.1,
    taylorRemWithin_eq_higherAntideriv hI hc hn hg_diff hg_int hx.1]

/-- **Generalized L'Hôpital monotonicity rule (`StrictMonoOn`, via Generalized Gromov)**. -/
theorem gen_lhopital_strictMonoOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    StrictMonoOn (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
      (I \ {c}) := by
  have hg_int := locallyIntegrableOn_iteratedDerivWithin_of_forall_ne_zero hI hn hg_diff hg_ne
  have hf_int := locallyIntegrableOn_of_ratio_monotoneOn hI hg_int hg_ne hmono.monotoneOn
  have hg_sign : (∀ᵐ t ∂volume.restrict I, 0 < iteratedDerivWithin n g I t) ∨
      (∀ᵐ t ∂volume.restrict I, iteratedDerivWithin n g I t < 0) :=
    (iteratedDerivWithin_pos_or_neg_of_forall_ne_zero hI hn hg_diff hg_ne).imp
      (ae_restrict_of_forall_mem hI.ordConnected.measurableSet)
      (ae_restrict_of_forall_mem hI.ordConnected.measurableSet)
  refine (gen_gromov_strictMonoOn hI hc hn hf_int hg_int hg_sign
    ⟨∅, measure_empty, by simpa using hmono⟩).congr fun x hx ↦ ?_
  dsimp only
  rw [taylorRemWithin_eq_higherAntideriv hI hc hn hf_diff hf_int hx.1,
    taylorRemWithin_eq_higherAntideriv hI hc hn hg_diff hg_int hx.1]

/-- **Generalized L'Hôpital monotonicity rule (`AntitoneOn`)**. -/
theorem gen_lhopital_antitoneOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    AntitoneOn (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
      (I \ {c}) := by
  have hf_neg : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k (-f) I) I :=
    fun k hk ↦ (hf_diff k hk).neg.congr fun _ _ ↦ iteratedDerivWithin_neg f
  have h := gen_lhopital_monotoneOn hI hc hn hf_neg hg_diff hg_ne fun a ha b hb hab ↦ by
    simp only [iteratedDerivWithin_neg, neg_div, neg_le_neg_iff]; exact hanti ha hb hab
  intro a ha b hb hab
  simpa [taylorRemWithin_neg, neg_div] using h ha hb hab

/-- **Generalized L'Hôpital monotonicity rule (`StrictAntiOn`)**. -/
theorem gen_lhopital_strictAntiOn {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    StrictAntiOn (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
      (I \ {c}) := by
  have hf_neg : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k (-f) I) I :=
    fun k hk ↦ (hf_diff k hk).neg.congr fun _ _ ↦ iteratedDerivWithin_neg f
  have h := gen_lhopital_strictMonoOn hI hc hn hf_neg hg_diff hg_ne fun a ha b hb hab ↦ by
    simp only [iteratedDerivWithin_neg, neg_div, neg_lt_neg_iff]; exact hanti ha hb hab
  intro a ha b hb hab
  simpa [taylorRemWithin_neg, neg_div] using h ha hb hab

private lemma taylorRemWithin_higherAntideriv_eq {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hh : LocallyIntegrableOn h I) (x : ℝ) :
    taylorRemWithin (n - 1) (higherAntideriv n h c) I c x = higherAntideriv n h c x := by
  have hpoly : taylorPolyWithin (n - 1) (higherAntideriv n h c) I c x = 0 := by
    rw [taylorPolyWithin_def]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := by have := Finset.mem_range.mp hk; omega
    rw [iteratedDerivWithin_higherAntideriv_self hI hU hc hh hkn, zero_div, zero_mul]
  rw [taylorRemWithin_def, hpoly, sub_zero]

/-- **Reverse implication (`MonotoneOn`, `n ≥ 1` on `ℝ`)**: the generalized L'Hôpital rule directly
yields the continuous-integrand specialization of Generalized Gromov. -/
theorem gen_gromov_continuousOn_monotoneOn_of_gen_lhopital {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hg_ne : ∀ x ∈ I, g x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ f x / g x) I) :
    MonotoneOn (fun x ↦ higherAntideriv n f c x / higherAntideriv n g c x) (I \ {c}) := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · rw [Set.sdiff_self]; exact fun _ hx ↦ False.elim hx
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hFn : Set.EqOn (iteratedDerivWithin n (higherAntideriv n f c) I) f I :=
      fun _ hx ↦ iteratedDerivWithin_higherAntideriv_eq_of_continuousOn hI hU hc hf_cont hn hx
    have hGn : Set.EqOn (iteratedDerivWithin n (higherAntideriv n g c) I) g I :=
      fun _ hx ↦ iteratedDerivWithin_higherAntideriv_eq_of_continuousOn hI hU hc hg_cont hn hx
    exact (gen_lhopital_monotoneOn hI hc hn
      (differentiableOn_iteratedDerivWithin_higherAntideriv_of_continuousOn hI hU hc hf_cont hn)
      (differentiableOn_iteratedDerivWithin_higherAntideriv_of_continuousOn hI hU hc hg_cont hn)
      (fun x hx ↦ hGn hx ▸ hg_ne x hx)
      (hmono.congr fun _ hx ↦ by rw [hFn hx, hGn hx])).congr fun x _ ↦ by
      dsimp only
      rw [taylorRemWithin_higherAntideriv_eq hI hU hc hn
          (hf_cont.locallyIntegrableOn hI.ordConnected.measurableSet),
        taylorRemWithin_higherAntideriv_eq hI hU hc hn
          (hg_cont.locallyIntegrableOn hI.ordConnected.measurableSet)]

/-- **Reverse implication (`StrictMonoOn`, `n ≥ 1` on `ℝ`)**: the generalized L'Hôpital rule
directly yields the continuous-integrand specialization of strict Generalized Gromov. -/
theorem gen_gromov_continuousOn_strictMonoOn_of_gen_lhopital {I : Set ℝ} (hI : Convex ℝ I)
    {c : ℝ} (hc : c ∈ I) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hg_cont : ContinuousOn g I)
    (hg_ne : ∀ x ∈ I, g x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ f x / g x) I) :
    StrictMonoOn (fun x ↦ higherAntideriv n f c x / higherAntideriv n g c x) (I \ {c}) := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · rw [Set.sdiff_self]; exact fun _ hx ↦ False.elim hx
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hFn : Set.EqOn (iteratedDerivWithin n (higherAntideriv n f c) I) f I :=
      fun _ hx ↦ iteratedDerivWithin_higherAntideriv_eq_of_continuousOn hI hU hc hf_cont hn hx
    have hGn : Set.EqOn (iteratedDerivWithin n (higherAntideriv n g c) I) g I :=
      fun _ hx ↦ iteratedDerivWithin_higherAntideriv_eq_of_continuousOn hI hU hc hg_cont hn hx
    exact (gen_lhopital_strictMonoOn hI hc hn
      (differentiableOn_iteratedDerivWithin_higherAntideriv_of_continuousOn hI hU hc hf_cont hn)
      (differentiableOn_iteratedDerivWithin_higherAntideriv_of_continuousOn hI hU hc hg_cont hn)
      (fun x hx ↦ hGn hx ▸ hg_ne x hx)
      (hmono.congr fun _ hx ↦ by rw [hFn hx, hGn hx])).congr fun x _ ↦ by
      dsimp only
      rw [taylorRemWithin_higherAntideriv_eq hI hU hc hn
          (hf_cont.locallyIntegrableOn hI.ordConnected.measurableSet),
        taylorRemWithin_higherAntideriv_eq hI hU hc hn
          (hg_cont.locallyIntegrableOn hI.ordConnected.measurableSet)]

/-- **Reverse implication on `EReal` (`n = 1`, `MonotoneOn`)**: `lhopital_monotoneOn_ereal` directly
yields the continuous-integrand specialization of `gromov_monotoneOn_ereal` on any order-connected
`I ⊆ EReal`. -/
theorem gromov_ereal_continuousOn_monotoneOn_of_lhopital {I : Set EReal} (hI : I.OrdConnected)
    {c : EReal} (hc : c ∈ I) {f g : EReal → ℝ}
    (hf_int : LocallyIntegrableOnEReal f I) (hg_int : LocallyIntegrableOnEReal g I)
    (hf_cont : ContinuousOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' I))
    (hg_cont : ContinuousOn (fun t : ℝ ↦ g t) (((↑) : ℝ → EReal) ⁻¹' I))
    (hg_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g x ≠ 0)
    (hmono : MonotoneOn (fun x : ℝ ↦ f x / g x) (((↑) : ℝ → EReal) ⁻¹' I)) :
    MonotoneOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  have h := lhopital_monotoneOn_ereal hI hc
    (continuousOn_erealIntervalIntegral hf_int hc)
    (continuousOn_erealIntervalIntegral hg_int hc)
    (fun x hx ↦ hasDerivWithinAt_erealIntervalIntegral_of_continuousOn hI hf_int hf_cont hc hx)
    (fun x hx ↦ hasDerivWithinAt_erealIntervalIntegral_of_continuousOn hI hg_int hg_cont hc hx)
    hg_ne hmono
  exact h.congr fun x _ ↦ by simp

/-- **Reverse implication on `EReal` (`n = 1`, `StrictMonoOn`)**: `lhopital_strictMonoOn_ereal`
directly yields the continuous-integrand specialization of `gromov_strictMonoOn_ereal` on any
order-connected `I ⊆ EReal`. -/
theorem gromov_ereal_continuousOn_strictMonoOn_of_lhopital {I : Set EReal} (hI : I.OrdConnected)
    {c : EReal} (hc : c ∈ I) {f g : EReal → ℝ}
    (hf_int : LocallyIntegrableOnEReal f I) (hg_int : LocallyIntegrableOnEReal g I)
    (hf_cont : ContinuousOn (fun t : ℝ ↦ f t) (((↑) : ℝ → EReal) ⁻¹' I))
    (hg_cont : ContinuousOn (fun t : ℝ ↦ g t) (((↑) : ℝ → EReal) ⁻¹' I))
    (hg_ne : ∀ x ∈ ((↑) : ℝ → EReal) ⁻¹' I, g x ≠ 0)
    (hmono : StrictMonoOn (fun x : ℝ ↦ f x / g x) (((↑) : ℝ → EReal) ⁻¹' I)) :
    StrictMonoOn (fun x : EReal ↦ erealIntervalIntegral f c x / erealIntervalIntegral g c x)
      (I \ {c}) := by
  have h := lhopital_strictMonoOn_ereal hI hc
    (continuousOn_erealIntervalIntegral hf_int hc)
    (continuousOn_erealIntervalIntegral hg_int hc)
    (fun x hx ↦ hasDerivWithinAt_erealIntervalIntegral_of_continuousOn hI hf_int hf_cont hc hx)
    (fun x hx ↦ hasDerivWithinAt_erealIntervalIntegral_of_continuousOn hI hg_int hg_cont hc hx)
    hg_ne hmono
  exact h.congr fun x _ ↦ by simp

end GeneralizedLHopital

/-! ### 3. Purely differential-calculus proof of Generalized L'Hôpital via iterated Cauchy MVT -/

section CalculusProof

open scoped Pointwise

private lemma hasDerivWithinAt_iteratedDerivWithin_taylorRem {I : Set ℝ} (hU : UniqueDiffOn ℝ I)
    {c : ℝ} {f : ℝ → ℝ} {n k : ℕ} (hkn : k < n)
    (hf_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f I) I) :
    ∀ x ∈ I, HasDerivWithinAt
      (iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I)
      (iteratedDerivWithin (k + 1) (taylorRemWithin (n - 1) f I c) I x) I x := by
  have hg_diff : DifferentiableOn ℝ
      (iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I) I := by
    refine DifferentiableOn.congr
      (f := taylorRemWithin (n - 1 - k) (iteratedDerivWithin k f I) I c)
      (fun y hy ↦ ?_) fun y hy ↦ iteratedDerivWithin_taylorRemWithin_le hU (by omega)
        (fun j hj ↦ hf_diff j (lt_of_lt_of_le hj hkn.le)) c hy
    rcases eq_or_ne (n - 1 - k) 0 with h0 | hpos
    · rw [h0]
      exact (hasDerivWithinAt_taylorRemWithin_zero (hf_diff k hkn y hy)).differentiableWithinAt
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hq]
      exact (hasDerivWithinAt_taylorRemWithin_succ (hf_diff k hkn y hy)).differentiableWithinAt
  intro x hx
  rw [iteratedDerivWithin_succ]
  exact (hg_diff x hx).hasDerivWithinAt

private lemma one_sided_step_right {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {p q p' q' : ℝ → ℝ}
    (hp : ∀ x ∈ I, HasDerivWithinAt p (p' x) I x)
    (hq : ∀ x ∈ I, HasDerivWithinAt q (q' x) I x)
    (hpc : p c = 0) (hqc : q c = 0)
    (hq_ne : ∀ x ∈ I ∩ Set.Ioi c, q x ≠ 0)
    (hq'_ne : ∀ x ∈ I ∩ Set.Ioi c, q' x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ p' x / q' x) (I ∩ Set.Ioi c)) :
    MonotoneOn (fun x ↦ p x / q x) (I ∩ Set.Ioi c) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
  · exact le_rfl
  · have hnhds : 𝓝[Set.Ioo c x₁] c = 𝓝[>] c := by
      refine le_antisymm (nhdsWithin_mono c Set.Ioo_subset_Ioi_self) ?_
      rw [nhdsWithin_le_iff]
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio x₁, Iio_mem_nhds hx₁.2, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2, hu1⟩⟩
    have hsub₁ : Set.Ioo c x₁ ⊆ I := fun _ hu ↦ hI.ordConnected.out hc hx₁.1 ⟨hu.1.le, hu.2.le⟩
    have hp_lim : Tendsto p (𝓝[Set.Ioo c x₁] c) (𝓝 0) :=
      hpc ▸ ((hp c hc).continuousWithinAt.mono hsub₁).tendsto
    have hq_lim : Tendsto q (𝓝[Set.Ioo c x₁] c) (𝓝 0) :=
      hqc ▸ ((hq c hc).continuousWithinAt.mono hsub₁).tendsto
    have hlim₁ : Tendsto (fun u ↦ (p x₁ - p u) / (q x₁ - q u)) (𝓝[Set.Ioo c x₁] c)
        (𝓝 (p x₁ / q x₁)) := by
      have h := ((tendsto_const_nhds (x := p x₁)).sub hp_lim).div
        ((tendsto_const_nhds (x := q x₁)).sub hq_lim) (by simpa [sub_zero] using hq_ne x₁ hx₁)
      simpa only [sub_zero] using (show Tendsto (fun u ↦ (p x₁ - p u) / (q x₁ - q u)) _ _ from h)
    have hlim₂ : Tendsto (fun u ↦ (p x₂ - p u) / (q x₂ - q u)) (𝓝[Set.Ioo c x₁] c)
        (𝓝 (p x₂ / q x₂)) := by
      have h := ((tendsto_const_nhds (x := p x₂)).sub hp_lim).div
        ((tendsto_const_nhds (x := q x₂)).sub hq_lim) (by simpa [sub_zero] using hq_ne x₂ hx₂)
      simpa only [sub_zero] using (show Tendsto (fun u ↦ (p x₂ - p u) / (q x₂ - q u)) _ _ from h)
    have hnt : (𝓝[Set.Ioo c x₁] c).NeBot := by rw [hnhds]; infer_instance
    have hp_cont : ContinuousOn p I := fun t ht ↦ (hp t ht).continuousWithinAt
    have hq_cont : ContinuousOn q I := fun t ht ↦ (hq t ht).continuousWithinAt
    refine le_of_tendsto_of_tendsto hlim₁ hlim₂ ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_sub : Set.Icc u x₂ ⊆ I := hI.ordConnected.out (hsub₁ hu) hx₂.1
    have hu_pos : Set.Icc u x₂ ⊆ I ∩ Set.Ioi c :=
      fun t ht ↦ ⟨hu_sub ht, lt_of_lt_of_le hu.1 ht.1⟩
    have hlh := lhopital_monotoneOn (convex_Icc u x₂)
      ⟨le_rfl, (hu.2.trans hlt).le⟩ (hp_cont.mono hu_sub) (hq_cont.mono hu_sub)
      (fun t ht ↦ (hp t (hu_sub ht)).mono hu_sub)
      (fun t ht ↦ (hq t (hu_sub ht)).mono hu_sub)
      (fun t ht ↦ hq'_ne t (hu_pos ht)) (hmono.mono hu_pos)
    exact hlh ⟨⟨hu.2.le, hlt.le⟩, hu.2.ne'⟩
      ⟨⟨(hu.2.trans hlt).le, le_rfl⟩, (hu.2.trans hlt).ne'⟩ hlt.le

private lemma one_sided_step_right_strict {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {p q p' q' : ℝ → ℝ}
    (hp : ∀ x ∈ I, HasDerivWithinAt p (p' x) I x)
    (hq : ∀ x ∈ I, HasDerivWithinAt q (q' x) I x)
    (hpc : p c = 0) (hqc : q c = 0)
    (hq_ne : ∀ x ∈ I ∩ Set.Ioi c, q x ≠ 0)
    (hq'_ne : ∀ x ∈ I ∩ Set.Ioi c, q' x ≠ 0)
    (hstrict : StrictMonoOn (fun x ↦ p' x / q' x) (I ∩ Set.Ioi c)) :
    StrictMonoOn (fun x ↦ p x / q x) (I ∩ Set.Ioi c) := by
  have hmono := one_sided_step_right hI hc hp hq hpc hqc hq_ne hq'_ne hstrict.monotoneOn
  intro x₁ hx₁ x₂ hx₂ hlt
  refine lt_of_le_of_ne (hmono hx₁ hx₂ hlt.le) fun heq ↦ ?_
  set γ := p x₁ / q x₁
  have hsub : Set.Icc x₁ x₂ ⊆ I ∩ Set.Ioi c := fun t ht ↦
    ⟨hI.ordConnected.out hx₁.1 hx₂.1 ht, lt_of_lt_of_le hx₁.2 ht.1⟩
  have hconst : ∀ t ∈ Set.Icc x₁ x₂, p t - γ * q t = 0 := fun t ht ↦ by
    have hdiv : p t / q t = γ := le_antisymm
      ((hmono (hsub ht) hx₂ ht.2).trans heq.symm.le) (hmono hx₁ (hsub ht) ht.1)
    rw [div_eq_iff (hq_ne t (hsub ht))] at hdiv; linarith
  have hd_zero : ∀ w ∈ Set.Ioo x₁ x₂, p' w / q' w = γ := fun w hw ↦ by
    have hw_sub : w ∈ I ∩ Set.Ioi c := hsub (Set.Ioo_subset_Icc_self hw)
    have hd_at : HasDerivAt (fun t ↦ p t - γ * q t) (p' w - γ * q' w) w :=
      ((hp w hw_sub.1).sub ((hq w hw_sub.1).const_mul γ)).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hw.1 hw.2)
          (Set.Ioo_subset_Icc_self.trans fun t ht ↦ (hsub ht).1))
    have hzero_at : HasDerivAt (fun t ↦ p t - γ * q t) 0 w :=
      (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hw.1 hw.2) fun t ht ↦
          hconst t (Set.Ioo_subset_Icc_self ht))
    have heq_d : p' w - γ * q' w = 0 := hd_at.unique hzero_at
    rw [div_eq_iff (hq'_ne w hw_sub)]; linarith
  set m₁ := (2 * x₁ + x₂) / 3
  set m₂ := (x₁ + 2 * x₂) / 3
  have hm₁ : m₁ ∈ Set.Ioo x₁ x₂ := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm₂ : m₂ ∈ Set.Ioo x₁ x₂ := ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
  have hstrict_m := hstrict (hsub (Set.Ioo_subset_Icc_self hm₁))
    (hsub (Set.Ioo_subset_Icc_self hm₂)) (by dsimp [m₁, m₂]; linarith)
  dsimp only at hstrict_m
  rw [hd_zero m₁ hm₁, hd_zero m₂ hm₂] at hstrict_m
  exact lt_irrefl γ hstrict_m

private lemma cauchy_mean_value_taylorRem_right {I : Set ℝ} (hI : Convex ℝ I)
    (hU : UniqueDiffOn ℝ I) {c : ℝ} (hc : c ∈ I) {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f I) I)
    (hg_diff : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0) :
    ∀ d k, n - k = d → k ≤ n → ∀ u ∈ I, c < u →
      ∃ w ∈ Set.Ioo c u ∪ {u},
        c < w ∧
        iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I u /
            iteratedDerivWithin k (taylorRemWithin (n - 1) g I c) I u =
          iteratedDerivWithin n f I w / iteratedDerivWithin n g I w := by
  intro d
  induction d with
  | zero =>
    intro k hdk hkn u huI hcu
    have hkeq : k = n := by omega
    have hn1 : n - 1 + 1 = n := by omega
    have hrem_f := iteratedDerivWithin_taylorRemWithin_succ hU
      (f := f) (m := n - 1) (by rwa [hn1]) c huI
    have hrem_g := iteratedDerivWithin_taylorRemWithin_succ hU
      (f := g) (m := n - 1) (by rwa [hn1]) c huI
    rw [hn1] at hrem_f hrem_g
    exact ⟨u, Or.inr rfl, hcu, by rw [hkeq, hrem_f, hrem_g]⟩
  | succ d ih =>
    intro k hdk hkn u huI hcu
    have hkn_lt : k < n := by omega
    set P := iteratedDerivWithin k (taylorRemWithin (n - 1) f I c) I
    set Q := iteratedDerivWithin k (taylorRemWithin (n - 1) g I c) I
    set P' := iteratedDerivWithin (k + 1) (taylorRemWithin (n - 1) f I c) I
    set Q' := iteratedDerivWithin (k + 1) (taylorRemWithin (n - 1) g I c) I
    have hPc : P c = 0 := iteratedDerivWithin_taylorRemWithin_self hU (by omega)
      (fun j hj ↦ hf_diff j (lt_of_lt_of_le hj hkn_lt.le)) hc
    have hQc : Q c = 0 := iteratedDerivWithin_taylorRemWithin_self hU (by omega)
      (fun j hj ↦ hg_diff j (lt_of_lt_of_le hj hkn_lt.le)) hc
    have hP_d := hasDerivWithinAt_iteratedDerivWithin_taylorRem (c := c) hU hkn_lt hf_diff
    have hQ_d := hasDerivWithinAt_iteratedDerivWithin_taylorRem (c := c) hU hkn_lt hg_diff
    have hP_cont : ContinuousOn P I := fun t ht ↦ (hP_d t ht).continuousWithinAt
    have hQ_cont : ContinuousOn Q I := fun t ht ↦ (hQ_d t ht).continuousWithinAt
    have hsub : Set.Icc c u ⊆ I := hI.ordConnected.out hc huI
    let H : ℝ → ℝ := fun t ↦ P u * Q t - Q u * P t
    have hH_cont : ContinuousOn H (Set.Icc c u) :=
      ((hQ_cont.mono hsub).const_mul (P u)).sub ((hP_cont.mono hsub).const_mul (Q u))
    have hH_deriv : ∀ t ∈ Set.Ioo c u, HasDerivAt H (P u * Q' t - Q u * P' t) t := fun t ht ↦ by
      have htI : t ∈ I := hsub (Set.Ioo_subset_Icc_self ht)
      exact (((hQ_d t htI).const_mul (P u)).sub ((hP_d t htI).const_mul (Q u))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Set.Ioo_subset_Icc_self.trans hsub))
    obtain ⟨v, hv_mem, hv_zero⟩ := exists_hasDerivAt_eq_zero hcu hH_cont
      (by simp [H, hPc, hQc, mul_comm]) hH_deriv
    have hvI : v ∈ I := hsub (Set.Ioo_subset_Icc_self hv_mem)
    have hQu_ne : Q u ≠ 0 :=
      iteratedDerivWithin_taylorRemWithin_ne_zero hI hc hkn_lt hg_diff hg_ne ⟨huI, hcu.ne'⟩
    have hQ'v_ne : Q' v ≠ 0 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkn_lt) with heq | hlt_n
      · have hn1 : n - 1 + 1 = n := by omega
        have hrem := iteratedDerivWithin_taylorRemWithin_succ hU (m := n - 1) (by rwa [hn1]) c hvI
        rw [hn1] at hrem
        dsimp only [Q']
        rw [show k + 1 = n by omega, hrem]
        exact hg_ne v hvI
      · exact iteratedDerivWithin_taylorRemWithin_ne_zero hI hc hlt_n hg_diff hg_ne
          ⟨hvI, hv_mem.1.ne'⟩
    have hratio_eq : P u / Q u = P' v / Q' v := (div_eq_div_iff hQu_ne hQ'v_ne).mpr (by linarith)
    obtain ⟨w, hw_mem, hcw, hw_eq⟩ := ih (k + 1) (by omega) (by omega) v hvI hv_mem.1
    refine ⟨w, ?_, hcw, hratio_eq.trans hw_eq⟩
    rcases hw_mem with hw_oo | rfl
    · exact Or.inl ⟨hw_oo.1, hw_oo.2.trans hv_mem.2⟩
    · exact Or.inl hv_mem

private lemma taylorRemWithin_comp_neg_eq {I : Set ℝ} {c : ℝ} {f : ℝ → ℝ} (m : ℕ) (y : ℝ) :
    taylorRemWithin m (fun u ↦ f (-u)) (-I) (-c) y = taylorRemWithin m f I c (-y) := by
  simp only [taylorRemWithin_def, taylorPolyWithin_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_comp_neg, neg_neg, neg_neg, smul_eq_mul,
    show (y - -c) ^ k = (-1 : ℝ) ^ k * (-y - c) ^ k by rw [← mul_pow]; congr 1; ring,
    div_eq_mul_inv, div_eq_mul_inv]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ k * iteratedDerivWithin k f I c * (k.factorial : ℝ)⁻¹ *
        ((-1 : ℝ) ^ k * (-y - c) ^ k)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
        (iteratedDerivWithin k f I c * (k.factorial : ℝ)⁻¹ * (-y - c) ^ k) := by ring
    _ = iteratedDerivWithin k f I c * (k.factorial : ℝ)⁻¹ * (-y - c) ^ k := by rw [hsq, one_mul]

private lemma differentiableOn_neg_twist {I : Set ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hf : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I) :
    ∀ k < n, DifferentiableOn ℝ
      (iteratedDerivWithin k (fun u ↦ (-1 : ℝ) ^ n * f (-u)) (-I)) (-I) := by
  intro k hk y hy
  have hcongr : ∀ z, iteratedDerivWithin k (fun u ↦ (-1 : ℝ) ^ n * f (-u)) (-I) z =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) * iteratedDerivWithin k f I (-z) := fun z ↦ by
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_comp_neg, neg_neg, smul_eq_mul]
    ring
  have hd : DifferentiableWithinAt ℝ
      (fun z ↦ ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) * iteratedDerivWithin k f I (-z)) (-I) y :=
    ((hf k hk (-y) (by simpa using hy)).comp y
      (hasDerivAt_neg y).differentiableAt.differentiableWithinAt
      fun z hz ↦ by simpa using hz).const_mul _
  exact hd.congr (fun z _ ↦ hcongr z) (hcongr y)

private lemma iteratedDerivWithin_neg_twist_self {I : Set ℝ} {f : ℝ → ℝ} (n : ℕ) (y : ℝ) :
    iteratedDerivWithin n (fun u ↦ (-1 : ℝ) ^ n * f (-u)) (-I) y =
      iteratedDerivWithin n f I (-y) := by
  rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_comp_neg, neg_neg, smul_eq_mul,
    ← mul_assoc, ← mul_pow]
  norm_num

private lemma gen_lhopital_right_mono_calculus {J : Set ℝ} (hJ : Convex ℝ J) {c₀ : ℝ}
    (hc₀ : c₀ ∈ J) (hntJ : J.Nontrivial) {n : ℕ} (hn : 1 ≤ n) {F G : ℝ → ℝ}
    (hFd : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k F J) J)
    (hGd : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k G J) J)
    (hGne : ∀ x ∈ J, iteratedDerivWithin n G J x ≠ 0)
    (hFG : MonotoneOn (fun x ↦ iteratedDerivWithin n F J x / iteratedDerivWithin n G J x) J) :
    MonotoneOn
      (fun x ↦ taylorRemWithin (n - 1) F J c₀ x / taylorRemWithin (n - 1) G J c₀ x)
      (J ∩ Set.Ioi c₀) := by
  have hUJ := uniqueDiffOn_convex hJ (hJ.nontrivial_iff_nonempty_interior.mp hntJ)
  have hn1 : n - 1 + 1 = n := by omega
  have hdown : ∀ (d k : ℕ), n - k = d → k ≤ n →
      MonotoneOn
        (fun x ↦ iteratedDerivWithin k (taylorRemWithin (n - 1) F J c₀) J x /
          iteratedDerivWithin k (taylorRemWithin (n - 1) G J c₀) J x)
        (J ∩ Set.Ioi c₀) := by
    intro d; induction d with
    | zero =>
      intro k hdk hkn
      have heq : k = n := by omega
      refine (hFG.mono Set.inter_subset_left).congr fun x hx ↦ ?_
      have hrF := iteratedDerivWithin_taylorRemWithin_succ hUJ
        (f := F) (m := n - 1) (by rwa [hn1]) c₀ hx.1
      have hrG := iteratedDerivWithin_taylorRemWithin_succ hUJ
        (f := G) (m := n - 1) (by rwa [hn1]) c₀ hx.1
      rw [hn1] at hrF hrG; dsimp only; rw [heq, hrF, hrG]
    | succ d ih =>
      intro k hdk hkn
      have hk_lt : k < n := by omega
      refine one_sided_step_right hJ hc₀
        (hasDerivWithinAt_iteratedDerivWithin_taylorRem hUJ hk_lt hFd)
        (hasDerivWithinAt_iteratedDerivWithin_taylorRem hUJ hk_lt hGd)
        (iteratedDerivWithin_taylorRemWithin_self hUJ (by omega)
          (fun j hj ↦ hFd j (lt_of_lt_of_le hj hk_lt.le)) hc₀)
        (iteratedDerivWithin_taylorRemWithin_self hUJ (by omega)
          (fun j hj ↦ hGd j (lt_of_lt_of_le hj hk_lt.le)) hc₀)
        (fun x hx ↦ iteratedDerivWithin_taylorRemWithin_ne_zero hJ hc₀ hk_lt hGd hGne
          ⟨hx.1, hx.2.ne'⟩)
        (fun x hx ↦ ?_) (ih (k + 1) (by omega) (by omega))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with _ | hlt2
      · have hrem := iteratedDerivWithin_taylorRemWithin_succ hUJ
          (m := n - 1) (by rwa [hn1]) c₀ hx.1
        rw [hn1] at hrem; rw [show k + 1 = n by omega, hrem]; exact hGne x hx.1
      · exact iteratedDerivWithin_taylorRemWithin_ne_zero hJ hc₀ hlt2 hGd hGne ⟨hx.1, hx.2.ne'⟩
  simpa using hdown n 0 (by omega) (by omega)

private lemma gen_lhopital_right_strict_calculus {J : Set ℝ} (hJ : Convex ℝ J) {c₀ : ℝ}
    (hc₀ : c₀ ∈ J) (hntJ : J.Nontrivial) {n : ℕ} (hn : 1 ≤ n) {F G : ℝ → ℝ}
    (hFd : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k F J) J)
    (hGd : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k G J) J)
    (hGne : ∀ x ∈ J, iteratedDerivWithin n G J x ≠ 0)
    (hFG : StrictMonoOn (fun x ↦ iteratedDerivWithin n F J x / iteratedDerivWithin n G J x) J) :
    StrictMonoOn
      (fun x ↦ taylorRemWithin (n - 1) F J c₀ x / taylorRemWithin (n - 1) G J c₀ x)
      (J ∩ Set.Ioi c₀) := by
  have hUJ := uniqueDiffOn_convex hJ (hJ.nontrivial_iff_nonempty_interior.mp hntJ)
  have hn1 : n - 1 + 1 = n := by omega
  have hdown : ∀ (d k : ℕ), n - k = d → k ≤ n →
      StrictMonoOn
        (fun x ↦ iteratedDerivWithin k (taylorRemWithin (n - 1) F J c₀) J x /
          iteratedDerivWithin k (taylorRemWithin (n - 1) G J c₀) J x)
        (J ∩ Set.Ioi c₀) := by
    intro d; induction d with
    | zero =>
      intro k hdk hkn
      have heq : k = n := by omega
      refine (hFG.mono Set.inter_subset_left).congr fun x hx ↦ ?_
      have hrF := iteratedDerivWithin_taylorRemWithin_succ hUJ
        (f := F) (m := n - 1) (by rwa [hn1]) c₀ hx.1
      have hrG := iteratedDerivWithin_taylorRemWithin_succ hUJ
        (f := G) (m := n - 1) (by rwa [hn1]) c₀ hx.1
      rw [hn1] at hrF hrG; dsimp only; rw [heq, hrF, hrG]
    | succ d ih =>
      intro k hdk hkn
      have hk_lt : k < n := by omega
      refine one_sided_step_right_strict hJ hc₀
        (hasDerivWithinAt_iteratedDerivWithin_taylorRem hUJ hk_lt hFd)
        (hasDerivWithinAt_iteratedDerivWithin_taylorRem hUJ hk_lt hGd)
        (iteratedDerivWithin_taylorRemWithin_self hUJ (by omega)
          (fun j hj ↦ hFd j (lt_of_lt_of_le hj hk_lt.le)) hc₀)
        (iteratedDerivWithin_taylorRemWithin_self hUJ (by omega)
          (fun j hj ↦ hGd j (lt_of_lt_of_le hj hk_lt.le)) hc₀)
        (fun x hx ↦ iteratedDerivWithin_taylorRemWithin_ne_zero hJ hc₀ hk_lt hGd hGne
          ⟨hx.1, hx.2.ne'⟩)
        (fun x hx ↦ ?_) (ih (k + 1) (by omega) (by omega))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with _ | hlt2
      · have hrem := iteratedDerivWithin_taylorRemWithin_succ hUJ
          (m := n - 1) (by rwa [hn1]) c₀ hx.1
        rw [hn1] at hrem; rw [show k + 1 = n by omega, hrem]; exact hGne x hx.1
      · exact iteratedDerivWithin_taylorRemWithin_ne_zero hJ hc₀ hlt2 hGd hGne ⟨hx.1, hx.2.ne'⟩
  simpa using hdown n 0 (by omega) (by omega)

/-- **Generalized L'Hôpital monotonicity rule (`MonotoneOn`, second proof via purely differential
calculus)**: proved directly from Rolle's theorem, one-sided downward induction, and iterated Cauchy
mean-value points without Lebesgue integration. -/
theorem gen_lhopital_monotoneOn_calculus {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    MonotoneOn (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
      (I \ {c}) := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · rw [Set.sdiff_self]; exact fun _ hx ↦ False.elim hx
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hpos := gen_lhopital_right_mono_calculus hI hc hnt hn hf_diff hg_diff hg_ne hmono
    have hJ_conv : Convex ℝ (-I) := hI.neg
    have hntJ : (-I).Nontrivial := by
      obtain ⟨a, ha, b, hb, hab⟩ := hnt
      exact ⟨-a, Set.neg_mem_neg.mpr ha, -b, Set.neg_mem_neg.mpr hb, mt neg_inj.mp hab⟩
    let F_neg : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ n * f (-u)
    let G_neg : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ n * g (-u)
    have hFn_d : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k F_neg (-I)) (-I) :=
      differentiableOn_neg_twist hf_diff
    have hGn_d : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k G_neg (-I)) (-I) :=
      differentiableOn_neg_twist hg_diff
    have hFneg_neg : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k (-F_neg) (-I)) (-I) :=
      fun k hk ↦ (hFn_d k hk).neg.congr fun _ _ ↦ iteratedDerivWithin_neg F_neg
    have hright_neg := gen_lhopital_right_mono_calculus hJ_conv (Set.neg_mem_neg.mpr hc) hntJ hn
      hFneg_neg hGn_d
      (fun y hy ↦ (iteratedDerivWithin_neg_twist_self n y).symm ▸ hg_ne (-y) (by simpa using hy))
      (fun u hu v hv huv ↦ by
        simp only [iteratedDerivWithin_neg, neg_div, neg_le_neg_iff]
        rw [iteratedDerivWithin_neg_twist_self, iteratedDerivWithin_neg_twist_self,
          iteratedDerivWithin_neg_twist_self, iteratedDerivWithin_neg_twist_self]
        exact hmono (by simpa using hv) (by simpa using hu) (neg_le_neg huv))
    have hrem_F : ∀ y : ℝ,
        taylorRemWithin (n - 1) F_neg (-I) (-c) y =
          (-1 : ℝ) ^ n * taylorRemWithin (n - 1) f I c (-y) := fun y ↦ by
      rw [show F_neg = fun u ↦ (-1 : ℝ) ^ n * f (-u) from rfl, taylorRemWithin_const_mul,
        taylorRemWithin_comp_neg_eq]
    have hrem_G : ∀ y : ℝ,
        taylorRemWithin (n - 1) G_neg (-I) (-c) y =
          (-1 : ℝ) ^ n * taylorRemWithin (n - 1) g I c (-y) := fun y ↦ by
      rw [show G_neg = fun u ↦ (-1 : ℝ) ^ n * g (-u) from rfl, taylorRemWithin_const_mul,
        taylorRemWithin_comp_neg_eq]
    have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hneg_side : MonotoneOn
        (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
        (I ∩ Set.Iio c) := fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦ by
      have hle := hright_neg ⟨Set.neg_mem_neg.mpr hx₂.1, neg_lt_neg hx₂.2⟩
        ⟨Set.neg_mem_neg.mpr hx₁.1, neg_lt_neg hx₁.2⟩ (neg_le_neg hx₁₂)
      simp only [taylorRemWithin_neg, neg_div, neg_le_neg_iff, hrem_F, hrem_G, neg_neg] at hle
      rwa [mul_div_mul_left _ _ hpow_ne, mul_div_mul_left _ _ hpow_ne] at hle
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
    · exact le_rfl
    · rcases lt_or_gt_of_ne hx₁.2 with hx₁_lt | hx₁_gt
      · rcases lt_or_gt_of_ne hx₂.2 with hx₂_lt | hx₂_gt
        · exact hneg_side ⟨hx₁.1, hx₁_lt⟩ ⟨hx₂.1, hx₂_lt⟩ hx₁₂
        · have hUJ := uniqueDiffOn_convex hJ_conv (hJ_conv.nontrivial_iff_nonempty_interior.mp hntJ)
          obtain ⟨ξ₂, hξ₂_mem, hcξ₂, hξ₂_eq⟩ := cauchy_mean_value_taylorRem_right hI hU hc hn
            hf_diff hg_diff hg_ne n 0 (by omega) (Nat.zero_le n) x₂ hx₂.1 hx₂_gt
          obtain ⟨η, hη_mem, hcη, hη_eq⟩ := cauchy_mean_value_taylorRem_right hJ_conv hUJ
            (Set.neg_mem_neg.mpr hc) hn hFn_d hGn_d
            (fun y hy ↦ (iteratedDerivWithin_neg_twist_self n y).symm ▸
              hg_ne (-y) (by simpa using hy))
            n 0 (by omega) (Nat.zero_le n) (-x₁) (Set.neg_mem_neg.mpr hx₁.1) (neg_lt_neg hx₁_lt)
          have hξ₂I : ξ₂ ∈ I := by
            rcases hξ₂_mem with h_oo | rfl
            · exact hI.ordConnected.out hc hx₂.1 (Set.Ioo_subset_Icc_self h_oo)
            · exact hx₂.1
          have hηI : -η ∈ I := by
            rcases hη_mem with h_oo | rfl
            · simpa using hJ_conv.ordConnected.out (Set.neg_mem_neg.mpr hc)
                (Set.neg_mem_neg.mpr hx₁.1) (Set.Ioo_subset_Icc_self h_oo)
            · simpa using hx₁.1
          simp only [iteratedDerivWithin_zero] at hξ₂_eq hη_eq
          rw [hrem_F (-x₁), hrem_G (-x₁), neg_neg, mul_div_mul_left _ _ hpow_ne,
            iteratedDerivWithin_neg_twist_self, iteratedDerivWithin_neg_twist_self] at hη_eq
          dsimp only; rw [hη_eq, hξ₂_eq]; exact hmono hηI hξ₂I ((neg_lt.mp hcη).trans hcξ₂).le
      · exact hpos ⟨hx₁.1, hx₁_gt⟩ ⟨hx₂.1, hx₁_gt.trans hlt⟩ hx₁₂

/-- **Generalized L'Hôpital monotonicity rule (`StrictMonoOn`, second proof via purely differential
calculus)**: proved directly from Rolle's theorem, one-sided strict downward induction, and iterated
Cauchy mean-value points without Lebesgue integration. -/
theorem gen_lhopital_strictMonoOn_calculus {I : Set ℝ} (hI : Convex ℝ I) {c : ℝ} (hc : c ∈ I)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (hf_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I)
    (hg_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k g I) I)
    (hg_ne : ∀ x ∈ I, iteratedDerivWithin n g I x ≠ 0)
    (hstrict : StrictMonoOn (fun x ↦ iteratedDerivWithin n f I x / iteratedDerivWithin n g I x) I) :
    StrictMonoOn (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
      (I \ {c}) := by
  rcases I.eq_singleton_or_nontrivial hc with rfl | hnt
  · rw [Set.sdiff_self]; exact fun _ hx ↦ False.elim hx
  · have hU := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hnt)
    have hpos := gen_lhopital_right_strict_calculus hI hc hnt hn hf_diff hg_diff hg_ne hstrict
    have hJ_conv : Convex ℝ (-I) := hI.neg
    have hntJ : (-I).Nontrivial := by
      obtain ⟨a, ha, b, hb, hab⟩ := hnt
      exact ⟨-a, Set.neg_mem_neg.mpr ha, -b, Set.neg_mem_neg.mpr hb, mt neg_inj.mp hab⟩
    let F_neg : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ n * f (-u)
    let G_neg : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ n * g (-u)
    have hFn_d : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k F_neg (-I)) (-I) :=
      differentiableOn_neg_twist hf_diff
    have hGn_d : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k G_neg (-I)) (-I) :=
      differentiableOn_neg_twist hg_diff
    have hFneg_neg : ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k (-F_neg) (-I)) (-I) :=
      fun k hk ↦ (hFn_d k hk).neg.congr fun _ _ ↦ iteratedDerivWithin_neg F_neg
    have hright_neg := gen_lhopital_right_strict_calculus hJ_conv (Set.neg_mem_neg.mpr hc) hntJ hn
      hFneg_neg hGn_d
      (fun y hy ↦ (iteratedDerivWithin_neg_twist_self n y).symm ▸ hg_ne (-y) (by simpa using hy))
      (fun u hu v hv huv ↦ by
        simp only [iteratedDerivWithin_neg, neg_div, neg_lt_neg_iff]
        rw [iteratedDerivWithin_neg_twist_self, iteratedDerivWithin_neg_twist_self,
          iteratedDerivWithin_neg_twist_self, iteratedDerivWithin_neg_twist_self]
        exact hstrict (by simpa using hv) (by simpa using hu) (neg_lt_neg huv))
    have hrem_F : ∀ y : ℝ,
        taylorRemWithin (n - 1) F_neg (-I) (-c) y =
          (-1 : ℝ) ^ n * taylorRemWithin (n - 1) f I c (-y) := fun y ↦ by
      rw [show F_neg = fun u ↦ (-1 : ℝ) ^ n * f (-u) from rfl, taylorRemWithin_const_mul,
        taylorRemWithin_comp_neg_eq]
    have hrem_G : ∀ y : ℝ,
        taylorRemWithin (n - 1) G_neg (-I) (-c) y =
          (-1 : ℝ) ^ n * taylorRemWithin (n - 1) g I c (-y) := fun y ↦ by
      rw [show G_neg = fun u ↦ (-1 : ℝ) ^ n * g (-u) from rfl, taylorRemWithin_const_mul,
        taylorRemWithin_comp_neg_eq]
    have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hneg_side : StrictMonoOn
        (fun x ↦ taylorRemWithin (n - 1) f I c x / taylorRemWithin (n - 1) g I c x)
        (I ∩ Set.Iio c) := fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦ by
      have hlt_neg := hright_neg ⟨Set.neg_mem_neg.mpr hx₂.1, neg_lt_neg hx₂.2⟩
        ⟨Set.neg_mem_neg.mpr hx₁.1, neg_lt_neg hx₁.2⟩ (neg_lt_neg hx₁₂)
      simp only [taylorRemWithin_neg, neg_div, neg_lt_neg_iff, hrem_F, hrem_G, neg_neg] at hlt_neg
      rwa [mul_div_mul_left _ _ hpow_ne, mul_div_mul_left _ _ hpow_ne] at hlt_neg
    intro x₁ hx₁ x₂ hx₂ hlt
    rcases lt_or_gt_of_ne hx₁.2 with hx₁_lt | hx₁_gt
    · rcases lt_or_gt_of_ne hx₂.2 with hx₂_lt | hx₂_gt
      · exact hneg_side ⟨hx₁.1, hx₁_lt⟩ ⟨hx₂.1, hx₂_lt⟩ hlt
      · have hUJ := uniqueDiffOn_convex hJ_conv (hJ_conv.nontrivial_iff_nonempty_interior.mp hntJ)
        obtain ⟨ξ₂, hξ₂_mem, hcξ₂, hξ₂_eq⟩ := cauchy_mean_value_taylorRem_right hI hU hc hn
          hf_diff hg_diff hg_ne n 0 (by omega) (Nat.zero_le n) x₂ hx₂.1 hx₂_gt
        obtain ⟨η, hη_mem, hcη, hη_eq⟩ := cauchy_mean_value_taylorRem_right hJ_conv hUJ
          (Set.neg_mem_neg.mpr hc) hn hFn_d hGn_d
          (fun y hy ↦ (iteratedDerivWithin_neg_twist_self n y).symm ▸
            hg_ne (-y) (by simpa using hy))
          n 0 (by omega) (Nat.zero_le n) (-x₁) (Set.neg_mem_neg.mpr hx₁.1) (neg_lt_neg hx₁_lt)
        have hξ₂I : ξ₂ ∈ I := by
          rcases hξ₂_mem with h_oo | rfl
          · exact hI.ordConnected.out hc hx₂.1 (Set.Ioo_subset_Icc_self h_oo)
          · exact hx₂.1
        have hηI : -η ∈ I := by
          rcases hη_mem with h_oo | rfl
          · simpa using hJ_conv.ordConnected.out (Set.neg_mem_neg.mpr hc)
              (Set.neg_mem_neg.mpr hx₁.1) (Set.Ioo_subset_Icc_self h_oo)
          · simpa using hx₁.1
        simp only [iteratedDerivWithin_zero] at hξ₂_eq hη_eq
        rw [hrem_F (-x₁), hrem_G (-x₁), neg_neg, mul_div_mul_left _ _ hpow_ne,
          iteratedDerivWithin_neg_twist_self, iteratedDerivWithin_neg_twist_self] at hη_eq
        dsimp only; rw [hη_eq, hξ₂_eq]; exact hstrict hηI hξ₂I ((neg_lt.mp hcη).trans hcξ₂)
    · exact hpos ⟨hx₁.1, hx₁_gt⟩ ⟨hx₂.1, hx₁_gt.trans hlt⟩ hlt

end CalculusProof

/-! ### 4. Exponential higher-order non-vacuity witnesses -/

section HigherWitnesses

private lemma exp_iteratedDerivWithin_ratio {n : ℕ} {α : ℝ} (z : ℝ) :
    iteratedDerivWithin n Real.exp Set.univ z /
        iteratedDerivWithin n (fun t ↦ Real.exp (α * t)) Set.univ z =
      (α ^ n)⁻¹ * Real.exp ((1 - α) * z) := by
  rw [iteratedDerivWithin_univ, iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    show Real.exp z = Real.exp ((1 - α) * z) * Real.exp (α * z) by
      rw [← Real.exp_add]; congr 1; ring,
    mul_div_mul_right _ _ (Real.exp_ne_zero _), div_eq_inv_mul]

/-- **Exponential Taylor-remainder ratio witness (`0 < α < 1`)**: for every `1 ≤ n`, `0 < α < 1`,
and `c ∈ ℝ`, the `(n - 1)`-st Taylor remainder ratio
`x ↦ taylorRemWithin (n - 1) Real.exp Set.univ c x /
  taylorRemWithin (n - 1) (fun t ↦ Real.exp (α * t)) Set.univ c x`
is strictly increasing on `Set.univ \ {c}`. -/
private theorem taylorRemWithin_exp_ratio_strictMonoOn_witness {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (c : ℝ) :
    StrictMonoOn
      (fun x ↦ taylorRemWithin (n - 1) Real.exp Set.univ c x /
        taylorRemWithin (n - 1) (fun t ↦ Real.exp (α * t)) Set.univ c x)
      (Set.univ \ {c}) :=
  gen_lhopital_strictMonoOn convex_univ (Set.mem_univ c) hn
    (fun k _ ↦ by
      rw [iteratedDerivWithin_univ, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      exact Real.differentiable_exp.differentiableOn)
    (fun k _ ↦ by rw [iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul]; fun_prop)
    (fun _ _ ↦ by
      rw [iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul]
      exact mul_ne_zero (pow_ne_zero n hα0.ne') (Real.exp_ne_zero _))
    fun x _ y _ hxy ↦ by
      dsimp only; rw [exp_iteratedDerivWithin_ratio x, exp_iteratedDerivWithin_ratio y]
      exact mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (sub_pos.mpr hα1)))
        (inv_pos.mpr (pow_pos hα0 n))

/-- **Exponential Taylor-remainder ratio witness (`1 < α`)**: for every `1 ≤ n`, `1 < α`, and
`c ∈ ℝ`, the `(n - 1)`-st Taylor remainder ratio
`x ↦ taylorRemWithin (n - 1) Real.exp Set.univ c x /
  taylorRemWithin (n - 1) (fun t ↦ Real.exp (α * t)) Set.univ c x`
is strictly decreasing on `Set.univ \ {c}`. -/
private theorem taylorRemWithin_exp_ratio_strictAntiOn_witness {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα1 : 1 < α) (c : ℝ) :
    StrictAntiOn
      (fun x ↦ taylorRemWithin (n - 1) Real.exp Set.univ c x /
        taylorRemWithin (n - 1) (fun t ↦ Real.exp (α * t)) Set.univ c x)
      (Set.univ \ {c}) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  exact gen_lhopital_strictAntiOn convex_univ (Set.mem_univ c) hn
    (fun k _ ↦ by
      rw [iteratedDerivWithin_univ, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      exact Real.differentiable_exp.differentiableOn)
    (fun k _ ↦ by rw [iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul]; fun_prop)
    (fun _ _ ↦ by
      rw [iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul]
      exact mul_ne_zero (pow_ne_zero n hα0.ne') (Real.exp_ne_zero _))
    fun x _ y _ hxy ↦ by
      dsimp only; rw [exp_iteratedDerivWithin_ratio x, exp_iteratedDerivWithin_ratio y]
      exact mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (sub_neg.mpr hα1)))
        (inv_pos.mpr (pow_pos hα0 n))

end HigherWitnesses

end PaperLib.MonotoneFraction
