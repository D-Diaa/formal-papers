module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LucierFluxStability

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovCompactness
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovExistence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Global Existence of 1D Kružkov Entropy Solutions for Locally Lipschitz Fluxes

Constructs global 1D Kružkov entropy solutions for $\partial_t u + \partial_x f(u) = 0$ with
arbitrary locally Lipschitz flux $f \colon \mathbb{R} \to \mathbb{R}$ and arbitrary bounded
initial datum $u_0 \in L^\infty(\mathbb{R})$:
1. For Lipschitz compactly supported data, clamps and smooth-mollifies $f$, applies the smooth
   existence theory together with uniform $\mathrm{TVD}$ and $L^1$ time-Lipschitz bounds to
   extract an $L^1_{\mathrm{loc}}$-convergent diagonal subsequence, and passes to the limit in
   all Kružkov entropy inequalities.
2. For general $u_0 \in L^\infty(\mathbb{R})$, truncates and mollifies $u_0$ in $L^1_{\mathrm{loc}}$
   and passes to the limit via finite-speed cone contraction.

## Main declarations

- `kruzkov1D_exists_locLip`.
-/

public section

open scoped ContDiff ENNReal NNReal Convolution

namespace MeasureTheory

open TauCeti.PDE

/-! ### Section 1: Global Existence for Locally Lipschitz Fluxes -/

section GlobalExistenceLocLip

private lemma locallyIntegrable_euclid1 {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ euclid1Equiv (v x)) volume := fun x ↦
  let ⟨U, hU, hi⟩ := hv x
  ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩

private lemma locallyIntegrable_abs_1d {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ |v x|) volume := fun x ↦
  let ⟨U, hU, hi⟩ := hv x; ⟨U, hU, hi.abs⟩

private lemma eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) {v : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) :
    eLpNorm (fun x ↦ spatialShift h (fun y ↦ euclid1Equiv (v y)) x - euclid1Equiv (v x)) 1
        volume = eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume :=
  eLpNorm_congr_norm_ae
    ((((locallyIntegrable_spatialShift_iff h (fun y ↦ euclid1Equiv (v y))).mpr
      (locallyIntegrable_euclid1 hv)).sub (locallyIntegrable_euclid1 hv)).aestronglyMeasurable)
    ((((locallyIntegrable_spatialShift_iff h v).mpr hv).sub hv).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [spatialShift_apply, ← map_sub euclid1Equiv, euclid1Equiv.norm_map])

private lemma ae_abs_le_toReal_eLpNorm_1d {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ⊤ μ) : ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ⊤ μ).toReal := by
  have hfin : eLpNormEssSup g μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  rw [← Real.norm_eq_abs, eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (by rw [ofReal_norm]; exact hx)

private lemma tendsto_integral_abs_of_tendsto_eLpNorm {u : ℝ → ℝ → ℝ}
    (hu_loc : ∀ t ≥ 0, LocallyIntegrable (u t) volume) {K : Set ℝ} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (htend : Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|) (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
  have htr : Filter.Tendsto
      (fun t ↦ (eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K)).toReal)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  refine htr.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have hi : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
    ((hu_loc t ht).integrableOn_isCompact hK).sub ((hu_loc t₀ ht₀).integrableOn_isCompact hK)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]

private lemma integral_deriv_smoothCompactTest_eq_zero {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun t ↦ φ (t, p.2)) p.1 = 0) ∧
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hK := hφ.hasCompactSupport.isCompact
  constructor
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [deriv_fst_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]; simp,
      Measure.volume_eq_prod, integral_prod_symm _
        (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_t_smoothCompactTest hφ)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst)
        fun t ht ↦ ⟨(t, x), subset_tsupport φ ht, rfl⟩)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [deriv_snd_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]; simp,
      Measure.volume_eq_prod, integral_prod _
        (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_x_smoothCompactTest hφ)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)

private lemma ae_eq_zero_of_Icc_integral_nonpos {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_loc : LocallyIntegrable g volume)
    (h0 : ∀ k : ℕ, ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), g x ≤ 0) :
    ∀ᵐ x ∂volume, g x = 0 := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) → g x = 0 := fun k ↦ by
    have heq : ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), g x = 0 :=
      le_antisymm (h0 k) (integral_nonneg fun x ↦ hg_nn x)
    exact (ae_restrict_iff' measurableSet_Icc).mp ((integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) (hg_loc.integrableOn_isCompact isCompact_Icc)).mp heq)
  filter_upwards [ae_all_iff.mpr hk] with x hx
  exact hx ⌈|x|⌉₊ ⟨by linarith [neg_abs_le x, Nat.le_ceil |x|],
    by linarith [le_abs_self x, Nat.le_ceil |x|]⟩

private lemma preimage_euclid1_symm_Icc (R : ℝ) :
    euclid1Equiv.symm ⁻¹' Set.Icc (-R) R = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := by
  ext y; simp only [Set.mem_preimage, Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs,
    euclid1Equiv.symm.norm_map, Metric.mem_closedBall, dist_zero_right]

private lemma setIntegral_closedBall_euclid1_eq_Icc (R : ℝ) (g : ℝ → ℝ) :
    (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, g (euclid1Equiv.symm y)) =
      ∫ x in Set.Icc (-R) R, g x := by
  rw [← preimage_euclid1_symm_Icc R]
  exact euclid1Equiv.symm.measurePreserving.setIntegral_preimage_emb
    euclid1Equiv.symm.toHomeomorph.measurableEmbedding g (Set.Icc (-R) R)

private lemma integrableOn_abs_sub_Icc {B a b : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : Measurable g₁) (h₂ : Measurable g₂) (hb₁ : ∀ x, |g₁ x| ≤ B) (hb₂ : ∀ x, |g₂ x| ≤ B) :
    IntegrableOn (fun x ↦ |g₁ x - g₂ x|) (Set.Icc a b) volume :=
  Integrable.mono' (integrableOn_const (C := 2 * B) isCompact_Icc.measure_lt_top.ne)
    (continuous_abs.measurable.comp (h₁.sub h₂)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith [hb₁ x, hb₂ x]))

private lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (nhds 0) := by
  rw [show (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m from
    funext fun m ↦ by simp [zpow_neg, zpow_natCast, one_div, inv_pow]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma limit_isKruzkovEntropySolution1D_of_cauchy {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {L : ℝ≥0}
    {fm : ℕ → ℝ → ℝ} {u₀m : ℕ → ℝ → ℝ} {wm : ℕ → ℝ → ℝ → ℝ} {δm : ℕ → ℝ}
    (hfm_cont : ∀ m, Continuous (fm m))
    (hfm_lip : ∀ m, LipschitzOnWith L (fm m) (Set.Icc (-B) B))
    (hfm_err : ∀ m, ∀ s ∈ Set.Icc (-B) B, |fm m s - f s| ≤ δm m)
    (hδ_nn : ∀ m, 0 ≤ δm m) (hδ_lim : Filter.Tendsto δm Filter.atTop (nhds 0))
    (hw_sol : ∀ m, IsKruzkovEntropySolution1D (fm m) (u₀m m) (wm m))
    (hw_meas : ∀ m, Measurable (Function.uncurry (wm m)))
    (hw_bdd : ∀ m t x, 0 ≤ t → |wm m t x| ≤ B)
    (hw_cauchy : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ), |wm (m + 1) t x - wm m t x| ≤
        C * (2 : ℝ) ^ (-(m : ℤ)))
    (hu₀_err : ∀ K : ℕ, Filter.Tendsto
      (fun m ↦ ∫ x in Set.Icc (-(K + 1 : ℝ)) (K + 1 : ℝ), |u₀m m x - u₀ x|)
      Filter.atTop (nhds 0)) :
    ∃ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u ∧
      Measurable (Function.uncurry u) ∧ (∀ t ≥ 0, ∀ x, |u t x| ≤ B) := by
  let W : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m t y ↦ wm m t (euclid1Equiv.symm y)
  have hW_meas : ∀ m, Measurable (Function.uncurry (W m)) := fun m ↦
    (hw_meas m).comp (measurable_fst.prodMk (euclid1Equiv.symm.continuous.measurable.comp
      measurable_snd))
  have hW_bdd : ∀ m t y, 0 ≤ t → |W m t y| ≤ B := fun m t y ht ↦ hw_bdd m t _ ht
  have hW_cauchy : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ),
        |W (m + 1) t y - W m t y| ≤ C * (2 : ℝ) ^ (-(m : ℤ)) := fun m t ht ↦ by
    simpa only [W, setIntegral_closedBall_euclid1_eq_Icc (m + 1 : ℝ)
      (fun x ↦ |wm (m + 1) t x - wm m t x|)] using hw_cauchy m t ht
  obtain ⟨hU_meas, hU_bdd, _, hU_l1⟩ := seqLimsup_l1_limit hB hC hW_meas hW_bdd hW_cauchy
  let u : ℝ → ℝ → ℝ := fun t x ↦ seqLimsup B W t (euclid1Equiv x)
  have hu_meas : Measurable (Function.uncurry u) :=
    hU_meas.comp (measurable_fst.prodMk (euclid1Equiv.continuous.measurable.comp measurable_snd))
  have hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B := fun t ht x ↦ hU_bdd t ht (euclid1Equiv x)
  have hu_bdd_all : ∀ p : ℝ × ℝ, |u p.1 p.2| ≤ B := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · exact hu_bdd p.1 hp p.2
    · dsimp only [u]; rw [seqLimsup_of_neg B W (lt_of_not_ge hp) _, abs_zero]; exact hB
  have hu_slice_m : ∀ t, Measurable (u t) := fun t ↦
    hu_meas.comp (measurable_const.prodMk measurable_id)
  have hw_slice_m : ∀ m t, Measurable (wm m t) := fun m t ↦
    (hw_meas m).comp (measurable_const.prodMk measurable_id)
  have hl1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ), |wm m t x - u t x| ≤
        2 * C * (2 : ℝ) ^ (-(m : ℤ)) := fun m t ht ↦ by
    rw [← setIntegral_closedBall_euclid1_eq_Icc (m + 1 : ℝ) (fun x ↦ |wm m t x - u t x|)]
    simpa only [W, u, LinearIsometryEquiv.apply_symm_apply] using hU_l1 m t ht
  have hu_loc_slice : ∀ t ≥ 0, LocallyIntegrable (u t) volume := fun t ht ↦
    (memLp_top_of_bound (hu_slice_m t).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd t ht x)
      ).locallyIntegrable le_top
  have hu_zero : u 0 =ᵐ[volume] u₀ := by
    have hzero := ae_eq_zero_of_Icc_integral_nonpos (fun x ↦ abs_nonneg (u 0 x - u₀ x))
      (locallyIntegrable_abs_1d ((hu_loc_slice 0 le_rfl).sub (hu₀.locallyIntegrable le_top)))
      fun K ↦ ?_
    · exact hzero.mono fun _ hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)
    let S := Set.Icc (-(K + 1 : ℝ)) (K + 1 : ℝ)
    have hstep : ∀ m ≥ K, ∫ x in S, |u 0 x - u₀ x| ≤
        2 * C * (2 : ℝ) ^ (-(m : ℤ)) + ∫ x in S, |u₀m m x - u₀ x| := fun m hm ↦ by
      have hsub : S ⊆ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) := fun x hx ↦
        ⟨by linarith [hx.1, show (K : ℝ) ≤ m from Nat.cast_le.mpr hm],
          by linarith [hx.2, show (K : ℝ) ≤ m from Nat.cast_le.mpr hm]⟩
      have hi1 := integrableOn_abs_sub_Icc (hu_slice_m 0) (hw_slice_m m 0)
        (hu_bdd 0 le_rfl) (hw_bdd m 0 · le_rfl) (a := -(K + 1 : ℝ)) (b := (K + 1 : ℝ))
      have hi2 : IntegrableOn (fun x ↦ |wm m 0 x - u₀ x|) S volume :=
        (((hw_sol m).locallyIntegrable le_rfl).integrableOn_isCompact isCompact_Icc |>.sub
          ((hu₀.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc)).abs
      have htri : ∫ x in S, |u 0 x - u₀ x| ≤
          (∫ x in S, |u 0 x - wm m 0 x|) + ∫ x in S, |wm m 0 x - u₀ x| := by
        rw [← integral_add hi1 hi2]
        exact setIntegral_mono (((hu_loc_slice 0 le_rfl).integrableOn_isCompact isCompact_Icc).sub
          ((hu₀.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc)).abs
          (hi1.add hi2) fun x ↦ abs_sub_le (u 0 x) (wm m 0 x) (u₀ x)
      have hp1 : ∫ x in S, |u 0 x - wm m 0 x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ)) := by
        simp_rw [abs_sub_comm (u 0 _)]
        exact (setIntegral_mono_set (integrableOn_abs_sub_Icc (hw_slice_m m 0) (hu_slice_m 0)
          (hw_bdd m 0 · le_rfl) (hu_bdd 0 le_rfl))
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hsub)).trans (hl1 m 0 ⟨le_rfl, by positivity⟩)
      have hp2 : ∫ x in S, |wm m 0 x - u₀ x| = ∫ x in S, |u₀m m x - u₀ x| :=
        integral_congr_ae ((ae_restrict_of_ae (hw_sol m).ae_eq_zero).mono fun _ hx ↦ by
          dsimp only; rw [hx])
      linarith
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * C * (2 : ℝ) ^ (-(m : ℤ)) +
        ∫ x in S, |u₀m m x - u₀ x|) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_two_zpow_neg.const_mul (2 * C)).add (hu₀_err K)
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨K, hstep⟩)
  have hu_tendsto : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    intro K hK t₀ ht₀
    suffices hreal : Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|)
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) by
      have h0 : Filter.Tendsto (fun t ↦ ENNReal.ofReal (∫ x in K, |u t x - u t₀ x|))
          (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      refine h0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
      have hi : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
        ((hu_loc_slice t ht).integrableOn_isCompact hK).sub
          ((hu_loc_slice t₀ ht₀).integrableOn_isCompact hK)
      dsimp only
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hi]
      simp only [Real.norm_eq_abs]
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let K₀ : ℕ := ⌈max R_K 0⌉₊
    have hK_sub : K ⊆ Set.Icc (-(K₀ + 1 : ℝ)) (K₀ + 1 : ℝ) := fun x hx ↦ by
      have h1 : |x| ≤ R_K := by simpa [Metric.mem_closedBall, Real.dist_eq] using hRK hx
      have h2 : R_K ≤ (K₀ : ℝ) := (le_max_left R_K 0).trans (Nat.le_ceil _)
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have h2lim : Filter.Tendsto (fun m : ℕ ↦ 2 * C * (2 : ℝ) ^ (-(m : ℤ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_two_zpow_neg.const_mul (2 * C)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp h2lim) (ε / 3) (by positivity))
    let m : ℕ := max (max K₀ (⌈t₀⌉₊ + 1)) M₀
    have hm_err : 2 * C * (2 : ℝ) ^ (-(m : ℤ)) < ε / 3 := by
      have h := hM₀ m (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hKm : K ⊆ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) := fun x hx ↦ by
      have h := hK_sub hx
      have hmK : (K₀ : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _))
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have ht₀_m : t₀ + 1 ≤ (m + 1 : ℝ) := by
      have h1 : t₀ ≤ (⌈t₀⌉₊ : ℝ) := Nat.le_ceil t₀
      have h2 : (⌈t₀⌉₊ + 1 : ℝ) ≤ m := by
        exact_mod_cast (le_max_right K₀ (⌈t₀⌉₊ + 1)).trans (le_max_left _ M₀)
      linarith
    have hwm_ev := (tendsto_integral_abs_of_tendsto_eLpNorm
      (fun s hs ↦ (hw_sol m).locallyIntegrable hs) hK ht₀
      ((hw_sol m).tendsto_l1 hK ht₀)).eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < t₀ + 1)), hwm_ev] with t ht ht_lt hwm_lt
    have ht_lt' : t < t₀ + 1 := ht_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hi_b : ∀ g₁ g₂ : ℝ → ℝ, Measurable g₁ → Measurable g₂ →
        (∀ x, |g₁ x| ≤ B) → (∀ x, |g₂ x| ≤ B) → IntegrableOn (fun x ↦ |g₁ x - g₂ x|) K volume :=
      fun g₁ g₂ h₁ h₂ b₁ b₂ ↦ (integrableOn_abs_sub_Icc h₁ h₂ b₁ b₂).mono_set hKm
    have hi1 := hi_b _ _ (hu_slice_m t) (hw_slice_m m t) (hu_bdd t ht) (hw_bdd m t · ht)
    have hi2 := hi_b _ _ (hw_slice_m m t) (hw_slice_m m t₀) (hw_bdd m t · ht) (hw_bdd m t₀ · ht₀)
    have hi3 := hi_b _ _ (hw_slice_m m t₀) (hu_slice_m t₀) (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
    have htri : ∫ x in K, |u t x - u t₀ x| ≤ (∫ x in K, |u t x - wm m t x|) +
        (∫ x in K, |wm m t x - wm m t₀ x|) + ∫ x in K, |wm m t₀ x - u t₀ x| := by
      have hi12 : IntegrableOn (fun x ↦ |u t x - wm m t x| + |wm m t x - wm m t₀ x|) K volume :=
        hi1.add hi2
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
      refine setIntegral_mono (hi_b _ _ (hu_slice_m t) (hu_slice_m t₀) (hu_bdd t ht)
        (hu_bdd t₀ ht₀)) (hi12.add hi3) fun x ↦ ?_
      dsimp only [Pi.add_apply]
      linarith [abs_sub_le (u t x) (wm m t x) (u t₀ x), abs_sub_le (wm m t x) (wm m t₀ x) (u t₀ x)]
    have hp1 : ∫ x in K, |u t x - wm m t x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ)) := by
      simp_rw [abs_sub_comm (u t _)]
      exact (setIntegral_mono_set (integrableOn_abs_sub_Icc (hw_slice_m m t) (hu_slice_m t)
        (hw_bdd m t · ht) (hu_bdd t ht)) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hKm)).trans (hl1 m t ⟨ht, by linarith⟩)
    have hp3 : ∫ x in K, |wm m t₀ x - u t₀ x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ)) :=
      (setIntegral_mono_set (integrableOn_abs_sub_Icc (hw_slice_m m t₀) (hu_slice_m t₀)
        (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hKm)).trans (hl1 m t₀ ⟨ht₀, by linarith⟩)
    linarith [show ∫ x in K, |wm m t x - wm m t₀ x| < ε / 3 from hwm_lt]
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hu_memLp : MemLp (Function.uncurry u) ∞ (volume.restrict D) :=
    memLp_top_of_bound hu_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
  have hloc_u : LocallyIntegrableOn (Function.uncurry u) D volume :=
    (memLp_top_of_bound hu_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
      ).locallyIntegrable le_top |>.locallyIntegrableOn _
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hloc_fu : LocallyIntegrableOn (f ∘ Function.uncurry u) D volume :=
    (memLp_top_of_bound (hf.continuous.measurable.comp hu_meas).aestronglyMeasurable Cf
      (Filter.Eventually.of_forall fun p ↦ hCf (u p.1 p.2) (abs_le.mp (hu_bdd_all p)))
      ).locallyIntegrable le_top |>.locallyIntegrableOn _
  refine ⟨u, ⟨hu_memLp, hu_loc_slice, hu_zero, hu_tendsto, hloc_u, hloc_fu, fun k φ hφ ↦ ?_⟩,
    hu_meas, hu_bdd⟩
  have hφ_sm := hφ.isSmoothCompactTestOn
  let k' : ℝ := max (-B) (min k B)
  have hk'_mem : k' ∈ Set.Icc (-B) B := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hk'_abs : |k'| ≤ B := abs_le.mpr hk'_mem
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hflux_shift : ∀ (g : ℝ → ℝ) (s : ℝ), |s| ≤ B →
      kruzkovFlux g k s = kruzkovFlux g k' s +
        (if k < -B then g (-B) - g k else if B < k then g k - g B else 0) := fun g s hs ↦ by
    have hs_mem := abs_le.mp hs
    dsimp only [k']; rw [kruzkovFlux_apply, kruzkovFlux_apply]
    by_cases h1 : k < -B
    · have hk_le : k ≤ s := h1.le.trans hs_mem.1
      have hkB : k ≤ B := h1.le.trans (by linarith)
      rw [min_eq_left hkB, max_eq_left h1.le]
      simp only [h1, hk_le, hs_mem.1, ↓reduceIte]; ring
    · simp only [h1, ↓reduceIte]; rw [not_lt] at h1
      by_cases h2 : B < k
      · have hnk_le : ¬ k ≤ s := not_le.mpr (hs_mem.2.trans_lt h2)
        rw [min_eq_right h2.le, max_eq_right (by linarith : -B ≤ B)]
        simp only [h2, hnk_le, ↓reduceIte]
        by_cases hsB : B ≤ s
        · have hse : s = B := le_antisymm hs_mem.2 hsB
          subst hse; simp
        · simp only [hsB, ↓reduceIte]; ring
      · simp only [h2, ↓reduceIte]; rw [not_lt] at h2
        rw [min_eq_left h2, max_eq_right h1, add_zero]
  obtain ⟨_, h0x⟩ := integral_deriv_smoothCompactTest_eq_zero hφ_sm
  have hd_t := (integrable_deriv_t_smoothCompactTest hφ_sm).integrableOn (s := D)
  have hd_x := (integrable_deriv_x_smoothCompactTest hφ_sm).integrableOn (s := D)
  have hint_ent : ∀ (g : ℝ → ℝ), Continuous g → ∀ (v : ℝ × ℝ → ℝ), Measurable v →
      (∀ p ∈ D, |v p| ≤ B) → ∀ c₁ c₂ : ℝ, |c₁| ≤ max B |k| → |c₂| ≤ max B |k| →
      IntegrableOn (fun p ↦ |v p - c₁| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux g c₂ (v p) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
    fun g hg_c v hv_m hv_b c₁ c₂ hc₁ hc₂ ↦ by
      let B₁ := max B |k|
      obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := -B₁) (b := B₁)).exists_bound_of_continuousOn
        hg_c.continuousOn
      have hkf_c : Continuous (fun s ↦ kruzkovFlux g c₂ s) := by
        rw [show (fun s ↦ kruzkovFlux g c₂ s) = fun s ↦ 2 * g (max c₂ s) - g c₂ - g s from
          funext fun s ↦ by
            rw [kruzkovFlux_apply]; rcases le_total c₂ s with hle | hlt
            · simp only [hle, ↓reduceIte, max_eq_right hle]; ring
            · rcases eq_or_lt_of_le hlt with rfl | hgt
              · simp; ring
              · simp only [not_le.mpr hgt, ↓reduceIte, max_eq_left hlt]; ring]
        fun_prop
      have hae_D := ae_restrict_mem (μ := volume) hD_meas
      refine (Integrable.mono (hd_t.norm.const_mul (2 * B₁))
        ((continuous_abs.measurable.comp (hv_m.sub measurable_const)).aestronglyMeasurable.mul
          hd_t.aestronglyMeasurable) (hae_D.mono fun p hp ↦ ?_)).add
        (Integrable.mono (hd_x.norm.const_mul (2 * max Cg 0))
          ((hkf_c.measurable.comp hv_m).aestronglyMeasurable.mul hd_x.aestronglyMeasurable)
          (hae_D.mono fun p hp ↦ ?_))
      · change ‖|v p - c₁| * deriv (fun s ↦ φ (s, p.2)) p.1‖ ≤
          ‖(2 * B₁) * ‖deriv (fun s ↦ φ (s, p.2)) p.1‖‖
        have hb1 : |v p| ≤ B₁ := (hv_b p hp).trans (le_max_left _ _)
        rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg zero_le_two ((abs_nonneg k).trans (le_max_right B |k|)))
            (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (norm_nonneg _)
      · change ‖kruzkovFlux g c₂ (v p) * deriv (fun x ↦ φ (p.1, x)) p.2‖ ≤
          ‖(2 * max Cg 0) * ‖deriv (fun x ↦ φ (p.1, x)) p.2‖‖
        have hvp : |v p| ≤ B₁ := (hv_b p hp).trans (le_max_left _ _)
        have hgs : |g (v p)| ≤ max Cg 0 :=
          (hCg (v p) (abs_le.mp hvp)).trans (le_max_left _ _)
        have hgc : |g c₂| ≤ max Cg 0 :=
          (hCg c₂ (abs_le.mp hc₂)).trans (le_max_left _ _)
        have hkf_b : |kruzkovFlux g c₂ (v p)| ≤ 2 * max Cg 0 := by
          rw [kruzkovFlux_apply]; split_ifs <;> exact (abs_sub _ _).trans (by linarith)
        rw [norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right hkf_b (norm_nonneg _)
  have hshift_eq : ∀ (g : ℝ → ℝ), Continuous g → ∀ (v : ℝ × ℝ → ℝ), Measurable v →
      (∀ p ∈ D, |v p| ≤ B) →
      (∫ p in D, (|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux g k (v p) * deriv (fun x ↦ φ (p.1, x)) p.2)) =
      ∫ p in D, (|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux g k' (v p) * deriv (fun x ↦ φ (p.1, x)) p.2) :=
    fun g hg_c v hv_m hv_b ↦ by
      let cg : ℝ := if k < -B then g (-B) - g k else if B < k then g k - g B else 0
      have hi_k' := hint_ent g hg_c v hv_m hv_b k k' (le_max_right _ _)
        (hk'_abs.trans (le_max_left _ _))
      have hi_c : IntegrableOn (fun p ↦ cg * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
        hd_x.const_mul cg
      have hc0 : ∫ p in D, cg * deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
        rw [integral_const_mul, h0x, mul_zero]
      have hcg_eq : (∫ p in D, (|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux g k (v p) * deriv (fun x ↦ φ (p.1, x)) p.2)) =
          ∫ p in D, ((|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux g k' (v p) * deriv (fun x ↦ φ (p.1, x)) p.2) +
            cg * deriv (fun x ↦ φ (p.1, x)) p.2) :=
        setIntegral_congr_fun hD_meas fun p hp ↦ by
          rw [hflux_shift g (v p) (hv_b p hp)]; ring
      rw [hcg_eq, integral_add hi_k' hi_c, hc0, add_zero]
  let I_ent : (ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ := fun g v ↦
    ∫ p in D, (|v p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      kruzkovFlux g k' (v p) * deriv (fun x ↦ φ (p.1, x)) p.2)
  rw [hshift_eq f hf.continuous (Function.uncurry u) hu_meas fun p _ ↦ hu_bdd_all p]
  have hIm_nonneg : ∀ m, 0 ≤ I_ent (fm m) (Function.uncurry (wm m)) := fun m ↦ by
    dsimp only [I_ent]
    rw [← hshift_eq (fm m) (hfm_cont m) (Function.uncurry (wm m)) (hw_meas m)
      fun p hp ↦ hw_bdd m p.1 p.2 hp.1.le]
    exact (hw_sol m).satisfiesKruzkovEntropy1DOn.entropy_ineq k hφ
  obtain ⟨R_φ, hR_φ⟩ := hφ_sm.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let N₀ : ℕ := ⌈max R_φ 0⌉₊
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (N₀ + 1 : ℝ) ×ˢ Set.Icc (-(N₀ + 1 : ℝ)) (N₀ + 1 : ℝ)
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hφ_out : ∀ p ∉ Q, p ∉ tsupport φ := fun p hp hm ↦ hp (by
    have h1 := hφ_sm.tsupport_subset hm
    have h2 := Metric.mem_closedBall.mp (hR_φ hm)
    rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right,
      Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have hRN : R_φ ≤ (N₀ + 1 : ℝ) := (le_max_left R_φ 0).trans ((Nat.le_ceil _).trans (by linarith))
    exact ⟨⟨h1.1.le, (le_abs_self p.1).trans ((le_max_left _ _).trans (h2.trans hRN))⟩,
      abs_le.mp ((le_max_right _ _).trans (h2.trans hRN))⟩)
  have h1φ : ContDiff ℝ 1 φ := hφ_sm.contDiff.of_le (by simp)
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv h1φ)]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv h1φ)]; fun_prop
  obtain ⟨M_t, hM_t⟩ := hQ_comp.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨M_x, hM_x⟩ := hQ_comp.exists_bound_of_continuousOn hdx_c.continuousOn
  let Mφ : ℝ := max (max M_t M_x) 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hstep_ent : ∀ m ≥ N₀,
      |I_ent (fm m) (Function.uncurry (wm m)) - I_ent f (Function.uncurry u)| ≤
        Mφ * (1 + (L : ℝ)) * (N₀ + 1 : ℝ) * (2 * C * (2 : ℝ) ^ (-(m : ℤ))) +
          (N₀ + 1 : ℝ) * (2 * (N₀ + 1 : ℝ)) * (2 * δm m * Mφ) := fun m hm ↦ by
    have hi_m := hint_ent (fm m) (hfm_cont m) (Function.uncurry (wm m)) (hw_meas m)
      (fun p hp ↦ hw_bdd m p.1 p.2 hp.1.le) k k' (le_max_right _ _)
      (hk'_abs.trans (le_max_left _ _))
    have hi_u := hint_ent f hf.continuous (Function.uncurry u) hu_meas
      (fun p _ ↦ hu_bdd_all p) k k' (le_max_right _ _) (hk'_abs.trans (le_max_left _ _))
    dsimp only [I_ent]
    rw [← integral_sub hi_m hi_u]
    let diff : ℝ × ℝ → ℝ := fun p ↦
      (|wm m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux (fm m) k' (wm m p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) -
      (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k' (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)
    have hdiff_zero_compl : ∀ p ∉ D ∩ Q, (if p ∈ D then diff p else 0) = 0 := fun p hp ↦ by
      by_cases hpD : p ∈ D
      · simp only [hpD, ↓reduceIte]
        have hpQ : p ∉ Q := fun hQ ↦ hp ⟨hpD, hQ⟩
        have hnt := hφ_out p hpQ
        have h01 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
          rw [deriv_fst_eq_fderiv h1φ p, fderiv_eq_zero_of_notMem_tsupport hnt]; simp
        have h02 : deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
          rw [deriv_snd_eq_fderiv h1φ p, fderiv_eq_zero_of_notMem_tsupport hnt]; simp
        dsimp only [diff]; rw [h01, h02]; ring
      · simp only [hpD, ↓reduceIte]
    have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hnull_Q : volume (Q \ (D ∩ Q) : Set (ℝ × ℝ)) = 0 := by
      have hsub : Q \ (D ∩ Q) ⊆ ({0} : Set ℝ) ×ˢ Set.Icc (-(N₀ + 1 : ℝ)) (N₀ + 1 : ℝ) :=
        fun p ⟨hpQ, hpDQ⟩ ↦ ⟨Set.mem_singleton_iff.mpr (le_antisymm
          (not_lt.mp fun hpos ↦ hpDQ ⟨⟨hpos, trivial⟩, hpQ⟩) hpQ.1.1), hpQ.2⟩
      exact measure_mono_null hsub (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
    have hae_DQ_Q : (D ∩ Q : Set (ℝ × ℝ)) =ᵐ[volume] Q :=
      ae_eq_set.mpr ⟨by
        rw [show (D ∩ Q) \ Q = ∅ from Set.ext fun _ ↦ ⟨fun ⟨⟨_, h⟩, hn⟩ ↦ hn h, False.elim⟩,
          measure_empty], hnull_Q⟩
    have heq_DQ : ∫ p in D, diff p = ∫ p in Q, diff p := by
      have h1 : ∫ p in D, diff p = ∫ p in D ∩ Q, diff p := by
        rw [← integral_indicator hD_meas, ← integral_indicator (hD_meas.inter hQ_meas)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        by_cases hpQ : p ∈ Q
        · by_cases hpD : p ∈ D
          · rw [Set.indicator_of_mem (show p ∈ D from hpD),
              Set.indicator_of_mem (show p ∈ D ∩ Q from ⟨hpD, hpQ⟩)]
          · rw [Set.indicator_of_notMem (show p ∉ D from hpD),
              Set.indicator_of_notMem (show p ∉ D ∩ Q from fun h ↦ hpD h.1)]
        · have h0 := hdiff_zero_compl p (fun h ↦ hpQ h.2)
          by_cases hpD : p ∈ D
          · simp only [hpD, ↓reduceIte] at h0
            rw [Set.indicator_of_mem (show p ∈ D from hpD),
              Set.indicator_of_notMem (show p ∉ D ∩ Q from fun h ↦ hpQ h.2), h0]
          · rw [Set.indicator_of_notMem (show p ∉ D from hpD),
              Set.indicator_of_notMem (show p ∉ D ∩ Q from fun h ↦ hpD h.1)]
      exact h1.trans (setIntegral_congr_set hae_DQ_Q)
    change |∫ p in D, diff p| ≤ _
    rw [heq_DQ, ← Real.norm_eq_abs]
    let maj : ℝ × ℝ → ℝ := fun p ↦ Mφ * (1 + (L : ℝ)) * |wm m p.1 p.2 - u p.1 p.2| + 2 * δm m * Mφ
    have hmaj_int : IntegrableOn maj Q volume := by
      have habs_int : IntegrableOn (fun p : ℝ × ℝ ↦ |wm m p.1 p.2 - u p.1 p.2|) Q volume :=
        Integrable.mono' (integrableOn_const (C := 2 * B) hQ_comp.measure_lt_top.ne)
          (continuous_abs.measurable.comp ((hw_meas m).sub hu_meas)).aestronglyMeasurable
          ((ae_restrict_mem hQ_meas).mono fun p hp ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact (abs_sub _ _).trans (by linarith [hw_bdd m p.1 p.2 hp.1.1, hu_bdd_all p]))
      exact (habs_int.const_mul _).add (integrableOn_const hQ_comp.measure_lt_top.ne)
    have hdiff_int : IntegrableOn diff Q volume :=
      ((hi_m.sub hi_u).mono_set Set.inter_subset_left).congr_set_ae hae_DQ_Q.symm
    have hpt : ∀ p ∈ Q, ‖diff p‖ ≤ maj p := fun p hp ↦ by
      have hdt_b : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ Mφ :=
        (show |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ M_t by
          simpa [Real.norm_eq_abs] using hM_t p hp).trans
          ((le_max_left M_t M_x).trans (le_max_left _ 0))
      have hdx_b : |deriv (fun x ↦ φ (p.1, x)) p.2| ≤ Mφ :=
        (show |deriv (fun x ↦ φ (p.1, x)) p.2| ≤ M_x by
          simpa [Real.norm_eq_abs] using hM_x p hp).trans
          ((le_max_right M_t M_x).trans (le_max_left _ 0))
      have hwb : |wm m p.1 p.2| ≤ B := hw_bdd m p.1 p.2 hp.1.1
      have hub' : |u p.1 p.2| ≤ B := hu_bdd_all p
      have ht_part : |(|wm m p.1 p.2 - k| - |u p.1 p.2 - k|) * deriv (fun s ↦ φ (s, p.2)) p.1| ≤
          Mφ * |wm m p.1 p.2 - u p.1 p.2| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul hdt_b ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq
          (by congr 1; ring)) (abs_nonneg _) hMφ_nn
      have hkf_diff : |kruzkovFlux (fm m) k' (wm m p.1 p.2) - kruzkovFlux f k' (u p.1 p.2)| ≤
          (L : ℝ) * |wm m p.1 p.2 - u p.1 p.2| + 2 * δm m := by
        have h1 := abs_kruzkovFlux_sub_le_of_lipschitzOnWith hB (hfm_lip m) hk'_abs hwb hub'
        have h2 : |kruzkovFlux (fm m) k' (u p.1 p.2) - kruzkovFlux f k' (u p.1 p.2)| ≤
            2 * δm m := by
          rw [kruzkovFlux_sub_kruzkovFlux_eq, kruzkovFlux_apply]
          have he1 := hfm_err m (u p.1 p.2) (abs_le.mp hub')
          have he2 := hfm_err m k' hk'_mem
          split_ifs <;> exact (abs_sub _ _).trans (by linarith)
        exact (abs_sub_le _ (kruzkovFlux (fm m) k' (u p.1 p.2)) _).trans (add_le_add h1 h2)
      have hx_part : |(kruzkovFlux (fm m) k' (wm m p.1 p.2) - kruzkovFlux f k' (u p.1 p.2)) *
          deriv (fun x ↦ φ (p.1, x)) p.2| ≤
          Mφ * ((L : ℝ) * |wm m p.1 p.2 - u p.1 p.2|) + 2 * δm m * Mφ := by
        rw [abs_mul]
        exact (mul_le_mul hkf_diff hdx_b (abs_nonneg _)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg L) (abs_nonneg _))
            (mul_nonneg zero_le_two (hδ_nn m)))).trans_eq (by ring)
      rw [Real.norm_eq_abs, show diff p =
        (|wm m p.1 p.2 - k| - |u p.1 p.2 - k|) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        (kruzkovFlux (fm m) k' (wm m p.1 p.2) - kruzkovFlux f k' (u p.1 p.2)) *
          deriv (fun x ↦ φ (p.1, x)) p.2 by dsimp only [diff]; ring]
      exact (abs_add_le _ _).trans
        ((add_le_add ht_part hx_part).trans_eq (by dsimp only [maj]; ring))
    have hmaj_bound : ∫ p in Q, maj p ≤
        Mφ * (1 + (L : ℝ)) * (N₀ + 1 : ℝ) * (2 * C * (2 : ℝ) ^ (-(m : ℤ))) +
          (N₀ + 1 : ℝ) * (2 * (N₀ + 1 : ℝ)) * (2 * δm m * Mφ) := by
      have habs_Q : IntegrableOn (fun p : ℝ × ℝ ↦ |wm m p.1 p.2 - u p.1 p.2|) Q volume :=
        Integrable.mono' (integrableOn_const (C := 2 * B) hQ_comp.measure_lt_top.ne)
          (continuous_abs.measurable.comp ((hw_meas m).sub hu_meas)).aestronglyMeasurable
          ((ae_restrict_mem hQ_meas).mono fun p hp ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact (abs_sub _ _).trans (by linarith [hw_bdd m p.1 p.2 hp.1.1, hu_bdd_all p]))
      dsimp only [maj]
      rw [integral_add (habs_Q.const_mul _) (integrableOn_const hQ_comp.measure_lt_top.ne),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      have hvolQ : volume.real Q = (N₀ + 1 : ℝ) * (2 * (N₀ + 1 : ℝ)) := by
        dsimp only [Q]; rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Icc, Real.volume_Icc, sub_zero,
          show (N₀ + 1 : ℝ) - -(N₀ + 1 : ℝ) = 2 * (N₀ + 1 : ℝ) by ring,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      rw [hvolQ]
      have hprod_int : ∫ p in Q, |wm m p.1 p.2 - u p.1 p.2| ≤
          (N₀ + 1 : ℝ) * (2 * C * (2 : ℝ) ^ (-(m : ℤ))) := by
        have hmpQ : (volume : Measure (ℝ × ℝ)).restrict Q =
            (volume.restrict (Set.Icc (0 : ℝ) (N₀ + 1 : ℝ))).prod
              (volume.restrict (Set.Icc (-(N₀ + 1 : ℝ)) (N₀ + 1 : ℝ))) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have habs_Qp : Integrable (fun p : ℝ × ℝ ↦ |wm m p.1 p.2 - u p.1 p.2|)
            ((volume.restrict (Set.Icc (0 : ℝ) (N₀ + 1 : ℝ))).prod
              (volume.restrict (Set.Icc (-(N₀ + 1 : ℝ)) (N₀ + 1 : ℝ)))) := hmpQ ▸ habs_Q
        rw [hmpQ, integral_prod _ habs_Qp]
        have hslice_le : ∀ t ∈ Set.Icc (0 : ℝ) (N₀ + 1 : ℝ),
            ∫ x in Set.Icc (-(N₀ + 1 : ℝ)) (N₀ + 1 : ℝ), |wm m t x - u t x| ≤
              2 * C * (2 : ℝ) ^ (-(m : ℤ)) := fun t ht ↦ by
          have hmN : (N₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
          have hsub : Set.Icc (-(N₀ + 1 : ℝ)) (N₀ + 1 : ℝ) ⊆ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) :=
            fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (setIntegral_mono_set (integrableOn_abs_sub_Icc (hw_slice_m m t) (hu_slice_m t)
            (hw_bdd m t · ht.1) (hu_bdd t ht.1))
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hsub)).trans (hl1 m t ⟨ht.1, by linarith [ht.2]⟩)
        refine (setIntegral_mono_on habs_Qp.integral_prod_left
          (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hslice_le
          ).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
      have hcoeff : 0 ≤ Mφ * (1 + (L : ℝ)) := mul_nonneg hMφ_nn (by positivity)
      linarith [mul_le_mul_of_nonneg_left hprod_int hcoeff]
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hdiff_int.norm hmaj_int hQ_meas hpt).trans hmaj_bound)
  have herr_lim : Filter.Tendsto (fun m : ℕ ↦
      Mφ * (1 + (L : ℝ)) * (N₀ + 1 : ℝ) * (2 * C * (2 : ℝ) ^ (-(m : ℤ))) +
        (N₀ + 1 : ℝ) * (2 * (N₀ + 1 : ℝ)) * (2 * δm m * Mφ)) Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_two_zpow_neg.const_mul (2 * C)).const_mul
      (Mφ * (1 + (L : ℝ)) * (N₀ + 1 : ℝ))).add
      (((hδ_lim.const_mul 2).mul_const Mφ).const_mul ((N₀ + 1 : ℝ) * (2 * (N₀ + 1 : ℝ))))
    simpa only [mul_zero, zero_mul, add_zero] using h1
  have htend_I : Filter.Tendsto (fun m ↦ I_ent (fm m) (Function.uncurry (wm m)))
      Filter.atTop (nhds (I_ent f (Function.uncurry u))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Filter.eventually_atTop.mpr ⟨N₀, hstep_ent⟩,
      herr_lim.eventually (Iio_mem_nhds hε)] with m hm hlt
    rw [Real.dist_eq]; exact hm.trans_lt hlt
  exact ge_of_tendsto htend_I (Filter.Eventually.of_forall hIm_nonneg)

private lemma exists_locLip_of_lipschitz_compactSupport {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {B : ℝ} (hB : 0 ≤ B) {w₀ : ℝ → ℝ} {Lw : ℝ≥0} (hw_lip : LipschitzWith Lw w₀)
    (hw_cs : HasCompactSupport w₀) (hw_bdd : ∀ x, |w₀ x| ≤ B) :
    ∃ w : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f w₀ w ∧
      Measurable (Function.uncurry w) ∧ (∀ t ≥ 0, ∀ x, |w t x| ≤ B) := by
  obtain ⟨L, hf_lip1⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf (B + 1)
  let fc : ℝ → ℝ := fun s ↦ f (max (-(B + 1)) (min s (B + 1)))
  have hfc_lip : LipschitzWith L fc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hm : ∀ z, max (-(B + 1)) (min z (B + 1)) ∈ Set.Icc (-(B + 1)) (B + 1) := fun z ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hcl : LipschitzWith 1 (fun z ↦ max (-(B + 1)) (min z (B + 1))) :=
      (LipschitzWith.id.min_const (B + 1)).const_max (-(B + 1))
    exact (hf_lip1.dist_le_mul _ (hm x) _ (hm y)).trans
      (by simpa using mul_le_mul_of_nonneg_left (hcl.dist_le_mul x y) (NNReal.coe_nonneg L))
  let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  let fn : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fc
  have hfn_cd : ∀ n, ContDiff ℝ ∞ (fn n) := fun n ↦
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      hfc_lip.continuous.locallyIntegrable
  have hfn_lip : ∀ n, LipschitzWith L (fn n) := fun n ↦ hfc_lip.normed_convolution (ρ n)
  let hseq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < hseq n := fun n ↦ by dsimp only [hseq]; positivity
  have hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfn_err : ∀ n, ∀ s ∈ Set.Icc (-B) B, |fn n s - f s| ≤ (L : ℝ) * hseq n := fun n s hs ↦ by
    have hfcs : fc s = f s := by
      dsimp only [fc]
      rw [min_eq_left (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
    rw [← hfcs, ← Real.dist_eq]
    refine (ρ n).dist_normed_convolution_le hfc_lip.continuous.aestronglyMeasurable fun y hy ↦ ?_
    rw [Metric.mem_ball, show (ρ n).rOut = hseq n by simp [ρ, hseq]] at hy
    exact (hfc_lip.dist_le_mul y s).trans (mul_le_mul_of_nonneg_left hy.le (NNReal.coe_nonneg L))
  let W₀ : EuclideanSpace ℝ (Fin 1) → ℝ := w₀ ∘ euclid1Equiv.symm
  have hW₀_lip : LipschitzWith Lw W₀ :=
    (hw_lip.comp euclid1Equiv.symm.lipschitzWith).weaken (by simp)
  have hW₀_cs : HasCompactSupport W₀ :=
    HasCompactSupport.of_support_subset_isCompact (hw_cs.isCompact.image euclid1Equiv.continuous)
      fun y hy ↦ ⟨euclid1Equiv.symm y, subset_tsupport w₀ hy,
        LinearIsometryEquiv.apply_symm_apply _ _⟩
  have hex_n : ∀ n : ℕ, ∃ Wn : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsKruzkovEntropySolution (euclid1Equiv ∘ fn n) W₀ Wn ∧
        Measurable (Function.uncurry Wn) ∧ (∀ t ≥ 0, ∀ y, |Wn t y| ≤ B) := fun n ↦
    kruzkov_exists_of_lipschitz_compactSupport le_rfl
      (euclid1Equiv.contDiff.comp ((hfn_cd n).of_le (by simp))) hB hW₀_lip hW₀_cs fun _ ↦ hw_bdd _
  let Wn : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n ↦ Classical.choose (hex_n n)
  have hWn_sol : ∀ n, IsKruzkovEntropySolution (euclid1Equiv ∘ fn n) W₀ (Wn n) :=
    fun n ↦ (Classical.choose_spec (hex_n n)).1
  have hWn_meas : ∀ n, Measurable (Function.uncurry (Wn n)) :=
    fun n ↦ (Classical.choose_spec (hex_n n)).2.1
  have hWn_bdd : ∀ n t y, 0 ≤ t → |Wn n t y| ≤ B :=
    fun n t y ht ↦ (Classical.choose_spec (hex_n n)).2.2 t ht y
  let vn : ℕ → ℝ → ℝ → ℝ := fun n t x ↦ Wn n t (euclid1Equiv x)
  have hvn_sol : ∀ n, IsKruzkovEntropySolution1D (fn n) w₀ (vn n) := fun n ↦ by
    rw [isKruzkovEntropySolution1D_iff_euclid1]
    simpa only [vn, W₀, LinearIsometryEquiv.apply_symm_apply] using hWn_sol n
  have hvn_meas : ∀ n, Measurable (Function.uncurry (vn n)) := fun n ↦
    (hWn_meas n).comp (measurable_fst.prodMk (euclid1Equiv.continuous.measurable.comp
      measurable_snd))
  have hw₀_memLp : MemLp w₀ ∞ volume :=
    memLp_top_of_bound hw_lip.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hw_bdd x)
  have hw₀_int : Integrable w₀ volume := hw_lip.continuous.integrable_of_hasCompactSupport hw_cs
  have hvn_int : ∀ n, ∀ t ≥ 0, Integrable (vn n t) volume := fun n t ht ↦ by
    obtain ⟨hi, _⟩ := kruzkov1D_l1_contraction_locLip (hfn_lip n).locallyLipschitz hw₀_memLp
      (memLp_top_const (0 : ℝ)) (hvn_sol n) (isKruzkovEntropySolution1D_const (fn n) 0)
      (by simpa using hw₀_int) ht
    simpa using hi
  have htv_lt : TauCeti.totalVariationOn volume ⊤ w₀ < ⊤ :=
    hw_cs.totalVariationOn_lt_top hw_lip
  set V₀ : ℝ := (TauCeti.totalVariationOn volume ⊤ w₀).toReal
  have hV₀_nn : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have htv₀_le : TauCeti.totalVariationOn volume ⊤ w₀ ≤ ENNReal.ofReal V₀ :=
    (ENNReal.ofReal_toReal htv_lt.ne).symm.le
  let useq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n t y ↦ if 0 ≤ t then Wn n t y else 0
  have huseq_meas : ∀ n t, Measurable (useq n t) := fun n t ↦ by
    by_cases ht : 0 ≤ t
    · have heq : useq n t = fun y ↦ Wn n t y := funext fun y ↦ by simp only [useq, ht, ↓reduceIte]
      rw [heq]; exact (hWn_meas n).comp (measurable_const.prodMk measurable_id)
    · have heq : useq n t = fun _ ↦ 0 := funext fun y ↦ by simp only [useq, ht, ↓reduceIte]
      rw [heq]; exact measurable_const
  have huseq_bdd : ∀ n t y, |useq n t y| ≤ B := fun n t y ↦ by
    by_cases ht : 0 ≤ t
    · simpa only [useq, ht, ↓reduceIte] using hWn_bdd n t y ht
    · simp only [useq, ht, ↓reduceIte, abs_zero]; exact hB
  have huseq_int : ∀ n t, Integrable (useq n t) volume := fun n t ↦ by
    by_cases ht : 0 ≤ t
    · have hi := (euclid1Equiv.symm.measurePreserving.integrable_comp_emb
        euclid1Equiv.symm.toHomeomorph.measurableEmbedding).mpr (hvn_int n t ht)
      exact hi.congr (Filter.Eventually.of_forall fun y ↦ by
        simp only [useq, ht, ↓reduceIte, vn, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply])
    · have heq : useq n t = 0 := funext fun y ↦ by simp only [useq, ht, ↓reduceIte]; rfl
      rw [heq]; exact integrable_zero _ _ _
  have huseq_shift : ∀ n t y,
      ∫ x, |useq n t (x + y) - useq n t x| ≤ V₀ * ∑ i : Fin 1, |y i| := fun n t y ↦ by
    by_cases ht : 0 ≤ t
    · simp only [useq, ht, ↓reduceIte, Fin.sum_univ_one]
      let h : ℝ := -(euclid1Equiv.symm y)
      have heq : (∫ x : EuclideanSpace ℝ (Fin 1), |Wn n t (x + y) - Wn n t x|) =
          ∫ r : ℝ, |spatialShift h (vn n t) r - vn n t r| := by
        rw [← euclid1Equiv.measurePreserving.integral_comp
          euclid1Equiv.toHomeomorph.measurableEmbedding]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only [Function.comp_apply, vn, spatialShift_apply, h]
        have hy_eq : euclid1Equiv r + y = euclid1Equiv (r - -(euclid1Equiv.symm y)) := by
          rw [sub_neg_eq_add, map_add, LinearIsometryEquiv.apply_symm_apply]
        rw [hy_eq]
      rw [heq]
      have htv_t : distributionalTV (fun r ↦ euclid1Equiv (vn n t r)) ≤ ENNReal.ofReal V₀ := by
        rw [distributionalTV_euclid1_eq_totalVariationOn ((hvn_sol n).locallyIntegrable ht)]
        exact (kruzkov1D_totalVariationOn_le_locLip (hfn_lip n).locallyLipschitz hw₀_memLp
          (hvn_sol n) ht).trans htv₀_le
      have hel := (eLpNorm_spatialShift_sub_euclid1_eq h ((hvn_sol n).locallyIntegrable ht)).symm
        |>.trans_le (eLpNorm_spatialShift_sub_le_of_distributionalTV_le hV₀_nn h
          (locallyIntegrable_euclid1 ((hvn_sol n).locallyIntegrable ht)) htv_t)
      have hsh_int : Integrable (fun r ↦ spatialShift h (vn n t) r - vn n t r) volume :=
        ((hvn_int n t ht).comp_sub_right h).sub (hvn_int n t ht)
      rw [eLpNorm_one_eq_lintegral_eNorm hsh_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsh_int,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hV₀_nn (abs_nonneg h))] at hel
      have hy0 : |h| = |y 0| := by simp [h, euclid1Equiv_symm_apply]
      simpa only [Real.norm_eq_abs, hy0] using hel
    · simp only [useq, ht, ↓reduceIte, sub_self, abs_zero, integral_zero, Fin.sum_univ_one]
      exact mul_nonneg hV₀_nn (abs_nonneg _)
  have huseq_time : ∀ n t s, 0 ≤ t → 0 ≤ s →
      ∫ x, |useq n t x - useq n s x| ≤ ((L : ℝ) * V₀) * (|t - s| + hseq n) :=
    fun n t s ht hs ↦ by
      simp only [useq, ht, hs, ↓reduceIte]
      have heq : (∫ x : EuclideanSpace ℝ (Fin 1), |Wn n t x - Wn n s x|) =
          ∫ r : ℝ, |vn n t r - vn n s r| :=
        (euclid1Equiv.measurePreserving.integral_comp
          euclid1Equiv.toHomeomorph.measurableEmbedding (fun x ↦ |Wn n t x - Wn n s x|)).symm
      rw [heq]
      exact (kruzkov1D_time_l1_lipschitz_of_totalVariationOn (hfn_lip n) hV₀_nn hw₀_memLp
        hw₀_int htv₀_le (hvn_sol n) ht hs).trans
        (mul_le_mul_of_nonneg_left (by linarith [hh_pos n])
          (mul_nonneg (NNReal.coe_nonneg L) hV₀_nn))
  obtain ⟨diag, hdiag_mono, hdiag_cauchy⟩ := exists_diag_subseq_l1_cauchy hV₀_nn
    (mul_nonneg (NNReal.coe_nonneg L) hV₀_nn) hh_pos hh_lim huseq_meas huseq_bdd huseq_int
    huseq_shift huseq_time
  exact limit_isKruzkovEntropySolution1D_of_cauchy hf hw₀_memLp hB zero_le_one
    (fun m ↦ (hfn_cd (diag m)).continuous)
    (fun m ↦ (hfn_lip (diag m)).lipschitzOnWith)
    (fun m s hs ↦ hfn_err (diag m) s hs)
    (fun m ↦ mul_nonneg (NNReal.coe_nonneg L) (hh_pos (diag m)).le)
    (by
      simpa only [Function.comp_def, mul_zero] using
        (hh_lim.comp hdiag_mono.tendsto_atTop).const_mul (L : ℝ))
    (fun m ↦ hvn_sol (diag m)) (fun m ↦ hvn_meas (diag m))
    (fun m t x ht ↦ hWn_bdd (diag m) t _ ht)
    (fun m t ht ↦ by
      have hc := hdiag_cauchy m t ht
      simp only [useq, ht.1, ↓reduceIte] at hc
      simpa only [one_mul, vn, ← setIntegral_closedBall_euclid1_eq_Icc (m + 1 : ℝ)
        (fun x ↦ |vn (diag (m + 1)) t x - vn (diag m) t x|),
        LinearIsometryEquiv.apply_symm_apply] using hc)
    fun _ ↦ by simp [sub_self]

/-- **Global existence of 1D Kružkov entropy solutions for locally Lipschitz fluxes** and
arbitrary $L^\infty(\mathbb{R})$ initial data. -/
theorem kruzkov1D_exists_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u := by
  let B : ℝ := (eLpNorm u₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨L, hf_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf B
  let Rm : ℕ → ℝ := fun m ↦ (m + 2 : ℝ) + (L : ℝ) * (m + 2 : ℝ) + 1
  let εm : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ))
  have hεm_pos : ∀ m, 0 < εm m := fun m ↦ zpow_pos zero_lt_two _
  have happrox : ∀ m : ℕ, ∃ (v : ℝ → ℝ) (Lm : ℝ≥0), LipschitzWith Lm v ∧ HasCompactSupport v ∧
      (∀ x, |v x| ≤ B) ∧ ∫ x in Set.Icc (-(Rm m)) (Rm m), |v x - u₀ x| ≤ εm m := fun m ↦ by
    let g₀ : ℝ → ℝ := hu₀.aestronglyMeasurable.mk u₀
    have hg₀_m : Measurable g₀ := hu₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg₀_ae : u₀ =ᵐ[volume] g₀ := hu₀.aestronglyMeasurable.ae_eq_mk
    let g : ℝ → ℝ := (Set.Icc (-(Rm m + 1)) (Rm m + 1)).indicator fun x ↦ max (-B) (min (g₀ x) B)
    have hg_m : Measurable g :=
      (measurable_const.max (hg₀_m.min measurable_const)).indicator measurableSet_Icc
    have hg_Icc : ∀ x, g x ∈ Set.Icc (-B) B := fun x ↦ by
      by_cases hx : x ∈ Set.Icc (-(Rm m + 1)) (Rm m + 1)
      · simp only [g, Set.indicator_of_mem hx, Set.mem_Icc]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
      · simp only [g, Set.indicator_of_notMem hx, Set.mem_Icc]; exact ⟨by linarith, hB⟩
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
        Classical.byContradiction fun hnx ↦
          Function.mem_support.mp hx (Set.indicator_of_notMem hnx _)
    have hg_loc : LocallyIntegrable g volume :=
      (memLp_top_of_bound hg_m.aestronglyMeasurable B (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hg_Icc x))).locallyIntegrable le_top
    let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
    let vk : ℕ → ℝ → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hvk_cd : ∀ k, ContDiff ℝ ∞ (vk k) := fun k ↦
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ (ρ k).contDiff_normed hg_loc
    have hvk_cs : ∀ k, HasCompactSupport (vk k) := fun k ↦
      HasCompactSupport.of_support_subset_isCompact
        ((ProperSpace.isCompact_closedBall (0 : ℝ) (ρ k).rOut).add hg_cs.isCompact)
        (subset_tsupport _ |>.trans (ContDiffBump.tsupport_normed_convolution_subset (ρ k)))
    have hvk_bdd : ∀ k x, |vk k x| ≤ B := fun k x ↦
      abs_le.mpr ((ρ k).normed_convolution_mem_Icc hg_loc hg_Icc x)
    have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (Filter.Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn
        zero_lt_one k).le) hg_loc
    let S := Set.Icc (-(Rm m)) (Rm m)
    have htend_k : Filter.Tendsto (fun k ↦ ∫ x in S, |vk k x - g x|) Filter.atTop (nhds 0) := by
      simpa only [sub_self, abs_zero, integral_zero] using
        tendsto_integral_of_dominated_convergence (F := fun k x ↦ |vk k x - g x|)
          (f := fun x ↦ |g x - g x|) (fun _ ↦ 2 * B)
          (fun k ↦ (continuous_abs.measurable.comp
            (((hvk_cd k).continuous.measurable).sub hg_m)).aestronglyMeasurable.restrict)
          (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact (abs_sub _ _).trans (by linarith [hvk_bdd k x, abs_le.mpr (hg_Icc x)]))
          ((ae_restrict_of_ae hae_conv).mono fun x hx ↦
            continuous_abs.continuousAt.tendsto.comp (hx.sub tendsto_const_nhds))
    obtain ⟨k, hk⟩ := ((htend_k.eventually (Iio_mem_nhds (hεm_pos m))).exists)
    have hvk1 : ContDiff ℝ 1 (vk k) := (hvk_cd k).of_le (by simp)
    obtain ⟨Mk, hMk⟩ := (hvk_cs k).deriv.exists_bound_of_continuous (hvk1.continuous_deriv le_rfl)
    have hvk_lip : LipschitzWith (Real.toNNReal Mk) (vk k) :=
      lipschitzWith_of_nnNorm_deriv_le (hvk1.differentiable one_ne_zero) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hMk x).trans (Real.le_coe_toNNReal Mk)
    have hgu_S : ∫ x in S, |vk k x - u₀ x| = ∫ x in S, |vk k x - g x| := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hg₀_ae, ae_restrict_of_ae (ae_abs_le_toReal_eLpNorm_1d hu₀),
        ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hxS
      have hxS1 : x ∈ Set.Icc (-(Rm m + 1)) (Rm m + 1) :=
        ⟨by linarith [hxS.1], by linarith [hxS.2]⟩
      have hgx : g x = u₀ x := by
        dsimp only [g]; rw [Set.indicator_of_mem hxS1, ← hx1,
          min_eq_left (abs_le.mp hx2).2, max_eq_right (abs_le.mp hx2).1]
      rw [hgx]
    exact ⟨vk k, Real.toNNReal Mk, hvk_lip, hvk_cs k, hvk_bdd k, (hgu_S.trans_lt hk).le⟩
  let u₀m : ℕ → ℝ → ℝ := fun m ↦ Classical.choose (happrox m)
  have hu₀m_spec : ∀ m, ∃ Lm : ℝ≥0, LipschitzWith Lm (u₀m m) ∧ HasCompactSupport (u₀m m) ∧
      (∀ x, |u₀m m x| ≤ B) ∧ ∫ x in Set.Icc (-(Rm m)) (Rm m), |u₀m m x - u₀ x| ≤ εm m :=
    fun m ↦ Classical.choose_spec (happrox m)
  have hu₀m_bdd : ∀ m x, |u₀m m x| ≤ B := fun m ↦ (hu₀m_spec m).choose_spec.2.2.1
  have hu₀m_cont : ∀ m, Continuous (u₀m m) := fun m ↦ (hu₀m_spec m).choose_spec.1.continuous
  have hu₀m_l1 : ∀ m, ∫ x in Set.Icc (-(Rm m)) (Rm m), |u₀m m x - u₀ x| ≤ εm m :=
    fun m ↦ (hu₀m_spec m).choose_spec.2.2.2
  have hu₀m_memLp : ∀ m, MemLp (u₀m m) ∞ volume := fun m ↦
    memLp_top_of_bound (hu₀m_cont m).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu₀m_bdd m x)
  have hu₀m_norm_le : ∀ m, (eLpNorm (u₀m m) ∞ volume).toReal ≤ B := fun m ↦ by
    have hle : eLpNorm (u₀m m) ∞ volume ≤ ENNReal.ofReal B := by
      rw [eLpNorm_exponent_top (hu₀m_cont m).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hu₀m_bdd m x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)
  have hex_m : ∀ m : ℕ, ∃ w : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f (u₀m m) w ∧
      Measurable (Function.uncurry w) ∧ (∀ t ≥ 0, ∀ x, |w t x| ≤ B) := fun m ↦ by
    obtain ⟨Lm, hlip, hcs, hbdd, _⟩ := hu₀m_spec m
    exact exists_locLip_of_lipschitz_compactSupport hf hB hlip hcs hbdd
  let wm : ℕ → ℝ → ℝ → ℝ := fun m ↦ Classical.choose (hex_m m)
  have hwm_sol : ∀ m, IsKruzkovEntropySolution1D f (u₀m m) (wm m) :=
    fun m ↦ (Classical.choose_spec (hex_m m)).1
  have hwm_meas : ∀ m, Measurable (Function.uncurry (wm m)) :=
    fun m ↦ (Classical.choose_spec (hex_m m)).2.1
  have hwm_bdd : ∀ m t x, 0 ≤ t → |wm m t x| ≤ B :=
    fun m t x ht ↦ (Classical.choose_spec (hex_m m)).2.2 t ht x
  have hwm_cauchy : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ), |wm (m + 1) t x - wm m t x| ≤
        1 * (2 : ℝ) ^ (-(m : ℤ)) := fun m t ht ↦ by
    have hBm : max (eLpNorm (u₀m (m + 1)) ∞ volume).toReal (eLpNorm (u₀m m) ∞ volume).toReal ≤ B :=
      max_le (hu₀m_norm_le (m + 1)) (hu₀m_norm_le m)
    have hf_lip_m : LipschitzOnWith L f
        (Set.Icc (-max (eLpNorm (u₀m (m + 1)) ∞ volume).toReal (eLpNorm (u₀m m) ∞ volume).toReal)
          (max (eLpNorm (u₀m (m + 1)) ∞ volume).toReal (eLpNorm (u₀m m) ∞ volume).toReal)) :=
      hf_lip.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc := kruzkov1D_cone_l1_contraction_locLip hf (hu₀m_memLp (m + 1)) (hu₀m_memLp m)
      (hwm_sol (m + 1)) (hwm_sol m) hf_lip_m ht.1 (by linarith : -(m + 1 : ℝ) ≤ (m + 1 : ℝ))
    have hRt : (m + 1 : ℝ) + (L : ℝ) * t ≤ Rm m := by
      dsimp only [Rm]
      have : (L : ℝ) * t ≤ (L : ℝ) * (m + 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (NNReal.coe_nonneg L)
      linarith
    have hRm_mono : Rm m ≤ Rm (m + 1) := by
      dsimp only [Rm]; push_cast
      linarith [mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) + 2 ≤ (m : ℝ) + 1 + 2)
        (NNReal.coe_nonneg L)]
    let Sm := Set.Icc (-(Rm m)) (Rm m)
    have hsub_cone : Set.Icc (-(m + 1 : ℝ) - (L : ℝ) * t) ((m + 1 : ℝ) + (L : ℝ) * t) ⊆ Sm :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hi_u0 : ∀ rad : ℝ, IntegrableOn u₀ (Set.Icc (-rad) rad) volume := fun _ ↦
      (hu₀.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc
    have hi_um : ∀ k rad, IntegrableOn (u₀m k) (Set.Icc (-rad) rad) volume := fun k _ ↦
      (hu₀m_cont k).continuousOn.integrableOn_compact isCompact_Icc
    have h1 : ∫ x in Set.Icc (-(m + 1 : ℝ) - (L : ℝ) * t) ((m + 1 : ℝ) + (L : ℝ) * t),
          |u₀m (m + 1) x - u₀m m x| ≤ ∫ x in Sm, |u₀m (m + 1) x - u₀m m x| :=
      setIntegral_mono_set ((hi_um (m + 1) (Rm m)).sub (hi_um m (Rm m))).abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall hsub_cone)
    have htri : ∫ x in Sm, |u₀m (m + 1) x - u₀m m x| ≤
        (∫ x in Sm, |u₀m (m + 1) x - u₀ x|) + ∫ x in Sm, |u₀m m x - u₀ x| := by
      have ha : IntegrableOn (fun x ↦ |u₀m (m + 1) x - u₀ x|) Sm volume :=
        ((hi_um (m + 1) (Rm m)).sub (hi_u0 (Rm m))).abs
      have hb : IntegrableOn (fun x ↦ |u₀m m x - u₀ x|) Sm volume :=
        ((hi_um m (Rm m)).sub (hi_u0 (Rm m))).abs
      have hab : IntegrableOn (fun x ↦ |u₀m (m + 1) x - u₀ x| + |u₀m m x - u₀ x|) Sm volume :=
        ha.add hb
      rw [← integral_add ha hb]
      refine setIntegral_mono ((hi_um (m + 1) (Rm m)).sub (hi_um m (Rm m))).abs hab fun x ↦ ?_
      have h := abs_sub_le (u₀m (m + 1) x) (u₀ x) (u₀m m x)
      rwa [abs_sub_comm (u₀ x) (u₀m m x)] at h
    have hp1 : ∫ x in Sm, |u₀m (m + 1) x - u₀ x| ≤ εm (m + 1) :=
      (setIntegral_mono_set ((hi_um (m + 1) (Rm (m + 1))).sub (hi_u0 (Rm (m + 1)))).abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        ).trans (hu₀m_l1 (m + 1))
    have hsum_ε : εm (m + 1) + εm m ≤ 1 * (2 : ℝ) ^ (-(m : ℤ)) := by
      have he1 : εm (m + 1) = (1 / 16 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        dsimp only [εm]
        rw [show (-((m + 1 + 3 : ℕ) : ℤ)) = -(4 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (two_ne_zero (α := ℝ))]; norm_num
      have he2 : εm m = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        dsimp only [εm]
        rw [show (-((m + 3 : ℕ) : ℤ)) = -(3 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (two_ne_zero (α := ℝ))]; norm_num
      linarith [zpow_pos (zero_lt_two (α := ℝ)) (-(m : ℤ))]
    linarith [hu₀m_l1 m]
  have hu₀_err : ∀ K : ℕ, Filter.Tendsto
      (fun m ↦ ∫ x in Set.Icc (-(K + 1 : ℝ)) (K + 1 : ℝ), |u₀m m x - u₀ x|)
      Filter.atTop (nhds 0) := fun K ↦ by
    have hε_lim : Filter.Tendsto εm Filter.atTop (nhds 0) := by
      rw [show εm = fun m : ℕ ↦ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) from funext fun m ↦ by
        dsimp only [εm]
        rw [show (-((m + 3 : ℕ) : ℤ)) = -(3 : ℤ) + -(m : ℤ) by omega,
          zpow_add₀ (two_ne_zero (α := ℝ))]; norm_num]
      simpa only [mul_zero] using tendsto_two_zpow_neg.const_mul (1 / 8 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩) hε_lim
    have hKR : (K + 1 : ℝ) ≤ Rm m := by
      dsimp only [Rm]
      have h1 : (K : ℝ) ≤ m := Nat.cast_le.mpr hm
      have h2 : 0 ≤ (L : ℝ) * (m + 2 : ℝ) := by positivity
      linarith
    have hi_big : IntegrableOn (fun x ↦ |u₀m m x - u₀ x|) (Set.Icc (-(Rm m)) (Rm m)) volume :=
      (((hu₀m_cont m).continuousOn.integrableOn_compact isCompact_Icc).sub
        ((hu₀.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc)).abs
    exact (setIntegral_mono_set hi_big (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      ).trans (hu₀m_l1 m)
  obtain ⟨u, hu, _, _⟩ := limit_isKruzkovEntropySolution1D_of_cauchy hf hu₀ hB zero_le_one
    (fun _ ↦ hf.continuous) (fun _ ↦ hf_lip) (fun _ _ _ ↦ by simp) (fun _ ↦ le_rfl)
    tendsto_const_nhds hwm_sol hwm_meas hwm_bdd hwm_cauchy hu₀_err
  exact ⟨u, hu⟩

end GlobalExistenceLocLip

end MeasureTheory
