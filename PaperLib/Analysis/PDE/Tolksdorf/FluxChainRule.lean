/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# $W^{1,2}$ Chain Rule for Globally Lipschitz $C^1$ Vector Maps

## Main results

* `PaperLib.NonlinearPotentialPDE.flux_chain_rule_w12`: $W^{1,2}(U)$ chain rule for globally
  Lipschitz $C^1$ maps $F : \mathbb{R}^N \to \mathbb{R}^N$.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Section 4.2.
* P. Tolksdorf, J. Differential Equations 51 (1984), no. 1, 126--150.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Topology

namespace PaperLib.NonlinearPotentialPDE

section FluxChainRule

private lemma norm_euclideanSingle_one {N : ℕ} (k : Fin N) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]

private lemma memLp_finset_sum_real {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E} [NormedAddCommGroup E]
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦ by
    induction t using Finset.induction with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht; simp_rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (hint s hfs), ih hfs]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tsupport_convolution_indicator_subset {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N))) {δ : ℝ} (hρ : ρ.rOut < δ) :
    tsupport (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator g) ⊆
      cthickening δ K := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_cthickening
  rw [mem_cthickening_iff]; by_contra hnot
  have hgt : ENNReal.ofReal δ < infEDist x K := lt_of_not_ge hnot
  rw [Function.mem_support, convolution_def] at hx; apply hx
  refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  change (ContinuousLinearMap.lsmul ℝ ℝ (ρ.normed volume t)) (K.indicator g (x - t)) = 0
  dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases ht : x - t ∈ K
  · have h2 : ENNReal.ofReal δ < ENNReal.ofReal (dist x (x - t)) := by
      simpa [edist_dist] using hgt.trans_le (infEDist_le_edist_of_mem ht)
    have h3 : δ < dist x (x - t) := by
      by_contra hle; push Not at hle; exact h2.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hdist : δ < dist t 0 := by simpa [dist_eq_norm, norm_sub_rev] using h3
    have hnotin : t ∉ tsupport (ρ.normed volume) := by
      rw [ρ.tsupport_normed_eq, mem_closedBall]; linarith
    rw [image_eq_zero_of_notMem_tsupport hnotin, zero_mul]
  · rw [indicator_of_notMem ht, mul_zero]

private lemma testFun_diffQuot_bound_and_tendsto {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (φ : 𝓓(U, ℝ))
    (e : EuclideanSpace ℝ (Fin N)) (he : ‖e‖ = 1) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧
      (∀ (x : EuclideanSpace ℝ (Fin N)) {h : ℝ}, h ≠ 0 → |(φ x - φ (x - h • e)) / h| ≤ M_φ) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), Tendsto (fun h : ℝ ↦ (φ x - φ (x - h • e)) / h)
        (𝓝[≠] 0) (𝓝 (lineDeriv ℝ (⇑φ) x e))) := by
  obtain ⟨M₀, hM₀⟩ :=
    ((φ.contDiff.continuous_fderiv (by simp)).norm).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ).norm
  refine ⟨max M₀ 0, le_max_right _ _, fun x h hh ↦ ?_, fun x ↦ ?_⟩
  · have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (φ.contDiff.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ (by simpa using hM₀ z : ‖fderiv ℝ (⇑φ) z‖ ≤ M₀).trans (le_max_left M₀ 0))
      (mem_univ (x - h • e)) (mem_univ x)
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, he, mul_one, Real.norm_eq_abs] at hmvt
    rwa [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
  · have hline := (((φ.contDiff.differentiable (by simp)) x).hasFDerivAt).hasLineDerivAt e
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x + t • e) - φ x)) (𝓝[≠] 0)
        (𝓝 (lineDeriv ℝ (⇑φ) x e)) := by
      rw [hline.lineDeriv]; simpa [smul_eq_mul, slope_def_module] using hline.tendsto_slope_zero
    have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with h hh; simpa using hh)
    refine (htend.comp hneg).congr' ?_; filter_upwards [self_mem_nhdsWithin] with h _
    dsimp only [Function.comp_def]; rw [neg_smul, ← sub_eq_add_neg, div_eq_inv_mul]; ring

private lemma tendsto_integral_testFun_diffQuot {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemLp u 2 (volume.restrict (U : Set _)))
    (φ : 𝓓(U, ℝ)) {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_sub : cthickening ρ (tsupport (⇑φ)) ⊆ (U : Set _))
    {h₀ : ℕ → ℝ} (hh_pos : ∀ m, 0 < h₀ m) (hh_lt : ∀ m, h₀ m ≤ ρ / 2)
    (hh_lim : Tendsto h₀ atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, u x * ((φ x - φ (x - h₀ m • e)) / h₀ m)) atTop
      (𝓝 (∫ x, lineDeriv ℝ (⇑φ) x e * u x)) := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 hU
  obtain ⟨M_φ, _, hbd, htend⟩ := testFun_diffQuot_bound_and_tendsto φ e he
  let K := tsupport (⇑φ)
  have hsupp : ∀ m x, x ∉ (U : Set _) → u x * ((φ x - φ (x - h₀ m • e)) / h₀ m) = 0 :=
    fun m x hxU ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hρ_sub (self_subset_cthickening _ h)),
        image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hρ_sub (mem_cthickening_of_dist_le x _ ρ K h
          (by rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos m),
            he, mul_one]; linarith [hh_lt m]))), sub_self, zero_div, mul_zero]
  have hsupp_lim : ∀ x, x ∉ (U : Set _) → lineDeriv ℝ (⇑φ) x e * u x = 0 := fun x hxU ↦ by
    have h0 : fderiv ℝ (⇑φ) x = 0 := image_eq_zero_of_notMem_tsupport
      fun h ↦ hxU (hρ_sub (self_subset_cthickening _ (tsupport_fderiv_subset ℝ h)))
    rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, h0, zero_apply, zero_mul]
  have hrew : ∀ m, ∫ x, u x * ((φ x - φ (x - h₀ m • e)) / h₀ m) =
      ∫ x in (U : Set _), u x * ((φ x - φ (x - h₀ m • e)) / h₀ m) :=
    fun m ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp m)).symm
  simp_rw [hrew]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_lim,
    show ∫ x in (U : Set _), lineDeriv ℝ (⇑φ) x e * u x =
      ∫ x in (U : Set _), u x * lineDeriv ℝ (⇑φ) x e from
      integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)]
  have hφ_cont : Continuous (⇑φ) := φ.contDiff.continuous
  refine tendsto_integral_of_dominated_convergence (fun x ↦ M_φ * ‖u x‖)
    (fun m ↦ hu.aestronglyMeasurable.mul (((hφ_cont.sub (hφ_cont.comp (continuous_id.sub
      continuous_const))).div_const _).aestronglyMeasurable))
    ((hu.integrable one_le_two).norm.const_mul M_φ) (fun m ↦ .of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd x (hh_pos m).ne') (abs_nonneg _))
    (.of_forall fun x ↦ tendsto_const_nhds.mul ((htend x).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h₀ hh_lim
        (Eventually.of_forall fun m ↦ (hh_pos m).ne'))))

private lemma integral_diffQuot_translation {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemLp u 2 (volume.restrict (U : Set _)))
    (φ : 𝓓(U, ℝ)) {e : EuclideanSpace ℝ (Fin N)} (he : ‖e‖ = 1)
    {ρ : ℝ} (hρ_sub : cthickening ρ (tsupport (⇑φ)) ⊆ (U : Set _))
    {h : ℝ} (hh_pos : 0 < h) (hh_lt : h ≤ ρ / 2) :
    ∫ x, u x * ((φ x - φ (x - h • e)) / h) =
      -∫ x in tsupport (⇑φ), (h⁻¹ * (u (x + h • e) - u x)) * φ x := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 hU
  let K := tsupport (⇑φ); have hK : IsCompact K := φ.hasCompactSupport
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hKu_U : MapsTo (· + h • e) K (U : Set _) := fun x hx ↦ hρ_sub
    (mem_cthickening_of_dist_le (x + h • e) x ρ K hx (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos, he,
        mul_one]; linarith))
  obtain ⟨C₀, hC₀⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let Cφ : ℝ := max C₀ 0
  have hCφ : ∀ x, |φ x| ≤ Cφ := fun x ↦ (by simpa using hC₀ x : |φ x| ≤ C₀).trans (le_max_left _ _)
  have int_mul_φ : ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ}, MemLp v 2 (volume.restrict K) →
      Integrable (fun x ↦ v x * φ x) volume := fun {v} hv ↦ by
    rw [show (fun x ↦ v x * φ x) = K.indicator (fun x ↦ v x * φ x) from funext fun x ↦ by
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]]
    exact (integrable_indicator_iff hK.measurableSet).mpr
      (((hv.integrable one_le_two).bdd_mul φ.contDiff.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hCφ x)).congr
        (.of_forall fun _ ↦ mul_comm _ _))
  have hint1 := int_mul_φ (hu.mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
  have hint2_shift := int_mul_φ (hu.comp_add_right_restrict_of_mapsTo hKu_U)
  have hint2 : Integrable (fun x ↦ u x * φ (x - h • e)) volume := by
    rw [← (measurePreserving_add_right volume (h • e)).integrable_comp_emb
      (Homeomorph.addRight (h • e)).measurableEmbedding (g := fun x ↦ u x * φ (x - h • e))]
    simpa [Function.comp_def, add_sub_cancel_right] using hint2_shift
  have hshift : ∫ x, u x * φ (x - h • e) = ∫ x, u (x + h • e) * φ x := by
    rw [← (measurePreserving_add_right volume (h • e)).integral_comp
      (Homeomorph.addRight (h • e)).measurableEmbedding (fun x ↦ u x * φ (x - h • e))]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [add_sub_cancel_right])
  rw [show (fun x ↦ u x * ((φ x - φ (x - h • e)) / h)) =
      fun x ↦ h⁻¹ * (u x * φ x - u x * φ (x - h • e)) from funext fun _ ↦ by ring,
    integral_const_mul, integral_sub hint1 hint2, hshift,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]),
    show (fun x ↦ (h⁻¹ * (u (x + h • e) - u x)) * φ x) =
      fun x ↦ h⁻¹ * (u (x + h • e) * φ x - u x * φ x) from funext fun _ ↦ by ring,
    integral_const_mul, integral_sub hint2_shift hint1]
  ring

private lemma tendsto_integral_paired_diffQuot {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    (d : W1p volume U 2) (k : Fin N) (φ : 𝓓(U, ℝ))
    {A₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hA₀_meas : AEStronglyMeasurable A₀ (volume.restrict (U : Set _)))
    {M_A : ℝ} (hM_A : 0 ≤ M_A) (hA₀_bd : ∀ x, |A₀ x| ≤ M_A)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_sub : cthickening ρ (tsupport (⇑φ)) ⊆ (U : Set _))
    {h₀ : ℕ → ℝ} (hh_pos : ∀ m, 0 < h₀ m) (hh_lt : ∀ m, h₀ m ≤ ρ / 4)
    (hh_lim : Tendsto h₀ atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x in tsupport (⇑φ),
        (A₀ x * φ x) * ((h₀ m)⁻¹ * (W1p.value d (x + h₀ m • EuclideanSpace.single k 1) -
          W1p.value d x))) atTop
      (𝓝 (∫ x in tsupport (⇑φ), (A₀ x * φ x) * W1p.gradient d x k)) := by
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := norm_euclideanSingle_one k
  let K : Set (EuclideanSpace ℝ (Fin N)) := tsupport (⇑φ)
  have hK : IsCompact K := φ.hasCompactSupport
  let K₁ : Set (EuclideanSpace ℝ (Fin N)) := cthickening (ρ / 2) K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hK_K₁ : K ⊆ K₁ := self_subset_cthickening _
  have hK₁_U : K₁ ⊆ (U : Set _) := (cthickening_mono (by linarith) K).trans hρ_sub
  let Q : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    (h₀ m)⁻¹ * (W1p.value d (x + h₀ m • e) - W1p.value d x)
  let q₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ W1p.gradient d x k
  have hseg : ∀ m, ∀ x ∈ K₁, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h₀ m • e ∈ (U : Set _) :=
    fun m x hx s hs ↦ hρ_sub (mem_cthickening_iff.mpr <| by
      calc infEDist (x + s • h₀ m • e) K
          ≤ edist (x + s • h₀ m • e) x + infEDist x K := infEDist_le_edist_add_infEDist
        _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := add_le_add (by
            rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_pos (hh_pos m), he,
              mul_one]
            exact ENNReal.ofReal_le_ofReal
              ((mul_le_of_le_one_left (hh_pos m).le hs.2).trans (by linarith [hh_lt m])))
            (mem_cthickening_iff.mp hx)
        _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])
  have hQ_bound : ∀ m, eLpNorm (Q m) 2 (volume.restrict K₁) ≤
      eLpNorm (W1p.gradient d : _ → _) 2 (volume.restrict (U : Set _)) := fun m ↦
    (W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by simp) d e (h₀ m) hK₁ subset_rfl
      (hseg m)).trans (eLpNorm_mono_ae (aestronglyMeasurable_const.inner
        (Lp.aestronglyMeasurable (W1p.gradient d))) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul])))
  have hQ_mem : ∀ m, MemLp (Q m) 2 (volume.restrict K₁) := fun m ↦
    (((Lp.memLp (W1p.value d)).comp_add_right_restrict_of_mapsTo (fun x hx ↦ by
      simpa using hseg m x hx 1 ⟨zero_le_one, le_rfl⟩)).sub ((Lp.memLp (W1p.value d)).mono_measure
        (Measure.restrict_mono hK₁_U le_rfl))).const_smul (h₀ m)⁻¹
  have hq₀_mem : MemLp q₀ 2 (volume.restrict K₁) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).comp_memLp'
      (Lp.memLp (W1p.gradient d))).mono_measure (Measure.restrict_mono hK₁_U le_rfl)
  let B : EuclideanSpace ℝ (Fin N) → ℝ := K.indicator (fun x ↦ A₀ x * φ x)
  obtain ⟨C₀, hC₀⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let Cφ : ℝ := max C₀ 0
  have hCφ : ∀ x, |φ x| ≤ Cφ := fun x ↦ (by simpa using hC₀ x : |φ x| ≤ C₀).trans (le_max_left _ _)
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K₁) := isFiniteMeasure_restrict.2 hK₁.measure_lt_top.ne
  have hB_mem : MemLp B 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr ((memLp_const
      (M_A * Cφ)).mono ((hA₀_meas.mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl)).mul
        φ.contDiff.continuous.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        Real.norm_of_nonneg (mul_nonneg hM_A (le_trans (abs_nonneg _) (hCφ 0)))]
      exact mul_le_mul (hA₀_bd x) (hCφ x) (abs_nonneg _) hM_A))
  let ρ_bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun n ↦
    { rIn := ρ / (8 * (n + 2 : ℝ)), rOut := ρ / (4 * (n + 2 : ℝ))
      rIn_pos := by positivity, rIn_lt_rOut :=
        div_lt_div_of_pos_left hρ_pos (by positivity) (by linarith) }
  have hρ_tend : Tendsto (fun n ↦ (ρ_bump n).rOut) atTop (𝓝 0) := by
    simpa [ρ_bump, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop)).const_mul (ρ / 4)
  have hρ_lt : ∀ n : ℕ, (ρ_bump n).rOut < ρ / 2 := fun n ↦ by
    dsimp only [ρ_bump]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let L_S := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let ψ_fun : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ↦ (ρ_bump n).normed volume ⋆[L_S, volume] B
  have hψ_cd : ∀ n, ContDiff ℝ ∞ (ψ_fun n) := fun n ↦
    (ρ_bump n).hasCompactSupport_normed.contDiff_convolution_left L_S
      (contDiff_infty.2 fun m ↦ (ρ_bump n).contDiff_normed (n := m))
      (hB_mem.locallyIntegrable one_le_two)
  have hψ_ts_K₁ : ∀ n, tsupport (ψ_fun n) ⊆ K₁ := fun n ↦
    tsupport_convolution_indicator_subset (ρ_bump n) (hρ_lt n)
  have hψ_cpt : ∀ n, HasCompactSupport (ψ_fun n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact hK₁ (subset_closure.trans (hψ_ts_K₁ n))
  let ψ : ℕ → 𝓓(U, ℝ) := fun n ↦ ⟨ψ_fun n, hψ_cd n, hψ_cpt n, (hψ_ts_K₁ n).trans hK₁_U⟩
  have hψ_mem : ∀ n, MemLp (ψ_fun n) 2 (volume.restrict K₁) := fun n ↦ by
    obtain ⟨M, hM⟩ := (hψ_cd n).continuous.bounded_above_of_compact_support (hψ_cpt n)
    refine (memLp_const (max M 0)).mono (hψ_cd n).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right _ _)]
    exact (by simpa using hM x : |ψ_fun n x| ≤ M).trans (le_max_left _ _)
  have hψ_lim : Tendsto (fun n ↦ eLpNorm (ψ_fun n - B) 2 (volume.restrict K₁)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by norm_num) hρ_tend hB_mem)
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  have hψ_pair : ∀ n, Tendsto (fun m ↦ ∫ x in K₁, ψ_fun n x * Q m x) atTop
      (𝓝 (∫ x in K₁, ψ_fun n x * q₀ x)) := fun n ↦ by
    have hthick : cthickening (ρ / 2) (tsupport (⇑(ψ n))) ⊆ (U : Set _) := fun x hx ↦ by
      refine hρ_sub (mem_cthickening_iff.mpr ?_)
      rcases K.eq_empty_or_nonempty with hKe | _
      · have hK₁_empty : K₁ = ∅ := by dsimp only [K₁]; rw [hKe, cthickening_empty]
        have hte : tsupport (⇑(ψ n)) = ∅ := subset_empty_iff.mp ((hψ_ts_K₁ n).trans_eq hK₁_empty)
        rw [hte, cthickening_empty] at hx; exact False.elim hx
      · have hx1 : infEDist x (tsupport (⇑(ψ n))) ≤ ENNReal.ofReal (ρ / 2) :=
          mem_cthickening_iff.mp hx
        obtain ⟨y, hy, hy_min⟩ := (hψ_cpt n).exists_isMinOn (by
          by_contra hne
          have hne' : tsupport (⇑(ψ n)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          rw [hne', infEDist_empty] at hx1; exact absurd hx1 (not_le.mpr ENNReal.ofReal_lt_top))
          (continuous_const.edist continuous_id).continuousOn
        calc infEDist x K ≤ edist x y + infEDist y K := infEDist_le_edist_add_infEDist
          _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) :=
              add_le_add ((le_infEDist.mpr fun _ hz ↦ hy_min hz).trans hx1)
                (mem_cthickening_iff.mp (hψ_ts_K₁ n hy))
          _ = ENNReal.ofReal ρ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have htr : ∀ m, ∫ x, W1p.value d x * ((ψ n x - ψ n (x - h₀ m • e)) / h₀ m) =
        -∫ x in K₁, ψ_fun n x * Q m x := fun m ↦ by
      rw [integral_diffQuot_translation hU (Lp.memLp (W1p.value d)) (ψ n) he hthick (hh_pos m)
        ((hh_lt m).trans_eq (by ring))]
      congr 1; rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
          rw [show ψ_fun n x = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_ts_K₁ n h),
            zero_mul])]
      exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    have hweak : ∫ x, lineDeriv ℝ (⇑(ψ n)) x e * W1p.value d x = -∫ x in K₁, ψ_fun n x * q₀ x := by
      have hwl := ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn
        e).integral_lineDeriv_smul_eq_neg_integral_smul (ψ n)
      simp only [smul_eq_mul] at hwl; rw [hwl]; congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₁) (fun x hx ↦ by
        rw [show (ψ n) x = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_ts_K₁ n h),
          zero_mul])]
      refine setIntegral_congr_fun hK₁.measurableSet fun x _ ↦ ?_
      dsimp only [q₀]; rw [innerSL_apply_apply, show ⟪W1p.gradient d x, e⟫_ℝ =
        W1p.gradient d x k from
        by rw [real_inner_comm]; simp [e, EuclideanSpace.inner_single_left]]; rfl
    have hpos_lim := (tendsto_integral_testFun_diffQuot hU (Lp.memLp (W1p.value d)) (ψ n) he
      (half_pos hρ_pos) hthick hh_pos (fun m ↦ (hh_lt m).trans (by linarith)) hh_lim).neg
    rw [hweak, neg_neg] at hpos_lim; exact hpos_lim.congr fun m ↦ by rw [htr m, neg_neg]
  have hB_mem_K₁ : MemLp B 2 (volume.restrict K₁) := hB_mem.mono_measure Measure.restrict_le_self
  have hcs_K₁ : ∀ {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemLp f 2 (volume.restrict K₁))
      (hg : MemLp g 2 (volume.restrict K₁)), |∫ x in K₁, f x * g x| ≤
      (eLpNorm f 2 (volume.restrict K₁)).toReal * (eLpNorm g 2 (volume.restrict K₁)).toReal := by
    intro f g hf hg
    have heq : ∫ x in K₁, f x * g x = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hf.coeFn_toLp.and hg.coeFn_toLp |>.mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2, mul_comm]; rfl)
    rw [heq, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]; exact abs_real_inner_le_norm _ _
  have hrew : ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ),
      ∫ x in K, (A₀ x * φ x) * g x = ∫ x in K₁, B x * g x := fun g ↦ by
    calc ∫ x in K, (A₀ x * φ x) * g x
        = ∫ x in K, B x * g x := setIntegral_congr_fun hK.measurableSet fun x hx ↦ by
            dsimp only [B]; rw [indicator_of_mem hx]
      _ = ∫ x, B x * g x := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            dsimp only [B]; rw [indicator_of_notMem hx, zero_mul]
      _ = ∫ x in K₁, B x * g x := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            dsimp only [B]; rw [indicator_of_notMem (fun h ↦ hx (hK_K₁ h)), zero_mul]).symm
  change Tendsto (fun m ↦ ∫ x in K, (A₀ x * φ x) * Q m x) atTop (𝓝 (∫ x in K, (A₀ x * φ x) * q₀ x))
  simp_rw [hrew]; rw [Metric.tendsto_atTop]; intro ε hε
  set G_bd : ℝ := (eLpNorm (W1p.gradient d : _ → _) 2 (volume.restrict (U : Set _))).toReal +
    (eLpNorm q₀ 2 (volume.restrict K₁)).toReal + 1
  have hG_pos : 0 < G_bd := by positivity
  have hψ_toReal : Tendsto (fun n ↦ (eLpNorm (ψ_fun n - B) 2 (volume.restrict K₁)).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hψ_lim
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hψ_toReal) (ε / (3 * G_bd)) (by positivity)
  have hψ_diff_bd : (eLpNorm (ψ_fun n - B) 2 (volume.restrict K₁)).toReal < ε / (3 * G_bd) := by
    have h := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (hψ_pair n)) (ε / 3) (by positivity)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hdiff_mul : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ}, MemLp g 2 (volume.restrict K₁) →
      (eLpNorm g 2 (volume.restrict K₁)).toReal ≤ G_bd →
      |∫ x in K₁, (ψ_fun n x - B x) * g x| < ε / 3 := fun {g} hg hgb ↦ by
    calc |∫ x in K₁, (ψ_fun n x - B x) * g x|
        ≤ (eLpNorm (ψ_fun n - B) 2 (volume.restrict K₁)).toReal *
            (eLpNorm g 2 (volume.restrict K₁)).toReal := hcs_K₁ ((hψ_mem n).sub hB_mem_K₁) hg
      _ ≤ (eLpNorm (ψ_fun n - B) 2 (volume.restrict K₁)).toReal * G_bd :=
          mul_le_mul_of_nonneg_left hgb ENNReal.toReal_nonneg
      _ < (ε / (3 * G_bd)) * G_bd := mul_lt_mul_of_pos_right hψ_diff_bd hG_pos
      _ = ε / 3 := by field_simp [hG_pos.ne']
  have h1 : |∫ x in K₁, (B x - ψ_fun n x) * Q m x| < ε / 3 := by
    rw [show (∫ x in K₁, (B x - ψ_fun n x) * Q m x) = -∫ x in K₁, (ψ_fun n x - B x) * Q m x by
        rw [← integral_neg]; exact setIntegral_congr_fun hK₁.measurableSet fun x _ ↦ by ring,
      abs_neg]
    exact hdiff_mul (hQ_mem m) (by
      linarith [ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (hQ_bound m),
        ENNReal.toReal_nonneg (a := eLpNorm q₀ 2 (volume.restrict K₁))])
  have h2 : |(∫ x in K₁, ψ_fun n x * Q m x) - (∫ x in K₁, ψ_fun n x * q₀ x)| < ε / 3 := by
    simpa [Real.dist_eq] using hM₀ m hm
  have h3 : |∫ x in K₁, (ψ_fun n x - B x) * q₀ x| < ε / 3 := hdiff_mul hq₀_mem (by
    linarith [ENNReal.toReal_nonneg
      (a := eLpNorm (W1p.gradient d : _ → _) 2 (volume.restrict (U : Set _)))])
  have ha : ∫ x in K₁, (B x - ψ_fun n x) * Q m x =
      (∫ x in K₁, B x * Q m x) - (∫ x in K₁, ψ_fun n x * Q m x) := by
    have h1' : Integrable (fun x ↦ B x * Q m x) (volume.restrict K₁) :=
      hB_mem_K₁.integrable_mul (hQ_mem m)
    have h2' : Integrable (fun x ↦ ψ_fun n x * Q m x) (volume.restrict K₁) :=
      (hψ_mem n).integrable_mul (hQ_mem m)
    rw [← integral_sub h1' h2']; exact setIntegral_congr_fun hK₁.measurableSet fun x _ ↦ by ring
  have hb : ∫ x in K₁, (ψ_fun n x - B x) * q₀ x =
      (∫ x in K₁, ψ_fun n x * q₀ x) - (∫ x in K₁, B x * q₀ x) := by
    have h1' : Integrable (fun x ↦ ψ_fun n x * q₀ x) (volume.restrict K₁) :=
      (hψ_mem n).integrable_mul hq₀_mem
    have h2' : Integrable (fun x ↦ B x * q₀ x) (volume.restrict K₁) :=
      hB_mem_K₁.integrable_mul hq₀_mem
    rw [← integral_sub h1' h2']; exact setIntegral_congr_fun hK₁.measurableSet fun x _ ↦ by ring
  rw [Real.dist_eq, show (∫ x in K₁, B x * Q m x) - (∫ x in K₁, B x * q₀ x) =
      ((∫ x in K₁, (B x - ψ_fun n x) * Q m x) + ((∫ x in K₁, ψ_fun n x * Q m x) -
        (∫ x in K₁, ψ_fun n x * q₀ x))) + (∫ x in K₁, (ψ_fun n x - B x) * q₀ x) by
      rw [ha, hb]; ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add ((abs_add_le _ _).trans_lt
    (add_lt_add h1 h2)) h3).trans_eq (by ring))

private lemma comp_flux_memLp_data {N : ℕ} {U : Opens (EuclideanSpace ℝ (Fin N))}
    (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    (d : Fin N → W1p volume U 2) {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hDF : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ F ξ‖ ≤ L) :
    let dx : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ WithLp.toLp 2 fun m ↦ W1p.value (d m) x
    MemLp dx 2 (volume.restrict (U : Set _)) ∧
    (∀ i, MemLp (fun x ↦ F (dx x) i) 2 (volume.restrict (U : Set _))) ∧
    (∀ i j, AEStronglyMeasurable (fun x ↦ fderiv ℝ F (dx x) (EuclideanSpace.single j 1) i)
      (volume.restrict (U : Set _))) ∧
    (∀ i j x, |fderiv ℝ F (dx x) (EuclideanSpace.single j 1) i| ≤ L) ∧
    (∀ i k, MemLp (fun x ↦ ∑ j : Fin N,
      fderiv ℝ F (dx x) (EuclideanSpace.single j 1) i * W1p.gradient (d j) x k)
      2 (volume.restrict (U : Set _))) := by
  intro dx
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 hU
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun j ↦ EuclideanSpace.single j 1
  have hdx_mem : MemLp dx 2 (volume.restrict (U : Set _)) := by
    rw [show dx = fun x ↦ ∑ j : Fin N, W1p.value (d j) x • e j from funext fun x ↦ by
      ext m; simp [dx, e, Pi.single_apply]]
    exact memLp_finset_sum_real Finset.univ fun j _ ↦
      ((ContinuousLinearMap.toSpanSingleton ℝ (e j)).comp_memLp' (Lp.memLp (W1p.value (d j))))
  have hF_lip : ∀ x y : EuclideanSpace ℝ (Fin N), ‖F x - F y‖ ≤ L * ‖x - y‖ := fun x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF.differentiable one_ne_zero z)) (fun z _ ↦ hDF z) (mem_univ y) (mem_univ x)
  have hF_val_mem : ∀ i, MemLp (fun x ↦ F (dx x) i) 2 (volume.restrict (U : Set _)) := fun i ↦
    ((memLp_const ‖F 0‖).add (hdx_mem.norm.const_mul L)).mono
      (((EuclideanSpace.proj i).continuous.comp hF.continuous).comp_aestronglyMeasurable
        hdx_mem.aestronglyMeasurable) (.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
          (mul_nonneg hL (norm_nonneg _)))]
        have h1 : |F (dx x) i| ≤ ‖F (dx x)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
        have h2 : ‖F (dx x)‖ ≤ ‖F 0‖ + L * ‖dx x‖ := by
          have := hF_lip (dx x) 0; rw [sub_zero] at this
          linarith [show ‖F (dx x)‖ ≤ ‖F (dx x) - F 0‖ + ‖F 0‖ by
            simpa [sub_add_cancel] using norm_add_le (F (dx x) - F 0) (F 0)]
        exact h1.trans h2)
  have hDF_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ fderiv ℝ F (dx x) (e j) i)
      (volume.restrict (U : Set _)) := fun i j ↦ ((EuclideanSpace.proj i).continuous.comp
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)).comp_aestronglyMeasurable
    hdx_mem.aestronglyMeasurable
  have hDF_bd : ∀ i j x, |fderiv ℝ F (dx x) (e j) i| ≤ L := fun i j x ↦
    (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i :
      |fderiv ℝ F (dx x) (e j) i| ≤ ‖fderiv ℝ F (dx x) (e j)‖).trans
      (((fderiv ℝ F (dx x)).le_opNorm (e j)).trans (by
        rw [norm_euclideanSingle_one j, mul_one]; exact hDF _))
  have hg_mem : ∀ i k, MemLp (fun x ↦ ∑ j : Fin N,
      fderiv ℝ F (dx x) (e j) i * W1p.gradient (d j) x k) 2 (volume.restrict (U : Set _)) :=
    fun i k ↦ memLp_finset_sum_real Finset.univ fun j _ ↦ by
      have hdj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).comp_memLp'
        (Lp.memLp (W1p.gradient (d j)))
      refine (hdj.const_mul L).mono ((hDF_meas i j).mul hdj.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
      exact mul_le_mul_of_nonneg_right (hDF_bd i j x) (abs_nonneg _)
  exact ⟨hdx_mem, hF_val_mem, hDF_meas, hDF_bd, hg_mem⟩

private lemma hasWeakLineDerivOn_comp_flux {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    (d : Fin N → W1p volume U 2) {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hDF : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ F ξ‖ ≤ L)
    (i k : Fin N) :
    let dx : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ WithLp.toLp 2 fun m ↦ W1p.value (d m) x
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      ∑ j : Fin N, fderiv ℝ F (dx x) (EuclideanSpace.single j 1) i * W1p.gradient (d j) x k
    HasWeakLineDerivOn volume U (fun x ↦ F (dx x) i) g (EuclideanSpace.single k 1) := by
  intro dx g
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 hU
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun j ↦ EuclideanSpace.single j 1
  have he : ∀ j, ‖e j‖ = 1 := norm_euclideanSingle_one
  obtain ⟨hdx_mem, hF_val_mem_all, hDF_meas_all, hDF_bd_all, hg_mem_all⟩ :=
    comp_flux_memLp_data hU d hF hL hDF
  have hF_val_mem := hF_val_mem_all i; have hDF_meas := hDF_meas_all i
  have hDF_bd := hDF_bd_all i; have hg_mem := hg_mem_all i k
  rw [TauCeti.hasWeakLineDerivOn_iff
    (IntegrableOn.locallyIntegrableOn (hF_val_mem.integrable one_le_two))
    (IntegrableOn.locallyIntegrableOn (hg_mem.integrable one_le_two))]
  intro φ_fn hφ_cd hφ_cpt hφ_ts
  let φ : 𝓓(U, ℝ) := ⟨φ_fn, hφ_cd, hφ_cpt, hφ_ts⟩
  change ∫ x, lineDeriv ℝ (⇑φ) x (e k) • F (dx x) i = -∫ x, φ x • g x
  simp only [smul_eq_mul]
  let K : Set (EuclideanSpace ℝ (Fin N)) := tsupport (⇑φ)
  have hK : IsCompact K := φ.hasCompactSupport
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hK.exists_cthickening_subset_open U.isOpen φ.tsupport_subset
  let h₀ : ℕ → ℝ := fun m ↦ (ρ / 4) / ((m : ℝ) + 1)
  have hh_pos : ∀ m, 0 < h₀ m := fun m ↦ by positivity
  have hh_lt : ∀ m, h₀ m ≤ ρ / 4 := fun m ↦ div_le_self (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hh_lim : Tendsto h₀ atTop (𝓝 0) := by
    simpa [h₀, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul (ρ / 4)
  let dx_ext : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := (U : Set _).indicator dx
  have hdx_ext_mem : MemLp dx_ext 2 volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr hdx_mem
  obtain ⟨ns, hns_mono, hdx_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simp)
    ((hdx_ext_mem.tendsto_eLpNorm_comp_add_sub one_le_two (by simp)).comp
      (by simpa using hh_lim.smul_const (e k)))).exists_seq_tendsto_ae
  let h₁ : ℕ → ℝ := fun m ↦ h₀ (ns m)
  have hh₁_pos : ∀ m, 0 < h₁ m := fun m ↦ hh_pos (ns m)
  have hh₁_lt : ∀ m, h₁ m ≤ ρ / 4 := fun m ↦ hh_lt (ns m)
  have hh₁_lim : Tendsto h₁ atTop (𝓝 0) := hh_lim.comp hns_mono.tendsto_atTop
  have hseg : ∀ m, ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h₁ m • e k ∈ (U : Set _) :=
    fun m x hx s hs ↦ hρ_sub (mem_cthickening_of_dist_le _ _ ρ K hx (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_pos (hh₁_pos m), he k, mul_one]
      exact (mul_le_of_le_one_left (hh₁_pos m).le hs.2).trans (by linarith [hh₁_lt m])))
  have hmaps : ∀ m, MapsTo (· + h₁ m • e k) K (U : Set _) := fun m x hx ↦ by
    simpa using hseg m x hx 1 ⟨zero_le_one, le_rfl⟩
  have hdx_ae_K : ∀ᵐ x ∂volume.restrict K, Tendsto (fun m ↦ dx (x +
    h₁ m • e k)) atTop (𝓝 (dx x)) := by
    filter_upwards [ae_restrict_of_ae hdx_ae, ae_restrict_mem hK.measurableSet] with x hx hxK
    simp only [dx_ext, indicator_of_mem (hρ_sub (self_subset_cthickening _ hxK))] at hx
    exact hx.congr fun m ↦ by simp [indicator_of_mem (hmaps m hxK), h₁]
  have hlhs_lim := tendsto_integral_testFun_diffQuot hU hF_val_mem φ (he k) hρ_pos hρ_sub hh₁_pos
    (fun m ↦ (hh₁_lt m).trans (by linarith)) hh₁_lim
  have hftc : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin N)),
      (h₁ m)⁻¹ * (F (dx (x + h₁ m • e k)) i - F (dx x) i) = ∑ j : Fin N,
        (∫ t in (0 : ℝ)..1, fderiv ℝ F ((1 - t) • dx x + t • dx (x + h₁ m • e k)) (e j) i) *
        ((h₁ m)⁻¹ * (W1p.value (d j) (x + h₁ m • e k) - W1p.value (d j) x)) := fun m x ↦ by
    let u₀ := dx x; let v₀ := dx (x + h₁ m • e k)
    let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (1 - t) • u₀ + t • v₀
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v₀ - u₀) t := fun t ↦ by
      rw [show γ = fun s ↦ u₀ + s • (v₀ - u₀) from funext fun s ↦ by dsimp only [γ]; module]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v₀ - u₀)).const_add u₀
    have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    have hdiff_eq : F v₀ i - F u₀ i = ∫ t in (0 : ℝ)..1, fderiv ℝ F (γ t) (v₀ - u₀) i := by
      have hint_f : Continuous (fun t : ℝ ↦ fderiv ℝ F (γ t) (v₀ - u₀) i) :=
        (EuclideanSpace.proj i).continuous.comp
          (((hF.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const)
      simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).hasFDerivAt.comp (γ t)
          ((hF.differentiable one_ne_zero (γ t)).hasFDerivAt)).comp_hasDerivAt t (hγ_deriv t))
        (hint_f.intervalIntegrable 0 1)).symm
    have hlin : ∀ t, fderiv ℝ F (γ t) (v₀ - u₀) i = ∑ j : Fin N,
        (W1p.value (d j) (x + h₁ m • e k) - W1p.value (d j) x) * fderiv ℝ F (γ t) (e j) i :=
      fun t ↦ by
        rw [show v₀ - u₀ = ∑ j : Fin N, (W1p.value (d j) (x + h₁ m • e k) - W1p.value (d j) x) •
          e j from by ext r; simp [v₀, u₀, dx, e, Pi.single_apply], map_sum]; simp [smul_eq_mul]
    rw [hdiff_eq, intervalIntegral.integral_of_le zero_le_one]
    have hint_j : ∀ j : Fin N, IntegrableOn (fun t : ℝ ↦
        (W1p.value (d j) (x + h₁ m • e k) - W1p.value (d j) x) * fderiv ℝ F (γ t) (e j) i)
        (Ioc 0 1) volume := fun j ↦ (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
      (((hF.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply
        continuous_const))).integrableOn_Ioc
    simp_rw [hlin]
    rw [integral_finset_sum_real Finset.univ fun j _ ↦ hint_j j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]; ring
  let A : ℕ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun m j x ↦
    ∫ t in (0 : ℝ)..1, fderiv ℝ F ((1 - t) • dx x + t • dx (x + h₁ m • e k)) (e j) i
  let A₀ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ fderiv ℝ F (dx x) (e j) i
  let Q : ℕ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun m j x ↦
    (h₁ m)⁻¹ * (W1p.value (d j) (x + h₁ m • e k) - W1p.value (d j) x)
  have hQ_bound : ∀ m j, eLpNorm (Q m j) 2 (volume.restrict K) ≤
      eLpNorm (W1p.gradient (d j) : _ → _) 2 (volume.restrict (U : Set _)) := fun m j ↦
    (W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by simp) (d j) (e k) (h₁ m) hK subset_rfl
      (hseg m)).trans (eLpNorm_mono_ae (aestronglyMeasurable_const.inner
        (Lp.aestronglyMeasurable (W1p.gradient (d j)))) (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm (e k) _).trans (by rw [he k,
          one_mul])))
  have hQ_mem : ∀ m j, MemLp (Q m j) 2 (volume.restrict K) := fun m j ↦
    (((Lp.memLp (W1p.value (d j))).comp_add_right_restrict_of_mapsTo (hmaps m)).sub
      ((Lp.memLp (W1p.value (d j))).mono_measure
        (Measure.restrict_mono φ.tsupport_subset le_rfl))).const_smul (h₁ m)⁻¹
  obtain ⟨C₀, hC₀⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let Cφ : ℝ := max C₀ 0
  have hCφ : ∀ x, |φ x| ≤ Cφ := fun x ↦ (by simpa using hC₀ x : |φ x| ≤ C₀).trans (le_max_left _ _)
  have hF_eval : ∀ j, Continuous (fun ξ : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ F ξ (e j) i) :=
    fun j ↦ (EuclideanSpace.proj i).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hF_eval_bd : ∀ j (ξ : EuclideanSpace ℝ (Fin N)), ‖fderiv ℝ F ξ (e j) i‖ ≤ L := fun j ξ ↦
    (PiLp.norm_apply_le _ i).trans (((fderiv ℝ F ξ).le_opNorm (e j)).trans
      (by rw [he j, mul_one]; exact hDF ξ))
  have hAm_bd : ∀ m j x, |A m j x| ≤ L := fun m j x ↦ by
    dsimp only [A]; rw [intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict
      (((hF_eval j).comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).norm).integrableOn_Ioc
      (integrable_const L) (.of_forall fun t ↦ hF_eval_bd j _)).trans_eq (by simp))
  have hA_meas : ∀ m j, AEStronglyMeasurable (A m j) (volume.restrict K) := fun m j ↦ by
    have hdx_m := (hdx_mem.comp_add_right_restrict_of_mapsTo (hmaps m)).aestronglyMeasurable
    have hdx_0 := hdx_mem.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono φ.tsupport_subset le_rfl)
    rw [show A m j = fun x ↦ ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ F ((1 - t) • dx x +
        t • dx (x + h₁ m • e k)) (e j) i from
      funext fun x ↦ intervalIntegral.integral_of_le zero_le_one]
    exact ((hF_eval j).comp_aestronglyMeasurable
      (((aestronglyMeasurable_const.sub continuous_snd.aestronglyMeasurable).smul
        (hdx_0.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).add
        (continuous_snd.aestronglyMeasurable.smul (hdx_m.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)))).integral_prod_right'
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hmem_mul : ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}, 0 ≤ M →
      AEStronglyMeasurable f (volume.restrict K) → (∀ x, |f x| ≤ M) →
      MemLp (fun x ↦ f x * φ x) 2 (volume.restrict K) := fun {f M} hM hfm hfb ↦
    (memLp_const (M * Cφ)).mono (hfm.mul φ.contDiff.continuous.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg hM
          (le_trans (abs_nonneg _) (hCφ 0)))]
        exact mul_le_mul (hfb x) (hCφ x) (abs_nonneg _) hM)
  have hmem_diff : ∀ m j, MemLp (fun x ↦ (A m j x - A₀ j x) * φ x) 2 (volume.restrict K) :=
    fun m j ↦ hmem_mul (by positivity : 0 ≤ 2 * L) ((hA_meas m j).sub ((hDF_meas j).mono_measure
      (Measure.restrict_mono φ.tsupport_subset le_rfl)))
      fun x ↦ (abs_sub _ _).trans (by linarith [hAm_bd m j x, hDF_bd j x])
  have hmem_Amφ : ∀ m j, MemLp (fun x ↦ A m j x * φ x) 2 (volume.restrict K) :=
    fun m j ↦ hmem_mul hL (hA_meas m j) (hAm_bd m j)
  have hmem_A₀φ : ∀ j, MemLp (fun x ↦ A₀ j x * φ x) 2 (volume.restrict K) := fun j ↦
    hmem_mul hL ((hDF_meas j).mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
      (hDF_bd j)
  have hA_diff_lim : ∀ j, Tendsto (fun m ↦
      eLpNorm (fun x ↦ (A m j x - A₀ j x) * φ x) 2 (volume.restrict K)) atTop (𝓝 0) := fun j ↦ by
    have hA_pt : ∀ᵐ x ∂volume.restrict K, Tendsto (fun m ↦ ‖(A m j x -
        A₀ j x) * φ x‖ ^ 2) atTop (𝓝 0) := by
      filter_upwards [hdx_ae_K] with x hx_dx
      have hA_x : Tendsto (fun m ↦ A m j x) atTop (𝓝 (A₀ j x)) := by
        rw [show A₀ j x = ∫ _ in (0 : ℝ)..1, fderiv ℝ F (dx x) (e j) i by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]]
        simp_rw [A, intervalIntegral.integral_of_le zero_le_one]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ L) (fun m ↦ (((hF_eval j).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))).aestronglyMeasurable) (integrable_const L)
          (fun m ↦ .of_forall fun t ↦ hF_eval_bd j _) (.of_forall fun t ↦ ?_)
        have hpath : Tendsto (fun m ↦ (1 - t) • dx x + t • dx (x + h₁ m • e k)) atTop
            (𝓝 ((1 - t) • dx x + t • dx x)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.smul hx_dx)
        rw [show (1 - t) • dx x + t • dx x = dx x by module] at hpath
        exact ((hF_eval j).continuousAt.tendsto).comp hpath
      simpa using (((hA_x.sub (tendsto_const_nhds (x := A₀ j x))).mul
        (tendsto_const_nhds (x := φ x))).norm).pow 2
    have hint_lim : Tendsto (fun m ↦ ∫ x in K, ‖(A m j x - A₀ j x) * φ x‖ ^ 2) atTop (𝓝 0) := by
      rw [← show ∫ _ in K, (0 : ℝ) = 0 from integral_zero _ _]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * L * Cφ) ^ 2)
        (fun m ↦ (hmem_diff m j).aestronglyMeasurable.norm.pow 2)
        (integrable_const ((2 * L * Cφ) ^ 2)) (fun m ↦ .of_forall fun x ↦ ?_) hA_pt
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq₀ (norm_nonneg _) (by positivity), norm_mul,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [hAm_bd m j x, hDF_bd j x]))
        (hCφ x) (abs_nonneg _) (by positivity)
    have hsqrt_lim : Tendsto (fun m ↦ (eLpNorm (fun x ↦ (A m j x - A₀ j x) * φ x) 2
        (volume.restrict K)).toReal) atTop (𝓝 0) := by
      have heq : ∀ m, (eLpNorm (fun x ↦ (A m j x - A₀ j x) * φ x) 2 (volume.restrict K)).toReal =
          Real.sqrt (∫ x in K, ‖(A m j x - A₀ j x) * φ x‖ ^ 2) := fun m ↦ by
        rw [← Lp.norm_toLp _ (hmem_diff m j), ← Real.sqrt_sq (norm_nonneg _), ← show ∫ x in K,
            ‖(hmem_diff m j).toLp _ x‖ ^ 2 = ‖(hmem_diff m j).toLp _‖ ^ 2 from by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)]
        exact congrArg Real.sqrt (integral_congr_ae
          ((hmem_diff m j).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
      simp_rw [heq]; exact (Real.continuous_sqrt.continuousAt.tendsto.comp hint_lim).trans_eq
        (by simp)
    rw [← ENNReal.ofReal_zero]; refine (ENNReal.tendsto_ofReal hsqrt_lim).congr' ?_
    filter_upwards with m; rw [ENNReal.ofReal_toReal (hmem_diff m j).eLpNorm_ne_top]
  have hterm_lim : ∀ j, Tendsto (fun m ↦ ∫ x in K, (A m j x * φ x) * Q m j x) atTop
      (𝓝 (∫ x in K, (A₀ j x * φ x) * W1p.gradient (d j) x k)) := fun j ↦ by
    have hpair0 : Tendsto (fun m ↦ ∫ x in K, (A₀ j x * φ x) * Q m j x) atTop
        (𝓝 (∫ x in K, (A₀ j x * φ x) * W1p.gradient (d j) x k)) :=
      tendsto_integral_paired_diffQuot hU (d j) k φ (hDF_meas j) hL (hDF_bd j)
        hρ_pos hρ_sub hh₁_pos hh₁_lt hh₁_lim
    have hdiff0 : Tendsto (fun m ↦ ∫ x in K, ((A m j x - A₀ j x) * φ x) * Q m j x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_) (by simpa using ((ENNReal.continuousAt_toReal
        ENNReal.zero_ne_top).tendsto.comp (hA_diff_lim j)).mul (tendsto_const_nhds
        (x := (eLpNorm (W1p.gradient (d j) : _ → _) 2 (volume.restrict (U : Set _))).toReal)))
      have heq : ∫ x in K, ((A m j x - A₀ j x) * φ x) * Q m j x =
          ⟪(hmem_diff m j).toLp _, (hQ_mem m j).toLp _⟫_ℝ := by
        rw [L2.inner_def]; exact integral_congr_ae ((hmem_diff m j).coeFn_toLp.and
          (hQ_mem m j).coeFn_toLp |>.mono fun x ⟨hx1, hx2⟩ ↦ by
            dsimp only; rw [hx1, hx2, mul_comm]; rfl)
      rw [Real.norm_eq_abs, heq]; refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Lp.norm_toLp _ (hmem_diff m j), Lp.norm_toLp _ (hQ_mem m j)]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (hQ_bound m j)) ENNReal.toReal_nonneg
    have hadd := hdiff0.add hpair0; rw [zero_add] at hadd; refine hadd.congr fun m ↦ ?_
    have h1' : Integrable (fun x ↦ (A m j x - A₀ j x) * φ x * Q m j x) (volume.restrict K) :=
      (hmem_diff m j).integrable_mul (hQ_mem m j)
    have h2' : Integrable (fun x ↦ A₀ j x * φ x * Q m j x) (volume.restrict K) :=
      (hmem_A₀φ j).integrable_mul (hQ_mem m j)
    rw [← integral_add h1' h2']; exact setIntegral_congr_fun hK.measurableSet fun x _ ↦ by ring
  have hrhs_lim : Tendsto (fun m ↦ -∫ x in K,
      ((h₁ m)⁻¹ * (F (dx (x + h₁ m • e k)) i - F (dx x) i)) * φ x) atTop (𝓝 (-∫ x, φ x * g x)) := by
    have hsum_eq : ∀ m, ∫ x in K, ((h₁ m)⁻¹ * (F (dx (x + h₁ m • e k)) i - F (dx x) i)) * φ x =
        ∑ j : Fin N, ∫ x in K, (A m j x * φ x) * Q m j x := fun m ↦ by
      rw [← integral_finset_sum_real Finset.univ (f := fun j x ↦ (A m j x * φ x) * Q m j x)
        fun j _ ↦ (hmem_Amφ m j).integrable_mul (hQ_mem m j)]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      rw [hftc m x, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [A, Q]; ring
    have hsum_lim : ∫ x, φ x * g x =
        ∑ j : Fin N, ∫ x in K, (A₀ j x * φ x) * W1p.gradient (d j) x k := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x ↦ φ x * g x)
        (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])]
      rw [← integral_finset_sum_real Finset.univ
        (f := fun j x ↦ (A₀ j x * φ x) * W1p.gradient (d j) x k) fun j _ ↦
        (hmem_A₀φ j).integrable_mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) k).comp_memLp'
          (Lp.memLp (W1p.gradient (d j)))).mono_measure
          (Measure.restrict_mono φ.tsupport_subset le_rfl))]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      dsimp only [g, A₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsum_eq]; rw [hsum_lim]
    exact (tendsto_finset_sum_real Finset.univ fun j _ ↦ hterm_lim j).neg
  exact tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr fun m ↦ (integral_diffQuot_translation hU hF_val_mem φ (he k) hρ_sub
      (hh₁_pos m) (by linarith [hh₁_lt m])).symm)

/-- **$W^{1,2}$ Chain Rule for Globally Lipschitz $C^1$ Vector Maps.**
For any finite-measure open set $U \subseteq \mathbb{R}^N$, $d_0, \dots, d_{N-1} \in W^{1,2}(U)$,
and $C^1$ map $F : \mathbb{R}^N \to \mathbb{R}^N$ with $\lVert DF(\xi)\rVert \le L$, each
composition $F_i(d)$ belongs to $W^{1,2}(U)$ with weak gradient
$(\nabla v_i)_k = \sum_j \langle DF(d) e_j, e_i \rangle (\nabla d_j)_k$ a.e. -/
theorem flux_chain_rule_w12 {N : ℕ} {U : Opens (EuclideanSpace ℝ (Fin N))}
    (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {d : Fin N → W1p volume U 2}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF : ContDiff ℝ 1 F)
    {L : ℝ} (hL : 0 ≤ L) (hDF : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ F ξ‖ ≤ L) :
    ∃ v : Fin N → W1p volume U 2,
      (∀ i : Fin N, W1p.value (v i) =ᵐ[volume.restrict (U : Set _)]
        fun x ↦ F (WithLp.toLp 2 fun m ↦ W1p.value (d m) x) i) ∧
      (∀ i k : Fin N, ∀ᵐ x ∂volume.restrict (U : Set _),
        W1p.gradient (v i) x k =
          ∑ j : Fin N, fderiv ℝ F (WithLp.toLp 2 fun m ↦ W1p.value (d m) x)
            (EuclideanSpace.single j 1) i * W1p.gradient (d j) x k) := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 hU
  let dx : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ WithLp.toLp 2 fun m ↦ W1p.value (d m) x
  let e : Fin N → EuclideanSpace ℝ (Fin N) := fun j ↦ EuclideanSpace.single j 1
  obtain ⟨_, hval_mem_all, _, _, hg_mem_all⟩ := comp_flux_memLp_data hU d hF hL hDF
  have hpart : ∀ i : Fin N, ∃ vi : W1p volume U 2,
      (W1p.value vi =ᵐ[volume.restrict (U : Set _)] fun x ↦ F (dx x) i) ∧
      (∀ k : Fin N, ∀ᵐ x ∂volume.restrict (U : Set _),
        W1p.gradient vi x k = ∑ j : Fin N, fderiv ℝ F (dx x) (e j) i * W1p.gradient (d j) x k) := by
    intro i; let g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun k x ↦
      ∑ j : Fin N, fderiv ℝ F (dx x) (e j) i * W1p.gradient (d j) x k
    have hval_mem := hval_mem_all i
    have hgrad_mem : MemLp (fun x ↦ ∑ k : Fin N, g k x • e k) 2 (volume.restrict (U : Set _)) :=
      memLp_finset_sum_real Finset.univ fun k _ ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (e k)).comp_memLp' (hg_mem_all i k)
    let b := EuclideanSpace.basisFun (Fin N) ℝ
    have hwd0 : HasWeakFDerivOn volume U (fun x ↦ F (dx x) i)
        (fun x ↦ innerSL ℝ (∑ r : Fin N, g r x • e r)) :=
      b.toBasis.hasWeakFDerivOn_of_forall
        (IntegrableOn.locallyIntegrableOn (hval_mem.integrable one_le_two)) fun k ↦ by
          have hbk : b.toBasis k = e k := by ext m; simp [b, e, EuclideanSpace.basisFun_apply]
          simp_rw [show ∀ x, innerSL ℝ (∑ r : Fin N, g r x • e r) (b.toBasis k) = g k x from
            fun x ↦ by
              rw [hbk, innerSL_apply_apply, real_inner_comm, inner_sum]
              rw [Finset.sum_eq_single k (fun r _ hr ↦ by
                dsimp only [e]; rw [inner_smul_right, EuclideanSpace.inner_single_left,
                  show (EuclideanSpace.single r (1 : ℝ)) k = 0 by
                    simp [EuclideanSpace.single, hr.symm], mul_zero, mul_zero]) (by simp)]
              dsimp only [e]; simp [inner_smul_right]]
          rw [hbk]; exact hasWeakLineDerivOn_comp_flux hU d hF hL hDF i k
    have hwd : HasWeakFDerivOn volume U (hval_mem.toLp _)
        (fun x ↦ innerSL ℝ (hgrad_mem.toLp _ x)) :=
      (hwd0.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv
        (hgrad_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    refine ⟨W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) hwd,
      by rw [W1p.value_mk]; exact hval_mem.coeFn_toLp, fun k ↦ ?_⟩
    rw [W1p.gradient_mk]; filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [hx]; dsimp only [g]; simp [e, Pi.single_apply]
  choose v hv_val hv_grad using hpart; exact ⟨v, hv_val, hv_grad⟩

end FluxChainRule

end PaperLib.NonlinearPotentialPDE
