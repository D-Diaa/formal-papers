module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagStieltjes

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.Progressive

/-!
# Discounted `C²` Itô Formula for Càdlàg Semimartingales `R = X - D`

Discounted stochastic calculus for `R = X - D` (`X` continuous Brownian semimartingale, `D`
monotone càdlàg adapted process) over a raw filtration `ℱ` (without right-continuity or
null-completion hypotheses), building on
`PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagStieltjes`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`
  `.discounted_ito_formula_contDiff_sub_monotoneCadlag`,
  `TauCeti.Probability.IsFilteredPreBrownianReal`
  `.discounted_ito_formula_contDiff_sub_monotoneCadlag_Iic`
* `ProbabilityTheory.exists_discounted_ito_sub_monotoneCadlag_witness`,
  `ProbabilityTheory.exists_discounted_ito_jump_correction_witness`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
open TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Pathwise Càdlàg Discretization Helpers -/

section DiscountedItoHelpers

private abbrev ll (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := Function.leftLim f s

private abbrev stM (d : ℝ≥0 → ℝ) (hm : Monotone d) (hc : IsCadlag d) : Measure ℝ≥0 :=
  (stieltjesOfCadlagMono d hm hc).measure

private lemma stM_Ioc_ne_top {d : ℝ≥0 → ℝ} (hm : Monotone d) (hc : IsCadlag d) (t : ℝ≥0) :
    stM d hm hc (Set.Ioc 0 t) ≠ ∞ := by
  rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top

private lemma msContLoc {d : ℝ≥0 → ℝ} (hd : IsCadlag d) :
    MeasurableSet {s : ℝ≥0 | d s = ll d s} :=
  measurableSet_eq_fun (measurable_of_isRightContinuous hd.isRightContinuous)
    (measurable_leftLim_of_isCadlag hd)

private lemma nnvIic (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma intIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by rw [nnvIic]

private lemma intOnIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvIic]

private lemma intIicSub {g : ℝ≥0 → ℝ} {a b t : ℝ≥0} (hab : a ≤ b) (hb : b ≤ t)
    (hg : IntegrableOn g (Iic t) nnvolume) :
    ∫ s in Iic b, g s ∂nnvolume - ∫ s in Iic a, g s ∂nnvolume =
      ∫ s in Set.Ioc a b, g s ∂nnvolume := by
  have hgb := ((intOnIic t).mp hg).mono_set (Ioc_subset_Ioc_right hb)
  rw [intIic, intIic, (Set.Ioc_union_Ioc_eq_Ioc zero_le hab).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hgb.mono_set (Ioc_subset_Ioc_right hab)) (hgb.mono_set (Ioc_subset_Ioc_left zero_le)),
    add_sub_cancel_left]

private lemma llLe {d : ℝ≥0 → ℝ} (hd : Monotone d) {s : ℝ≥0} (hs : 0 < s) : ll d s ≤ d s :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩; hd.leftLim_le le_rfl

private lemma llSub {x d : ℝ≥0 → ℝ} (hx : Continuous x) (hd : IsCadlag d) {s : ℝ≥0}
    (hs : 0 < s) : ll (fun u ↦ x u - d u) s = x s - ll d s :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  leftLim_eq_of_tendsto ((hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
    (hd.tendsto_nhdsLT_leftLim s))

private lemma contD2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) :=
  (show ContDiff ℝ 1 (deriv f) from
    (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv le_rfl

private lemma jumpBound {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {M C₂ r : ℝ} (hC20 : 0 ≤ C₂)
    (hlip : ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M, |deriv f u - deriv f v| ≤ C₂ * |u - v|)
    {a b c : ℝ} (hab : a ≤ b) (ha : a ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) (hc : c ∈ Icc (-M) M)
    (hca : |c - a| ≤ r) (hcb : |c - b| ≤ r) :
    |f a - f b + deriv f c * (b - a)| ≤ C₂ * r * (b - a) := by
  have hdf := hf1.continuous_deriv le_rfl
  rw [show f a - f b + deriv f c * (b - a) = ∫ u in a..b, (deriv f c - deriv f u) by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hdf.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hf1.differentiable one_ne_zero u).hasDerivAt) (hdf.intervalIntegrable _ _)]
    ring, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C₂ * r) fun u hu ↦ ?_).trans
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
  rw [Set.uIoc_of_le hab] at hu; rw [Real.norm_eq_abs]
  exact (hlip c hc u ⟨ha.1.trans hu.1.le, hu.2.trans hb.2⟩).trans (mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.mpr ⟨by linarith [(abs_sub_le_iff.mp hca).1, hu.1],
      by linarith [(abs_sub_le_iff.mp hcb).2, hu.2]⟩) hC20)

private lemma derivLip {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (M : ℝ) :
    ∃ C ≥ 0, ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M, |deriv f u - deriv f v| ≤ C * |u - v| := by
  have hf' : ContDiff ℝ 1 (deriv f) := (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M)
    (hf'.continuous_deriv le_rfl).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun u hu v hv ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦
      hf'.differentiable one_ne_zero z) (fun z hz ↦ (hC z hz).trans (le_max_left _ _))
      (convex_Icc _ _) hv hu⟩

private lemma summableDiscJump {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {M C₂ : ℝ} (hC20 : 0 ≤ C₂)
    {r_path x d : ℝ≥0 → ℝ} {t : ℝ≥0} (hr_cont : ContinuousOn r_path (Icc 0 t)) (hx : Continuous x)
    (hd_mono : Monotone d) (hd_cad : IsCadlag d) (hR_bdd : ∀ s ∈ Icc 0 t, |x s - d s| ≤ M)
    (hRll_bdd : ∀ s ∈ Set.Ioc 0 t, |ll (fun u ↦ x u - d u) s| ≤ M)
    (hlip : ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M, |deriv f u - deriv f v| ≤ C₂ * |u - v|) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ ‖r_path s.1 * (f (x s.1 - d s.1) -
      f (x s.1 - ll d s.1) + deriv f (x s.1 - ll d s.1) * (d s.1 - ll d s.1))‖) := by
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0 ⟨zero_le, zero_le⟩)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    ((summable_jump_of_monotone hd_mono t).mul_left (Cd * C₂ * (d t - d 0)))
  have hll := llSub hx hd_cad s.2.1
  let y := x s.1 - ll d s.1; let Δ := d s.1 - ll d s.1
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (llLe hd_mono s.2.1)
  have hΔB : Δ ≤ d t - d 0 := sub_le_sub (hd_mono s.2.2) (hd_mono.le_leftLim s.2.1)
  have hyΔ : y - Δ = x s.1 - d s.1 := by dsimp [y, Δ]; ring
  have hrem := jumpBound hf1 hC20 hlip (r := d t - d 0) (a := y - Δ) (b := y) (c := y)
    (sub_le_self _ hΔ0) (abs_le.mp (hyΔ ▸ hR_bdd s.1 ⟨s.2.1.le, s.2.2⟩))
    (abs_le.mp (by simpa only [y, ← hll] using hRll_bdd s.1 s.2))
    (abs_le.mp (by simpa only [y, ← hll] using hRll_bdd s.1 s.2))
    (by rw [show y - (y - Δ) = Δ by ring, abs_of_nonneg hΔ0]; exact hΔB)
    (by rw [sub_self, abs_zero]; exact hΔ0.trans hΔB)
  rw [show y - (y - Δ) = Δ by ring, hyΔ] at hrem; rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hCd s.1 ⟨s.2.1.le, s.2.2⟩) hrem
    (abs_nonneg _) hCd0).trans_eq (by ring)

private lemma mapCoeIoc (u v : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (u : ℝ) v) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (u : ℝ) v) = Set.Ioc u v := by
    ext s; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset
      fun _ (hx : _ ∈ Set.Ioc _ _) ↦ u.coe_nonneg.trans hx.1.le]

private lemma intIocEq {u v : ℝ≥0} (huv : u ≤ v) (g : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc u v, g s ∂nnvolume = ∫ x in (u : ℝ)..(v : ℝ), g x.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv), ← mapCoeIoc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]

private lemma discSub {Ω : Type*} {r : ℝ≥0 → Ω → ℝ} {ω : Ω} {T : ℝ≥0}
    (hr : IntegrableOn (fun s ↦ r s ω) (Iic T) nnvolume) {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T) :
    disc r b ω - disc r a ω = - ∫ s in Set.Ioc a b, r s ω * disc r s ω ∂nnvolume := by
  let h x := r (Real.toNNReal x) ω; let G x := ∫ u in (0 : ℝ)..x, h u; let F x := Real.exp (-G x)
  have hh_int : IntervalIntegrable h volume 0 (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr (by
      rw [IntegrableOn, ← NNReal.coe_zero, ← mapCoeIoc,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
      exact ((intOnIic T).mp hr).congr_fun
        (fun s _ ↦ by simp [Function.comp_apply, Real.toNNReal_coe, h]) measurableSet_Ioc)
  have hG_ac := hh_int.absolutelyContinuousOnInterval_intervalIntegral (b := (T : ℝ)) left_mem_uIcc
  have hF_eq {s : ℝ≥0} : F (s : ℝ) = disc r s ω := by
    have heq := intIocEq (zero_le : (0 : ℝ≥0) ≤ s) (fun u ↦ r u ω)
    simp only [NNReal.coe_zero] at heq
    rw [show F (s : ℝ) = Real.exp (-G (s : ℝ)) from rfl, show G (s : ℝ) =
      ∫ u in Iic s, r u ω ∂nnvolume by dsimp only [G, h]; rw [← heq, intIic], disc_apply]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (uIcc_of_le T.coe_nonneg ▸ hG_ac.continuousOn)
  obtain ⟨K, hK⟩ := (contDiff_id.neg.exp.contDiffOn (n := 1)
    (s := Icc (-M) M)).exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hsub : uIcc (a : ℝ) (b : ℝ) ⊆ uIcc (0 : ℝ) (T : ℝ) := by
    rw [uIcc_of_le (NNReal.coe_le_coe.mpr hab), uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr hb)
  have hF_ac : AbsolutelyContinuousOnInterval F (a : ℝ) (b : ℝ) :=
    hK.comp_absolutelyContinuousOnInterval
      (fun x hx ↦ abs_le.mp (Real.norm_eq_abs _ ▸ hM x (uIcc_of_le T.coe_nonneg ▸ hsub hx)))
      (hG_ac.mono hsub)
  rw [← hF_eq (s := b), ← hF_eq (s := a), ← hF_ac.integral_deriv_eq_sub, intIocEq hab,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hh_int] with x hdx hx_mem
  have hx0T := hsub (uIoc_subset_uIcc hx_mem)
  have hdxF : HasDerivAt F (Real.exp (-G x) * (-h x)) x := (hdx hx0T 0 left_mem_uIcc).neg.exp
  rw [uIcc_of_le T.coe_nonneg] at hx0T
  have hx_eq : F x = disc r x.toNNReal ω := by
    have := hF_eq (s := x.toNNReal); rwa [Real.coe_toNNReal x hx0T.1] at this
  rw [hdxF.deriv, ← show F x = Real.exp (-G x) from rfl, hx_eq]; dsimp only [h]; ring

private lemma uniqCell {N : ℕ} {π : Fin (N + 1) → ℝ≥0} {T : ℝ≥0} (hπ : IsGridPartition T π)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) : ∃! i : Fin N, s ∈ Set.Ioc (π i.castSucc) (π i.succ) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, s ∈ Set.Ioc (π i.castSucc) (π i.succ) := by
    by_contra! hnone
    have hlt : ∀ j : Fin (N + 1), π j < s := Fin.induction (by simpa [hπ.zero_eq] using hs.1)
      fun i ih ↦ lt_of_not_ge fun hge ↦ hnone i ⟨ih, hge⟩
    exact not_lt_of_ge hs.2 (by simpa [hπ.last_eq] using hlt (Fin.last N))
  refine ⟨i₀, hi₀, fun i hi ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hi.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr h))).not_gt hi₀.1
  · exact (hi₀.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr h))).not_gt hi.1

private lemma cellTendsto {T : ℝ≥0} {N : ℕ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hπ : ∀ k, IsGridPartition T (π k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (π k) : ℝ)) atTop (𝓝 0))
    {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
    let pick := fun k ↦ (uniqCell (hπ k) hs).choose
    Tendsto (fun k ↦ π k (pick k).castSucc) atTop (𝓝[<] s) ∧
      Tendsto (fun k ↦ π k (pick k).succ) atTop (𝓝[≥] s) := by
  let pick k := (uniqCell (hπ k) hs).choose
  have hc k := (uniqCell (hπ k) hs).choose_spec.1
  have hle k := coe_sub_coe_le_partitionMesh (hπ k).monotone (pick k)
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hmesh) tendsto_const_nhds
        (fun k ↦ by linarith [hle k, NNReal.coe_le_coe.mpr (hc k).2])
        (fun k ↦ NNReal.coe_le_coe.mpr (hc k).1.le)), .of_forall fun k ↦ (hc k).1⟩,
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add hmesh)
      (fun k ↦ NNReal.coe_le_coe.mpr (hc k).2)
      (fun k ↦ by linarith [hle k, NNReal.coe_lt_coe.mpr (hc k).1])), .of_forall fun k ↦ (hc k).2⟩⟩

private lemma smallOsc {d : ℝ≥0 → ℝ} (hd_mono : Monotone d) (hd_cad : IsCadlag d) (t : ℝ≥0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ a b : ℝ≥0, a ≤ t → b ≤ t → a < b → (b : ℝ) - a < δ →
      (∀ s ∈ Set.Ioc a b, d s - ll d s < η) → d b - d a < 2 * η := by
  classical
  have hloc (u : Icc 0 (t : ℝ)) : ∃ r > 0,
      (∀ y ∈ Ico u.1 (u.1 + r), d y.toNNReal - d u.1.toNNReal < η / 4) ∧
      (0 < u.1 → ∀ x ∈ Ioo (u.1 - r) u.1, 0 ≤ x → ll d u.1.toNNReal - d x.toNNReal < η / 4) := by
    obtain ⟨rR, hrR0, hrR⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ioi_iff_Ici.mp (hd_cad.isRightContinuous u.1.toNNReal))
      (η / 4) (by positivity)
    have hR y (hy : y ∈ Ico u.1 (u.1 + rR)) : d y.toNNReal - d u.1.toNNReal < η / 4 := by
      have h1 := hrR (Real.toNNReal_le_toNNReal hy.1) (by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (u.2.1.trans hy.1), Real.coe_toNNReal _ u.2.1,
          abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2])
      rwa [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hd_mono (Real.toNNReal_le_toNNReal hy.1)))] at h1
    rcases eq_or_lt_of_le u.2.1 with h0 | hu0
    · exact ⟨rR, hrR0, hR, fun h0' ↦ absurd (h0.symm ▸ h0') (lt_irrefl _)⟩
    · have : (𝓝[<] u.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Real.toNNReal_pos.mpr hu0⟩
      obtain ⟨rL, hrL0, hrL⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hd_cad.tendsto_nhdsLT_leftLim u.1.toNNReal) (η / 4) (by positivity)
      refine ⟨min rL rR, lt_min hrL0 hrR0, fun y hy ↦ hR y ⟨hy.1, hy.2.trans_le
        (add_le_add_right (min_le_right _ _) u.1)⟩, fun _ x hx hx0 ↦ ?_⟩
      have h1 := hrL (Real.toNNReal_lt_toNNReal_iff'.mpr ⟨hx.2, hu0⟩) (by
        rw [NNReal.dist_eq, Real.coe_toNNReal _ hx0, Real.coe_toNNReal _ hu0.le, abs_sub_comm,
          abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1, min_le_left rL rR])
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hd_mono.le_leftLim (Real.toNNReal_lt_toNNReal_iff'.mpr ⟨hx.2, hu0⟩)))] at h1
  choose r hr0 hrR hrL using hloc
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric (α := ℝ)
    (isCompact_Icc (a := 0) (b := (t : ℝ)))
    (fun (u : Icc 0 (t : ℝ)) ↦ isOpen_Ioo (a := u.1 - r u) (b := u.1 + r u)) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, sub_lt_self x (hr0 ⟨x, hx⟩), lt_add_of_pos_right x (hr0 ⟨x, hx⟩)⟩
  refine ⟨δ, hδ0, fun a b ha_t hb_t hab hdiff hnojump ↦ ?_⟩
  obtain ⟨u, hball⟩ := hδ (a : ℝ) ⟨a.coe_nonneg, NNReal.coe_le_coe.mpr ha_t⟩
  have ha_oo := hball (Metric.mem_ball_self hδ0)
  have hb_oo := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab))]
    exact hdiff)
  let uN : ℝ≥0 := u.1.toNNReal; have hu_coe : (uN : ℝ) = u.1 := Real.coe_toNNReal u.1 u.2.1
  rcases lt_or_ge b uN with hbu | hub
  · have hL := hrL u (by rw [← hu_coe]; exact NNReal.coe_pos.mpr (zero_le.trans_lt (hab.trans hbu)))
      (a : ℝ) ⟨ha_oo.1, by rw [← hu_coe]; exact NNReal.coe_lt_coe.mpr (hab.trans hbu)⟩ a.coe_nonneg
    rw [Real.toNNReal_coe] at hL; linarith [hd_mono.le_leftLim hbu]
  · rcases le_or_gt uN a with hua | hau
    · have hR := hrR u (b : ℝ)
        ⟨by rw [← hu_coe]; exact NNReal.coe_le_coe.mpr (hua.trans hab.le), hb_oo.2⟩
      rw [Real.toNNReal_coe] at hR; linarith [hd_mono hua]
    · have hL := hrL u (by rw [← hu_coe]; exact NNReal.coe_pos.mpr (zero_le.trans_lt hau))
        (a : ℝ) ⟨ha_oo.1, by rw [← hu_coe]; exact NNReal.coe_lt_coe.mpr hau⟩ a.coe_nonneg
      have hR := hrR u (b : ℝ) ⟨by rw [← hu_coe]; exact NNReal.coe_le_coe.mpr hub, hb_oo.2⟩
      rw [Real.toNNReal_coe] at hL hR; linarith [hnojump uN ⟨hau, hub⟩]

private lemma cadlagMul {a b : ℝ≥0 → ℝ} (ha : Continuous a) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : IsCadlag b) : IsCadlag (fun s ↦ a s * g (b s)) :=
  ⟨fun s ↦ ha.continuousAt.continuousWithinAt.mul
      (hg.continuousAt.comp_continuousWithinAt (hb.isRightContinuous s)),
   fun s ↦ ⟨_, (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hg.continuousAt.tendsto.comp (hb.tendsto_nhdsLT_leftLim s))⟩⟩

private lemma llpSub {Ω : Type*} {X D R : ℝ≥0 → Ω → ℝ} {ω : Ω} {t s : ℝ≥0}
    (hX : Continuous (fun u ↦ X u ω)) (hD : IsCadlag (fun u ↦ D u ω))
    (hs : s ∈ Set.Ioc 0 t) (hR : ∀ u ≤ t, R u ω = X u ω - D u ω) :
    leftLimProcess R s ω = X s ω - ll (fun u ↦ D u ω) s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩; rw [leftLimProcess_apply]
  refine leftLim_eq_of_tendsto (((hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
    (hD.tendsto_nhdsLT_leftLim s)).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.1), self_mem_nhdsWithin] with u _ hus
  exact (hR u (hus.le.trans hs.2)).symm

private lemma taylor2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y h : ℝ) :
    ∃ ξ ∈ uIcc y (y + h),
      f (y + h) - f y = deriv f y * h + (1 / 2) * deriv (deriv f) ξ * h ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh; · exact ⟨y, left_mem_uIcc, by simp⟩
  have hne : y ≠ y + h := fun heq ↦ hh (by linarith)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc y (y + h)))
  have htaylor : taylorWithinEval f 1 (Set.uIcc y (y + h)) y (y + h) = f y + deriv f y * h := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      iteratedDerivWithin_one, smul_eq_mul, add_sub_cancel_left]
    rw [((hf.differentiable two_ne_zero) y).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc hne y left_mem_uIcc)]; ring
  rw [htaylor, add_sub_cancel_left] at hrem
  change f (y + h) - (f y + deriv f y * h) =
    iteratedDeriv 2 f ξ * h ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  exact ⟨ξ, uIoo_subset_uIcc_self hξ, by linarith⟩

end DiscountedItoHelpers

section DiscountedContDiffIto

private lemma tendstoJumpSum {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {M C₂ : ℝ} (hC20 : 0 ≤ C₂)
    {r_path x d : ℝ≥0 → ℝ} (hr_cont : Continuous r_path) (hx : Continuous x) (hd_mono : Monotone d)
    (hd_cad : IsCadlag d) {t : ℝ≥0} (hR_bdd : ∀ s ∈ Icc 0 t, |x s - d s| ≤ M)
    (hRll_bdd : ∀ s ∈ Set.Ioc 0 t, |ll (fun u ↦ x u - d u) s| ≤ M)
    (hlip : ∀ u ∈ Icc (-(M + 1)) (M + 1), ∀ v ∈ Icc (-(M + 1)) (M + 1),
      |deriv f u - deriv f v| ≤ C₂ * |u - v|)
    {N : ℕ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition t (π k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (π k) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), r_path (π k i.castSucc) *
      (f (x (π k i.succ) - d (π k i.succ)) - f (x (π k i.succ) - d (π k i.castSucc)) +
        deriv f (x (π k i.castSucc) - d (π k i.castSucc)) *
          (d (π k i.succ) - d (π k i.castSucc)))) atTop
      (𝓝 (∑' s : Set.Ioc (0 : ℝ≥0) t, r_path s.1 * (f (x s.1 - d s.1) - f (x s.1 - ll d s.1) +
        deriv f (x s.1 - ll d s.1) * (d s.1 - ll d s.1)))) := by
  classical
  let stepT k (i : Fin (N k)) : ℝ := r_path (π k i.castSucc) *
    (f (x (π k i.succ) - d (π k i.succ)) - f (x (π k i.succ) - d (π k i.castSucc)) +
      deriv f (x (π k i.castSucc) - d (π k i.castSucc)) * (d (π k i.succ) - d (π k i.castSucc)))
  let limT (s : Set.Ioc (0 : ℝ≥0) t) : ℝ := r_path s.1 * (f (x s.1 - d s.1) -
    f (x s.1 - ll d s.1) + deriv f (x s.1 - ll d s.1) * (d s.1 - ll d s.1))
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hr_cont.continuousOn
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0 ⟨zero_le, zero_le⟩)
  have hd_nn : 0 ≤ d t - d 0 := sub_nonneg.mpr (hd_mono zero_le)
  have hsumm := summableDiscJump hf1 hC20 hr_cont.continuousOn hx hd_mono hd_cad
    (fun s hs ↦ (hR_bdd s hs).trans (by linarith))
    (fun s hs ↦ (hRll_bdd s hs).trans (by linarith)) hlip
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hsumm.of_norm.hasSum (ε / 4) (by positivity)
  let den : ℝ := 12 * (Cd + 1) * (C₂ + 1) * (d t - d 0 + 1)
  let η : ℝ := min (1 / 3) (ε / den); have hη : 0 < η := lt_min (by positivity) (by positivity)
  let F : Finset (Set.Ioc (0 : ℝ≥0) t) := F₀ ∪
    ((finite_jump_ge_of_isCadlag hd_cad t hη).preimage Subtype.val_injective.injOn).toFinset
  have hF_tail : |∑ s ∈ F, limT s - ∑' s, limT s| < ε / 4 := by
    simpa [Real.dist_eq] using hF₀ F subset_union_left
  obtain ⟨δ_osc, hδ_osc, hosc⟩ := smallOsc hd_mono hd_cad t hη
  obtain ⟨δ_x, hδ_x, hux⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := (0 : ℝ≥0))
    (b := t)).uniformContinuousOn_of_continuous hx.continuousOn) η hη
  let δ_F : ℝ :=
    if h : F.offDiag.Nonempty then F.offDiag.inf' h (fun p ↦ |(p.1.1 : ℝ) - p.2.1|) else 1
  have hδ_F : 0 < δ_F := by
    dsimp only [δ_F]; split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun p hp ↦ abs_pos.mpr (sub_ne_zero.mpr
        (mt (fun heq ↦ Subtype.ext (NNReal.coe_injective heq)) (Finset.mem_offDiag.mp hp).2.2))
    · exact zero_lt_one
  have hpt_F (s : Set.Ioc (0 : ℝ≥0) t) :
      Tendsto (fun k ↦ stepT k (uniqCell (hπ k) s.2).choose) atTop (𝓝 (limT s)) := by
    obtain ⟨hL, hR⟩ := cellTendsto hπ hmesh s.2
    have hxL := hx.continuousAt.tendsto.comp (hL.mono_right nhdsWithin_le_nhds)
    have hxR := hx.continuousAt.tendsto.comp (hR.mono_right nhdsWithin_le_nhds)
    have hdL := (hd_cad.tendsto_nhdsLT_leftLim s.1).comp hL
    have hdR := (continuousWithinAt_Ioi_iff_Ici.mp (hd_cad.isRightContinuous s.1)).tendsto.comp hR
    exact (hr_cont.continuousAt.tendsto.comp (hL.mono_right nhdsWithin_le_nhds)).mul
      (((hf1.continuous.continuousAt.tendsto.comp (hxR.sub hdR)).sub
        (hf1.continuous.continuousAt.tendsto.comp (hxR.sub hdL))).add
        (((hf1.continuous_deriv le_rfl).continuousAt.tendsto.comp (hxL.sub hdL)).mul (hdR.sub hdL)))
  filter_upwards [hmesh.eventually (Iio_mem_nhds (lt_min hδ_osc (lt_min hδ_x hδ_F))),
    Metric.tendsto_nhds.mp (tendsto_finsetSum F fun s _ ↦ hpt_F s) (ε / 4) (by positivity)]
    with k hk_mesh hk_F
  let pick (s : Set.Ioc (0 : ℝ≥0) t) : Fin (N k) := (uniqCell (hπ k) s.2).choose
  have hinj : Set.InjOn pick F := fun s hs s' hs' heq ↦ by_contra fun hne ↦ by
    have h1 := (uniqCell (hπ k) s.2).choose_spec.1
    have h2 := (uniqCell (hπ k) s'.2).choose_spec.1
    change s'.1 ∈ Set.Ioc (π k (pick s').castSucc) (π k (pick s').succ) at h2; rw [← heq] at h2
    have hdist : |(s.1 : ℝ) - s'.1| ≤ (partitionMesh (π k) : ℝ) := abs_sub_le_iff.mpr
      ⟨by linarith [NNReal.coe_le_coe.mpr h1.2, NNReal.coe_lt_coe.mpr h2.1,
          coe_sub_coe_le_partitionMesh (hπ k).monotone (pick s)],
       by linarith [NNReal.coe_le_coe.mpr h2.2, NNReal.coe_lt_coe.mpr h1.1,
          coe_sub_coe_le_partitionMesh (hπ k).monotone (pick s)]⟩
    have hp : (s, s') ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hs, hs', hne⟩
    have hsep : δ_F ≤ |(s.1 : ℝ) - s'.1| := by
      dsimp only [δ_F]; rw [dite_eq_left ⟨(s, s'), hp⟩]; exact Finset.inf'_le _ hp
    exact hsep.not_gt (hdist.trans_lt (hk_mesh.trans_le (min_le_of_right_le (min_le_right _ _))))
  have hsplit : ∑ i : Fin (N k), stepT k i =
      ∑ s ∈ F, stepT k (pick s) + ∑ i ∈ Finset.univ \ F.image pick, stepT k i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (F.image pick)), add_comm, Finset.sum_image hinj]
  have hcell (i : Fin (N k)) (hi : i ∈ Finset.univ \ F.image pick) :
      |stepT k i| ≤ Cd * C₂ * (3 * η) * (d (π k i.succ) - d (π k i.castSucc)) := by
    let a := π k i.castSucc; let b := π k i.succ
    have hm1 := (hπ k).mem_Icc i.castSucc; have hm2 := (hπ k).mem_Icc i.succ
    rcases ((hπ k).monotone (Fin.castSucc_le_succ i)).eq_or_lt with heq | hlt; · simp [stepT, heq]
    have hd_osc : d b - d a < 2 * η := hosc a b hm1.2 hm2.2 hlt
      ((coe_sub_coe_le_partitionMesh (hπ k).monotone i).trans_lt
        (hk_mesh.trans_le (min_le_left _ _)))
      fun s hs ↦ by
        let s' : Set.Ioc (0 : ℝ≥0) t := ⟨s, zero_le.trans_lt hs.1, hs.2.trans hm2.2⟩
        have hdist : dist (d s) (ll d s) < η := by
          by_contra hge; push Not at hge
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨s', Finset.mem_union_right _
            (((finite_jump_ge_of_isCadlag hd_cad t hη).preimage
              Subtype.val_injective.injOn).mem_toFinset.mpr ⟨⟨zero_le, s'.2.2⟩, hge⟩),
            ((uniqCell (hπ k) s'.2).choose_spec.2 i hs).symm⟩)
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (llLe hd_mono s'.2.1))] at hdist
    have hx_osc := hux b hm2 a hm1 (by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt.le))]
      exact (coe_sub_coe_le_partitionMesh (hπ k).monotone i).trans_lt
        (hk_mesh.trans_le (min_le_of_right_le (min_le_left _ _))))
    have hRi := abs_le.mp (hR_bdd a hm1); have hRs := abs_le.mp (hR_bdd b hm2)
    have hx_lt := abs_lt.mp (Real.dist_eq (x b) (x a) ▸ hx_osc)
    have hη_le : η ≤ 1 / 3 := min_le_left _ _
    have hstep_b : |f (x b - d b) - f (x b - d a) + deriv f (x a - d a) * (d b - d a)| ≤
        C₂ * (3 * η) * (d b - d a) := by
      simpa only [show x b - d a - (x b - d b) = d b - d a by ring] using
        jumpBound hf1 hC20 hlip (M := M + 1) (r := 3 * η)
          (a := x b - d b) (b := x b - d a) (c := x a - d a)
          (sub_le_sub_left (hd_mono ((hπ k).monotone (Fin.castSucc_le_succ i))) _)
          ⟨by linarith [hRs.1], by linarith [hRs.2]⟩
          ⟨by linarith [hRi.1, hx_lt.1, hη_le], by linarith [hRi.2, hx_lt.2, hη_le]⟩
          ⟨by linarith [hRi.1], by linarith [hRi.2]⟩
          (abs_sub_le_iff.mpr ⟨by linarith [hx_lt.1, hd_osc],
            by linarith [hx_lt.2, hd_mono ((hπ k).monotone (Fin.castSucc_le_succ i)), hη]⟩)
          (abs_sub_le_iff.mpr ⟨by linarith [hx_lt.1, hη], by linarith [hx_lt.2, hη]⟩)
    dsimp only [stepT]; rw [abs_mul]
    exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hCd a hm1) hstep_b
      (abs_nonneg _) hCd0).trans_eq (by ring)
  have hsum_d :
      ∑ i ∈ Finset.univ \ F.image pick, (d (π k i.succ) - d (π k i.castSucc)) ≤ d t - d 0 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      sub_nonneg.mpr (hd_mono ((hπ k).monotone (Fin.castSucc_le_succ _)))).trans_eq ?_
    rw [Fin.sum_univ_succ_sub_castSucc (fun j ↦ d (π k j)), (hπ k).last_eq, (hπ k).zero_eq]
  have hbound : |∑ i ∈ Finset.univ \ F.image pick, stepT k i| ≤ Cd * C₂ * (3 * η) * (d t - d 0) :=
    (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hsum_d (by positivity))))
  have hden_pos : (0 : ℝ) < (Cd + 1) * (C₂ + 1) * (d t - d 0 + 1) := by positivity
  have hb1 : Cd * C₂ ≤ (Cd + 1) * (C₂ + 1) :=
    mul_le_mul (by linarith) (by linarith) hC20 (by positivity)
  have hb2 : Cd * C₂ * (3 * η) ≤ (Cd + 1) * (C₂ + 1) * (3 * (ε / den)) :=
    mul_le_mul hb1 (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_three)
      (by positivity) (by positivity)
  have hb3 : Cd * C₂ * (3 * η) * (d t - d 0) ≤
      (Cd + 1) * (C₂ + 1) * (3 * (ε / den)) * (d t - d 0 + 1) :=
    mul_le_mul hb2 (by linarith) hd_nn (by positivity)
  have hb4 : (Cd + 1) * (C₂ + 1) * (3 * (ε / den)) * (d t - d 0 + 1) = ε / 4 := by
    dsimp only [den]; field_simp; ring
  have hrem_le : |∑ i ∈ Finset.univ \ F.image pick, stepT k i| ≤ ε / 4 :=
    hbound.trans (hb3.trans_eq hb4)
  rw [Real.dist_eq, hsplit, add_sub_right_comm]; rw [Real.dist_eq] at hk_F
  exact (abs_add_le _ _).trans_lt (by
    linarith [abs_sub_le (∑ s ∈ F, stepT k (pick s)) (∑ s ∈ F, limT s) (∑' s, limT s)])

private lemma tendstoLeftStieltjes {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {r_path x d : ℝ≥0 → ℝ}
    (hr_cont : Continuous r_path) (hx : Continuous x) (hd_mono : Monotone d) (hd_cad : IsCadlag d)
    {t : ℝ≥0} {N : ℕ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition t (π k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (π k) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), r_path (π k i.castSucc) *
      deriv f (x (π k i.castSucc) - d (π k i.castSucc)) *
        (d (π k i.succ) - d (π k i.castSucc))) atTop
      (𝓝 (∫ s in Set.Ioc 0 t, r_path s * deriv f (x s - ll d s) ∂stM d hd_mono hd_cad)) := by
  let g := stieltjesOfCadlagMono d hd_mono hd_cad; have hdf := hf1.continuous_deriv le_rfl
  let φ : ℝ≥0 → ℝ := fun s ↦ r_path s * deriv f (x s - d s)
  have hlim (s : ℝ≥0) : Tendsto φ (𝓝[<] s) (𝓝 (r_path s * deriv f (x s - ll d s))) :=
    (hr_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hdf.continuousAt.tendsto.comp ((hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
        (hd_cad.tendsto_nhdsLT_leftLim s)))
  have hφ : IsCadlag φ :=
    ⟨fun s ↦ hr_cont.continuousAt.continuousWithinAt.mul (hdf.continuousAt.comp_continuousWithinAt
        (hx.continuousAt.continuousWithinAt.sub (hd_cad.isRightContinuous s))), fun s ↦ ⟨_, hlim s⟩⟩
  have hst := tendsto_leftItoSum_stieltjes_of_isCadlag g hφ hπ
    (NNReal.tendsto_coe.mp (by simpa only [NNReal.coe_zero] using hmesh))
  rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
    let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
    leftLim_eq_of_tendsto (hlim s)] at hst
  exact hst.congr fun k ↦ by simp_rw [leftItoSum_def, g, stieltjesOfCadlagMono_apply, φ]

private lemma tendstoQvErr {f : ℝ → ℝ} (hf2 : ContDiff ℝ 2 f) {r_path x d : ℝ≥0 → ℝ}
    (hr_cont : Continuous r_path) (hx : Continuous x) (hd_cad : IsCadlag d) {t : ℝ≥0}
    {N : ℕ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition t (π k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (π k) : ℝ)) atTop (𝓝 0))
    {L₀ : ℝ} (hqv_lim : Tendsto (fun k ↦ ∑ i : Fin (N k),
      (x (π k i.succ) - x (π k i.castSucc)) ^ 2) atTop (𝓝 L₀)) (ξ : ∀ k, Fin (N k) → ℝ)
    (hξ : ∀ k i, ξ k i ∈ uIcc (x (π k i.castSucc) - d (π k i.castSucc))
      (x (π k i.succ) - d (π k i.castSucc))) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), r_path (π k i.castSucc) *
      (deriv (deriv f) (ξ k i) - deriv (deriv f) (x (π k i.castSucc) - d (π k i.castSucc))) *
      (x (π k i.succ) - x (π k i.castSucc)) ^ 2) atTop (𝓝 0) := by
  let f2 := deriv (deriv f); have hddf := contD2 hf2
  obtain ⟨Mx, _, hMx⟩ := exists_abs_le_on_Icc_of_isCadlag hx.isCadlag t
  obtain ⟨Md, _, hMd⟩ := exists_abs_le_on_Icc_of_isCadlag hd_cad t; let B : ℝ := Mx + Md
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hr_cont.continuousOn
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0 ⟨zero_le, zero_le⟩)
  let L : ℝ := max L₀ 0 + 1; have hL_pos : 0 < L := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  let err : ℝ := ε / (2 * (Cd + 1) * L)
  obtain ⟨η, hη, huf⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := -B)
    (b := B)).uniformContinuousOn_of_continuous hddf.continuousOn) err (by positivity)
  obtain ⟨δ, hδ, hux⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := (0 : ℝ≥0))
    (b := t)).uniformContinuousOn_of_continuous hx.continuousOn) η hη
  filter_upwards [hmesh.eventually (Iio_mem_nhds hδ),
    hqv_lim.eventually (Iio_mem_nhds (by linarith [le_max_left L₀ 0] : L₀ < L))] with k hk hqv
  rw [Real.dist_eq, sub_zero]
  have hterm (i : Fin (N k)) : |r_path (π k i.castSucc) *
      (f2 (ξ k i) - f2 (x (π k i.castSucc) - d (π k i.castSucc))) *
      (x (π k i.succ) - x (π k i.castSucc)) ^ 2| ≤
      Cd * err * (x (π k i.succ) - x (π k i.castSucc)) ^ 2 := by
    let a := π k i.castSucc; let b := π k i.succ
    have hm1 := (hπ k).mem_Icc i.castSucc; have hm2 := (hπ k).mem_Icc i.succ
    have hb1 : x a - d a ∈ Icc (-B) B :=
      abs_le.mp <| (abs_sub _ _).trans (add_le_add (hMx _ hm1) (hMd _ hm1))
    have hb2 : x b - d a ∈ Icc (-B) B :=
      abs_le.mp <| (abs_sub _ _).trans (add_le_add (hMx _ hm2) (hMd _ hm1))
    have hx_osc : |x b - x a| < η := by
      simpa [Real.dist_eq] using hux b hm2 a hm1 (by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
          ((hπ k).monotone (Fin.castSucc_le_succ i))))]
        exact (coe_sub_coe_le_partitionMesh (hπ k).monotone i).trans_lt hk)
    have hξ_dist : |ξ k i - (x a - d a)| < η := lt_of_le_of_lt (by
      rcases Set.mem_uIcc.mp (hξ k i) with h | h <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le (x b - x a), le_abs_self (x b - x a)]) hx_osc
    have hdf_osc := huf (ξ k i) (Set.uIcc_subset_Icc hb1 hb2 (hξ k i)) (x a - d a) hb1
      (by rw [Real.dist_eq]; exact hξ_dist)
    change |r_path a * (f2 (ξ k i) - f2 (x a - d a)) * (x b - x a) ^ 2| ≤ Cd * err * (x b - x a) ^ 2
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x b - x a))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by simpa [Real.norm_eq_abs] using hCd _ hm1)
      (by rw [Real.dist_eq] at hdf_osc; exact hdf_osc.le) (abs_nonneg _) hCd0) (sq_nonneg _)
  have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (Finset.mul_sum Finset.univ _ _).symm)
  have h2 : Cd * err * ∑ i : Fin (N k), (x (π k i.succ) - x (π k i.castSucc)) ^ 2 ≤
      (Cd + 1) * err * L :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hqv.le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have h3 : (Cd + 1) * err * L = ε / 2 := by dsimp only [err]; field_simp
  linarith [half_lt_self hε]

private lemma intOnDiscMul {Ω : Type*} {r : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (hr : IntegrableOn (fun s ↦ r s ω) (Iic t) nnvolume) {μ : Measure ℝ≥0} {s₀ : Set ℝ≥0}
    (hs₀_m : MeasurableSet s₀) (hs₀ : s₀ ⊆ Icc 0 t) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {u : ℝ≥0 → ℝ} (hu_m : Measurable u) {M : ℝ} (hu_bd : ∀ s ∈ s₀, |u s| ≤ M)
    {g : ℝ≥0 → ℝ} (hg : IntegrableOn g s₀ μ) :
    IntegrableOn (fun s ↦ disc r s ω * ψ (u s) * g s) s₀ μ := by
  have hdisc := continuousOn_disc hr
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn hdisc
  obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M) hψ.continuousOn
  refine (hg.norm.const_mul (max Cd 0 * max Cψ 0)).mono' ((((hdisc.mono hs₀).aestronglyMeasurable
    hs₀_m).mul (hψ.measurable.comp hu_m).aestronglyMeasurable).mul hg.aestronglyMeasurable)
    ((ae_restrict_mem hs₀_m).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((show |disc r s ω| ≤ Cd by simpa [Real.norm_eq_abs] using hCd s (hs₀ hs)).trans
      (le_max_left _ _))
    ((show |ψ (u s)| ≤ Cψ by simpa [Real.norm_eq_abs] using hCψ _ (abs_le.mp (hu_bd s hs))).trans
      (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)

private lemma pwItoInt {Ω : Type*} {r : ℝ≥0 → Ω → ℝ} {ω : Ω} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R b σsq d : ℝ≥0 → ℝ} {t : ℝ≥0} (hr : IntegrableOn (fun s ↦ r s ω) (Iic t) nnvolume)
    (hR_cad : IsCadlag R) (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn σsq (Iic t) nnvolume) (hd_mono : Monotone d) (hd_cad : IsCadlag d) :
    IntegrableOn (fun s ↦ disc r s ω * deriv f (R s) * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (disc r s ω * deriv (deriv f) (R s)) * σsq s)
        (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ disc r s ω * f (R s) * r s ω) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ disc r s ω * deriv f (R s)) (Set.Ioc 0 t) (stM d hd_mono hd_cad) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num); have hdf := hf1.continuous_deriv le_rfl
  obtain ⟨MR, _, hMR⟩ := exists_abs_le_on_Icc_of_isCadlag hR_cad t
  have hRm := measurable_of_isRightContinuous hR_cad.isRightContinuous
  have hsub1 : (Iic t : Set ℝ≥0) ⊆ Icc 0 t := fun _ hs ↦ ⟨zero_le, hs⟩
  have hsub2 : Set.Ioc 0 t ⊆ Icc 0 t := fun _ hs ↦ ⟨hs.1.le, hs.2⟩
  refine ⟨intOnDiscMul hr measurableSet_Iic hsub1 hdf hRm (fun s hs ↦ hMR s (hsub1 hs)) hb,
    IntegrableOn.congr_fun ((intOnDiscMul hr measurableSet_Iic hsub1 (contD2 hf) hRm
      (fun s hs ↦ hMR s (hsub1 hs)) hσ).const_mul (1 / 2)) (fun _ _ ↦ by ring) measurableSet_Iic,
    intOnDiscMul hr measurableSet_Iic hsub1 hf1.continuous hRm (fun s hs ↦ hMR s (hsub1 hs)) hr,
    IntegrableOn.congr_fun (intOnDiscMul hr measurableSet_Ioc hsub2 hdf hRm
      (fun s hs ↦ hMR s (hsub2 hs)) (integrableOn_const (C := (1 : ℝ))
        (stM_Ioc_ne_top hd_mono hd_cad t))) (fun _ _ ↦ mul_one _) measurableSet_Ioc⟩

private lemma pwItoJumpSum {Ω : Type*} {r X D R : ℝ≥0 → Ω → ℝ} {ω : Ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {T : ℝ≥0} (hr : IntegrableOn (fun s ↦ r s ω) (Iic T) nnvolume)
    (hX_cont : Continuous (fun s ↦ X s ω)) (hD_mono : Monotone (fun s ↦ D s ω))
    (hD_cad : IsCadlag (fun s ↦ D s ω)) (hR_cad : IsCadlag (fun s ↦ R s ω))
    (hR : ∀ t ≤ T, R t ω = X t ω - D t ω) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) T ↦
      ‖disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω))‖) := by
  have hdf := (hf.of_le (by norm_num)).continuous_deriv le_rfl
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_disc hr)
  obtain ⟨MR, _, hMR, hMRll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag hR_cad T
  obtain ⟨Cf, hCf⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-MR) MR) hdf.continuousOn
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    ((summable_jump_of_monotone hD_mono T).mul_left (max Cd 0 * max Cf 0))
  have hdiff_f : |f (R s.1 ω) - f (leftLimProcess R s.1 ω)| ≤
      max Cf 0 * |R s.1 ω - leftLimProcess R s.1 ω| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hf.differentiable two_ne_zero y)
      (fun y hy ↦ (show |deriv f y| ≤ Cf by simpa [Real.norm_eq_abs] using hCf y hy).trans
        (le_max_left _ _))
      (convex_Icc _ _) (abs_le.mp (hMRll s.1 s.2)) (abs_le.mp (hMR s.1 ⟨s.2.1.le, s.2.2⟩))
  have hll_R := llpSub hX_cont hD_cad s.2 hR
  have hΔ : |R s.1 ω - leftLimProcess R s.1 ω| = D s.1 ω - ll (fun u ↦ D u ω) s.1 := by
    rw [hR s.1 s.2.2, hll_R, show X s.1 ω - D s.1 ω - (X s.1 ω - ll (fun u ↦ D u ω) s.1) =
      -(D s.1 ω - ll (fun u ↦ D u ω) s.1) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (llLe hD_mono s.2.1))]
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul ((show |disc r s.1 ω| ≤ Cd by
      simpa [Real.norm_eq_abs] using hCd s.1 ⟨s.2.1.le, s.2.2⟩).trans (le_max_left _ _))
    (hdiff_f.trans_eq (congrArg _ hΔ)) (abs_nonneg _) (le_max_right _ _)

private lemma pwItoGrid {Ω : Type*} {r X D R : ℝ≥0 → Ω → ℝ} {ω : Ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {t : ℝ≥0} (hr_int : IntegrableOn (fun s ↦ r s ω) (Iic t) nnvolume)
    (hr_cont : Continuous (fun s ↦ disc r s ω)) (hcX : Continuous (fun s ↦ X s ω))
    (hd_mono : Monotone (fun s ↦ D s ω)) (hd_cad : IsCadlag (fun s ↦ D s ω))
    (hR_cad : IsCadlag (fun s ↦ R s ω)) (hR_eq : ∀ s ≤ t, R s ω = X s ω - D s ω)
    {b σ : ℝ≥0 → ℝ} (hb : IntegrableOn b (Iic t) nnvolume)
    (hσsq : IntegrableOn (fun s ↦ (σ s) ^ 2) (Iic t) nnvolume) {M_loc : ℝ≥0 → ℝ} {m_val : ℝ}
    {n_len : ℕ → ℕ} {π' : ∀ k, Fin (n_len k + 1) → ℝ≥0} (hπ' : ∀ k, IsGridPartition t (π' k))
    (hmesh' : Tendsto (fun k ↦ (partitionMesh (π' k) : ℝ)) atTop (𝓝 0))
    {g_qv : ℝ≥0 → ℝ} (hgω_nn : ∀ s, 0 ≤ g_qv s)
    (hgω : ∀ S : ℝ≥0, IntegrableOn g_qv (Set.Ioc 0 S) nnvolume)
    (hg_eq : ∀ s ∈ Set.Ioc 0 t, g_qv s = (σ s) ^ 2)
    (hqv_X : HasPathwiseQuadVarAlong (fun u ↦ X u.toNNReal ω) (densityStieltjes hgω_nn hgω)
      0 (t : ℝ) atTop (fun k i ↦ (π' k i : ℝ)))
    (hSω : Tendsto (fun k ↦ leftItoSum (fun s ↦ disc r s ω * deriv f (R s ω)) M_loc (π' k))
      atTop (𝓝 m_val))
    (hX_b : ∀ k (i : Fin (n_len k)), X (π' k i.succ) ω - X (π' k i.castSucc) ω =
      (M_loc (π' k i.succ) - M_loc (π' k i.castSucc)) +
      ∫ u in Set.Ioc (π' k i.castSucc) (π' k i.succ), b u ∂nnvolume) :
    disc r t ω * f (R t ω) - f (R 0 ω) = m_val +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = ll (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂stM _ hd_mono hd_cad +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf := hf1.continuous_deriv le_rfl; have hddf := contD2 hf
  let d := fun u ↦ D u ω; let x := fun u ↦ X u ω; let dr s := disc r s ω
  let f1 := deriv f; let f2 := deriv f1
  let a k (i : Fin (n_len k)) := π' k i.castSucc; let b' k (i : Fin (n_len k)) := π' k i.succ
  have hll_R {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) := llpSub hcX hd_cad hs hR_eq
  have hqv_tot : Tendsto (fun k ↦ ∑ i : Fin (n_len k), (x (b' k i) - x (a k i)) ^ 2)
      atTop (𝓝 (densityStieltjes hgω_nn hgω (t : ℝ) - densityStieltjes hgω_nn hgω 0)) :=
    (hqv_X.tendsto_covariationSum_self t.coe_nonneg).congr fun k ↦ by
      simp only [covariationSum_self, Real.toNNReal_coe, x, a, b']
  choose ξ hξ_mem hξ_eq using fun k (i : Fin (n_len k)) ↦
    taylor2 hf (x (a k i) - d (a k i)) (x (b' k i) - x (a k i))
  let S_d k := - ∑ i : Fin (n_len k), f (R (b' k i) ω) *
    ∫ u in Set.Ioc (a k i) (b' k i), r u ω * dr u ∂nnvolume
  let S_m k := leftItoSum (fun s ↦ dr s * f1 (R s ω)) M_loc (π' k)
  let S_b k := ∑ i : Fin (n_len k), (dr (a k i) * f1 (R (a k i) ω)) *
    ∫ u in Set.Ioc (a k i) (b' k i), b u ∂nnvolume
  let S_q k := (1 / 2) * ∑ i : Fin (n_len k), (dr (a k i) * f2 (R (a k i) ω)) *
    (x (b' k i) - x (a k i)) ^ 2
  let S_e k := (1 / 2) * ∑ i : Fin (n_len k),
    dr (a k i) * (f2 (ξ k i) - f2 (x (a k i) - d (a k i))) * (x (b' k i) - x (a k i)) ^ 2
  let S_s k := ∑ i : Fin (n_len k), dr (a k i) * f1 (x (a k i) - d (a k i)) *
    (d (b' k i) - d (a k i))
  let S_j k := ∑ i : Fin (n_len k), dr (a k i) * (f (x (b' k i) - d (b' k i)) -
    f (x (b' k i) - d (a k i)) + f1 (x (a k i) - d (a k i)) * (d (b' k i) - d (a k i)))
  have htel k : dr t * f (R t ω) - f (R 0 ω) =
      S_d k + S_m k + S_b k + S_q k + S_e k - S_s k + S_j k := by
    have hsum_L := Fin.sum_univ_succ_sub_castSucc (fun j ↦ dr (π' k j) * f (R (π' k j) ω))
    rw [(hπ' k).last_eq, (hπ' k).zero_eq, show dr 0 = 1 from disc_zero r ω, one_mul] at hsum_L
    dsimp only [S_d, S_m, S_b, S_q, S_e, S_s, S_j, a, b', dr, f1, f2]
    rw [← hsum_L, leftItoSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ai := π' k i.castSucc; let bi := π' k i.succ
    have hm1 := (hπ' k).mem_Icc i.castSucc; have hm2 := (hπ' k).mem_Icc i.succ
    have hd_sub := discSub hr_int ((hπ' k).monotone (Fin.castSucc_le_succ i)) hm2.2
    have h1 := hξ_eq k i; dsimp only [a, b'] at h1
    rw [show x ai - d ai + (x bi - x ai) = x bi - d ai by ring] at h1
    have hsplit_f : f (x bi - d bi) - f (x ai - d ai) =
        (f (x bi - d bi) - f (x bi - d ai)) + (f (x bi - d ai) - f (x ai - d ai)) := by ring
    have h2 : disc r bi ω * f (R bi ω) - disc r ai ω * f (R ai ω) =
        (disc r bi ω - disc r ai ω) * f (R bi ω) +
        disc r ai ω * (f (R bi ω) - f (R ai ω)) := by ring
    rw [h2, hR_eq _ hm1.2, hR_eq _ hm2.2, hd_sub, hsplit_f, h1]; dsimp only [x]
    rw [hX_b k i]; ring
  have hr_disc_int : IntegrableOn (fun s ↦ r s ω * dr s) (Iic t) nnvolume :=
    (intOnDiscMul hr_int measurableSet_Iic (fun _ hs ↦ ⟨zero_le, hs⟩)
      (ψ := fun _ ↦ (1 : ℝ)) continuous_const (u := fun _ ↦ (0 : ℝ)) measurable_const (M := 0)
      (fun _ _ ↦ by simp) hr_int).congr_fun (fun _ _ ↦ by ring) measurableSet_Iic
  have hlim1 : Tendsto S_d atTop (𝓝 (- ∫ s in Iic t, f (R s ω) * (r s ω * dr s) ∂nnvolume)) :=
    (tendsto_sum_mul_integral_Ioc_of_cadlag
      ⟨fun s ↦ hf1.continuous.continuousAt.comp_continuousWithinAt (hR_cad.isRightContinuous s),
       fun s ↦ ⟨_, hf1.continuous.continuousAt.tendsto.comp (hR_cad.tendsto_nhdsLT_leftLim s)⟩⟩
      hr_disc_int hπ' hmesh' true).neg
  have hlim3 : Tendsto S_b atTop (𝓝 (∫ s in Iic t, (dr s * f1 (R s ω)) * b s ∂nnvolume)) :=
    tendsto_sum_mul_integral_Ioc_of_cadlag (cadlagMul hr_cont hdf hR_cad) hb hπ' hmesh' false
  have hlim4m : Tendsto S_q atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, (dr s * f2 (R s ω)) * g_qv s ∂nnvolume)) := by
    simpa only [S_q, Real.toNNReal_coe] using (tendsto_quadVar_cadlag_densityStieltjes hgω_nn hgω
      hqv_X (cadlagMul hr_cont hddf hR_cad)).const_mul (1 / 2 : ℝ)
  have hξ_mem' : ∀ k i, ξ k i ∈ uIcc (x (a k i) - d (a k i)) (x (b' k i) - d (a k i)) :=
    fun k i ↦ by
      have heq : x (a k i) - d (a k i) + (x (b' k i) - x (a k i)) = x (b' k i) - d (a k i) := by
        ring
      simpa only [heq] using hξ_mem k i
  have hlim4e : Tendsto S_e atTop (𝓝 0) := by
    simpa only [S_e, mul_zero] using (tendstoQvErr hf hr_cont hcX hd_cad hπ' hmesh'
      hqv_tot ξ hξ_mem').const_mul (1 / 2 : ℝ)
  let μ_D := stM d hd_mono hd_cad; let ψ_st : ℝ≥0 → ℝ := fun s ↦ dr s * f1 (x s - ll d s)
  have hlim5 : Tendsto (fun k ↦ - S_s k) atTop (𝓝 (- ∫ s in Set.Ioc 0 t, ψ_st s ∂μ_D)) :=
    (tendstoLeftStieltjes hf1 hr_cont hcX hd_mono hd_cad hπ' hmesh').neg
  obtain ⟨M_R, _, hR_bdd, hRll_bdd⟩ :=
    exists_abs_le_leftLim_on_Ioc_of_isCadlag (hcX.isCadlag.sub hd_cad) t
  obtain ⟨L_lip, hL0, hlip⟩ := derivLip hf (M_R + 1)
  have hlim6 := tendstoJumpSum hf1 hL0 hr_cont hcX hd_mono hd_cad hR_bdd hRll_bdd hlip hπ' hmesh'
  have hcon := tendsto_nhds_unique (tendsto_const_nhds.congr htel : Tendsto (fun k ↦
      S_d k + S_m k + S_b k + S_q k + S_e k - S_s k + S_j k) atTop
        (𝓝 (dr t * f (R t ω) - f (R 0 ω))))
    (((((((hlim1.add hSω).add hlim3).add hlim4m).add hlim4e).add hlim5).add hlim6).congr fun k ↦ by
      ring)
  rw [add_zero] at hcon
  have hψ_int : IntegrableOn ψ_st (Set.Ioc 0 t) μ_D := by
    obtain ⟨Mx, _, hMx⟩ := exists_abs_le_on_Icc_of_isCadlag hcX.isCadlag t
    obtain ⟨Md, _, _, hMdll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag hd_cad t
    exact (intOnDiscMul hr_int measurableSet_Ioc (fun _ hs ↦ ⟨hs.1.le, hs.2⟩) hdf
      (hcX.measurable.sub (measurable_leftLim_of_isCadlag hd_cad)) (M := Mx + Md)
      (fun s hs ↦ (abs_sub _ _).trans (add_le_add (hMx s ⟨hs.1.le, hs.2⟩) (hMdll s hs)))
      (integrableOn_const (C := (1 : ℝ)) (stM_Ioc_ne_top hd_mono hd_cad t))).congr_fun
      (fun _ _ ↦ mul_one _) measurableSet_Ioc
  have hsplit := integral_stieltjes_sub_jump_tsum hd_mono hd_cad t hψ_int
  have hst_eq : ∫ s in {s ∈ Set.Ioc 0 t | d s = ll d s}, ψ_st s ∂μ_D =
      ∫ s in {s ∈ Set.Ioc 0 t | d s = ll d s}, dr s * f1 (R s ω) ∂μ_D :=
    setIntegral_congr_fun (measurableSet_Ioc.inter (msContLoc hd_cad))
      fun s hs ↦ by dsimp only [ψ_st]; rw [← hs.2, hR_eq s hs.1.2]
  have hsum2 : Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ dr s.1 * (f (x s.1 - d s.1) -
      f (x s.1 - ll d s.1) + f1 (x s.1 - ll d s.1) * (d s.1 - ll d s.1))) :=
    (summable_discounted_ito_jump_correction hf hr_int hcX hd_mono hd_cad).congr fun s ↦ by
      have h1 := llSub hcX hd_cad s.2.1
      dsimp only [ll, x, d, dr, f1] at h1 ⊢
      simp only [leftLimProcess_apply, jumpProcess_apply, h1]
  have hj_comb : (∑' s : Set.Ioc (0 : ℝ≥0) t, dr s.1 * (f (x s.1 - d s.1) -
      f (x s.1 - ll d s.1) + f1 (x s.1 - ll d s.1) * (d s.1 - ll d s.1))) -
      ∑' s : Set.Ioc (0 : ℝ≥0) t, ψ_st s.1 * (d s.1 - ll d s.1) =
      ∑' s : Set.Ioc (0 : ℝ≥0) t, dr s.1 * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
    rw [← hsum2.tsum_sub (summable_mul_jump_of_integrableOn hd_mono hd_cad t hψ_int)]
    exact tsum_congr fun s ↦ by dsimp only [ψ_st]; rw [hR_eq s.1 s.2.2, hll_R s.2]; ring
  obtain ⟨h1_int, h2_int, h3_int, -⟩ := pwItoInt hf hr_int hR_cad hb hσsq hd_mono hd_cad
  have hσ_eq : ∫ s in Set.Ioc 0 t, (dr s * f2 (R s ω)) * g_qv s ∂nnvolume =
      ∫ s in Iic t, (dr s * f2 (R s ω)) * (σ s) ^ 2 ∂nnvolume := by
    rw [intIic]; exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hg_eq s hs]
  have h2_int' : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ((dr s * f2 (R s ω)) * (σ s) ^ 2))
      (Iic t) nnvolume := h2_int.congr_fun (fun _ _ ↦ by ring) measurableSet_Iic
  have h3' : ∫ s in Iic t, f (R s ω) * (r s ω * dr s) ∂nnvolume =
      ∫ s in Iic t, dr s * f (R s ω) * r s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
  have h12 : IntegrableOn (fun s ↦ dr s * f1 (R s ω) * b s +
      (1 / 2 : ℝ) * (dr s * f2 (R s ω) * (σ s) ^ 2)) (Iic t) nnvolume :=
    (h1_int.add h2_int').congr_fun (fun _ _ ↦ rfl) measurableSet_Iic
  have h3_int' : IntegrableOn (fun s ↦ dr s * f (R s ω) * r s ω) (Iic t) nnvolume :=
    h3_int.congr_fun (fun _ _ ↦ by ring) measurableSet_Iic
  have hleb_parts : (∫ s in Iic t, (dr s * f1 (R s ω)) * b s ∂nnvolume) +
      (1 / 2 : ℝ) * (∫ s in Set.Ioc 0 t, (dr s * f2 (R s ω)) * g_qv s ∂nnvolume) -
      (∫ s in Iic t, f (R s ω) * (r s ω * dr s) ∂nnvolume) = ∫ s in Iic t, dr s *
        (f1 (R s ω) * b s + (1 / 2) * f2 (R s ω) * (σ s) ^ 2 - r s ω * f (R s ω)) ∂nnvolume := by
    rw [hσ_eq, ← integral_const_mul, h3', ← integral_add h1_int h2_int',
      ← integral_sub h12 h3_int']
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by ring
  rw [hsplit, hst_eq] at hcon; linarith [hcon, hj_comb, hleb_parts]

private lemma ae_fixed_time_discounted_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R r σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ s ≤ T, R s ω = X s ω - D s ω)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ T,
      X s ω = X 0 ω + hW.localItoIntegral σ s ω + ∫ u in Iic s, b u ω ∂nnvolume)
    {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ disc r t ω * f (R t ω) - f (R 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') t ω +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hW' := hW.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P; have hσ' := locallyBrownianIntegrable_mono hle hσ
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num); have hdf := hf1.continuous_deriv le_rfl
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hr_int
  let r_clean s ω := Nᶜ.indicator (r s) ω
  have hr_clean_prog : IsStronglyProgressive 𝒢 r_clean := fun S ↦ by
    let : MeasurableSpace Ω := 𝒢 S
    rw [show (fun p : Iic S × Ω ↦ r_clean p.1 p.2) =
        (Set.univ ×ˢ Nᶜ : Set (Iic S × Ω)).indicator (fun p : Iic S × Ω ↦ r p.1 p.2) by
      ext p; by_cases h : p.2 ∈ Nᶜ <;> simp [r_clean, h]]
    exact ((hr_prog S).mono (MeasurableSpace.prod_mono le_rfl (hle S))).indicator
      (MeasurableSet.univ.prod
        (ℱ.measurableSet_ambientNullAugmentation_of_null P S hN_meas hN_null).compl)
  have hr_clean_int (ω : Ω) (S : ℝ≥0) : IntegrableOn (fun s ↦ r_clean s ω) (Iic S) nnvolume := by
    by_cases hω : ω ∈ Nᶜ
    · simpa only [r_clean, indicator_of_mem hω] using (not_not.mp fun hc' ↦ hω (hN_sub hc')) S
    · simp only [r_clean, indicator_of_notMem hω]; exact integrableOn_zero
  have hdisc_clean_cont (ω : Ω) : Continuous (fun s ↦ disc r_clean s ω) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (continuousOn_disc (hr_clean_int ω (s + 1))).continuousAt
        (Filter.mem_of_superset (isOpen_Iio.mem_nhds (lt_add_of_pos_right s zero_lt_one))
          fun _ hu ↦ ⟨zero_le, hu.out.le⟩)
  let H_clean s ω := disc r_clean s ω * deriv f (R s ω)
  have hHclean_sa : StronglyAdapted 𝒢 H_clean := fun s ↦ by
    let : MeasurableSpace Ω := 𝒢 s
    exact ((isStronglyPredictable_disc hr_clean_prog).stronglyAdapted s).mul
      (hdf.measurable.comp ((hR_sa s).mono (hle s)).measurable).stronglyMeasurable
  have hHclean_cad (ω : Ω) := cadlagMul (hdisc_clean_cont ω) hdf (hR_cad ω)
  let H_tgt s ω := disc r s ω * deriv f (leftLimProcess R s ω) * σ s ω
  have hHtgt_loc :=
    locallyBrownianIntegrable_disc_mul_leftLim_comp hf1 hr_prog hr_int hR_sa hR_cad hσ
  have hHclean_eq :
      hW'.localItoIntegral (fun s ω' ↦ leftLimProcess H_clean s ω' * σ s ω') ≡ᵐ[P]
        hW.localItoIntegral H_tgt := by
    refine (hW'.localItoIntegral_congr_indist hc
      (locallyBrownianIntegrable_leftLimProcess_mul hHclean_sa hHclean_cad hσ')
      (locallyBrownianIntegrable_mono hle hHtgt_loc).isStronglyPredictable fun S ↦ ?_).trans
      (hW.localItoIntegral_ambientNullAugmentation_indist hc hHtgt_loc)
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hωN; refine .of_forall fun s ↦ ?_
    have hr_eq : ∀ u, disc r_clean u ω = disc r u ω := fun u ↦ by
      simp only [disc_apply, r_clean, indicator_of_mem hωN]
    have hll : leftLimProcess H_clean s ω = disc r s ω * deriv f (leftLimProcess R s ω) := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
      · rw [show (0 : ℝ≥0) = ⊥ from rfl, leftLimProcess_bot, leftLimProcess_bot]
        dsimp only [H_clean]; rw [hr_eq]
      · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
        rw [leftLimProcess_apply, leftLimProcess_apply, ← hr_eq s]
        exact leftLim_eq_of_tendsto (((hdisc_clean_cont ω).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).mul
            (hdf.continuousAt.tendsto.comp ((hR_cad ω).tendsto_nhdsLT_leftLim s)))
    change leftLimProcess H_clean s ω * σ s ω =
      disc r s ω * deriv f (leftLimProcess R s ω) * σ s ω
    rw [hll]
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hS := hW'.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag hc hHclean_sa hHclean_cad
    hσ' hπ hmesh
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  have hon_loc (k_loc : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < τ k_loc ω →
      disc r t ω * f (R t ω) - f (R 0 ω) = hW.localItoIntegral H_tgt t ω +
        ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
          disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
        ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
    let σ_k (s : ℝ≥0) ω := if (s : WithTop ℝ≥0) ≤ τ k_loc ω then σ s ω else 0
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ hW'.itoIntegral σ_k s ω)
          (fun s ↦ hW'.itoIntegral σ_k s ω) (fun i ↦ min (uniformNNRealGrid t m i) u))
        atTop (fun ω ↦ ∫ s in Set.Ioc 0 u, (σ_k s ω) ^ 2 ∂nnvolume) := by
      simpa only [itoQuadVar_def] using hW'.tendstoInMeasure_covariationSum_itoIntegral hc
        (hτ_bi k_loc) (fun m ↦ isGridPartition_min hu (hπ m))
        (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
          (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh)
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := hW'.itoIntegral σ_k) (g := fun s ω ↦ (σ_k s ω) ^ 2)
      (hW'.ae_continuous_itoIntegral hc (hτ_bi k_loc))
      (fun _ _ ↦ sq_nonneg _)
      (hτ_bi k_loc).locallyBrownianIntegrable.ae_integrableOn_sq hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [compl_mem_ae_iff.mpr hN_null, hX_cont, hb, hσ.ae_integrableOn_sq, hR, hX, hqv,
      hS_ae, hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
      hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ'
        (hτ_loc.isStoppingTime k_loc) (hτ_bi k_loc),
      hHclean_eq.ae_eq_eval t]
      with ω hωN hcX hbω hσsq hRω hXω ⟨hgω, hqvω⟩ hSω hloc_aug hstop hHeq htτ
    let π' k := uniformNNRealGrid t (φ (ψ k)); have hπ' k := hπ (φ (ψ k))
    have hmesh' : Tendsto (fun k ↦ (partitionMesh (π' k) : ℝ)) atTop (𝓝 0) :=
      hmesh.comp (hφ.comp hψ).tendsto_atTop
    have hr_eq_clean : ∀ s, r_clean s ω = r s ω := fun s ↦ indicator_of_mem hωN _
    have hdisc_eq : ∀ s, disc r_clean s ω = disc r s ω := fun s ↦ by
      simp only [disc_apply, hr_eq_clean]
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω)
      ((intOnIic t).mp (hbω.mono_set (Iic_subset_Iic.mpr ht)))
    have hqv_X : HasPathwiseQuadVarAlong (fun u ↦ X u.toNNReal ω)
        (densityStieltjes (fun _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop (fun k i ↦ (π' k i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn
          t.coe_nonneg hAbv.1 hAbv.2) fun u hu ↦ ?_
      have hu_le : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
      have hst := hstop u.toNNReal
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hu_le).trans htτ.le)] at hst
      dsimp only [Pi.add_apply]; rw [hXω u.toNNReal (hu_le.trans ht), ← hloc_aug u.toNNReal, hst,
        min_eq_left hu_le, intIic]; ring
    have hres := pwItoGrid hf (hr_clean_int ω t) (hdisc_clean_cont ω) hcX
      (hD_mono ω) (hD_cad ω) (hR_cad ω) (fun s hs ↦ hRω s (hs.trans ht))
      (hbω.mono_set (Iic_subset_Iic.mpr ht))
      ((intOnIic t).mpr ((hσsq T).mono_set (Set.Ioc_subset_Ioc_right ht))) hπ' hmesh'
      (fun _ ↦ sq_nonneg _) hgω (fun s hs ↦ by
        dsimp only [σ_k]; split_ifs with h
        · rfl
        · exact False.elim (h ((WithTop.coe_le_coe.mpr hs.2).trans htτ.le)))
      hqv_X (hHeq ▸ hSω) fun k i ↦ by
        have hm1 := (hπ' k).mem_Icc i.castSucc; have hm2 := (hπ' k).mem_Icc i.succ
        rw [hXω _ (hm2.2.trans ht), hXω _ (hm1.2.trans ht), ← hloc_aug _, ← hloc_aug _,
          ← intIicSub ((hπ' k).monotone (Fin.castSucc_le_succ i)) (hm2.2.trans ht) hbω]; ring
    simpa only [hr_eq_clean, hdisc_eq] using hres
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr hon_loc] with ω htop hk
  obtain ⟨k_loc, hk_loc⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hk k_loc hk_loc

/-- **Discounted `C²` Itô formula for `R = X - D`**: for `f ∈ C²(ℝ)`, a continuous Brownian
semimartingale `X`, a monotone càdlàg adapted process `D`, and a strongly progressive discount rate
`r` over a raw filtration `ℱ`, `disc r * f(R)` decomposes simultaneously for all `t ≤ T` into the
discounted stochastic integral of `f'(R_{s-}) σ`, the discounted drift–Itô–discounting Lebesgue
integral, the continuous-part Stieltjes integral `- ∫ disc r * f'(R) dD^c`, and the exact
countable jump sum `∑_{0 < s ≤ t} disc r_s (f(R_s) - f(R_{s-}))`. -/
theorem
TauCeti.Probability.IsFilteredPreBrownianReal.discounted_ito_formula_contDiff_sub_monotoneCadlag
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R r σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, disc r t ω * f (R t ω) - f (R 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') t ω +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  let M_proc t ω :=
    hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') t ω
  let g_leb s ω := disc r s ω * (deriv f (R s ω) * b s ω + (1 / 2) * deriv (deriv f) (R s ω) *
    (σ s ω) ^ 2 - r s ω * f (R s ω))
  let g_st s ω := {u | D u ω = Function.leftLim (fun v ↦ D v ω) u}.indicator
    (fun u ↦ disc r u ω * deriv f (R u ω)) s
  let j_proc s ω := disc r s ω * (f (R s ω) - f (leftLimProcess R s ω))
  let μ_D ω := (stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure
  have hg_st_eq (t : ℝ≥0) (ω : Ω) : ∫ s in Set.Ioc 0 t, g_st s ω ∂μ_D ω =
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂μ_D ω := by
    rw [show {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s} =
        Set.Ioc 0 t ∩ {u | D u ω = Function.leftLim (fun v ↦ D v ω) u} from rfl,
      setIntegral_indicator
        (measurableSet_eq_fun (measurable_of_isRightContinuous (hD_cad ω).isRightContinuous)
          (measurable_leftLim_of_isCadlag (hD_cad ω)))]
  have hL_rc : ∀ᵐ ω ∂P,
      ∀ t < T, ContinuousWithinAt (fun s ↦ disc r s ω * f (R s ω) - f (R 0 ω)) (Ici t) t := by
    filter_upwards [hr_int] with ω hrω t htT
    have hdt : ContinuousWithinAt (fun s ↦ disc r s ω) (Ici t) t :=
      ((continuousOn_disc (hrω T)).continuousWithinAt ⟨zero_le, htT.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, htT, fun _ hs ↦ ⟨zero_le.trans hs.2, hs.1.le⟩⟩)
    exact (hdt.mul (hf1.continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_Ioi_iff_Ici.mp ((hR_cad ω).isRightContinuous t)))).sub
        continuousWithinAt_const
  have hg_leb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g_leb s ω) (Iic T) nnvolume := by
    filter_upwards [hr_int, hb, hσ.ae_integrableOn_sq] with ω hrω hbω hσsq
    obtain ⟨h1, h2, h3, -⟩ := pwItoInt hf (hrω T) (hR_cad ω) hbω
      ((intOnIic T).mpr (hσsq T)) (hD_mono ω) (hD_cad ω)
    exact ((h1.add h2).sub h3).congr_fun
      (fun s _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply, g_leb]; ring) measurableSet_Iic
  have hg_st : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g_st s ω) (Set.Ioc 0 T) (μ_D ω) := by
    filter_upwards [hr_int] with ω hrω
    obtain ⟨-, -, -, h4⟩ := pwItoInt hf (hrω T) (hR_cad ω)
      integrableOn_zero integrableOn_zero (hD_mono ω) (hD_cad ω)
    exact h4.indicator (measurableSet_eq_fun (measurable_of_isRightContinuous
      (hD_cad ω).isRightContinuous) (measurable_leftLim_of_isCadlag (hD_cad ω)))
  have hj_sum : ∀ᵐ ω ∂P, Summable (fun s : Set.Ioc (0 : ℝ≥0) T ↦ ‖j_proc s.1 ω‖) := by
    filter_upwards [hr_int, hX_cont, hR] with ω hrω hcX hRω
    exact pwItoJumpSum hf (hrω T) hcX (hD_mono ω) (hD_cad ω) (hR_cad ω) hRω
  have hM_cont := hW.ae_continuous_localItoIntegral hc
    (locallyBrownianIntegrable_disc_mul_leftLim_comp hf1 hr_prog hr_int hR_sa hR_cad hσ)
  have hfix (t : ℝ≥0) (ht : t ≤ T) := (ae_fixed_time_discounted_ito hW hc hf hX_cont hD_mono hD_cad
    hR_sa hR_cad hr_prog hr_int hσ hb hR hX ht).mono fun ω hω ↦ by
      dsimp only at hω; rwa [← hg_st_eq t ω] at hω
  filter_upwards [ae_forall_Iic_discounted_ito (L := fun t ω ↦ disc r t ω * f (R t ω) - f (R 0 ω))
    (M := M_proc) (g_leb := g_leb) (g_st := g_st) (j := j_proc) hL_rc hM_cont hg_leb hD_mono hD_cad
    hg_st hj_sum hfix] with ω hω t ht
  rw [← hg_st_eq t ω]; exact hω t ht

/-- Horizon-truncated discounted `C²` Itô formula for `R = X - D`, requiring pathwise
integrability of `r` only on `Iic T` and truncating the Brownian Itô integrand by
`(Iic T).indicator`. -/
theorem
TauCeti.Probability.IsFilteredPreBrownianReal.discounted_ito_formula_contDiff_sub_monotoneCadlag_Iic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R r σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ r s ω) (Iic T) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, disc r t ω * f (R t ω) - f (R 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') s) t ω +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  classical
  let r_T s ω := (Iic T).indicator (fun u ↦ r u ω) s
  have hr_T_prog : IsStronglyProgressive ℱ r_T := fun S ↦ by
    let : MeasurableSpace Ω := ℱ S
    rw [show (fun p : Iic S × Ω ↦ r_T p.1 p.2) =
        {p : Iic S × Ω | p.1.1 ≤ T}.indicator (fun p : Iic S × Ω ↦ r p.1 p.2) by
      ext p; by_cases h : p.1.1 ≤ T <;> simp [r_T, h]]
    exact (hr_prog S).indicator ((measurable_subtype_coe.comp measurable_fst) measurableSet_Iic)
  have hr_T_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r_T s ω) (Iic S) nnvolume :=
    hr_int.mono fun ω hω S ↦ (integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet).mpr
      (hω.mono_set Set.inter_subset_left)
  have hdisc_T {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) : disc r_T s ω = disc r s ω := by
    simp only [disc_apply]; congr 2; exact setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
      dsimp only [r_T]; rw [indicator_of_mem (show u ∈ Iic T from hu.trans hs)]
  have h1 := hW.discounted_ito_formula_contDiff_sub_monotoneCadlag hc hf hX_cont hD_mono hD_cad
    hR_sa hR_cad hr_T_prog hr_T_int hσ hb hR hX
  let H₁ s ω' := disc r_T s ω' * deriv f (leftLimProcess R s ω') * σ s ω'
  let H₂ s ω' :=
    (Iic T).indicator (fun _ ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') s
  have hH₁ := locallyBrownianIntegrable_disc_mul_leftLim_comp (hf.of_le (by norm_num)) hr_T_prog
    hr_T_int hR_sa hR_cad hσ
  have hIic_pred : MeasurableSet[ℱ.predictable] (Iic T ×ˢ (Set.univ : Set Ω)) := by
    rw [show (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) by
      ext ⟨s, _⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  have hH₂ : LocallyBrownianIntegrable ℱ P H₂ := by
    have hsm : IsStronglyPredictable ℱ H₂ := by
      have heq :
          Function.uncurry H₂ = (Iic T ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H₁) := by
        ext ⟨s, ω⟩; dsimp only [H₂, H₁]; by_cases hs : s ≤ T
        · rw [Function.uncurry_apply_pair, indicator_of_mem (show s ∈ Iic T from hs),
            indicator_of_mem (show (s, ω) ∈ Iic T ×ˢ Set.univ from ⟨hs, trivial⟩),
            Function.uncurry_apply_pair, hdisc_T hs]
        · rw [Function.uncurry_apply_pair, indicator_of_notMem (show s ∉ Iic T from hs),
            indicator_of_notMem (show (s, ω) ∉ Iic T ×ˢ Set.univ from fun h ↦ hs h.1)]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry H₂); rw [heq]
      exact hH₁.isStronglyPredictable.indicator hIic_pred
    refine ⟨hsm, hH₁.ae_memLp.mono fun ω hmem S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hmem' : MemLp (fun s ↦ H₁ s ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hmem S
    refine hmem'.mono ((hsm.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    by_cases hs : s ≤ T
    · dsimp only [H₂, H₁]; rw [indicator_of_mem (show s ∈ Iic T from hs), hdisc_T hs]
    · dsimp only [H₂]; rw [indicator_of_notMem (show s ∉ Iic T from hs), norm_zero]
      exact norm_nonneg _
  have hloc_pt (t : ℝ≥0) (ht : t ≤ T) :
      hW.localItoIntegral H₁ t =ᵐ[P] hW.localItoIntegral H₂ t := by
    filter_upwards [(hW.localItoIntegral_sub_indist hc hH₁ hH₂).ae_eq_eval t,
      hW.localItoIntegral_eq_zero_on_event_ae hc (hH₁.sub hH₂) t] with ω hsub hz
    have h0 := hz fun s hs ↦ by
      dsimp only [H₁, H₂, Pi.sub_apply]
      rw [indicator_of_mem (show s ∈ Iic T from hs.2.trans ht), hdisc_T (hs.2.trans ht), sub_self]
    dsimp only [Pi.sub_apply] at hsub; linarith
  have hloc_all := ae_forall_Iic_of_rat_and_T
    ((hW.ae_continuous_localItoIntegral hc hH₁).mono fun _ h ↦ h.continuousOn)
    ((hW.ae_continuous_localItoIntegral hc hH₂).mono fun _ h ↦ h.continuousOn)
    (hloc_pt T le_rfl) (hloc_pt 0 zero_le) fun q hq ↦ hloc_pt ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [h1, hloc_all] with ω hω hlocω t ht
  have heq := hω t ht; rw [hdisc_T ht ω, hlocω t ht] at heq; refine heq.trans ?_
  have hleb_eq : ∫ s in Iic t, disc r_T s ω * (deriv f (R s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r_T s ω * f (R s ω)) ∂nnvolume =
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
      dsimp only [r_T]
      rw [hdisc_T (hs.trans ht), indicator_of_mem (show s ∈ Iic T from hs.trans ht)]
  have hst_eq : ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r_T s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure =
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure :=
    setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_eq_fun
      (measurable_of_isRightContinuous (hD_cad ω).isRightContinuous)
      (measurable_leftLim_of_isCadlag (hD_cad ω)))) fun s hs ↦ by rw [hdisc_T (hs.1.2.trans ht)]
  have hj_eq : ∑' s : Set.Ioc (0 : ℝ≥0) t,
        disc r_T s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) =
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) :=
    tsum_congr fun s ↦ by rw [hdisc_T (s.2.2.trans ht)]
  rw [hleb_eq, hst_eq, hj_eq]

end DiscountedContDiffIto

section Witnesses

private def stepHalf (t : ℝ≥0) : ℝ := (t : ℝ) + if (1 / 2 : ℝ≥0) ≤ t then (1 : ℝ) else 0

private lemma monotone_stepHalf : Monotone stepHalf := fun a b hab ↦ add_le_add
  (NNReal.coe_le_coe.mpr hab) (by
    by_cases ha : (1 / 2 : ℝ≥0) ≤ a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
    · rw [ite_eq_right ha]; split_ifs <;> norm_num)

private lemma tendsto_stepHalf_left (s : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ if (1 / 2 : ℝ≥0) ≤ t then (1 : ℝ) else 0) (𝓝[<] s)
      (𝓝 (if (1 / 2 : ℝ≥0) < s then (1 : ℝ) else 0)) := by
  by_cases hs : (1 / 2 : ℝ≥0) < s
  · have hmem : ∀ᶠ t : ℝ≥0 in 𝓝[<] s, (1 / 2 : ℝ≥0) < t := nhdsWithin_le_nhds (Ioi_mem_nhds hs)
    exact tendsto_const_nhds.congr' (hmem.mono fun t ht ↦ by
      dsimp only; rw [ite_eq_left hs, ite_eq_left ht.le])
  · have hmem : ∀ᶠ t : ℝ≥0 in 𝓝[<] s, t < s := self_mem_nhdsWithin
    exact tendsto_const_nhds.congr' (hmem.mono fun t ht ↦ by
      dsimp only
      rw [ite_eq_right hs, ite_eq_right fun h : (1 / 2 : ℝ≥0) ≤ t ↦ hs (h.trans_lt ht)])

private lemma isCadlag_stepHalf : IsCadlag stepHalf := by
  refine ⟨fun t ↦ NNReal.continuous_coe.continuousAt.continuousWithinAt.add ?_, fun t ↦
    ⟨_, (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_stepHalf_left t)⟩⟩
  by_cases ht : (1 / 2 : ℝ≥0) ≤ t
  · exact continuousWithinAt_const.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ (hs : t < _) ↦ ite_eq_left (ht.trans hs.le))
      (ite_eq_left ht)
  · exact continuousWithinAt_const.congr_of_eventuallyEq (Filter.Eventually.mono
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge ht)))
      fun _ (hs : _ < 1 / 2) ↦ ite_eq_right hs.not_ge) (ite_eq_right ht)

private lemma leftLim_stepHalf (s : ℝ≥0) (hs : 0 < s) :
    Function.leftLim stepHalf s = (s : ℝ) + if (1 / 2 : ℝ≥0) < s then (1 : ℝ) else 0 :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  leftLim_eq_of_tendsto ((NNReal.continuous_coe.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).add (tendsto_stepHalf_left s))

private abbrev wΩ := ℕ → C(unitInterval, ℝ)

private abbrev w1 : ℝ≥0 → wΩ → ℝ := 1

private lemma wHm (t : ℝ≥0) : StronglyMeasurable (gluedWienerProcess t) :=
  (measurable_gluedWienerProcess t).stronglyMeasurable

private def wℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace wΩ) :=
  Filtration.natural gluedWienerProcess wHm

private lemma wH : IsFilteredPreBrownianReal wℱ gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural wHm

private def wX (t : ℝ≥0) (ω : wΩ) : ℝ := gluedWienerProcess t ω + t

private def wD (t : ℝ≥0) (_ : wΩ) : ℝ := stepHalf t

private def wR (t : ℝ≥0) (ω : wΩ) : ℝ := wX t ω - wD t ω

private lemma wD_mono : ∀ ω, Monotone (fun t ↦ wD t ω) := fun _ ↦ monotone_stepHalf

private lemma wD_cad : ∀ ω, IsCadlag (fun t ↦ wD t ω) := fun _ ↦ isCadlag_stepHalf

private abbrev wg (ω : wΩ) := stieltjesOfCadlagMono (fun t ↦ wD t ω) (wD_mono ω) (wD_cad ω)

private abbrev wC (ω : wΩ) : Set ℝ≥0 :=
  {s ∈ Set.Ioc 0 (1 : ℝ≥0) | wD s ω = Function.leftLim (fun u ↦ wD u ω) s}

private lemma wX_cont (ω : wΩ) : Continuous (fun t ↦ wX t ω) :=
  (continuous_gluedWienerProcess ω).add NNReal.continuous_coe

private lemma wR_sa : StronglyAdapted wℱ wR := fun t ↦
  ((Filtration.stronglyAdapted_natural wHm t).add stronglyMeasurable_const).sub
    stronglyMeasurable_const

private lemma wR_cad (ω : wΩ) : IsCadlag (fun t ↦ wR t ω) := (wX_cont ω).isCadlag.sub (wD_cad ω)

private lemma w_nontrivial : Nontrivial wΩ := ⟨⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
  fun h ↦ zero_ne_one (congrArg (fun g : wΩ ↦ g 0 0) h)⟩⟩

private lemma w_σ_int : LocallyBrownianIntegrable wℱ stdWienerInfinitePi 1 :=
  ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
    ⟨stronglyMeasurable_const, memLp_const 1⟩).locallyBrownianIntegrable

private lemma w_disc_val (s : ℝ≥0) (ω : wΩ) : disc w1 s ω = Real.exp (-(s : ℝ)) := by
  rw [disc_apply, intIic, intIocEq zero_le]; simp

private lemma wD_jump (s : ℝ≥0) (hs : 0 < s) (ω : wΩ) :
    wD s ω - Function.leftLim (fun u ↦ wD u ω) s = if s = 1 / 2 then (1 : ℝ) else 0 := by
  dsimp only [wD]; rw [leftLim_stepHalf s hs]; dsimp only [stepHalf]
  rcases eq_or_ne s (1 / 2) with rfl | hne
  · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; ring
  · rw [ite_eq_right hne]; by_cases h1 : (1 / 2 : ℝ≥0) ≤ s
    · rw [ite_eq_left h1, ite_eq_left (lt_of_le_of_ne h1 hne.symm)]; ring
    · rw [ite_eq_right h1, ite_eq_right fun h : (1 / 2 : ℝ≥0) < s ↦ h1 h.le]; ring

private lemma wR_eq (s : ℝ≥0) (ω : wΩ) :
    wR s ω = gluedWienerProcess s ω - if (1 / 2 : ℝ≥0) ≤ s then (1 : ℝ) else 0 := by
  dsimp only [wR, wX, wD, stepHalf]; ring

private lemma wR_ll (ω : wΩ) (s : ℝ≥0) (hs : 0 < s) :
    leftLimProcess wR s ω = gluedWienerProcess s ω - if (1 / 2 : ℝ≥0) < s then (1 : ℝ) else 0 := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩; rw [leftLimProcess_apply]
  have hsub := ((wX_cont ω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
    (isCadlag_stepHalf.tendsto_nhdsLT_leftLim s)
  rw [leftLim_stepHalf s hs] at hsub; exact (leftLim_eq_of_tendsto hsub).trans (by dsimp [wX]; ring)

private lemma w_r_int (ω : wΩ) (S : ℝ≥0) : IntegrableOn (fun s ↦ w1 s ω) (Iic S) nnvolume := by
  rw [intOnIic]; exact integrableOn_const (C := (1 : ℝ)) (by simp)

private lemma w_ito_eq : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ≤ (1 : ℝ≥0),
    wX t ω = wX 0 ω + wH.localItoIntegral 1 t ω + ∫ s in Iic t, w1 s ω ∂nnvolume := by
  filter_upwards [wH.localItoIntegral_one_indist (.of_forall continuous_gluedWienerProcess)]
    with ω h1 t _
  have hI : ∫ s in Iic t, w1 s ω ∂nnvolume = (t : ℝ) := by
    rw [intIic, intIocEq zero_le]; simp
  dsimp only [wX]; rw [gluedWienerProcess_zero, NNReal.coe_zero, add_zero, zero_add, h1 t, hI]

private lemma w_tsum_jump_single (ω : wΩ) (φ : ℝ≥0 → ℝ) :
    ∑' s : Set.Ioc (0 : ℝ≥0) 1, φ s.1 * (wD s.1 ω - Function.leftLim (fun u ↦ wD u ω) s.1) =
      φ (1 / 2) := by
  let s0 : Set.Ioc (0 : ℝ≥0) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [tsum_eq_single s0 fun s hs ↦ by
    rw [wD_jump s.1 s.2.1 ω, ite_eq_right (fun heq ↦ hs (Subtype.ext heq)), mul_zero],
    wD_jump s0.1 s0.2.1 ω, ite_eq_left rfl, mul_one]

private lemma w_jump_tsum (ω : wΩ) :
    ∑' s : Set.Ioc (0 : ℝ≥0) 1,
        disc w1 s.1 ω * (Real.exp (wR s.1 ω) - Real.exp (leftLimProcess wR s.1 ω)) =
      Real.exp (-(1 / 2 : ℝ)) * (Real.exp (gluedWienerProcess (1 / 2) ω - 1) -
        Real.exp (gluedWienerProcess (1 / 2) ω)) := by
  let s0 : Set.Ioc (0 : ℝ≥0) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [tsum_eq_single s0 fun s hs ↦ ?_]
  · rw [w_disc_val, wR_ll ω s0.1 s0.2.1, wR_eq, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _),
      sub_zero]; simp [s0]
  · have hne : s.1 ≠ 1 / 2 := fun heq ↦ hs (Subtype.ext heq)
    rw [wR_ll ω s.1 s.2.1, wR_eq]; by_cases h1 : (1 / 2 : ℝ≥0) ≤ s.1
    · rw [ite_eq_left h1, ite_eq_left (lt_of_le_of_ne h1 hne.symm), sub_self, mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h : (1 / 2 : ℝ≥0) < s.1 ↦ h1 h.le), sub_self, mul_zero]

private lemma w_neg_jump (ω : wΩ) :
    Real.exp (-(1 / 2 : ℝ)) * (Real.exp (gluedWienerProcess (1 / 2) ω - 1) -
      Real.exp (gluedWienerProcess (1 / 2) ω)) < 0 :=
  mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))

private lemma w_hito : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ≤ (1 : ℝ≥0),
    disc w1 t ω * Real.exp (wR t ω) - Real.exp (wR 0 ω) =
      wH.localItoIntegral
        (fun s ω' ↦ disc w1 s ω' * deriv Real.exp (leftLimProcess wR s ω') * w1 s ω') t ω +
      ∫ s in Iic t, disc w1 s ω * (deriv Real.exp (wR s ω) * w1 s ω +
        (1 / 2) * deriv (deriv Real.exp) (wR s ω) * (w1 s ω) ^ 2 -
        w1 s ω * Real.exp (wR s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | wD s ω = Function.leftLim (fun u ↦ wD u ω) s},
        disc w1 s ω * deriv Real.exp (wR s ω) ∂(wg ω).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t,
        disc w1 s.1 ω * (Real.exp (wR s.1 ω) - Real.exp (leftLimProcess wR s.1 ω)) :=
  wH.discounted_ito_formula_contDiff_sub_monotoneCadlag (.of_forall continuous_gluedWienerProcess)
    Real.contDiff_exp (.of_forall wX_cont) wD_mono wD_cad wR_sa wR_cad
    (fun _ ↦ stronglyMeasurable_const) (.of_forall w_r_int) w_σ_int
    (.of_forall fun ω ↦ w_r_int ω 1) (.of_forall fun _ _ _ ↦ rfl) w_ito_eq

/-- **Domain-authentic Wiener-space witness for
`discounted_ito_formula_contDiff_sub_monotoneCadlag`**:
on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, `gluedWienerProcess t ω + t` minus
`t + 1_{t ≥ 1/2}` satisfies all hypotheses and conclusions with `f = Real.exp`, `r = σ = b = 1`,
`T = 1`, strict discounting `disc r 1 ω < 1`, strictly positive continuous-part Stieltjes integral,
and strictly negative jump correction. -/
theorem ProbabilityTheory.exists_discounted_ito_sub_monotoneCadlag_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W X D R r σ b : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (T : ℝ≥0)
      (hW : IsFilteredPreBrownianReal ℱ W P) (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω))
      (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω)),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ ContDiff ℝ 2 f ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧ StronglyAdapted ℱ R ∧
      (∀ ω, IsCadlag (fun t ↦ R t ω)) ∧ IsStronglyProgressive ℱ r ∧
      (∀ ω S, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume) ∧
      LocallyBrownianIntegrable ℱ P σ ∧ (∀ ω, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume) ∧
      (∀ ω t, R t ω = X t ω - D t ω) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) ∧
      (∀ ω, disc r T ω < 1) ∧
      (∀ ω, 0 < ∫ s in {s ∈ Set.Ioc 0 T | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω)
          ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure) ∧
      (∀ ω, (∑' s : Set.Ioc (0 : ℝ≥0) T,
        disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω))) < 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, disc r t ω * f (R t ω) - f (R 0 ω) =
        hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω')
          t ω +
        ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
          disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
        ∑' s : Set.Ioc (0 : ℝ≥0) t,
          disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω))) := by
  refine ⟨wΩ, inferInstance, stdWienerInfinitePi, inferInstance, wℱ, gluedWienerProcess, wX, wD,
    wR, 1, 1, 1, Real.exp, 1, wH, wD_mono, wD_cad, w_nontrivial, continuous_gluedWienerProcess,
    Real.contDiff_exp, wX_cont, wR_sa, wR_cad, (fun _ ↦ stronglyMeasurable_const), w_r_int,
    w_σ_int, fun ω ↦ w_r_int ω 1, fun _ _ ↦ rfl, w_ito_eq,
    fun ω ↦ by rw [w_disc_val 1 ω, NNReal.coe_one, Real.exp_lt_one_iff]; norm_num,
    fun ω ↦ ?_, fun ω ↦ (w_jump_tsum ω).symm ▸ w_neg_jump ω, w_hito⟩
  let Q : Set ℝ≥0 := Set.Ioc 0 (1 / 4 : ℝ≥0)
  have hQ1 : (1 / 4 : ℝ≥0) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hQ_lt : (1 / 4 : ℝ≥0) < 1 / 2 := by exact_mod_cast (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hQT : Q ⊆ wC ω := fun s hs ↦ ⟨⟨hs.1, hs.2.trans hQ1⟩, sub_eq_zero.mp (by
    rw [wD_jump s hs.1 ω, ite_eq_right (ne_of_lt (hs.2.trans_lt hQ_lt))])⟩
  obtain ⟨MR, _, hMR⟩ := exists_abs_le_on_Icc_of_isCadlag (wR_cad ω) 1
  let c₀ : ℝ := Real.exp (-1) * Real.exp (-MR)
  have hφ_int : IntegrableOn (fun s ↦ disc w1 s ω * deriv Real.exp (wR s ω)) (wC ω)
      (wg ω).measure := ((pwItoInt Real.contDiff_exp (w_r_int ω 1)
    (wR_cad ω) (w_r_int ω 1) (w_r_int ω 1) (wD_mono ω) (wD_cad ω)).2.2.2).mono_set fun _ h ↦ h.1
  have hgQ : (wg ω).measure Q = ENNReal.ofReal (1 / 4) := by
    rw [(wg ω).measure_Ioc, stieltjesOfCadlagMono_apply, stieltjesOfCadlagMono_apply]
    dsimp [wD, stepHalf]
    rw [ite_eq_right (by exact_mod_cast (by norm_num : ¬(1 / 2 : ℝ) ≤ 1 / 4)),
      ite_eq_right (by exact_mod_cast (by norm_num : ¬(1 / 2 : ℝ) ≤ 0))]; norm_num
  have hle := setIntegral_mono_on (integrableOn_const (C := c₀)
    (by rw [hgQ]; exact ENNReal.ofReal_ne_top)) (hφ_int.mono_set hQT) measurableSet_Ioc
      fun s hs ↦ by
    rw [w_disc_val, Real.deriv_exp]
    have hs1 : (s : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hs.2.trans hQ1)
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (abs_le.mp (hMR s ⟨hs.1.le, hs.2.trans hQ1⟩)).1)
      (Real.exp_pos _).le (Real.exp_pos _).le
  rw [setIntegral_const, smul_eq_mul, Measure.real, hgQ, ENNReal.toReal_ofReal (by norm_num),
    mul_comm] at hle
  have hge_C := setIntegral_mono_set hφ_int (.of_forall fun s ↦ mul_nonneg (disc_pos _ _ _).le
    (by rw [Real.deriv_exp]; positivity)) (.of_forall hQT)
  have hc₀ : 0 < c₀ := by positivity
  exact ((mul_pos hc₀ (by norm_num)).trans_le hle).trans_le hge_C

/-- **Jump-correction separation witness on Wiener space**: with `D t _ = t + 1_{t ≥ 1/2}` and
`f = Real.exp`, the true discounted càdlàg Itô identity holds `stdWienerInfinitePi`-a.e., while
omitting the jump sum, replacing the continuous-locus integral + jump sum by `- ∫_{(0, T]} disc r *
f'(R) dD`, or replacing them by `- ∫_{(0, T]} disc r * f'(R_{s-}) dD` all strictly fail a.e. -/
theorem ProbabilityTheory.exists_discounted_ito_jump_correction_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W D R r σ b : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (T : ℝ≥0)
      (hW : IsFilteredPreBrownianReal ℱ W P) (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω))
      (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω)),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ ContDiff ℝ 2 f ∧
      StronglyAdapted ℱ R ∧ (∀ ω, IsCadlag (fun t ↦ R t ω)) ∧
      (∀ᵐ ω ∂P, disc r T ω * f (R T ω) - f (R 0 ω) =
        hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω')
          T ω +
        ∫ s in Iic T, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 T | D s ω = Function.leftLim (fun u ↦ D u ω) s},
          disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
        ∑' s : Set.Ioc (0 : ℝ≥0) T,
          disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω))) ∧
      (∀ᵐ ω ∂P, disc r T ω * f (R T ω) - f (R 0 ω) ≠
        hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω')
          T ω +
        ∫ s in Iic T, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 T | D s ω = Function.leftLim (fun u ↦ D u ω) s},
          disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure) ∧
      (∀ᵐ ω ∂P, disc r T ω * f (R T ω) - f (R 0 ω) ≠
        hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω')
          T ω +
        ∫ s in Iic T, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in Set.Ioc 0 T, disc r s ω * deriv f (R s ω)
          ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure) ∧
      (∀ᵐ ω ∂P, disc r T ω * f (R T ω) - f (R 0 ω) ≠
        hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω')
          T ω +
        ∫ s in Iic T, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in Set.Ioc 0 T, disc r s ω * deriv f (leftLimProcess R s ω)
          ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure) := by
  refine ⟨wΩ, inferInstance, stdWienerInfinitePi, inferInstance, wℱ, gluedWienerProcess, wD,
    wR, 1, 1, 1, Real.exp, 1, wH, wD_mono, wD_cad, w_nontrivial, continuous_gluedWienerProcess,
    Real.contDiff_exp, wR_sa, wR_cad, w_hito.mono fun ω hω ↦ hω 1 le_rfl,
    w_hito.mono fun ω hω heq ↦ ?_, w_hito.mono fun ω hω heq ↦ ?_, w_hito.mono fun ω hω heq ↦ ?_⟩
  · have h1 := hω 1 le_rfl; rw [w_jump_tsum ω] at h1; linarith [w_neg_jump ω]
  · have h1 := hω 1 le_rfl; rw [w_jump_tsum ω] at h1
    have hφR := (pwItoInt Real.contDiff_exp (w_r_int ω 1) (wR_cad ω)
      (w_r_int ω 1) (w_r_int ω 1) (wD_mono ω) (wD_cad ω)).2.2.2
    have htotR : ∫ s in Set.Ioc 0 (1 : ℝ≥0), disc w1 s ω * deriv Real.exp (wR s ω)
        ∂(wg ω).measure = (∫ s in wC ω, disc w1 s ω * deriv Real.exp (wR s ω) ∂(wg ω).measure) +
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (gluedWienerProcess (1 / 2) ω - 1) := by
      rw [integral_stieltjes_sub_jump_tsum (wD_mono ω) (wD_cad ω) 1 hφR,
        w_tsum_jump_single ω (fun s ↦ disc w1 s ω * deriv Real.exp (wR s ω)),
        w_disc_val, Real.deriv_exp, wR_eq, ite_eq_left le_rfl]
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [htotR] at heq; set y := gluedWienerProcess (1 / 2) ω
    have h4 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    have hmul : Real.exp (-(1 / 2 : ℝ)) * (2 * Real.exp (y - 1) - Real.exp y) = 0 := by linarith
    have h5 : Real.exp y = 2 * Real.exp (y - 1) := by
      linarith [(mul_eq_zero.mp hmul).resolve_left (Real.exp_pos _).ne']
    have h6 : Real.exp y = Real.exp (y - 1) * Real.exp 1 := by rw [← Real.exp_add, sub_add_cancel]
    nlinarith [Real.exp_pos (y - 1)]
  · have h1 := hω 1 le_rfl; rw [w_jump_tsum ω] at h1
    obtain ⟨MR, _, -, hMRll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag (wR_cad ω) 1
    have hfin : (wg ω).measure (Set.Ioc 0 1) ≠ ∞ := by
      rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
    have hφL : IntegrableOn (fun s ↦ disc w1 s ω * deriv Real.exp (leftLimProcess wR s ω))
        (Set.Ioc 0 1) (wg ω).measure :=
      (intOnDiscMul (w_r_int ω 1) measurableSet_Ioc (fun _ hs ↦ ⟨hs.1.le, hs.2⟩)
        Real.continuous_exp (measurable_leftLim_of_isCadlag (wR_cad ω)) (M := MR)
        (fun s hs ↦ hMRll s hs) (integrableOn_const (C := (1 : ℝ)) hfin)).congr_fun
        (fun s _ ↦ by simp [Real.deriv_exp]) measurableSet_Ioc
    have hC_eq : ∫ s in wC ω, disc w1 s ω * deriv Real.exp (leftLimProcess wR s ω) ∂(wg ω).measure =
        ∫ s in wC ω, disc w1 s ω * deriv Real.exp (wR s ω) ∂(wg ω).measure :=
      setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_eq_fun
        (measurable_of_isRightContinuous (wD_cad ω).isRightContinuous)
        (measurable_leftLim_of_isCadlag (wD_cad ω)))) fun s hs ↦ by
        have hne : s ≠ 1 / 2 := fun h ↦ by
          have h' := wD_jump s hs.1.1 ω
          rw [hs.2, sub_self, h, ite_eq_left rfl] at h'; norm_num at h'
        rw [wR_ll ω s hs.1.1, wR_eq]; by_cases h' : (1 / 2 : ℝ≥0) ≤ s
        · rw [ite_eq_left h', ite_eq_left (lt_of_le_of_ne h' hne.symm)]
        · rw [ite_eq_right h', ite_eq_right (fun hlt : (1 / 2 : ℝ≥0) < s ↦ h' hlt.le)]
    have htotL : ∫ s in Set.Ioc 0 (1 : ℝ≥0),
        disc w1 s ω * deriv Real.exp (leftLimProcess wR s ω) ∂(wg ω).measure =
        (∫ s in wC ω, disc w1 s ω * deriv Real.exp (wR s ω) ∂(wg ω).measure) +
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (gluedWienerProcess (1 / 2) ω) := by
      rw [integral_stieltjes_sub_jump_tsum (wD_mono ω) (wD_cad ω) 1 hφL, hC_eq,
        w_tsum_jump_single ω (fun s ↦ disc w1 s ω * deriv Real.exp (leftLimProcess wR s ω)),
        w_disc_val, Real.deriv_exp, wR_ll ω (1 / 2) (by norm_num), ite_eq_right (lt_irrefl _)]
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
    rw [htotL] at heq
    have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) * Real.exp (gluedWienerProcess (1 / 2) ω - 1) := by
      positivity
    linarith

end Witnesses

end
end
