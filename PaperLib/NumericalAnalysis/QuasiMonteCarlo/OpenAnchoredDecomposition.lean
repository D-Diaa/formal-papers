module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.AnchoredDecomposition

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Open-Domain Mixed Smoothness and Anchored Decompositions on Sub-Cube Domains

This module defines open- and sub-cube-domain mixed `C^α` smoothness `QMC.IsMixedSmoothOn`,
establishes closure and smoothness transfer (`QMC.isMixedSmoothOn_mono`,
`QMC.isMixedSmoothOn_const`, `QMC.isMixedSmoothOn_of_isMixedSmooth`,
`QMC.isMixedSmoothOn_of_contDiffOn`), proves the multidimensional anchored Fundamental Theorem of
Calculus on coordinate interval boxes and open cubes
(`QMC.eq_anchoredExtension_of_isMixedSmoothOn_box`,
`QMC.eq_anchoredExtension_of_isMixedSmoothOn_pi_Ioo`,
`QMC.eq_anchoredExtension_of_isMixedSmoothOn`, `QMC.eq_anchoredExtension_of_contDiffOn`), and
exhibits strict separation witnesses (`QMC.exists_isMixedSmoothOn_not_isMixedSmooth`,
`QMC.exists_isMixedSmoothOn_not_contDiffOn`), under standard Lean axioms.

## Main declarations

- `QMC.IsMixedSmoothOn`, `QMC.isMixedSmoothOn_zero_dim`, `QMC.isMixedSmoothOn_zero_dim_trivial`,
  `QMC.isMixedSmoothOn_succ_iff`, `QMC.isMixedSmoothOn_continuousOn_mixedPartialDeriv`,
  `QMC.isMixedSmoothOn_continuousOn`, `QMC.isMixedSmoothOn_hasDerivAt`,
  `QMC.isMixedSmoothOn_slice`, `QMC.isMixedSmoothOn_mono`, `QMC.isMixedSmoothOn_const`:
  open-domain mixed `C^α` smoothness and its structural properties.
- `QMC.isMixedSmooth_of_isMixedSmoothOn_unitCube`, `QMC.isMixedSmoothOn_of_isMixedSmooth`,
  `QMC.isMixedSmoothOn_of_contDiffOn`: comparison between global cube mixed smoothness,
  open-domain mixed smoothness, and `ContDiffOn ℝ ∞`.
- `QMC.eq_anchoredExtension_of_isMixedSmoothOn_box`,
  `QMC.eq_anchoredExtension_of_isMixedSmoothOn_pi_Ioo`,
  `QMC.eq_anchoredExtension_of_isMixedSmoothOn`, `QMC.eq_anchoredExtension_of_contDiffOn`:
  multidimensional anchored Fundamental Theorem of Calculus on coordinate interval boxes and
  open sub-cubes of `[0, 1]^s`.
- `QMC.exists_isMixedSmoothOn_not_isMixedSmooth`,
  `QMC.exists_isMixedSmoothOn_not_contDiffOn`: boundary blow-up and interior cusp witnesses
  separating `IsMixedSmoothOn 1` on `(0, 1)^1` from `IsMixedSmooth 1` and `ContDiffOn ℝ ∞`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators Topology ContDiff

namespace QMC

private lemma isProb_restrict_Icc' :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma ae_ne_restrict_Icc' (a : ℝ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)), x ≠ a :=
  ae_restrict_of_ae (by simp [ae_iff, measure_singleton])

private lemma integrable_smul_of_abs_le_one' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : α → ℝ} {g : α → E}
    (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x • g x) μ := by
  refine hg.norm.mono' (hk_meas.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hk_le x)

private lemma integrable_mul_of_abs_le_one' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k g : α → ℝ} (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x * g x) μ := by
  simpa only [smul_eq_mul] using integrable_smul_of_abs_le_one' hk_meas hk_le hg

private lemma abs_orientedKernel1D_le' (a b x : ℝ) :
    |((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0))| ≤ 1 := by
  split_ifs <;> norm_num

private lemma abs_orientedKernel1D_eq_min_max_of_ne' {a b x : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    |((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0))| =
      if min a b ≤ x ∧ x ≤ max a b then (1 : ℝ) else 0 := by
  rcases le_or_gt a b with hab | hba
  · simp only [min_eq_left hab, max_eq_right hab]
    by_cases hax : a ≤ x
    · by_cases hbx : b < x
      · rw [ite_eq_left hax, ite_eq_left hbx, ite_eq_right (fun h ↦ hbx.not_ge h.2)]; norm_num
      · rw [ite_eq_left hax, ite_eq_right hbx, ite_eq_left ⟨hax, not_lt.mp hbx⟩]; norm_num
    · have hnbx : ¬ b < x := fun hbx ↦ hax (hab.trans hbx.le)
      rw [ite_eq_right hax, ite_eq_right hnbx, ite_eq_right (fun h ↦ hax h.1)]; norm_num
  · simp only [min_eq_right hba.le, max_eq_left hba.le]
    by_cases hbx : b < x
    · by_cases hax : a ≤ x
      · have hax' : a < x := lt_of_le_of_ne hax hxa.symm
        rw [ite_eq_left hax, ite_eq_left hbx, ite_eq_right (fun h ↦ hax'.not_ge h.2)]; norm_num
      · rw [ite_eq_right hax, ite_eq_left hbx, ite_eq_left ⟨hbx.le, (not_le.mp hax).le⟩]; norm_num
    · have hbx_lt : x < b := lt_of_le_of_ne (not_lt.mp hbx) hxb
      have hnax : ¬ a ≤ x := not_le.mpr (hbx_lt.trans hba)
      rw [ite_eq_right hnax, ite_eq_right hbx, ite_eq_right (fun h ↦ hbx_lt.not_ge h.1)]; norm_num

private abbrev mapSucc' {s : ℕ} (u' : Finset (Fin s)) : Finset (Fin (s + 1)) :=
  u'.map ⟨Fin.succ, Fin.succ_injective s⟩

private abbrev insZero' {s : ℕ} (u' : Finset (Fin s)) : Finset (Fin (s + 1)) :=
  insert 0 (mapSucc' u')

private lemma mapSucc_injective' (s : ℕ) : Function.Injective (mapSucc' (s := s)) := by
  intro u₁ u₂ h; ext j; simpa [mapSucc'] using Finset.ext_iff.mp h j.succ

private lemma insZero_injective' (s : ℕ) : Function.Injective (insZero' (s := s)) := by
  intro u₁ u₂ h; ext j; simpa [insZero', mapSucc'] using Finset.ext_iff.mp h j.succ

private lemma sum_nonempty_finset_succ' {s : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin (s + 1)) → M) :
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅, F u =
      (∑ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, F (mapSucc' u')) +
      ∑ u' : Finset (Fin s), F (insZero' u') := by
  rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅) (fun u ↦ (0 : Fin (s + 1)) ∈ u) F,
    add_comm,
    ← Finset.sum_image (f := F) (g := mapSucc') (fun _ _ _ _ h ↦ mapSucc_injective' s h),
    ← Finset.sum_image (f := F) (g := insZero') (fun _ _ _ _ h ↦ insZero_injective' s h)]
  congr 1
  · congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    refine ⟨fun ⟨hne, h0⟩ ↦ ?_, ?_⟩
    · let u' : Finset (Fin s) := u.preimage Fin.succ (Fin.succ_injective s).injOn
      refine ⟨u', ?_, ?_⟩
      · intro hemp; apply hne; ext i
        refine Fin.cases (by simp [h0]) (fun j ↦ ?_) i
        simpa [u'] using (show j ∉ u' by simp [hemp])
      · ext i; exact Fin.cases (by simp [mapSucc', h0]) (fun j ↦ by simp [mapSucc', u']) i
    · rintro ⟨u', hne, rfl⟩
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp
        ⟨j.succ, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩, by simp [mapSucc']⟩
  · congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
      true_and]
    refine ⟨fun ⟨_, h0⟩ ↦ ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn, ?_⟩, ?_⟩
    · ext i; exact Fin.cases (by simp [insZero', h0]) (fun j ↦ by simp [insZero', mapSucc']) i
    · rintro ⟨u', rfl⟩; exact ⟨by simp [insZero'], by simp [insZero']⟩

private lemma integrable_slice_orientedBox' {s : ℕ} (u' : Finset (Fin s))
    {c' t' : Fin s → ℝ} (hc' : c' ∈ unitCube s) {S₀ : Set ℝ} {G : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (S₀ ×ˢ unitCube s))
    {w : ℝ} (hw : w ∈ S₀) :
    Integrable (fun y ↦
        (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) - (if t' j < y j then (1 : ℝ) else 0))) *
          G w (coordGlue u' y c'))
      (ProbabilityTheory.uniformCubeMeasure s) := by
  have hcont : ContinuousOn (fun y ↦ G w (coordGlue u' y c')) (unitCube s) :=
    hG.comp (continuous_const.prodMk (continuous_coordGlue u' c')).continuousOn
      fun y hy ↦ ⟨hw, coordGlue_mem_unitCube hy hc'⟩
  have hint_base : Integrable (fun y ↦ G w (coordGlue u' y c'))
      (ProbabilityTheory.uniformCubeMeasure s) := by
    rw [uniformCubeMeasure_eq_restrict_unitCube]
    exact integrableOn_unitCube_of_continuousOn hcont
  exact integrable_orientedBoxIntegrand u' c' t' (h := G w) hint_base

private lemma hasDerivAt_orientedBoxIntegral_slice' {s : ℕ} {α₀ β₀ : ℝ}
    (u' : Finset (Fin s)) {c' t' : Fin s → ℝ} (hc' : c' ∈ unitCube s)
    {G G' : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc α₀ β₀ ×ˢ unitCube s))
    (hG' : ContinuousOn (Function.uncurry G') (Set.Icc α₀ β₀ ×ˢ unitCube s))
    (hderiv : ∀ y ∈ unitCube s, ∀ a ∈ Set.Ioo α₀ β₀, HasDerivAt (fun w ↦ G w y) (G' a y) a)
    {a : ℝ} (ha : a ∈ Set.Ioo α₀ β₀) :
    HasDerivAt (fun w ↦ orientedBoxIntegral u' c' t' (G w))
      (orientedBoxIntegral u' c' t' (G' a)) a := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod (isCompact_unitCube s)).image_of_continuousOn
    (continuous_abs.comp_continuousOn hG')).bddAbove
  have hae_mem : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s, y ∈ unitCube s := by
    rw [unitCube_eq_Icc]; exact ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s
  have hdom : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s,
      ∀ w ∈ Set.Ioo α₀ β₀,
        ‖(∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) - (if t' j < y j then (1 : ℝ) else 0))) *
          G' w (coordGlue u' y c')‖ ≤ max M 0 := by
    filter_upwards [hae_mem] with y hy w hw
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hk : ∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
        (if t' j < y j then (1 : ℝ) else 0))| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        abs_orientedKernel1D_le' (c' j) (t' j) (y j)
    have h1 : |G' w (coordGlue u' y c')| ≤ max M 0 :=
      (hM ⟨(w, coordGlue u' y c'), ⟨Set.Ioo_subset_Icc_self hw, coordGlue_mem_unitCube hy hc'⟩,
        rfl⟩).trans (le_max_left M 0)
    calc (∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
          (if t' j < y j then (1 : ℝ) else 0))|) * |G' w (coordGlue u' y c')|
        ≤ 1 * max M 0 := mul_le_mul hk h1 (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hpt : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s,
      ∀ w ∈ Set.Ioo α₀ β₀,
        HasDerivAt (fun r ↦ (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
            (if t' j < y j then (1 : ℝ) else 0))) * G r (coordGlue u' y c'))
          ((∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
            (if t' j < y j then (1 : ℝ) else 0))) * G' w (coordGlue u' y c')) w := by
    filter_upwards [hae_mem] with y hy w hw
    exact (hderiv (coordGlue u' y c') (coordGlue_mem_unitCube hy hc') w hw).const_mul _
  simpa only [orientedBoxIntegral_def] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds ha.1 ha.2)
      (Filter.eventually_of_mem (Ioo_mem_nhds ha.1 ha.2) fun w hw ↦
        (integrable_slice_orientedBox' u' hc' hG (Set.Ioo_subset_Icc_self hw)).aestronglyMeasurable)
      (integrable_slice_orientedBox' u' hc' hG (Set.Ioo_subset_Icc_self ha))
      (integrable_slice_orientedBox' u' hc' hG' (Set.Ioo_subset_Icc_self ha)).aestronglyMeasurable
      hdom (integrable_const _) hpt).2

private lemma continuousOn_orientedBoxIntegral_slice' {s : ℕ} {α₀ β₀ : ℝ}
    (u' : Finset (Fin s)) {c' t' : Fin s → ℝ} (hc' : c' ∈ unitCube s)
    {G : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc α₀ β₀ ×ˢ unitCube s)) :
    ContinuousOn (fun a ↦ orientedBoxIntegral u' c' t' (G a)) (Set.Icc α₀ β₀) := by
  have huc := (isCompact_Icc.prod (isCompact_unitCube s)).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro a₀ ha₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a ha haa₀ ↦ ?_⟩
  rw [Real.dist_eq, orientedBoxIntegral_def, orientedBoxIntegral_def,
    ← integral_sub (integrable_slice_orientedBox' u' hc' hG ha)
      (integrable_slice_orientedBox' u' hc' hG ha₀)]
  have hae_mem : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s, y ∈ unitCube s := by
    rw [unitCube_eq_Icc]; exact ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s
  have hle : ∫ y, |(∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
        (if t' j < y j then (1 : ℝ) else 0))) * G a (coordGlue u' y c') -
      (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
        (if t' j < y j then (1 : ℝ) else 0))) * G a₀ (coordGlue u' y c')|
      ∂ProbabilityTheory.uniformCubeMeasure s ≤ ε / 2 := by
    calc _ ≤ ∫ _, (ε / 2) ∂ProbabilityTheory.uniformCubeMeasure s := by
          refine integral_mono_ae
            ((integrable_slice_orientedBox' u' hc' hG ha).sub
              (integrable_slice_orientedBox' u' hc' hG ha₀)).abs
            (integrable_const _) ?_
          filter_upwards [hae_mem] with y hy
          rw [← mul_sub, abs_mul, Finset.abs_prod]
          have hK : ∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
              (if t' j < y j then (1 : ℝ) else 0))| ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_orientedKernel1D_le' (c' j) (t' j) (y j)
          have hd : dist (a, coordGlue u' y c') (a₀, coordGlue u' y c') < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact haa₀
          have hGdiff : |G a (coordGlue u' y c') - G a₀ (coordGlue u' y c')| ≤ ε / 2 := by
            simpa [Real.dist_eq] using (hδ_spec (a, coordGlue u' y c')
              ⟨ha, coordGlue_mem_unitCube hy hc'⟩ (a₀, coordGlue u' y c')
              ⟨ha₀, coordGlue_mem_unitCube hy hc'⟩ hd).le
          calc (∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
                (if t' j < y j then (1 : ℝ) else 0))|) *
                |G a (coordGlue u' y c') - G a₀ (coordGlue u' y c')|
              ≤ 1 * (ε / 2) := mul_le_mul hK hGdiff (abs_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  linarith [abs_integral_le_integral_abs (μ := ProbabilityTheory.uniformCubeMeasure s)
    (f := fun y ↦ (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
      (if t' j < y j then (1 : ℝ) else 0))) * G a (coordGlue u' y c') -
      (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
      (if t' j < y j then (1 : ℝ) else 0))) * G a₀ (coordGlue u' y c'))]

private lemma contDiff_iteratedDeriv_fst_param' {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    ∀ {w : ℝ × X → ℝ}, ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ (fun p : ℝ × X ↦ iteratedDeriv k (fun u ↦ w (u, p.2)) p.1) := by
  induction k with
  | zero => intro w hw; simpa only [iteratedDeriv_zero] using hw
  | succ k ih =>
    intro w hw
    let w1 : ℝ × X → ℝ := fun p ↦ deriv (fun u ↦ w (u, p.2)) p.1
    have hw1 : ContDiff ℝ ∞ w1 := by
      have hfd : ContDiff ℝ ∞ (fun p : ℝ × X ↦ fderiv ℝ w p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × X)).contDiff.comp (hw.fderiv_right le_rfl)
      have heq : w1 = fun p : ℝ × X ↦ fderiv ℝ w p (1, 0) := funext fun p ↦
        ((hw.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      rwa [heq]
    simpa only [w1, ← iteratedDeriv_succ'] using ih hw1

private lemma contDiff_mixedPartialDeriv_param' :
    ∀ {s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ν : Fin s → ℕ)
      {w : X × (Fin s → ℝ) → ℝ}, ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ (fun p : X × (Fin s → ℝ) ↦ mixedPartialDeriv ν (fun z ↦ w (p.1, z)) p.2)
  | 0, _, _, _, _, _, hw => hw
  | s + 1, X, _, _, ν, w, hw => by
    let w' : (X × ℝ) × (Fin s → ℝ) → ℝ := fun q ↦ w (q.1.1, Fin.cons q.1.2 q.2)
    have hw' : ContDiff ℝ ∞ w' := by
      refine hw.comp ((contDiff_fst.comp contDiff_fst).prodMk ?_)
      rw [contDiff_pi]; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [Function.comp_def] using contDiff_snd.comp contDiff_fst
      · simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin s ↦ ℝ) j).contDiff.comp contDiff_snd
    have htail := contDiff_mixedPartialDeriv_param' (s := s) (X := X × ℝ) (Fin.tail ν) hw'
    let w0 : ℝ × (X × (Fin s → ℝ)) → ℝ := fun q ↦
      mixedPartialDeriv (Fin.tail ν) (fun z ↦ w (q.2.1, Fin.cons q.1 z)) q.2.2
    have hw0 : ContDiff ℝ ∞ w0 :=
      htail.comp (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd))
    have h0 := contDiff_iteratedDeriv_fst_param' (X := X × (Fin s → ℝ)) (ν 0) hw0
    have hm : ContDiff ℝ ∞ (fun p : X × (Fin (s + 1) → ℝ) ↦ (p.2 0, (p.1, Fin.tail p.2))) :=
      (((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (s + 1) ↦ ℝ) 0).contDiff.comp contDiff_snd)).prodMk
        (contDiff_fst.prodMk (contDiff_pi.mpr fun j ↦
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (s + 1) ↦ ℝ) j.succ).contDiff.comp contDiff_snd))
    exact h0.comp hm

private lemma mixedPartialDeriv_eqOn_open_pi :
    ∀ {s : ℕ} {U : Fin s → Set ℝ}, (∀ j, IsOpen (U j)) →
      ∀ (ν : Fin s → ℕ) {g₁ g₂ : (Fin s → ℝ) → ℝ},
        Set.EqOn g₁ g₂ (Set.pi Set.univ U) →
        ∀ x ∈ Set.pi Set.univ U, mixedPartialDeriv ν g₁ x = mixedPartialDeriv ν g₂ x
  | 0, _, _, _, _, _, heq, x, hx => heq hx
  | s + 1, U, hU, ν, g₁, g₂, heq, x, hx => by
    have h0 : x 0 ∈ U 0 := hx 0 trivial
    have htail : Fin.tail x ∈ Set.pi Set.univ (Fin.tail U) := fun j _ ↦ hx j.succ trivial
    have hev : (fun a ↦ mixedPartialDeriv (Fin.tail ν) (fun y ↦ g₁ (Fin.cons a y)) (Fin.tail x))
        =ᶠ[𝓝 (x 0)]
        (fun a ↦ mixedPartialDeriv (Fin.tail ν) (fun y ↦ g₂ (Fin.cons a y)) (Fin.tail x)) := by
      filter_upwards [(hU 0).mem_nhds h0] with a ha
      refine mixedPartialDeriv_eqOn_open_pi (fun j ↦ hU j.succ) (Fin.tail ν) (fun y hy ↦ ?_)
        (Fin.tail x) htail
      exact heq fun i _ ↦ Fin.cases ha (fun j ↦ hy j trivial) i
    simpa only [mixedPartialDeriv_succ] using hev.iteratedDeriv_eq (ν 0)

/-! ### 1. Open-Domain Mixed Smoothness -/

/-- Mixed `C^α` smoothness of `F : (Fin s → ℝ) → ℝ` on an arbitrary domain `S ⊆ Fin s → ℝ`: every
mixed partial derivative of coordinatewise order `≤ α` is continuous on `S` and differentiable
along coordinate `0` at every point of `S`, and every nonempty coordinate-`0` slice is recursively
mixed `C^α` on `{y | Fin.cons t y ∈ S}`. -/
def IsMixedSmoothOn : ∀ {s : ℕ}, ℕ → ((Fin s → ℝ) → ℝ) → Set (Fin s → ℝ) → Prop
  | 0, _, _, _ => True
  | s + 1, α, F, S =>
    (∀ ν : Fin (s + 1) → ℕ, (∀ i, ν i ≤ α) →
      ContinuousOn (mixedPartialDeriv ν F) S) ∧
    (∀ (j : ℕ) (ν' : Fin s → ℕ), j < α → (∀ i, ν' i ≤ α) →
      ∀ (t : ℝ) (y : Fin s → ℝ), Fin.cons t y ∈ S →
        HasDerivAt
          (fun u ↦ mixedPartialDeriv (Fin.cons j ν') F (Fin.cons u y))
          (mixedPartialDeriv (Fin.cons (j + 1) ν') F (Fin.cons t y)) t) ∧
    (∀ t : ℝ, (∃ y : Fin s → ℝ, Fin.cons t y ∈ S) →
      IsMixedSmoothOn α (fun y : Fin s → ℝ ↦ F (Fin.cons t y))
        {y : Fin s → ℝ | Fin.cons t y ∈ S})

theorem isMixedSmoothOn_zero_dim (α : ℕ) (F : (Fin 0 → ℝ) → ℝ) (S : Set (Fin 0 → ℝ)) :
    IsMixedSmoothOn α F S ↔ True := Iff.rfl

@[simp]
theorem isMixedSmoothOn_zero_dim_trivial (α : ℕ) (F : (Fin 0 → ℝ) → ℝ) (S : Set (Fin 0 → ℝ)) :
    IsMixedSmoothOn α F S := trivial

theorem isMixedSmoothOn_succ_iff {s α : ℕ} {F : (Fin (s + 1) → ℝ) → ℝ}
    {S : Set (Fin (s + 1) → ℝ)} :
    IsMixedSmoothOn α F S ↔
      (∀ ν : Fin (s + 1) → ℕ, (∀ i, ν i ≤ α) →
        ContinuousOn (mixedPartialDeriv ν F) S) ∧
      (∀ (j : ℕ) (ν' : Fin s → ℕ), j < α → (∀ i, ν' i ≤ α) →
        ∀ (t : ℝ) (y : Fin s → ℝ), Fin.cons t y ∈ S →
          HasDerivAt
            (fun u ↦ mixedPartialDeriv (Fin.cons j ν') F (Fin.cons u y))
            (mixedPartialDeriv (Fin.cons (j + 1) ν') F (Fin.cons t y)) t) ∧
      (∀ t : ℝ, (∃ y : Fin s → ℝ, Fin.cons t y ∈ S) →
        IsMixedSmoothOn α (fun y : Fin s → ℝ ↦ F (Fin.cons t y))
          {y : Fin s → ℝ | Fin.cons t y ∈ S}) := Iff.rfl

theorem isMixedSmoothOn_continuousOn_mixedPartialDeriv {s α : ℕ}
    {F : (Fin s → ℝ) → ℝ} {S : Set (Fin s → ℝ)} (hF : IsMixedSmoothOn α F S)
    {ν : Fin s → ℕ} (hν : ∀ i, ν i ≤ α) :
    ContinuousOn (mixedPartialDeriv ν F) S := by
  cases s with
  | zero => exact continuous_of_discreteTopology.continuousOn
  | succ s => exact hF.1 ν hν

theorem isMixedSmoothOn_continuousOn {s α : ℕ} {F : (Fin s → ℝ) → ℝ}
    {S : Set (Fin s → ℝ)} (hF : IsMixedSmoothOn α F S) : ContinuousOn F S :=
  (isMixedSmoothOn_continuousOn_mixedPartialDeriv hF (fun _ ↦ Nat.zero_le _)).congr
    fun x _ ↦ (mixedPartialDeriv_zero_order F x).symm

theorem isMixedSmoothOn_hasDerivAt {s α : ℕ} {F : (Fin (s + 1) → ℝ) → ℝ}
    {S : Set (Fin (s + 1) → ℝ)} (hF : IsMixedSmoothOn α F S)
    {j : ℕ} {ν' : Fin s → ℕ} (hj : j < α) (hν' : ∀ i, ν' i ≤ α)
    {t : ℝ} {y : Fin s → ℝ} (hty : Fin.cons t y ∈ S) :
    HasDerivAt
      (fun u ↦ mixedPartialDeriv (Fin.cons j ν') F (Fin.cons u y))
      (mixedPartialDeriv (Fin.cons (j + 1) ν') F (Fin.cons t y)) t :=
  hF.2.1 j ν' hj hν' t y hty

theorem isMixedSmoothOn_slice {s α : ℕ} {F : (Fin (s + 1) → ℝ) → ℝ}
    {S : Set (Fin (s + 1) → ℝ)} (hF : IsMixedSmoothOn α F S)
    {t : ℝ} (ht : ∃ y : Fin s → ℝ, Fin.cons t y ∈ S) :
    IsMixedSmoothOn α (fun y : Fin s → ℝ ↦ F (Fin.cons t y))
      {y : Fin s → ℝ | Fin.cons t y ∈ S} :=
  hF.2.2 t ht

/-- Monotonicity of `IsMixedSmoothOn` under shrinking the domain `S₁ ⊆ S₂`. -/
theorem isMixedSmoothOn_mono :
    ∀ {s α : ℕ} {F : (Fin s → ℝ) → ℝ} {S₁ S₂ : Set (Fin s → ℝ)},
      S₁ ⊆ S₂ → IsMixedSmoothOn α F S₂ → IsMixedSmoothOn α F S₁
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, hS, hF =>
    ⟨fun ν hν ↦ (hF.1 ν hν).mono hS,
     fun j ν' hj hν' t y hty ↦ hF.2.1 j ν' hj hν' t y (hS hty),
     fun t ⟨y, hy⟩ ↦ isMixedSmoothOn_mono (fun _ h ↦ hS h) (hF.2.2 t ⟨y, hS hy⟩)⟩

/-- Every constant function is mixed `C^α` smooth on any domain `S`. -/
theorem isMixedSmoothOn_const (α : ℕ) (c : ℝ) :
    ∀ {s : ℕ} (S : Set (Fin s → ℝ)), IsMixedSmoothOn α (fun _ : Fin s → ℝ ↦ c) S
  | 0, _ => trivial
  | s + 1, S => by
    refine ⟨fun ν _ ↦ continuousOn_const.congr fun x _ ↦ mixedPartialDeriv_const c ν x,
      fun j ν' _ _ t y _ ↦ ?_, fun _ _ ↦ isMixedSmoothOn_const α c _⟩
    have h1 : (fun u ↦ mixedPartialDeriv (Fin.cons j ν') (fun _ ↦ c) (Fin.cons u y)) =
        fun _ ↦ if Fin.cons j ν' = (0 : Fin (s + 1) → ℕ) then c else 0 :=
      funext fun u ↦ mixedPartialDeriv_const c (Fin.cons j ν') (Fin.cons u y)
    have h2 : mixedPartialDeriv (Fin.cons (j + 1) ν') (fun _ ↦ c) (Fin.cons t y) = 0 := by
      rw [mixedPartialDeriv_const]
      split_ifs with h
      · exact absurd (by simpa using congr_fun h 0) (Nat.succ_ne_zero j)
      · rfl
    rw [h1, h2]
    exact hasDerivAt_const t _

/-- `IsMixedSmoothOn α F (unitCube s)` implies global cube smoothness `IsMixedSmooth α F`. -/
theorem isMixedSmooth_of_isMixedSmoothOn_unitCube :
    ∀ {s α : ℕ} {F : (Fin s → ℝ) → ℝ}, IsMixedSmoothOn α F (unitCube s) → IsMixedSmooth α F
  | 0, _, _, _ => trivial
  | s + 1, _, _, hF =>
    ⟨hF.1,
     fun j ν' hj hν' y hy t ht ↦
       hF.2.1 j ν' hj hν' t y (cons_mem_unitCube (Set.Ioo_subset_Icc_self ht) hy),
     fun t ht ↦ by
       have h0mem : (0 : Fin s → ℝ) ∈ unitCube s := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
       have hslice := hF.2.2 t ⟨0, cons_mem_unitCube ht h0mem⟩
       have hpre : {y : Fin s → ℝ | Fin.cons t y ∈ unitCube (s + 1)} = unitCube s := by
         ext y; refine ⟨fun hy ↦ tail_mem_unitCube hy, fun hy ↦ cons_mem_unitCube ht hy⟩
       rw [hpre] at hslice
       exact isMixedSmooth_of_isMixedSmoothOn_unitCube hslice⟩

/-- Every function satisfying `IsMixedSmooth α F` on `[0, 1]^s` satisfies `IsMixedSmoothOn α F S`
on any subset `S ⊆ (0, 1)^s`. -/
theorem isMixedSmoothOn_of_isMixedSmooth {α : ℕ} :
    ∀ {s : ℕ} {F : (Fin s → ℝ) → ℝ} {S : Set (Fin s → ℝ)},
      S ⊆ Set.pi Set.univ (fun _ : Fin s ↦ Set.Ioo (0 : ℝ) 1) →
      IsMixedSmooth α F → IsMixedSmoothOn α F S
  | 0, _, _, _, _ => trivial
  | s + 1, _, S, hS, hF => by
    have hSub : ∀ {t : ℝ} {y : Fin s → ℝ}, Fin.cons t y ∈ S →
        t ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ unitCube s := fun {t y} hty ↦ by
      have hpi := hS hty
      exact ⟨by simpa using hpi 0 trivial,
        fun j _ ↦ Set.Ioo_subset_Icc_self (by simpa using hpi j.succ trivial)⟩
    refine ⟨fun ν hν ↦ (hF.1 ν hν).mono (hS.trans fun x hx j _ ↦
        Set.Ioo_subset_Icc_self (hx j trivial)),
      fun j ν' hj hν' t y hty ↦ ?_, fun t ⟨y, hy⟩ ↦ ?_⟩
    · have hty' := hSub hty
      exact hF.2.1 j ν' hj hν' y hty'.2 t hty'.1
    · have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hSub hy).1
      refine isMixedSmoothOn_of_isMixedSmooth (fun z hz j _ ↦ ?_) (hF.2.2 t ht0)
      simpa using hS hz j.succ trivial

private lemma exists_contDiff_eqOn_nhds {s : ℕ} {g : (Fin (s + 1) → ℝ) → ℝ}
    {S : Set (Fin (s + 1) → ℝ)} (hS : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    {x₀ : Fin (s + 1) → ℝ} (hx₀ : x₀ ∈ S) :
    ∃ (G : (Fin (s + 1) → ℝ) → ℝ) (r : ℝ),
      0 < r ∧
      ContDiff ℝ ∞ G ∧
      (Set.pi Set.univ fun j ↦ Metric.ball (x₀ j) (r / 3)) ⊆ S ∧
      Set.EqOn G g (Set.pi Set.univ fun j ↦ Metric.ball (x₀ j) (r / 3)) := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hS x₀ hx₀
  let χ : ∀ j : Fin (s + 1), ContDiffBump (x₀ j) := fun j ↦
    ⟨r / 3, 2 * r / 3, by positivity, by linarith⟩
  let φ : Fin (s + 1) → ℝ → ℝ := fun j u ↦ χ j u * u + (1 - χ j u) * x₀ j
  have hφ_smooth : ∀ j, ContDiff ℝ ∞ (φ j) := fun j ↦
    ((χ j).contDiff.mul contDiff_id).add ((contDiff_const.sub (χ j).contDiff).mul contDiff_const)
  have hφ_dist : ∀ j u, dist (φ j u) (x₀ j) < r := fun j u ↦ by
    by_cases hu : u ∈ Metric.ball (x₀ j) (2 * r / 3)
    · rw [Metric.mem_ball] at hu
      have hdiff : φ j u - x₀ j = χ j u * (u - x₀ j) := by dsimp only [φ]; ring
      rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (χ j).nonneg]
      calc χ j u * |u - x₀ j|
          ≤ 1 * |u - x₀ j| := mul_le_mul_of_nonneg_right (χ j).le_one (abs_nonneg _)
        _ = dist u (x₀ j) := by rw [one_mul, Real.dist_eq]
        _ < 2 * r / 3 := hu
        _ < r := by linarith
    · have hχ0 : χ j u = 0 := Function.notMem_support.mp (by rwa [(χ j).support_eq])
      simp [φ, hχ0, hr]
  let Φ : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ) := fun x j ↦ φ j (x j)
  have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_pi.mpr fun j ↦
    (hφ_smooth j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (s + 1) ↦ ℝ) j).contDiff)
  have hΦ_mem : ∀ x, Φ x ∈ S := fun x ↦
    hr_sub ((dist_pi_lt_iff hr).mpr fun j ↦ hφ_dist j (x j))
  refine ⟨g ∘ Φ, r, hr, hg.comp_contDiff hΦ_smooth hΦ_mem, ?_, ?_⟩
  · intro x hx
    exact hr_sub ((dist_pi_lt_iff hr).mpr fun j ↦
      (Metric.mem_ball.mp (hx j trivial)).trans (by linarith))
  · intro x hx
    have hΦx : Φ x = x := funext fun j ↦ by
      have h1 : χ j (x j) = 1 :=
        (χ j).one_of_mem_closedBall (Metric.ball_subset_closedBall (hx j trivial))
      simp [Φ, φ, h1]
    simp [hΦx]

/-- Every function `g` that is `C^∞` on an open set `S ⊆ Fin s → ℝ` satisfies
`IsMixedSmoothOn α g S` for every order `α`. -/
theorem isMixedSmoothOn_of_contDiffOn (α : ℕ) :
    ∀ {s : ℕ} {g : (Fin s → ℝ) → ℝ} {S : Set (Fin s → ℝ)},
      IsOpen S → ContDiffOn ℝ ∞ g S → IsMixedSmoothOn α g S
  | 0, _, _, _, _ => trivial
  | s + 1, g, S, hS, hg => by
    refine ⟨fun ν _ ↦ continuousOn_of_forall_continuousAt fun x₀ hx₀ ↦ ?_,
      fun j ν' _ _ t y hty ↦ ?_, fun t ⟨_, _⟩ ↦ ?_⟩
    · obtain ⟨G, r, hr, hG, _, hEqB⟩ := exists_contDiff_eqOn_nhds hS hg hx₀
      let B : Set (Fin (s + 1) → ℝ) := Set.pi Set.univ fun i ↦ Metric.ball (x₀ i) (r / 3)
      have hBo : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
      have hx₀B : x₀ ∈ B := fun i _ ↦ Metric.mem_ball_self (by positivity)
      have hG_mp : ContDiff ℝ ∞ (mixedPartialDeriv ν G) := by
        have h1 := contDiff_mixedPartialDeriv_param' (s := s + 1) (X := ℝ) ν
          (w := fun p : ℝ × (Fin (s + 1) → ℝ) ↦ G p.2) (hG.comp contDiff_snd)
        exact h1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
      refine hG_mp.continuous.continuousAt.congr ?_
      filter_upwards [hBo.mem_nhds hx₀B] with x hx
      exact mixedPartialDeriv_eqOn_open_pi (fun _ ↦ Metric.isOpen_ball) ν hEqB x hx
    · obtain ⟨G, r, hr, hG, _, hEqB⟩ := exists_contDiff_eqOn_nhds hS hg hty
      let B : Set (Fin (s + 1) → ℝ) :=
        Set.pi Set.univ fun i ↦ Metric.ball ((Fin.cons t y : Fin (s + 1) → ℝ) i) (r / 3)
      have hd_G : HasDerivAt
          (fun u ↦ mixedPartialDeriv (Fin.cons j ν') G (Fin.cons u y))
          (mixedPartialDeriv (Fin.cons (j + 1) ν') G (Fin.cons t y)) t := by
        let φ : ℝ → ℝ := fun u ↦ mixedPartialDeriv ν' (fun z ↦ G (Fin.cons u z)) y
        have hφ : ContDiff ℝ ∞ φ := by
          have h1 := contDiff_mixedPartialDeriv_param' (s := s) (X := ℝ) ν'
            (w := fun p : ℝ × (Fin s → ℝ) ↦ G (Fin.cons p.1 p.2))
            (hG.comp (by
              rw [contDiff_pi]; intro i; refine Fin.cases contDiff_fst (fun k ↦ ?_) i
              simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin s ↦ ℝ) k).contDiff.comp contDiff_snd))
          exact h1.comp (contDiff_id.prodMk (contDiff_const (c := y)))
        have hj_lt : (j : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)
        have hd := ((hφ.differentiable_iteratedDeriv j hj_lt) t).hasDerivAt
        rw [← iteratedDeriv_succ] at hd
        simpa only [φ, mixedPartialDeriv_cons] using hd
      have ht_B : Fin.cons t y ∈ B := fun i _ ↦ Metric.mem_ball_self (by positivity)
      have hd_eq : mixedPartialDeriv (Fin.cons (j + 1) ν') G (Fin.cons t y) =
          mixedPartialDeriv (Fin.cons (j + 1) ν') g (Fin.cons t y) :=
        mixedPartialDeriv_eqOn_open_pi (fun _ ↦ Metric.isOpen_ball) (Fin.cons (j + 1) ν') hEqB
          (Fin.cons t y) ht_B
      rw [hd_eq] at hd_G
      refine hd_G.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t (by positivity : 0 < r / 3)] with u hu
      have hu_B : Fin.cons u y ∈ B := fun i _ ↦ Fin.cases (by simpa using hu)
        (fun k ↦ by
          simpa [B] using Metric.mem_ball_self
            (x := (Fin.cons t y : Fin (s + 1) → ℝ) k.succ) (by positivity : 0 < r / 3)) i
      exact (mixedPartialDeriv_eqOn_open_pi (fun _ ↦ Metric.isOpen_ball) (Fin.cons j ν') hEqB
        (Fin.cons u y) hu_B).symm
    · have hS_slice : IsOpen {y : Fin s → ℝ | Fin.cons t y ∈ S} :=
        hS.preimage (continuous_finCons continuous_const continuous_id)
      have hcons_cd : ContDiff ℝ ∞ (fun y : Fin s → ℝ ↦ (Fin.cons t y : Fin (s + 1) → ℝ)) := by
        rw [contDiff_pi]; intro i
        refine Fin.cases (contDiff_const (c := t)) (fun k ↦ ?_) i
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) k).contDiff
      exact isMixedSmoothOn_of_contDiffOn α hS_slice
        (hg.comp hcons_cd.contDiffOn fun _ hy ↦ hy)

/-! ### 2. Multidimensional Anchored FTC on Boxes and Open Cubes -/

private def clampBox {d : ℕ} (c t x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (Set.projIcc (min (c j) (t j)) (max (c j) (t j)) min_le_max (x j) : ℝ)

private lemma continuous_clampBox {d : ℕ} (c t : Fin d → ℝ) : Continuous (clampBox c t) :=
  continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply j))

private lemma clampBox_mem_pi_uIcc {d : ℕ} (c t x : Fin d → ℝ) :
    clampBox c t x ∈ Set.pi Set.univ (fun j ↦ Set.uIcc (c j) (t j)) := fun j _ ↦ by
  dsimp only; rw [← Set.Icc_min_max]
  exact (Set.projIcc (min (c j) (t j)) (max (c j) (t j)) min_le_max (x j)).2

private lemma clampBox_eq_self {d : ℕ} {c t x : Fin d → ℝ}
    (hx : x ∈ Set.pi Set.univ (fun j ↦ Set.uIcc (c j) (t j))) :
    clampBox c t x = x := funext fun j ↦ by
  have hj : x j ∈ Set.Icc (min (c j) (t j)) (max (c j) (t j)) := by
    rw [Set.Icc_min_max]; exact hx j trivial
  exact congrArg Subtype.val (Set.projIcc_of_mem min_le_max hj)

private lemma clampBox_cons {s : ℕ} {c t : Fin (s + 1) → ℝ} {a : ℝ}
    (ha : a ∈ Set.uIcc (c 0) (t 0)) (y : Fin s → ℝ) :
    clampBox c t (Fin.cons a y) = Fin.cons a (clampBox (Fin.tail c) (Fin.tail t) y) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ rfl) i
  have ha' : a ∈ Set.Icc (min (c 0) (t 0)) (max (c 0) (t 0)) := by rwa [Set.Icc_min_max]
  simpa [clampBox] using congrArg Subtype.val (Set.projIcc_of_mem min_le_max ha')

private lemma orientedBoxIntegral_clampBox {d : ℕ} (u : Finset (Fin d)) (c t : Fin d → ℝ)
    (h : (Fin d → ℝ) → ℝ) :
    orientedBoxIntegral u c t (fun x ↦ h (clampBox c t x)) = orientedBoxIntegral u c t h := by
  rw [orientedBoxIntegral_def, orientedBoxIntegral_def]
  have hae : ∀ᵐ z ∂ProbabilityTheory.uniformCubeMeasure d, ∀ j : Fin d,
      z j ≠ c j ∧ z j ≠ t j :=
    ae_all_iff.mpr fun j ↦
      (ae_coord_ne_uniformCubeMeasure j (c j)).and (ae_coord_ne_uniformCubeMeasure j (t j))
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  by_cases hzu : ∀ j ∈ u, z j ∈ Set.uIcc (c j) (t j)
  · have hmem : coordGlue u z c ∈ Set.pi Set.univ (fun j ↦ Set.uIcc (c j) (t j)) := fun j _ ↦ by
      simp only [coordGlue_apply]
      split_ifs with hju
      · exact hzu j hju
      · exact Set.left_mem_uIcc
    rw [clampBox_eq_self hmem]
  · simp only [not_forall] at hzu
    obtain ⟨j₀, hj₀u, hj₀n⟩ := hzu
    have hnot_mm : ¬ (min (c j₀) (t j₀) ≤ z j₀ ∧ z j₀ ≤ max (c j₀) (t j₀)) := by
      simpa [Set.uIcc, Set.mem_Icc] using hj₀n
    have hk0 : ((if c j₀ ≤ z j₀ then (1 : ℝ) else 0) - (if t j₀ < z j₀ then (1 : ℝ) else 0)) =
        0 := by
      have habs := abs_orientedKernel1D_eq_min_max_of_ne' (hz j₀).1 (hz j₀).2
      rw [ite_eq_right hnot_mm, abs_eq_zero] at habs
      exact habs
    have hprod0 : (∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) -
        (if t j < z j then (1 : ℝ) else 0))) = 0 :=
      Finset.prod_eq_zero hj₀u hk0
    simp [hprod0]

/-- **Multidimensional Anchored Fundamental Theorem of Calculus** on any sub-cube domain `S`
containing the coordinate interval box `∏ j, Set.uIcc (c j) (t j)`: if `IsMixedSmoothOn 1 g S`
and `c, t ∈ QMC.unitCube s` satisfy `∏ j, Set.uIcc (c j) (t j) ⊆ S`, then `g t` equals its
`anchoredExtension` anchored at `c`. -/
theorem eq_anchoredExtension_of_isMixedSmoothOn_box :
    ∀ {s : ℕ} {g : (Fin s → ℝ) → ℝ} {S : Set (Fin s → ℝ)},
      IsMixedSmoothOn 1 g S →
      ∀ {c t : Fin s → ℝ}, c ∈ unitCube s → t ∈ unitCube s →
        Set.pi Set.univ (fun j ↦ Set.uIcc (c j) (t j)) ⊆ S →
        g t = anchoredExtension (g c) c
          (fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z) t
  | 0, g, _, _, c, t, _, _, _ => by
    rw [anchoredExtension_apply]
    have hemp : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
      ext u; simp [Finset.eq_empty_of_isEmpty u]
    rw [hemp, Finset.sum_empty, add_zero]
    exact congrArg g (Subsingleton.elim t c)
  | s + 1, g, S, hg, c, t, hc, ht, hbox => by
    have hc0 : c 0 ∈ Set.Icc (0 : ℝ) 1 := hc 0 trivial
    have ht0 : t 0 ∈ Set.Icc (0 : ℝ) 1 := ht 0 trivial
    have hc' : Fin.tail c ∈ unitCube s := tail_mem_unitCube hc
    have ht' : Fin.tail t ∈ unitCube s := tail_mem_unitCube ht
    let α₀ : ℝ := min (c 0) (t 0)
    let β₀ : ℝ := max (c 0) (t 0)
    have hαβ_eq : Set.Icc α₀ β₀ = Set.uIcc (c 0) (t 0) := Set.Icc_min_max
    have hbox_tail : ∀ a ∈ Set.uIcc (c 0) (t 0),
        Set.pi Set.univ (fun j ↦ Set.uIcc (Fin.tail c j) (Fin.tail t j)) ⊆
          {y : Fin s → ℝ | Fin.cons a y ∈ S} := fun a ha y hy ↦ by
      refine hbox fun i _ ↦ ?_
      exact Fin.cases (by simpa using ha) (fun j ↦ by simpa [Fin.tail] using hy j trivial) i
    have hcS : c ∈ S := hbox fun i _ ↦ Set.left_mem_uIcc
    have htS : t ∈ S := hbox fun i _ ↦ Set.right_mem_uIcc
    have hslice_c0 : IsMixedSmoothOn 1 (fun y : Fin s → ℝ ↦ g (Fin.cons (c 0) y))
        {y : Fin s → ℝ | Fin.cons (c 0) y ∈ S} :=
      hg.2.2 (c 0) ⟨Fin.tail c, by simpa only [Fin.cons_self_tail] using hcS⟩
    have hslice_t0 : IsMixedSmoothOn 1 (fun y : Fin s → ℝ ↦ g (Fin.cons (t 0) y))
        {y : Fin s → ℝ | Fin.cons (t 0) y ∈ S} :=
      hg.2.2 (t 0) ⟨Fin.tail t, by simpa only [Fin.cons_self_tail] using htS⟩
    rw [anchoredExtension_apply, sum_nonempty_finset_succ']
    have hno0_sum :
        g c + ∑ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          orientedBoxIntegral (mapSucc' u') c t
            (fun z ↦ mixedPartialDeriv (firstOrderMultiIndex (mapSucc' u')) g z) =
        g (Fin.cons (c 0) (Fin.tail t)) := by
      have hgc : g c = g (Fin.cons (c 0) (Fin.tail c)) := by rw [Fin.cons_self_tail]
      rw [hgc, eq_anchoredExtension_of_isMixedSmoothOn_box hslice_c0 hc' ht'
          (hbox_tail (c 0) Set.left_mem_uIcc),
        anchoredExtension_apply]
      congr 1; refine Finset.sum_congr rfl fun u' _ ↦ ?_
      have hν_eq : firstOrderMultiIndex (mapSucc' u') = Fin.cons 0 (firstOrderMultiIndex u') := by
        ext i; exact Fin.cases (by simp [mapSucc']) (fun j ↦ by simp [mapSucc']) i
      rw [← orientedBoxIntegral_clampBox (mapSucc' u') c t]
      have hcont_cl : Continuous (fun x : Fin (s + 1) → ℝ ↦
          mixedPartialDeriv (firstOrderMultiIndex (mapSucc' u')) g (clampBox c t x)) :=
        ((hg.1 _ (firstOrderMultiIndex_le_one _)).comp_continuous (continuous_clampBox c t)
          fun x ↦ hbox (clampBox_mem_pi_uIcc c t x))
      have hint : Integrable (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex (mapSucc' u')) g
          (clampBox c t (Fin.cons (c 0) (coordGlue u' y (Fin.tail c)))))
          (ProbabilityTheory.uniformCubeMeasure s) := by
        rw [uniformCubeMeasure_eq_restrict_unitCube]
        exact integrableOn_unitCube_of_continuousOn
          (hcont_cl.comp (continuous_finCons continuous_const
            (continuous_coordGlue u' (Fin.tail c)))).continuousOn
      rw [orientedBoxIntegral_map_succ u' c t hint]
      simp_rw [clampBox_cons (c := c) (t := t) Set.left_mem_uIcc]
      have hpt_eq : (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex (mapSucc' u')) g
            (Fin.cons (c 0) (clampBox (Fin.tail c) (Fin.tail t) y))) =
          fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
            (fun z ↦ g (Fin.cons (c 0) z)) (clampBox (Fin.tail c) (Fin.tail t) y) := by
        ext y; rw [hν_eq, mixedPartialDeriv_cons, iteratedDeriv_zero]
      rw [hpt_eq, orientedBoxIntegral_clampBox u' (Fin.tail c) (Fin.tail t)]
    rw [← add_assoc, hno0_sum]
    have hwith0_term : ∀ u' : Finset (Fin s),
        orientedBoxIntegral (insZero' u') c t
          (fun z ↦ mixedPartialDeriv (firstOrderMultiIndex (insZero' u')) g z) =
        orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
          (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
            (fun z ↦ g (Fin.cons (t 0) z)) y) -
        orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
          (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
            (fun z ↦ g (Fin.cons (c 0) z)) y) := fun u' ↦ by
      have hν1 : firstOrderMultiIndex (insZero' u') = Fin.cons 1 (firstOrderMultiIndex u') := by
        ext i; exact Fin.cases (by simp [insZero']) (fun j ↦ by simp [insZero', mapSucc']) i
      let G : ℝ → (Fin s → ℝ) → ℝ := fun a y ↦
        mixedPartialDeriv (Fin.cons 0 (firstOrderMultiIndex u')) g
          (Fin.cons a (clampBox (Fin.tail c) (Fin.tail t) y))
      let G' : ℝ → (Fin s → ℝ) → ℝ := fun a y ↦
        mixedPartialDeriv (Fin.cons 1 (firstOrderMultiIndex u')) g
          (Fin.cons a (clampBox (Fin.tail c) (Fin.tail t) y))
      let mapBox : ℝ × (Fin s → ℝ) → Fin (s + 1) → ℝ :=
        fun p ↦ Fin.cons p.1 (clampBox (Fin.tail c) (Fin.tail t) p.2)
      have hmem_box : ∀ p : ℝ × (Fin s → ℝ), p ∈ Set.Icc α₀ β₀ ×ˢ unitCube s →
          mapBox p ∈ S := fun p hp ↦ by
        refine hbox fun i _ ↦ ?_
        refine Fin.cases (by simpa [mapBox, ← hαβ_eq] using hp.1) (fun j ↦ ?_) i
        simpa [mapBox, Fin.tail] using clampBox_mem_pi_uIcc (Fin.tail c) (Fin.tail t) p.2 j trivial
      have hmap_cont : Continuous mapBox :=
        continuous_finCons (f := fun p : ℝ × (Fin s → ℝ) ↦ p.1)
          (g := fun p : ℝ × (Fin s → ℝ) ↦ clampBox (Fin.tail c) (Fin.tail t) p.2)
          _root_.continuous_fst
          ((continuous_clampBox (Fin.tail c) (Fin.tail t)).comp _root_.continuous_snd)
      have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc α₀ β₀ ×ˢ unitCube s) :=
        (hg.1 _ fun i ↦ Fin.cases (Nat.zero_le 1) (firstOrderMultiIndex_le_one u') i).comp
          hmap_cont.continuousOn hmem_box
      have hG'_cont : ContinuousOn (Function.uncurry G') (Set.Icc α₀ β₀ ×ˢ unitCube s) :=
        (hg.1 _ fun i ↦ Fin.cases le_rfl (firstOrderMultiIndex_le_one u') i).comp
          hmap_cont.continuousOn hmem_box
      rw [← orientedBoxIntegral_clampBox (insZero' u') c t]
      have hcont_cl : Continuous (fun x : Fin (s + 1) → ℝ ↦
          mixedPartialDeriv (firstOrderMultiIndex (insZero' u')) g (clampBox c t x)) :=
        ((hg.1 _ (firstOrderMultiIndex_le_one _)).comp_continuous (continuous_clampBox c t)
          fun x ↦ hbox (clampBox_mem_pi_uIcc c t x))
      have hint_z : Integrable (fun z ↦ mixedPartialDeriv
            (firstOrderMultiIndex (insZero' u')) g (clampBox c t (coordGlue (insZero' u') z c)))
          (ProbabilityTheory.uniformCubeMeasure (s + 1)) := by
        rw [uniformCubeMeasure_eq_restrict_unitCube]
        exact integrableOn_unitCube_of_continuousOn
          (hcont_cl.comp (continuous_coordGlue _ c)).continuousOn
      rw [orientedBoxIntegral_insert_zero u' hc0 ht0 hint_z]
      have hcongr : ∫ a in (c 0)..(t 0),
          orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
            (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex (insZero' u')) g
              (clampBox c t (Fin.cons a y))) =
          ∫ a in (c 0)..(t 0),
            orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G' a) := by
        refine intervalIntegral.integral_congr fun a ha ↦ ?_
        congr 1; ext y
        simp only [G', hν1, clampBox_cons ha y]
      have hderiv_slice : ∀ y ∈ unitCube s, ∀ a ∈ Set.Ioo α₀ β₀,
          HasDerivAt (fun w ↦ G w y) (G' a y) a := fun y _ a ha ↦ by
        have haS : Fin.cons a (clampBox (Fin.tail c) (Fin.tail t) y) ∈ S :=
          hbox_tail a (by rw [← hαβ_eq]; exact Set.Ioo_subset_Icc_self ha)
            (clampBox_mem_pi_uIcc _ _ _)
        exact hg.2.1 0 (firstOrderMultiIndex u') Nat.zero_lt_one (firstOrderMultiIndex_le_one u')
          a (clampBox (Fin.tail c) (Fin.tail t) y) haS
      have hftc : ∫ a in (c 0)..(t 0), orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G' a) =
          orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G (t 0)) -
          orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G (c 0)) :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right
          (by simpa only [hαβ_eq] using continuousOn_orientedBoxIntegral_slice' u' hc' hG_cont)
          (fun a ha ↦ (hasDerivAt_orientedBoxIntegral_slice' u' hc' hG_cont hG'_cont
            hderiv_slice ha).hasDerivWithinAt)
          (ContinuousOn.intervalIntegrable
            (by simpa only [hαβ_eq] using continuousOn_orientedBoxIntegral_slice' u' hc' hG'_cont))
      have hG0 : ∀ a, orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G a) =
          orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
            (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
              (fun z ↦ g (Fin.cons a z)) y) := fun a ↦ by
        have heq : G a = fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
            (fun z ↦ g (Fin.cons a z)) (clampBox (Fin.tail c) (Fin.tail t) y) := by
          ext y; dsimp only [G]; rw [mixedPartialDeriv_cons, iteratedDeriv_zero]
        rw [heq, orientedBoxIntegral_clampBox u' (Fin.tail c) (Fin.tail t)]
      rw [hcongr, hftc, hG0 (t 0), hG0 (c 0)]
    simp_rw [hwith0_term]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin s))),
      orientedBoxIntegral_empty, orientedBoxIntegral_empty]
    simp only [firstOrderMultiIndex_empty, mixedPartialDeriv_zero_order, Finset.sum_sub_distrib]
    have hgt : g t = g (Fin.cons (t 0) (Fin.tail t)) := by rw [Fin.cons_self_tail]
    have hih_t0 := eq_anchoredExtension_of_isMixedSmoothOn_box hslice_t0 hc' ht'
      (hbox_tail (t 0) Set.right_mem_uIcc)
    have hih_c0 := eq_anchoredExtension_of_isMixedSmoothOn_box hslice_c0 hc' ht'
      (hbox_tail (c 0) Set.left_mem_uIcc)
    rw [anchoredExtension_apply] at hih_t0 hih_c0
    linarith [hgt, hih_t0, hih_c0]

/-- **Multidimensional Anchored Fundamental Theorem of Calculus** on any open sub-cube
`∏ j, (a j, b j) ⊆ [0, 1]^s` for mixed `C^1` functions `IsMixedSmoothOn 1 g`. -/
theorem eq_anchoredExtension_of_isMixedSmoothOn_pi_Ioo {s : ℕ} {a b : Fin s → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, b j ≤ 1) {g : (Fin s → ℝ) → ℝ}
    (hg : IsMixedSmoothOn 1 g (Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j)))
    {c t : Fin s → ℝ}
    (hc : c ∈ Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)))
    (ht : t ∈ Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j))) :
    g t = anchoredExtension (g c) c
      (fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z) t := by
  refine eq_anchoredExtension_of_isMixedSmoothOn_box hg
    (fun j _ ↦ ⟨(ha j).trans (hc j trivial).1.le, (hc j trivial).2.le.trans (hb j)⟩)
    (fun j _ ↦ ⟨(ha j).trans (ht j trivial).1.le, (ht j trivial).2.le.trans (hb j)⟩)
    fun x hx j _ ↦ ?_
  have hxj := hx j trivial
  dsimp only at hxj; rw [← Set.Icc_min_max] at hxj
  exact ⟨(lt_min (hc j trivial).1 (ht j trivial).1).trans_le hxj.1,
    hxj.2.trans_lt (max_lt (hc j trivial).2 (ht j trivial).2)⟩

/-- **Multidimensional Anchored Fundamental Theorem of Calculus** on the open unit cube
`(0, 1)^s` for mixed `C^1` functions: every `g` satisfying `IsMixedSmoothOn 1 g ((0, 1)^s)`
equals its `anchoredExtension` anchored at any `c ∈ (0, 1)^s` across all `t ∈ (0, 1)^s`. -/
theorem eq_anchoredExtension_of_isMixedSmoothOn {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : IsMixedSmoothOn 1 g (Set.pi Set.univ fun _ : Fin s ↦ Set.Ioo (0 : ℝ) 1))
    {c t : Fin s → ℝ}
    (hc : c ∈ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1))
    (ht : t ∈ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1)) :
    g t = anchoredExtension (g c) c
      (fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z) t :=
  eq_anchoredExtension_of_isMixedSmoothOn_pi_Ioo (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hg hc ht

/-- **Multidimensional Anchored Fundamental Theorem of Calculus** on the open unit cube
`(0, 1)^s`: every `g` that is `C^∞` on `(0, 1)^s` equals its `anchoredExtension` anchored at any
`c ∈ (0, 1)^s` across all `t ∈ (0, 1)^s`. -/
theorem eq_anchoredExtension_of_contDiffOn {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1))
    {c t : Fin s → ℝ}
    (hc : c ∈ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1))
    (ht : t ∈ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1)) :
    g t = anchoredExtension (g c) c
      (fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z) t :=
  eq_anchoredExtension_of_isMixedSmoothOn
    (isMixedSmoothOn_of_contDiffOn 1
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo) hg)
    hc ht

/-! ### 3. Strict Generality Witnesses Separating Smoothness Classes -/

/-- Strict generality witness (boundary blow-up): `g x = (x 0)⁻¹` on `Fin 1 → ℝ` satisfies
`IsMixedSmoothOn 1 g ((0, 1)^1)` while failing `IsMixedSmooth 1 g` on `[0, 1]^1`. -/
theorem exists_isMixedSmoothOn_not_isMixedSmooth :
    ∃ g : (Fin 1 → ℝ) → ℝ,
      IsMixedSmoothOn 1 g (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) ∧
      ¬ IsMixedSmooth 1 g := by
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0)⁻¹
  refine ⟨g, ?_, ?_⟩
  · refine ⟨fun ν hν ↦ ?_, fun j ν' hj _ t y hty ↦ ?_, fun _ _ ↦ trivial⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hν 0) with h0 | h1
      · have hν0 : ν = 0 := by ext i; fin_cases i; exact h0
        rw [hν0]
        exact ((continuous_apply 0).continuousOn.inv₀ fun x hx ↦ (hx 0 trivial).1.ne').congr
          fun x _ ↦ by simp [g]
      · have hν1 : ν = ![1] := by ext i; fin_cases i; exact h1
        rw [hν1]
        refine (((continuous_apply 0).pow 2).continuousOn.inv₀
          fun x hx ↦ pow_ne_zero 2 (hx 0 trivial).1.ne').neg.congr fun x hx ↦ ?_
        rw [mixedPartialDeriv_succ]
        simp_rw [mixedPartialDeriv_zero_dim]
        simp only [Matrix.cons_val_zero, iteratedDeriv_one, g, Fin.cons_zero,
          Pi.neg_apply, Pi.inv_apply, Pi.pow_apply]
        exact (hasDerivAt_inv (hx 0 trivial).1.ne').deriv
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      have hc0 : (Fin.cons (0 : ℕ) ν' : Fin 1 → ℕ) = 0 := by ext i; fin_cases i; rfl
      have hc1 : (Fin.cons (1 : ℕ) ν' : Fin 1 → ℕ) = ![1] := by ext i; fin_cases i; rfl
      have htne : t ≠ 0 := (hty 0 trivial).1.ne'
      rw [hc0, hc1, mixedPartialDeriv_succ]
      simp_rw [mixedPartialDeriv_zero_dim]
      simp only [Matrix.cons_val_zero, iteratedDeriv_one, Fin.cons_zero]
      have hderiv_val : deriv (fun r ↦ g (Fin.cons r y)) t = -(t ^ 2)⁻¹ :=
        (hasDerivAt_inv htne).deriv
      rw [Fin.tail_cons, hderiv_val]
      exact (hasDerivAt_inv htne).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [g])
  · intro hms
    have hcont_g : ContinuousOn g (unitCube 1) := isMixedSmooth_continuousOn hms
    have hslice_cont : ContinuousWithinAt (fun r : ℝ ↦ g (fun _ ↦ r)) (Set.Icc 0 1) 0 := by
      have hm : Continuous (fun r : ℝ ↦ (fun _ : Fin 1 ↦ r)) :=
        continuous_pi fun _ ↦ continuous_id
      exact (hcont_g.comp hm.continuousOn fun r hr _ _ ↦ hr).continuousWithinAt
        ⟨le_rfl, zero_le_one⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop
        (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun n ↦ ⟨by positivity,
          div_le_one_of_le₀ (by linarith) (by positivity)⟩)
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop (𝓝 0) := by
      have h1 := hslice_cont.tendsto.comp htend
      simpa only [Function.comp_def, g, one_div, inv_inv, inv_zero] using h1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    have hlt := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith [hlt.2]

/-- Strict generality witness (interior `C^1` cusp): `g x = max (x 0 - 1 / 2) 0 ^ 2` on
`Fin 1 → ℝ` satisfies `IsMixedSmoothOn 1 g ((0, 1)^1)` while failing
`ContDiffOn ℝ ∞ g ((0, 1)^1)`. -/
theorem exists_isMixedSmoothOn_not_contDiffOn :
    ∃ g : (Fin 1 → ℝ) → ℝ,
      IsMixedSmoothOn 1 g (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) ∧
      ¬ ContDiffOn ℝ ∞ g (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) := by
  let φ : ℝ → ℝ := fun u ↦ (max (u - 1 / 2) 0) ^ 2
  let φ' : ℝ → ℝ := fun u ↦ 2 * max (u - 1 / 2) 0
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ φ (x 0)
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
    rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
    · have hev : φ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with v (hv : v < 1 / 2)
        dsimp only [φ]
        rw [max_eq_right (sub_nonpos.mpr hv.le), sq, mul_zero]
      have h0 : φ' u = 0 := by
        dsimp only [φ']
        rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]
      rw [h0]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · have h0 : φ' (1 / 2) = 0 := by simp [φ']
      rw [h0, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨ε, hε, fun v hv hdist ↦ ?_⟩
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
      rw [Real.dist_eq, sub_zero, slope_def_field, show φ (1 / 2) = 0 by simp [φ], sub_zero]
      have hle : |max (v - 1 / 2) 0| ≤ |v - 1 / 2| := by
        rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
      have hpos : 0 < |v - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hv)
      have hsq : |φ v / (v - 1 / 2)| ≤ |v - 1 / 2| := by
        rw [abs_div, show |φ v| = |max (v - 1 / 2) 0| ^ 2 by simp [φ, sq_abs]]
        calc |max (v - 1 / 2) 0| ^ 2 / |v - 1 / 2|
            ≤ |v - 1 / 2| ^ 2 / |v - 1 / 2| :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 2) hpos.le
          _ = |v - 1 / 2| := by rw [sq, mul_div_cancel_right₀ _ hpos.ne']
      exact hsq.trans_lt (by simpa [Real.dist_eq] using hdist)
    · have hev : φ =ᶠ[𝓝 u] fun v ↦ (v - 1 / 2) ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with v (hv : 1 / 2 < v)
        dsimp only [φ]
        rw [max_eq_left (sub_nonneg.mpr hv.le)]
      have hval : φ' u = 2 * (u - 1 / 2) := by
        dsimp only [φ']
        rw [max_eq_left (sub_nonneg.mpr hgt.le)]
      have hd : HasDerivAt (fun v : ℝ ↦ (v - 1 / 2) ^ 2) (2 * (u - 1 / 2) ^ 1 * 1) u :=
        ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).pow 2
      rw [hval]; exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq hev
  have hφ_cont : Continuous φ :=
    ((continuous_id.sub continuous_const).max continuous_const).pow 2
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  refine ⟨g, ?_, ?_⟩
  · refine ⟨fun ν hν ↦ ?_, fun j ν' hj _ t y _ ↦ ?_, fun _ _ ↦ trivial⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hν 0) with h0 | h1
      · have hν0 : ν = 0 := by ext i; fin_cases i; exact h0
        rw [hν0]
        exact (hφ_cont.comp (continuous_apply 0)).continuousOn.congr fun x _ ↦ by simp [g]
      · have hν1 : ν = ![1] := by ext i; fin_cases i; exact h1
        rw [hν1]
        exact (hφ'_cont.comp (continuous_apply 0)).continuousOn.congr fun x _ ↦ by
          rw [mixedPartialDeriv_succ]
          simp_rw [mixedPartialDeriv_zero_dim]
          simp only [Matrix.cons_val_zero, iteratedDeriv_one, g, Fin.cons_zero,
            Function.comp_apply]
          exact (hφ_deriv (x 0)).deriv
    · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      have hc0 : (Fin.cons (0 : ℕ) ν' : Fin 1 → ℕ) = 0 := by ext i; fin_cases i; rfl
      have hc1 : (Fin.cons (1 : ℕ) ν' : Fin 1 → ℕ) = ![1] := by ext i; fin_cases i; rfl
      rw [hc0, hc1, mixedPartialDeriv_succ]
      simp_rw [mixedPartialDeriv_zero_dim]
      simp only [Matrix.cons_val_zero, iteratedDeriv_one, Fin.cons_zero]
      have hderiv_val : deriv (fun r ↦ g (Fin.cons r y)) t = φ' t :=
        (hφ_deriv t).deriv
      rw [Fin.tail_cons, hderiv_val]
      exact (hφ_deriv t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [g])
  · intro hcd
    let γ : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    have hγ_cd : ContDiff ℝ ∞ γ := contDiff_pi.mpr fun _ ↦ contDiff_id
    have hφ_cd : ContDiffOn ℝ ∞ φ (Set.Ioo 0 1) :=
      hcd.comp hγ_cd.contDiffOn fun t ht _ _ ↦ ht
    have hφ_at : ContDiffAt ℝ ∞ φ (1 / 2) :=
      hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))
    have hfderiv_cd : ContDiffAt ℝ ∞ (fderiv ℝ φ) (1 / 2) := hφ_at.fderiv_right (by simp)
    have hderiv_diff : DifferentiableAt ℝ φ' (1 / 2) := by
      have heq : (fun t ↦ fderiv ℝ φ t 1) = φ' := funext fun t ↦ by
        simp [(hφ_deriv t).hasFDerivAt.fderiv]
      rw [← heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp _
        hfderiv_cd).differentiableAt (by simp)
    have hd := (hderiv_diff.const_mul (1 / 2 : ℝ)).hasDerivAt
    set d : ℝ := deriv (fun y : ℝ ↦ 1 / 2 * φ' y) (1 / 2)
    have hd' : HasDerivAt (fun t : ℝ ↦ max (t - 1 / 2) 0) d (1 / 2) := by
      simpa [φ', show (fun t : ℝ ↦ (1 / 2 : ℝ) * (2 * max (t - 1 / 2) 0)) =
          fun t ↦ max (t - 1 / 2) 0 by ext t; ring] using hd
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd'
    have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) Filter.atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring_nf
    have ht_pos : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / ((n : ℝ) + 3)) Filter.atTop
        (𝓝[{(1 / 2 : ℝ)}ᶜ] (1 / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add hlim_zero)
        (Filter.Eventually.of_forall fun n ↦ by
          rw [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity])
    have ht_neg : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 3)) Filter.atTop
        (𝓝[{(1 / 2 : ℝ)}ᶜ] (1 / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.sub hlim_zero)
        (Filter.Eventually.of_forall fun n ↦ by
          rw [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity])
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 d) := by
      refine (hsl.comp ht_pos).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have hne : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      dsimp only [Function.comp_apply]
      rw [slope_def_field, add_sub_cancel_left, max_eq_left hne.le,
        sub_self (1 / 2 : ℝ), max_self, sub_zero, div_self hne.ne']
    have h0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 d) := by
      refine (hsl.comp ht_neg).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      have hne : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      dsimp only [Function.comp_apply]
      rw [slope_def_field, sub_sub_cancel_left, max_eq_right (neg_nonpos.mpr hne.le),
        sub_self (1 / 2 : ℝ), max_self, sub_zero, zero_div]
    have hd1 : (1 : ℝ) = d := tendsto_nhds_unique tendsto_const_nhds h1
    have hd0 : (0 : ℝ) = d := tendsto_nhds_unique tendsto_const_nhds h0
    linarith

end QMC

end
