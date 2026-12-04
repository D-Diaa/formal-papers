module

public import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneDefect

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Moving-Planes PDE Continuation and Critical Touching-Point Dichotomy

This module proves the Aleksandrov–Bakelman–Pucci narrow-domain continuation up to
`critLevel Ω e` (`moving_planes_nonneg_on_crit_cap`) and establishes the critical touching-point
dichotomy (`exists_critical_touching_point`, Possibility A vs Possibility B) on general bounded
open domains admitting uniform interior tangent balls along `frontier Ω`.

## Main declarations

* `TauCeti.PDE.moving_planes_nonneg_on_crit_cap`
* `TauCeti.PDE.exists_critical_touching_point`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

private lemma moving_planes_nonneg_below_crit {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {L_f : ℝ} (hLf : 0 ≤ L_f) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {lam : ℝ}
    (hfold_Ioo : ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω)
    (hw_cont : ∀ μ ∈ Ioc (infInner Ω e) lam,
      ContinuousOn (fun x ↦ u (reflectPlane e μ x) - u x) (closure (cap Ω e μ)))
    (hw_cd : ∀ μ ∈ Ioo (infInner Ω e) lam,
      ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e μ x) - u x) (cap Ω e μ))
    (hw_fr : ∀ μ ∈ Ioo (infInner Ω e) lam,
      ∀ z ∈ frontier (cap Ω e μ), 0 ≤ u (reflectPlane e μ z) - u z)
    (hw_pde : ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ z ∈ cap Ω e μ,
      |Δ (fun y ↦ u (reflectPlane e μ y) - u y) z| ≤ L_f * |u (reflectPlane e μ z) - u z|)
    (hw_strict : ∀ μ ∈ Ioo (infInner Ω e) lam,
      (∀ x ∈ cap Ω e μ, 0 ≤ u (reflectPlane e μ x) - u x) →
      ∀ x ∈ cap Ω e μ, 0 < u (reflectPlane e μ x) - u x) :
    ∀ lam_tgt ∈ Ioo (infInner Ω e) lam,
      ∀ z ∈ cap Ω e lam_tgt, 0 ≤ u (reflectPlane e lam_tgt z) - u z := by
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun μ x ↦ u (reflectPlane e μ x) - u x
  have hcap_sub : ∀ μ : ℝ, cap Ω e μ ⊆ Ω := fun _ _ hz ↦ (mem_cap_iff.mp hz).1
  have hcap_open : ∀ μ : ℝ, IsOpen (cap Ω e μ) := fun μ ↦ isOpen_cap_of_isOpen hΩ_open e μ
  let D_diam : ℝ := Metric.diam Ω + 1
  have hd_nn : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
  have hD_pos : 0 < D_diam := by
    dsimp only [D_diam]
    linarith only [hd_nn]
  obtain ⟨δ_meas, hδ_pos, hABP⟩ :=
    nonneg_of_laplacian_eq_mul_of_measure_lt (n := d) hLf hD_pos
  have hvol_Ω_lt : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top
  intro lam_tgt hlam_tgt z_tgt hz_tgt
  have hcap_iInter : (⋂ k : ℕ, cap Ω e (infInner Ω e + 1 / ((k : ℝ) + 1))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    have hy0_lt := infInner_lt_of_mem_open hΩ_open hΩ_bdd he (hcap_sub _ (hy 0))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy0_lt)
    have hyk_lt := (mem_cap_iff.mp (hy k)).2
    linarith only [hk, hyk_lt]
  have hcap_tend : Tendsto (fun k : ℕ ↦ volume (cap Ω e (infInner Ω e + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k : ℕ ↦ (hcap_open (infInner Ω e + 1 / ((k : ℝ) + 1))).measurableSet.nullMeasurableSet)
      (fun i j hij y hy ↦ mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, by
        have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        have hylt := (mem_cap_iff.mp hy).2
        linarith only [hle, hylt]⟩)
      ⟨0, ((measure_mono (hcap_sub _)).trans_lt hvol_Ω_lt).ne⟩
    rwa [hcap_iInter, measure_empty] at ht
  obtain ⟨k₀, hk₀⟩ := (hcap_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
  let η : ℝ := min (1 / ((k₀ : ℝ) + 1)) (lam_tgt - infInner Ω e)
  have hη_pos : 0 < η := lt_min (by positivity) (sub_pos.mpr hlam_tgt.1)
  have hη_start : ∀ μ ∈ Ioc (infInner Ω e) (infInner Ω e + η),
      ∀ y ∈ cap Ω e μ, 0 ≤ w μ y := fun μ hμ y hy ↦ by
    have hη_le1 : η ≤ 1 / ((k₀ : ℝ) + 1) := min_le_left _ _
    have hη_le2 : η ≤ lam_tgt - infInner Ω e := min_le_right _ _
    have hμ_Ioo : μ ∈ Ioo (infInner Ω e) lam :=
      ⟨hμ.1, by linarith only [hμ.2, hη_le2, hlam_tgt.2]⟩
    have hμ_le : μ ≤ infInner Ω e + 1 / ((k₀ : ℝ) + 1) := by linarith only [hμ.2, hη_le1]
    have hsub : cap Ω e μ ⊆ cap Ω e (infInner Ω e + 1 / ((k₀ : ℝ) + 1)) :=
      fun z hz ↦ mem_cap_iff.mpr ⟨(mem_cap_iff.mp hz).1, (mem_cap_iff.mp hz).2.trans_le hμ_le⟩
    have hdiam_le : Metric.diam (cap Ω e μ) ≤ D_diam := by
      have hm := Metric.diam_mono (hcap_sub μ) hΩ_bdd
      dsimp only [D_diam]
      linarith only [hm]
    exact hABP (hcap_open μ) (hΩ_bdd.subset (hcap_sub μ)) hdiam_le
      ((measure_mono hsub).trans_lt hk₀)
      (hw_cont μ ⟨hμ_Ioo.1, hμ_Ioo.2.le⟩) (hw_cd μ hμ_Ioo) (hw_fr μ hμ_Ioo)
      (fun z hz ↦ by
        have hp := (abs_le.mp (hw_pde μ hμ_Ioo z hz)).2
        linarith only [hp])
      y hy
  let S : Set ℝ := {μ ∈ Ioc (infInner Ω e) lam_tgt |
    ∀ ν ∈ Ioc (infInner Ω e) μ, ∀ y ∈ cap Ω e ν, 0 ≤ w ν y}
  have hS_eta : infInner Ω e + η ∈ S := by
    have hle2 : η ≤ lam_tgt - infInner Ω e := min_le_right _ _
    exact ⟨⟨by linarith only [hη_pos], by linarith only [hle2]⟩, hη_start⟩
  have hS_ne : S.Nonempty := ⟨infInner Ω e + η, hS_eta⟩
  have hS_bdd : BddAbove S := ⟨lam_tgt, fun _ hμ ↦ hμ.1.2⟩
  let lam_bar : ℝ := sSup S
  have hlam_bar_mem : lam_bar ∈ Ioc (infInner Ω e) lam_tgt :=
    ⟨(by linarith only [hη_pos] : infInner Ω e < infInner Ω e + η).trans_le
      (le_csSup hS_bdd hS_eta),
      csSup_le hS_ne fun _ hμ ↦ hμ.1.2⟩
  have hlam_bar_Ioo : lam_bar ∈ Ioo (infInner Ω e) lam :=
    ⟨hlam_bar_mem.1, hlam_bar_mem.2.trans_lt hlam_tgt.2⟩
  have hw_bar_nonneg : ∀ y ∈ cap Ω e lam_bar, 0 ≤ w lam_bar y := by
    intro y hy
    obtain ⟨μ, hμS, hμ_gt⟩ :=
      exists_lt_of_lt_csSup hS_ne (max_lt hlam_bar_mem.1 (mem_cap_iff.mp hy).2)
    have hμ_inf : infInner Ω e < μ := (le_max_left _ _).trans_lt hμ_gt
    have hμ_y : ⟪y, e⟫_ℝ < μ := (le_max_right _ _).trans_lt hμ_gt
    by_cases hμ_eq : μ = lam_bar
    · exact hμS.2 lam_bar ⟨hlam_bar_mem.1, hμ_eq.symm.le⟩ y hy
    · have hμ_lt_bar : μ < lam_bar := lt_of_le_of_ne (le_csSup hS_bdd hμS) hμ_eq
      have hμ_ge : ∀ ν ∈ Ioo μ lam_bar, 0 ≤ w ν y := fun ν hν ↦ by
        obtain ⟨μ', hμ'S, hμ'_gt⟩ := exists_lt_of_lt_csSup hS_ne hν.2
        exact hμ'S.2 ν ⟨hμ_inf.trans hν.1, hμ'_gt.le⟩ y
          (mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, hμ_y.trans hν.1⟩)
      let νseq : ℕ → ℝ := fun k ↦ max ((μ + lam_bar) / 2) (lam_bar - 1 / ((k : ℝ) + 2))
      have hν_mem : ∀ k, νseq k ∈ Ioo μ lam_bar := fun k ↦ by
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        exact ⟨lt_of_lt_of_le (by linarith only [hμ_lt_bar]) (le_max_left _ _),
          max_lt (by linarith only [hμ_lt_bar]) (by linarith only [hk_pos])⟩
      have hsub_tend : Tendsto (fun k : ℕ ↦ lam_bar - 1 / ((k : ℝ) + 2)) atTop (𝓝 lam_bar) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h2 : (fun k : ℕ ↦ lam_bar - 1 / ((k : ℝ) + 2)) =
            fun k : ℕ ↦ lam_bar - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          ext k
          push_cast
          ring
        rw [h2]
        simpa using (tendsto_const_nhds (x := lam_bar)).sub h1
      have hν_tend : Tendsto νseq atTop (𝓝 lam_bar) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
          (fun k ↦ le_max_right _ _) (fun k ↦ (hν_mem k).2.le)
      have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (νseq k) y) atTop
          (𝓝 (reflectPlane e lam_bar y)) := by
        simp_rw [reflectPlane_apply]
        exact tendsto_const_nhds.add
          ((tendsto_const_nhds.mul (hν_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
      have hw_tend : Tendsto (fun k ↦ w (νseq k) y) atTop (𝓝 (w lam_bar y)) := by
        have hu_at : ContinuousWithinAt u (closure Ω) (reflectPlane e lam_bar y) :=
          hu_cont _ (subset_closure (hfold_Ioo lam_bar hlam_bar_Ioo y hy))
        exact (hu_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hrefl_tend (Eventually.of_forall fun k ↦ subset_closure
            (hfold_Ioo (νseq k) ⟨hμ_inf.trans (hν_mem k).1,
              (hν_mem k).2.trans hlam_bar_Ioo.2⟩ y
              (mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, hμ_y.trans (hν_mem k).1⟩))))).sub
          tendsto_const_nhds
      exact ge_of_tendsto hw_tend (Eventually.of_forall fun k ↦ hμ_ge (νseq k) (hν_mem k))
  have hw_bar_pos : ∀ y ∈ cap Ω e lam_bar, 0 < w lam_bar y :=
    hw_strict lam_bar hlam_bar_Ioo hw_bar_nonneg
  by_cases hlam_lt : lam_bar < lam_tgt
  · exfalso
    have hcomp_ne : (cap Ω e lam_bar)ᶜ.Nonempty := by
      obtain ⟨M_b, hMb⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
      refine ⟨(|M_b| + 1) • e₀, fun hmem ↦ ?_⟩
      have hle := hMb _ (hcap_sub _ hmem)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one] at hle
      have habs := le_abs_self M_b
      linarith only [hle, habs]
    let Km : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun m ↦ closure Ω ∩ {y | 1 / ((m : ℝ) + 1) ≤ Metric.infDist y (cap Ω e lam_bar)ᶜ}
    have hKm_sub : ∀ m, Km m ⊆ cap Ω e lam_bar := fun m y hy ↦ by
      have hy2 : 1 / ((m : ℝ) + 1) ≤ Metric.infDist y (cap Ω e lam_bar)ᶜ := hy.2
      have hpos : 0 < Metric.infDist y (cap Ω e lam_bar)ᶜ := lt_of_lt_of_le (by positivity) hy2
      by_contra hnot
      have h0 := Metric.infDist_zero_of_mem (Set.mem_compl hnot : y ∈ (cap Ω e lam_bar)ᶜ)
      linarith only [hpos, h0]
    have hKm_comp : ∀ m, IsCompact (Km m) := fun m ↦
      hΩ_bdd.isCompact_closure.of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const
          (Metric.continuous_infDist_pt (cap Ω e lam_bar)ᶜ))) inter_subset_left
    have hdiff_iInter : (⋂ m : ℕ, (cap Ω e lam_bar \ Km m)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Set.mem_iInter] at hy
      have hy_cap : y ∈ cap Ω e lam_bar := (hy 0).1
      have hpos : 0 < Metric.infDist y (cap Ω e lam_bar)ᶜ :=
        ((hcap_open lam_bar).isClosed_compl.notMem_iff_infDist_pos hcomp_ne).mp
          (by simpa using hy_cap)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact (hy m).2 ⟨subset_closure (hcap_sub _ hy_cap), hm.le⟩
    have hdiff_tend : Tendsto (fun m : ℕ ↦ volume (cap Ω e lam_bar \ Km m)) atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun m : ℕ ↦
          ((hcap_open lam_bar).sdiff (hKm_comp m).isClosed).measurableSet.nullMeasurableSet)
        (fun i j hij ↦ Set.sdiff_subset_sdiff_right fun y hy ↦ ⟨hy.1,
          (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
            (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hy.2⟩)
        ⟨0, ((measure_mono Set.sdiff_subset).trans (measure_mono (hcap_sub _)) |>.trans_lt
          hvol_Ω_lt).ne⟩
      rwa [hdiff_iInter, measure_empty] at ht
    obtain ⟨m₀, hm₀⟩ :=
      (hdiff_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).exists
    let K := Km m₀
    have hK_sub : K ⊆ cap Ω e lam_bar := hKm_sub m₀
    have hK_comp : IsCompact K := hKm_comp m₀
    have hK_pos : ∃ δ₁ > 0, ∀ μ ∈ Icc lam_bar (min lam_tgt (lam_bar + δ₁)),
        ∀ y ∈ K, 0 < w μ y := by
      by_cases hKne : K.Nonempty
      · obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_comp.exists_isMinOn hKne
          ((hw_cont lam_bar ⟨hlam_bar_Ioo.1, hlam_bar_Ioo.2.le⟩).mono (hK_sub.trans subset_closure))
        have hm_pos : 0 < w lam_bar y₀ := hw_bar_pos y₀ (hK_sub hy₀K)
        have huc := hΩ_bdd.isCompact_closure.uniformContinuousOn_of_continuous hu_cont
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δu, hδu_pos, hδu⟩ := huc (w lam_bar y₀ / 2) (half_pos hm_pos)
        refine ⟨δu / 3, by positivity, fun μ hμ y hy ↦ ?_⟩
        have hμ_Ioo : μ ∈ Ioo (infInner Ω e) lam :=
          ⟨hlam_bar_Ioo.1.trans_le hμ.1, (hμ.2.trans (min_le_left _ _)).trans_lt hlam_tgt.2⟩
        have hy_cap : y ∈ cap Ω e μ := mem_cap_iff.mpr
          ⟨(mem_cap_iff.mp (hK_sub hy)).1, (mem_cap_iff.mp (hK_sub hy)).2.trans_le hμ.1⟩
        have hdist : dist (reflectPlane e μ y) (reflectPlane e lam_bar y) < δu := by
          have hd : (y + (2 * (μ - ⟪y, e⟫_ℝ)) • e) - (y + (2 * (lam_bar - ⟪y, e⟫_ℝ)) • e) =
              (2 * (μ - lam_bar)) • e := by
            rw [mul_sub, mul_sub, mul_sub, sub_smul, sub_smul, sub_smul]
            abel
          rw [dist_eq_norm, reflectPlane_apply, reflectPlane_apply, hd, norm_smul,
            Real.norm_of_nonneg (by linarith only [hμ.1]), he, mul_one]
          have hμ_le2 : μ ≤ lam_bar + δu / 3 := hμ.2.trans (min_le_right _ _)
          linarith only [hμ_le2, hδu_pos]
        have hclose := hδu (reflectPlane e μ y) (subset_closure (hfold_Ioo μ hμ_Ioo y hy_cap))
          (reflectPlane e lam_bar y)
          (subset_closure (hfold_Ioo lam_bar hlam_bar_Ioo y (hK_sub hy))) hdist
        rw [Real.dist_eq, abs_lt] at hclose
        have hy_ge : w lam_bar y₀ ≤ w lam_bar y := hy₀min hy
        dsimp only [w] at hy_ge ⊢
        linarith only [hclose.1, hy_ge, hm_pos]
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨1, one_pos, fun _ _ y hy ↦ by simp [hKne] at hy⟩
    obtain ⟨δ₁, hδ₁_pos, hK_pos⟩ := hK_pos
    let H : Set (EuclideanSpace ℝ (Fin d)) := {y | ⟪y, e⟫_ℝ = lam_bar}
    have hH_vol : volume H = 0 := by
      let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
        { carrier := H
          smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
            simp only [H, Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
              real_inner_smul_left, inner_sub_left] at hp₁ hp₂ hp₃ ⊢
            rw [hp₁, hp₂, sub_self, mul_zero, zero_add, hp₃] }
      have hAne : A ≠ ⊤ := fun htop ↦ by
        have hmem : (lam_bar + 1) • e ∈ (A : Set (EuclideanSpace ℝ (Fin d))) :=
          htop ▸ Set.mem_univ _
        change ⟪(lam_bar + 1) • e, e⟫_ℝ = lam_bar at hmem
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hmem
        linarith only [hmem]
      exact MeasureTheory.Measure.addHaar_affineSubspace volume A hAne
    have hstrip_iInter :
        (⋂ k : ℕ, (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar)) ⊆ H := by
      intro y hy
      rw [Set.mem_iInter] at hy
      have hy_ge : lam_bar ≤ ⟪y, e⟫_ℝ := by
        by_contra hlt
        exact (hy 0).2 (mem_cap_iff.mpr ⟨(mem_cap_iff.mp (hy 0).1).1, not_le.mp hlt⟩)
      have hy_le : ⟪y, e⟫_ℝ ≤ lam_bar := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        have hyk := (mem_cap_iff.mp (hy k).1).2
        linarith only [hyk, hk]
      exact le_antisymm hy_le hy_ge
    have hstrip_tend :
        Tendsto (fun k : ℕ ↦ volume (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar))
          atTop (𝓝 0) := by
      have h0 :
          volume (⋂ k : ℕ, (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar)) = 0 :=
        measure_mono_null hstrip_iInter hH_vol
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun k : ℕ ↦ ((hcap_open (lam_bar + 1 / ((k : ℝ) + 1))).measurableSet.diff
          (hcap_open lam_bar).measurableSet).nullMeasurableSet)
        (fun i j hij ↦ Set.sdiff_subset_sdiff_left fun y hy ↦ mem_cap_iff.mpr
          ⟨(mem_cap_iff.mp hy).1, (mem_cap_iff.mp hy).2.trans_le (by
            have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hij 1)
            linarith only [hle])⟩)
        ⟨0, ((measure_mono Set.sdiff_subset).trans (measure_mono (hcap_sub _)) |>.trans_lt
          hvol_Ω_lt).ne⟩
      rwa [h0] at ht
    obtain ⟨k₁, hk₁⟩ :=
      (hstrip_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).exists
    let δ := min δ₁ (min (1 / ((k₁ : ℝ) + 1)) (lam_tgt - lam_bar))
    have hδ_step : 0 < δ := lt_min hδ₁_pos (lt_min (by positivity) (sub_pos.mpr hlam_lt))
    have hstep : lam_bar + δ ∈ S := by
      have hδ_top : δ ≤ lam_tgt - lam_bar := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨⟨by linarith only [hlam_bar_mem.1, hδ_step], by linarith only [hδ_top]⟩,
        fun ν hν y hy ↦ ?_⟩
      by_cases hν_le : ν ≤ lam_bar
      · by_cases hν_eq : ν = lam_bar
        · exact hν_eq ▸ hw_bar_nonneg y (hν_eq ▸ hy)
        · obtain ⟨μ', hμ'S, hμ'_gt⟩ := exists_lt_of_lt_csSup hS_ne (lt_of_le_of_ne hν_le hν_eq)
          exact hμ'S.2 ν ⟨hν.1, hμ'_gt.le⟩ y hy
      · have hν_gt : lam_bar < ν := not_le.mp hν_le
        have hν_Ioo : ν ∈ Ioo (infInner Ω e) lam :=
          ⟨hν.1, (hν.2.trans (by linarith only [hδ_top])).trans_lt hlam_tgt.2⟩
        have hν_k₁ : ν ≤ lam_bar + 1 / ((k₁ : ℝ) + 1) := by
          have h1 : δ ≤ 1 / ((k₁ : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
          linarith only [hν.2, h1]
        have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
        have hν_K : ∀ z ∈ K, 0 < w ν z := hK_pos ν
          ⟨hν_gt.le, le_min (hν.2.trans (by linarith only [hδ_top]))
            (hν.2.trans (by linarith only [hδ_le1]))⟩
        by_cases hyK : y ∈ K
        · exact (hν_K y hyK).le
        · let U := cap Ω e ν \ K
          have hUo : IsOpen U := (hcap_open ν).sdiff hK_comp.isClosed
          have hUvol : volume U < ENNReal.ofReal δ_meas := by
            have hsub : U ⊆ (cap Ω e lam_bar \ K) ∪
                (cap Ω e (lam_bar + 1 / ((k₁ : ℝ) + 1)) \ cap Ω e lam_bar) := fun z hz ↦ by
              by_cases hzc : z ∈ cap Ω e lam_bar
              · exact Or.inl ⟨hzc, hz.2⟩
              · exact Or.inr ⟨mem_cap_iff.mpr ⟨(mem_cap_iff.mp hz.1).1,
                  (mem_cap_iff.mp hz.1).2.trans_le hν_k₁⟩, hzc⟩
            calc volume U
                ≤ volume (cap Ω e lam_bar \ K) +
                    volume (cap Ω e (lam_bar + 1 / ((k₁ : ℝ) + 1)) \ cap Ω e lam_bar) :=
                  (measure_mono hsub).trans (measure_union_le _ _)
              _ < ENNReal.ofReal (δ_meas / 2) + ENNReal.ofReal (δ_meas / 2) :=
                  ENNReal.add_lt_add hm₀ hk₁
              _ = ENNReal.ofReal δ_meas := by
                  rw [← ENNReal.ofReal_add (half_pos hδ_pos).le (half_pos hδ_pos).le, add_halves]
          have hU_fr : ∀ z ∈ frontier U, 0 ≤ w ν z := fun z hz ↦ by
            have hzcl : z ∈ closure (cap Ω e ν) := closure_mono Set.sdiff_subset hz.1
            have hznot : z ∉ U := by
              rw [hUo.frontier_eq] at hz
              exact hz.2
            by_cases hzcap : z ∈ cap Ω e ν
            · exact (hν_K z (by_contra fun hnot ↦ hznot ⟨hzcap, hnot⟩)).le
            · refine hw_fr ν hν_Ioo z ?_
              rw [(hcap_open ν).frontier_eq]
              exact ⟨hzcl, hzcap⟩
          have hU_sub_cap : U ⊆ cap Ω e ν := fun _ hz ↦ hz.1
          have hU_sub_Ω : U ⊆ Ω := hU_sub_cap.trans (hcap_sub ν)
          have hU_diam : Metric.diam U ≤ D_diam := by
            have hm := Metric.diam_mono hU_sub_Ω hΩ_bdd
            dsimp only [D_diam]
            linarith only [hm]
          exact hABP hUo (hΩ_bdd.subset hU_sub_Ω) hU_diam
            hUvol ((hw_cont ν ⟨hν_Ioo.1, hν_Ioo.2.le⟩).mono (closure_mono hU_sub_cap))
            ((hw_cd ν hν_Ioo).mono hU_sub_cap) hU_fr
            (fun z hz ↦ by
              have hp := (abs_le.mp (hw_pde ν hν_Ioo z hz.1)).2
              linarith only [hp])
            y ⟨hy, hyK⟩
    have hle_sup := le_csSup hS_bdd hstep
    linarith only [hle_sup, hδ_step]
  · have hlam_eq : lam_bar = lam_tgt := le_antisymm hlam_bar_mem.2 (not_lt.mp hlam_lt)
    exact hlam_eq ▸ hw_bar_nonneg z_tgt (hlam_eq.symm ▸ hz_tgt)

/-- **Moving-planes PDE continuation up to `critLevel Ω e`.** -/
theorem moving_planes_nonneg_on_crit_cap {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {L_f : ℝ} (hLf : 0 ≤ L_f)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hu_zero : ∀ z ∈ frontier Ω, u z = 0)
    (hu_lip_lap : ∀ x ∈ Ω, ∀ y ∈ Ω, |Δ u y - Δ u x| ≤ L_f * |u y - u x|)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    let lam : ℝ := critLevel Ω e
    (∀ x ∈ cap Ω e lam, 0 ≤ u (reflectPlane e lam x) - u x) ∧
    (∀ x ∈ cap Ω e lam, reflectPlane e lam x ∈ Ω) ∧
    (∀ μ : ℝ, ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e μ x) - u x)
      (Ω ∩ (reflectPlane e μ ⁻¹' Ω))) ∧
    (∀ μ : ℝ, ∀ x ∈ Ω ∩ (reflectPlane e μ ⁻¹' Ω),
      |Δ (fun y ↦ u (reflectPlane e μ y) - u y) x| ≤
        L_f * |u (reflectPlane e μ x) - u x|) := by
  intro lam
  have hu_cont : ContinuousOn u (closure Ω) :=
    fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
  have hrefl_cd : ∀ μ : ℝ, ContDiff ℝ 2 (reflectPlane e μ) := fun μ ↦ by
    have hfn : reflectPlane e μ = fun x ↦ x + (2 * (μ - ⟪x, e⟫_ℝ)) • e :=
      funext (reflectPlane_apply e μ)
    rw [hfn]
    exact contDiff_id.add
      ((contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_const))).smul
        contDiff_const)
  have hw_reg : ∀ μ : ℝ, ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e μ x) - u x)
      (Ω ∩ (reflectPlane e μ ⁻¹' Ω)) := fun μ x hx ↦ by
    have hc1 : ContDiffAt ℝ 2 (u ∘ reflectPlane e μ) x :=
      (hu_cd _ (subset_closure hx.2)).comp x (hrefl_cd μ).contDiffAt
    exact (hc1.sub (hu_cd x (subset_closure hx.1))).contDiffWithinAt
  have hw_lap : ∀ μ : ℝ, ∀ x ∈ Ω ∩ (reflectPlane e μ ⁻¹' Ω),
      |Δ (fun y ↦ u (reflectPlane e μ y) - u y) x| ≤
        L_f * |u (reflectPlane e μ x) - u x| := fun μ x hx ↦ by
    have hc1 : ContDiffAt ℝ 2 (u ∘ reflectPlane e μ) x :=
      (hu_cd _ (subset_closure hx.2)).comp x (hrefl_cd μ).contDiffAt
    have hc2 : ContDiffAt ℝ 2 u x := hu_cd x (subset_closure hx.1)
    have hsub_fn : (fun y ↦ u (reflectPlane e μ y) - u y) = (u ∘ reflectPlane e μ) - u := rfl
    have hcomp_eq : u ∘ reflectPlane e μ = u ∘ ⇑(reflectPlaneAffineEquiv he μ) :=
      funext fun y ↦ congrArg u (reflectPlaneAffineEquiv_apply he μ y).symm
    rw [hsub_fn, hc1.laplacian_sub hc2, hcomp_eq,
      congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right
        (reflectPlaneAffineEquiv he μ) u) x,
      Function.comp_apply, reflectPlaneAffineEquiv_apply he μ x]
    exact hu_lip_lap x hx.1 (reflectPlane e μ x) hx.2
  obtain ⟨h0_mem, hub⟩ := critLevel_bddAbove hΩ_open hΩ_ne hΩ_bdd he
  have hS0_ne : {μ : ℝ | infInner Ω e ≤ μ ∧
      ∀ ν ∈ Ioo (infInner Ω e) μ, ∀ x ∈ cap Ω e ν, reflectPlane e ν x ∈ Ω}.Nonempty :=
    ⟨infInner Ω e, h0_mem⟩
  have hS0_bdd : BddAbove {μ : ℝ | infInner Ω e ≤ μ ∧
      ∀ ν ∈ Ioo (infInner Ω e) μ, ∀ x ∈ cap Ω e ν, reflectPlane e ν x ∈ Ω} :=
    ⟨-infInner Ω (-e), hub⟩
  have ha_le_b : infInner Ω e ≤ lam := le_csSup hS0_bdd h0_mem
  have hcap_open : ∀ μ : ℝ, IsOpen (cap Ω e μ) := fun μ ↦ isOpen_cap_of_isOpen hΩ_open e μ
  have hfold_Ioo : ∀ μ ∈ Ioo (infInner Ω e) lam,
      ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω := fun μ hμ x hx ↦ by
    obtain ⟨m, hm_mem, hμ_lt⟩ := exists_lt_of_lt_csSup hS0_ne hμ.2
    exact hm_mem.2 μ ⟨hμ.1, hμ_lt⟩ x hx
  have hfold_cl : ∀ μ ∈ Ioc (infInner Ω e) lam,
      ∀ z ∈ closure (cap Ω e μ), reflectPlane e μ z ∈ closure Ω := fun μ hμ z hz ↦ by
    have hcont_r : Continuous (reflectPlane e μ) := (hrefl_cd μ).continuous
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_closure.preimage hcont_r)) hz
    rcases eq_or_lt_of_le hμ.2 with rfl | hμ_lt
    · obtain ⟨hxΩ, hx_lt⟩ := mem_cap_iff.mp hx
      have ha_lt_x : infInner Ω e < ⟪x, e⟫_ℝ := infInner_lt_of_mem_open hΩ_open hΩ_bdd he hxΩ
      let νseq : ℕ → ℝ := fun k ↦ max ((⟪x, e⟫_ℝ + lam) / 2) (lam - 1 / ((k : ℝ) + 1))
      have hν_in : ∀ k, νseq k ∈ Ioo (infInner Ω e) lam ∧ ⟪x, e⟫_ℝ < νseq k := fun k ↦ by
        have h1 : ⟪x, e⟫_ℝ < (⟪x, e⟫_ℝ + lam) / 2 := by linarith only [hx_lt]
        have hlt_x : ⟪x, e⟫_ℝ < νseq k := h1.trans_le (le_max_left _ _)
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨⟨ha_lt_x.trans hlt_x, max_lt (by linarith only [hx_lt])
          (by linarith only [hk_pos])⟩, hlt_x⟩
      have hν_tend : Tendsto νseq atTop (𝓝 lam) := by
        have hlo : Tendsto (fun k : ℕ ↦ lam - 1 / ((k : ℝ) + 1)) atTop (𝓝 lam) := by
          simpa using (tendsto_const_nhds (x := lam)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun k ↦ le_max_right _ _) (fun k ↦ (hν_in k).1.2.le)
      have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (νseq k) x) atTop
          (𝓝 (reflectPlane e lam x)) := by
        simp_rw [reflectPlane_apply]
        exact tendsto_const_nhds.add
          ((tendsto_const_nhds.mul (hν_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
      exact isClosed_closure.mem_of_tendsto hrefl_tend
        (Eventually.of_forall fun k ↦
          subset_closure (hfold_Ioo (νseq k) (hν_in k).1 x
            (mem_cap_iff.mpr ⟨hxΩ, (hν_in k).2⟩)))
    · exact subset_closure (hfold_Ioo μ ⟨hμ.1, hμ_lt⟩ x hx)
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun μ x ↦ u (reflectPlane e μ x) - u x
  have hw_cont : ∀ μ ∈ Ioc (infInner Ω e) lam, ContinuousOn (w μ) (closure (cap Ω e μ)) :=
    fun μ hμ ↦ (hu_cont.comp (hrefl_cd μ).continuous.continuousOn (hfold_cl μ hμ)).sub
      (hu_cont.mono (closure_mono fun _ hz ↦ (mem_cap_iff.mp hz).1))
  have hw_fr : ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ z ∈ frontier (cap Ω e μ), 0 ≤ w μ z :=
    fun μ hμ z hz ↦ by
      have hz_clΩ : z ∈ closure Ω := closure_mono (fun _ hy ↦ (mem_cap_iff.mp hy).1) hz.1
      have hz_le_μ : ⟪z, e⟫_ℝ ≤ μ := by
        refine closure_minimal (fun _ hy ↦ (mem_cap_iff.mp hy).2.le)
          (isClosed_le (Continuous.inner continuous_id continuous_const) continuous_const) hz.1
      rcases eq_or_lt_of_le hz_le_μ with hz_eq | hz_lt
      · have hrefl_self : reflectPlane e μ z = z := by
          rw [reflectPlane_apply, hz_eq, sub_self, mul_zero, zero_smul, add_zero]
        dsimp only [w]
        rw [hrefl_self, sub_self]
      · have hz_not_cap : z ∉ cap Ω e μ := by
          have h2 := hz.2
          rwa [(hcap_open μ).interior_eq] at h2
        have hz_not_Ω : z ∉ Ω := fun hzΩ ↦ hz_not_cap (mem_cap_iff.mpr ⟨hzΩ, hz_lt⟩)
        have hz_frΩ : z ∈ frontier Ω := by
          rw [frontier, hΩ_open.interior_eq]
          exact ⟨hz_clΩ, hz_not_Ω⟩
        have hrz_cl : reflectPlane e μ z ∈ closure Ω := hfold_cl μ ⟨hμ.1, hμ.2.le⟩ z hz.1
        have hu_rz_nn : 0 ≤ u (reflectPlane e μ z) := by
          by_cases hrz_in : reflectPlane e μ z ∈ Ω
          · exact (hu_pos _ hrz_in).le
          · have hrz_fr : reflectPlane e μ z ∈ frontier Ω := by
              rw [frontier, hΩ_open.interior_eq]
              exact ⟨hrz_cl, hrz_in⟩
            rw [hu_zero _ hrz_fr]
        dsimp only [w]
        rw [hu_zero z hz_frΩ, sub_zero]
        exact hu_rz_nn
  have hw_strict : ∀ μ ∈ Ioo (infInner Ω e) lam,
      (∀ x ∈ cap Ω e μ, 0 ≤ w μ x) → ∀ x ∈ cap Ω e μ, 0 < w μ x := by
    intro μ hμ hnn x₀ hx₀
    rcases eq_or_lt_of_le (hnn x₀ hx₀) with hzero | hpos
    · exfalso
      let U_c : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn (cap Ω e μ) x₀
      have hUc_sub : U_c ⊆ cap Ω e μ := connectedComponentIn_subset (cap Ω e μ) x₀
      have hUc_open : IsOpen U_c := (hcap_open μ).connectedComponentIn
      have hUc_conn : IsPreconnected U_c := isPreconnected_connectedComponentIn
      have hx₀_Uc : x₀ ∈ U_c := mem_connectedComponentIn hx₀
      have hcap_sub_sym : cap Ω e μ ⊆ Ω ∩ (reflectPlane e μ ⁻¹' Ω) :=
        fun z hz ↦ ⟨(mem_cap_iff.mp hz).1, hfold_Ioo μ hμ z hz⟩
      have hconst := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := w μ) (b := 0) (c := fun _ ↦ L_f) (U := U_c) (a := x₀)
        hUc_open hx₀_Uc hUc_conn
        (fun z hz ↦ ((hw_reg μ).contDiffAt
          ((hΩ_open.inter (hΩ_open.preimage (hrefl_cd μ).continuous)).mem_nhds
            (hcap_sub_sym (hUc_sub hz)))))
        (fun _ _ ↦ hLf)
        (fun _ _ ↦ isBoundedUnder_const)
        (fun _ _ ↦ by simpa using isBoundedUnder_const (a := (0 : ℝ)))
        (fun z hz ↦ by
          simp only [Pi.zero_apply, map_zero, add_zero]
          have h1 := (le_abs_self (Δ (w μ) z)).trans (hw_lap μ z (hcap_sub_sym (hUc_sub hz)))
          rwa [abs_of_nonneg (hnn z (hUc_sub hz))] at h1)
        hzero.symm.le (fun z hz ↦ hzero ▸ hnn z (hUc_sub hz))
      have hconst_cl : EqOn (w μ) (Function.const _ (w μ x₀)) (closure U_c) :=
        hconst.of_subset_closure ((hw_cont μ ⟨hμ.1, hμ.2.le⟩).mono (closure_mono hUc_sub))
          continuousOn_const subset_closure Subset.rfl
      obtain ⟨M_b, hMb⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
      set T_out : ℝ := ‖x₀‖ + |M_b| + 1
      have hTout_pos : 0 < T_out := by positivity
      have hout_Uc : x₀ + T_out • (-e) ∉ U_c := by
        intro hmem
        have hle := hMb _ (mem_cap_iff.mp (hUc_sub hmem)).1
        have htri : T_out - ‖x₀‖ ≤ ‖x₀ + T_out • (-e)‖ := by
          have hd : T_out • (-e) = (x₀ + T_out • (-e)) - x₀ := by abel
          have hdn : ‖T_out • (-e)‖ = ‖(x₀ + T_out • (-e)) - x₀‖ := congrArg norm hd
          have h1 := norm_sub_le (x₀ + T_out • (-e)) x₀
          have h2 : ‖T_out • (-e)‖ = T_out := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg hTout_pos.le, he, mul_one]
          linarith only [hdn, h1, h2]
        have habsM := le_abs_self M_b
        dsimp only [T_out] at htri
        linarith only [hle, htri, habsM]
      let S_out : Set ℝ := Icc 0 T_out ∩ (fun t : ℝ ↦ x₀ + t • (-e)) ⁻¹' U_cᶜ
      have hSout_closed : IsClosed S_out := isClosed_Icc.inter
        (hUc_open.isClosed_compl.preimage
          (continuous_const.add (continuous_id.smul continuous_const)))
      have hSout_ne : S_out.Nonempty := ⟨T_out, ⟨hTout_pos.le, le_rfl⟩, hout_Uc⟩
      have hSout_bdd : BddBelow S_out := ⟨0, fun _ ht ↦ ht.1.1⟩
      set t_hit : ℝ := sInf S_out
      have ht_mem : t_hit ∈ S_out := hSout_closed.csInf_mem hSout_ne hSout_bdd
      set q : EuclideanSpace ℝ (Fin d) := x₀ + t_hit • (-e)
      have hq_not_Uc : q ∉ U_c := ht_mem.2
      have ht_hit_pos : 0 < t_hit := by
        rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hp_pos
        · exfalso
          have hq_eq : q = x₀ := by
            dsimp only [q]
            rw [← h0, zero_smul, add_zero]
          exact hq_not_Uc (hq_eq ▸ hx₀_Uc)
        · exact hp_pos
      have hbefore : ∀ t ∈ Ico 0 t_hit, x₀ + t • (-e) ∈ U_c := fun t ht ↦ by
        by_contra ht_not
        have hle := csInf_le hSout_bdd ⟨⟨ht.1, ht.2.le.trans ht_mem.1.2⟩, ht_not⟩
        change t_hit ≤ t at hle
        linarith only [hle, ht.2]
      have hq_cl_Uc : q ∈ closure U_c := by
        refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
        set s_r : ℝ := min (t_hit / 2) (r / 2)
        have hsr_pos : 0 < s_r := lt_min (half_pos ht_hit_pos) (half_pos hr)
        have hsr_le1 : s_r ≤ t_hit / 2 := min_le_left _ _
        have hsr_le2 : s_r ≤ r / 2 := min_le_right _ _
        have htr_mem : t_hit - s_r ∈ Ico 0 t_hit :=
          ⟨by linarith only [hsr_le1, ht_hit_pos], by linarith only [hsr_pos]⟩
        refine ⟨x₀ + (t_hit - s_r) • (-e), hbefore _ htr_mem, ?_⟩
        have hd : q - (x₀ + (t_hit - s_r) • (-e)) = s_r • (-e) := by
          dsimp only [q]
          rw [sub_smul]
          abel
        rw [dist_eq_norm, hd, norm_smul, norm_neg, Real.norm_of_nonneg hsr_pos.le, he, mul_one]
        linarith only [hsr_le2, hr]
      have hq_not_cap : q ∉ cap Ω e μ := by
        intro hq_cap
        obtain ⟨r_q, hr_q, hbq⟩ := Metric.isOpen_iff.mp (hcap_open μ) q hq_cap
        obtain ⟨z_in, hz_Uc, hz_dist⟩ := Metric.mem_closure_iff.mp hq_cl_Uc r_q hr_q
        have hconn_u : IsPreconnected (U_c ∪ ball q r_q) :=
          hUc_conn.union' ⟨z_in, hz_Uc, mem_ball_comm.mp hz_dist⟩
            (convex_ball q r_q).isPreconnected
        have hsub_u : U_c ∪ ball q r_q ⊆ cap Ω e μ := union_subset hUc_sub hbq
        have hmax_u : U_c ∪ ball q r_q ⊆ U_c := by
          have heq_cc : connectedComponentIn (cap Ω e μ) x₀ =
              connectedComponentIn (cap Ω e μ) z_in :=
            connectedComponentIn_eq hz_Uc
          change U_c ∪ ball q r_q ⊆ connectedComponentIn (cap Ω e μ) x₀
          rw [heq_cc]
          exact hconn_u.subset_connectedComponentIn (Or.inl hz_Uc) hsub_u
        exact hq_not_Uc (hmax_u (Or.inr (mem_ball_self hr_q)))
      have hq_lt_μ : ⟪q, e⟫_ℝ < μ := by
        dsimp only [q]
        rw [inner_add_left, smul_neg, inner_neg_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        have hx₀_lt := (mem_cap_iff.mp hx₀).2
        linarith only [hx₀_lt, ht_hit_pos]
      have hq_clΩ : q ∈ closure Ω :=
        closure_mono (hUc_sub.trans fun _ hy ↦ (mem_cap_iff.mp hy).1) hq_cl_Uc
      have hq_frΩ : q ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]
        exact ⟨hq_clΩ, fun hqΩ ↦ hq_not_cap (mem_cap_iff.mpr ⟨hqΩ, hq_lt_μ⟩)⟩
      set s_sh : ℝ := min (min (t_hit / 2) (lam - μ)) (μ - ⟪q, e⟫_ℝ)
      have hs_sh_pos : 0 < s_sh :=
        lt_min (lt_min (half_pos ht_hit_pos) (sub_pos.mpr hμ.2)) (sub_pos.mpr hq_lt_μ)
      have hs_le1 : s_sh ≤ t_hit / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hs_le2 : s_sh ≤ lam - μ := (min_le_left _ _).trans (min_le_right _ _)
      have hs_le3 : s_sh ≤ μ - ⟪q, e⟫_ℝ := min_le_right _ _
      have ht_prev_mem : t_hit - s_sh ∈ Ico 0 t_hit :=
        ⟨by linarith only [hs_le1, ht_hit_pos], by linarith only [hs_sh_pos]⟩
      have hy_eq : x₀ + (t_hit - s_sh) • (-e) = q + s_sh • e := by
        dsimp only [q]
        rw [sub_smul, smul_neg, smul_neg]
        abel
      have hy_Ω : q + s_sh • e ∈ Ω :=
        (mem_cap_iff.mp (hUc_sub (hy_eq ▸ hbefore _ ht_prev_mem))).1
      set μ' : ℝ := μ + s_sh / 2
      have hμ'_mem : μ' ∈ Ioo (infInner Ω e) lam := by
        refine ⟨?_, ?_⟩
        · dsimp only [μ']
          linarith only [hμ.1, hs_sh_pos]
        · dsimp only [μ']
          linarith only [hs_le2, hs_sh_pos]
      have hy_cap' : q + s_sh • e ∈ cap Ω e μ' := by
        refine mem_cap_iff.mpr ⟨hy_Ω, ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        dsimp only [μ']
        linarith only [hs_le3, hs_sh_pos]
      have hrefl_eq : reflectPlane e μ' (q + s_sh • e) = reflectPlane e μ q := by
        rw [reflectPlane_apply, reflectPlane_apply, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        have hc : 2 * (μ' - (⟪q, e⟫_ℝ + s_sh)) = 2 * (μ - ⟪q, e⟫_ℝ) - s_sh := by
          dsimp only [μ']
          ring
        rw [hc, sub_smul]
        abel
      have hrz_Ω : reflectPlane e μ q ∈ Ω :=
        hrefl_eq ▸ hfold_Ioo μ' hμ'_mem (q + s_sh • e) hy_cap'
      have hw_q_zero : w μ q = 0 := by
        have h1 : w μ q = w μ x₀ := hconst_cl hq_cl_Uc
        rw [h1, ← hzero]
      dsimp only [w] at hw_q_zero
      rw [hu_zero q hq_frΩ, sub_zero] at hw_q_zero
      exact (hu_pos _ hrz_Ω).ne' hw_q_zero
    · exact hpos
  have hw_Ioo : ∀ μ ∈ Ioo (infInner Ω e) lam, ∀ z ∈ cap Ω e μ, 0 ≤ w μ z :=
    moving_planes_nonneg_below_crit hΩ_open hΩ_bdd hLf hu_cont he hfold_Ioo hw_cont
      (fun μ hμ ↦ (hw_reg μ).mono fun z hz ↦ ⟨(mem_cap_iff.mp hz).1, hfold_Ioo μ hμ z hz⟩)
      hw_fr
      (fun μ hμ z hz ↦ hw_lap μ z ⟨(mem_cap_iff.mp hz).1, hfold_Ioo μ hμ z hz⟩)
      hw_strict
  have hw_lam : ∀ x ∈ cap Ω e lam, 0 ≤ w lam x := by
    rcases eq_or_lt_of_le ha_le_b with hab_eq | ha_lt_b
    · intro x hx
      exfalso
      rw [← hab_eq] at hx
      exact (infInner_lt_of_mem_open hΩ_open hΩ_bdd he (mem_cap_iff.mp hx).1).not_gt
        (mem_cap_iff.mp hx).2
    · intro x hx
      obtain ⟨hxΩ, hx_lt⟩ := mem_cap_iff.mp hx
      have ha_lt_x : infInner Ω e < ⟪x, e⟫_ℝ := infInner_lt_of_mem_open hΩ_open hΩ_bdd he hxΩ
      let νseq : ℕ → ℝ := fun k ↦ max ((⟪x, e⟫_ℝ + lam) / 2) (lam - 1 / ((k : ℝ) + 1))
      have hν_in : ∀ k, νseq k ∈ Ioo (infInner Ω e) lam ∧ ⟪x, e⟫_ℝ < νseq k := fun k ↦ by
        have h1 : ⟪x, e⟫_ℝ < (⟪x, e⟫_ℝ + lam) / 2 := by linarith only [hx_lt]
        have hlt_x : ⟪x, e⟫_ℝ < νseq k := h1.trans_le (le_max_left _ _)
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨⟨ha_lt_x.trans hlt_x, max_lt (by linarith only [hx_lt])
          (by linarith only [hk_pos])⟩, hlt_x⟩
      have hν_tend : Tendsto νseq atTop (𝓝 lam) := by
        have hlo : Tendsto (fun k : ℕ ↦ lam - 1 / ((k : ℝ) + 1)) atTop (𝓝 lam) := by
          simpa using (tendsto_const_nhds (x := lam)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun k ↦ le_max_right _ _) (fun k ↦ (hν_in k).1.2.le)
      have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (νseq k) x) atTop
          (𝓝 (reflectPlane e lam x)) := by
        simp_rw [reflectPlane_apply]
        exact tendsto_const_nhds.add
          ((tendsto_const_nhds.mul (hν_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
      have hrz_cl : reflectPlane e lam x ∈ closure Ω :=
        hfold_cl lam ⟨ha_lt_b, le_rfl⟩ x (subset_closure hx)
      have hw_tend : Tendsto (fun k ↦ w (νseq k) x) atTop (𝓝 (w lam x)) := by
        have hu_at : ContinuousWithinAt u (closure Ω) (reflectPlane e lam x) := hu_cont _ hrz_cl
        exact (hu_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hrefl_tend (Eventually.of_forall fun k ↦ subset_closure
            (hfold_Ioo (νseq k) (hν_in k).1 x
              (mem_cap_iff.mpr ⟨hxΩ, (hν_in k).2⟩))))).sub tendsto_const_nhds
      exact ge_of_tendsto hw_tend
        (Eventually.of_forall fun k ↦
          hw_Ioo (νseq k) (hν_in k).1 x (mem_cap_iff.mpr ⟨hxΩ, (hν_in k).2⟩))
  have hfold_lam : ∀ x ∈ cap Ω e lam, reflectPlane e lam x ∈ Ω := by
    rcases eq_or_lt_of_le ha_le_b with hab_eq | ha_lt_b
    · intro x hx
      exfalso
      rw [← hab_eq] at hx
      exact (infInner_lt_of_mem_open hΩ_open hΩ_bdd he (mem_cap_iff.mp hx).1).not_gt
        (mem_cap_iff.mp hx).2
    · intro x hx
      by_contra hnot
      have hcl : reflectPlane e lam x ∈ closure Ω :=
        hfold_cl lam ⟨ha_lt_b, le_rfl⟩ x (subset_closure hx)
      have hfr : reflectPlane e lam x ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]
        exact ⟨hcl, hnot⟩
      have hnn := hw_lam x hx
      dsimp only [w] at hnn
      rw [hu_zero _ hfr, zero_sub] at hnn
      have hpos := hu_pos x (mem_cap_iff.mp hx).1
      linarith only [hnn, hpos]
  exact ⟨hw_lam, hfold_lam, hw_reg, hw_lap⟩

/-- **Critical moving-planes touching-point dichotomy** (Serrin 1971, Possibility A vs B). -/
theorem exists_critical_touching_point {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {r_in : ℝ} (hr_in : 0 < r_in)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z)
    (hballs : ∀ z ∈ frontier Ω, ball (z - r_in • ν z) r_in ⊆ Ω)
    {L_f : ℝ} (hLf : 0 ≤ L_f)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hu_zero : ∀ z ∈ frontier Ω, u z = 0)
    (hu_slope : ∀ z ∈ frontier Ω, 0 < -⟪gradient u z, ν z⟫_ℝ)
    (hu_lip_lap : ∀ x ∈ Ω, ∀ y ∈ Ω, |Δ u y - Δ u x| ≤ L_f * |u y - u x|)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    let lam : ℝ := critLevel Ω e
    ∃ p ∈ frontier Ω, ∃ c₀ ∈ Ω,
      ball c₀ r_in ⊆ Ω ∧
      p - c₀ = r_in • ν p ∧
      ⟪c₀, e⟫_ℝ ≤ lam ∧
      ((⟪p, e⟫_ℝ < lam ∧ reflectPlane e lam p ∈ frontier Ω ∧
          ν (reflectPlane e lam p) = ν p - (2 * ⟪ν p, e⟫_ℝ) • e) ∨
        (⟪p, e⟫_ℝ = lam ∧ ⟪c₀, e⟫_ℝ = lam ∧ ⟪ν p, e⟫_ℝ = 0)) := by
  intro lam
  obtain ⟨hcover, hdir⟩ :=
    exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hr_in hν hballs
  obtain ⟨_, ha_r_le, _, hfold_Ioo, hfold_cl_cap⟩ := hdir he
  obtain ⟨hw_nn, hfold_lam, _, _⟩ :=
    moving_planes_nonneg_on_crit_cap hΩ_open hΩ_ne hΩ_bdd hLf hu_cd hu_pos hu_zero hu_lip_lap he
  obtain ⟨_, hub⟩ := critLevel_bddAbove hΩ_open hΩ_ne hΩ_bdd he
  let S_crit : Set ℝ := {m : ℝ | infInner Ω e ≤ m ∧
    ∀ μ ∈ Ioo (infInner Ω e) m, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω}
  have hScrit_bdd : BddAbove S_crit := ⟨-infInner Ω (-e), hub⟩
  have hfail : ∀ k : ℕ, ∃ μ ∈ Ioo lam (lam + 1 / ((k : ℝ) + 1)),
      ∃ x ∈ Ω, ∃ c ∈ Ω, x ∈ ball c r_in ∧ ball c r_in ⊆ Ω ∧
        ⟪x, e⟫_ℝ < μ ∧ ⟪c, e⟫_ℝ < μ ∧ reflectPlane e μ x ∉ Ω := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnot_mem : lam + 1 / ((k : ℝ) + 1) ∉ S_crit := fun hmem ↦ by
      have hle := le_csSup hScrit_bdd hmem
      change lam + 1 / ((k : ℝ) + 1) ≤ lam at hle
      linarith only [hle, hk_pos]
    have ha_le_k : infInner Ω e ≤ lam + 1 / ((k : ℝ) + 1) := by
      linarith only [ha_r_le, hr_in, hk_pos]
    have hnot_all : ¬ ∀ μ ∈ Ioo (infInner Ω e) (lam + 1 / ((k : ℝ) + 1)),
        ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω := fun hall ↦ hnot_mem ⟨ha_le_k, hall⟩
    push Not at hnot_all
    obtain ⟨μ, hμ_in, x, hx_cap, hrefl_not⟩ := hnot_all
    have hlam_lt_μ : lam < μ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hrefl_not (hfold_lam x hx_cap)
      · exact hrefl_not (hfold_Ioo μ ⟨hμ_in.1, hlt⟩ x hx_cap)
    obtain ⟨hxΩ, hx_lt⟩ := mem_cap_iff.mp hx_cap
    obtain ⟨c, hcΩ, hxc, hc_sub⟩ := hcover x hxΩ
    have hc_lt : ⟪c, e⟫_ℝ < μ := by
      have hnot_ball : reflectPlane e μ x ∉ ball c r_in := fun hb ↦ hrefl_not (hc_sub hb)
      rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
      have hsq_ge : r_in ^ 2 ≤ ‖reflectPlane e μ x - c‖ ^ 2 :=
        pow_le_pow_left₀ hr_in.le hnot_ball 2
      rw [norm_reflectPlane_sub_sq he] at hsq_ge
      rw [mem_ball, dist_eq_norm] at hxc
      have hsq_lt : ‖x - c‖ ^ 2 < r_in ^ 2 := pow_lt_pow_left₀ hxc (norm_nonneg _) two_ne_zero
      have hprod_pos : 0 < 4 * (μ - ⟪x, e⟫_ℝ) * (μ - ⟪c, e⟫_ℝ) := by
        linarith only [hsq_ge, hsq_lt]
      have h1 : 0 < 4 * (μ - ⟪x, e⟫_ℝ) := by linarith only [hx_lt]
      have h2 : 0 < μ - ⟪c, e⟫_ℝ := pos_of_mul_pos_right hprod_pos h1.le
      linarith only [h2]
    exact ⟨μ, ⟨hlam_lt_μ, hμ_in.2⟩, x, hxΩ, c, hcΩ, hxc, hc_sub, hx_lt, hc_lt, hrefl_not⟩
  choose μseq hμseq xseq hxseq cseq hcseq hxcseq hcsub hxlt hclt hreflnot using hfail
  have hμ_tend : Tendsto μseq atTop (𝓝 lam) := by
    have hhi : Tendsto (fun k : ℕ ↦ lam + 1 / ((k : ℝ) + 1)) atTop (𝓝 lam) := by
      simpa using (tendsto_const_nhds (x := lam)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun k ↦ (hμseq k).1.le) (fun k ↦ (hμseq k).2.le)
  have hprod_cpt : IsCompact (closure Ω ×ˢ closure Ω) :=
    hΩ_bdd.isCompact_closure.prod hΩ_bdd.isCompact_closure
  obtain ⟨⟨p, c₀⟩, ⟨hp_cl, hc₀_cl⟩, φ, hφ_mono, hφ_tend⟩ :=
    hprod_cpt.tendsto_subseq (x := fun k ↦ (xseq k, cseq k))
      fun k ↦ ⟨subset_closure (hxseq k), subset_closure (hcseq k)⟩
  have hx_tend : Tendsto (fun k ↦ xseq (φ k)) atTop (𝓝 p) :=
    (continuous_fst.tendsto (p, c₀)).comp hφ_tend
  have hc_tend : Tendsto (fun k ↦ cseq (φ k)) atTop (𝓝 c₀) :=
    (continuous_snd.tendsto (p, c₀)).comp hφ_tend
  have hμ_sub : Tendsto (fun k ↦ μseq (φ k)) atTop (𝓝 lam) :=
    hμ_tend.comp hφ_mono.tendsto_atTop
  have hpc₀_le : ‖p - c₀‖ ≤ r_in := by
    refine le_of_tendsto ((hx_tend.sub hc_tend).norm) (Eventually.of_forall fun k ↦ ?_)
    have h := hxcseq (φ k)
    rw [mem_ball, dist_eq_norm] at h
    exact h.le
  have hc₀_ball : ball c₀ r_in ⊆ Ω := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    have hyn : Tendsto (fun k ↦ ‖y - cseq (φ k)‖) atTop (𝓝 ‖y - c₀‖) :=
      (tendsto_const_nhds.sub hc_tend).norm
    obtain ⟨k, hk⟩ := (hyn.eventually (Iio_mem_nhds hy)).exists
    exact hcsub (φ k) (by rwa [mem_ball, dist_eq_norm])
  have hc₀_Ω : c₀ ∈ Ω := hc₀_ball (mem_ball_self hr_in)
  have hp_le_lam : ⟪p, e⟫_ℝ ≤ lam := by
    have hsub : 0 ≤ lam - ⟪p, e⟫_ℝ :=
      ge_of_tendsto (hμ_sub.sub (hx_tend.inner tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hxlt (φ k)).le)
    linarith only [hsub]
  have hc₀_le_lam : ⟪c₀, e⟫_ℝ ≤ lam := by
    have hsub : 0 ≤ lam - ⟪c₀, e⟫_ℝ :=
      ge_of_tendsto (hμ_sub.sub (hc_tend.inner tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hclt (φ k)).le)
    linarith only [hsub]
  have hrefl_p_not : reflectPlane e lam p ∉ Ω := by
    have hrt : Tendsto (fun k ↦ reflectPlane e (μseq (φ k)) (xseq (φ k))) atTop
        (𝓝 (reflectPlane e lam p)) := by
      simp_rw [reflectPlane_apply]
      exact hx_tend.add
        ((tendsto_const_nhds.mul
          (hμ_sub.sub (hx_tend.inner tendsto_const_nhds))).smul tendsto_const_nhds)
    exact hΩ_open.isClosed_compl.mem_of_tendsto hrt
      (Eventually.of_forall fun k ↦ hreflnot (φ k))
  have hp_not_Ω : p ∉ Ω := by
    intro hpΩ
    rcases eq_or_lt_of_le hp_le_lam with hp_eq | hp_lt
    · have hrefl_self : reflectPlane e lam p = p := by
        rw [reflectPlane_apply, hp_eq, sub_self, mul_zero, zero_smul, add_zero]
      exact hrefl_p_not (by rwa [hrefl_self])
    · exact hrefl_p_not (hfold_lam p (mem_cap_iff.mpr ⟨hpΩ, hp_lt⟩))
  have hp_fr : p ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]
    exact ⟨hp_cl, hp_not_Ω⟩
  have hpc₀_eq : ‖p - c₀‖ = r_in := by
    refine le_antisymm hpc₀_le ?_
    by_contra hlt
    push Not at hlt
    exact hp_not_Ω (hc₀_ball (by rwa [mem_ball, dist_eq_norm]))
  have hp_vec : p - c₀ = r_in • ν p :=
    inner_orth_of_ball_subset_of_hasOutwardNormal hr_in hc₀_ball hpc₀_eq (hν p hp_fr)
  have hνp_u : ‖ν p‖ = 1 := by
    have hin := (hasOutwardUnitNormalAt_iff.mp (hν p hp_fr)).1
    have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at hn
  refine ⟨p, hp_fr, c₀, hc₀_Ω, hc₀_ball, hp_vec, hc₀_le_lam, ?_⟩
  rcases eq_or_lt_of_le hp_le_lam with hp_eq | hp_lt
  · right
    have hνe_nn : 0 ≤ ⟪ν p, e⟫_ℝ := by
      have hdiff : ⟪p, e⟫_ℝ - ⟪c₀, e⟫_ℝ = r_in * ⟪ν p, e⟫_ℝ := by
        rw [← inner_sub_left, hp_vec, real_inner_smul_left]
      have hnn : 0 ≤ r_in * ⟪ν p, e⟫_ℝ := by linarith only [hdiff, hp_eq, hc₀_le_lam]
      exact nonneg_of_mul_nonneg_right hnn hr_in
    have hνe_zero : ⟪ν p, e⟫_ℝ = 0 := by
      rcases eq_or_lt_of_le hνe_nn with h0 | hpos
      · exact h0.symm
      · exfalso
        set s_max : ℝ := r_in * ⟪ν p, e⟫_ℝ
        have hs_max_pos : 0 < s_max := mul_pos hr_in hpos
        have hrefl_ray : ∀ s ∈ Ioo 0 s_max, 0 ≤ u (p + s • e) - u (p - s • e) := fun s hs ↦ by
          have hz_ball : p - s • e ∈ ball c₀ r_in := by
            rw [mem_ball, dist_eq_norm]
            have hd : (p - s • e) - c₀ = r_in • ν p - s • e := by
              have h1 : (p - s • e) - c₀ = (p - c₀) - s • e := by abel
              rw [h1, hp_vec]
            have hsq : ‖(p - s • e) - c₀‖ ^ 2 < r_in ^ 2 := by
              rw [hd, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_in.le, hνp_u, mul_one,
                real_inner_smul_left, real_inner_smul_right, norm_smul,
                Real.norm_of_nonneg hs.1.le, he, mul_one]
              have h1 : 0 < s * (2 * s_max - s) :=
                mul_pos hs.1 (by linarith only [hs.2, hs_max_pos])
              dsimp only [s_max] at h1
              linarith only [h1]
            nlinarith only [hsq, norm_nonneg ((p - s • e) - c₀), hr_in]
          have hz_cap : p - s • e ∈ cap Ω e lam := by
            refine mem_cap_iff.mpr ⟨hc₀_ball hz_ball, ?_⟩
            rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
              mul_one, hp_eq]
            linarith only [hs.1]
          have hnn := hw_nn (p - s • e) hz_cap
          have hr_eq : reflectPlane e lam (p - s • e) = p + s • e := by
            rw [reflectPlane_apply, inner_sub_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, he, one_pow, mul_one, hp_eq]
            have hc : 2 * (lam - (lam - s)) = 2 * s := by ring
            rw [hc, two_mul, add_smul]
            abel
          rwa [hr_eq] at hnn
        have hu_p : DifferentiableAt ℝ u p := (hu_cd p hp_cl).differentiableAt (by decide)
        have hd_p : HasDerivAt (fun s : ℝ ↦ p + s • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
        have hd_m : HasDerivAt (fun s : ℝ ↦ p + s • (-e)) (-e) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-e)).const_add p
        have h0_p : p + (0 : ℝ) • e = p := by simp
        have h0_m : p + (0 : ℝ) • (-e) = p := by simp
        have hufd_p : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u p))
            (p + (0 : ℝ) • e) :=
          h0_p.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_p.hasGradientAt
        have hufd_m : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u p))
            (p + (0 : ℝ) • (-e)) :=
          h0_m.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_p.hasGradientAt
        have heq_p : (InnerProductSpace.toDual ℝ _ (gradient u p)) e = ⟪gradient u p, e⟫_ℝ :=
          InnerProductSpace.toDual_apply_apply
        have heq_m : (InnerProductSpace.toDual ℝ _ (gradient u p)) (-e) = -⟪gradient u p, e⟫_ℝ := by
          rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
        have hder_p := (hufd_p.comp_hasDerivAt (0 : ℝ) hd_p).congr_deriv heq_p
        have hder_m := (hufd_m.comp_hasDerivAt (0 : ℝ) hd_m).congr_deriv heq_m
        have hder_sub : HasDerivAt (fun s : ℝ ↦ u (p + s • e) - u (p + s • (-e)))
            (2 * ⟪gradient u p, e⟫_ℝ) 0 := by
          refine (hder_p.sub hder_m).congr_deriv ?_
          ring
        have hge0 : 0 ≤ 2 * ⟪gradient u p, e⟫_ℝ := by
          refine ge_of_tendsto hder_sub.tendsto_slope_zero_right ?_
          filter_upwards [Ioo_mem_nhdsGT hs_max_pos] with s hs
          simp only [smul_eq_mul, zero_add, zero_smul, add_zero, sub_self, sub_zero, smul_neg,
            ← sub_eq_add_neg]
          exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hrefl_ray s hs)
        have hcol := gradient_eq_inner_smul_of_eq_zero_frontier hu_p hu_zero (hν p hp_fr)
        have hslp := hu_slope p hp_fr
        have hneg_prod : ⟪gradient u p, e⟫_ℝ < 0 := by
          rw [hcol, real_inner_smul_left]
          exact mul_neg_of_neg_of_pos (by linarith only [hslp]) hpos
        linarith only [hge0, hneg_prod]
    have hc₀_eq : ⟪c₀, e⟫_ℝ = lam := by
      have hdiff : ⟪p, e⟫_ℝ - ⟪c₀, e⟫_ℝ = r_in * ⟪ν p, e⟫_ℝ := by
        rw [← inner_sub_left, hp_vec, real_inner_smul_left]
      rw [hνe_zero, mul_zero] at hdiff
      linarith only [hdiff, hp_eq]
    exact ⟨hp_eq, hc₀_eq, hνe_zero⟩
  · left
    set r_s : ℝ := min (r_in / 2) ((lam - ⟪p, e⟫_ℝ) / 3)
    have hr_s : 0 < r_s := lt_min (half_pos hr_in) (by linarith only [hp_lt])
    have hr_s_le1 : r_s ≤ r_in / 2 := min_le_left _ _
    have hr_s_le2 : r_s ≤ (lam - ⟪p, e⟫_ℝ) / 3 := min_le_right _ _
    let c_s : EuclideanSpace ℝ (Fin d) := p - r_s • ν p
    have hcs_sub : ball c_s r_s ⊆ cap Ω e lam := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have hz_c₀ : z ∈ ball c₀ r_in := by
        rw [mem_ball, dist_eq_norm]
        have hd : z - c₀ = (z - c_s) + (r_in - r_s) • ν p := by
          dsimp only [c_s]
          have h1 : z - c₀ = (z - (p - r_s • ν p)) + ((p - c₀) - r_s • ν p) := by abel
          rw [h1, hp_vec, sub_smul]
        have htri := norm_add_le (z - c_s) ((r_in - r_s) • ν p)
        rw [ ← hd, norm_smul, Real.norm_of_nonneg (by linarith only [hr_s_le1, hr_in]),
          hνp_u, mul_one] at htri
        linarith only [htri, hz]
      have hz_lt : ⟪z, e⟫_ℝ < lam := by
        have hd : z - p = (z - c_s) - r_s • ν p := by
          dsimp only [c_s]
          abel
        have hcs : ⟪z - p, e⟫_ℝ ≤ ‖z - p‖ := by
          have h1 := real_inner_le_norm (z - p) e
          rwa [he, mul_one] at h1
        have htri := norm_sub_le (z - c_s) (r_s • ν p)
        rw [← hd, norm_smul, Real.norm_of_nonneg hr_s.le, hνp_u, mul_one] at htri
        rw [inner_sub_left] at hcs
        linarith only [hcs, htri, hz, hr_s_le2, hp_lt]
      exact mem_cap_iff.mpr ⟨hc₀_ball hz_c₀, hz_lt⟩
    have hp_cl_cap : p ∈ closure (cap Ω e lam) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      set t_ε : ℝ := min (r_s / 2) (ε / 2)
      have ht_ε_pos : 0 < t_ε := lt_min (half_pos hr_s) (half_pos hε)
      have ht_le1 : t_ε ≤ r_s / 2 := min_le_left _ _
      have ht_le2 : t_ε ≤ ε / 2 := min_le_right _ _
      have hmem_cs : p - t_ε • ν p ∈ ball c_s r_s := by
        rw [mem_ball, dist_eq_norm]
        have hd : (p - t_ε • ν p) - c_s = (r_s - t_ε) • ν p := by
          dsimp only [c_s]
          rw [sub_smul]
          abel
        rw [hd, norm_smul, Real.norm_of_nonneg (by linarith only [ht_le1, hr_s]), hνp_u, mul_one]
        linarith only [ht_ε_pos]
      refine ⟨p - t_ε • ν p, hcs_sub hmem_cs, ?_⟩
      rw [dist_eq_norm, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg ht_ε_pos.le, hνp_u, mul_one]
      linarith only [ht_le2, hε]
    have hcont_refl : Continuous (reflectPlane e lam) :=
      ((reflectPlaneAffineEquiv he lam).continuous).congr (reflectPlaneAffineEquiv_apply he lam)
    have hp'_cl : reflectPlane e lam p ∈ closure Ω :=
      (closure_minimal (fun x hx ↦ hfold_cl_cap x hx)
        (isClosed_closure.preimage hcont_refl)) hp_cl_cap
    have hp'_fr : reflectPlane e lam p ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact ⟨hp'_cl, hrefl_p_not⟩
    have hrefl_dist : ∀ a b : EuclideanSpace ℝ (Fin d),
        ‖reflectPlane e lam a - reflectPlane e lam b‖ = ‖a - b‖ := fun a b ↦ by
      rw [← reflectPlaneAffineEquiv_apply he lam a, ← reflectPlaneAffineEquiv_apply he lam b,
        ← dist_eq_norm, (reflectPlaneAffineEquiv he lam).dist_map, dist_eq_norm]
    have hball_refl : ball (reflectPlane e lam c_s) r_s ⊆ Ω := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      let z : EuclideanSpace ℝ (Fin d) := reflectPlane e lam y
      have hzy : reflectPlane e lam z = y := reflectPlane_involutive_unit he lam y
      have hz_cs : z ∈ ball c_s r_s := by
        rw [mem_ball, dist_eq_norm]
        have h1 := hrefl_dist z c_s
        rw [hzy] at h1
        rwa [← h1]
      exact hzy ▸ hfold_lam z (hcs_sub hz_cs)
    have hp'_norm : ‖reflectPlane e lam p - reflectPlane e lam c_s‖ = r_s := by
      rw [hrefl_dist]
      have hd : p - c_s = r_s • ν p := by
        dsimp only [c_s]
        abel
      rw [hd, norm_smul, Real.norm_of_nonneg hr_s.le, hνp_u, mul_one]
    have hp'_vec := inner_orth_of_ball_subset_of_hasOutwardNormal hr_s hball_refl hp'_norm
      (hν (reflectPlane e lam p) hp'_fr)
    have hp'_calc : reflectPlane e lam p - reflectPlane e lam c_s =
        r_s • (ν p - (2 * ⟪ν p, e⟫_ℝ) • e) := by
      dsimp only [c_s]
      rw [reflectPlane_apply, reflectPlane_apply, inner_sub_left, real_inner_smul_left,
        smul_sub, smul_smul]
      have hc : 2 * (lam - ⟪p, e⟫_ℝ) - 2 * (lam - (⟪p, e⟫_ℝ - r_s * ⟪ν p, e⟫_ℝ)) =
          -(r_s * (2 * ⟪ν p, e⟫_ℝ)) := by ring
      have h1 : (p + (2 * (lam - ⟪p, e⟫_ℝ)) • e) -
          ((p - r_s • ν p) + (2 * (lam - (⟪p, e⟫_ℝ - r_s * ⟪ν p, e⟫_ℝ))) • e) =
          r_s • ν p + (2 * (lam - ⟪p, e⟫_ℝ) -
            2 * (lam - (⟪p, e⟫_ℝ - r_s * ⟪ν p, e⟫_ℝ))) • e := by
        rw [sub_smul]
        abel
      rw [h1, hc, neg_smul, ← sub_eq_add_neg]
    rw [hp'_calc] at hp'_vec
    exact ⟨hp_lt, hp'_fr, (smul_right_inj hr_s.ne').mp hp'_vec.symm⟩

end TauCeti.PDE

end
