/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CubicForwardMap

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.CauSeqFilter

/-!
# Banach Completeness of Bochner–Sobolev Spacetime Spaces

This module proves Banach completeness (`CompleteSpace`) of the Bochner–Sobolev spacetime hierarchy
`TauCeti.SpacetimeSobolev Ω s T` and of its active-source closed subspace
`TauCeti.obsSourceSubmodule R s T` (as well as arbitrary closed subsets thereof), together with a
uniform-slice convergence characterization `HyperbolicWave.tendsto_spacetimeSobolev_iff`:

1. **Uniform Slice Convergence (`HyperbolicWave.tendsto_spacetimeSobolev_iff`)**:
   convergence in `SpacetimeSobolev Ω s T` along an arbitrary filter `l` is equivalent to uniform
   convergence on `[0, max 0 T]` of every time-derivative slice `k ≤ s` in `W^{s - k, 2}(Ω)`.
2. **Banach Completeness (`HyperbolicWave.completeSpace_spacetimeSobolev`,
   `HyperbolicWave.completeSpace_obsSourceSubmodule`,
   `HyperbolicWave.completeSpace_closedSubset_obsSourceSubmodule`)**:
   Cauchy sequences in `SpacetimeSobolev Ω s T` yield uniform limits of all time-derivative slices;
   the fundamental theorem of calculus for Banach-valued interval integrals transfers the weak
   time-derivative coupling `hasDerivWithinAt_slice` to the limit, and completeness of the
   spatial Sobolev fibers `TauCeti.Wkp` closes the argument. Scoped instances are provided inside
   `HyperbolicWave`.

## Main declarations

* `HyperbolicWave.tendsto_spacetimeSobolev_iff`
* `HyperbolicWave.completeSpace_spacetimeSobolev`
* `HyperbolicWave.completeSpace_obsSourceSubmodule`
* `HyperbolicWave.completeSpace_closedSubset_obsSourceSubmodule`
* `HyperbolicWave.instCompleteSpaceSpacetimeSobolev`
* `HyperbolicWave.instCompleteSpaceObsSourceSubmodule`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §5.9.2 (Banach spaces
  involving time: `C^k([0, T]; X)`).
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4 &
  §6.3 (completeness of anisotropic spacetime Sobolev spaces).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped NNReal

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma le_sSup_sliceNorm' {Ω : Opens E3} {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev Ω s T) (k : Fin (s + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ‖u.slice k.1 (Nat.lt_succ_iff.mp k.isLt) t‖ ≤
      sSup ((fun τ ↦ ‖u.slice k.1 (Nat.lt_succ_iff.mp k.isLt) τ‖) ''
        Set.Icc 0 (max 0 T)) := by
  have hk := Nat.lt_succ_iff.mp k.isLt
  have hbdd : BddAbove ((fun τ ↦ ‖u.slice k.1 hk τ‖) '' Set.Icc 0 (max 0 T)) :=
    (isCompact_Icc.image_of_continuousOn (u.continuousOn_slice k.1 hk).norm).bddAbove
  exact le_csSup hbdd ⟨t, ht, rfl⟩

private lemma sSup_sliceNorm_nonneg' {Ω : Opens E3} {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev Ω s T) (k : Fin (s + 1)) :
    0 ≤ sSup ((fun τ ↦ ‖u.slice k.1 (Nat.lt_succ_iff.mp k.isLt) τ‖) ''
      Set.Icc 0 (max 0 T)) :=
  (norm_nonneg _).trans (le_sSup_sliceNorm' u k ⟨le_rfl, le_max_left 0 T⟩)

private lemma sSup_sliceNorm_le_norm {Ω : Opens E3} {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev Ω s T) (k : Fin (s + 1)) :
    sSup ((fun τ ↦ ‖u.slice k.1 (Nat.lt_succ_iff.mp k.isLt) τ‖) ''
      Set.Icc 0 (max 0 T)) ≤ ‖u‖ := by
  rw [TauCeti.SpacetimeSobolev.norm_def]
  exact Finset.single_le_sum (fun j _ ↦ sSup_sliceNorm_nonneg' u j) (Finset.mem_univ k)

/-- **Uniform slice convergence characterization**: along any filter `l`, a family
`u : ι → TauCeti.SpacetimeSobolev Ω s T` converges to `v` if and only if every time-derivative
slice `k ≤ s` converges uniformly on `[0, max 0 T]` in `Wkp volume Ω 2 (s - k)`. -/
theorem tendsto_spacetimeSobolev_iff {ι : Type*} {Ω : Opens E3} {s : ℕ} {T : ℝ}
    {u : ι → TauCeti.SpacetimeSobolev Ω s T} {v : TauCeti.SpacetimeSobolev Ω s T}
    {l : Filter ι} :
    Tendsto u l (𝓝 v) ↔
      ∀ (k : ℕ) (hk : k ≤ s),
        TendstoUniformlyOn (fun i t ↦ (u i).slice k hk t) (v.slice k hk) l
          (Set.Icc 0 (max 0 T)) := by
  constructor
  · intro huv k hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp huv ε hε] with i hi t ht
    rw [dist_eq_norm] at hi
    have hsub : dist (v.slice k hk t) ((u i).slice k hk t) ≤ ‖u i - v‖ := by
      rw [dist_comm, dist_eq_norm, ← TauCeti.SpacetimeSobolev.sub_slice]
      exact (u i - v).norm_slice_le k hk t
    exact hsub.trans_lt hi
  · intro hunif
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    let δ : ℝ := ε / (2 * ((s : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hall : ∀ k : Fin (s + 1), ∀ᶠ i in l, ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
        dist (v.slice k.1 (Nat.lt_succ_iff.mp k.isLt) t)
          ((u i).slice k.1 (Nat.lt_succ_iff.mp k.isLt) t) < δ := fun k ↦
      (Metric.tendstoUniformlyOn_iff.mp (hunif k.1 (Nat.lt_succ_iff.mp k.isLt))) δ hδ_pos
    filter_upwards [Filter.eventually_all.mpr hall] with i hi
    rw [dist_eq_norm, TauCeti.SpacetimeSobolev.norm_def]
    have hsum : (∑ k : Fin (s + 1),
        sSup ((fun t ↦ ‖(u i - v).slice k.1 (Nat.lt_succ_iff.mp k.isLt) t‖) ''
          Set.Icc 0 (max 0 T))) ≤ (s + 1 : ℝ) * δ := by
      refine (Finset.sum_le_sum (g := fun _ : Fin (s + 1) ↦ δ) fun k _ ↦ ?_).trans_eq ?_
      · have hne : ((fun t ↦ ‖(u i - v).slice k.1 (Nat.lt_succ_iff.mp k.isLt) t‖) ''
            Set.Icc 0 (max 0 T)).Nonempty :=
          ⟨‖(u i - v).slice k.1 (Nat.lt_succ_iff.mp k.isLt) 0‖, 0,
            ⟨le_rfl, le_max_left 0 T⟩, rfl⟩
        refine csSup_le hne ?_
        rintro _ ⟨t, ht, rfl⟩
        dsimp only
        rw [TauCeti.SpacetimeSobolev.sub_slice, ← dist_eq_norm, dist_comm]
        exact (hi k t ht).le
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
    have hlt : ((s : ℝ) + 1) * δ < ε := by
      dsimp only [δ]
      have hne : ((s : ℝ) + 1) ≠ 0 := hs1_pos.ne'
      field_simp [hne]
      linarith
    exact hsum.trans_lt hlt

private lemma hasDerivWithinAt_of_integral_sub_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ} (g d : ℝ → F)
    (hd_cont : ContinuousOn d (Set.Icc 0 T))
    (hftc : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ τ ∈ Set.Icc (0 : ℝ) T,
      g τ - g t = ∫ y in t..τ, d y) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt g (d t) (Set.Icc 0 T) t := by
  intro t ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hd_cont t ht) c hc
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Set.Icc 0 T ∩ Metric.ball t δ,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hδ_pos), ?_⟩
  rintro τ ⟨hτ_icc, hτ_ball⟩
  rw [hftc t ht τ hτ_icc]
  have hsub_eq : (∫ y in t..τ, d y) - (τ - t) • d t = ∫ y in t..τ, (d y - d t) := by
    have hi1 : IntervalIntegrable d volume t τ :=
      (hd_cont.mono (Set.uIcc_subset_Icc ht hτ_icc)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ d t) volume t τ :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const]
  rw [hsub_eq, Real.norm_eq_abs]
  have hbound : ∀ y ∈ Set.uIoc t τ, ‖d y - d t‖ ≤ c := by
    intro y hy
    have hy_uicc : y ∈ Set.uIcc t τ := Set.uIoc_subset_uIcc hy
    have hy_icc : y ∈ Set.Icc (0 : ℝ) T := Set.uIcc_subset_Icc ht hτ_icc hy_uicc
    have hy_ball : dist y t < δ := by
      have hdist_le : |y - t| ≤ |τ - t| := by
        rcases le_total t τ with hle | hle
        · rw [Set.uIcc_of_le hle] at hy_uicc
          rw [abs_of_nonneg (sub_nonneg.mpr hy_uicc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hy_uicc.2]
        · rw [Set.uIcc_of_ge hle] at hy_uicc
          rw [abs_of_nonpos (sub_nonpos.mpr hy_uicc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hy_uicc.1]
      exact (Real.dist_eq y t).symm ▸ hdist_le.trans_lt (Metric.mem_ball.mp hτ_ball)
    rw [← dist_eq_norm]
    exact (hδ hy_icc hy_ball).le
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y ↦ d y - d t) hbound

private lemma hasDerivWithinAt_singleton_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (d : F) :
    HasDerivWithinAt g d (Set.Icc (0 : ℝ) 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c _
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Set.Icc (0 : ℝ) 0, self_mem_nhdsWithin, fun τ hτ ↦ ?_⟩
  obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
  simp

/-- **Banach completeness of `TauCeti.SpacetimeSobolev Ω s T`**: every Bochner–Sobolev spacetime
space is complete under its `∑_{k = 0}^s sup_{t ∈ [0, max 0 T]} ‖∂_t^k u(t)‖_{H^{s - k}(Ω)}`
norm. -/
theorem completeSpace_spacetimeSobolev (Ω : Opens E3) (s : ℕ) (T : ℝ) :
    CompleteSpace (TauCeti.SpacetimeSobolev Ω s T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hslice_cauchy : ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ),
      CauchySeq (fun n ↦ (u n).slice k hk t) := fun k hk t ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : dist ((u m).slice k hk t) ((u n).slice k hk t) ≤ dist (u m) (u n) := by
      rw [dist_eq_norm, dist_eq_norm, ← TauCeti.SpacetimeSobolev.sub_slice]
      exact (u m - u n).norm_slice_le k hk t
    exact hd.trans_lt (hN m hm n hn)
  let limSlice : ∀ (k : ℕ), k ≤ s → ℝ → TauCeti.Wkp (volume : Measure E3) Ω 2 (s - k) :=
    fun k hk t ↦ (cauchySeq_tendsto_of_complete (hslice_cauchy k hk t)).choose
  have hlim_tendsto : ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ),
      Tendsto (fun n ↦ (u n).slice k hk t) atTop (𝓝 (limSlice k hk t)) := fun k hk t ↦
    (cauchySeq_tendsto_of_complete (hslice_cauchy k hk t)).choose_spec
  have hlim_unif : ∀ (k : ℕ) (hk : k ≤ s),
      TendstoUniformly (fun n t ↦ (u n).slice k hk t) (limSlice k hk) atTop := by
    intro k hk
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hle_half : dist (limSlice k hk t) ((u n).slice k hk t) ≤ ε / 2 := by
      have hdist_tend : Tendsto (fun m ↦ dist ((u m).slice k hk t) ((u n).slice k hk t)) atTop
          (𝓝 (dist (limSlice k hk t) ((u n).slice k hk t))) :=
        (hlim_tendsto k hk t).dist tendsto_const_nhds
      refine le_of_tendsto hdist_tend ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hd : dist ((u m).slice k hk t) ((u n).slice k hk t) ≤ dist (u m) (u n) := by
        rw [dist_eq_norm, dist_eq_norm, ← TauCeti.SpacetimeSobolev.sub_slice]
        exact (u m - u n).norm_slice_le k hk t
      exact hd.trans (hN m hm n hn).le
    exact hle_half.trans_lt (half_lt_self hε)
  have hcontOn : ∀ (k : ℕ) (hk : k ≤ s),
      ContinuousOn (limSlice k hk) (Set.Icc 0 (max 0 T)) := fun k hk ↦
    (hlim_unif k hk).tendstoUniformlyOn.continuousOn
      (Eventually.of_forall fun n ↦ (u n).continuousOn_slice k hk).frequently
  have hlt0 : ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ), t < 0 → limSlice k hk t = limSlice k hk 0 :=
    fun k hk t ht ↦ by
      refine tendsto_nhds_unique (hlim_tendsto k hk t) ?_
      simpa only [(u _).slice_of_lt_zero k hk t ht] using hlim_tendsto k hk 0
  have hgtT : ∀ (k : ℕ) (hk : k ≤ s) (t : ℝ),
      max 0 T < t → limSlice k hk t = limSlice k hk (max 0 T) := fun k hk t ht ↦ by
    refine tendsto_nhds_unique (hlim_tendsto k hk t) ?_
    simpa only [(u _).slice_of_gt_top k hk t ht] using hlim_tendsto k hk (max 0 T)
  have hderiv : ∀ (k : ℕ) (hk : k + 1 ≤ s), ∀ t ∈ Set.Icc (0 : ℝ) (max 0 T),
      HasDerivWithinAt
        (fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ k) s)
          (limSlice k (Nat.le_of_succ_le hk) τ))
        (limSlice (k + 1) hk t) (Set.Icc 0 (max 0 T)) t := by
    intro k hk t ht
    let hk' : k ≤ s := Nat.le_of_succ_le hk
    let hsub : s - (k + 1) ≤ s - k := Nat.sub_le_sub_left (Nat.le_succ k) s
    let g : ℝ → TauCeti.Wkp (volume : Measure E3) Ω 2 (s - (k + 1)) :=
      fun τ ↦ TauCeti.Wkp.lowerOrderIter hsub (limSlice k hk' τ)
    let gn : ℕ → ℝ → TauCeti.Wkp (volume : Measure E3) Ω 2 (s - (k + 1)) :=
      fun n τ ↦ TauCeti.Wkp.lowerOrderIter hsub ((u n).slice k hk' τ)
    let d : ℝ → TauCeti.Wkp (volume : Measure E3) Ω 2 (s - (k + 1)) := limSlice (k + 1) hk
    rcases le_or_gt T 0 with hT0 | hT_pos
    · have hmax : max 0 T = 0 := max_eq_left hT0
      rw [hmax] at ht ⊢
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact hasDerivWithinAt_singleton_zero g (d 0)
    · have hmax : max 0 T = T := max_eq_right hT_pos.le
      rw [hmax] at ht ⊢
      have hd_cont : ContinuousOn d (Set.Icc 0 T) := hmax ▸ hcontOn (k + 1) hk
      refine hasDerivWithinAt_of_integral_sub_eq g d hd_cont (fun a ha b hb ↦ ?_) t ht
      have hcont_k1 : ∀ n : ℕ, ContinuousOn (fun y ↦ (u n).slice (k + 1) hk y) (Set.Icc 0 T) :=
        fun n ↦ by simpa only [hmax] using (u n).continuousOn_slice (k + 1) hk
      have hftc_n : ∀ n : ℕ, gn n b - gn n a = ∫ y in a..b, (u n).slice (k + 1) hk y := by
        intro n
        have hcont_k : ContinuousOn (fun y ↦ (u n).slice k hk' y) (Set.Icc 0 T) := by
          simpa only [hmax] using (u n).continuousOn_slice k hk'
        have hc_gn : ContinuousOn (gn n) (Set.Icc 0 T) := by
          have hcL : ContinuousOn
              (⇑(TauCeti.Wkp.lowerOrderIterL (s - (k + 1)) hsub) ∘
                fun y ↦ (u n).slice k hk' y) (Set.Icc 0 T) :=
            (TauCeti.Wkp.lowerOrderIterL (s - (k + 1)) hsub).continuous.comp_continuousOn hcont_k
          simpa only [Function.comp_def, TauCeti.Wkp.lowerOrderIterL_apply] using hcL
        have hc_dn : IntervalIntegrable (fun y ↦ (u n).slice (k + 1) hk y) volume a b :=
          ((hcont_k1 n).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
        have hder_all : ∀ y ∈ Set.Ioo 0 T,
            HasDerivAt (gn n) ((u n).slice (k + 1) hk y) y := fun y hy ↦ by
          have hy_max : y ∈ Set.Icc (0 : ℝ) (max 0 T) := by
            rw [hmax]; exact ⟨hy.1.le, hy.2.le⟩
          have hnhds : Set.Icc (0 : ℝ) (max 0 T) ∈ 𝓝 y := by
            rw [hmax]; exact Icc_mem_nhds hy.1 hy.2
          exact ((u n).hasDerivWithinAt_slice k hk y hy_max).hasDerivAt hnhds
        rcases le_total a b with hab | hab
        · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
            (hc_gn.mono (Set.Icc_subset_Icc ha.1 hb.2))
            (fun y hy ↦ hder_all y ⟨ha.1.trans_lt hy.1, hy.2.trans_le hb.2⟩) hc_dn).symm
        · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
            (hc_gn.mono (Set.Icc_subset_Icc hb.1 ha.2))
            (fun y hy ↦ hder_all y ⟨hb.1.trans_lt hy.1, hy.2.trans_le ha.2⟩) hc_dn.symm
          rw [intervalIntegral.integral_symm b a, hint]
          abel
      have htend_lhs : Tendsto (fun n ↦ gn n b - gn n a) atTop (𝓝 (g b - g a)) := by
        have hb_t :=
          ((TauCeti.Wkp.lowerOrderIterL (s - (k + 1)) hsub).continuous.tendsto _).comp
            (hlim_tendsto k hk' b)
        have ha_t :=
          ((TauCeti.Wkp.lowerOrderIterL (s - (k + 1)) hsub).continuous.tendsto _).comp
            (hlim_tendsto k hk' a)
        simpa only [Function.comp_def, TauCeti.Wkp.lowerOrderIterL_apply] using hb_t.sub ha_t
      have htend_rhs : Tendsto (fun n ↦ ∫ y in a..b, (u n).slice (k + 1) hk y) atTop
          (𝓝 (∫ y in a..b, d y)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let M : ℝ := |a - b| + 1
        have hM_pos : 0 < M := by positivity
        have hunif_k1 :=
          Metric.tendstoUniformly_iff.mp (hlim_unif (k + 1) hk) (ε / M) (by positivity)
        filter_upwards [hunif_k1] with n hn
        have hint_n : IntervalIntegrable (fun y ↦ (u n).slice (k + 1) hk y) volume a b :=
          ((hcont_k1 n).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
        have hint_d : IntervalIntegrable d volume a b :=
          (hd_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
        rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_n hint_d]
        have hbd : ∀ y ∈ Set.uIoc a b, ‖(u n).slice (k + 1) hk y - d y‖ ≤ ε / M := fun y _ ↦ by
          rw [← dist_eq_norm, dist_comm]
          exact (hn y).le
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [abs_sub_comm] at hni
        have hlt : (ε / M) * |a - b| < ε := by
          have h1 : (ε / M) * |a - b| ≤ (ε / M) * (M - 1) := by
            gcongr; dsimp only [M]; linarith
          have h2 : (ε / M) * (M - 1) = ε - ε / M := by
            field_simp [hM_pos.ne']
          linarith [show 0 < ε / M by positivity]
        exact hni.trans_lt hlt
      exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun n ↦ (hftc_n n).symm)
  let v : TauCeti.SpacetimeSobolev Ω s T :=
    { slice := limSlice
      continuousOn_slice := hcontOn
      slice_of_lt_zero := hlt0
      slice_of_gt_top := hgtT
      hasDerivWithinAt_slice := hderiv }
  refine ⟨v, tendsto_spacetimeSobolev_iff.mpr fun k hk ↦ (hlim_unif k hk).tendstoUniformlyOn⟩

/-- Scoped `CompleteSpace` instance for `TauCeti.SpacetimeSobolev Ω s T`. -/
scoped instance instCompleteSpaceSpacetimeSobolev (Ω : Opens E3) (s : ℕ) (T : ℝ) :
    CompleteSpace (TauCeti.SpacetimeSobolev Ω s T) :=
  completeSpace_spacetimeSobolev Ω s T

/-- **Banach completeness of `TauCeti.obsSourceSubmodule R s T`**: as a closed subspace of the
Banach space `TauCeti.SpacetimeSobolev ⊤ s T`, `obsSourceSubmodule R s T` is complete. -/
theorem completeSpace_obsSourceSubmodule (R : ℝ) (s : ℕ) (T : ℝ) :
    CompleteSpace (TauCeti.obsSourceSubmodule R s T) :=
  @IsClosed.completeSpace_coe _ _ (completeSpace_spacetimeSobolev ⊤ s T) _
    (TauCeti.isClosed_obsSourceSubmodule R s T)

/-- Scoped `CompleteSpace` instance for `TauCeti.obsSourceSubmodule R s T`. -/
scoped instance instCompleteSpaceObsSourceSubmodule (R : ℝ) (s : ℕ) (T : ℝ) :
    CompleteSpace (TauCeti.obsSourceSubmodule R s T) :=
  completeSpace_obsSourceSubmodule R s T

/-- Any closed subset `S ⊆ TauCeti.obsSourceSubmodule R s T` (such as a closed causal ball in the
Banach fixed-point argument) inherits completeness. -/
theorem completeSpace_closedSubset_obsSourceSubmodule {R : ℝ} {s : ℕ} {T : ℝ}
    {S : Set (TauCeti.obsSourceSubmodule R s T)} (hS : IsClosed S) : CompleteSpace S :=
  @IsClosed.completeSpace_coe _ _ (completeSpace_obsSourceSubmodule R s T) S hS

end HyperbolicWave

end
