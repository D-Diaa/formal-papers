module

public import PaperLib.Dynamics.Surface.LambdaStaircaseAtlas

import all PaperLib.Dynamics.Surface.AffineVeechSymmetry
import all PaperLib.Dynamics.Surface.InfiniteStaircase
import Mathlib.Topology.Connected.PathConnected

/-!
# Flat Translation Surface Realization of Hooper's `λ`-Staircase

This module proves that `InfiniteStaircaseRegular` is a connected, second-countable Hausdorff
topological space, equips its topological copy `LambdaStaircaseCarrier lam hlam` (`λ ≥ 2`) with the
translation atlas constructed in `PaperLib.Dynamics.Surface.LambdaStaircaseAtlas`, and packages the
resulting `AnalyticTranslationSurface` as `PaperLib.Dynamics.lambdaStaircaseSurface`, proving under
standard Lean axioms that it realizes `IsLambdaStaircaseSurface lam` with empty zero locus.

## Main definitions

* `PaperLib.Dynamics.LambdaStaircaseCarrier`,
  `PaperLib.Dynamics.LambdaStaircaseCarrier.homeoRegular`: topological copy of
  `InfiniteStaircaseRegular` carrying the `λ`-dependent flat translation atlas.
* `PaperLib.Dynamics.lambdaStaircaseSurface`: explicit `AnalyticTranslationSurface` realizing
  Hooper's `λ`-staircase for `2 ≤ lam`.

## Main results

* `PaperLib.Dynamics.isLambdaStaircaseSurface_lambdaStaircaseSurface`: `lambdaStaircaseSurface`
  realizes `IsLambdaStaircaseSurface lam`.
* `PaperLib.Dynamics.oneFormZeroSet_lambdaStaircaseSurface`: `oneFormZeroSet` of
  `lambdaStaircaseSurface` is empty.

## References

* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*,
  *Discrete Contin. Dyn. Syst.* **33** (2013), no. 9, 4341–4355,
  DOI `10.3934/dcds.2013.33.4341`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  *Geom. Topol.* **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
-/

public section
noncomputable section

open Complex Filter Function Set Topology TauCeti.RiemannSurface
open scoped ContDiff Manifold unitInterval

namespace PaperLib.Dynamics
open _root_.Dynamics

private abbrev Spt := ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1

private lemma spt_ext {p q : Spt} (h1 : p.1 = q.1) (hx : p.2.1.1 = q.2.1.1)
    (hy : p.2.2.1 = q.2.2.1) : p = q :=
  Prod.ext h1 (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

private lemma regPt_cont_fst : Continuous (fun p : StaircaseRegPt ↦ p.1.1) :=
  continuous_fst.comp continuous_subtype_val

private lemma regPt_cont_x : Continuous (fun p : StaircaseRegPt ↦ p.1.2.1.1) :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

private lemma regPt_cont_y : Continuous (fun p : StaircaseRegPt ↦ p.1.2.2.1) :=
  continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

private def stepFlatCoord (lam : ℝ) (n : ℤ) (x y : ℝ) : ℂ :=
  (lambdaStaircaseStepX lam n x : ℂ) + ((lambdaStepHeight lam n * y : ℝ) : ℂ) * Complex.I

/-! ### 1. Topology of `InfiniteStaircaseRegular` (`T2`, Second Countable, Path Connected) -/

/-- `InfiniteStaircaseRegular` is second-countable, covered by countably many Euclidean charts. -/
instance instSecondCountableTopologyInfiniteStaircaseRegular :
    SecondCountableTopology InfiniteStaircaseRegular := by
  let U : ℤ × Fin 4 → Set InfiniteStaircaseRegular :=
    fun i ↦ (lambdaChartIdx 2 (by norm_num) i).source
  have hsub : ∀ i, SecondCountableTopology (U i) := fun i ↦ by
    let e := lambdaChartIdx 2 (by norm_num) i
    exact e.toHomeomorphSourceTarget.isEmbedding.secondCountableTopology
  have hbasis : ∀ i, ∃ B : Set (Set (U i)), B.Countable ∧ TopologicalSpace.IsTopologicalBasis B :=
    fun i ↦ by
      let _ := hsub i
      obtain ⟨b, hc, -, hb⟩ := TopologicalSpace.exists_countable_basis (U i)
      exact ⟨b, hc, hb⟩
  let B : Set (Set InfiniteStaircaseRegular) :=
    ⋃ i, ((fun S : Set (U i) ↦ ((↑) : U i → InfiniteStaircaseRegular) '' S) '' (hbasis i).choose)
  refine ⟨⟨B, Set.countable_iUnion fun i ↦ (hbasis i).choose_spec.1.image _, ?_⟩⟩
  refine TopologicalSpace.IsTopologicalBasis.eq_generateFrom ?_
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro s hs
    obtain ⟨i, S, hS, rfl⟩ := Set.mem_iUnion.mp hs
    have hUi : IsOpen (U i) := (lambdaChartIdx 2 (by norm_num) i).open_source
    exact hUi.isOpenMap_subtype_val S ((hbasis i).choose_spec.2.isOpen hS)
  · intro q W hqW hWopen
    obtain ⟨i, hqi⟩ := exists_lambdaChartIdx_mem_source 2 (by norm_num) q
    have hWsub : IsOpen (((↑) : U i → InfiniteStaircaseRegular) ⁻¹' W) :=
      hWopen.preimage continuous_subtype_val
    obtain ⟨S, hSB, hqS, hSW⟩ :=
      (hbasis i).choose_spec.2.isOpen_iff.mp hWsub ⟨q, hqi⟩ hqW
    refine ⟨((↑) : U i → InfiniteStaircaseRegular) '' S,
      Set.mem_iUnion.mpr ⟨i, S, hSB, rfl⟩, ⟨⟨q, hqi⟩, hqS, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hSW hx

/-- Small box neighborhood in `InfiniteStaircaseRegular` around any point `q`, whose preimage in
`StaircaseRegPt` lies within L∞ distance `ε` of the fiber of `q`. -/
private lemma exists_open_nhds_fiber_ball (q : InfiniteStaircaseRegular) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set InfiniteStaircaseRegular, IsOpen U ∧ q ∈ U ∧
      ∀ p : StaircaseRegPt, staircaseRegMk p ∈ U →
        ∃ p₀ : StaircaseRegPt, staircaseRegMk p₀ = q ∧
          p.1.1 = p₀.1.1 ∧ |p.1.2.1.1 - p₀.1.2.1.1| < ε ∧ |p.1.2.2.1 - p₀.1.2.2.1| < ε := by
  have hroot : lambdaStaircaseRoot 2 = 1 := lambdaStaircaseRoot_two
  have hH : ∀ m : ℤ, lambdaStepHeight 2 m = 1 := fun m ↦ by simp [lambdaStepHeight_eq, hroot]
  have hX : ∀ (m : ℤ) (x : ℝ), lambdaStaircaseStepX 2 m x = x := fun m x ↦ by
    simp [lambdaStaircaseStepX_eq, hroot]
  have mkU (e : OpenPartialHomeomorph InfiniteStaircaseRegular ℂ) (hq : q ∈ e.source) :
      ∃ U : Set InfiniteStaircaseRegular, IsOpen U ∧ q ∈ U ∧
        ∀ p : StaircaseRegPt, staircaseRegMk p ∈ U →
          staircaseRegMk p ∈ e.source ∧
            |(e (staircaseRegMk p) - e q).re| < ε ∧ |(e (staircaseRegMk p) - e q).im| < ε := by
    obtain ⟨δ, hδpos, _⟩ := Metric.isOpen_iff.mp e.open_target (e q) (e.map_source hq)
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e q) (min δ ε),
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
      ⟨hq, Metric.mem_ball_self (lt_min hδpos hε)⟩, fun p hpU ↦ ?_⟩
    have hdist : ‖e (staircaseRegMk p) - e q‖ < ε :=
      lt_of_lt_of_le (by simpa [dist_eq_norm] using Metric.mem_ball.mp hpU.2) (min_le_right _ _)
    exact ⟨hpU.1, lt_of_le_of_lt (Complex.abs_re_le_norm _) hdist,
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hdist⟩
  obtain ⟨p₀, hp₀eq⟩ := staircaseRegMk_surjective q
  by_cases hy0 : p₀.1.2.2.1 = 0
  · have hne : p₀.1.2.1.1 ≠ 0 ∧ p₀.1.2.1.1 ≠ 1 ∧ p₀.1.2.1.1 ≠ 2 :=
      ⟨fun h ↦ p₀.2 ⟨.inl h, .inl hy0⟩, fun h ↦ p₀.2 ⟨.inr (.inl h), .inl hy0⟩,
        fun h ↦ p₀.2 ⟨.inr (.inr h), .inl hy0⟩⟩
    by_cases hx1 : p₀.1.2.1.1 < 1
    · let n := p₀.1.1 + 1
      have hx01 : p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne p₀.1.2.1.2.1 hne.1.symm, hx1⟩
      have hp₀S : (p₀.1.1 = n ∧ p₀.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p₀.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
          (p₀.1.1 = n - 1 ∧ p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p₀.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) :=
        Or.inr ⟨by omega, hx01, ⟨by linarith, by linarith⟩⟩
      obtain ⟨U, hUo, hqU, hU⟩ := mkU (lambdaChartHorizR 2 (by norm_num) n)
        (hp₀eq ▸ (mem_lambdaChartHorizR_source_iff (by norm_num) n p₀).mpr hp₀S)
      refine ⟨U, hUo, hqU, fun p hpU ↦ ?_⟩
      obtain ⟨hpS', hre, him⟩ := hU p hpU
      have hpS := (mem_lambdaChartHorizR_source_iff (by norm_num) n p).mp hpS'
      rw [lambdaChartHorizR_apply_mk (by norm_num) n hpS, ← hp₀eq,
        lambdaChartHorizR_apply_mk (by norm_num) n hp₀S] at hre him
      have hp₀n : p₀.1.1 ≠ n := by omega
      rcases hpS with ⟨hpn, hpx, hpy⟩ | ⟨hpn, hpx, hpy⟩
      · let p₀' : StaircaseRegPt :=
          ⟨(n, ⟨p₀.1.2.1.1 + 1, ⟨by linarith [hx01.1], by linarith [hx01.2]⟩⟩,
            ⟨1, by norm_num, by norm_num⟩),
            fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx01.1, hx01.2]⟩
        have heq' : staircaseRegMk p₀' = q := by
          rw [← hp₀eq]
          exact staircaseRegMk_eq_iff.mpr (Or.inr (Or.inl (generalizedStaircaseRel_iff.mpr
            (Or.inr (Or.inr ⟨rfl, hy0, by linarith [hx01.1],
              by dsimp [p₀', n]; omega, by simp [p₀']⟩)))))
        refine ⟨p₀', heq', hpn, ?_, ?_⟩
        · simpa [hpn, hp₀n, hroot, p₀', sub_sub, add_comm] using hre
        · simpa [hpn, hp₀n, hH, hy0, p₀'] using him
      · refine ⟨p₀, hp₀eq, by omega, ?_, ?_⟩
        · simpa [show p.1.1 ≠ n by omega, hp₀n, hroot] using hre
        · simpa [show p.1.1 ≠ n by omega, hp₀n, hH, hy0] using him
    · let n := p₀.1.1 - 1
      have hx12 : p₀.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 :=
        ⟨lt_of_le_of_ne (not_lt.mp hx1) hne.2.1.symm, lt_of_le_of_ne p₀.1.2.1.2.2 hne.2.2⟩
      have hp₀S : (p₀.1.1 = n ∧ p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p₀.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
          (p₀.1.1 = n + 1 ∧ p₀.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p₀.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) :=
        Or.inr ⟨by omega, hx12, ⟨by linarith, by linarith⟩⟩
      obtain ⟨U, hUo, hqU, hU⟩ := mkU (lambdaChartHorizL 2 (by norm_num) n)
        (hp₀eq ▸ (mem_lambdaChartHorizL_source_iff (by norm_num) n p₀).mpr hp₀S)
      refine ⟨U, hUo, hqU, fun p hpU ↦ ?_⟩
      obtain ⟨hpS', hre, him⟩ := hU p hpU
      have hpS := (mem_lambdaChartHorizL_source_iff (by norm_num) n p).mp hpS'
      rw [lambdaChartHorizL_apply_mk (by norm_num) n hpS, ← hp₀eq,
        lambdaChartHorizL_apply_mk (by norm_num) n hp₀S] at hre him
      have hp₀n : p₀.1.1 ≠ n := by omega
      rcases hpS with ⟨hpn, hpx, hpy⟩ | ⟨hpn, hpx, hpy⟩
      · let p₀' : StaircaseRegPt :=
          ⟨(n, ⟨p₀.1.2.1.1 - 1, ⟨by linarith [hx12.1], by linarith [hx12.2]⟩⟩,
            ⟨1, by norm_num, by norm_num⟩),
            fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx12.1, hx12.2]⟩
        have heq' : staircaseRegMk p₀' = q := by
          rw [← hp₀eq]
          exact staircaseRegMk_eq_iff.mpr (Or.inr (Or.inl (generalizedStaircaseRel_iff.mpr
            (Or.inr (Or.inl ⟨rfl, hy0, by linarith [hx12.2],
              by dsimp [p₀', n]; omega, by simp [p₀']⟩)))))
        refine ⟨p₀', heq', hpn, ?_, ?_⟩
        · simpa [hpn, hp₀n, hroot, p₀'] using hre
        · simpa [hpn, hp₀n, hH, hy0, p₀'] using him
      · refine ⟨p₀, hp₀eq, by omega, ?_, ?_⟩
        · simpa [show p.1.1 ≠ n by omega, hp₀n, hroot] using hre
        · simpa [show p.1.1 ≠ n by omega, hp₀n, hH, hy0] using him
  · by_cases hy1 : p₀.1.2.2.1 = 1
    · have hne : p₀.1.2.1.1 ≠ 0 ∧ p₀.1.2.1.1 ≠ 1 ∧ p₀.1.2.1.1 ≠ 2 :=
        ⟨fun h ↦ p₀.2 ⟨.inl h, .inr hy1⟩, fun h ↦ p₀.2 ⟨.inr (.inl h), .inr hy1⟩,
          fun h ↦ p₀.2 ⟨.inr (.inr h), .inr hy1⟩⟩
      by_cases hx1 : p₀.1.2.1.1 < 1
      · let n := p₀.1.1
        have hx01 : p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne p₀.1.2.1.2.1 hne.1.symm, hx1⟩
        have hp₀S : (p₀.1.1 = n ∧ p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p₀.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
            (p₀.1.1 = n + 1 ∧ p₀.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p₀.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) :=
          Or.inl ⟨rfl, hx01, ⟨by linarith, by linarith⟩⟩
        obtain ⟨U, hUo, hqU, hU⟩ := mkU (lambdaChartHorizL 2 (by norm_num) n)
          (hp₀eq ▸ (mem_lambdaChartHorizL_source_iff (by norm_num) n p₀).mpr hp₀S)
        refine ⟨U, hUo, hqU, fun p hpU ↦ ?_⟩
        obtain ⟨hpS', hre, him⟩ := hU p hpU
        have hpS := (mem_lambdaChartHorizL_source_iff (by norm_num) n p).mp hpS'
        rw [lambdaChartHorizL_apply_mk (by norm_num) n hpS, ← hp₀eq,
          lambdaChartHorizL_apply_mk (by norm_num) n hp₀S] at hre him
        rcases hpS with ⟨hpn, hpx, hpy⟩ | ⟨hpn, hpx, hpy⟩
        · refine ⟨p₀, hp₀eq, hpn, ?_, ?_⟩
          · simpa [hpn, n, hroot] using hre
          · simpa [hpn, n, hH, hy1] using him
        · let p₀' : StaircaseRegPt :=
            ⟨(n + 1, ⟨p₀.1.2.1.1 + 1, ⟨by linarith [hx01.1], by linarith [hx01.2]⟩⟩,
              ⟨0, by norm_num, by norm_num⟩),
              fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx01.1, hx01.2]⟩
          have heq' : staircaseRegMk p₀' = q := by
            rw [← hp₀eq]
            exact staircaseRegMk_eq_iff.mpr (Or.inr (Or.inr (generalizedStaircaseRel_iff.mpr
              (Or.inr (Or.inl ⟨hy1, rfl, hx01.2.le, rfl, rfl⟩)))))
          refine ⟨p₀', heq', hpn, ?_, ?_⟩
          · simpa [show p.1.1 ≠ n by omega, n, hroot, p₀', sub_sub, add_comm] using hre
          · simpa [show p.1.1 ≠ n by omega, n, hH, hy1, p₀'] using him
      · let n := p₀.1.1
        have hx12 : p₀.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 :=
          ⟨lt_of_le_of_ne (not_lt.mp hx1) hne.2.1.symm, lt_of_le_of_ne p₀.1.2.1.2.2 hne.2.2⟩
        have hp₀S : (p₀.1.1 = n ∧ p₀.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p₀.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
            (p₀.1.1 = n - 1 ∧ p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p₀.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) :=
          Or.inl ⟨rfl, hx12, ⟨by linarith, by linarith⟩⟩
        obtain ⟨U, hUo, hqU, hU⟩ := mkU (lambdaChartHorizR 2 (by norm_num) n)
          (hp₀eq ▸ (mem_lambdaChartHorizR_source_iff (by norm_num) n p₀).mpr hp₀S)
        refine ⟨U, hUo, hqU, fun p hpU ↦ ?_⟩
        obtain ⟨hpS', hre, him⟩ := hU p hpU
        have hpS := (mem_lambdaChartHorizR_source_iff (by norm_num) n p).mp hpS'
        rw [lambdaChartHorizR_apply_mk (by norm_num) n hpS, ← hp₀eq,
          lambdaChartHorizR_apply_mk (by norm_num) n hp₀S] at hre him
        rcases hpS with ⟨hpn, hpx, hpy⟩ | ⟨hpn, hpx, hpy⟩
        · refine ⟨p₀, hp₀eq, hpn, ?_, ?_⟩
          · simpa [hpn, n, hroot] using hre
          · simpa [hpn, n, hH, hy1] using him
        · let p₀' : StaircaseRegPt :=
            ⟨(n - 1, ⟨p₀.1.2.1.1 - 1, ⟨by linarith [hx12.1], by linarith [hx12.2]⟩⟩,
              ⟨0, by norm_num, by norm_num⟩),
              fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx12.1, hx12.2]⟩
          have heq' : staircaseRegMk p₀' = q := by
            rw [← hp₀eq]
            exact staircaseRegMk_eq_iff.mpr (Or.inr (Or.inr (generalizedStaircaseRel_iff.mpr
              (Or.inr (Or.inr ⟨hy1, rfl, hx12.1.le, rfl, rfl⟩)))))
          refine ⟨p₀', heq', hpn, ?_, ?_⟩
          · simpa [show p.1.1 ≠ n by omega, n, hroot, p₀'] using hre
          · simpa [show p.1.1 ≠ n by omega, n, hH, hy1, p₀'] using him
    · have hyIoo : p₀.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne p₀.1.2.2.2.1 (Ne.symm hy0), lt_of_le_of_ne p₀.1.2.2.2.2 hy1⟩
      by_cases hx02 : p₀.1.2.1.1 = 0 ∨ p₀.1.2.1.1 = 2
      · let n := p₀.1.1
        have hp₀x1 : p₀.1.2.1.1 ≠ 1 := by rcases hx02 with h | h <;> linarith
        obtain ⟨U, hUo, hqU, hU⟩ := mkU (lambdaChartVert 2 (by norm_num) n)
          (hp₀eq ▸ (mem_lambdaChartVert_source_iff (by norm_num) n p₀).mpr ⟨rfl, hp₀x1, hyIoo⟩)
        refine ⟨U, hUo, hqU, fun p hpU ↦ ?_⟩
        obtain ⟨hpS', hre, him⟩ := hU p hpU
        have hpS := (mem_lambdaChartVert_source_iff (by norm_num) n p).mp hpS'
        rw [lambdaChartVert_apply_mk (by norm_num) n hpS.1 hpS.2.1 hpS.2.2, ← hp₀eq,
          lambdaChartVert_apply_mk (by norm_num) n rfl hp₀x1 hyIoo] at hre him
        have hp₀0 : (if p₀.1.2.1.1 ≤ 1 then p₀.1.2.1.1 else p₀.1.2.1.1 - 2) = 0 := by
          rcases hx02 with h | h <;> simp [h]
        have him' : |p.1.2.2.1 - p₀.1.2.2.1| < ε := by simpa [hH] using him
        have hre' : |if p.1.2.1.1 ≤ 1 then p.1.2.1.1 else p.1.2.1.1 - 2| < ε := by
          rw [hroot] at hre
          simp only [one_zpow, one_mul, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
            sub_self, add_zero, hp₀0, sub_zero] at hre
          exact hre
        by_cases hle : p.1.2.1.1 ≤ 1
        · let pL : StaircaseRegPt := ⟨(n, ⟨0, by norm_num, by norm_num⟩, p₀.1.2.2),
            fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hyIoo.1, hyIoo.2]⟩
          have hpLeq : staircaseRegMk pL = q := by
            rw [← hp₀eq]; rcases hx02 with h | h
            · exact congrArg staircaseRegMk (Subtype.ext (spt_ext rfl h.symm rfl))
            · exact staircaseRegMk_eq_iff.mpr (Or.inr (Or.inl (generalizedStaircaseRel_iff.mpr
                (Or.inl ⟨rfl, rfl, h, rfl⟩))))
          exact ⟨pL, hpLeq, hpS.1, by simpa [hle, pL] using hre', him'⟩
        · let pR : StaircaseRegPt := ⟨(n, ⟨2, by norm_num, by norm_num⟩, p₀.1.2.2),
            fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hyIoo.1, hyIoo.2]⟩
          have hpReq : staircaseRegMk pR = q := by
            rw [← hp₀eq]; rcases hx02 with h | h
            · exact staircaseRegMk_eq_iff.mpr (Or.inr (Or.inr (generalizedStaircaseRel_iff.mpr
                (Or.inl ⟨rfl, h, rfl, rfl⟩))))
            · exact congrArg staircaseRegMk (Subtype.ext (spt_ext rfl h.symm rfl))
          exact ⟨pR, hpReq, hpS.1, by simpa [hle, pR] using hre', him'⟩
      · push Not at hx02
        let n := p₀.1.1
        have hxIoo : p₀.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 :=
          ⟨lt_of_le_of_ne p₀.1.2.1.2.1 (Ne.symm hx02.1), lt_of_le_of_ne p₀.1.2.1.2.2 hx02.2⟩
        obtain ⟨U, hUo, hqU, hU⟩ := mkU (lambdaChartInt 2 (by norm_num) n)
          (hp₀eq ▸ (mem_lambdaChartInt_source_iff (by norm_num) n p₀).mpr ⟨rfl, hxIoo, hyIoo⟩)
        refine ⟨U, hUo, hqU, fun p hpU ↦ ?_⟩
        obtain ⟨hpS', hre, him⟩ := hU p hpU
        have hpS := (mem_lambdaChartInt_source_iff (by norm_num) n p).mp hpS'
        rw [lambdaChartInt_apply_mk (by norm_num) n hpS.1 hpS.2.1 hpS.2.2, ← hp₀eq,
          lambdaChartInt_apply_mk (by norm_num) n rfl hxIoo hyIoo] at hre him
        exact ⟨p₀, hp₀eq, hpS.1, by simpa [hX] using hre, by simpa [hH] using him⟩

private lemma finite_staircaseRegMk_fiber (q : InfiniteStaircaseRegular) :
    (staircaseRegMk ⁻¹' {q}).Finite := by
  have hfin : (infiniteStaircaseMk ⁻¹' {q.1}).Finite :=
    Set.not_infinite.mp fun hinf ↦ q.2.2
      ((mem_infiniteStaircaseInfiniteVertices_iff q.1).mpr (Set.infinite_coe_iff.mpr hinf))
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
  have hval : (staircaseRegMk p).1 = q.1 := congrArg Subtype.val hp
  simpa [staircaseRegMk_val] using hval

/-- `InfiniteStaircaseRegular` is Hausdorff. -/
instance instT2SpaceInfiniteStaircaseRegular : T2Space InfiniteStaircaseRegular where
  t2 q₁ q₂ hne := by
    let d (a b : StaircaseRegPt) : ℝ :=
      if a.1.1 = b.1.1 then max |a.1.2.1.1 - b.1.2.1.1| |a.1.2.2.1 - b.1.2.2.1| else 1
    have hd_pos : ∀ a ∈ staircaseRegMk ⁻¹' {q₁}, ∀ b ∈ staircaseRegMk ⁻¹' {q₂}, 0 < d a b := by
      intro a ha b hb
      dsimp only [d]; split_ifs with h1
      · by_contra hle; push Not at hle
        have hx : a.1.2.1.1 = b.1.2.1.1 :=
          sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hle))
        have hy : a.1.2.2.1 = b.1.2.2.1 :=
          sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hle))
        have hab : a = b := Subtype.ext (spt_ext h1 hx hy)
        exact hne ((ha : staircaseRegMk a = q₁).symm.trans (hab ▸ hb))
      · norm_num
    have hfin : ((staircaseRegMk ⁻¹' {q₁}) ×ˢ (staircaseRegMk ⁻¹' {q₂})).Finite :=
      (finite_staircaseRegMk_fiber q₁).prod (finite_staircaseRegMk_fiber q₂)
    have hε_ex : ∃ ε > 0, ∀ a ∈ staircaseRegMk ⁻¹' {q₁}, ∀ b ∈ staircaseRegMk ⁻¹' {q₂},
        2 * ε ≤ d a b := by
      have hpos_pair : ∀ ab ∈ (staircaseRegMk ⁻¹' {q₁}) ×ˢ (staircaseRegMk ⁻¹' {q₂}),
          0 < d ab.1 ab.2 := fun ab hab ↦ hd_pos ab.1 hab.1 ab.2 hab.2
      have : ∃ δ > 0, ∀ ab ∈ (staircaseRegMk ⁻¹' {q₁}) ×ˢ (staircaseRegMk ⁻¹' {q₂}),
          δ ≤ d ab.1 ab.2 := by
        refine Set.Finite.induction_on
          (motive := fun (S : Set (StaircaseRegPt × StaircaseRegPt)) _ ↦
            (∀ ab ∈ S, 0 < d ab.1 ab.2) → ∃ δ > 0, ∀ ab ∈ S, δ ≤ d ab.1 ab.2)
          _ hfin (fun _ ↦ ⟨1, by norm_num, fun _ h ↦ h.elim⟩) ?_ hpos_pair
        intro ab S _ _ ih hpos
        obtain ⟨δ, hδpos, hδ⟩ := ih (fun x hx ↦ hpos x (Set.mem_insert_of_mem ab hx))
        refine ⟨min δ (d ab.1 ab.2), lt_min hδpos (hpos ab (Set.mem_insert ab S)), fun x hx ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hδ x hxS)
      obtain ⟨δ, hδpos, hδ⟩ := this
      exact ⟨δ / 2, by linarith, fun a ha b hb ↦ by linarith [hδ (a, b) ⟨ha, hb⟩]⟩
    obtain ⟨ε, hεpos, hε⟩ := hε_ex
    obtain ⟨U₁, hU₁o, hq₁, hU₁⟩ := exists_open_nhds_fiber_ball q₁ hεpos
    obtain ⟨U₂, hU₂o, hq₂, hU₂⟩ := exists_open_nhds_fiber_ball q₂ hεpos
    refine ⟨U₁, U₂, hU₁o, hU₂o, hq₁, hq₂, Set.disjoint_left.mpr fun q h1 h2 ↦ ?_⟩
    obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
    obtain ⟨a, ha, hpa1, hpax, hpay⟩ := hU₁ p h1
    obtain ⟨b, hb, hpb1, hpbx, hpby⟩ := hU₂ p h2
    have hda : 2 * ε ≤ d a b := hε a ha b hb
    have hab1 : a.1.1 = b.1.1 := hpa1.symm.trans hpb1
    dsimp only [d] at hda; rw [ite_eq_left hab1] at hda
    have hxab : |a.1.2.1.1 - b.1.2.1.1| < 2 * ε := by
      calc |a.1.2.1.1 - b.1.2.1.1| = |(p.1.2.1.1 - b.1.2.1.1) - (p.1.2.1.1 - a.1.2.1.1)| := by
              ring_nf
        _ ≤ |p.1.2.1.1 - b.1.2.1.1| + |p.1.2.1.1 - a.1.2.1.1| := abs_sub _ _
        _ < ε + ε := add_lt_add hpbx hpax
        _ = 2 * ε := by ring
    have hyab : |a.1.2.2.1 - b.1.2.2.1| < 2 * ε := by
      calc |a.1.2.2.1 - b.1.2.2.1| = |(p.1.2.2.1 - b.1.2.2.1) - (p.1.2.2.1 - a.1.2.2.1)| := by
              ring_nf
        _ ≤ |p.1.2.2.1 - b.1.2.2.1| + |p.1.2.2.1 - a.1.2.2.1| := abs_sub _ _
        _ < ε + ε := add_lt_add hpby hpay
        _ = 2 * ε := by ring
    linarith [max_lt hxab hyab]

/-- Straight-line path inside step `n` connecting two non-vertex points, provided the segment avoids
vertices. -/
private lemma joined_step_seg (n : ℤ) {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 2) (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 2)
    (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hseg : ∀ t : I, ¬ isStaircaseVertexPt (n,
      ⟨(1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁,
        ⟨by nlinarith [t.2.1, t.2.2, hx₀.1, hx₁.1], by nlinarith [t.2.1, t.2.2, hx₀.2, hx₁.2]⟩⟩,
      ⟨(1 - (t : ℝ)) * y₀ + (t : ℝ) * y₁,
        ⟨by nlinarith [t.2.1, t.2.2, hy₀.1, hy₁.1], by nlinarith [t.2.1, t.2.2, hy₀.2, hy₁.2]⟩⟩))
    (hp₀ : ¬ isStaircaseVertexPt (n, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩))
    (hp₁ : ¬ isStaircaseVertexPt (n, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩)) :
    Joined (staircaseRegMk ⟨(n, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩), hp₀⟩)
      (staircaseRegMk ⟨(n, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩), hp₁⟩) := by
  let γ : I → StaircaseRegPt := fun t ↦
    ⟨(n,
      ⟨(1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁,
        ⟨by nlinarith [t.2.1, t.2.2, hx₀.1, hx₁.1], by nlinarith [t.2.1, t.2.2, hx₀.2, hx₁.2]⟩⟩,
      ⟨(1 - (t : ℝ)) * y₀ + (t : ℝ) * y₁,
        ⟨by nlinarith [t.2.1, t.2.2, hy₀.1, hy₁.1], by nlinarith [t.2.1, t.2.2, hy₀.2, hy₁.2]⟩⟩),
      hseg t⟩
  have hcont : Continuous (staircaseRegMk ∘ γ) :=
    isQuotientMap_staircaseRegMk.continuous.comp (Continuous.subtype_mk
      (continuous_const.prodMk (Continuous.prodMk
        (Continuous.subtype_mk (by fun_prop) _) (Continuous.subtype_mk (by fun_prop) _))) _)
  refine ⟨⟨⟨staircaseRegMk ∘ γ, hcont⟩, ?_, ?_⟩⟩
  · exact congrArg staircaseRegMk (Subtype.ext (spt_ext rfl (by simp [γ]) (by simp [γ])))
  · exact congrArg staircaseRegMk (Subtype.ext (spt_ext rfl (by simp [γ]) (by simp [γ])))

/-- `InfiniteStaircaseRegular` is path-connected. -/
instance instPathConnectedSpaceInfiniteStaircaseRegular :
    PathConnectedSpace InfiniteStaircaseRegular := by
  let c (n : ℤ) : InfiniteStaircaseRegular :=
    staircaseRegMk ⟨(n, ⟨1, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩),
      fun ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h⟩
  have hto_c : ∀ q : InfiniteStaircaseRegular, ∃ n : ℤ, Joined q (c n) := fun q ↦ by
    obtain ⟨⟨⟨n, ⟨x, hx⟩, ⟨y, hy⟩⟩, hnv⟩, rfl⟩ := staircaseRegMk_surjective q
    refine ⟨n, ?_⟩
    by_cases hyIoo : y ∈ Set.Ioo (0 : ℝ) 1
    · exact joined_step_seg n hx (by norm_num) hy (by norm_num) (fun t ⟨_, h⟩ ↦ by
        rcases h with h | h <;> nlinarith [t.2.1, t.2.2, hyIoo.1, hyIoo.2]) hnv _
    · have hy01 : y = 0 ∨ y = 1 := by
        by_contra h; push Not at h
        exact hyIoo ⟨lt_of_le_of_ne hy.1 h.1.symm, lt_of_le_of_ne hy.2 h.2⟩
      have hxne : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 :=
        ⟨fun h ↦ hnv ⟨.inl h, hy01⟩, fun h ↦ hnv ⟨.inr (.inl h), hy01⟩,
          fun h ↦ hnv ⟨.inr (.inr h), hy01⟩⟩
      have hmid_nv : ¬ isStaircaseVertexPt (n, ⟨x, hx⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :=
        fun ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h
      have h1 := joined_step_seg n hx hx hy (by norm_num) (fun t ⟨h, _⟩ ↦ by
        have hxEq : (1 - (t : ℝ)) * x + (t : ℝ) * x = x := by ring
        rcases h with h | h | h
        · exact hxne.1 (hxEq.symm.trans h)
        · exact hxne.2.1 (hxEq.symm.trans h)
        · exact hxne.2.2 (hxEq.symm.trans h)) hnv hmid_nv
      have hnv0 : ¬ isStaircaseVertexPt
          (n, ⟨1, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :=
        fun ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h
      have h2 := joined_step_seg n (x₁ := 1) (y₀ := 1 / 2) (y₁ := 1 / 2)
        hx (by norm_num) (by norm_num) (by norm_num) (fun t ⟨_, h⟩ ↦ by
        rcases h with h | h <;> nlinarith [t.2.1, t.2.2]) hmid_nv hnv0
      exact h1.trans h2
  have hstep : ∀ n : ℤ, Joined (c n) (c (n + 1)) := fun n ↦ by
    have hnv0 : ∀ m : ℤ, ¬ isStaircaseVertexPt
        (m, ⟨1, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :=
      fun m ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h
    have hnv1 : ¬ isStaircaseVertexPt
        (n, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩) :=
      fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h
    have hnv2 : ¬ isStaircaseVertexPt
        (n + 1, ⟨3 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩) :=
      fun ⟨h, _⟩ ↦ by rcases h with h | h | h <;> norm_num at h
    have hnv3 : ¬ isStaircaseVertexPt
        (n, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :=
      fun ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h
    have hnv4 : ¬ isStaircaseVertexPt
        (n + 1, ⟨3 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) :=
      fun ⟨_, h⟩ ↦ by rcases h with h | h <;> norm_num at h
    have j1 := joined_step_seg n (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ⟨_, h⟩ ↦ by rcases h with h | h <;> nlinarith [t.2.1, t.2.2]) (hnv0 n) hnv3
    have j2 := joined_step_seg n (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ⟨h, _⟩ ↦ by rcases h with h | h | h <;> nlinarith [t.2.1, t.2.2]) hnv3 hnv1
    have heq : staircaseRegMk ⟨(n, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1, by norm_num, by norm_num⟩), hnv1⟩ = staircaseRegMk ⟨(n + 1,
        ⟨3 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩), hnv2⟩ :=
      staircaseRegMk_eq_iff.mpr (Or.inr (Or.inl (generalizedStaircaseRel_iff.mpr
        (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩)))))
    have j3 := joined_step_seg (n + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ⟨h, _⟩ ↦ by rcases h with h | h | h <;> nlinarith [t.2.1, t.2.2]) hnv2 hnv4
    have j4 := joined_step_seg (n + 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ⟨_, h⟩ ↦ by rcases h with h | h <;> nlinarith [t.2.1, t.2.2]) hnv4 (hnv0 (n + 1))
    exact ((j1.trans j2).trans (heq ▸ j3)).trans j4
  have hchain : ∀ n : ℤ, Joined (c 0) (c n) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact Joined.refl _
    | succ m ih => exact ih.trans (hstep m)
    | pred m ih =>
      have h := hstep (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h
      exact ih.trans h.symm
  refine ⟨⟨c 0⟩, fun x y ↦ ?_⟩
  obtain ⟨m, hm⟩ := hto_c x
  obtain ⟨n, hn⟩ := hto_c y
  exact (hm.trans (hchain m).symm).trans ((hchain n).trans hn.symm)

/-- `InfiniteStaircaseRegular` is connected. -/
instance instConnectedSpaceInfiniteStaircaseRegular :
    ConnectedSpace InfiniteStaircaseRegular :=
  inferInstance

/-! ### 2. Translation Atlas Groupoid and `AnalyticTranslationSurface` Realization -/

/-- Open left half-step `H^L_m = {π(m, x, y) | x ∈ (0, 1), y ∈ (0, 1)}`. -/
private def halfStepL (m : ℤ) : Set InfiniteStaircaseRegular :=
  {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧
    p.1.1 = m ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Open right half-step `H^R_m = {π(m, x, y) | x ∈ (1, 2), y ∈ (0, 1)}`. -/
private def halfStepR (m : ℤ) : Set InfiniteStaircaseRegular :=
  {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧
    p.1.1 = m ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1}

private lemma isOpen_halfStepL (m : ℤ) : IsOpen (halfStepL m) := by
  rw [← isQuotientMap_staircaseRegMk.isOpen_preimage]
  have hpre : staircaseRegMk ⁻¹' halfStepL m =
      {p : StaircaseRegPt | p.1.1 = m ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1} := by
    ext p; constructor
    · rintro ⟨p', hpp', h1, hx, hy⟩
      rcases staircaseRegMk_eq_iff.mp hpp' with heq | hsr | hsr
      · cases Subtype.ext heq; exact ⟨h1, hx, hy⟩
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
          linarith [hx.1, hy.2]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
          linarith [hx.2, hy.1]
    · intro hp; exact ⟨p, rfl, hp⟩
  rw [hpre]
  exact ((isOpen_discrete ({m} : Set ℤ)).preimage regPt_cont_fst).inter
    ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioo.preimage regPt_cont_y))

private lemma isOpen_halfStepR (m : ℤ) : IsOpen (halfStepR m) := by
  rw [← isQuotientMap_staircaseRegMk.isOpen_preimage]
  have hpre : staircaseRegMk ⁻¹' halfStepR m =
      {p : StaircaseRegPt | p.1.1 = m ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1} := by
    ext p; constructor
    · rintro ⟨p', hpp', h1, hx, hy⟩
      rcases staircaseRegMk_eq_iff.mp hpp' with heq | hsr | hsr
      · cases Subtype.ext heq; exact ⟨h1, hx, hy⟩
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
          linarith [hx.1, hy.2]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
          linarith [hx.2, hy.1]
    · intro hp; exact ⟨p, rfl, hp⟩
  rw [hpre]
  exact ((isOpen_discrete ({m} : Set ℤ)).preimage regPt_cont_fst).inter
    ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioo.preimage regPt_cont_y))

private lemma chart_eq_stepFlatCoord_add_const_on_halfStepL {lam : ℝ} (hlam : 2 ≤ lam)
    (i : ℤ × Fin 4) (m : ℤ) {q : InfiniteStaircaseRegular}
    (hqH : q ∈ halfStepL m) (hqE : q ∈ (lambdaChartIdx lam hlam i).source) :
    halfStepL m ⊆ (lambdaChartIdx lam hlam i).source ∧
      ∃ c : ℂ, ∀ p : StaircaseRegPt, p.1.1 = m → p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 →
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
        lambdaChartIdx lam hlam i (staircaseRegMk p) =
          stepFlatCoord lam m p.1.2.1.1 p.1.2.2.1 + c := by
  obtain ⟨p₀, rfl, h1₀, hx₀, hy₀⟩ := hqH
  rcases i with ⟨n, j⟩
  match j with
  | 0 =>
    have hm : m = n := by
      have h := (mem_lambdaChartInt_source_iff hlam n p₀).mp hqE; exact h1₀.symm.trans h.1
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartInt_source_iff hlam m p).mpr ⟨h1, ⟨hx.1, by linarith [hx.2]⟩, hy⟩, 0,
      fun p h1 hx hy ↦ ?_⟩
    change lambdaChartInt lam hlam m (staircaseRegMk p) = _
    rw [lambdaChartInt_apply_mk hlam m h1 ⟨hx.1, by linarith [hx.2]⟩ hy, add_zero]; rfl
  | 1 =>
    have hm : m = n := by
      have h := (mem_lambdaChartVert_source_iff hlam n p₀).mp hqE; exact h1₀.symm.trans h.1
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartVert_source_iff hlam m p).mpr ⟨h1, hx.2.ne, hy⟩, 0,
      fun p h1 hx hy ↦ ?_⟩
    change lambdaChartVert lam hlam m (staircaseRegMk p) = _
    rw [lambdaChartVert_apply_mk hlam m h1 hx.2.ne hy, add_zero]
    simp [stepFlatCoord, lambdaStaircaseStepX_eq, hx.2.le]
  | 2 =>
    have hm : m = n := by
      rcases (mem_lambdaChartHorizL_source_iff hlam n p₀).mp hqE with ⟨h, _, _⟩ | ⟨_, hx, _⟩
      · exact h1₀.symm.trans h
      · linarith [hx.1, hx₀.2]
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartHorizL_source_iff hlam m p).mpr (Or.inl ⟨h1, hx, ⟨hy.1, hy.2.le⟩⟩),
      -((lambdaStepHeight lam m : ℝ) : ℂ) * Complex.I, fun p h1 hx hy ↦ ?_⟩
    change lambdaChartHorizL lam hlam m (staircaseRegMk p) = _
    rw [lambdaChartHorizL_apply_mk hlam m (Or.inl ⟨h1, hx, ⟨hy.1, hy.2.le⟩⟩), ite_eq_left h1]
    simp only [stepFlatCoord, lambdaStaircaseStepX_eq, hx.2.le, ↓reduceIte]
    push_cast; ring
  | 3 =>
    have hm : m = n - 1 := by
      rcases (mem_lambdaChartHorizR_source_iff hlam n p₀).mp hqE with ⟨_, hx, _⟩ | ⟨h, _, _⟩
      · linarith [hx.1, hx₀.2]
      · exact h1₀.symm.trans h
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartHorizR_source_iff hlam n p).mpr (Or.inr ⟨h1, hx, ⟨hy.1.le, hy.2⟩⟩), 0,
      fun p h1 hx hy ↦ ?_⟩
    change lambdaChartHorizR lam hlam n (staircaseRegMk p) = _
    rw [lambdaChartHorizR_apply_mk hlam n (Or.inr ⟨h1, hx, ⟨hy.1.le, hy.2⟩⟩),
      ite_eq_right (by omega : p.1.1 ≠ n), add_zero]
    simp only [stepFlatCoord, lambdaStaircaseStepX_eq, hx.2.le, ↓reduceIte]
    rw [show 2 * (n - 1) = 2 * n - 2 by omega]

private lemma chart_eq_stepFlatCoord_add_const_on_halfStepR {lam : ℝ} (hlam : 2 ≤ lam)
    (i : ℤ × Fin 4) (m : ℤ) {q : InfiniteStaircaseRegular}
    (hqH : q ∈ halfStepR m) (hqE : q ∈ (lambdaChartIdx lam hlam i).source) :
    halfStepR m ⊆ (lambdaChartIdx lam hlam i).source ∧
      ∃ c : ℂ, ∀ p : StaircaseRegPt, p.1.1 = m → p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 →
        p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 →
        lambdaChartIdx lam hlam i (staircaseRegMk p) =
          stepFlatCoord lam m p.1.2.1.1 p.1.2.2.1 + c := by
  obtain ⟨p₀, rfl, h1₀, hx₀, hy₀⟩ := hqH
  rcases i with ⟨n, j⟩
  match j with
  | 0 =>
    have hm : m = n := by
      have h := (mem_lambdaChartInt_source_iff hlam n p₀).mp hqE; exact h1₀.symm.trans h.1
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartInt_source_iff hlam m p).mpr ⟨h1, ⟨by linarith [hx.1], hx.2⟩, hy⟩, 0,
      fun p h1 hx hy ↦ ?_⟩
    change lambdaChartInt lam hlam m (staircaseRegMk p) = _
    rw [lambdaChartInt_apply_mk hlam m h1 ⟨by linarith [hx.1], hx.2⟩ hy, add_zero]; rfl
  | 1 =>
    have hm : m = n := by
      have h := (mem_lambdaChartVert_source_iff hlam n p₀).mp hqE; exact h1₀.symm.trans h.1
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartVert_source_iff hlam m p).mpr ⟨h1, hx.1.ne', hy⟩,
      -((lambdaStepWidth lam m : ℝ) : ℂ), fun p h1 hx hy ↦ ?_⟩
    change lambdaChartVert lam hlam m (staircaseRegMk p) = _
    rw [lambdaChartVert_apply_mk hlam m h1 hx.1.ne' hy]
    simp only [stepFlatCoord, lambdaStaircaseStepX_eq, lambdaStepWidth_eq,
      not_le_of_gt hx.1, ↓reduceIte]
    push_cast; ring
  | 2 =>
    have hm : m = n + 1 := by
      rcases (mem_lambdaChartHorizL_source_iff hlam n p₀).mp hqE with ⟨_, hx, _⟩ | ⟨h, _, _⟩
      · linarith [hx.2, hx₀.1]
      · exact h1₀.symm.trans h
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartHorizL_source_iff hlam n p).mpr (Or.inr ⟨h1, hx, ⟨hy.1.le, hy.2⟩⟩),
      -((lambdaStaircaseRoot lam ^ (2 * (n + 1)) : ℝ) : ℂ), fun p h1 hx hy ↦ ?_⟩
    change lambdaChartHorizL lam hlam n (staircaseRegMk p) = _
    rw [lambdaChartHorizL_apply_mk hlam n (Or.inr ⟨h1, hx, ⟨hy.1.le, hy.2⟩⟩),
      ite_eq_right (by omega : p.1.1 ≠ n)]
    simp only [stepFlatCoord, lambdaStaircaseStepX_eq, not_le_of_gt hx.1, ↓reduceIte]
    rw [show 2 * (n + 1) - 2 = 2 * n by omega]
    push_cast; ring
  | 3 =>
    have hm : m = n := by
      rcases (mem_lambdaChartHorizR_source_iff hlam n p₀).mp hqE with ⟨h, _, _⟩ | ⟨_, hx, _⟩
      · exact h1₀.symm.trans h
      · linarith [hx.2, hx₀.1]
    subst hm
    refine ⟨fun _ ⟨p, hp, h1, hx, hy⟩ ↦ hp ▸
      (mem_lambdaChartHorizR_source_iff hlam m p).mpr (Or.inl ⟨h1, hx, ⟨hy.1, hy.2.le⟩⟩),
      -((lambdaStaircaseRoot lam ^ (2 * m) : ℝ) : ℂ) -
        ((lambdaStepHeight lam m : ℝ) : ℂ) * Complex.I, fun p h1 hx hy ↦ ?_⟩
    change lambdaChartHorizR lam hlam m (staircaseRegMk p) = _
    rw [lambdaChartHorizR_apply_mk hlam m (Or.inl ⟨h1, hx, ⟨hy.1, hy.2.le⟩⟩), ite_eq_left h1]
    simp only [stepFlatCoord, lambdaStaircaseStepX_eq, not_le_of_gt hx.1, ↓reduceIte]
    push_cast; ring

private lemma distinct_charts_inter_mem_halfStep {lam : ℝ} (hlam : 2 ≤ lam)
    {i₁ i₂ : ℤ × Fin 4} (hne : i₁ ≠ i₂) {q : InfiniteStaircaseRegular}
    (h1 : q ∈ (lambdaChartIdx lam hlam i₁).source)
    (h2 : q ∈ (lambdaChartIdx lam hlam i₂).source) :
    ∃ m : ℤ, q ∈ halfStepL m ∨ q ∈ halfStepR m := by
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  by_cases hy : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1
  · by_cases hx : p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1
    · exact ⟨p.1.1, Or.inl ⟨p, rfl, rfl, hx, hy⟩⟩
    · by_cases hxR : p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2
      · exact ⟨p.1.1, Or.inr ⟨p, rfl, rfl, hxR, hy⟩⟩
      · exfalso
        have honly : ∀ i : ℤ × Fin 4, staircaseRegMk p ∈ (lambdaChartIdx lam hlam i).source →
            i = (p.1.1, if p.1.2.1.1 = 1 then 0 else 1) := by
          rintro ⟨n, j⟩ hj
          have hx012 : p.1.2.1.1 = 0 ∨ p.1.2.1.1 = 1 ∨ p.1.2.1.1 = 2 := by
            by_contra h; push Not at h
            by_cases hlt : p.1.2.1.1 < 1
            · exact hx ⟨lt_of_le_of_ne p.1.2.1.2.1 h.1.symm, hlt⟩
            · exact hxR ⟨lt_of_le_of_ne (not_lt.mp hlt) h.2.1.symm,
                lt_of_le_of_ne p.1.2.1.2.2 h.2.2⟩
          match j with
          | 0 =>
            have h' := (mem_lambdaChartInt_source_iff hlam n p).mp hj
            have hx1 : p.1.2.1.1 = 1 := by
              rcases hx012 with h0 | h1 | h2 <;> first | exact h1 | linarith [h'.2.1.1, h'.2.1.2]
            exact Prod.ext h'.1.symm (by simp [hx1])
          | 1 =>
            have h' := (mem_lambdaChartVert_source_iff hlam n p).mp hj
            exact Prod.ext h'.1.symm (by simp [h'.2.1])
          | 2 =>
            rcases (mem_lambdaChartHorizL_source_iff hlam n p).mp hj with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
              rcases hx012 with h0 | h1 | h2 <;> linarith [h.1, h.2]
          | 3 =>
            rcases (mem_lambdaChartHorizR_source_iff hlam n p).mp hj with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;>
              rcases hx012 with h0 | h1 | h2 <;> linarith [h.1, h.2]
        exact hne ((honly i₁ h1).trans (honly i₂ h2).symm)
  · exfalso
    have hy01 : p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1 := by
      by_contra h; push Not at h
      exact hy ⟨lt_of_le_of_ne p.1.2.2.2.1 h.1.symm, lt_of_le_of_ne p.1.2.2.2.2 h.2⟩
    have honly : ∀ i : ℤ × Fin 4, staircaseRegMk p ∈ (lambdaChartIdx lam hlam i).source →
        i = if p.1.2.2.1 = 1 then
              (if p.1.2.1.1 < 1 then (p.1.1, 2) else (p.1.1, 3))
            else (if p.1.2.1.1 < 1 then (p.1.1 + 1, 3) else (p.1.1 - 1, 2)) := by
      rintro ⟨n, j⟩ hj
      match j with
      | 0 =>
        have h' := (mem_lambdaChartInt_source_iff hlam n p).mp hj
        rcases hy01 with h0 | h1 <;> linarith [h'.2.2.1, h'.2.2.2]
      | 1 =>
        have h' := (mem_lambdaChartVert_source_iff hlam n p).mp hj
        rcases hy01 with h0 | h1 <;> linarith [h'.2.2.1, h'.2.2.2]
      | 2 =>
        rcases (mem_lambdaChartHorizL_source_iff hlam n p).mp hj with
            ⟨hn, hxm, hym⟩ | ⟨hn, hxm, hym⟩
        · have hy1 : p.1.2.2.1 = 1 := by rcases hy01 with h0 | h1 <;> linarith [hym.1]
          simp [hy1, hxm.2, hn]
        · have hy0 : p.1.2.2.1 = 0 := by rcases hy01 with h0 | h1 <;> linarith [hym.2]
          simp [hy0, not_lt.mpr hxm.1.le]; omega
      | 3 =>
        rcases (mem_lambdaChartHorizR_source_iff hlam n p).mp hj with
            ⟨hn, hxm, hym⟩ | ⟨hn, hxm, hym⟩
        · have hy1 : p.1.2.2.1 = 1 := by rcases hy01 with h0 | h1 <;> linarith [hym.1]
          simp [hy1, not_lt.mpr hxm.1.le, hn]
        · have hy0 : p.1.2.2.1 = 0 := by rcases hy01 with h0 | h1 <;> linarith [hym.2]
          simp [hy0, hxm.2]; omega
    exact hne ((honly i₁ h1).trans (honly i₂ h2).symm)

private lemma lambdaChartIdx_symm_trans_mem_translationGroupoid {lam : ℝ} (hlam : 2 ≤ lam)
    (i₁ i₂ : ℤ × Fin 4) :
    (lambdaChartIdx lam hlam i₁).symm.trans (lambdaChartIdx lam hlam i₂) ∈
      translationGroupoid := by
  rw [mem_translationGroupoid_iff]
  intro z hz
  by_cases heq : i₁ = i₂
  · subst heq
    let e₁ := lambdaChartIdx lam hlam i₁
    refine ⟨0, Filter.eventually_of_mem (e₁.open_target.mem_nhds hz.1) fun w hw ↦ ?_⟩
    change e₁ (e₁.symm w) = w + 0
    rw [e₁.right_inv hw, add_zero]
  · let e₁ := lambdaChartIdx lam hlam i₁
    let e₂ := lambdaChartIdx lam hlam i₂
    have hq1 : e₁.symm z ∈ e₁.source := e₁.map_target hz.1
    have hq2 : e₁.symm z ∈ e₂.source := hz.2
    obtain ⟨m, hL | hR⟩ := distinct_charts_inter_mem_halfStep hlam heq hq1 hq2
    · obtain ⟨_, c₁, hc₁⟩ := chart_eq_stepFlatCoord_add_const_on_halfStepL hlam i₁ m hL hq1
      obtain ⟨_, c₂, hc₂⟩ := chart_eq_stepFlatCoord_add_const_on_halfStepL hlam i₂ m hL hq2
      have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' halfStepL m) :=
        e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target (isOpen_halfStepL m)
      refine ⟨c₂ - c₁, Filter.eventually_of_mem (hopen.mem_nhds ⟨hz.1, hL⟩) fun w hw ↦ ?_⟩
      obtain ⟨p, hp, h1, hx, hy⟩ := hw.2
      have hwEq : w = e₁ (staircaseRegMk p) := by rw [hp, e₁.right_inv hw.1]
      change e₂ (e₁.symm w) = w + (c₂ - c₁)
      rw [← hp, hwEq, hc₁ p h1 hx hy, hc₂ p h1 hx hy]; ring
    · obtain ⟨_, c₁, hc₁⟩ := chart_eq_stepFlatCoord_add_const_on_halfStepR hlam i₁ m hR hq1
      obtain ⟨_, c₂, hc₂⟩ := chart_eq_stepFlatCoord_add_const_on_halfStepR hlam i₂ m hR hq2
      have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' halfStepR m) :=
        e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target (isOpen_halfStepR m)
      refine ⟨c₂ - c₁, Filter.eventually_of_mem (hopen.mem_nhds ⟨hz.1, hR⟩) fun w hw ↦ ?_⟩
      obtain ⟨p, hp, h1, hx, hy⟩ := hw.2
      have hwEq : w = e₁ (staircaseRegMk p) := by rw [hp, e₁.right_inv hw.1]
      change e₂ (e₁.symm w) = w + (c₂ - c₁)
      rw [← hp, hwEq, hc₁ p h1 hx hy, hc₂ p h1 hx hy]; ring

/-- Topological copy of `InfiniteStaircaseRegular` carrying the `λ`-dependent flat translation
atlas (`2 ≤ lam`). -/
@[ext]
structure LambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) : Type where
  /-- Underlying point in `InfiniteStaircaseRegular`. -/
  toRegular : InfiniteStaircaseRegular

instance instTopologicalSpaceLambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) :
    TopologicalSpace (LambdaStaircaseCarrier lam hlam) :=
  TopologicalSpace.induced LambdaStaircaseCarrier.toRegular inferInstance

/-- Canonical homeomorphism `LambdaStaircaseCarrier lam hlam ≃ₜ InfiniteStaircaseRegular`. -/
@[expose] def LambdaStaircaseCarrier.homeoRegular (lam : ℝ) (hlam : 2 ≤ lam) :
    LambdaStaircaseCarrier lam hlam ≃ₜ InfiniteStaircaseRegular where
  toFun := LambdaStaircaseCarrier.toRegular
  invFun := LambdaStaircaseCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem LambdaStaircaseCarrier.homeoRegular_apply (lam : ℝ) (hlam : 2 ≤ lam)
    (x : LambdaStaircaseCarrier lam hlam) :
    LambdaStaircaseCarrier.homeoRegular lam hlam x = x.toRegular := rfl

@[simp]
theorem LambdaStaircaseCarrier.homeoRegular_symm_apply (lam : ℝ) (hlam : 2 ≤ lam)
    (q : InfiniteStaircaseRegular) :
    (LambdaStaircaseCarrier.homeoRegular lam hlam).symm q = ⟨q⟩ := rfl

instance instT2SpaceLambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) :
    T2Space (LambdaStaircaseCarrier lam hlam) :=
  (LambdaStaircaseCarrier.homeoRegular lam hlam).isEmbedding.t2Space

instance instSecondCountableLambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) :
    SecondCountableTopology (LambdaStaircaseCarrier lam hlam) :=
  (LambdaStaircaseCarrier.homeoRegular lam hlam).isEmbedding.secondCountableTopology

instance instConnectedSpaceLambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) :
    ConnectedSpace (LambdaStaircaseCarrier lam hlam) :=
  (LambdaStaircaseCarrier.homeoRegular lam hlam).symm.surjective.connectedSpace
    (LambdaStaircaseCarrier.homeoRegular lam hlam).symm.continuous

/-- Transport a chart on `InfiniteStaircaseRegular` to `LambdaStaircaseCarrier lam hlam`. -/
@[expose] def lambdaCarrierChart (lam : ℝ) (hlam : 2 ≤ lam) (i : ℤ × Fin 4) :
    OpenPartialHomeomorph (LambdaStaircaseCarrier lam hlam) ℂ :=
  (LambdaStaircaseCarrier.homeoRegular lam hlam).transOpenPartialHomeomorph
    (lambdaChartIdx lam hlam i)

instance instChartedSpaceLambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) :
    ChartedSpace ℂ (LambdaStaircaseCarrier lam hlam) where
  atlas := Set.range (lambdaCarrierChart lam hlam)
  chartAt x :=
    lambdaCarrierChart lam hlam (exists_lambdaChartIdx_mem_source lam hlam x.toRegular).choose
  mem_chart_source x := (exists_lambdaChartIdx_mem_source lam hlam x.toRegular).choose_spec
  chart_mem_atlas _ := ⟨_, rfl⟩

instance instHasGroupoidLambdaStaircaseCarrier (lam : ℝ) (hlam : 2 ≤ lam) :
    HasGroupoid (LambdaStaircaseCarrier lam hlam) translationGroupoid where
  compatible := by
    rintro _ _ ⟨i₁, rfl⟩ ⟨i₂, rfl⟩
    have hEq : (lambdaCarrierChart lam hlam i₁).symm.trans (lambdaCarrierChart lam hlam i₂) =
        (lambdaChartIdx lam hlam i₁).symm.trans (lambdaChartIdx lam hlam i₂) := by
      ext z <;> rfl
    rw [hEq]
    exact lambdaChartIdx_symm_trans_mem_translationGroupoid hlam i₁ i₂

/-- Explicit `AnalyticTranslationSurface` realizing Hooper's `λ`-staircase for every `λ ≥ 2`. -/
@[expose] def lambdaStaircaseSurface (lam : ℝ) (hlam : 2 ≤ lam) : AnalyticTranslationSurface :=
  let _ : IsManifold 𝓘(ℂ) ω (LambdaStaircaseCarrier lam hlam) :=
    isManifold_of_hasGroupoid_translationGroupoid (LambdaStaircaseCarrier lam hlam)
  { Carrier := LambdaStaircaseCarrier lam hlam
    form := canonicalTranslationOneForm (LambdaStaircaseCarrier lam hlam)
    holomorphic := fun x ↦ (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x).1
    form_ne_zero := fun h ↦ by
      let x₀ : LambdaStaircaseCarrier lam hlam :=
        ⟨infiniteStaircaseInteriorPt 0 (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)⟩
      have hne := (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x₀).2
      exact hne (by simp [h]) }

/-- Every chart `lambdaCarrierChart lam hlam i` is a flat chart for `lambdaStaircaseSurface`. -/
theorem isFlatChart_lambdaCarrierChart {lam : ℝ} (hlam : 2 ≤ lam) (i : ℤ × Fin 4) :
    isFlatChart (lambdaStaircaseSurface lam hlam).form (lambdaCarrierChart lam hlam i) := by
  let _ : IsManifold 𝓘(ℂ) ω (LambdaStaircaseCarrier lam hlam) :=
    isManifold_of_hasGroupoid_translationGroupoid (LambdaStaircaseCarrier lam hlam)
  have hmemA : lambdaCarrierChart lam hlam i ∈
      ChartedSpace.atlas (H := ℂ) (M := LambdaStaircaseCarrier lam hlam) := ⟨i, rfl⟩
  have hmemT : lambdaCarrierChart lam hlam i ∈
      translationGroupoid.maximalAtlas (LambdaStaircaseCarrier lam hlam) :=
    translationGroupoid.subset_maximalAtlas hmemA
  exact (isFlatChart_iff _ _).mpr
    ⟨StructureGroupoid.maximalAtlas_mono translationGroupoid_le_contDiffGroupoid hmemT,
      fun z hz ↦ canonicalTranslationOneForm_coeff hmemT hz⟩

/-- The canonical holomorphic `1`-form on `lambdaStaircaseSurface lam hlam` has empty zero locus. -/
theorem oneFormZeroSet_lambdaStaircaseSurface {lam : ℝ} (hlam : 2 ≤ lam) :
    oneFormZeroSet (lambdaStaircaseSurface lam hlam).form = ∅ := by
  ext x
  let x' : LambdaStaircaseCarrier lam hlam := x
  simp only [mem_oneFormZeroSet_iff, Set.mem_empty_iff_false, iff_false]
  exact (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x').2

/-- `lambdaStaircaseSurface lam hlam` realizes `IsLambdaStaircaseSurface lam`. -/
theorem isLambdaStaircaseSurface_lambdaStaircaseSurface {lam : ℝ} (hlam : 2 ≤ lam) :
    IsLambdaStaircaseSurface lam (lambdaStaircaseSurface lam hlam) := by
  rw [isLambdaStaircaseSurface_iff]
  refine ⟨(LambdaStaircaseCarrier.homeoRegular lam hlam).symm, fun n ↦
    ⟨lambdaCarrierChart lam hlam (n, 0), isFlatChart_lambdaCarrierChart hlam (n, 0),
      fun x y hx hy ↦ ?_⟩⟩
  let p : StaircaseRegPt :=
    ⟨(n, ⟨x, Set.Ioo_subset_Icc_self hx⟩, ⟨y, Set.Ioo_subset_Icc_self hy⟩),
      fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hy.1, hy.2]⟩
  have hpt : infiniteStaircaseInteriorPt n hx hy = staircaseRegMk p :=
    Subtype.ext ((infiniteStaircaseInteriorPt_val n hx hy).trans (staircaseRegMk_val p).symm)
  refine ⟨?_, ?_⟩
  · change infiniteStaircaseInteriorPt n hx hy ∈ (lambdaChartInt lam hlam n).source
    rw [hpt, mem_lambdaChartInt_source_iff]; exact ⟨rfl, hx, hy⟩
  · change lambdaChartInt lam hlam n (infiniteStaircaseInteriorPt n hx hy) = _
    rw [hpt, lambdaChartInt_apply_mk hlam n rfl hx hy]; rfl

/-! ### 4. Universe-Polymorphic Realization `lambdaStaircaseSurfaceULift` -/

/-- Universe-lifted carrier `ULift.{u} (LambdaStaircaseCarrier lam hlam)` for universe-polymorphic
statements over `AnalyticTranslationSurface.{u}`. -/
@[ext]
structure LambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) : Type u where
  /-- Underlying point in `ULift.{u} (LambdaStaircaseCarrier lam hlam)`. -/
  toULift : ULift.{u} (LambdaStaircaseCarrier lam hlam)

instance instTopologicalSpaceLambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    TopologicalSpace (LambdaStaircaseCarrierULift.{u} lam hlam) :=
  TopologicalSpace.induced (fun x ↦ x.toULift.down) inferInstance

/-- Canonical homeomorphism `LambdaStaircaseCarrierULift.{u} lam hlam` to
`LambdaStaircaseCarrier lam hlam`. -/
@[expose] def LambdaStaircaseCarrierULift.homeoCarrier.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    LambdaStaircaseCarrierULift.{u} lam hlam ≃ₜ LambdaStaircaseCarrier lam hlam where
  toFun x := x.toULift.down
  invFun y := ⟨ULift.up y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem LambdaStaircaseCarrierULift.homeoCarrier_apply.{u} (lam : ℝ) (hlam : 2 ≤ lam)
    (x : LambdaStaircaseCarrierULift.{u} lam hlam) :
    LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam x = x.toULift.down := rfl

instance instT2SpaceLambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    T2Space (LambdaStaircaseCarrierULift.{u} lam hlam) :=
  (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).isEmbedding.t2Space

instance instSecondCountableLambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    SecondCountableTopology (LambdaStaircaseCarrierULift.{u} lam hlam) :=
  (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).isEmbedding.secondCountableTopology

instance instConnectedSpaceLambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    ConnectedSpace (LambdaStaircaseCarrierULift.{u} lam hlam) :=
  (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).symm.surjective.connectedSpace
    (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).symm.continuous

/-- Transport a flat chart from `LambdaStaircaseCarrier` to `LambdaStaircaseCarrierULift.{u}`. -/
@[expose] def lambdaCarrierChartULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) (i : ℤ × Fin 4) :
    OpenPartialHomeomorph (LambdaStaircaseCarrierULift.{u} lam hlam) ℂ :=
  (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).transOpenPartialHomeomorph
    (lambdaCarrierChart lam hlam i)

instance instChartedSpaceLambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    ChartedSpace ℂ (LambdaStaircaseCarrierULift.{u} lam hlam) where
  atlas := Set.range (lambdaCarrierChartULift.{u} lam hlam)
  chartAt x := (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).transOpenPartialHomeomorph
    (chartAt ℂ x.toULift.down)
  mem_chart_source x := mem_chart_source ℂ x.toULift.down
  chart_mem_atlas x := ⟨(exists_lambdaChartIdx_mem_source lam hlam x.toULift.down.toRegular).choose,
    rfl⟩

instance instHasGroupoidLambdaStaircaseCarrierULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    HasGroupoid (LambdaStaircaseCarrierULift.{u} lam hlam) translationGroupoid where
  compatible := by
    rintro _ _ ⟨i₁, rfl⟩ ⟨i₂, rfl⟩
    have hEq : (lambdaCarrierChartULift.{u} lam hlam i₁).symm.trans
          (lambdaCarrierChartULift.{u} lam hlam i₂) =
        (lambdaChartIdx lam hlam i₁).symm.trans (lambdaChartIdx lam hlam i₂) := by
      ext z <;> rfl
    rw [hEq]
    exact lambdaChartIdx_symm_trans_mem_translationGroupoid hlam i₁ i₂

/-- Universe-polymorphic `AnalyticTranslationSurface.{u}` realizing Hooper's `λ`-staircase. -/
@[expose] def lambdaStaircaseSurfaceULift.{u} (lam : ℝ) (hlam : 2 ≤ lam) :
    AnalyticTranslationSurface.{u} :=
  let _ : IsManifold 𝓘(ℂ) ω (LambdaStaircaseCarrierULift.{u} lam hlam) :=
    isManifold_of_hasGroupoid_translationGroupoid (LambdaStaircaseCarrierULift.{u} lam hlam)
  { Carrier := LambdaStaircaseCarrierULift.{u} lam hlam
    form := canonicalTranslationOneForm (LambdaStaircaseCarrierULift.{u} lam hlam)
    holomorphic := fun x ↦ (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x).1
    form_ne_zero := fun h ↦ by
      let x₀ : LambdaStaircaseCarrierULift.{u} lam hlam :=
        ⟨ULift.up ⟨infiniteStaircaseInteriorPt 0 (x := 1) (y := 1 / 2)
          (by norm_num) (by norm_num)⟩⟩
      have hne := (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x₀).2
      exact hne (by simp [h]) }

theorem oneFormZeroSet_lambdaStaircaseSurfaceULift.{u} {lam : ℝ} (hlam : 2 ≤ lam) :
    oneFormZeroSet (lambdaStaircaseSurfaceULift.{u} lam hlam).form = ∅ := by
  ext x
  let x' : LambdaStaircaseCarrierULift.{u} lam hlam := x
  simp only [mem_oneFormZeroSet_iff, Set.mem_empty_iff_false, iff_false]
  exact (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x').2

theorem isLambdaStaircaseSurface_lambdaStaircaseSurfaceULift.{u} {lam : ℝ} (hlam : 2 ≤ lam) :
    IsLambdaStaircaseSurface lam (lambdaStaircaseSurfaceULift.{u} lam hlam) := by
  let _ : IsManifold 𝓘(ℂ) ω (LambdaStaircaseCarrierULift.{u} lam hlam) :=
    isManifold_of_hasGroupoid_translationGroupoid (LambdaStaircaseCarrierULift.{u} lam hlam)
  rw [isLambdaStaircaseSurface_iff]
  let e : InfiniteStaircaseRegular ≃ₜ LambdaStaircaseCarrierULift.{u} lam hlam :=
    (LambdaStaircaseCarrier.homeoRegular lam hlam).symm.trans
      (LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).symm
  refine ⟨e, fun n ↦ ⟨lambdaCarrierChartULift.{u} lam hlam (n, 0), ?_, fun x y hx hy ↦ ?_⟩⟩
  · have hmemA : lambdaCarrierChartULift.{u} lam hlam (n, 0) ∈
        ChartedSpace.atlas (H := ℂ) (M := LambdaStaircaseCarrierULift.{u} lam hlam) := ⟨(n, 0), rfl⟩
    have hmemT : lambdaCarrierChartULift.{u} lam hlam (n, 0) ∈
        translationGroupoid.maximalAtlas (LambdaStaircaseCarrierULift.{u} lam hlam) :=
      translationGroupoid.subset_maximalAtlas hmemA
    exact (isFlatChart_iff _ _).mpr
      ⟨StructureGroupoid.maximalAtlas_mono translationGroupoid_le_contDiffGroupoid hmemT,
        fun z hz ↦ canonicalTranslationOneForm_coeff hmemT hz⟩
  · let p : StaircaseRegPt :=
      ⟨(n, ⟨x, Set.Ioo_subset_Icc_self hx⟩, ⟨y, Set.Ioo_subset_Icc_self hy⟩),
        fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hy.1, hy.2]⟩
    have hpt : infiniteStaircaseInteriorPt n hx hy = staircaseRegMk p :=
      Subtype.ext ((infiniteStaircaseInteriorPt_val n hx hy).trans (staircaseRegMk_val p).symm)
    refine ⟨?_, ?_⟩
    · change infiniteStaircaseInteriorPt n hx hy ∈ (lambdaChartInt lam hlam n).source
      rw [hpt, mem_lambdaChartInt_source_iff]; exact ⟨rfl, hx, hy⟩
    · change lambdaChartInt lam hlam n (infiniteStaircaseInteriorPt n hx hy) = _
      rw [hpt, lambdaChartInt_apply_mk hlam n rfl hx hy]; rfl

private lemma isFlatChart_ulift_trans.{u} {lam : ℝ} (hlam : 2 ≤ lam)
    (φ : OpenPartialHomeomorph (LambdaStaircaseCarrier lam hlam) ℂ) :
    isFlatChart (lambdaStaircaseSurfaceULift.{u} lam hlam).form
        ((LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam).transOpenPartialHomeomorph φ) ↔
      isFlatChart (lambdaStaircaseSurface lam hlam).form φ := by
  let _ : IsManifold 𝓘(ℂ) ω (LambdaStaircaseCarrier lam hlam) :=
    isManifold_of_hasGroupoid_translationGroupoid (LambdaStaircaseCarrier lam hlam)
  let _ : IsManifold 𝓘(ℂ) ω (LambdaStaircaseCarrierULift.{u} lam hlam) :=
    isManifold_of_hasGroupoid_translationGroupoid (LambdaStaircaseCarrierULift.{u} lam hlam)
  let e := LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam
  let ψ := e.transOpenPartialHomeomorph φ
  have hmax : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (LambdaStaircaseCarrierULift.{u} lam hlam) ↔
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (LambdaStaircaseCarrier lam hlam) := by
    constructor <;> intro hmem
    · rintro c ⟨i, rfl⟩
      have h := hmem (lambdaCarrierChartULift.{u} lam hlam i) ⟨i, rfl⟩
      have h1 : (lambdaCarrierChart lam hlam i).symm.trans φ =
          (lambdaCarrierChartULift.{u} lam hlam i).symm.trans ψ := by ext z <;> rfl
      have h2 : φ.symm.trans (lambdaCarrierChart lam hlam i) =
          ψ.symm.trans (lambdaCarrierChartULift.{u} lam hlam i) := by ext z <;> rfl
      rw [h1, h2]; exact h
    · rintro c ⟨i, rfl⟩
      have h := hmem (lambdaCarrierChart lam hlam i) ⟨i, rfl⟩
      have h1 : (lambdaCarrierChartULift.{u} lam hlam i).symm.trans ψ =
          (lambdaCarrierChart lam hlam i).symm.trans φ := by ext z <;> rfl
      have h2 : ψ.symm.trans (lambdaCarrierChartULift.{u} lam hlam i) =
          φ.symm.trans (lambdaCarrierChart lam hlam i) := by ext z <;> rfl
      rw [h1, h2]; exact h
  have hcoeff : ∀ (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω
      (LambdaStaircaseCarrierULift.{u} lam hlam))
      (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (LambdaStaircaseCarrier lam hlam))
      (z : ℂ) (hz : z ∈ φ.target),
      (lambdaStaircaseSurfaceULift.{u} lam hlam).form.coeff ψ z =
        (lambdaStaircaseSurface lam hlam).form.coeff φ z := fun hψ hφ z hz ↦ by
    have hψ1 : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (LambdaStaircaseCarrierULift.{u} lam hlam) :=
      IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hψ
    have hφ1 : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (LambdaStaircaseCarrier lam hlam) :=
      IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ
    let y : LambdaStaircaseCarrier lam hlam := φ.symm z
    let y' : LambdaStaircaseCarrierULift.{u} lam hlam := ψ.symm z
    have hy : y ∈ φ.source := φ.map_target hz
    have hy' : y' ∈ ψ.source := ψ.map_target hz
    have hcm0 : chartAt ℂ y ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (LambdaStaircaseCarrier lam hlam) :=
      IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω)
        (StructureGroupoid.maximalAtlas_mono translationGroupoid_le_contDiffGroupoid
          (translationGroupoid.subset_maximalAtlas (chart_mem_atlas ℂ y)))
    have hcmu : chartAt ℂ y' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1
        (LambdaStaircaseCarrierULift.{u} lam hlam) :=
      IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω)
        (StructureGroupoid.maximalAtlas_mono translationGroupoid_le_contDiffGroupoid
          (translationGroupoid.subset_maximalAtlas (chart_mem_atlas ℂ y')))
    have hc0 := OneForm.coeff_eq_coeff_mul_deriv
      (canonicalTranslationOneForm (LambdaStaircaseCarrier lam hlam))
      hcm0 hφ1 (mem_chart_source ℂ y) hy
    have hcu := OneForm.coeff_eq_coeff_mul_deriv
      (canonicalTranslationOneForm (LambdaStaircaseCarrierULift.{u} lam hlam))
      hcmu hψ1 (mem_chart_source ℂ y') hy'
    have h1_0 : (canonicalTranslationOneForm (LambdaStaircaseCarrier lam hlam)).coeff
        (chartAt ℂ y) (chartAt ℂ y y) = 1 :=
      canonicalTranslationOneForm_coeff
        (translationGroupoid.subset_maximalAtlas (chart_mem_atlas ℂ y))
        ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
    have h1_u : (canonicalTranslationOneForm (LambdaStaircaseCarrierULift.{u} lam hlam)).coeff
        (chartAt ℂ y') (chartAt ℂ y' y') = 1 :=
      canonicalTranslationOneForm_coeff
        (translationGroupoid.subset_maximalAtlas (chart_mem_atlas ℂ y'))
        ((chartAt ℂ y').map_source (mem_chart_source ℂ y'))
    have hφy : φ y = z := φ.right_inv hz
    have hψy : ψ y' = z := ψ.right_inv hz
    rw [hφy, h1_0, one_mul] at hc0
    rw [hψy, h1_u, one_mul] at hcu
    change (canonicalTranslationOneForm (LambdaStaircaseCarrierULift.{u} lam hlam)).coeff ψ z =
      (canonicalTranslationOneForm (LambdaStaircaseCarrier lam hlam)).coeff φ z
    rw [hcu, hc0]
    rfl
  constructor <;> intro h
  · rcases (isFlatChart_iff _ _).mp h with ⟨hψ, hc⟩
    have hφ := hmax.mp hψ
    exact (isFlatChart_iff _ _).mpr ⟨hφ, fun z hz ↦ (hcoeff hψ hφ z hz).symm.trans (hc z hz)⟩
  · rcases (isFlatChart_iff _ _).mp h with ⟨hφ, hc⟩
    have hψ := hmax.mpr hφ
    exact (isFlatChart_iff _ _).mpr ⟨hψ, fun z hz ↦ (hcoeff hψ hφ z hz).trans (hc z hz)⟩

/-- Universe lifting preserves `oneFormPosAffineDerivSet` of `lambdaStaircaseSurface`. -/
theorem oneFormPosAffineDerivSet_lambdaStaircaseSurfaceULift.{u} {lam : ℝ} (hlam : 2 ≤ lam) :
    oneFormPosAffineDerivSet (lambdaStaircaseSurfaceULift.{u} lam hlam).form =
      oneFormPosAffineDerivSet (lambdaStaircaseSurface lam hlam).form := by
  let e := LambdaStaircaseCarrierULift.homeoCarrier.{u} lam hlam
  ext A
  rw [mem_oneFormPosAffineDerivSet_iff, mem_oneFormPosAffineDerivSet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.trans (f.trans e), fun x ↦ by simp [oneFormZeroSet_lambdaStaircaseSurface],
      fun x _ φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂ ↦ ?_⟩
    have hxu : e.symm x ∉ oneFormZeroSet (lambdaStaircaseSurfaceULift.{u} lam hlam).form := by
      rw [oneFormZeroSet_lambdaStaircaseSurfaceULift]; exact Set.notMem_empty _
    exact hf.2 hxu (e.transOpenPartialHomeomorph φ₁) (e.transOpenPartialHomeomorph φ₂)
      ((isFlatChart_ulift_trans.{u} hlam φ₁).mpr hφ₁)
      ((isFlatChart_ulift_trans.{u} hlam φ₂).mpr hφ₂) hx₁ hx₂
  · rintro ⟨f, hf⟩
    refine ⟨e.trans (f.trans e.symm), fun x ↦ by simp [oneFormZeroSet_lambdaStaircaseSurfaceULift],
      fun x _ φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂ ↦ ?_⟩
    have hx0 : e x ∉ oneFormZeroSet (lambdaStaircaseSurface lam hlam).form := by
      rw [oneFormZeroSet_lambdaStaircaseSurface]; exact Set.notMem_empty _
    have h1 : e.transOpenPartialHomeomorph (e.symm.transOpenPartialHomeomorph φ₁) = φ₁ := by
      ext p <;> rfl
    have h2 : e.transOpenPartialHomeomorph (e.symm.transOpenPartialHomeomorph φ₂) = φ₂ := by
      ext p <;> rfl
    exact hf.2 hx0 (e.symm.transOpenPartialHomeomorph φ₁) (e.symm.transOpenPartialHomeomorph φ₂)
      ((isFlatChart_ulift_trans.{u} hlam _).mp (h1.symm ▸ hφ₁))
      ((isFlatChart_ulift_trans.{u} hlam _).mp (h2.symm ▸ hφ₂)) hx₁ hx₂

end PaperLib.Dynamics
