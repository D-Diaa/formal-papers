module

public import PaperLib.Combinatorics.Words.BinaryWeightedLength
public import PaperLib.Probability.StochasticCalculus.DupireCalculus.Concatenation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Higher-Order Dupire Functional Calculus

Higher-order regularity hierarchy and structural tools for Dupire's functional calculus on
càdlàg paths over `[0, T]`:
1. Stopped-path extensions, horizon monotonicity, càdlàg integrability, and `StoppedPath` maps.
2. Positive-time vertical differentiability (`HasVertDerivOnPos`) and `vertTarget`.
3. Scalar `unitVertDeriv`, 1D derivative bridge, and linearity of Dupire classes/derivatives.
4. Iterated Dupire derivatives (`singleDupireDeriv`, `iterDupireDeriv`), regularity classes
   (`HasDupireDerivs`, `HasDupireDerivsPos`, `IsDupireCClass`, `IsDupireCSmooth`), and witnesses.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace Metric
open scoped ContDiff Interval Topology

namespace ProbabilityTheory

/-! ### 1. Stopped-Path Extensions, Horizon Monotonicity, and Càdlàg Integrability -/

section HorizonExtensionsAndMono

variable {E G : Type*}

/-- Extending a càdlàg path on `[0, t]` (`t ≥ 0`) by stopping at `t` yields a càdlàg path on
any horizon `[0, T]`. -/
theorem IsCadlagIcc.stopPath_extend [TopologicalSpace E] {t T : ℝ} (ht : 0 ≤ t) {x : ℝ → E}
    (hx : IsCadlagIcc t x) : IsCadlagIcc T (ProbabilityTheory.stopPath t x) := by
  let φ : Icc (0 : ℝ) T → Icc (0 : ℝ) t := fun u ↦ ⟨min u.1 t, le_min u.2.1 ht, min_le_right ..⟩
  have hφ : Continuous φ := (continuous_subtype_val.min continuous_const).subtype_mk _
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · rcases le_or_gt t a.1 with hta | hat
    · exact continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall
        fun u hu ↦ stopPath_eq_of_le (hta.trans (Subtype.coe_lt_coe.mpr hu).le) x)
        (stopPath_eq_of_le hta x)
    · refine (hx.isRightContinuous (φ a)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousWithinAt, ?_⟩)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds hat)] with u hu hut
      exact show min u.1 t > min a.1 t by rw [min_eq_left hut.le, min_eq_left hat.le]; exact hu
  · rcases le_or_gt a.1 t with hat | hta
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (φ a)
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousWithinAt, ?_⟩)⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact show min u.1 t < min a.1 t by
        rw [min_eq_left ((hu : u.1 < a.1).le.trans hat), min_eq_left hat]; exact hu
    · exact ⟨x t, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hta)
          fun _ hu ↦ (stopPath_eq_of_le (le_of_lt hu) x).symm))⟩

/-- For `s, s' ∈ [0, t]` and `t ≤ T`, `supDistIcc T` and `supDistIcc t` agree on `stopPath`. -/
theorem supDistIcc_stopPath_eq_of_le [NormedAddCommGroup E] {t T s s' : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hs : s ∈ Icc 0 t) (hs' : s' ∈ Icc 0 t)
    {x x' : ℝ → E} (hx : IsCadlagIcc t x) (hx' : IsCadlagIcc t x') :
    supDistIcc T (stopPath s x) (stopPath s' x') =
      supDistIcc t (stopPath s x) (stopPath s' x') := by
  have hxs := (hx.mono hs.2).stopPath_extend (T := T) hs.1
  have hxs' := (hx'.mono hs'.2).stopPath_extend (T := T) hs'.1
  refine le_antisymm ((supDistIcc_le_iff (ht.trans htT) hxs hxs').mpr fun u hu ↦ ?_)
    ((supDistIcc_le_iff ht (hx.stopPath s) (hx'.stopPath s')).mpr fun u hu ↦
      norm_sub_le_supDistIcc hxs hxs' ⟨hu.1, hu.2.trans htT⟩)
  rcases le_or_gt u t with hut | htu
  · exact norm_sub_le_supDistIcc (hx.stopPath s) (hx'.stopPath s') ⟨hu.1, hut⟩
  · rw [stopPath_eq_of_le (hs.2.trans htu.le), stopPath_eq_of_le (hs'.2.trans htu.le),
      ← stopPath_eq_of_le hs.2 x, ← stopPath_eq_of_le hs'.2 x']
    exact norm_sub_le_supDistIcc (hx.stopPath s) (hx'.stopPath s') ⟨ht, le_rfl⟩

theorem stoppedPathDist_stopPath_eq_of_le [NormedAddCommGroup E] {t T s s' : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hs : s ∈ Icc 0 t) (hs' : s' ∈ Icc 0 t)
    {x x' : ℝ → E} (hx : IsCadlagIcc t x) (hx' : IsCadlagIcc t x') :
    stoppedPathDist T s (stopPath t x) s' (stopPath t x') = stoppedPathDist t s x s' x' := by
  rw [stoppedPathDist_def, stoppedPathDist_def, stopPath_stopPath, stopPath_stopPath,
    min_eq_left hs.2, min_eq_left hs'.2, supDistIcc_stopPath_eq_of_le ht htT hs hs' hx hx']

theorem IsNonAnticipative.comp_stopPath [TopologicalSpace E] {t T : ℝ} (ht : t ∈ Icc 0 T)
    {F : ℝ → (ℝ → E) → G} (hF : IsNonAnticipative T F) :
    IsNonAnticipative t (fun s x ↦ F s (stopPath t x)) := fun s hs x y hx hy heq ↦ by
  refine hF s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x) (stopPath t y)
    (hx.stopPath_extend ht.1) (hy.stopPath_extend ht.1) fun u hu ↦ ?_
  rw [stopPath_apply, stopPath_apply, min_eq_left (hu.2.trans hs.2)]; exact heq hu

theorem IsNonAnticipative.mono [TopologicalSpace E] {t T : ℝ} (ht : t ∈ Icc 0 T)
    {F : ℝ → (ℝ → E) → G} (hF : IsNonAnticipative T F)
    (hstop : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → F s x = F s (stopPath t x)) :
    IsNonAnticipative t F := fun s hs x y hx hy heq ↦ by
  rw [hstop s hs x hx, hstop s hs y hy]; exact hF.comp_stopPath ht s hs x y hx hy heq

section MetricHorizonMono
variable [NormedAddCommGroup E] [NormedAddCommGroup G] {t T : ℝ} {F : ℝ → (ℝ → E) → G}

theorem IsStoppedContinuous.comp_stopPath (ht : t ∈ Icc 0 T) (hF : IsStoppedContinuous T F) :
    IsStoppedContinuous t (fun s x ↦ F s (stopPath t x)) :=
  ⟨hF.1.comp_stopPath ht, fun s hs x hx ε hε ↦
    let ⟨δ, hδ, hb⟩ := hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x)
      (hx.stopPath_extend ht.1) ε hε
    ⟨δ, hδ, fun s' hs' x' hx' hd ↦ hb s' ⟨hs'.1, hs'.2.trans ht.2⟩ (stopPath t x')
      (hx'.stopPath_extend ht.1)
      (by rwa [stoppedPathDist_stopPath_eq_of_le ht.1 ht.2 hs hs' hx hx'])⟩⟩

theorem IsStoppedContinuous.mono (ht : t ∈ Icc 0 T) (hF : IsStoppedContinuous T F)
    (hstop : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → F s x = F s (stopPath t x)) :
    IsStoppedContinuous t F := ⟨hF.1.mono ht hstop, fun s hs x hx ε hε ↦
  let ⟨δ, hδ, hb⟩ := (hF.comp_stopPath ht).2 s hs x hx ε hε
  ⟨δ, hδ, fun s' hs' x' hx' hd ↦ by
    rw [hstop s hs x hx, hstop s' hs' x' hx']; exact hb s' hs' x' hx' hd⟩⟩

theorem IsLeftStoppedContinuous.comp_stopPath (ht : t ∈ Icc 0 T)
    (hF : IsLeftStoppedContinuous T F) :
    IsLeftStoppedContinuous t (fun s x ↦ F s (stopPath t x)) :=
  ⟨hF.1.comp_stopPath ht, fun s hs x hx ε hε ↦
    let ⟨δ, hδ, hb⟩ := hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x)
      (hx.stopPath_extend ht.1) ε hε
    ⟨δ, hδ, fun s' hs' x' hx' hs's hd ↦ hb s' ⟨hs'.1, hs'.2.trans ht.2⟩ (stopPath t x')
      (hx'.stopPath_extend ht.1) hs's
      (by rwa [stoppedPathDist_stopPath_eq_of_le ht.1 ht.2 hs hs' hx hx'])⟩⟩

theorem IsLeftStoppedContinuous.mono (ht : t ∈ Icc 0 T) (hF : IsLeftStoppedContinuous T F)
    (hstop : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → F s x = F s (stopPath t x)) :
    IsLeftStoppedContinuous t F := ⟨hF.1.mono ht hstop, fun s hs x hx ε hε ↦
  let ⟨δ, hδ, hb⟩ := (hF.comp_stopPath ht).2 s hs x hx ε hε
  ⟨δ, hδ, fun s' hs' x' hx' hs's hd ↦ by
    rw [hstop s hs x hx, hstop s' hs' x' hx']; exact hb s' hs' x' hx' hs's hd⟩⟩

theorem IsContinuousAtFixedTimes.comp_stopPath (ht : t ∈ Icc 0 T)
    (hF : IsContinuousAtFixedTimes T F) :
    IsContinuousAtFixedTimes t (fun s x ↦ F s (stopPath t x)) :=
  ⟨hF.1.comp_stopPath ht, fun s hs x hx ε hε ↦
    let ⟨δ, hδ, hb⟩ := hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x)
      (hx.stopPath_extend ht.1) ε hε
    ⟨δ, hδ, fun x' hx' hsup ↦ by
      rw [← supDistIcc_stopPath_eq_of_le ht.1 ht.2 hs hs hx hx', ← min_eq_left hs.2,
        ← stopPath_stopPath, ← stopPath_stopPath] at hsup
      exact hb (stopPath t x') (hx'.stopPath_extend ht.1) hsup⟩⟩

theorem IsContinuousAtFixedTimes.mono (ht : t ∈ Icc 0 T) (hF : IsContinuousAtFixedTimes T F)
    (hstop : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → F s x = F s (stopPath t x)) :
    IsContinuousAtFixedTimes t F := ⟨hF.1.mono ht hstop, fun s hs x hx ε hε ↦
  let ⟨δ, hδ, hb⟩ := (hF.comp_stopPath ht).2 s hs x hx ε hε
  ⟨δ, hδ, fun x' hx' hs' ↦ by rw [hstop s hs x hx, hstop s hs x' hx']; exact hb x' hx' hs'⟩⟩
end MetricHorizonMono

section DerivHorizonMono
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem horizDeriv_congr_horizon (T₁ T₂ : ℝ) (F : ℝ → (ℝ → E) → G) :
    horizDeriv T₁ F = horizDeriv T₂ F := by rfl

theorem HasHorizDerivOn.comp_stopPath [TopologicalSpace E] {t T : ℝ} (ht : t ∈ Icc 0 T)
    {F DF : ℝ → (ℝ → E) → G} (hF : HasHorizDerivOn T F DF) :
    HasHorizDerivOn t (fun s x ↦ F s (stopPath t x)) (fun s x ↦ DF s (stopPath t x)) :=
  ⟨hF.1.comp_stopPath ht, fun s hs x hx ↦ by
    have hd := hF.2 s ⟨hs.1, hs.2.trans_le ht.2⟩ (stopPath t x) (hx.stopPath_extend ht.1)
    rwa [show stopPath s (stopPath t x) = stopPath t (stopPath s x) by
      rw [stopPath_stopPath, stopPath_stopPath, min_comm s t] ] at hd⟩

theorem HasHorizDerivOn.mono [TopologicalSpace E] {t T : ℝ} (ht : t ∈ Icc 0 T)
    {F DF : ℝ → (ℝ → E) → G} (hF : HasHorizDerivOn T F DF)
    (hDF : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → DF s x = DF s (stopPath t x)) :
    HasHorizDerivOn t F DF := ⟨hF.1.mono ht hDF, fun s hs x hx ↦ by
  have hd := hF.2 s ⟨hs.1, hs.2.trans_le ht.2⟩ (stopPath t x) (hx.stopPath_extend ht.1)
  rwa [stopPath_stopPath, min_eq_left hs.2.le, ← hDF s ⟨hs.1, hs.2.le⟩ x hx] at hd⟩

private lemma vertPerturb_stopPath_of_le [Add E] [Zero E] {s t : ℝ} (hst : s ≤ t) (e : E)
    (x : ℝ → E) : vertPerturb s e (stopPath t x) = vertPerturb s e x := by
  rw [vertPerturb_def, vertPerturb_def, stopPath_stopPath, min_eq_left hst]

private lemma hasVertDerivAt_mono_stopPath [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : ℝ}
    (hst : s ≤ t) {F : ℝ → (ℝ → E) → G} {L : E →L[ℝ] G} {x : ℝ → E}
    (hd : HasVertDerivAt F L s (stopPath t x)) : HasVertDerivAt F L s x := by
  simpa only [hasVertDerivAt_iff, vertPerturb_stopPath_of_le hst] using hd

private lemma hasVertDerivAt_comp_stopPath [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : ℝ}
    (hst : s ≤ t) {F : ℝ → (ℝ → E) → G} {L : E →L[ℝ] G} {x : ℝ → E}
    (hd : HasVertDerivAt F L s (stopPath t x)) :
    HasVertDerivAt (fun u y ↦ F u (stopPath t y)) L s x := by
  simpa only [hasVertDerivAt_iff, stopPath_vertPerturb_of_ge hst,
    vertPerturb_stopPath_of_le hst] using hd

theorem HasVertDerivOn.comp_stopPath [NormedAddCommGroup E] [NormedSpace ℝ E] {t T : ℝ}
    (ht : t ∈ Icc 0 T) {F : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}
    (hF : HasVertDerivOn T F VF) :
    HasVertDerivOn t (fun s x ↦ F s (stopPath t x)) (fun s x ↦ VF s (stopPath t x)) :=
  ⟨hF.1.comp_stopPath ht, fun s hs x hx ↦ hasVertDerivAt_comp_stopPath hs.2
    (hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x) (hx.stopPath_extend ht.1))⟩

theorem HasVertDerivOn.mono [NormedAddCommGroup E] [NormedSpace ℝ E] {t T : ℝ} (ht : t ∈ Icc 0 T)
    {F : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G} (hF : HasVertDerivOn T F VF)
    (hVF : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → VF s x = VF s (stopPath t x)) :
    HasVertDerivOn t F VF := ⟨hF.1.mono ht hVF, fun s hs x hx ↦ by
  rw [hVF s hs x hx]; exact hasVertDerivAt_mono_stopPath hs.2
    (hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x) (hx.stopPath_extend ht.1))⟩
end DerivHorizonMono
end HorizonExtensionsAndMono

section CadlagIntegrabilityAndStoppedPath

variable {E G : Type*}

private def cadlagProjExt {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) (s : ℝ) : E := f (projIcc 0 T hT s)

private lemma eqOn_cadlagProjExt {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) :
    EqOn f (cadlagProjExt hT f) (Icc 0 T) := fun _ hs ↦ by
  simp only [cadlagProjExt, projIcc_of_mem hT hs]

private lemma isRightContinuous_cadlagProjExt [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → E} (hf : IsCadlagIcc T f) : IsRightContinuous (cadlagProjExt hT f) := fun s ↦ by
  rcases lt_or_ge s 0 with hs0 | hs0
  · refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds <|
        eventually_of_mem (Iio_mem_nhds hs0) fun u hu ↦ by
          rw [cadlagProjExt, projIcc_of_le_left hT (le_of_lt hu)])
      (by rw [cadlagProjExt, projIcc_of_le_left hT hs0.le])
  · rcases lt_or_ge s T with hsT | hsT
    · let s' : Icc (0 : ℝ) T := ⟨s, hs0, hsT.le⟩
      have hs_eq : projIcc 0 T hT s = s' := projIcc_of_mem hT ⟨hs0, hsT.le⟩
      have hmaps : Tendsto (projIcc 0 T hT) (𝓝[>] s) (𝓝[>] s') := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hs_eq ▸ continuous_projIcc.continuousWithinAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hsT)] with u hu huT
        exact show (projIcc 0 T hT u : ℝ) > s by
          rw [projIcc_of_mem hT ⟨hs0.trans hu.le, huT.le⟩]; exact hu
      change Tendsto (fun u ↦ f (projIcc 0 T hT u).1) (𝓝[>] s) (𝓝 (f (projIcc 0 T hT s).1))
      rw [hs_eq]; exact (hf.isRightContinuous s').tendsto.comp hmaps
    · refine continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall
        fun u hu ↦ by rw [cadlagProjExt, projIcc_of_right_le hT (hsT.trans (le_of_lt hu))])
        (by rw [cadlagProjExt, projIcc_of_right_le hT hsT])

private noncomputable def approxRightDyadic (m : ℕ) (s : ℝ) : ℝ :=
  ((⌊s * (2 : ℝ) ^ m⌋ : ℝ) + 1) / (2 : ℝ) ^ m

private lemma tendsto_approxRightDyadic (s : ℝ) :
    Tendsto (fun m : ℕ ↦ approxRightDyadic m s) atTop (𝓝[>] s) := by
  have hlt (m : ℕ) : s < approxRightDyadic m s :=
    (lt_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)))
    (Eventually.of_forall hlt)
  have h2 : (⌊s * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m ≤ s :=
    (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlt m).le), approxRightDyadic, add_div,
    inv_pow, one_div]
  linarith

private lemma stronglyMeasurable_cadlagProjExt [NormedAddCommGroup G] {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → G} (hf : IsCadlagIcc T f) : StronglyMeasurable (cadlagProjExt hT f) :=
  stronglyMeasurable_of_tendsto atTop
    (f := fun m s ↦ cadlagProjExt hT f (approxRightDyadic m s))
    (fun m ↦ StronglyMeasurable.of_discrete.comp_measurable
      (f := fun k : ℤ ↦ cadlagProjExt hT f (((k : ℝ) + 1) / (2 : ℝ) ^ m))
      (Int.measurable_floor.comp (measurable_id.mul_const _)))
    (tendsto_pi_nhds.mpr fun s ↦
      (isRightContinuous_cadlagProjExt hT hf s).tendsto.comp (tendsto_approxRightDyadic s))

theorem IsCadlagIcc.stronglyMeasurableAtFilter_nhdsGT [NormedAddCommGroup G] {T t : ℝ}
    (ht : t ∈ Ico 0 T) {f : ℝ → G} (hf : IsCadlagIcc T f) :
    StronglyMeasurableAtFilter f (𝓝[>] t) volume :=
  ⟨Ioo t T, Ioo_mem_nhdsGT ht.2,
    (stronglyMeasurable_cadlagProjExt (ht.1.trans ht.2.le) hf).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hs ↦
        (eqOn_cadlagProjExt (ht.1.trans ht.2.le) f ⟨ht.1.trans hs.1.le, hs.2.le⟩).symm)⟩

theorem IsCadlagIcc.continuousWithinAt_Ioi [TopologicalSpace E] {T t : ℝ} (ht : t ∈ Ico 0 T)
    {f : ℝ → E} (hf : IsCadlagIcc T f) : ContinuousWithinAt f (Ioi t) t :=
  (isRightContinuous_cadlagProjExt (ht.1.trans ht.2.le) hf t).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhdsGT ht.2) fun _ hs ↦
      eqOn_cadlagProjExt (ht.1.trans ht.2.le) f ⟨ht.1.trans hs.1.le, hs.2.le⟩)
    (eqOn_cadlagProjExt (ht.1.trans ht.2.le) f ⟨ht.1, ht.2.le⟩)

/-- Any càdlàg path on `[0, T]` is interval-integrable on `[a, b] ⊆ [0, T]`. -/
theorem IsCadlagIcc.intervalIntegrable [NormedAddCommGroup G] {T a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {f : ℝ → G} (hf : IsCadlagIcc T f) :
    IntervalIntegrable f volume a b :=
  let hT : 0 ≤ T := ha.trans (hab.trans hb); let ⟨C, hC⟩ := hf.bddAbove_norm_Icc
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <|
    (IntegrableOn.of_bound measure_Ioc_lt_top
      (stronglyMeasurable_cadlagProjExt hT hf).aestronglyMeasurable C
      (Eventually.of_forall fun s ↦ hC ⟨projIcc 0 T hT s, rfl⟩)).congr_fun
      (fun _ hs ↦ (eqOn_cadlagProjExt hT f ⟨ha.trans hs.1.le, hs.2.trans hb⟩).symm)
      measurableSet_Ioc

theorem IsCadlagIcc.intervalIntegrable_of_mem [NormedAddCommGroup G] {T a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) {f : ℝ → G} (hf : IsCadlagIcc T f) :
    IntervalIntegrable f volume a b :=
  (le_total a b).elim (fun h ↦ hf.intervalIntegrable ha.1 h hb.2)
    (fun h ↦ (hf.intervalIntegrable hb.1 h ha.2).symm)

private lemma isCadlagIcc_leftPiece [TopologicalSpace E] {T : ℝ} {x : ℝ → E}
    (hx : IsCadlagIcc T x) (a : Icc (0 : ℝ) T) (l : E)
    (hl : Tendsto (fun u : Icc (0 : ℝ) T ↦ x u.1) (𝓝[<] a) (𝓝 l)) :
    IsCadlagIcc T (fun s ↦ if s < a.1 then x s else l) := by
  classical
  have hlt {b : Icc (0 : ℝ) T} (hb : b.1 < a.1) : ∀ᶠ u in 𝓝 b, u.1 < a.1 :=
    (isOpen_Iio.preimage continuous_subtype_val).mem_nhds hb
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · rcases lt_or_ge b.1 a.1 with hba | hab
    · exact (hx.isRightContinuous b).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds ((hlt hba).mono fun _ hu ↦ by simp [hu]))
        (by simp [hba])
    · exact (continuousWithinAt_const (b := l)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ hu ↦ by
          simp [not_lt.mpr (hab.trans (Subtype.coe_lt_coe.mpr hu).le)])
        (by simp [not_lt.mpr hab])
  · rcases lt_trichotomy b.1 a.1 with hba | hba | hab
    · exact ⟨_, (hx.tendsto_nhdsLT b).choose_spec.congr' (eventually_nhdsWithin_of_eventually_nhds
        ((hlt hba).mono fun _ hu ↦ by simp [hu]))⟩
    · obtain rfl : b = a := Subtype.ext hba
      exact ⟨l, hl.congr'
        (eventually_nhdsWithin_of_forall fun _ hu ↦ by simp [Subtype.coe_lt_coe.mpr hu])⟩
    · exact ⟨l, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_eventually_nhds
        (eventually_of_mem ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hab)
          fun _ hu ↦ by simp [not_lt.mpr (le_of_lt hu)]))⟩

/-- A càdlàg path `x` on `[0, T]` induces a càdlàg map `s ↦ [(s, x)]` into `StoppedPath T E`. -/
theorem IsCadlagIcc.stoppedPath [NormedAddCommGroup E] {T : ℝ} {x : ℝ → E}
    (hx : IsCadlagIcc T x) : IsCadlag (fun s : Icc (0 : ℝ) T ↦ StoppedPath.mk s x hx) := by
  classical
  refine ⟨fun a ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, hrc⟩ :=
      Metric.continuousWithinAt_iff.mp (hx.isRightContinuous a) (ε / 3) (by positivity)
    refine ⟨min δ₁ (ε / 3), lt_min hδ₁ (by positivity), fun {u} hau hud ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (hau : a.1 < u.1))] at hud
    have hsup : supDistIcc T (ProbabilityTheory.stopPath u.1 x) (ProbabilityTheory.stopPath a.1 x) ≤
        ε / 3 := by
      refine (supDistIcc_le_iff (a.2.1.trans a.2.2) (hx.stopPath u.1) (hx.stopPath a.1)).mpr
        fun v hv ↦ ?_
      rcases le_or_gt v a.1 with hva | hav
      · rw [stopPath_eq_of_ge (hva.trans (hau : a.1 < u.1).le), stopPath_eq_of_ge hva,
          sub_self, norm_zero]; positivity
      · let w : Icc (0 : ℝ) T := ⟨min v u.1, le_min hv.1 u.2.1, (min_le_left v u.1).trans hv.2⟩
        have haw : a < w := Subtype.coe_lt_coe.mp (lt_min hav hau)
        rw [stopPath_apply, stopPath_eq_of_le hav.le]
        exact (dist_eq_norm (x w.1) (x a.1) ▸ hrc haw (by
          rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr haw))]
          linarith [hud.trans_le (min_le_left δ₁ (ε / 3)), min_le_right v u.1])).le
    rw [StoppedPath.dist_mk, stoppedPathDist_def, abs_of_pos (sub_pos.mpr (hau : a.1 < u.1))]
    linarith [hud.trans_le (min_le_right δ₁ (ε / 3))]
  · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT a
    let xL : ℝ → E := fun s ↦ if s < a.1 then x s else l
    refine ⟨StoppedPath.mk a xL (isCadlagIcc_leftPiece hx a l hl),
      Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hll⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (ε / 4) (by positivity)
    have hll' {y : Icc (0 : ℝ) T} (hy : y < a) (hdy : a.1 - y.1 < δ₁) : ‖x y.1 - l‖ < ε / 4 :=
      dist_eq_norm (x y.1) l ▸ hll hy (by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (Subtype.coe_lt_coe.mpr hy)),
          neg_sub]; exact hdy)
    refine ⟨min δ₁ (ε / 4), lt_min hδ₁ (by positivity), fun {u} hu_lt hud ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (hu_lt : u.1 < a.1)), neg_sub] at hud
    have hxu := hll' hu_lt (hud.trans_le (min_le_left _ _))
    have hsup : supDistIcc T (ProbabilityTheory.stopPath u.1 x)
        (ProbabilityTheory.stopPath a.1 xL) ≤ ε / 2 := by
      refine (supDistIcc_le_iff (a.2.1.trans a.2.2) (hx.stopPath u.1)
        ((isCadlagIcc_leftPiece hx a l hl).stopPath a.1)).mpr fun v hv ↦ ?_
      rcases le_or_gt v u.1 with hvu | huv
      · rw [stopPath_eq_of_ge hvu, stopPath_eq_of_ge (hvu.trans (hu_lt : u.1 < a.1).le),
          ite_eq_left_iff.mpr fun hn ↦ absurd (hvu.trans_lt hu_lt) hn, sub_self, norm_zero]
        positivity
      · rcases lt_or_ge v a.1 with hva | hav
        · have hxv := hll' (Subtype.coe_lt_coe.mpr hva : (⟨v, hv⟩ : Icc (0 : ℝ) T) < a)
            (by linarith [hud.trans_le (min_le_left δ₁ (ε / 4))])
          rw [stopPath_eq_of_le huv.le, stopPath_eq_of_ge hva.le,
            ite_eq_left_iff.mpr fun hn ↦ absurd hva hn]
          exact (norm_sub_le_norm_sub_add_norm_sub (x u.1) l (x v)).trans
            (by rw [norm_sub_rev l]; linarith)
        · rw [stopPath_eq_of_le ((hu_lt : u.1 < a.1).le.trans hav), stopPath_eq_of_le hav,
            ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl a.1)]; linarith [hxu]
    rw [StoppedPath.dist_mk, stoppedPathDist_def,
      abs_of_neg (sub_neg.mpr (hu_lt : u.1 < a.1)), neg_sub]
    linarith [hud.trans_le (min_le_right δ₁ (ε / 4))]

/-- Evaluating a stopped-continuous functional along a stopped càdlàg path is càdlàg on
`[0, T]`. -/
theorem IsStoppedContinuous.isCadlagIcc_eval [NormedAddCommGroup E] [NormedAddCommGroup G]
    {T : ℝ} {φ : ℝ → (ℝ → E) → G} (hφ : IsStoppedContinuous T φ)
    {x : ℝ → E} (hx : IsCadlagIcc T x) : IsCadlagIcc T (fun s ↦ φ s (stopPath s x)) := by
  have heq : (fun s : Icc (0 : ℝ) T ↦ φ s.1 (stopPath s.1 x)) =
      hφ.isNonAnticipative.toStoppedPath ∘ fun s : Icc (0 : ℝ) T ↦ StoppedPath.mk s x hx := by
    ext s; exact (hφ.isNonAnticipative.eq_stopPath s.2 hx).symm
  rw [isCadlagIcc_iff, heq]; exact hx.stoppedPath.continuous_comp hφ.continuous_toStoppedPath

theorem IsStoppedContinuous.isCadlagIcc_apply [NormedAddCommGroup E] [NormedAddCommGroup G]
    {T : ℝ} {φ : ℝ → (ℝ → E) → G} (hφ : IsStoppedContinuous T φ)
    {x : ℝ → E} (hx : IsCadlagIcc T x) : IsCadlagIcc T (fun s ↦ φ s x) :=
  (hφ.isCadlagIcc_eval hx).congr fun _ hs ↦ (hφ.isNonAnticipative.eq_stopPath hs hx).symm
end CadlagIntegrabilityAndStoppedPath

/-! ### 2. Positive-Time Vertical Differentiability and Target Perturbations -/

section VertDerivPosAndTarget

variable {E G : Type*}

section HasVertDerivOnPosSection

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {t T s : ℝ} {F : ℝ → (ℝ → E) → G} {VF : ℝ → (ℝ → E) → E →L[ℝ] G}

/-- Positive-time vertical Fréchet differentiability of `F` on `(0, T]` with derivative `VF`. -/
def HasVertDerivOnPos (T : ℝ) (F : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) : Prop :=
  IsNonAnticipative T VF ∧ ∀ t ∈ Ioc 0 T, ∀ x, IsCadlagIcc T x → HasVertDerivAt F (VF t x) t x

theorem hasVertDerivOnPos_iff (T : ℝ) (F : ℝ → (ℝ → E) → G) (VF : ℝ → (ℝ → E) → E →L[ℝ] G) :
    HasVertDerivOnPos T F VF ↔ IsNonAnticipative T VF ∧
      ∀ t ∈ Ioc 0 T, ∀ x, IsCadlagIcc T x → HasVertDerivAt F (VF t x) t x := by rfl

theorem HasVertDerivOnPos.isNonAnticipative (h : HasVertDerivOnPos T F VF) :
    IsNonAnticipative T VF := h.1

theorem HasVertDerivOnPos.hasVertDerivAt (h : HasVertDerivOnPos T F VF) (ht : t ∈ Ioc 0 T)
    {x : ℝ → E} (hx : IsCadlagIcc T x) : HasVertDerivAt F (VF t x) t x := h.2 t ht x hx

theorem HasVertDerivOn.hasVertDerivOnPos (h : HasVertDerivOn T F VF) : HasVertDerivOnPos T F VF :=
  ⟨h.1, fun t ht x hx ↦ h.2 t (Ioc_subset_Icc_self ht) x hx⟩

theorem HasVertDerivOnPos.vertDeriv_eq (h : HasVertDerivOnPos T F VF) (ht : t ∈ Ioc 0 T)
    {x : ℝ → E} (hx : IsCadlagIcc T x) : vertDeriv F t x = VF t x :=
  (h.2 t ht x hx).vertDeriv_eq

theorem HasVertDerivOnPos.comp_stopPath (ht : t ∈ Icc 0 T) (hF : HasVertDerivOnPos T F VF) :
    HasVertDerivOnPos t (fun s x ↦ F s (stopPath t x)) (fun s x ↦ VF s (stopPath t x)) :=
  ⟨hF.1.comp_stopPath ht, fun s hs x hx ↦ hasVertDerivAt_comp_stopPath hs.2
    (hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x) (hx.stopPath_extend ht.1))⟩

theorem HasVertDerivOnPos.mono (ht : t ∈ Icc 0 T) (hF : HasVertDerivOnPos T F VF)
    (hVF : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → VF s x = VF s (stopPath t x)) :
    HasVertDerivOnPos t F VF :=
  ⟨hF.1.mono ht hVF, fun s hs x hx ↦ by
    rw [hVF s (Ioc_subset_Icc_self hs) x hx]; exact hasVertDerivAt_mono_stopPath hs.2
      (hF.2 s ⟨hs.1, hs.2.trans ht.2⟩ (stopPath t x) (hx.stopPath_extend ht.1))⟩

/-- Under `HasVertDerivOnPos T F VF`, `e ↦ F t (vertPerturb t e x)` is Fréchet differentiable at
every `e₀ : E` for `t ∈ (0, T]`. -/
theorem HasVertDerivOnPos.hasFDerivAt_vertPerturb (h : HasVertDerivOnPos T F VF)
    (ht : t ∈ Ioc 0 T) {x : ℝ → E} (hx : IsCadlagIcc T x) (e₀ : E) :
    HasFDerivAt (fun e : E ↦ F t (vertPerturb t e x)) (VF t (vertPerturb t e₀ x)) e₀ := by
  have hv := (hasVertDerivAt_iff ..).mp (h.2 t ht (vertPerturb t e₀ x) (hx.vertPerturb t e₀))
  have hc := (sub_self e₀ ▸ hv).comp e₀ (f := fun e : E ↦ e - e₀) ((hasFDerivAt_id e₀).sub_const e₀)
  convert hc using 1
  · ext e; simp [vertPerturb_add]
  · ext e; simp

/-- Transfer of `HasVertDerivOnPos` under `shiftConcatFunctional s η` to `(0, T - s]`. -/
theorem HasVertDerivOnPos.shiftConcatFunctional (hs : s ∈ Icc 0 T) {η : ℝ → E}
    (hη : IsCadlagIcc T η) (hVF : HasVertDerivOnPos T F VF) :
    HasVertDerivOnPos (T - s) (ProbabilityTheory.shiftConcatFunctional s η F)
      (ProbabilityTheory.shiftConcatFunctional s η VF) := by
  refine ⟨hVF.1.shiftConcatFunctional hs hη, fun r hr z hz ↦ ?_⟩
  rw [hasVertDerivAt_iff, shiftConcatFunctional_apply]
  simp_rw [shiftConcatFunctional_vertPerturb_pos s η F hr.1 _ z]
  exact hVF.2 (s + r) ⟨add_pos_of_nonneg_of_pos hs.1 hr.1, add_le_of_le_sub_left hr.2⟩
    (contConcat s η z) (hη.contConcat hs hz)

end HasVertDerivOnPosSection

section VertTargetSection

/-- Target vertical perturbation of `x` at time `t` setting the value on `[t, ∞)` to `ε`. -/
def vertTarget [Add E] [Zero E] [Sub E] (t : ℝ) (ε : E) (x : ℝ → E) : ℝ → E :=
  vertPerturb t (ε - x t) x

theorem vertTarget_def [Add E] [Zero E] [Sub E] (t : ℝ) (ε : E) (x : ℝ → E) :
    vertTarget t ε x = vertPerturb t (ε - x t) x := by rfl

@[simp, grind =]
theorem vertTarget_apply [Add E] [Zero E] [Sub E] (t : ℝ) (ε : E) (x : ℝ → E) (s : ℝ) :
    vertTarget t ε x s = x (min s t) + if t ≤ s then ε - x t else 0 := by rfl

theorem vertTarget_eq_left [AddMonoid E] [Sub E] {t s : ℝ} (hst : s < t) (ε : E) (x : ℝ → E) :
    vertTarget t ε x s = x s := vertPerturb_eq_left hst (ε - x t) x

theorem vertTarget_eq_right [AddCommGroup E] {t s : ℝ} (hts : t ≤ s) (ε : E) (x : ℝ → E) :
    vertTarget t ε x s = ε := by rw [vertTarget_def, vertPerturb_eq_right hts, add_sub_cancel]

theorem vertTarget_self_val [AddCommGroup E] (t : ℝ) (ε : E) (x : ℝ → E) :
    vertTarget t ε x t = ε := vertTarget_eq_right le_rfl ε x

@[simp] theorem vertTarget_self [AddGroup E] (t : ℝ) (x : ℝ → E) :
    vertTarget t (x t) x = stopPath t x := by rw [vertTarget_def, sub_self, vertPerturb_zero]

theorem vertPerturb_vertTarget [AddCommGroup E] (t : ℝ) (e ε : E) (x : ℝ → E) :
    vertPerturb t e (vertTarget t ε x) = vertTarget t (ε + e) x := by
  rw [vertTarget_def, vertPerturb_add, sub_add_eq_add_sub, ← vertTarget_def]

theorem vertTarget_vertTarget [AddCommGroup E] (t : ℝ) (ε' ε : E) (x : ℝ → E) :
    vertTarget t ε' (vertTarget t ε x) = vertTarget t ε' x := by
  rw [vertTarget_def, vertTarget_self_val, vertTarget_def, vertPerturb_add,
    show (ε - x t) + (ε' - ε) = ε' - x t by abel, ← vertTarget_def]

theorem stopPath_vertTarget_of_ge [Add E] [Zero E] [Sub E] {t r : ℝ} (htr : t ≤ r)
    (ε : E) (x : ℝ → E) : stopPath r (vertTarget t ε x) = vertTarget t ε x :=
  stopPath_vertPerturb_of_ge htr (ε - x t) x

theorem IsCadlagIcc.vertTarget [TopologicalSpace E] [AddMonoid E] [ContinuousAdd E] [Sub E]
    {T : ℝ} {x : ℝ → E} (hx : IsCadlagIcc T x) (t : ℝ) (ε : E) :
    IsCadlagIcc T (ProbabilityTheory.vertTarget t ε x) := hx.vertPerturb t (ε - x t)

theorem stoppedPathDist_vertTarget_le [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) (t : ℝ)
    (ε : E) {x : ℝ → E} (hx : IsCadlagIcc T x) :
    stoppedPathDist T t (vertTarget t ε x) t x ≤ ‖ε - x t‖ :=
  stoppedPathDist_vertPerturb_le hT t (ε - x t) hx

theorem stoppedPathDist_vertTarget_vertTarget_le [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (t : ℝ) (ε ε' : E) {x : ℝ → E} (hx : IsCadlagIcc T x) :
    stoppedPathDist T t (vertTarget t ε x) t (vertTarget t ε' x) ≤ ‖ε - ε'‖ := by
  rw [← vertTarget_vertTarget t ε ε' x]
  simpa only [vertTarget_self_val] using stoppedPathDist_vertTarget_le hT t ε (hx.vertTarget t ε')

/-- The map `ε ↦ [(t, vertTarget t ε x)]` from `E` into `StoppedPath T E` is `1`-Lipschitz. -/
theorem continuous_stoppedPath_vertTarget [NormedAddCommGroup E] {T : ℝ}
    (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x) :
    Continuous (fun ε : E ↦ StoppedPath.mk t (vertTarget t.1 ε x) (hx.vertTarget t.1 ε)) :=
  LipschitzWith.continuous (K := 1) fun ε ε' ↦ by
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, StoppedPath.dist_mk, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (stoppedPathDist_vertTarget_vertTarget_le (t.2.1.trans t.2.2) t.1 ε ε' hx)

end VertTargetSection
end VertDerivPosAndTarget

/-! ### 3. Scalar `unitVertDeriv`, 1D Derivative Bridge, and Linearity -/

section UnitVertDerivAndLinearity

variable {E G : Type*}

section UnitVertDerivSection
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F F₁ F₂ : ℝ → (ℝ → ℝ) → G} {L L₁ L₂ : ℝ →L[ℝ] G} {v : G} {t : ℝ} {x : ℝ → ℝ}

/-- Scalar-input vertical derivative in direction `1 : ℝ`. -/
def unitVertDeriv (F : ℝ → (ℝ → ℝ) → G) (t : ℝ) (x : ℝ → ℝ) : G := vertDeriv F t x 1

theorem unitVertDeriv_def (F : ℝ → (ℝ → ℝ) → G) :
    unitVertDeriv F = fun t x ↦ vertDeriv F t x 1 := by rfl

@[simp, grind =] theorem unitVertDeriv_apply (F : ℝ → (ℝ → ℝ) → G) (t : ℝ) (x : ℝ → ℝ) :
    unitVertDeriv F t x = vertDeriv F t x 1 := by rfl

theorem hasVertDerivAt_iff_hasDerivAt :
    HasVertDerivAt F L t x ↔ HasDerivAt (fun e : ℝ ↦ F t (vertPerturb t e x)) (L 1) 0 :=
  hasFDerivAt_iff_hasDerivAt

theorem hasVertDerivAt_smulRight_iff :
    HasVertDerivAt F ((1 : ℝ →L[ℝ] ℝ).smulRight v) t x ↔
      HasDerivAt (fun e : ℝ ↦ F t (vertPerturb t e x)) v 0 := by
  simp [hasVertDerivAt_iff_hasDerivAt]

theorem HasDerivAt.hasVertDerivAt (h : HasDerivAt (fun e : ℝ ↦ F t (vertPerturb t e x)) v 0) :
    HasVertDerivAt F ((1 : ℝ →L[ℝ] ℝ).smulRight v) t x := hasVertDerivAt_smulRight_iff.mpr h

theorem unitVertDeriv_eq_deriv (F : ℝ → (ℝ → ℝ) → G) (t : ℝ) (x : ℝ → ℝ) :
    unitVertDeriv F t x = deriv (fun e : ℝ ↦ F t (vertPerturb t e x)) 0 := by
  rw [unitVertDeriv_apply, vertDeriv_def, fderiv_apply_one_eq_deriv]

theorem HasVertDerivAt.unitVertDeriv_eq (h : HasVertDerivAt F L t x) :
    unitVertDeriv F t x = L 1 := by rw [unitVertDeriv_apply, h.vertDeriv_eq]

theorem HasVertDerivAt.unitVertDeriv_eq_of_smulRight
    (h : HasVertDerivAt F ((1 : ℝ →L[ℝ] ℝ).smulRight v) t x) :
    unitVertDeriv F t x = v := by rw [h.unitVertDeriv_eq]; simp

@[simp] theorem unitVertDeriv_const (c : G) :
    unitVertDeriv (fun _ _ ↦ c : ℝ → (ℝ → ℝ) → G) = 0 := by ext t x; simp

@[simp] theorem unitVertDeriv_zero : unitVertDeriv (0 : ℝ → (ℝ → ℝ) → G) = 0 :=
  unitVertDeriv_const 0

theorem IsNonAnticipative.vertDeriv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {T : ℝ} {F : ℝ → (ℝ → E') → G} (hF : IsNonAnticipative T F) :
    IsNonAnticipative T (ProbabilityTheory.vertDeriv F) := fun t ht x y hx hy heq ↦ by
  have heq' : (fun e : E' ↦ F t (vertPerturb t e x)) = fun e : E' ↦ F t (vertPerturb t e y) :=
    funext fun e ↦ hF t ht (vertPerturb t e x) (vertPerturb t e y) (hx.vertPerturb t e)
      (hy.vertPerturb t e) fun u hu ↦ by
        rw [vertPerturb_apply, vertPerturb_apply, stopPath_congr_Icc ht.1 heq hu.1]
  simp only [vertDeriv_def, heq']

theorem IsNonAnticipative.unitVertDeriv {T : ℝ} (hF : IsNonAnticipative T F) :
    IsNonAnticipative T (ProbabilityTheory.unitVertDeriv F) := fun t ht x y hx hy heq ↦ by
  rw [unitVertDeriv_apply, unitVertDeriv_apply, hF.vertDeriv t ht x y hx hy heq]

theorem HasVertDerivAt.unitVertDeriv_add (h₁ : HasVertDerivAt F₁ L₁ t x)
    (h₂ : HasVertDerivAt F₂ L₂ t x) :
    unitVertDeriv (F₁ + F₂) t x = unitVertDeriv F₁ t x + unitVertDeriv F₂ t x := by
  rw [unitVertDeriv_eq_deriv, h₁.unitVertDeriv_eq, h₂.unitVertDeriv_eq]
  exact ((hasVertDerivAt_iff_hasDerivAt.mp h₁).add (hasVertDerivAt_iff_hasDerivAt.mp h₂)).deriv

theorem HasVertDerivAt.unitVertDeriv_smul (c : ℝ) (h : HasVertDerivAt F L t x) :
    unitVertDeriv (c • F) t x = c • unitVertDeriv F t x := by
  rw [unitVertDeriv_eq_deriv, h.unitVertDeriv_eq]
  exact ((hasVertDerivAt_iff_hasDerivAt.mp h).const_smul c).deriv

theorem HasVertDerivAt.unitVertDeriv_neg (h : HasVertDerivAt F L t x) :
    unitVertDeriv (-F) t x = -unitVertDeriv F t x := by
  rw [unitVertDeriv_eq_deriv, h.unitVertDeriv_eq]
  exact (hasVertDerivAt_iff_hasDerivAt.mp h).neg.deriv

theorem HasVertDerivAt.unitVertDeriv_sub (h₁ : HasVertDerivAt F₁ L₁ t x)
    (h₂ : HasVertDerivAt F₂ L₂ t x) :
    unitVertDeriv (F₁ - F₂) t x = unitVertDeriv F₁ t x - unitVertDeriv F₂ t x := by
  rw [unitVertDeriv_eq_deriv, h₁.unitVertDeriv_eq, h₂.unitVertDeriv_eq]
  exact ((hasVertDerivAt_iff_hasDerivAt.mp h₁).sub (hasVertDerivAt_iff_hasDerivAt.mp h₂)).deriv
end UnitVertDerivSection

section LinearitySection

section NonAnticipativeLinearity
variable [TopologicalSpace E] {T : ℝ} {F F₁ F₂ : ℝ → (ℝ → E) → G}

theorem IsNonAnticipative.zero [Zero G] (T : ℝ) : IsNonAnticipative T (0 : ℝ → (ℝ → E) → G) :=
  IsNonAnticipative.const T 0

theorem IsNonAnticipative.add [Add G] (h₁ : IsNonAnticipative T F₁)
    (h₂ : IsNonAnticipative T F₂) : IsNonAnticipative T (F₁ + F₂) :=
  fun t ht x y hx hy heq ↦ by simp [h₁ t ht x y hx hy heq, h₂ t ht x y hx hy heq]

theorem IsNonAnticipative.smul {R : Type*} [SMul R G] (c : R) (hF : IsNonAnticipative T F) :
    IsNonAnticipative T (c • F) := fun t ht x y hx hy heq ↦ by simp [hF t ht x y hx hy heq]

theorem IsNonAnticipative.neg [Neg G] (hF : IsNonAnticipative T F) :
    IsNonAnticipative T (-F) := fun t ht x y hx hy heq ↦ by simp [hF t ht x y hx hy heq]

theorem IsNonAnticipative.sub [Sub G] (h₁ : IsNonAnticipative T F₁)
    (h₂ : IsNonAnticipative T F₂) : IsNonAnticipative T (F₁ - F₂) :=
  fun t ht x y hx hy heq ↦ by simp [h₁ t ht x y hx hy heq, h₂ t ht x y hx hy heq]
end NonAnticipativeLinearity

section StoppedContinuousLinearity
variable [NormedAddCommGroup E] [NormedAddCommGroup G] {T : ℝ} {F F₁ F₂ : ℝ → (ℝ → E) → G}

theorem IsStoppedContinuous.zero (T : ℝ) : IsStoppedContinuous T (0 : ℝ → (ℝ → E) → G) :=
  isStoppedContinuous_const T 0

theorem IsStoppedContinuous.add (h₁ : IsStoppedContinuous T F₁) (h₂ : IsStoppedContinuous T F₂) :
    IsStoppedContinuous T (F₁ + F₂) := ⟨h₁.1.add h₂.1, fun t ht x hx ε hε ↦
  let ⟨δ₁, hδ₁, hb₁⟩ := h₁.2 t ht x hx (ε / 2) (by positivity)
  let ⟨δ₂, hδ₂, hb₂⟩ := h₂.2 t ht x hx (ε / 2) (by positivity)
  ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t' ht' x' hx' hd ↦ by
    simpa only [Pi.add_apply, add_sub_add_comm] using (norm_add_le _ _).trans_lt
      ((add_lt_add (hb₁ t' ht' x' hx' (hd.trans_le (min_le_left _ _)))
        (hb₂ t' ht' x' hx' (hd.trans_le (min_le_right _ _)))).trans_eq (add_halves ε))⟩⟩

theorem IsStoppedContinuous.smul [NormedSpace ℝ G] (c : ℝ) (hF : IsStoppedContinuous T F) :
    IsStoppedContinuous T (c • F) := ⟨hF.1.smul c, fun t ht x hx ε hε ↦ by
  by_cases hc : c = 0
  · subst hc; exact ⟨1, one_pos, fun t' _ x' _ _ ↦ by simpa⟩
  · obtain ⟨δ, hδ, hb⟩ := hF.2 t ht x hx (ε / ‖c‖) (div_pos hε (norm_pos_iff.mpr hc))
    exact ⟨δ, hδ, fun t' ht' x' hx' hd ↦ by
      simpa only [Pi.smul_apply, ← smul_sub, norm_smul] using (mul_lt_mul_of_pos_left
        (hb t' ht' x' hx' hd) (norm_pos_iff.mpr hc)).trans_eq
          (mul_div_cancel₀ ε (norm_ne_zero_iff.mpr hc))⟩⟩

theorem IsStoppedContinuous.neg (hF : IsStoppedContinuous T F) : IsStoppedContinuous T (-F) :=
  ⟨hF.1.neg, fun t ht x hx ε hε ↦ let ⟨δ, hδ, hb⟩ := hF.2 t ht x hx ε hε
    ⟨δ, hδ, fun t' ht' x' hx' hd ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hb t' ht' x' hx' hd⟩⟩

theorem IsStoppedContinuous.sub (h₁ : IsStoppedContinuous T F₁) (h₂ : IsStoppedContinuous T F₂) :
    IsStoppedContinuous T (F₁ - F₂) := by simpa only [sub_eq_add_neg] using h₁.add h₂.neg
end StoppedContinuousLinearity

section DerivLinearity
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

@[simp] theorem horizDeriv_zero (T : ℝ) (t : ℝ) (x : ℝ → E) :
    horizDeriv T (0 : ℝ → (ℝ → E) → G) t x = 0 := horizDeriv_const T 0 t x

section Horiz
variable [TopologicalSpace E] {T : ℝ} {F F₁ F₂ DF DF₁ DF₂ : ℝ → (ℝ → E) → G}

theorem HasHorizDerivOn.zero (T : ℝ) :
    HasHorizDerivOn T (0 : ℝ → (ℝ → E) → G) (0 : ℝ → (ℝ → E) → G) := hasHorizDerivOn_const T 0

theorem HasHorizDerivOn.add (h₁ : HasHorizDerivOn T F₁ DF₁) (h₂ : HasHorizDerivOn T F₂ DF₂) :
    HasHorizDerivOn T (F₁ + F₂) (DF₁ + DF₂) :=
  ⟨h₁.1.add h₂.1, fun t ht x hx ↦ (h₁.2 t ht x hx).add (h₂.2 t ht x hx)⟩

theorem HasHorizDerivOn.smul (c : ℝ) (h : HasHorizDerivOn T F DF) :
    HasHorizDerivOn T (c • F) (c • DF) :=
  ⟨h.1.smul c, fun t ht x hx ↦ (h.2 t ht x hx).const_smul c⟩

theorem HasHorizDerivOn.neg (h : HasHorizDerivOn T F DF) : HasHorizDerivOn T (-F) (-DF) :=
  ⟨h.1.neg, fun t ht x hx ↦ (h.2 t ht x hx).neg⟩

theorem HasHorizDerivOn.sub (h₁ : HasHorizDerivOn T F₁ DF₁) (h₂ : HasHorizDerivOn T F₂ DF₂) :
    HasHorizDerivOn T (F₁ - F₂) (DF₁ - DF₂) :=
  ⟨h₁.1.sub h₂.1, fun t ht x hx ↦ (h₁.2 t ht x hx).sub (h₂.2 t ht x hx)⟩

theorem HasHorizDerivOn.horizDeriv_add (h₁ : HasHorizDerivOn T F₁ DF₁)
    (h₂ : HasHorizDerivOn T F₂ DF₂) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) :
    horizDeriv T (F₁ + F₂) t x = horizDeriv T F₁ t x + horizDeriv T F₂ t x := by
  simp [(h₁.add h₂).horizDeriv_eq ht hx, h₁.horizDeriv_eq ht hx, h₂.horizDeriv_eq ht hx]

theorem HasHorizDerivOn.horizDeriv_smul (c : ℝ) (h : HasHorizDerivOn T F DF) {t : ℝ}
    (ht : t ∈ Ico 0 T) {x : ℝ → E} (hx : IsCadlagIcc T x) :
    horizDeriv T (c • F) t x = c • horizDeriv T F t x := by
  simp [(h.smul c).horizDeriv_eq ht hx, h.horizDeriv_eq ht hx]

theorem HasHorizDerivOn.horizDeriv_neg (h : HasHorizDerivOn T F DF) {t : ℝ} (ht : t ∈ Ico 0 T)
    {x : ℝ → E} (hx : IsCadlagIcc T x) : horizDeriv T (-F) t x = -horizDeriv T F t x := by
  simp [h.neg.horizDeriv_eq ht hx, h.horizDeriv_eq ht hx]

theorem HasHorizDerivOn.horizDeriv_sub (h₁ : HasHorizDerivOn T F₁ DF₁)
    (h₂ : HasHorizDerivOn T F₂ DF₂) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) :
    horizDeriv T (F₁ - F₂) t x = horizDeriv T F₁ t x - horizDeriv T F₂ t x := by
  simp [(h₁.sub h₂).horizDeriv_eq ht hx, h₁.horizDeriv_eq ht hx, h₂.horizDeriv_eq ht hx]
end Horiz

section Vert
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
  {F F₁ F₂ : ℝ → (ℝ → E) → G} {VF VF₁ VF₂ : ℝ → (ℝ → E) → E →L[ℝ] G}

theorem HasVertDerivOn.zero (T : ℝ) :
    HasVertDerivOn T (0 : ℝ → (ℝ → E) → G) (0 : ℝ → (ℝ → E) → E →L[ℝ] G) :=
  hasVertDerivOn_const T 0

theorem HasVertDerivOn.add (h₁ : HasVertDerivOn T F₁ VF₁) (h₂ : HasVertDerivOn T F₂ VF₂) :
    HasVertDerivOn T (F₁ + F₂) (VF₁ + VF₂) :=
  ⟨h₁.1.add h₂.1, fun t ht x hx ↦ (h₁.2 t ht x hx).add (h₂.2 t ht x hx)⟩

theorem HasVertDerivOn.smul (c : ℝ) (h : HasVertDerivOn T F VF) :
    HasVertDerivOn T (c • F) (c • VF) :=
  ⟨h.1.smul c, fun t ht x hx ↦ (h.2 t ht x hx).const_smul c⟩

theorem HasVertDerivOn.neg (h : HasVertDerivOn T F VF) : HasVertDerivOn T (-F) (-VF) :=
  ⟨h.1.neg, fun t ht x hx ↦ (h.2 t ht x hx).neg⟩

theorem HasVertDerivOn.sub (h₁ : HasVertDerivOn T F₁ VF₁) (h₂ : HasVertDerivOn T F₂ VF₂) :
    HasVertDerivOn T (F₁ - F₂) (VF₁ - VF₂) :=
  ⟨h₁.1.sub h₂.1, fun t ht x hx ↦ (h₁.2 t ht x hx).sub (h₂.2 t ht x hx)⟩

@[simp] theorem hasVertDerivOnPos_const (T : ℝ) (c : G) :
    HasVertDerivOnPos T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) (fun _ _ ↦ 0) :=
  (hasVertDerivOn_const T c).hasVertDerivOnPos

theorem HasVertDerivOnPos.zero (T : ℝ) :
    HasVertDerivOnPos T (0 : ℝ → (ℝ → E) → G) (0 : ℝ → (ℝ → E) → E →L[ℝ] G) :=
  hasVertDerivOnPos_const T 0

theorem HasVertDerivOnPos.add (h₁ : HasVertDerivOnPos T F₁ VF₁)
    (h₂ : HasVertDerivOnPos T F₂ VF₂) : HasVertDerivOnPos T (F₁ + F₂) (VF₁ + VF₂) :=
  ⟨h₁.1.add h₂.1, fun t ht x hx ↦ (h₁.2 t ht x hx).add (h₂.2 t ht x hx)⟩

theorem HasVertDerivOnPos.smul (c : ℝ) (h : HasVertDerivOnPos T F VF) :
    HasVertDerivOnPos T (c • F) (c • VF) :=
  ⟨h.1.smul c, fun t ht x hx ↦ (h.2 t ht x hx).const_smul c⟩

theorem HasVertDerivOnPos.neg (h : HasVertDerivOnPos T F VF) : HasVertDerivOnPos T (-F) (-VF) :=
  ⟨h.1.neg, fun t ht x hx ↦ (h.2 t ht x hx).neg⟩

theorem HasVertDerivOnPos.sub (h₁ : HasVertDerivOnPos T F₁ VF₁)
    (h₂ : HasVertDerivOnPos T F₂ VF₂) : HasVertDerivOnPos T (F₁ - F₂) (VF₁ - VF₂) :=
  ⟨h₁.1.sub h₂.1, fun t ht x hx ↦ (h₁.2 t ht x hx).sub (h₂.2 t ht x hx)⟩
end Vert
end DerivLinearity
end LinearitySection
end UnitVertDerivAndLinearity

/-! ### 4. Iterated Dupire Derivatives, `C^{K,L}`, and Canonical Witnesses -/

section IteratedDupireDerivatives

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Single Dupire derivative step (`false` for horizontal, `true` for scalar vertical). -/
def singleDupireDeriv (T : ℝ) (b : Bool) (F : ℝ → (ℝ → ℝ) → G) : ℝ → (ℝ → ℝ) → G :=
  if b then unitVertDeriv F else horizDeriv T F

theorem singleDupireDeriv_def (T : ℝ) (b : Bool) (F : ℝ → (ℝ → ℝ) → G) :
    singleDupireDeriv T b F = if b then unitVertDeriv F else horizDeriv T F := by rfl

@[simp] theorem singleDupireDeriv_false (T : ℝ) (F : ℝ → (ℝ → ℝ) → G) :
    singleDupireDeriv T false F = horizDeriv T F := by rfl

@[simp] theorem singleDupireDeriv_true (T : ℝ) (F : ℝ → (ℝ → ℝ) → G) :
    singleDupireDeriv T true F = unitVertDeriv F := by rfl

@[simp] theorem singleDupireDeriv_const (T : ℝ) (b : Bool) (c : G) :
    singleDupireDeriv T b (fun _ _ ↦ c : ℝ → (ℝ → ℝ) → G) = 0 := by cases b <;> ext t x <;> simp

@[simp] theorem singleDupireDeriv_zero (T : ℝ) (b : Bool) :
    singleDupireDeriv T b (0 : ℝ → (ℝ → ℝ) → G) = 0 := singleDupireDeriv_const T b 0

theorem singleDupireDeriv_congr_horizon (T₁ T₂ : ℝ) (b : Bool) (F : ℝ → (ℝ → ℝ) → G) :
    singleDupireDeriv T₁ b F = singleDupireDeriv T₂ b F := by cases b <;> rfl

/-- Iterated Dupire derivative along a binary word `α : List Bool` (head-applied last). -/
def iterDupireDeriv (T : ℝ) : List Bool → (ℝ → (ℝ → ℝ) → G) → (ℝ → (ℝ → ℝ) → G)
  | [] => id
  | b :: α => fun F ↦ singleDupireDeriv T b (iterDupireDeriv T α F)

theorem iterDupireDeriv_def (T : ℝ) (α : List Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T α F = match α with
      | [] => F | b :: β => singleDupireDeriv T b (iterDupireDeriv T β F) := by cases α <;> rfl

@[simp] theorem iterDupireDeriv_nil (T : ℝ) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T [] F = F := by rfl

@[simp] theorem iterDupireDeriv_cons (T : ℝ) (b : Bool) (α : List Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T (b :: α) F = singleDupireDeriv T b (iterDupireDeriv T α F) := by rfl

theorem iterDupireDeriv_false_cons (T : ℝ) (α : List Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T (false :: α) F = horizDeriv T (iterDupireDeriv T α F) := by rfl

theorem iterDupireDeriv_true_cons (T : ℝ) (α : List Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T (true :: α) F = unitVertDeriv (iterDupireDeriv T α F) := by rfl

theorem iterDupireDeriv_append (T : ℝ) (α β : List Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T (α ++ β) F = iterDupireDeriv T α (iterDupireDeriv T β F) := by
  induction α with
  | nil => rfl | cons b α ih => simp only [List.cons_append, iterDupireDeriv_cons, ih]

theorem iterDupireDeriv_snoc (T : ℝ) (α : List Bool) (b : Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T (α ++ [b]) F = iterDupireDeriv T α (singleDupireDeriv T b F) :=
  iterDupireDeriv_append T α [b] F

@[simp] theorem iterDupireDeriv_zero (T : ℝ) (α : List Bool) :
    iterDupireDeriv T α (0 : ℝ → (ℝ → ℝ) → G) = 0 := by
  induction α with | nil => rfl | cons b α ih => simp [ih]

theorem iterDupireDeriv_const_of_ne_nil (T : ℝ) {α : List Bool} (hα : α ≠ []) (c : G) :
    iterDupireDeriv T α (fun _ _ ↦ c : ℝ → (ℝ → ℝ) → G) = 0 := by
  induction α with
  | nil => exact absurd rfl hα
  | cons b β ih => cases β with | nil => simp | cons c' γ => simp [ih (List.cons_ne_nil c' γ)]

theorem iterDupireDeriv_congr_horizon (T₁ T₂ : ℝ) (α : List Bool) (F : ℝ → (ℝ → ℝ) → G) :
    iterDupireDeriv T₁ α F = iterDupireDeriv T₂ α F := by
  induction α with | nil => rfl | cons b α ih =>
    simp only [iterDupireDeriv_cons, ih]; exact singleDupireDeriv_congr_horizon ..

private lemma iterDupireDeriv_stopPath_of_ne_nil (T : ℝ) {α : List Bool} (hα : α ≠ [])
    (F : ℝ → (ℝ → ℝ) → G) {s t : ℝ} (hst : s ≤ t) (x : ℝ → ℝ) :
    iterDupireDeriv T α F s (stopPath t x) = iterDupireDeriv T α F s x := by
  rcases α with _ | ⟨b, β⟩
  · exact absurd rfl hα
  · cases b
    · simp [horizDeriv_def, stopPath_stopPath, min_eq_left hst]
    · simp only [iterDupireDeriv_true_cons, unitVertDeriv_apply, vertDeriv_def]
      simp_rw [vertPerturb_stopPath_of_le hst]

/-- Witnessed Dupire differentiability up to horizontal order `K` and vertical order `L` on
`[0, T]`. -/
def HasDupireDerivs (T : ℝ) (K L : ℕ) (F : ℝ → (ℝ → ℝ) → G)
    (D : List Bool → ℝ → (ℝ → ℝ) → G) : Prop :=
  D [] = F ∧ (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L → IsStoppedContinuous T (D α)) ∧
    (∀ α, α.binaryZeroCount + 1 ≤ K → α.binaryOneCount ≤ L →
      HasHorizDerivOn T (D α) (D (false :: α))) ∧
    (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount + 1 ≤ L →
      HasVertDerivOn T (D α) (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (D (true :: α) t x)))

theorem hasDupireDerivs_iff (T : ℝ) (K L : ℕ) (F : ℝ → (ℝ → ℝ) → G)
    (D : List Bool → ℝ → (ℝ → ℝ) → G) :
    HasDupireDerivs T K L F D ↔ D [] = F ∧
      (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L → IsStoppedContinuous T (D α)) ∧
      (∀ α, α.binaryZeroCount + 1 ≤ K → α.binaryOneCount ≤ L →
        HasHorizDerivOn T (D α) (D (false :: α))) ∧
      (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount + 1 ≤ L →
        HasVertDerivOn T (D α)
          (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (D (true :: α) t x))) := by rfl

/-- Witnessed Dupire differentiability up to order `(K, L)` with vertical derivatives on
`(0, T]`. -/
def HasDupireDerivsPos (T : ℝ) (K L : ℕ) (F : ℝ → (ℝ → ℝ) → G)
    (D : List Bool → ℝ → (ℝ → ℝ) → G) : Prop :=
  D [] = F ∧ (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L → IsStoppedContinuous T (D α)) ∧
    (∀ α, α.binaryZeroCount + 1 ≤ K → α.binaryOneCount ≤ L →
      HasHorizDerivOn T (D α) (D (false :: α))) ∧
    (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount + 1 ≤ L →
      HasVertDerivOnPos T (D α) (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (D (true :: α) t x)))

theorem hasDupireDerivsPos_iff (T : ℝ) (K L : ℕ) (F : ℝ → (ℝ → ℝ) → G)
    (D : List Bool → ℝ → (ℝ → ℝ) → G) :
    HasDupireDerivsPos T K L F D ↔ D [] = F ∧
      (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L → IsStoppedContinuous T (D α)) ∧
      (∀ α, α.binaryZeroCount + 1 ≤ K → α.binaryOneCount ≤ L →
        HasHorizDerivOn T (D α) (D (false :: α))) ∧
      (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount + 1 ≤ L →
        HasVertDerivOnPos T (D α)
          (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (D (true :: α) t x))) := by rfl

theorem HasDupireDerivs.nil_eq {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivs T K L F D) : D [] = F := h.1

theorem HasDupireDerivs.isStoppedContinuous {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivs T K L F D) {α : List Bool}
    (h0 : α.binaryZeroCount ≤ K) (h1 : α.binaryOneCount ≤ L) :
    IsStoppedContinuous T (D α) := h.2.1 α h0 h1

theorem HasDupireDerivs.hasHorizDerivOn {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivs T K L F D) {α : List Bool}
    (h0 : α.binaryZeroCount + 1 ≤ K) (h1 : α.binaryOneCount ≤ L) :
    HasHorizDerivOn T (D α) (D (false :: α)) := h.2.2.1 α h0 h1

theorem HasDupireDerivs.hasVertDerivOn {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivs T K L F D) {α : List Bool}
    (h0 : α.binaryZeroCount ≤ K) (h1 : α.binaryOneCount + 1 ≤ L) :
    HasVertDerivOn T (D α) (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (D (true :: α) t x)) :=
  h.2.2.2 α h0 h1

theorem HasDupireDerivsPos.nil_eq {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivsPos T K L F D) : D [] = F := h.1

theorem HasDupireDerivsPos.isStoppedContinuous {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivsPos T K L F D) {α : List Bool}
    (h0 : α.binaryZeroCount ≤ K) (h1 : α.binaryOneCount ≤ L) :
    IsStoppedContinuous T (D α) := h.2.1 α h0 h1

theorem HasDupireDerivsPos.hasHorizDerivOn {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivsPos T K L F D) {α : List Bool}
    (h0 : α.binaryZeroCount + 1 ≤ K) (h1 : α.binaryOneCount ≤ L) :
    HasHorizDerivOn T (D α) (D (false :: α)) := h.2.2.1 α h0 h1

theorem HasDupireDerivsPos.hasVertDerivOnPos {T : ℝ} {K L : ℕ} {F : ℝ → (ℝ → ℝ) → G}
    {D : List Bool → ℝ → (ℝ → ℝ) → G} (h : HasDupireDerivsPos T K L F D) {α : List Bool}
    (h0 : α.binaryZeroCount ≤ K) (h1 : α.binaryOneCount + 1 ≤ L) :
    HasVertDerivOnPos T (D α) (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (D (true :: α) t x)) :=
  h.2.2.2 α h0 h1

/-- Canonical Dupire regularity class `C^{K,L}(Λ_T)` using `iterDupireDeriv`. -/
def IsDupireCClass (T : ℝ) (K L : ℕ) (F : ℝ → (ℝ → ℝ) → G) : Prop :=
  HasDupireDerivs T K L F (fun α ↦ iterDupireDeriv T α F)

theorem isDupireCClass_iff (T : ℝ) (K L : ℕ) (F : ℝ → (ℝ → ℝ) → G) :
    IsDupireCClass T K L F ↔ HasDupireDerivs T K L F (fun α ↦ iterDupireDeriv T α F) := by rfl

/-- Smooth Dupire class `C^∞(Λ_T)`: `IsDupireCClass T K L F` for all `K, L : ℕ`. -/
def IsDupireCSmooth (T : ℝ) (F : ℝ → (ℝ → ℝ) → G) : Prop := ∀ K L : ℕ, IsDupireCClass T K L F

theorem isDupireCSmooth_iff (T : ℝ) (F : ℝ → (ℝ → ℝ) → G) :
    IsDupireCSmooth T F ↔ ∀ K L : ℕ, IsDupireCClass T K L F := by rfl

section DupireClassAPI
variable {t T s : ℝ} {K K' L L' : ℕ} {F F₁ F₂ : ℝ → (ℝ → ℝ) → G}
  {D D₁ D₂ : List Bool → ℝ → (ℝ → ℝ) → G}

private lemma dupire_mono_time_core (ht : t ∈ Icc 0 T)
    (h1 : ∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L → IsStoppedContinuous T (D α))
    (h2 : ∀ α, α.binaryZeroCount + 1 ≤ K → α.binaryOneCount ≤ L →
      HasHorizDerivOn T (D α) (D (false :: α)))
    (hstop : ∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L →
      ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → D α s x = D α s (stopPath t x)) :
    (∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L → IsStoppedContinuous t (D α)) ∧
    (∀ α, α.binaryZeroCount + 1 ≤ K → α.binaryOneCount ≤ L →
      HasHorizDerivOn t (D α) (D (false :: α))) :=
  ⟨fun α h0 h1' ↦ (h1 α h0 h1').mono ht (hstop α h0 h1'), fun α h0 h1' ↦
    (h2 α h0 h1').mono ht (hstop (false :: α) (by simpa using h0) (by simpa using h1'))⟩

private lemma smulRight_add_fn (f₁ f₂ : ℝ → (ℝ → ℝ) → G) :
    (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f₁ t x)) +
        (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f₂ t x)) =
      fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight ((f₁ + f₂) t x) := by
  ext t x; simp [smul_add]

private lemma smulRight_smul_fn (c : ℝ) (f : ℝ → (ℝ → ℝ) → G) :
    c • (fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f t x)) =
      fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight ((c • f) t x) := by
  ext t x; simp [smul_comm]

private lemma smulRight_neg_fn (f : ℝ → (ℝ → ℝ) → G) :
    -(fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f t x)) =
      fun t x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight ((-f) t x) := by
  ext t x; simp

theorem HasDupireDerivs.hasDupireDerivsPos (h : HasDupireDerivs T K L F D) :
    HasDupireDerivsPos T K L F D :=
  ⟨h.1, h.2.1, h.2.2.1, fun α h0 h1 ↦ (h.2.2.2 α h0 h1).hasVertDerivOnPos⟩

theorem HasDupireDerivs.mono_order (hK : K ≤ K') (hL : L ≤ L') (h : HasDupireDerivs T K' L' F D) :
    HasDupireDerivs T K L F D :=
  ⟨h.1, fun α h0 h1 ↦ h.2.1 α (h0.trans hK) (h1.trans hL), fun α h0 h1 ↦
    h.2.2.1 α (h0.trans hK) (h1.trans hL), fun α h0 h1 ↦ h.2.2.2 α (h0.trans hK) (h1.trans hL)⟩

theorem HasDupireDerivsPos.mono_order (hK : K ≤ K') (hL : L ≤ L')
    (h : HasDupireDerivsPos T K' L' F D) : HasDupireDerivsPos T K L F D :=
  ⟨h.1, fun α h0 h1 ↦ h.2.1 α (h0.trans hK) (h1.trans hL), fun α h0 h1 ↦
    h.2.2.1 α (h0.trans hK) (h1.trans hL), fun α h0 h1 ↦ h.2.2.2 α (h0.trans hK) (h1.trans hL)⟩

theorem HasDupireDerivs.comp_stopPath (ht : t ∈ Icc 0 T) (h : HasDupireDerivs T K L F D) :
    HasDupireDerivs t K L (fun s x ↦ F s (stopPath t x)) (fun α s x ↦ D α s (stopPath t x)) :=
  ⟨by dsimp; rw [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).comp_stopPath ht, fun α h0 h1 ↦
    (h.2.2.1 α h0 h1).comp_stopPath ht, fun α h0 h1 ↦ (h.2.2.2 α h0 h1).comp_stopPath ht⟩

theorem HasDupireDerivs.mono_time (ht : t ∈ Icc 0 T) (h : HasDupireDerivs T K L F D)
    (hstop : ∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L →
      ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → D α s x = D α s (stopPath t x)) :
    HasDupireDerivs t K L F D :=
  let c := dupire_mono_time_core ht h.2.1 h.2.2.1 hstop
  ⟨h.1, c.1, c.2, fun α h0 h1 ↦ (h.2.2.2 α h0 h1).mono ht fun s hs x hx ↦
    congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight)
      (hstop (true :: α) (by simpa using h0) (by simpa using h1) s hs x hx)⟩

theorem HasDupireDerivsPos.comp_stopPath (ht : t ∈ Icc 0 T) (h : HasDupireDerivsPos T K L F D) :
    HasDupireDerivsPos t K L (fun s x ↦ F s (stopPath t x)) (fun α s x ↦ D α s (stopPath t x)) :=
  ⟨by dsimp; rw [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).comp_stopPath ht, fun α h0 h1 ↦
    (h.2.2.1 α h0 h1).comp_stopPath ht, fun α h0 h1 ↦ (h.2.2.2 α h0 h1).comp_stopPath ht⟩

theorem HasDupireDerivsPos.mono_time (ht : t ∈ Icc 0 T) (h : HasDupireDerivsPos T K L F D)
    (hstop : ∀ α, α.binaryZeroCount ≤ K → α.binaryOneCount ≤ L →
      ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → D α s x = D α s (stopPath t x)) :
    HasDupireDerivsPos t K L F D :=
  let c := dupire_mono_time_core ht h.2.1 h.2.2.1 hstop
  ⟨h.1, c.1, c.2, fun α h0 h1 ↦ (h.2.2.2 α h0 h1).mono ht fun s hs x hx ↦
    congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight)
      (hstop (true :: α) (by simpa using h0) (by simpa using h1) s hs x hx)⟩

theorem HasDupireDerivsPos.shiftConcatFunctional (hs : s ∈ Icc 0 T) {η : ℝ → ℝ}
    (hη : IsCadlagIcc T η) (h : HasDupireDerivsPos T K L F D) :
    HasDupireDerivsPos (T - s) K L (ProbabilityTheory.shiftConcatFunctional s η F)
      (fun α ↦ ProbabilityTheory.shiftConcatFunctional s η (D α)) :=
  ⟨by dsimp; rw [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).shiftConcatFunctional hs hη,
    fun α h0 h1 ↦ (h.2.2.1 α h0 h1).shiftConcatFunctional hs hη, fun α h0 h1 ↦ by
      simpa only [ProbabilityTheory.shiftConcatFunctional_def] using
        (h.2.2.2 α h0 h1).shiftConcatFunctional hs hη⟩

theorem HasDupireDerivs.shiftConcatFunctional (hs : s ∈ Icc 0 T) {η : ℝ → ℝ}
    (hη : IsCadlagIcc T η) (h : HasDupireDerivs T K L F D) :
    HasDupireDerivsPos (T - s) K L (ProbabilityTheory.shiftConcatFunctional s η F)
      (fun α ↦ ProbabilityTheory.shiftConcatFunctional s η (D α)) :=
  h.hasDupireDerivsPos.shiftConcatFunctional hs hη

theorem HasDupireDerivs.const (T : ℝ) (K L : ℕ) (c : G) :
    HasDupireDerivs T K L (fun _ _ ↦ c) (fun α _ _ ↦ if α = [] then c else 0) :=
  ⟨rfl, fun α _ _ ↦ by by_cases hα : α = [] <;> simp [hα],
    fun α _ _ ↦ by by_cases hα : α = [] <;> simp [hα],
    fun α _ _ ↦ by by_cases hα : α = [] <;> simp [hα, ContinuousLinearMap.smulRight_zero]⟩

theorem HasDupireDerivs.zero (T : ℝ) (K L : ℕ) :
    HasDupireDerivs T K L (0 : ℝ → (ℝ → ℝ) → G) 0 := by
  change HasDupireDerivs T K L (fun _ _ ↦ (0 : G)) (fun _ _ _ ↦ (0 : G))
  simpa using HasDupireDerivs.const T K L (0 : G)

theorem HasDupireDerivs.add (h₁ : HasDupireDerivs T K L F₁ D₁)
    (h₂ : HasDupireDerivs T K L F₂ D₂) : HasDupireDerivs T K L (F₁ + F₂) (D₁ + D₂) :=
  ⟨by simp [h₁.1, h₂.1], fun α h0 h1 ↦ (h₁.2.1 α h0 h1).add (h₂.2.1 α h0 h1), fun α h0 h1 ↦
    (h₁.2.2.1 α h0 h1).add (h₂.2.2.1 α h0 h1), fun α h0 h1 ↦ smulRight_add_fn (D₁ (true :: α))
      (D₂ (true :: α)) ▸ (h₁.2.2.2 α h0 h1).add (h₂.2.2.2 α h0 h1)⟩

theorem HasDupireDerivs.smul (c : ℝ) (h : HasDupireDerivs T K L F D) :
    HasDupireDerivs T K L (c • F) (c • D) :=
  ⟨by simp [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).smul c, fun α h0 h1 ↦ (h.2.2.1 α h0 h1).smul c,
    fun α h0 h1 ↦ smulRight_smul_fn c (D (true :: α)) ▸ (h.2.2.2 α h0 h1).smul c⟩

theorem HasDupireDerivs.neg (h : HasDupireDerivs T K L F D) : HasDupireDerivs T K L (-F) (-D) :=
  ⟨by simp [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).neg, fun α h0 h1 ↦ (h.2.2.1 α h0 h1).neg,
    fun α h0 h1 ↦ smulRight_neg_fn (D (true :: α)) ▸ (h.2.2.2 α h0 h1).neg⟩

theorem HasDupireDerivs.sub (h₁ : HasDupireDerivs T K L F₁ D₁)
    (h₂ : HasDupireDerivs T K L F₂ D₂) : HasDupireDerivs T K L (F₁ - F₂) (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasDupireDerivsPos.zero (T : ℝ) (K L : ℕ) :
    HasDupireDerivsPos T K L (0 : ℝ → (ℝ → ℝ) → G) 0 :=
  (HasDupireDerivs.zero T K L).hasDupireDerivsPos

theorem HasDupireDerivsPos.const (T : ℝ) (K L : ℕ) (c : G) :
    HasDupireDerivsPos T K L (fun _ _ ↦ c) (fun α _ _ ↦ if α = [] then c else 0) :=
  (HasDupireDerivs.const T K L c).hasDupireDerivsPos

theorem HasDupireDerivsPos.add (h₁ : HasDupireDerivsPos T K L F₁ D₁)
    (h₂ : HasDupireDerivsPos T K L F₂ D₂) : HasDupireDerivsPos T K L (F₁ + F₂) (D₁ + D₂) :=
  ⟨by simp [h₁.1, h₂.1], fun α h0 h1 ↦ (h₁.2.1 α h0 h1).add (h₂.2.1 α h0 h1), fun α h0 h1 ↦
    (h₁.2.2.1 α h0 h1).add (h₂.2.2.1 α h0 h1), fun α h0 h1 ↦ smulRight_add_fn (D₁ (true :: α))
      (D₂ (true :: α)) ▸ (h₁.2.2.2 α h0 h1).add (h₂.2.2.2 α h0 h1)⟩

theorem HasDupireDerivsPos.smul (c : ℝ) (h : HasDupireDerivsPos T K L F D) :
    HasDupireDerivsPos T K L (c • F) (c • D) :=
  ⟨by simp [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).smul c, fun α h0 h1 ↦ (h.2.2.1 α h0 h1).smul c,
    fun α h0 h1 ↦ smulRight_smul_fn c (D (true :: α)) ▸ (h.2.2.2 α h0 h1).smul c⟩

theorem HasDupireDerivsPos.neg (h : HasDupireDerivsPos T K L F D) :
    HasDupireDerivsPos T K L (-F) (-D) :=
  ⟨by simp [h.1], fun α h0 h1 ↦ (h.2.1 α h0 h1).neg, fun α h0 h1 ↦ (h.2.2.1 α h0 h1).neg,
    fun α h0 h1 ↦ smulRight_neg_fn (D (true :: α)) ▸ (h.2.2.2 α h0 h1).neg⟩

theorem HasDupireDerivsPos.sub (h₁ : HasDupireDerivsPos T K L F₁ D₁)
    (h₂ : HasDupireDerivsPos T K L F₂ D₂) : HasDupireDerivsPos T K L (F₁ - F₂) (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsDupireCClass.hasDupireDerivs (h : IsDupireCClass T K L F) :
    HasDupireDerivs T K L F (fun α ↦ iterDupireDeriv T α F) := (isDupireCClass_iff ..).mp h

theorem IsDupireCClass.hasDupireDerivsPos (h : IsDupireCClass T K L F) :
    HasDupireDerivsPos T K L F (fun α ↦ iterDupireDeriv T α F) :=
  h.hasDupireDerivs.hasDupireDerivsPos

theorem IsDupireCClass.mono_order (hK : K ≤ K') (hL : L ≤ L') (h : IsDupireCClass T K' L' F) :
    IsDupireCClass T K L F := h.hasDupireDerivs.mono_order hK hL

theorem IsDupireCClass.mono_time (ht : t ∈ Icc 0 T) (h : IsDupireCClass T K L F)
    (hstop : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → F s x = F s (stopPath t x)) :
    IsDupireCClass t K L F := by
  rw [isDupireCClass_iff, show (fun α ↦ iterDupireDeriv t α F) = fun α ↦ iterDupireDeriv T α F
    from funext fun α ↦ iterDupireDeriv_congr_horizon t T α F]
  exact h.hasDupireDerivs.mono_time ht fun α _ _ s hs x hx ↦ match α with
    | [] => hstop s hs x hx
    | b :: β => (iterDupireDeriv_stopPath_of_ne_nil T (List.cons_ne_nil b β) F hs.2 x).symm

theorem IsDupireCClass.shiftConcatFunctional (hs : s ∈ Icc 0 T) {η : ℝ → ℝ}
    (hη : IsCadlagIcc T η) (h : IsDupireCClass T K L F) :
    HasDupireDerivsPos (T - s) K L (ProbabilityTheory.shiftConcatFunctional s η F)
      (fun α ↦ ProbabilityTheory.shiftConcatFunctional s η (iterDupireDeriv T α F)) :=
  h.hasDupireDerivs.shiftConcatFunctional hs hη

theorem IsDupireCClass.const (T : ℝ) (K L : ℕ) (c : G) :
    IsDupireCClass T K L (fun _ _ ↦ c : ℝ → (ℝ → ℝ) → G) := by
  have heq : (fun α ↦ iterDupireDeriv T α (fun _ _ ↦ c : ℝ → (ℝ → ℝ) → G)) =
      fun α _ _ ↦ if α = [] then c else 0 := funext fun α ↦ funext₂ fun _ _ ↦ match α with
    | [] => rfl | b :: β => by simp [iterDupireDeriv_const_of_ne_nil T (List.cons_ne_nil b β) c]
  rw [isDupireCClass_iff, heq]; exact HasDupireDerivs.const T K L c

theorem IsDupireCClass.zero (T : ℝ) (K L : ℕ) : IsDupireCClass T K L (0 : ℝ → (ℝ → ℝ) → G) :=
  IsDupireCClass.const T K L 0

theorem IsDupireCSmooth.isDupireCClass (h : IsDupireCSmooth T F) (K L : ℕ) :
    IsDupireCClass T K L F := h K L

theorem IsDupireCSmooth.mono_time (ht : t ∈ Icc 0 T) (h : IsDupireCSmooth T F)
    (hstop : ∀ s ∈ Icc 0 t, ∀ x, IsCadlagIcc t x → F s x = F s (stopPath t x)) :
    IsDupireCSmooth t F := fun K L ↦ (h K L).mono_time ht hstop

theorem IsDupireCSmooth.const (T : ℝ) (c : G) :
    IsDupireCSmooth T (fun _ _ ↦ c : ℝ → (ℝ → ℝ) → G) := fun K L ↦ IsDupireCClass.const T K L c

theorem IsDupireCSmooth.zero (T : ℝ) : IsDupireCSmooth T (0 : ℝ → (ℝ → ℝ) → G) :=
  IsDupireCSmooth.const T 0
end DupireClassAPI

section PointwiseWitness

private lemma norm_eval_sub_eval_le_stoppedPathDist {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) {x x' : ℝ → E}
    (hx : IsCadlagIcc T x) (hx' : IsCadlagIcc T x') :
    ‖x t - x' t'‖ ≤ stoppedPathDist T t x t' x' := by
  rw [← stopPath_eq_of_le (le_max_left t t') x, ← stopPath_eq_of_le (le_max_right t t') x']
  exact (norm_sub_le_supDistIcc (hx.stopPath t) (hx'.stopPath t')
    ⟨le_max_of_le_left ht.1, max_le ht.2 ht'.2⟩).trans
    (supDistIcc_stopPath_le_stoppedPathDist T t x t' x')

omit [NormedSpace ℝ G] in
private lemma isStoppedContinuous_eval_comp {E : Type*} [NormedAddCommGroup E] {T : ℝ} {g : E → G}
    (hg : Continuous g) : IsStoppedContinuous T (fun t x ↦ g (x t)) := by
  refine ⟨fun t ht x y _ _ heq ↦ congrArg g (heq ⟨ht.1, le_rfl⟩), fun t ht x hx ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x t)) ε hε
  exact ⟨δ, hδ, fun t' ht' x' hx' hd ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact hb (by rw [dist_eq_norm, norm_sub_rev]; exact
      (norm_eval_sub_eval_le_stoppedPathDist ht ht' hx hx').trans_lt hd)⟩

private lemma length_eq_binaryOneCount_of_false_not_mem {α : List Bool} (hf : false ∉ α) :
    α.length = α.binaryOneCount := by
  have := α.binaryZeroCount_add_binaryOneCount
  have := (List.binaryZeroCount_eq_zero_iff α).mpr hf; omega

/-- Explicit formula for the iterated Dupire derivative of `(t, x) ↦ h (x t)`. -/
theorem iterDupireDeriv_eval_pointwise (T : ℝ) (α : List Bool) (h : ℝ → G) (t : ℝ) (x : ℝ → ℝ) :
    iterDupireDeriv T α (fun s y ↦ h (y s)) t x =
      if false ∈ α then 0 else iteratedDeriv α.length h (x t) := by
  induction α generalizing t x with
  | nil => simp
  | cons b α ih =>
    have hih : iterDupireDeriv T α (fun s y ↦ h (y s)) =
        fun s y ↦ if false ∈ α then 0 else iteratedDeriv α.length h (y s) := funext₂ ih
    cases b
    · rw [iterDupireDeriv_false_cons, hih]
      by_cases hf : false ∈ α
      · simp [hf]
      · simp only [hf, ↓reduceIte, List.mem_cons, or_false, horizDeriv_def]
        exact ((hasDerivWithinAt_const t (Ioi t) (iteratedDeriv α.length h (x t))).congr
          (fun _ hu ↦ by rw [stopPath_eq_of_le (le_of_lt hu)])
          (by rw [stopPath_eq_of_le le_rfl])).derivWithin (uniqueDiffWithinAt_Ioi t)
    · rw [iterDupireDeriv_true_cons, hih]
      by_cases hf : false ∈ α
      · simp [hf]
      · simp only [hf, ↓reduceIte, List.mem_cons, Bool.false_eq_true, false_or, List.length_cons]
        rw [unitVertDeriv_eq_deriv]; simp only [vertPerturb_self]
        rw [deriv_comp_const_add, add_zero, ← iteratedDeriv_succ]

theorem hasDupireDerivs_eval_pointwise (T : ℝ) (K L : ℕ) {h : ℝ → G} (hh : ContDiff ℝ L h) :
    HasDupireDerivs T K L (fun t x ↦ h (x t))
      (fun α t x ↦ if false ∈ α then 0 else iteratedDeriv α.length h (x t)) := by
  refine ⟨by simp, fun α _ h1 ↦ ?_, fun α _ _ ↦ ?_, fun α _ h1 ↦ ?_⟩ <;>
    by_cases hf : false ∈ α <;> try (simp [hf]; done)
  · simpa only [hf, ↓reduceIte] using isStoppedContinuous_eval_comp
      (hh.continuous_iteratedDeriv α.length
        (Nat.cast_le.mpr (length_eq_binaryOneCount_of_false_not_mem hf ▸ h1)))
  · simp only [hf, ↓reduceIte, List.mem_cons, true_or]
    exact ⟨IsNonAnticipative.const T 0, fun t _ x _ ↦
      (hasDerivWithinAt_const t (Ioi t) (iteratedDeriv α.length h (x t))).congr
        (fun _ hu ↦ by dsimp only; rw [stopPath_eq_of_le (le_of_lt hu)])
        (by dsimp only; rw [stopPath_eq_of_le le_rfl])⟩
  · simp only [hf, ↓reduceIte, List.mem_cons, Bool.false_eq_true, false_or, List.length_cons]
    refine ⟨fun t ht x y _ _ heq ↦ by dsimp only; rw [heq ⟨ht.1, le_rfl⟩],
      fun t _ x _ ↦ hasVertDerivAt_smulRight_iff.mpr ?_⟩
    simpa only [vertPerturb_self, ← iteratedDeriv_succ, add_zero] using
      ((hh.differentiable_iteratedDeriv α.length (Nat.cast_lt.mpr
        (length_eq_binaryOneCount_of_false_not_mem hf ▸ h1))) (x t + 0)).hasDerivAt.comp_const_add
        (x t) 0

theorem isDupireCClass_eval_pointwise (T : ℝ) (K L : ℕ) {h : ℝ → G} (hh : ContDiff ℝ L h) :
    IsDupireCClass T K L (fun t x ↦ h (x t)) := by
  rw [isDupireCClass_iff, show (fun α ↦ iterDupireDeriv T α (fun t x ↦ h (x t))) =
      fun α t x ↦ if false ∈ α then 0 else iteratedDeriv α.length h (x t)
    from funext fun α ↦ funext₂ (iterDupireDeriv_eval_pointwise T α h)]
  exact hasDupireDerivs_eval_pointwise T K L hh

theorem isDupireCSmooth_eval_pointwise (T : ℝ) {h : ℝ → G} (hh : ContDiff ℝ ∞ h) :
    IsDupireCSmooth T (fun t x ↦ h (x t)) :=
  fun K L ↦ isDupireCClass_eval_pointwise T K L (contDiff_infty.mp hh L)

end PointwiseWitness

section TimeIntegralWitness

/-- Time-integral functional `(t, x) ↦ ∫ s in 0..t, φ s (stopPath s x)`. -/
def timeIntegralFunctional {E : Type*} (φ : ℝ → (ℝ → E) → G) (t : ℝ) (x : ℝ → E) : G :=
  ∫ s in (0 : ℝ)..t, φ s (stopPath s x)

theorem timeIntegralFunctional_def {E : Type*} (φ : ℝ → (ℝ → E) → G) :
    timeIntegralFunctional φ = fun t x ↦ ∫ s in (0 : ℝ)..t, φ s (stopPath s x) := by rfl

@[simp, grind =]
theorem timeIntegralFunctional_apply {E : Type*} (φ : ℝ → (ℝ → E) → G) (t : ℝ) (x : ℝ → E) :
    timeIntegralFunctional φ t x = ∫ s in (0 : ℝ)..t, φ s (stopPath s x) := by rfl

theorem hasVertDerivOn_timeIntegralFunctional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ) (φ : ℝ → (ℝ → E) → G) :
    HasVertDerivOn T (timeIntegralFunctional φ) (0 : ℝ → (ℝ → E) → E →L[ℝ] G) := by
  refine ⟨IsNonAnticipative.const T 0, fun t ht x _ ↦ ?_⟩
  have heq : (fun e : E ↦ timeIntegralFunctional φ t (vertPerturb t e x)) =
      fun _ ↦ timeIntegralFunctional φ t x := funext fun e ↦ by
    simp only [timeIntegralFunctional_apply]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {a : ℝ | ¬a ≠ t} = 0)] with s hs_ne hs_mem
    have hlt : s < t := lt_of_le_of_ne (uIoc_of_le ht.1 ▸ hs_mem).2 hs_ne
    rw [stopPath_vertPerturb_of_le hlt.le e x, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
  rw [hasVertDerivAt_iff, heq]; exact hasFDerivAt_const _ 0

theorem hasHorizDerivOn_timeIntegralFunctional {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace G] {T : ℝ} {φ : ℝ → (ℝ → E) → G} (hφ : IsStoppedContinuous T φ) :
    HasHorizDerivOn T (timeIntegralFunctional φ) φ := by
  refine ⟨hφ.isNonAnticipative, fun t ht x hx ↦ ?_⟩
  have hg_cad := hφ.isCadlagIcc_eval (hx.stopPath t)
  simpa only [timeIntegralFunctional_apply, stopPath_stopPath, min_self,
    ← hφ.isNonAnticipative.eq_stopPath ⟨ht.1, ht.2.le⟩ hx] using
    (intervalIntegral.integral_hasDerivWithinAt_right
      (hg_cad.intervalIntegrable le_rfl ht.1 ht.2.le)
      (hg_cad.stronglyMeasurableAtFilter_nhdsGT ht) (hg_cad.continuousWithinAt_Ioi ht)).mono
      (Ioi_subset_Ici_self (a := t))

omit [NormedSpace ℝ G] in
private lemma cadlag_uniform_tube {M : Type*} [MetricSpace M] {T : ℝ}
    {g : Icc (0 : ℝ) T → M} (hg : IsCadlag g) {Φ : M → G} (hΦ : Continuous Φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : Icc (0 : ℝ) T, ∀ q : M, dist (g s) q < δ → ‖Φ (g s) - Φ q‖ < ε := by
  classical
  have hpt (p : M) :=
    Metric.continuousAt_iff.mp (hΦ.continuousAt (x := p)) (ε / 2) (by positivity)
  have htri {p₁ p₂ q : M} {d : ℝ} (hb : ∀ ⦃y⦄, dist y p₂ < d → dist (Φ y) (Φ p₂) < ε / 2)
      (h1 : dist p₁ p₂ < d / 2) (h2 : dist p₁ q < d / 2) : ‖Φ p₁ - Φ q‖ < ε :=
    (dist_eq_norm (Φ p₁) (Φ q) ▸ dist_triangle_right (Φ p₁) (Φ q) (Φ p₂)).trans_lt <| by
      linarith [hb (by linarith [dist_nonneg (x := p₁) (y := p₂)] : dist p₁ p₂ < d),
        hb (by linarith [dist_triangle_left q p₂ p₁] : dist q p₂ < d)]
  have hcov (s : Icc (0 : ℝ) T) : ∃ r > 0, ∃ δ > 0,
      ∀ u ∈ Metric.ball s r, ∀ q : M, dist (g u) q < δ → ‖Φ (g u) - Φ q‖ < ε := by
    obtain ⟨δp, hδp, hΦp⟩ := hpt (g s); obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT s
    obtain ⟨δm, hδm, hΦm⟩ := hpt l
    obtain ⟨rp, hrp, hgp⟩ :=
      Metric.continuousWithinAt_iff.mp (hg.isRightContinuous s) (δp / 2) (by positivity)
    obtain ⟨rm, hrm, hgm⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (δm / 2) (by positivity)
    refine ⟨min rp rm, lt_min hrp hrm, min (δp / 2) (δm / 2), by positivity, fun u hu q hq ↦ ?_⟩
    rcases lt_trichotomy u s with hus | rfl | hsu
    · exact htri hΦm (hgm hus ((mem_ball.mp hu).trans_le (min_le_right _ _)))
        (hq.trans_le (min_le_right _ _))
    · rw [← dist_eq_norm, dist_comm]; exact (hΦp (dist_comm (g u) q ▸
        (hq.trans_le (min_le_left _ _)).trans (half_lt_self hδp))).trans (half_lt_self hε)
    · exact htri hΦp (hgp hsu ((mem_ball.mp hu).trans_le (min_le_left _ _)))
        (hq.trans_le (min_le_left _ _))
  choose r hr δs hδs hspec using hcov
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ Metric.ball s (r s))
    (fun _ ↦ Metric.isOpen_ball) fun u _ ↦ mem_iUnion.mpr ⟨u, mem_ball_self (hr u)⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨1, one_pos, fun s ↦ False.elim (by simpa using hF (mem_univ s))⟩
  · refine ⟨(F.image δs).min' (hFne.image δs), (Finset.lt_min'_iff _ _).mpr fun y hy ↦
      let ⟨s, _, hs⟩ := Finset.mem_image.mp hy; hs ▸ hδs s, fun u q hq ↦ ?_⟩
    obtain ⟨s, hsF, huW⟩ := mem_iUnion₂.mp (hF (mem_univ u))
    exact hspec s u huW q (hq.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem δs hsF)))

private lemma supDistIcc_stopPath_le_mono {E : Type*} [NormedAddCommGroup E] {T s₁ s₂ t₁ t₂ : ℝ}
    (hT : 0 ≤ T) (hs₂ : 0 ≤ s₂) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hc : s₁ = s₂ ∨ (s₁ = t₁ ∧ t₁ ≤ s₂))
    {x₁ x₂ : ℝ → E} (hx₁ : IsCadlagIcc T x₁) (hx₂ : IsCadlagIcc T x₂) :
    supDistIcc T (stopPath s₁ x₁) (stopPath s₂ x₂) ≤
      supDistIcc T (stopPath t₁ x₁) (stopPath t₂ x₂) := by
  refine (supDistIcc_le_iff hT (hx₁.stopPath s₁) (hx₂.stopPath s₂)).mpr fun u hu ↦ ?_
  have hsp : stopPath s₁ x₁ u = stopPath t₁ x₁ (min u s₂) := by
    rcases hc with rfl | ⟨rfl, hle⟩
    · rw [stopPath_apply, stopPath_apply, min_eq_left ((min_le_right u s₁).trans h₁)]
    · rw [stopPath_apply, stopPath_apply, min_assoc, min_eq_right hle]
  have hsp2 : stopPath s₂ x₂ u = stopPath t₂ x₂ (min u s₂) := by
    rw [stopPath_apply, stopPath_apply, min_eq_left ((min_le_right u s₂).trans h₂)]
  rw [hsp, hsp2]
  exact norm_sub_le_supDistIcc (hx₁.stopPath t₁) (hx₂.stopPath t₂)
    ⟨le_min hu.1 hs₂, (min_le_left u s₂).trans hu.2⟩

theorem isStoppedContinuous_timeIntegralFunctional {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {φ : ℝ → (ℝ → E) → G} (hφ : IsStoppedContinuous T φ) :
    IsStoppedContinuous T (timeIntegralFunctional φ) := by
  refine ⟨fun t ht x y hx hy heq ↦ intervalIntegral.integral_congr fun s hs ↦
    hφ.isNonAnticipative s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
      (stopPath s x) (stopPath s y) (hx.stopPath s) (hy.stopPath s) fun u hu ↦ by
        rw [stopPath_apply, stopPath_apply, min_eq_left hu.2]
        exact heq ⟨hu.1, hu.2.trans (uIcc_of_le ht.1 ▸ hs).2⟩, fun t ht x hx ε hε ↦ ?_⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨δ₁, hδ₁, htube⟩ := cadlag_uniform_tube hx.stoppedPath hφ.continuous_toStoppedPath
    (ε := min (ε / (2 * (T + 1))) 1) (by positivity)
  obtain ⟨Mx0, hMx_bd⟩ := (hφ.isCadlagIcc_eval hx).bddAbove_norm_Icc; let Mx := max Mx0 0
  refine ⟨min δ₁ (ε / (2 * (Mx + 1))), lt_min hδ₁ (by positivity), fun t' ht' x' hx' hdist ↦ ?_⟩
  let m := min t t'; have hm : m ∈ Icc 0 T := ⟨le_min ht.1 ht'.1, min_le_of_left_le ht.2⟩
  let f s := φ s (stopPath s x); let g s := φ s (stopPath s x')
  have hf_cad := hφ.isCadlagIcc_eval hx; have hg_cad := hφ.isCadlagIcc_eval hx'
  have hmain : ‖∫ s in (0 : ℝ)..m, (f s - g s)‖ ≤ ε / 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (T + 1)))
        fun s hs ↦ ?_).trans (by
      rw [sub_zero, abs_of_nonneg hm.1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hε, hT, hm.2])
    rw [uIoc_of_le hm.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hm.2⟩
    have hd := htube ⟨s, hsT⟩ (StoppedPath.mk ⟨s, hsT⟩ x' hx') (by
      rw [StoppedPath.dist_mk, stoppedPathDist_same_time]
      exact (supDistIcc_stopPath_le_mono hT hsT.1 (hs.2.trans (min_le_left t t'))
        (hs.2.trans (min_le_right t t')) (Or.inl rfl) hx hx').trans_lt
        ((supDistIcc_stopPath_le_stoppedPathDist _ _ _ _ _).trans_lt
          (hdist.trans_le (min_le_left _ _))))
    simpa only [IsNonAnticipative.toStoppedPath_mk, hφ.isNonAnticipative.eq_stopPath hsT hx,
      hφ.isNonAnticipative.eq_stopPath hsT hx'] using hd.le.trans (min_le_left _ _)
  have hmul : (Mx + 1) * |t - t'| < ε / 2 :=
    (mul_lt_mul_of_pos_left (((abs_sub_le_stoppedPathDist T t x t' x').trans_lt hdist).trans_le
      (min_le_right _ _)) (by positivity : 0 < Mx + 1)).trans_eq
      (by field_simp [(by positivity : (Mx + 1) ≠ 0)])
  have hf_int := hf_cad.intervalIntegrable le_rfl hm.1 hm.2
  have hg_int := hg_cad.intervalIntegrable le_rfl hm.1 hm.2
  simp only [timeIntegralFunctional_apply]; change ‖(∫ s in (0 : ℝ)..t, f s) - _‖ < ε
  rcases le_or_gt t' t with ht't | htt'
  · have hm_eq : m = t' := min_eq_right ht't
    have htail : ‖∫ s in t'..t, f s‖ < ε / 2 := ((intervalIntegral.norm_integral_le_of_norm_le_const
      fun s hs ↦ ((hMx_bd ⟨⟨s, ht'.1.trans (uIoc_of_le ht't ▸ hs).1.le,
        (uIoc_of_le ht't ▸ hs).2.trans ht.2⟩, rfl⟩).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_right zero_le_one)).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]) (by positivity))).trans_lt hmul
    rw [← intervalIntegral.integral_add_adjacent_intervals (hm_eq ▸ hf_int)
      (hf_cad.intervalIntegrable ht'.1 ht't ht.2), add_sub_right_comm,
      ← intervalIntegral.integral_sub (hm_eq ▸ hf_int) (hm_eq ▸ hg_int)]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt (hm_eq ▸ hmain) htail).trans_eq (add_halves ε))
  · have hm_eq : m = t := min_eq_left htt'.le
    have htail : ‖∫ s in t..t', g s‖ < ε / 2 := ((intervalIntegral.norm_integral_le_of_norm_le_const
      fun s hs ↦ by
        rw [uIoc_of_le htt'.le] at hs
        have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2.trans ht'.2⟩
        have hsd : dist (StoppedPath.mk ⟨t, ht⟩ x hx)
            (StoppedPath.mk ⟨s, hsT⟩ x' hx') < δ₁ := by
          rw [StoppedPath.dist_mk, stoppedPathDist_def]
          refine ((add_le_add (supDistIcc_stopPath_le_mono hT hsT.1 le_rfl hs.2
            (Or.inr ⟨rfl, hs.1.le⟩) hx hx') ?_).trans_lt
            (stoppedPathDist_def T t x t' x' ▸ hdist)).trans_le (min_le_left _ _)
          rw [abs_of_neg (sub_neg.mpr hs.1), abs_of_neg (sub_neg.mpr htt')]; linarith [hs.2]
        have hd :=
          (htube ⟨t, ht⟩ (StoppedPath.mk ⟨s, hsT⟩ x' hx') hsd).trans_le (min_le_right _ _)
        simp only [IsNonAnticipative.toStoppedPath_mk, hφ.isNonAnticipative.eq_stopPath ht hx,
          hφ.isNonAnticipative.eq_stopPath hsT hx'] at hd
        exact (norm_le_insert' (g s) (f t)).trans (add_le_add ((hMx_bd ⟨⟨t, ht⟩, rfl⟩).trans
          (le_max_left _ _)) (norm_sub_rev (f t) (g s) ▸ hd.le))).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]) (by positivity))).trans_lt hmul
    rw [← intervalIntegral.integral_add_adjacent_intervals (hm_eq ▸ hg_int)
      (hg_cad.intervalIntegrable ht.1 htt'.le ht'.2), sub_add_eq_sub_sub,
      ← intervalIntegral.integral_sub (hm_eq ▸ hf_int) (hm_eq ▸ hg_int)]
    exact (norm_sub_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt (hm_eq ▸ hmain) htail).trans_eq (add_halves ε))

end TimeIntegralWitness

end IteratedDupireDerivatives

end ProbabilityTheory
