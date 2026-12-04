module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.LpMollification

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak-Star and Weak $L^p$ Compactness for Continuity and Transport Equations

Provides the Banach–Alaoglu and Riesz representation compactness tools needed for the
continuity/transport existence, renormalization, and time-modification arguments:

1. **Spatial $L^q(\mathbb{R}^d)$ weak-star limit from test-function pairing convergence**
   (`exists_memLp_of_forall_tendsto_integral_contDiff`): for $1 < q \le \infty$, a norm-bounded
   sequence in $L^q(\mathbb{R}^d)$ whose pairings with $C_c^\infty(\mathbb{R}^d)$ converge admits
   a strongly measurable limit $w \in L^q(\mathbb{R}^d)$ satisfying the same $L^q$ bound and
   realizing all test-function pairing limits.
2. **Spacetime $L^\infty((0, T) \times \mathbb{R}^d) \cap L^\infty_t L^2_x$ weak-star sequential
   compactness** (`exists_subseq_spacetime_weak_limit`): a sequence of measurable spacetime
   functions uniformly bounded in $L^\infty((0, T); L^\infty(\mathbb{R}^d) \cap L^2(\mathbb{R}^d))$
   admits a strictly increasing subsequence converging weakly in $L^2((0, T) \times \mathbb{R}^d)$
   and weak-star against all $L^1((0, T) \times \mathbb{R}^d)$ test functions to a measurable
   spacetime function preserving both essential spatial bounds for a.e. $t \in (0, T)$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.exists_memLp_of_forall_tendsto_integral_contDiff`:
  Riesz / Banach–Alaoglu representation of weak-star limits on $C_c^\infty(\mathbb{R}^d)$ for
  $1 < q \le \infty$.
- `MeasureTheory.ContinuityTransportProof.exists_subseq_spacetime_weak_limit`:
  sequential weak-star compactness in $L^\infty_t (L^\infty_x \cap L^2_x)$ against all
  $L^1((0, T) \times \mathbb{R}^d)$ test functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

section Helpers

private lemma eLpNorm_top_le_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f μ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f ⊤ μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound hC

private lemma memLp_two_of_memLp_one_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {C : ℝ} (hf1 : MemLp f 1 μ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp f 2 μ := by
  have hf_meas : AEStronglyMeasurable f μ := hf1.aestronglyMeasurable
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top hf_meas]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hle : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hC.mono fun x hx ↦ ?_)
    have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    calc ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ * ‖f x‖ₑ := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
      _ ≤ ENNReal.ofReal C * ‖f x‖ₑ := by gcongr
  have hfin1 : ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hf_meas]
    exact hf1.eLpNorm_lt_top
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin1)).ne

/-- Extension by zero from `Lp ℝ 1 (μ.restrict s)` to `Lp ℝ 1 μ` as a linear isometry. -/
private def extendByZeroToAmbient {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    Lp ℝ 1 (μ.restrict s) →ₗᵢ[ℝ] Lp ℝ 1 μ where
  toLinearMap :=
    { toFun := fun f ↦
        ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp
          (s.indicator (f : α → ℝ))
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq hs).mp
          (Lp.coeFn_add f g)).trans (.of_eq (indicator_add' s _ _)))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq hs).mp
          (Lp.coeFn_smul c f)).trans (.of_eq (indicator_const_smul s c _))) }
  norm_map' := fun f ↦ by
    change ‖((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp
      (s.indicator (f : α → ℝ))‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, ← Lp.norm_def]

private lemma coeFn_extendByZeroToAmbient {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (f : Lp ℝ 1 (μ.restrict s)) :
    (extendByZeroToAmbient μ hs f : α → ℝ) =ᵐ[μ] s.indicator (f : α → ℝ) :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f))

end Helpers

section SpatialWeakStarLimit

/-- Density of `C_c^∞(ℝ^d)` in `Lp ℝ q' volume` for `1 ≤ q' < ∞`. -/
private lemma exists_contDiff_hasCompactSupport_eLpNorm_sub_le {d : ℕ} {q' : ℝ≥0∞}
    [Fact (1 ≤ q')] (hq'_top : q' ≠ ⊤)
    (f : Lp ℝ q' (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm ((f : EuclideanSpace ℝ (Fin d) → ℝ) - ψ) q' volume ≤ ENNReal.ofReal ε := by
  have hε2_pos : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg_supp, hfg, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hq'_top (ENNReal.ofReal_pos.2 hε2_pos).ne'
  obtain ⟨n, hn⟩ := ((tendsto_mollifySpace_eLpNorm_sub hq'_top hg_mem).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε2_pos))).exists
  set ψ := mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (mollifierScale n) (mollifierScale_pos n) g with hψ_def
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    mollifySpace_contDiff (mollifierScale n) (mollifierScale_pos n) hg_cont.locallyIntegrable
  have hψ_supp : HasCompactSupport ψ := by
    rw [hψ_def, MeasureTheory.mollifySpace_eq_convolution]
    exact ((mollifierBump (E := EuclideanSpace ℝ (Fin d))
      (mollifierScale n) (mollifierScale_pos n)).hasCompactSupport_normed
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hg_supp
  refine ⟨ψ, hψ_smooth, hψ_supp, ?_⟩
  have hsplit : (f : EuclideanSpace ℝ (Fin d) → ℝ) - ψ =
      ((f : EuclideanSpace ℝ (Fin d) → ℝ) - g) + (g - ψ) := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hsymm : eLpNorm (g - ψ) q' volume = eLpNorm (ψ - g) q' volume := by
    rw [← eLpNorm_neg]
    congr 1; ext x; simp only [Pi.neg_apply, Pi.sub_apply]; ring
  calc eLpNorm ((f : EuclideanSpace ℝ (Fin d) → ℝ) - ψ) q' volume
      = eLpNorm (((f : EuclideanSpace ℝ (Fin d) → ℝ) - g) + (g - ψ)) q' volume := by rw [hsplit]
    _ ≤ eLpNorm ((f : EuclideanSpace ℝ (Fin d) → ℝ) - g) q' volume +
        eLpNorm (g - ψ) q' volume := eLpNorm_add_le Fact.out
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [hsymm]; exact add_le_add hfg hn.le
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2_pos.le hε2_pos.le, add_halves]

/-- Represents a continuous linear functional `Λ : StrongDual ℝ (Lp ℝ 1 volume)` on `ℝ^d` by a
strongly measurable `L^∞` function `w` with `eLpNorm w ⊤ volume ≤ ENNReal.ofReal M`, by gluing
finite-measure Riesz representations (`MeasureTheory.Lp.dualOneEquiv`) over unit radial shells
`shell m = {x | m ≤ ‖x‖ < m + 1}`. -/
private lemma exists_memLp_top_of_strongDual_L1 {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {q' : ℝ≥0∞} [Fact (1 ≤ q')] (hq'_one : q' = 1)
    (Λ : StrongDual ℝ (Lp ℝ q' (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (hΛ_norm : ‖Λ‖ ≤ M) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      StronglyMeasurable w ∧ MemLp w ⊤ volume ∧
      eLpNorm w ⊤ volume ≤ ENNReal.ofReal M ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
        (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ),
        Λ ((hψ_cont.memLp_of_hasCompactSupport hψ_supp).toLp ψ) = ∫ x, w x * ψ x := by
  subst hq'_one
  let shell : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ {x | (m : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (m + 1 : ℝ)}
  have hshell_meas : ∀ m, MeasurableSet (shell m) := fun m ↦
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hshell_mem_iff : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ shell m ↔ ⌊‖x‖⌋₊ = m := fun m x ↦ by
    simpa [shell] using (Nat.floor_eq_iff (norm_nonneg x)).symm
  have hshell_fin : ∀ m, IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m)) := fun m ↦ by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hsub : shell m ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ) := by
      intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.le
    exact (measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top
  let ι : ∀ m, Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m)) →ₗᵢ[ℝ]
      Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun m ↦ extendByZeroToAmbient volume (hshell_meas m)
  let Λm : ∀ m, StrongDual ℝ
      (Lp ℝ 1 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m))) :=
    fun m ↦ Λ.comp (ι m).toContinuousLinearMap
  have hΛm_norm : ∀ m, ‖Λm m‖ ≤ M := fun m ↦ by
    calc ‖Λm m‖ ≤ ‖Λ‖ * ‖(ι m).toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Λ‖ * 1 := by gcongr; exact (ι m).norm_toContinuousLinearMap_le
      _ ≤ M := by linarith
  let Wm : ∀ m, Lp ℝ ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m)) :=
    fun m ↦
      have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m)) :=
        hshell_fin m
      (MeasureTheory.Lp.dualOneEquiv ℝ
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m))).symm (Λm m)
  let wm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun m ↦ (Lp.aestronglyMeasurable (Wm m)).mk (Wm m)
  have hwm_sm : ∀ m, StronglyMeasurable (wm m) :=
    fun m ↦ (Lp.aestronglyMeasurable (Wm m)).stronglyMeasurable_mk
  have hwm_ae : ∀ m, wm m =ᵐ[volume.restrict (shell m)] (Wm m : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun m ↦ (Lp.aestronglyMeasurable (Wm m)).ae_eq_mk.symm
  have hwm_bdd : ∀ m, ∀ᵐ x ∂volume.restrict (shell m), ‖wm m x‖ ≤ M := by
    intro m
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m)) :=
      hshell_fin m
    have hWm_norm : ‖Wm m‖ ≤ M := by
      have heq : ‖Wm m‖ = ‖Λm m‖ :=
        (MeasureTheory.Lp.dualOneEquiv ℝ
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m))).symm.norm_map (Λm m)
      rw [heq]; exact hΛm_norm m
    have hWm_eLp : eLpNorm (Wm m : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (shell m)) ≤ ENNReal.ofReal M := by
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hWm_norm
    filter_upwards [hwm_ae m, ae_le_eLpNormEssSup (f := (Wm m : EuclideanSpace ℝ (Fin d) → ℝ))
      (μ := volume.restrict (shell m))] with x hx hle
    rw [hx]
    have hle' : ‖(Wm m : EuclideanSpace ℝ (Fin d) → ℝ) x‖ₑ ≤ ENNReal.ofReal M := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (Wm m))] at hle
      exact hle.trans hWm_eLp
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at hle'
  -- Glue the shell representatives via `m = ⌊‖x‖⌋₊`.
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ wm ⌊‖x‖⌋₊ x
  have hw_meas : Measurable w := by
    intro s hs
    have hpre : w ⁻¹' s = ⋃ m : ℕ, shell m ∩ wm m ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, hshell_mem_iff]
      exact ⟨fun hx ↦ ⟨⌊‖x‖⌋₊, rfl, hx⟩, fun ⟨m, hm, hx⟩ ↦ by simpa [w, hm] using hx⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦ (hshell_meas m).inter ((hwm_sm m).measurable hs)
  have hw_sm : StronglyMeasurable w := hw_meas.stronglyMeasurable
  have hw_ae_bdd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ M := by
    rw [ae_iff]
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ¬‖w x‖ ≤ M} ⊆
        ⋃ m : ℕ, shell m ∩ {x | ¬‖wm m x‖ ≤ M} := by
      intro x hx
      refine Set.mem_iUnion.2 ⟨⌊‖x‖⌋₊, (hshell_mem_iff _ _).2 rfl, ?_⟩
      simpa [w] using hx
    refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
    have hnull := hwm_bdd m
    rw [ae_restrict_iff' (hshell_meas m), ae_iff] at hnull
    have heq : shell m ∩ {x | ¬‖wm m x‖ ≤ M} = {x | ¬(x ∈ shell m → ‖wm m x‖ ≤ M)} := by
      ext x; simp
    rw [heq]; exact hnull
  have hw_eLp : eLpNorm w ⊤ volume ≤ ENNReal.ofReal M :=
    eLpNorm_top_le_of_ae_bound hw_sm.aestronglyMeasurable hw_ae_bdd
  have hw_mem : MemLp w ⊤ volume := memLp_iff.2 (hw_eLp.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨w, hw_sm, hw_mem, hw_eLp, ?_⟩
  intro ψ hψ_cont hψ_supp
  obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
  have hsupp_sub : ∀ x, ψ x ≠ 0 → ⌊‖x‖⌋₊ < N := by
    intro x hx
    have hxball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      hR (subset_tsupport ψ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hxball
    exact (Nat.floor_lt (norm_nonneg x)).2 (hxball.trans_lt ((le_max_left R 0).trans_lt hN))
  have hψ_mem : MemLp ψ 1 volume := hψ_cont.memLp_of_hasCompactSupport hψ_supp
  have hψ_mem_m : ∀ m, MemLp ψ 1 (volume.restrict (shell m)) := fun m ↦ hψ_mem.restrict (shell m)
  have hsum_Lp : hψ_mem.toLp ψ = ∑ m ∈ Finset.range N, ι m ((hψ_mem_m m).toLp ψ) := by
    refine Lp.ext ?_
    have hsum_ae :
        (↑(∑ m ∈ Finset.range N, ι m ((hψ_mem_m m).toLp ψ)) :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          fun x ↦ ∑ m ∈ Finset.range N, (shell m).indicator ψ x := by
      have h1 : ∀ s : Finset ℕ,
          (↑(∑ m ∈ s, ι m ((hψ_mem_m m).toLp ψ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
            fun x ↦ ∑ m ∈ s, (ι m ((hψ_mem_m m).toLp ψ) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          rw [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
          exact hx.trans (Pi.zero_apply x)
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          refine (Lp.coeFn_add _ _).trans ?_
          filter_upwards [ih] with x hx
          simp only [Pi.add_apply, hx, Finset.sum_cons]
      have h2 : ∀ m ∈ Finset.range N,
          (ι m ((hψ_mem_m m).toLp ψ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
            (shell m).indicator ψ := fun m _ ↦
        (coeFn_extendByZeroToAmbient volume (hshell_meas m) ((hψ_mem_m m).toLp ψ)).trans
          ((ae_eq_restrict_iff_indicator_ae_eq (hshell_meas m)).1 ((hψ_mem_m m).coeFn_toLp))
      have h3 := (ae_ball_iff (Finset.countable_toSet (Finset.range N))).2 h2
      filter_upwards [h1 (Finset.range N), h3] with x hx1 hx3
      rw [hx1]
      exact Finset.sum_congr rfl fun m hm ↦ hx3 m hm
    filter_upwards [hψ_mem.coeFn_toLp, hsum_ae] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hψx : ψ x = 0
    · rw [hψx, Finset.sum_eq_zero]
      intro m _; by_cases hm : x ∈ shell m <;> simp [hm, hψx]
    · have hltN : ⌊‖x‖⌋₊ ∈ Finset.range N := Finset.mem_range.2 (hsupp_sub x hψx)
      rw [Finset.sum_eq_single ⌊‖x‖⌋₊]
      · simp [(hshell_mem_iff _ _).2 rfl]
      · intro m _ hmne
        have hnot : x ∉ shell m := by rw [hshell_mem_iff]; exact hmne.symm
        simp [hnot]
      · intro hnot; exact absurd hltN hnot
  have hterm : ∀ m, Λ (ι m ((hψ_mem_m m).toLp ψ)) = ∫ x in shell m, wm m x * ψ x := by
    intro m
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shell m)) :=
      hshell_fin m
    change Λm m ((hψ_mem_m m).toLp ψ) = _
    rw [← MeasureTheory.Lp.integral_dualOneEquiv_symm_mul (Λm m) ((hψ_mem_m m).toLp ψ)]
    refine integral_congr_ae ?_
    filter_upwards [hwm_ae m, (hψ_mem_m m).coeFn_toLp] with x hxw hxψ
    rw [hxw, hxψ]
  have hwψ_eq : ∀ x,
      w x * ψ x = ∑ m ∈ Finset.range N, (shell m).indicator (fun y ↦ wm m y * ψ y) x := by
    intro x
    by_cases hψx : ψ x = 0
    · rw [hψx, mul_zero, Finset.sum_eq_zero]
      intro m _; by_cases hm : x ∈ shell m <;> simp [hm, hψx]
    · have hltN : ⌊‖x‖⌋₊ ∈ Finset.range N := Finset.mem_range.2 (hsupp_sub x hψx)
      rw [Finset.sum_eq_single ⌊‖x‖⌋₊]
      · simp [w, (hshell_mem_iff _ _).2 rfl]
      · intro m _ hmne
        have hnot : x ∉ shell m := by rw [hshell_mem_iff]; exact hmne.symm
        simp [hnot]
      · intro hnot; exact absurd hltN hnot
  have hint_m : ∀ m, Integrable ((shell m).indicator (fun y ↦ wm m y * ψ y)) volume := fun m ↦ by
    rw [integrable_indicator_iff (hshell_meas m)]
    have hwm_top : MemLp (wm m) ⊤ (volume.restrict (shell m)) :=
      memLp_iff.2 ((eLpNorm_top_le_of_ae_bound (hwm_sm m).aestronglyMeasurable (hwm_bdd m)).trans_lt
        ENNReal.ofReal_lt_top)
    exact hwm_top.integrable_mul (hψ_mem_m m)
  have hint_sum : ∀ s : Finset ℕ,
      Integrable (fun x ↦ ∑ m ∈ s, (shell m).indicator (fun y ↦ wm m y * ψ y) x) volume ∧
      ∑ m ∈ s, ∫ x, (shell m).indicator (fun y ↦ wm m y * ψ y) x =
        ∫ x, ∑ m ∈ s, (shell m).indicator (fun y ↦ wm m y * ψ y) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      refine ⟨?_, ?_⟩
      · refine ((hint_m a).add ih.1).congr (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.add_apply]; rw [Finset.sum_cons]
      · simp only [Finset.sum_cons, ih.2]
        rw [← integral_add (hint_m a) ih.1]
  rw [hsum_Lp, map_sum]
  calc ∑ m ∈ Finset.range N, Λ (ι m ((hψ_mem_m m).toLp ψ))
      = ∑ m ∈ Finset.range N, ∫ x in shell m, wm m x * ψ x :=
        Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = ∑ m ∈ Finset.range N, ∫ x, (shell m).indicator (fun y ↦ wm m y * ψ y) x :=
        Finset.sum_congr rfl fun m _ ↦ (integral_indicator (hshell_meas m)).symm
    _ = ∫ x, ∑ m ∈ Finset.range N, (shell m).indicator (fun y ↦ wm m y * ψ y) x :=
        (hint_sum (Finset.range N)).2
    _ = ∫ x, w x * ψ x := by congr 1; ext x; exact (hwψ_eq x).symm

/-- **Spatial `L^q(ℝ^d)` weak-star limit from test-function pairing convergence (`1 < q ≤ ∞`).**
If a sequence `v n` of functions on `ℝ^d` is uniformly bounded in `L^q(ℝ^d)` by `M`
(which in particular implies `MemLp (v n) q volume` and a.e. strong measurability)
and the pairings `∫ v n * ψ` converge for every `ψ ∈ C_c^∞(ℝ^d)`, then there exists a strongly
measurable `w ∈ L^q(ℝ^d)` with `eLpNorm w q volume ≤ ENNReal.ofReal M` realizing all test-function
pairing limits. -/
theorem exists_memLp_of_forall_tendsto_integral_contDiff {d : ℕ} {q : ℝ≥0∞} (hq : 1 < q)
    {M : ℝ} (hM : 0 ≤ M)
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_bdd : ∀ n, eLpNorm (v n) q volume ≤ ENNReal.ofReal M)
    (hcauchy : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∃ L : ℝ, Tendsto (fun n ↦ ∫ x, v n x * ψ x) atTop (𝓝 L)) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      StronglyMeasurable w ∧ MemLp w q volume ∧
      eLpNorm w q volume ≤ ENNReal.ofReal M ∧
      ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Tendsto (fun n ↦ ∫ x, v n x * ψ x) atTop (𝓝 (∫ x, w x * ψ x)) := by
  let q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hq_inv_lt : q⁻¹ < 1 := by rw [← inv_one]; exact ENNReal.inv_strictAnti hq
  have hq_conj : q.HolderConjugate q' := by
    rw [ENNReal.holderConjugate_iff]
    simp only [q', inv_inv]
    exact add_tsub_cancel_of_le hq_inv_lt.le
  have hq1 : Fact (1 ≤ q) := ⟨hq.le⟩
  have hq'1 : Fact (1 ≤ q') := ⟨hq_conj.symm.one_le⟩
  have hq'_top : q' ≠ ⊤ := (ENNReal.HolderConjugate.lt_top_iff_one_lt q' q).2 hq |>.ne
  have hv_mem : ∀ n, MemLp (v n) q volume :=
    fun n ↦ memLp_iff.2 ((hv_bdd n).trans_lt ENNReal.ofReal_lt_top)
  let Λseq : ℕ → StrongDual ℝ (Lp ℝ q' (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    fun n ↦ MeasureTheory.Lp.toDual ℝ volume q q' ((hv_mem n).toLp (v n))
  have hΛseq_norm : ∀ n, ‖Λseq n‖ ≤ M := fun n ↦ by
    have heq : ‖Λseq n‖ = ‖(hv_mem n).toLp (v n)‖ :=
      (MeasureTheory.Lp.toDual ℝ volume q q').norm_map ((hv_mem n).toLp (v n))
    rw [heq, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hv_bdd n)).trans_eq (ENNReal.toReal_ofReal hM)
  have hΛseq_eval_test : ∀ (n : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
      (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ),
      Λseq n ((hψ_cont.memLp_of_hasCompactSupport hψ_supp).toLp ψ) = ∫ x, v n x * ψ x := by
    intro n ψ hψ_cont hψ_supp
    rw [MeasureTheory.Lp.toDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [(hv_mem n).coeFn_toLp,
      (hψ_cont.memLp_of_hasCompactSupport hψ_supp).coeFn_toLp] with x hxv hxψ
    rw [hxv, hxψ]
  -- Pointwise convergence of `Λseq n f` for every `f ∈ Lp ℝ q' volume` via density of `C_c^∞`.
  have hΛ_exists : ∀ f : Lp ℝ q' (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∃ L : ℝ, Tendsto (fun n ↦ Λseq n f) atTop (𝓝 L) := by
    intro f
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    have hM1 : 0 < M + 1 := by linarith
    set δ : ℝ := ε / (3 * (M + 1)) with hδ_def
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨ψ, hψ_smooth, hψ_supp, hψ_approx⟩ :=
      exists_contDiff_hasCompactSupport_eLpNorm_sub_le hq'_top f hδ_pos
    have hψ_mem : MemLp ψ q' volume := hψ_smooth.continuous.memLp_of_hasCompactSupport hψ_supp
    set g : Lp ℝ q' (volume : Measure (EuclideanSpace ℝ (Fin d))) := hψ_mem.toLp ψ
    have hfg_norm : ‖f - g‖ ≤ δ := by
      have hae : (↑(f - g) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (f : EuclideanSpace ℝ (Fin d) → ℝ) - ψ := by
        filter_upwards [Lp.coeFn_sub f g, hψ_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
      rw [Lp.norm_def, eLpNorm_congr_ae hae]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_approx).trans_eq
        (ENNReal.toReal_ofReal hδ_pos.le)
    obtain ⟨Lψ, hLψ⟩ := hcauchy ψ hψ_smooth hψ_supp
    have hLψ' : Tendsto (fun n ↦ Λseq n g) atTop (𝓝 Lψ) := by
      simpa only [g, hΛseq_eval_test _ ψ hψ_smooth.continuous hψ_supp] using hLψ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hLψ'.cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : ‖Λseq m (f - g)‖ ≤ M * δ :=
      (ContinuousLinearMap.le_opNorm (Λseq m) (f - g)).trans
        (mul_le_mul (hΛseq_norm m) hfg_norm (norm_nonneg _) hM)
    have h2 : ‖Λseq n (f - g)‖ ≤ M * δ :=
      (ContinuousLinearMap.le_opNorm (Λseq n) (f - g)).trans
        (mul_le_mul (hΛseq_norm n) hfg_norm (norm_nonneg _) hM)
    have hMδ : M * δ < ε / 3 := by
      rw [hδ_def, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have htri : dist (Λseq m f) (Λseq n f) ≤
        ‖Λseq m (f - g)‖ + dist (Λseq m g) (Λseq n g) + ‖Λseq n (f - g)‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      have hdecomp : Λseq m f - Λseq n f =
          Λseq m (f - g) + (Λseq m g - Λseq n g) - Λseq n (f - g) := by
        rw [map_sub, map_sub]; ring
      rw [hdecomp]
      calc ‖Λseq m (f - g) + (Λseq m g - Λseq n g) - Λseq n (f - g)‖
          ≤ ‖Λseq m (f - g) + (Λseq m g - Λseq n g)‖ + ‖Λseq n (f - g)‖ := norm_sub_le _ _
        _ ≤ ‖Λseq m (f - g)‖ + ‖Λseq m g - Λseq n g‖ + ‖Λseq n (f - g)‖ := by
          gcongr; exact norm_add_le _ _
    linarith [hN m hm n hn]
  choose Λfun hΛfun using hΛ_exists
  have hΛ_add : ∀ f g, Λfun (f + g) = Λfun f + Λfun g := fun f g ↦
    tendsto_nhds_unique (hΛfun (f + g)) <| by simpa only [map_add] using (hΛfun f).add (hΛfun g)
  have hΛ_smul : ∀ (c : ℝ) f, Λfun (c • f) = c * Λfun f := fun c f ↦
    tendsto_nhds_unique (hΛfun (c • f)) <| by
      simpa only [map_smul, smul_eq_mul] using (hΛfun f).const_mul c
  have hΛ_bound : ∀ f, ‖Λfun f‖ ≤ M * ‖f‖ := fun f ↦
    le_of_tendsto (hΛfun f).norm <| Eventually.of_forall fun n ↦
      (ContinuousLinearMap.le_opNorm (Λseq n) f).trans
        (mul_le_mul_of_nonneg_right (hΛseq_norm n) (norm_nonneg f))
  let Λ : StrongDual ℝ (Lp ℝ q' (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    LinearMap.mkContinuous
      { toFun := Λfun, map_add' := hΛ_add, map_smul' := fun c f ↦ hΛ_smul c f } M hΛ_bound
  have hΛ_norm : ‖Λ‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM hΛ_bound
  have hΛ_tendsto_test : ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
      (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ),
      Tendsto (fun n ↦ ∫ x, v n x * ψ x) atTop
        (𝓝 (Λ ((hψ_smooth.continuous.memLp_of_hasCompactSupport hψ_supp).toLp ψ))) := by
    intro ψ hψ_smooth hψ_supp
    have happly :
        Λ ((hψ_smooth.continuous.memLp_of_hasCompactSupport hψ_supp).toLp ψ) =
          Λfun ((hψ_smooth.continuous.memLp_of_hasCompactSupport hψ_supp).toLp ψ) := rfl
    rw [happly]
    simpa only [hΛseq_eval_test _ ψ hψ_smooth.continuous hψ_supp] using
      hΛfun ((hψ_smooth.continuous.memLp_of_hasCompactSupport hψ_supp).toLp ψ)
  by_cases hq_top : q = ⊤
  · subst hq_top
    have hq'_one : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q').1 rfl
    obtain ⟨w, hw_sm, hw_mem, hw_eLp, hw_eq⟩ :=
      exists_memLp_top_of_strongDual_L1 hM hq'_one Λ hΛ_norm
    refine ⟨w, hw_sm, hw_mem, hw_eLp, fun ψ hψ_smooth hψ_supp ↦ ?_⟩
    rw [← hw_eq ψ hψ_smooth.continuous hψ_supp]
    exact hΛ_tendsto_test ψ hψ_smooth hψ_supp
  · have hq'_gt : 1 < q' :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt q q').1 (lt_top_iff_ne_top.2 hq_top)
    let W : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (MeasureTheory.Lp.dualEquiv ℝ volume q q' hq'_gt hq'_top).symm Λ
    let w : EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable W).mk W
    have hw_sm : StronglyMeasurable w := (Lp.aestronglyMeasurable W).stronglyMeasurable_mk
    have hw_ae : w =ᵐ[volume] (W : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (Lp.aestronglyMeasurable W).ae_eq_mk.symm
    have hw_mem : MemLp w q volume := (Lp.memLp W).ae_eq hw_ae.symm
    have hW_norm : ‖W‖ ≤ M := by
      have heq : ‖W‖ = ‖Λ‖ :=
        (MeasureTheory.Lp.dualEquiv ℝ volume q q' hq'_gt hq'_top).symm.norm_map Λ
      rw [heq]; exact hΛ_norm
    have hw_eLp : eLpNorm w q volume ≤ ENNReal.ofReal M := by
      rw [eLpNorm_congr_ae hw_ae, ← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hW_norm
    refine ⟨w, hw_sm, hw_mem, hw_eLp, fun ψ hψ_smooth hψ_supp ↦ ?_⟩
    have hψ_mem : MemLp ψ q' volume := hψ_smooth.continuous.memLp_of_hasCompactSupport hψ_supp
    have hpair : Λ (hψ_mem.toLp ψ) = ∫ x, w x * ψ x := by
      rw [← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := q) hq'_gt hq'_top Λ (hψ_mem.toLp ψ)]
      refine integral_congr_ae ?_
      filter_upwards [hw_ae, hψ_mem.coeFn_toLp] with x hxw hxψ
      rw [hxw, hxψ]
    rw [← hpair]
    exact hΛ_tendsto_test ψ hψ_smooth hψ_supp

end SpatialWeakStarLimit

section SpacetimeWeakStarCompactness

/-- If `f` is integrable on `Ioo 0 T` and `|∫_A f| ≤ C * (volume A).toReal` for every measurable
`A ⊆ Ioo 0 T`, then `|f t| ≤ C` for a.e. `t ∈ Ioo 0 T`. -/
private lemma ae_abs_le_of_forall_setIntegral_le {T C : ℝ}
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : IntegrableOn f (Set.Ioo 0 T) volume)
    (hbound : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Ioo 0 T →
      |∫ t in A, f t| ≤ C * (volume A).toReal) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), |f t| ≤ C := by
  have hpos_null : volume (Set.Ioo 0 T ∩ {t | C < f t}) = 0 := by
    set A := Set.Ioo 0 T ∩ {t | C < f t}
    have hAm : MeasurableSet A :=
      measurableSet_Ioo.inter (measurableSet_lt measurable_const hf_meas)
    have hAsub : A ⊆ Set.Ioo 0 T := Set.inter_subset_left
    have hAfin : volume A ≠ ⊤ :=
      ((measure_mono hAsub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    by_contra hne
    have hApos : 0 < volume A := pos_iff_ne_zero.2 hne
    have hint_f : IntegrableOn f A volume := hf_int.mono_set hAsub
    have hint_C : IntegrableOn (fun _ : ℝ ↦ C) A volume := integrableOn_const hAfin
    have hstrict : 0 < ∫ t in A, (f t - C) := by
      have hnn : 0 ≤ᵐ[volume.restrict A] fun t ↦ f t - C := by
        filter_upwards [ae_restrict_mem hAm] with t ht
        have hlt : C < f t := ht.2
        change (0 : ℝ) ≤ f t - C
        linarith
      refine (integral_pos_iff_support_of_nonneg_ae hnn (hint_f.sub hint_C)).2 ?_
      have hsub_supp : A ⊆ Function.support (fun t ↦ f t - C) := by
        intro t ht; simp only [Function.mem_support, ne_eq, sub_eq_zero]
        exact (ne_of_lt ht.2).symm
      exact hApos.trans_le (by rw [← Measure.restrict_apply_self]; exact measure_mono hsub_supp)
    rw [integral_sub hint_f hint_C, setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real] at hstrict
    have hle := (le_abs_self (∫ t in A, f t)).trans (hbound A hAm hAsub)
    linarith
  have hneg_null : volume (Set.Ioo 0 T ∩ {t | f t < -C}) = 0 := by
    set A := Set.Ioo 0 T ∩ {t | f t < -C}
    have hAm : MeasurableSet A :=
      measurableSet_Ioo.inter (measurableSet_lt hf_meas measurable_const)
    have hAsub : A ⊆ Set.Ioo 0 T := Set.inter_subset_left
    have hAfin : volume A ≠ ⊤ :=
      ((measure_mono hAsub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
    by_contra hne
    have hApos : 0 < volume A := pos_iff_ne_zero.2 hne
    have hint_f : IntegrableOn f A volume := hf_int.mono_set hAsub
    have hint_C : IntegrableOn (fun _ : ℝ ↦ C) A volume := integrableOn_const hAfin
    have hstrict : 0 < ∫ t in A, ((-f) t - C) := by
      have hnn : 0 ≤ᵐ[volume.restrict A] fun t ↦ (-f) t - C := by
        filter_upwards [ae_restrict_mem hAm] with t ht
        have hlt : f t < -C := ht.2
        change (0 : ℝ) ≤ -f t - C
        linarith
      refine (integral_pos_iff_support_of_nonneg_ae hnn (hint_f.neg.sub hint_C)).2 ?_
      have hsub_supp : A ⊆ Function.support (fun t ↦ (-f) t - C) := by
        intro t ht; simp only [Function.mem_support, Pi.neg_apply, ne_eq]
        intro heq; have hlt : f t < -C := ht.2; linarith
      exact hApos.trans_le (by rw [← Measure.restrict_apply_self]; exact measure_mono hsub_supp)
    rw [integral_sub hint_f.neg hint_C, setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real] at hstrict
    simp only [Pi.neg_apply, integral_neg] at hstrict
    have hle := (neg_le_abs (∫ t in A, f t)).trans (hbound A hAm hAsub)
    linarith
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  have hsub : {t : ℝ | ¬(t ∈ Set.Ioo 0 T → |f t| ≤ C)} ⊆
      (Set.Ioo 0 T ∩ {t | C < f t}) ∪ (Set.Ioo 0 T ∩ {t | f t < -C}) := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_imp, not_le, lt_abs] at ht
    rcases ht.2 with h1 | h2
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨ht.1, show f t < -C by linarith⟩
  exact measure_mono_null hsub (measure_union_null hpos_null hneg_null)

/-- **Spacetime `L^∞((0, T) × ℝ^d) ∩ L^∞_t L^2_x` weak-star sequential compactness.**
Every sequence of measurable spacetime functions uniformly bounded in
`L^∞((0, T); L^∞(ℝ^d) ∩ L^2(ℝ^d))` has a strictly increasing subsequence converging against all
`L^1((0, T) × ℝ^d)` test functions to a measurable spacetime function satisfying the same spatial
`L^∞` and `L^2` bounds for a.e. `t ∈ (0, T)`. -/
theorem exists_subseq_spacetime_weak_limit {d : ℕ} {T : ℝ} (hT : 0 < T)
    {M₀ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : ∀ k, Measurable (Function.uncurry (u k)))
    (hu_top : ∀ k, ∀ t ∈ Set.Ioo 0 T, eLpNorm (u k t) ⊤ volume ≤ ENNReal.ofReal M₀)
    (hu_two : ∀ k, ∀ t ∈ Set.Ioo 0 T, eLpNorm (u k t) 2 volume ≤ ENNReal.ofReal M₂) :
    ∃ (ns : ℕ → ℕ) (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono ns ∧
      Measurable (Function.uncurry w) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), eLpNorm (w t) ⊤ volume ≤ ENNReal.ofReal M₀) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), eLpNorm (w t) 2 volume ≤ ENNReal.ofReal M₂) ∧
      ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IntegrableOn g (Set.Ioo 0 T ×ˢ Set.univ) volume →
        Tendsto (fun j ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ, u (ns j) q.1 q.2 * g q)
          atTop (𝓝 (∫ q in Set.Ioo 0 T ×ˢ Set.univ, w q.1 q.2 * g q)) := by
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (Set.Ioo 0 T ×ˢ Set.univ)
  have hμ_eq : μ = (volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    volume_prod_restrict_Ioo_univ T
  have hvol_Ioo : (volume : Measure ℝ) (Set.Ioo 0 T) = ENNReal.ofReal T := by
    rw [Real.volume_Ioo, sub_zero]
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- Step 1: Uniform `L^2(μ)` and `L^∞(μ)` bounds on `Function.uncurry (u k)`.
  let R : ℝ := Real.sqrt T * M₂
  have hR_nonneg : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg T) hM₂
  have hu_eLp2 : ∀ k, eLpNorm (Function.uncurry (u k)) 2 μ ≤ ENNReal.ofReal R := by
    intro k
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top (hu_meas k).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ q, ‖Function.uncurry (u k) q‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (R ^ 2) := by
      rw [hμ_eq, lintegral_prod _ ((hu_meas k).eNorm.pow_const (2 : ℝ)).aemeasurable]
      calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖u k t x‖ₑ ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ _ in Set.Ioo 0 T, (ENNReal.ofReal M₂) ^ (2 : ℝ) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            have hslice := hu_two k t ht
            have ht_meas : AEStronglyMeasurable (u k t) volume :=
              ((hu_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top ht_meas] at hslice
            simp only [ENNReal.toReal_ofNat] at hslice
            calc ∫⁻ x, ‖u k t x‖ₑ ^ (2 : ℝ) ∂volume
                = ((∫⁻ x, ‖u k t x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
                  rw [← ENNReal.rpow_mul]; norm_num
              _ ≤ (ENNReal.ofReal M₂) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hslice (by norm_num)
        _ = ENNReal.ofReal T * (ENNReal.ofReal M₂) ^ (2 : ℝ) := by
            rw [setLIntegral_const, hvol_Ioo, mul_comm]
        _ = ENNReal.ofReal (R ^ 2) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hM₂ (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul hT.le]
            congr 1; simp only [R, mul_pow, Real.sq_sqrt hT.le, Real.rpow_two]
    calc (∫⁻ q, ‖Function.uncurry (u k) q‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (R ^ 2)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlint (by norm_num)
      _ = ENNReal.ofReal R := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg R) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 1; rw [← Real.rpow_two, ← Real.rpow_mul hR_nonneg]; norm_num
  have hu_mem2 : ∀ k, MemLp (Function.uncurry (u k)) 2 μ :=
    fun k ↦ memLp_iff.2 ((hu_eLp2 k).trans_lt ENNReal.ofReal_lt_top)
  have hu_ae_top : ∀ k, ∀ᵐ q ∂μ, ‖u k q.1 q.2‖ ≤ M₀ := by
    intro k
    have hmset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | ‖u k q.1 q.2‖ ≤ M₀} :=
      measurableSet_le (hu_meas k).norm measurable_const
    rw [hμ_eq, Measure.ae_prod_iff_ae_ae hmset]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_meas : AEStronglyMeasurable (u k t) volume :=
      ((hu_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup (f := u k t) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top ht_meas] at hx
    have hle := hx.trans (hu_top k t ht)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM₀] at hle
  -- Step 2: Weak sequential compactness in the Hilbert space `Lp ℝ 2 μ`.
  let U : ℕ → Lp ℝ 2 μ := fun k ↦ (hu_mem2 k).toLp (Function.uncurry (u k))
  have hU_ball : ∀ k, U k ∈ Metric.closedBall (0 : Lp ℝ 2 μ) R := fun k ↦ by
    rw [mem_closedBall_zero_iff, Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu_eLp2 k)).trans_eq
      (ENNReal.toReal_ofReal hR_nonneg)
  have hseq_compact :
      IsSeqCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' Metric.closedBall (0 : Lp ℝ 2 μ) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall
        (MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)) 0 R)
  obtain ⟨_, ⟨W, -, hW_eq⟩, ns, hns, hweak⟩ :=
    hseq_compact (fun k ↦ Set.mem_image_of_mem _ (hU_ball k))
  rw [← hW_eq] at hweak
  let w_raw : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := (Lp.aestronglyMeasurable W).mk W
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ w_raw (t, x)
  have hw_meas : Measurable (Function.uncurry w) :=
    (Lp.aestronglyMeasurable W).stronglyMeasurable_mk.measurable
  have hw_ae_W : Function.uncurry w =ᵐ[μ] (W : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.aestronglyMeasurable W).ae_eq_mk.symm
  have hw_mem2 : MemLp (Function.uncurry w) 2 μ := (Lp.memLp W).ae_eq hw_ae_W.symm
  -- Weak convergence against every `g ∈ L^2(μ)`.
  have hweak_L2 : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp g 2 μ →
      Tendsto (fun j ↦ ∫ q, u (ns j) q.1 q.2 * g q ∂μ)
        atTop (𝓝 (∫ q, w q.1 q.2 * g q ∂μ)) := by
    intro g hg
    let G : Lp ℝ 2 μ := hg.toLp g
    have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) G)
    have hlhs : ∀ j, (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) G) (U (ns j)) =
        ∫ q, u (ns j) q.1 q.2 * g q ∂μ := fun j ↦ by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hu_mem2 (ns j)).coeFn_toLp, hg.coeFn_toLp] with q hqu hqg
      rw [hqu, hqg, RCLike.inner_apply, conj_trivial, Function.uncurry_apply_pair]
    have hrhs : (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) G) W =
        ∫ q, w q.1 q.2 * g q ∂μ := by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_ae_W, hg.coeFn_toLp] with q hqw hqg
      rw [← hqw, hqg, RCLike.inner_apply, conj_trivial, Function.uncurry_apply_pair]
    simpa only [hlhs, hrhs] using heval
  -- Step 3: Essential spacetime bound `‖w(t, x)‖ ≤ M₀` a.e. on `μ`, hence spatial `L^∞` bound.
  have hw_eLp_top_μ : eLpNorm (Function.uncurry w) ⊤ μ ≤ ENNReal.ofReal M₀ := by
    refine hw_meas.aestronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun σ hσ ↦ ?_
    have hσ_mem2 : MemLp (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 2 μ := by
      obtain ⟨C, hC⟩ := σ.exists_forall_norm_le
      exact memLp_two_of_memLp_one_of_ae_bound hσ (ae_of_all _ hC)
    have hlim := hweak_L2 (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) hσ_mem2
    have hbound_j : ∀ j, ‖∫ q, u (ns j) q.1 q.2 * σ q ∂μ‖ ≤
        M₀ * (eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ).toReal := fun j ↦ by
      have h1 : ‖∫ q, u (ns j) q.1 q.2 * σ q ∂μ‖ₑ ≤
          ENNReal.ofReal M₀ * eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ := by
        calc ‖∫ q, u (ns j) q.1 q.2 * σ q ∂μ‖ₑ
            ≤ eLpNorm (Function.uncurry (u (ns j))) ⊤ μ *
                eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ :=
              TauCeti.enorm_integral_mul_le
          _ ≤ ENNReal.ofReal M₀ * eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ := by
              gcongr
              exact eLpNorm_top_le_of_ae_bound (hu_meas (ns j)).aestronglyMeasurable
                (hu_ae_top (ns j))
      rw [← toReal_eNorm]
      exact (ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσ.eLpNorm_ne_top) h1).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₀])
    have hbound_w : ‖∫ q, w q.1 q.2 * σ q ∂μ‖ ≤
        M₀ * (eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ).toReal :=
      le_of_tendsto hlim.norm (Eventually.of_forall hbound_j)
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖∫ q, w q.1 q.2 * σ q ∂μ‖
        ≤ ENNReal.ofReal (M₀ * (eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ).toReal) :=
          ENNReal.ofReal_le_ofReal hbound_w
      _ = ENNReal.ofReal M₀ * eLpNorm (σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) 1 μ := by
          rw [ENNReal.ofReal_mul hM₀, ENNReal.ofReal_toReal hσ.eLpNorm_ne_top]
  have hw_ae_top_μ : ∀ᵐ q ∂μ, ‖w q.1 q.2‖ ≤ M₀ := by
    filter_upwards [ae_le_eLpNormEssSup (f := Function.uncurry w) (μ := μ)] with q hq
    rw [← eLpNorm_exponent_top hw_meas.aestronglyMeasurable] at hq
    have hle := hq.trans hw_eLp_top_μ
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM₀] at hle
  have hw_slice_top : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (w t) ⊤ volume ≤ ENNReal.ofReal M₀ := by
    have hmset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | ‖w q.1 q.2‖ ≤ M₀} :=
      measurableSet_le hw_meas.norm measurable_const
    have hae := (Measure.ae_prod_iff_ae_ae hmset).1 (hμ_eq ▸ hw_ae_top_μ)
    filter_upwards [hae] with t ht
    exact eLpNorm_top_le_of_ae_bound
      ((hw_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ht
  -- Step 4: Upgrade weak convergence from `L^2(μ)` to all `g ∈ L^1(μ)` by truncation + DCT.
  have hweak_L1 : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn g (Set.Ioo 0 T ×ˢ Set.univ) volume →
      Tendsto (fun j ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ, u (ns j) q.1 q.2 * g q)
        atTop (𝓝 (∫ q in Set.Ioo 0 T ×ˢ Set.univ, w q.1 q.2 * g q)) := by
    intro g hg
    change Integrable g μ at hg
    let g' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := hg.aestronglyMeasurable.mk g
    have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
    have hg'_ae : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
    have hg'_int : Integrable g' μ := hg.congr hg'_ae
    let trunc : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun K ↦ ({q | ‖g' q‖ ≤ (K : ℝ)}).indicator g'
    have htrunc_sm : ∀ K, StronglyMeasurable (trunc K) := fun K ↦
      hg'_sm.indicator (measurableSet_le hg'_sm.measurable.norm measurable_const)
    have htrunc_bdd : ∀ K q, ‖trunc K q‖ ≤ (K : ℝ) := fun K q ↦ by
      by_cases hq : ‖g' q‖ ≤ (K : ℝ)
      · change ‖({q | ‖g' q‖ ≤ (K : ℝ)}).indicator g' q‖ ≤ (K : ℝ)
        rw [Set.indicator_of_mem hq]; exact hq
      · change ‖({q | ‖g' q‖ ≤ (K : ℝ)}).indicator g' q‖ ≤ (K : ℝ)
        rw [Set.indicator_of_notMem hq, norm_zero]; positivity
    have htrunc_le_g' : ∀ K q, ‖trunc K q‖ ≤ ‖g' q‖ := fun K q ↦ by
      by_cases hq : ‖g' q‖ ≤ (K : ℝ)
      · change ‖({q | ‖g' q‖ ≤ (K : ℝ)}).indicator g' q‖ ≤ ‖g' q‖
        rw [Set.indicator_of_mem hq]
      · change ‖({q | ‖g' q‖ ≤ (K : ℝ)}).indicator g' q‖ ≤ ‖g' q‖
        rw [Set.indicator_of_notMem hq, norm_zero]; exact norm_nonneg _
    have htrunc_mem2 : ∀ K, MemLp (trunc K) 2 μ := fun K ↦ by
      have h1 : MemLp (trunc K) 1 μ := by
        rw [memLp_one_iff_integrable]
        exact hg'_int.mono (htrunc_sm K).aestronglyMeasurable (ae_of_all _ (htrunc_le_g' K))
      exact memLp_two_of_memLp_one_of_ae_bound h1 (ae_of_all _ (htrunc_bdd K))
    have htrunc_tendsto_L1 : Tendsto (fun K ↦ ∫ q, ‖g' q - trunc K q‖ ∂μ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ℝ × EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun q ↦ ‖g' q‖)
        (fun K ↦ (hg'_sm.sub (htrunc_sm K)).norm.aestronglyMeasurable) hg'_int.norm
        (fun K ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
      · by_cases hq : ‖g' q‖ ≤ (K : ℝ)
        · have heq : trunc K q = g' q := Set.indicator_of_mem hq _
          rw [heq, sub_self, norm_zero, norm_zero]; exact norm_nonneg _
        · have heq : trunc K q = 0 := Set.indicator_of_notMem hq _
          rw [heq, sub_zero, norm_norm]
      · obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖g' q‖
        refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop K₀) fun K hK ↦ ?_)
        have hq : ‖g' q‖ ≤ (K : ℝ) := hK₀.trans (Nat.cast_le.2 hK)
        have heq : trunc K q = g' q := Set.indicator_of_mem hq _
        dsimp only
        rw [heq, sub_self, norm_zero]
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    have hM1 : 0 < M₀ + 1 := by linarith
    obtain ⟨K, hK⟩ := (htrunc_tendsto_L1.eventually
      (gt_mem_nhds (div_pos hε (by positivity : 0 < 3 * (M₀ + 1))))).exists
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 (hweak_L2 (trunc K) (htrunc_mem2 K))
      (ε / 3) (by linarith)
    have hM_err : M₀ * ∫ q, ‖g' q - trunc K q‖ ∂μ < ε / 3 := by
      have hlt : M₀ * ∫ q, ‖g' q - trunc K q‖ ∂μ ≤ M₀ * (ε / (3 * (M₀ + 1))) :=
        mul_le_mul_of_nonneg_left hK.le hM₀
      have hstrict : M₀ * (ε / (3 * (M₀ + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith
      exact hlt.trans_lt hstrict
    have hdiff_bound : ∀ (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        AEStronglyMeasurable f μ → (∀ᵐ q ∂μ, ‖f q‖ ≤ M₀) →
        ‖∫ q, f q * g q ∂μ - ∫ q, f q * trunc K q ∂μ‖ ≤
          M₀ * ∫ q, ‖g' q - trunc K q‖ ∂μ := by
      intro f hf_meas hf_bdd
      have hf_top : MemLp f ⊤ μ :=
        memLp_iff.2 ((eLpNorm_top_le_of_ae_bound hf_meas hf_bdd).trans_lt ENNReal.ofReal_lt_top)
      have hfg_int : Integrable (fun q ↦ f q * g' q) μ :=
        hf_top.integrable_mul (memLp_one_iff_integrable.2 hg'_int)
      have hft_int : Integrable (fun q ↦ f q * trunc K q) μ :=
        hf_top.integrable_mul (memLp_one_iff_integrable.2
          (hg'_int.mono (htrunc_sm K).aestronglyMeasurable (ae_of_all _ (htrunc_le_g' K))))
      have hcongr : ∫ q, f q * g q ∂μ = ∫ q, f q * g' q ∂μ :=
        integral_congr_ae (hg'_ae.mono fun q hq ↦ by simp only [hq])
      rw [hcongr, ← integral_sub hfg_int hft_int]
      calc ‖∫ q, (f q * g' q - f q * trunc K q) ∂μ‖
          ≤ ∫ q, ‖f q * g' q - f q * trunc K q‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ q, M₀ * ‖g' q - trunc K q‖ ∂μ := by
          refine integral_mono_ae (hfg_int.sub hft_int).norm
            ((hg'_int.sub (hg'_int.mono (htrunc_sm K).aestronglyMeasurable
              (ae_of_all _ (htrunc_le_g' K)))).norm.const_mul M₀) ?_
          filter_upwards [hf_bdd] with q hq
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
        _ = M₀ * ∫ q, ‖g' q - trunc K q‖ ∂μ := integral_const_mul _ _
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 := hdiff_bound (Function.uncurry (u (ns j))) (hu_meas (ns j)).aestronglyMeasurable
      (hu_ae_top (ns j))
    have h2 := hdiff_bound (Function.uncurry w) hw_meas.aestronglyMeasurable hw_ae_top_μ
    dsimp only [Function.uncurry] at h1 h2
    have h3 := hJ j hj
    change dist (∫ q, u (ns j) q.1 q.2 * g q ∂μ) (∫ q, w q.1 q.2 * g q ∂μ) < ε
    rw [dist_eq_norm] at h3 ⊢
    have hdecomp :
        ∫ q, u (ns j) q.1 q.2 * g q ∂μ - ∫ q, w q.1 q.2 * g q ∂μ =
        (∫ q, u (ns j) q.1 q.2 * g q ∂μ - ∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ) +
        (∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ) -
        (∫ q, w q.1 q.2 * g q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ) := by ring
    rw [hdecomp]
    calc ‖(∫ q, u (ns j) q.1 q.2 * g q ∂μ - ∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ) +
            (∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ) -
            (∫ q, w q.1 q.2 * g q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ)‖
        ≤ ‖(∫ q, u (ns j) q.1 q.2 * g q ∂μ - ∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ) +
            (∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ)‖ +
          ‖∫ q, w q.1 q.2 * g q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ‖ := norm_sub_le _ _
      _ ≤ ‖∫ q, u (ns j) q.1 q.2 * g q ∂μ - ∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ‖ +
          ‖∫ q, u (ns j) q.1 q.2 * trunc K q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ‖ +
          ‖∫ q, w q.1 q.2 * g q ∂μ - ∫ q, w q.1 q.2 * trunc K q ∂μ‖ := by
        gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Step 5: Uniform-in-`t` spatial `L^2(ℝ^d)` bound `eLpNorm (w t) 2 volume ≤ ENNReal.ofReal M₂`
  -- for a.e. `t ∈ Ioo 0 T`, via a countable dense sequence in `Lp ℝ 2 volume`.
  have hw_slice_mem2 : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (w t) 2 volume := by
    have hlt : ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖w t x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      have hmem := hw_mem2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top hw_meas.aestronglyMeasurable] at hmem
      simp only [ENNReal.toReal_ofNat] at hmem
      change ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖Function.uncurry w (t, x)‖ₑ ^ (2 : ℝ) ∂volume < ⊤
      rw [← lintegral_prod _ (hw_meas.eNorm.pow_const (2 : ℝ)).aemeasurable, ← hμ_eq]
      have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hmem.ne
      simpa only [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one] using hpow
    filter_upwards [ae_lt_top (by fun_prop) hlt.ne] with t ht
    have hwt_meas : AEStronglyMeasurable (w t) volume :=
      (hw_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top hwt_meas]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht.ne
  have h2_ne_top : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨φ, hφ_dense⟩ :=
    TopologicalSpace.exists_dense_seq (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
  let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun m ↦ (Lp.aestronglyMeasurable (φ m)).mk (φ m)
  have hψ_sm : ∀ m, StronglyMeasurable (ψ m) :=
    fun m ↦ (Lp.aestronglyMeasurable (φ m)).stronglyMeasurable_mk
  have hψ_ae : ∀ m, ψ m =ᵐ[volume] (φ m : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun m ↦ (Lp.aestronglyMeasurable (φ m)).ae_eq_mk.symm
  have hψ_mem2 : ∀ m, MemLp (ψ m) 2 volume := fun m ↦ (Lp.memLp (φ m)).ae_eq (hψ_ae m).symm
  have hpair_ae : ∀ m, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      |∫ x, w t x * ψ m x| ≤ M₂ * ‖φ m‖ := by
    intro m
    have hψ_prod_mem2 : ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Set.Ioo 0 T →
        MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ A.indicator (fun _ ↦ (1 : ℝ)) q.1 * ψ m q.2)
          2 μ := by
      intro A hAm _
      have hmeas_g : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          A.indicator (fun _ ↦ (1 : ℝ)) q.1 * ψ m q.2) :=
        ((measurable_const.indicator hAm).comp measurable_fst).mul
          ((hψ_sm m).measurable.comp measurable_snd)
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top hmeas_g.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      rw [hμ_eq, lintegral_prod _ (hmeas_g.eNorm.pow_const (2 : ℝ)).aemeasurable]
      have hbound_inner : ∀ t : ℝ,
          ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) t * ψ m x‖ₑ ^ (2 : ℝ) ∂volume ≤
            ∫⁻ x, ‖ψ m x‖ₑ ^ (2 : ℝ) ∂volume := fun t ↦ by
        refine lintegral_mono fun x ↦ ?_
        by_cases ht : t ∈ A <;> simp [ht]
      have hfin_ψ : ∫⁻ x, ‖ψ m x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
        have hlt := (hψ_mem2 m).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2 h2_top (hψ_sm m).aestronglyMeasurable] at hlt
        simp only [ENNReal.toReal_ofNat] at hlt
        have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one] using hpow
      have hle : ∫⁻ t in Set.Ioo 0 T,
            ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) t * ψ m x‖ₑ ^ (2 : ℝ) ∂volume ≤
          (∫⁻ x, ‖ψ m x‖ₑ ^ (2 : ℝ) ∂volume) * ENNReal.ofReal T := by
        calc ∫⁻ t in Set.Ioo 0 T,
              ∫⁻ x, ‖A.indicator (fun _ ↦ (1 : ℝ)) t * ψ m x‖ₑ ^ (2 : ℝ) ∂volume
            ≤ ∫⁻ _ in Set.Ioo 0 T, ∫⁻ x, ‖ψ m x‖ₑ ^ (2 : ℝ) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun t _ ↦ hbound_inner t
          _ = (∫⁻ x, ‖ψ m x‖ₑ ^ (2 : ℝ) ∂volume) * ENNReal.ofReal T := by
              rw [setLIntegral_const, hvol_Ioo]
      exact (hle.trans_lt (ENNReal.mul_lt_top hfin_ψ ENNReal.ofReal_lt_top)).ne
    have hprod_int_w : Integrable
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 * ψ m q.2) μ := by
      have hψ_const : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ m q.2) 2 μ := by
        have h := hψ_prod_mem2 (Set.Ioo 0 T) measurableSet_Ioo Subset.rfl
        refine h.ae_eq ?_
        rw [hμ_eq]
        have hmset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) |
            (Set.Ioo 0 T).indicator (fun _ ↦ (1 : ℝ)) q.1 * ψ m q.2 = ψ m q.2} := by
          refine measurableSet_eq_fun ?_ ((hψ_sm m).measurable.comp measurable_snd)
          exact ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
            ((hψ_sm m).measurable.comp measurable_snd)
        change ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T)).prod volume,
          (Set.Ioo 0 T).indicator (fun _ ↦ (1 : ℝ)) q.1 * ψ m q.2 = ψ m q.2
        rw [Measure.ae_prod_iff_ae_ae hmset]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ae_of_all _ fun x ↦ by simp [ht]
      exact hw_mem2.integrable_mul hψ_const
    have hf_meas : Measurable (fun t : ℝ ↦ ∫ x, w t x * ψ m x) :=
      ((hw_meas.stronglyMeasurable.mul
        ((hψ_sm m).comp_measurable measurable_snd)).integral_prod_right').measurable
    have hf_int : IntegrableOn (fun t : ℝ ↦ ∫ x, w t x * ψ m x) (Set.Ioo 0 T) volume :=
      (hμ_eq ▸ hprod_int_w).integral_prod_left
    refine ae_abs_le_of_forall_setIntegral_le hf_meas hf_int fun A hAm hAsub ↦ ?_
    let gA : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ A.indicator (fun _ ↦ (1 : ℝ)) q.1 * ψ m q.2
    have hgA_mem2 : MemLp gA 2 μ := hψ_prod_mem2 A hAm hAsub
    have hlim := hweak_L2 gA hgA_mem2
    have hrew_w : ∫ q, w q.1 q.2 * gA q ∂μ = ∫ t in A, ∫ x, w t x * ψ m x := by
      have hint : Integrable (fun q ↦ w q.1 q.2 * gA q) μ := hw_mem2.integrable_mul hgA_mem2
      rw [hμ_eq, integral_prod _ (hμ_eq ▸ hint), ← integral_indicator hAm]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) fun t ht ↦
        Set.indicator_of_notMem (fun hA ↦ ht (hAsub hA)) _]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      by_cases ht : t ∈ A <;> simp [gA, ht]
    have hrew_u : ∀ j, ∫ q, u (ns j) q.1 q.2 * gA q ∂μ =
        ∫ t in A, ∫ x, u (ns j) t x * ψ m x := fun j ↦ by
      have hint : Integrable (fun q ↦ u (ns j) q.1 q.2 * gA q) μ :=
        (hu_mem2 (ns j)).integrable_mul hgA_mem2
      rw [hμ_eq, integral_prod _ (hμ_eq ▸ hint), ← integral_indicator hAm]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo 0 T) fun t ht ↦
        Set.indicator_of_notMem (fun hA ↦ ht (hAsub hA)) _]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      by_cases ht : t ∈ A <;> simp [gA, ht]
    have hbound_j : ∀ j, |∫ t in A, ∫ x, u (ns j) t x * ψ m x| ≤
        M₂ * ‖φ m‖ * (volume A).toReal := fun j ↦ by
      have hslice_bound : ∀ t ∈ A, ‖∫ x, u (ns j) t x * ψ m x‖ ≤ M₂ * ‖φ m‖ := fun t ht ↦ by
        have h1 : ‖∫ x, u (ns j) t x * ψ m x‖ₑ ≤ ENNReal.ofReal M₂ * ENNReal.ofReal ‖φ m‖ := by
          calc ‖∫ x, u (ns j) t x * ψ m x‖ₑ
              ≤ eLpNorm (u (ns j) t) 2 volume * eLpNorm (ψ m) 2 volume :=
                TauCeti.enorm_integral_mul_le
            _ ≤ ENNReal.ofReal M₂ * ENNReal.ofReal ‖φ m‖ := by
                gcongr
                · exact hu_two (ns j) t (hAsub ht)
                · rw [eLpNorm_congr_ae (hψ_ae m), ← Lp.eNorm_def, ← ofReal_norm]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hM₂,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM₂ (norm_nonneg _))] at h1
        exact h1
      have hAfin : volume A ≠ ⊤ :=
        ((measure_mono hAsub).trans_lt (by rw [hvol_Ioo]; exact ENNReal.ofReal_lt_top)).ne
      calc |∫ t in A, ∫ x, u (ns j) t x * ψ m x|
          = ‖∫ t in A, ∫ x, u (ns j) t x * ψ m x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in A, ‖∫ x, u (ns j) t x * ψ m x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in A, M₂ * ‖φ m‖ := by
          have hint_u : IntegrableOn (fun t ↦ ∫ x, u (ns j) t x * ψ m x) A volume := by
            have hprod_u : Integrable (fun q ↦ u (ns j) q.1 q.2 * gA q) μ :=
              (hu_mem2 (ns j)).integrable_mul hgA_mem2
            have hI : IntegrableOn (fun t ↦ ∫ x, u (ns j) t x * gA (t, x)) (Set.Ioo 0 T) volume :=
              (hμ_eq ▸ hprod_u).integral_prod_left
            refine (hI.mono_set hAsub).congr_fun (fun t ht ↦ ?_) hAm
            simp [gA, ht]
          refine setIntegral_mono_on hint_u.norm (integrableOn_const hAfin) hAm hslice_bound
        _ = M₂ * ‖φ m‖ * (volume A).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [hrew_w] at hlim
    have hlim' : Tendsto (fun j ↦ |∫ t in A, ∫ x, u (ns j) t x * ψ m x|) atTop
        (𝓝 |∫ t in A, ∫ x, w t x * ψ m x|) := by
      simpa only [hrew_u, Real.norm_eq_abs] using hlim.norm
    exact le_of_tendsto hlim' (Eventually.of_forall hbound_j)
  have hw_slice_two : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (w t) 2 volume ≤ ENNReal.ofReal M₂ := by
    filter_upwards [hw_slice_mem2, ae_all_iff.2 hpair_ae] with t ht_mem ht_pair
    let Wt : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := ht_mem.toLp (w t)
    have hinner_dense : ∀ m, ‖⟪Wt, φ m⟫_ℝ‖ ≤ M₂ * ‖φ m‖ := fun m ↦ by
      rw [L2.inner_def, Real.norm_eq_abs]
      have heq : ∫ x, ⟪Wt x, (φ m : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
          ∫ x, w t x * ψ m x := by
        refine integral_congr_ae ?_
        filter_upwards [ht_mem.coeFn_toLp, hψ_ae m] with x hxw hxψ
        rw [hxw, ← hxψ, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq]; exact ht_pair m
    have hinner_all : ∀ f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖⟪Wt, f⟫_ℝ‖ ≤ M₂ * ‖f‖ := by
      have hclosed : IsClosed {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) |
          ‖⟪Wt, f⟫_ℝ‖ ≤ M₂ * ‖f‖} :=
        isClosed_le (continuous_const.inner continuous_id).norm
          (continuous_const.mul continuous_norm)
      have hsub : Set.range φ ⊆ {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) |
          ‖⟪Wt, f⟫_ℝ‖ ≤ M₂ * ‖f‖} := by
        rintro _ ⟨m, rfl⟩; exact hinner_dense m
      intro f
      exact hclosed.closure_subset_iff.2 hsub (hφ_dense f)
    have hsq : ‖Wt‖ * ‖Wt‖ ≤ M₂ * ‖Wt‖ := by
      have hself := hinner_all Wt
      rw [real_inner_self_eq_norm_mul_norm,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hself
      exact hself
    have hWt_le : ‖Wt‖ ≤ M₂ := by
      rcases eq_or_lt_of_le (norm_nonneg Wt) with h0 | hpos
      · rw [← h0]; exact hM₂
      · exact le_of_mul_le_mul_right hsq hpos
    have hnorm_eq : (eLpNorm (w t) 2 volume).toReal ≤ M₂ := by
      simpa only [Wt, Lp.norm_toLp] using hWt_le
    rw [← ENNReal.ofReal_toReal ht_mem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hnorm_eq
  exact ⟨ns, w, hns, hw_meas, hw_slice_top, hw_slice_two, hweak_L1⟩

end SpacetimeWeakStarCompactness

end MeasureTheory.ContinuityTransportProof
