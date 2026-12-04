/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.ChemotaxisStability
public import PaperLib.Analysis.PDE.Chemotaxis.PositiveTimeSchauder

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicGluing
import PaperLib.Analysis.PDE.Chemotaxis.NeumannGreenPairing

/-!
# Classical Compactness Bootstrap for Parabolic Chemotaxis

This module establishes ball-uniform local classical solvability (`0 ≤ α`) for coupled quasilinear
parabolic chemotaxis systems on smooth bounded connected Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) with
rough initial data `u₀ ∈ C⁰(closure Ω)` (`u₀ ≥ 0`) and `v₀ ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)`
(`v₀ > 0`, `q > n`): approximating `(u₀, v₀)` in `C⁰(closure Ω) × (C⁰(closure Ω) ∩ W^{1,q}(Ω))` by
smooth compactly supported Neumann-compatible data (`InitialApprox`), solving the smoothly clamped
system on `[0, δ']` (`ClampedContinuation`) inside the ball-uniform invariant box
(`ClampedInvariantBox`), and passing to the limit via `C⁰ × W^{1,q}` stability
(`ChemotaxisStability`) and positive-time interior parabolic Schauder compactness
(`PositiveTimeSchauder` + `ParabolicGluing`) yields a classical solution on `[0, δ')` whose horizon
`δ' > 0` depends ONLY on the initial `(C⁰, inf v₀, W^{1,q})` ball bounds.

## Main results

* `PaperLib.Analysis.PDE.gradient_And_laplacian_eq_on_closure_of_eqOn_open`: spatial 1-jet and
  Laplacian agreement on `closure Ω` for `C²` maps agreeing on an open set `Ω`.
* `PaperLib.Analysis.PDE.le_on_closure_of_eLpNorm_top_le`: pointwise upper bound on `closure Ω`
  from `L^∞(Ω)` control of a continuous function.
* `PaperLib.Analysis.PDE.exists_local_classical_chemotaxis_connected_nonneg`: ball-uniform local
  classical solvability on smooth connected domains for `0 ≤ α`.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107, Theorem 3.1.
* H. Amann, *Nonhomogeneous linear and quasilinear elliptic and parabolic boundary value problems*,
  Function Spaces, Differential Operators and Nonlinear Analysis, Teubner-Texte zur Mathematik 133
  (1993), 9–126, Theorems 14.4 and 14.6.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace
  Laplacian NNReal

/-! ### Section 1: Smooth Cutoff Embedding, `W^{1,q}` Subadditivity, and Open-Dense Jet Agreement -/

section PreliminaryHelpers

private def ckHolder2OfSmoothCompactSupport {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w) :
    CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ :=
  have hsupp_k : ∀ k : ℕ, HasCompactSupport (iteratedFDeriv ℝ k w) := fun k ↦
    hsupp.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDeriv_subset k)
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i w x‖ ≤ C := fun i _ ↦
    (hsupp_k i).exists_bound_of_continuous
      ((hw.of_le (by simp)).continuous_iteratedFDeriv le_rfl)
  have hhol2 : MemHolder (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 w) := by
    obtain ⟨M₂, hM₂⟩ := (hsupp_k 2).exists_bound_of_continuous
      ((hw.of_le (by simp)).continuous_iteratedFDeriv le_rfl)
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
    have hw2_c1 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 w) :=
      hw.iteratedFDeriv_right (m := 1) (i := 2) (by simp)
    obtain ⟨L₂, hL₂⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport (hsupp_k 2) hw2_c1 (by simp)
    exact (TauCeti.PDE.holderWith_of_bounded_lipschitz (by norm_num) hM₂_nn hM₂ hL₂).memHolder
  CkHolderSpace.ofContDiff w (hw.of_le (by simp)) hbdd hhol2

@[simp]
private lemma coe_ckHolder2OfSmoothCompactSupport {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w) :
    ⇑(ckHolder2OfSmoothCompactSupport hw hsupp) = w :=
  CkHolderSpace.coe_ofContDiff _ _ _ _

/-- Two `C²` functions agreeing on an open set `Ω` have identical `gradient` and `Δ` throughout
`closure Ω`. -/
theorem gradient_And_laplacian_eq_on_closure_of_eqOn_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (heq : EqOn f₁ f₂ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω)
    (hf₁ : ContDiffAt ℝ 2 f₁ x) (hf₂ : ContDiffAt ℝ 2 f₂ x) :
    gradient f₁ x = gradient f₂ x ∧ Δ f₁ x = Δ f₂ x := by
  have hne : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hgr_eq_Ω : ∀ y ∈ Ω, gradient f₁ y = gradient f₂ y := fun y hy ↦ by
    have hloc : f₁ =ᶠ[𝓝 y] f₂ := Filter.mem_of_superset (hΩ.mem_nhds hy) heq
    simp only [gradient, hloc.fderiv_eq]
  have hlap_eq_Ω : ∀ y ∈ Ω, Δ f₁ y = Δ f₂ y := fun y hy ↦ by
    have hloc : f₁ =ᶠ[𝓝 y] f₂ := Filter.mem_of_superset (hΩ.mem_nhds hy) heq
    have hfd : fderiv ℝ f₁ =ᶠ[𝓝 y] fderiv ℝ f₂ :=
      hloc.eventuallyEq_nhds.mono fun z hz ↦ hz.fderiv_eq
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]
  have hgr1_c : ContinuousAt (gradient f₁) x :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
      (hf₁.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hgr2_c : ContinuousAt (gradient f₂) x :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
      (hf₂.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hlap1_c : ContinuousAt (Δ f₁) x := by
    have hfun : Δ f₁ = fun z ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f₁) z) :=
      funext fun z ↦ TauCeti.laplacian_eq_traceL f₁ z
    rw [hfun]
    exact (TauCeti.traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)).continuous.continuousAt.comp
      ((hf₁.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hlap2_c : ContinuousAt (Δ f₂) x := by
    have hfun : Δ f₂ = fun z ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f₂) z) :=
      funext fun z ↦ TauCeti.laplacian_eq_traceL f₂ z
    rw [hfun]
    exact (TauCeti.traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)).continuous.continuousAt.comp
      ((hf₂.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  refine ⟨tendsto_nhds_unique
      ((hgr1_c.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall hgr_eq_Ω))
      (hgr2_c.tendsto.mono_left nhdsWithin_le_nhds),
    tendsto_nhds_unique
      ((hlap1_c.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall hlap_eq_Ω))
      (hlap2_c.tendsto.mono_left nhdsWithin_le_nhds)⟩

/-- Any function continuous on `closure Ω` (`Ω` open) bounded in `L^∞(Ω)` by `M ≥ 0` satisfies
`w x ≤ M` everywhere on `closure Ω`. -/
theorem le_on_closure_of_eLpNorm_top_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {M : ℝ} (hM : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hlp : eLpNorm w ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal M) :
    ∀ x ∈ closure Ω, w x ≤ M := by
  have hae : ∀ᵐ y ∂(volume.restrict Ω), w y ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict Ω)] with y hy
    have h1 : (‖w y‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal M :=
      hy.trans (by
        rw [← eLpNorm_exponent_top]
        · exact hlp
        · exact (hw_cont.mono subset_closure).aestronglyMeasurable hΩ.measurableSet)
    have h2 : |w y| ≤ M := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs, ENNReal.toReal_ofReal hM] at htr
    exact (le_abs_self _).trans h2
  have hopen : ∀ y ∈ Ω, w y ≤ M := fun y hy ↦ by
    by_contra hgt
    push Not at hgt
    let U : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ w ⁻¹' Ioi M
    have hU_open : IsOpen U := (hw_cont.mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y, hy, hgt⟩
    have hU_zero : volume U = 0 := by
      have h0 : (volume.restrict Ω) {z | ¬ w z ≤ M} = 0 := ae_iff.mp hae
      rw [Measure.restrict_apply' hΩ.measurableSet] at h0
      convert h0 using 2
      ext z; simp [U, not_le, and_comm]
    exact hU_pos.ne' hU_zero
  intro x hx
  have hne : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto ((hw_cont x hx).mono subset_closure)
    (eventually_nhdsWithin_of_forall hopen)

private lemma domainW1pENorm_add_le_of_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    domainW1pENorm Ω p (fun x ↦ f₁ x + f₂ x) ≤
      domainW1pENorm Ω p f₁ + domainW1pENorm Ω p f₂ := by
  by_cases h₁ : MemDomainW1p Ω p f₁
  · by_cases h₂ : MemDomainW1p Ω p f₂
    · have : Fact (1 ≤ p) := ⟨hp⟩
      obtain ⟨W₁, hW₁⟩ := (memDomainW1p_iff_exists_w1p hΩ p).mp h₁
      obtain ⟨W₂, hW₂⟩ := (memDomainW1p_iff_exists_w1p hΩ p).mp h₂
      have hsum_ae : (TauCeti.W1p.value (W₁ + W₂) : _ → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ f₁ x + f₂ x :=
        (TauCeti.W1p.value_add_ae W₁ W₂).trans (hW₁.add hW₂)
      rw [domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp ((Lp.memLp _).ae_eq hsum_ae) (Lp.memLp _)
          ((TauCeti.W1p.hasWeakFDerivOn (W₁ + W₂)).congr_ae hsum_ae),
        ← eLpNorm_congr_ae hsum_ae, TauCeti.W1p.gradient_add]
      have hv_tri : eLpNorm (TauCeti.W1p.value (W₁ + W₂)) p (volume.restrict Ω) ≤
          eLpNorm (TauCeti.W1p.value W₁) p (volume.restrict Ω) +
            eLpNorm (TauCeti.W1p.value W₂) p (volume.restrict Ω) :=
        (eLpNorm_congr_ae (TauCeti.W1p.value_add_ae W₁ W₂)).trans_le (eLpNorm_add_le hp)
      have hg_tri : eLpNorm (TauCeti.W1p.gradient W₁ + TauCeti.W1p.gradient W₂) p
          (volume.restrict Ω) ≤
          eLpNorm (TauCeti.W1p.gradient W₁) p (volume.restrict Ω) +
            eLpNorm (TauCeti.W1p.gradient W₂) p (volume.restrict Ω) :=
        (eLpNorm_congr_ae (Lp.coeFn_add _ _)).trans_le (eLpNorm_add_le hp)
      have heq₁ := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp ((Lp.memLp _).ae_eq hW₁) (Lp.memLp _)
        ((TauCeti.W1p.hasWeakFDerivOn W₁).congr_ae hW₁)
      have heq₂ := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp ((Lp.memLp _).ae_eq hW₂) (Lp.memLp _)
        ((TauCeti.W1p.hasWeakFDerivOn W₂).congr_ae hW₂)
      rw [← eLpNorm_congr_ae hW₁] at heq₁
      rw [← eLpNorm_congr_ae hW₂] at heq₂
      rw [heq₁, heq₂]
      exact (add_le_add hv_tri hg_tri).trans_eq (by ac_rfl)
    · rw [domainW1pENorm_of_not_mem h₂, add_top]; exact le_top
  · rw [domainW1pENorm_of_not_mem h₁, top_add]; exact le_top

private lemma domainW1pENorm_sub_le_of_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    domainW1pENorm Ω p (fun x ↦ f₁ x - f₂ x) ≤
      domainW1pENorm Ω p f₁ + domainW1pENorm Ω p f₂ := by
  by_cases h₁ : MemDomainW1p Ω p f₁
  · by_cases h₂ : MemDomainW1p Ω p f₂
    · have : Fact (1 ≤ p) := ⟨hp⟩
      obtain ⟨W₁, hW₁⟩ := (memDomainW1p_iff_exists_w1p hΩ p).mp h₁
      obtain ⟨W₂, hW₂⟩ := (memDomainW1p_iff_exists_w1p hΩ p).mp h₂
      have hsub_ae : (TauCeti.W1p.value (W₁ - W₂) : _ → ℝ) =ᵐ[volume.restrict Ω]
          fun x ↦ f₁ x - f₂ x :=
        (TauCeti.W1p.value_sub_ae W₁ W₂).trans (hW₁.sub hW₂)
      rw [domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp ((Lp.memLp _).ae_eq hsub_ae) (Lp.memLp _)
          ((TauCeti.W1p.hasWeakFDerivOn (W₁ - W₂)).congr_ae hsub_ae),
        ← eLpNorm_congr_ae hsub_ae, TauCeti.W1p.gradient_sub]
      have hv_tri : eLpNorm (TauCeti.W1p.value (W₁ - W₂)) p (volume.restrict Ω) ≤
          eLpNorm (TauCeti.W1p.value W₁) p (volume.restrict Ω) +
            eLpNorm (TauCeti.W1p.value W₂) p (volume.restrict Ω) :=
        (eLpNorm_congr_ae (TauCeti.W1p.value_sub_ae W₁ W₂)).trans_le (eLpNorm_sub_le hp)
      have hg_tri : eLpNorm (TauCeti.W1p.gradient W₁ - TauCeti.W1p.gradient W₂) p
          (volume.restrict Ω) ≤
          eLpNorm (TauCeti.W1p.gradient W₁) p (volume.restrict Ω) +
            eLpNorm (TauCeti.W1p.gradient W₂) p (volume.restrict Ω) :=
        (eLpNorm_congr_ae (Lp.coeFn_sub _ _)).trans_le (eLpNorm_sub_le hp)
      have heq₁ := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp ((Lp.memLp _).ae_eq hW₁) (Lp.memLp _)
        ((TauCeti.W1p.hasWeakFDerivOn W₁).congr_ae hW₁)
      have heq₂ := domainW1pENorm_eq_of_hasWeakFDerivOn hΩ hp ((Lp.memLp _).ae_eq hW₂) (Lp.memLp _)
        ((TauCeti.W1p.hasWeakFDerivOn W₂).congr_ae hW₂)
      rw [← eLpNorm_congr_ae hW₁] at heq₁
      rw [← eLpNorm_congr_ae hW₂] at heq₂
      rw [heq₁, heq₂]
      exact (add_le_add hv_tri hg_tri).trans_eq (by ac_rfl)
    · rw [domainW1pENorm_of_not_mem h₂, add_top]; exact le_top
  · rw [domainW1pENorm_of_not_mem h₁, top_add]; exact le_top

end PreliminaryHelpers

/-! ### Section 2: Positive-Time Schauder Limit Passage and Ball-Uniform Local Existence -/

section BallUniformLocalExistence

private lemma dt_eq_of_u_pde_boot {dt dx dv f0 : ℝ} (hpde : dt - dx = -dv + f0) :
    dt = dx - dv + f0 := by linarith

private lemma dt_eq_of_v_pde_boot {dt dx a g0 : ℝ} (hpde : dt - dx + a = g0) :
    dt = dx - a + g0 := by linarith

private lemma parabolicC2_positiveTime_limit_pde {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v T r₀ : ℝ}
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v)
    (hT : 0 < T) (hr₀_pos : 0 < r₀) (hr₀T : r₀ < T)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hPhi_box : ∀ s ∈ Icc η B_v, clampPhi Φ η B_v s = Φ s)
    (hFG_box : ∀ u ∈ Icc 0 B_u, ∀ v ∈ Icc η B_v,
      clampF f B_u η B_v u v = f u v ∧ clampG g B_u η B_v u v = g u v)
    {U_seq V_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT}
    (hsol : ∀ k, IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g (U_seq k) (V_seq k))
    {U_can V_can : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T}
    (hcan_eq : ∀ k (p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T),
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        U_can k p = restrictL hr₀_pos.le le_rfl hr₀T (U_seq k) p ∧
        V_can k p = restrictL hr₀_pos.le le_rfl hr₀T (V_seq k) p)
    (hjet_eq : ∀ k (t : Icc r₀ T) (x : EuclideanSpace ℝ (Fin n)), x ∈ closure Ω →
      gradient (fun z ↦ U_can k (slabMk z t)) x =
        gradient (fun z ↦ U_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x ∧
      Δ (fun z ↦ U_can k (slabMk z t)) x =
        Δ (fun z ↦ U_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x ∧
      gradient (fun z ↦ V_can k (slabMk z t)) x =
        gradient (fun z ↦ V_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x ∧
      Δ (fun z ↦ V_can k (slabMk z t)) x =
        Δ (fun z ↦ V_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x)
    {U_r V_r : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T}
    (hU_val : Tendsto (fun k ↦ valueL (U_can k)) atTop (𝓝 (valueL U_r)))
    (hU_fd1 : Tendsto (fun k ↦ spatialFDerivL (U_can k)) atTop (𝓝 (spatialFDerivL U_r)))
    (hU_fd2 : Tendsto (fun k ↦ (spatialSecondFDerivL (U_can k)).toBoundedContinuousFunction) atTop
      (𝓝 (spatialSecondFDerivL U_r).toBoundedContinuousFunction))
    (hU_dt : Tendsto (fun k ↦ (timeDerivL (U_can k)).toBoundedContinuousFunction) atTop
      (𝓝 (timeDerivL U_r).toBoundedContinuousFunction))
    (hV_val : Tendsto (fun k ↦ valueL (V_can k)) atTop (𝓝 (valueL V_r)))
    (hV_fd1 : Tendsto (fun k ↦ spatialFDerivL (V_can k)) atTop (𝓝 (spatialFDerivL V_r)))
    (hV_fd2 : Tendsto (fun k ↦ (spatialSecondFDerivL (V_can k)).toBoundedContinuousFunction) atTop
      (𝓝 (spatialSecondFDerivL V_r).toBoundedContinuousFunction))
    (hV_dt : Tendsto (fun k ↦ (timeDerivL (V_can k)).toBoundedContinuousFunction) atTop
      (𝓝 (timeDerivL V_r).toBoundedContinuousFunction))
    (hbox_r : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        0 ≤ U_r p ∧ U_r p ≤ B_u ∧ η ≤ V_r p ∧ V_r p ≤ B_v) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo r₀ T,
      HasDerivAt (unslabFun U_r x)
        (d₁ * Δ (fun y ↦ unslabFun U_r y t) x -
          TauCeti.PDE.divVec
            (fun y ↦ (unslabFun U_r y t * Φ (unslabFun V_r y t)) •
              gradient (fun z ↦ unslabFun V_r z t) y) x +
          f (unslabFun U_r x t) (unslabFun V_r x t)) t ∧
      HasDerivAt (unslabFun V_r x)
        (d₂ * Δ (fun y ↦ unslabFun V_r y t) x - α * unslabFun V_r x t +
          g (unslabFun U_r x t) (unslabFun V_r x t)) t := by
  obtain ⟨K_cl, _, hPhi3, hF_cd, hG_cd, -, -, -, -, hK_Phi3, -⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  obtain ⟨hUr_ev, -, _, -, -, hUr_dt_at⟩ := unslabFun_properties U_r
  obtain ⟨hVr_ev, -, _, -, -, hVr_dt_at⟩ := unslabFun_properties V_r
  intro x hx t ht
  let tr : Icc r₀ T := ⟨t, Ioo_subset_Icc_self ht⟩
  let t0 : Icc 0 T := ⟨t, (hr₀_pos.trans ht.1).le, ht.2.le⟩
  let pr : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T := slabMk x tr
  have hx_cl : x ∈ closure Ω := subset_closure hx
  have hdtU_lim : Tendsto (fun k ↦ timeDerivL (U_can k) pr) atTop (𝓝 (timeDerivL U_r pr)) := by
    have h := (((BoundedContinuousFunction.evalCLM ℝ pr).continuous.tendsto
      (timeDerivL U_r).toBoundedContinuousFunction).comp hU_dt).congr fun k ↦
        HolderSpace.toBoundedContinuousFunction_apply (timeDerivL (U_can k)) pr
    simpa only [BoundedContinuousFunction.evalCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply] using h
  have hdtV_lim : Tendsto (fun k ↦ timeDerivL (V_can k) pr) atTop (𝓝 (timeDerivL V_r pr)) := by
    have h := (((BoundedContinuousFunction.evalCLM ℝ pr).continuous.tendsto
      (timeDerivL V_r).toBoundedContinuousFunction).comp hV_dt).congr fun k ↦
        HolderSpace.toBoundedContinuousFunction_apply (timeDerivL (V_can k)) pr
    simpa only [BoundedContinuousFunction.evalCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply] using h
  have hgr_tend_of : ∀ {W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n))
      ℝ hr₀T} {W_lim : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T},
      Tendsto (fun k ↦ spatialFDerivL (W k)) atTop (𝓝 (spatialFDerivL W_lim)) →
      Tendsto (fun k ↦ gradient (fun z ↦ W k (slabMk z tr)) x) atTop
        (𝓝 (gradient (fun z ↦ W_lim (slabMk z tr)) x)) := fun {W W_lim} hfd ↦ by
    have heq : ∀ Z : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T,
        gradient (fun z ↦ Z (slabMk z tr)) x =
          (InnerProductSpace.toDual ℝ _).symm (spatialFDerivL Z pr) := fun Z ↦ by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ x) = _; rw [Z.fderiv_eq tr x]
    simp only [heq]
    exact ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (BoundedContinuousFunction.evalCLM ℝ pr).continuous).tendsto (spatialFDerivL W_lim)).comp
        hfd).congr fun _ ↦ rfl
  have hlap_tend_of : ∀ {W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n))
      ℝ hr₀T} {W_lim : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T},
      Tendsto (fun k ↦ (spatialSecondFDerivL (W k)).toBoundedContinuousFunction) atTop
        (𝓝 (spatialSecondFDerivL W_lim).toBoundedContinuousFunction) →
      Tendsto (fun k ↦ Δ (fun z ↦ W k (slabMk z tr)) x) atTop
        (𝓝 (Δ (fun z ↦ W_lim (slabMk z tr)) x)) := fun {W W_lim} hfd2 ↦ by
    have heq : ∀ Z : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T,
        Δ (fun z ↦ Z (slabMk z tr)) x =
          TauCeti.traceL ((spatialSecondFDerivL Z).toBoundedContinuousFunction pr) := fun Z ↦ by
      have h1 : fderiv ℝ (fun z ↦ Z (slabMk z tr)) = fun y ↦ spatialFDerivL Z (slabMk y tr) :=
        funext fun y ↦ (Z.hasSpatialFDerivAt tr y).fderiv
      have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ Z (slabMk z tr))) x =
          (spatialSecondFDerivL Z).toBoundedContinuousFunction pr := by
        rw [h1, HolderSpace.toBoundedContinuousFunction_apply]
        exact (Z.hasSpatialSecondFDerivAt tr x).fderiv
      exact (TauCeti.laplacian_eq_traceL _ x).trans (congrArg _ h2)
    simp only [heq]
    exact ((((TauCeti.traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)).continuous.comp
      (BoundedContinuousFunction.evalCLM ℝ pr).continuous).tendsto
        (spatialSecondFDerivL W_lim).toBoundedContinuousFunction).comp hfd2).congr fun _ ↦ rfl
  have hdt_eq_k : ∀ k, timeDerivL (U_can k) pr = timeDerivL (U_seq k) (slabMk x t0) ∧
      timeDerivL (V_can k) pr = timeDerivL (V_seq k) (slabMk x t0) := fun k ↦ by
    obtain ⟨hUk_ev, -, -, -, -, hUk_dt⟩ := unslabFun_properties (U_can k)
    obtain ⟨hUs_ev, -, -, -, -, hUs_dt⟩ := unslabFun_properties (U_seq k)
    obtain ⟨hVk_ev, -, -, -, -, hVk_dt⟩ := unslabFun_properties (V_can k)
    obtain ⟨hVs_ev, -, -, -, -, hVs_dt⟩ := unslabFun_properties (V_seq k)
    have hIo : Ioo r₀ T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hevU : unslabFun (U_can k) x =ᶠ[𝓝 t] unslabFun (U_seq k) x := by
      filter_upwards [hIo] with s hs
      rw [hUk_ev x (Ioo_subset_Icc_self hs),
        hUs_ev x ⟨(hr₀_pos.trans hs.1).le, hs.2.le⟩,
        (hcan_eq k (slabMk x ⟨s, Ioo_subset_Icc_self hs⟩)
          (by simpa [space_slabMk] using hx_cl)).1, restrictL_apply]
      exact congrArg (U_seq k) (Subtype.ext (ParabolicSpaceTime.ext
        (by simp [space_slabMk]) (by simp)))
    have hevV : unslabFun (V_can k) x =ᶠ[𝓝 t] unslabFun (V_seq k) x := by
      filter_upwards [hIo] with s hs
      rw [hVk_ev x (Ioo_subset_Icc_self hs),
        hVs_ev x ⟨(hr₀_pos.trans hs.1).le, hs.2.le⟩,
        (hcan_eq k (slabMk x ⟨s, Ioo_subset_Icc_self hs⟩)
          (by simpa [space_slabMk] using hx_cl)).2, restrictL_apply]
      exact congrArg (V_seq k) (Subtype.ext (ParabolicSpaceTime.ext
        (by simp [space_slabMk]) (by simp)))
    exact ⟨((hUk_dt x ht).congr_of_eventuallyEq hevU.symm).unique
        (hUs_dt x ⟨hr₀_pos.trans ht.1, ht.2⟩),
      ((hVk_dt x ht).congr_of_eventuallyEq hevV.symm).unique
        (hVs_dt x ⟨hr₀_pos.trans ht.1, ht.2⟩)⟩
  have hU_val_p : Tendsto (fun k ↦ U_can k pr) atTop (𝓝 (U_r pr)) :=
    ((BoundedContinuousFunction.evalCLM ℝ pr).continuous.tendsto _).comp hU_val
  have hV_val_p : Tendsto (fun k ↦ V_can k pr) atTop (𝓝 (V_r pr)) :=
    ((BoundedContinuousFunction.evalCLM ℝ pr).continuous.tendsto _).comp hV_val
  have hpde_Vr : timeDerivL V_r pr = d₂ * Δ (fun z ↦ V_r (slabMk z tr)) x - α * V_r pr +
      clampG g B_u η B_v (U_r pr) (V_r pr) := by
    have hk_eq : ∀ k, timeDerivL (V_can k) pr =
        d₂ * Δ (fun z ↦ V_can k (slabMk z tr)) x - α * V_can k pr +
          clampG g B_u η B_v (U_can k pr) (V_can k pr) := fun k ↦ by
      have hp := (hsol k).2.2.2 (slabMk x t0) (by simpa [space_slabMk] using hx_cl)
      simp only [space_slabMk, slabTime_slabMk] at hp
      have hu_eq : U_can k pr = U_seq k (slabMk x t0) :=
        ((hcan_eq k pr (by simpa [pr, space_slabMk] using hx_cl)).1).trans
          ((restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (U_seq k) pr).trans
            (congrArg (U_seq k) (Subtype.ext (ParabolicSpaceTime.ext
              (by simp [pr, space_slabMk]) (by simp [pr, tr, t0])))))
      have hv_eq : V_can k pr = V_seq k (slabMk x t0) :=
        ((hcan_eq k pr (by simpa [pr, space_slabMk] using hx_cl)).2).trans
          ((restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (V_seq k) pr).trans
            (congrArg (V_seq k) (Subtype.ext (ParabolicSpaceTime.ext
              (by simp [pr, space_slabMk]) (by simp [pr, tr, t0])))))
      rw [(hdt_eq_k k).2, (hjet_eq k tr x hx_cl).2.2.2, hu_eq, hv_eq]
      exact dt_eq_of_v_pde_boot hp
    have hrhs_tend : Tendsto (fun k ↦ d₂ * Δ (fun z ↦ V_can k (slabMk z tr)) x -
        α * V_can k pr + clampG g B_u η B_v (U_can k pr) (V_can k pr)) atTop
        (𝓝 (d₂ * Δ (fun z ↦ V_r (slabMk z tr)) x - α * V_r pr +
          clampG g B_u η B_v (U_r pr) (V_r pr))) :=
      (((tendsto_const_nhds.mul (hlap_tend_of hV_fd2)).sub
        (tendsto_const_nhds.mul hV_val_p)).add
        ((hG_cd.continuous.tendsto _).comp (hU_val_p.prodMk_nhds hV_val_p)))
    exact tendsto_nhds_unique (hdtV_lim.congr hk_eq) hrhs_tend
  have hpde_Ur : timeDerivL U_r pr = d₁ * Δ (fun z ↦ U_r (slabMk z tr)) x -
      (clampPhi Φ η B_v (V_r pr) *
          ⟪gradient (fun z ↦ U_r (slabMk z tr)) x, gradient (fun z ↦ V_r (slabMk z tr)) x⟫_ℝ +
        U_r pr * deriv (clampPhi Φ η B_v) (V_r pr) *
          ‖gradient (fun z ↦ V_r (slabMk z tr)) x‖ ^ 2 +
        U_r pr * clampPhi Φ η B_v (V_r pr) * Δ (fun z ↦ V_r (slabMk z tr)) x) +
      clampF f B_u η B_v (U_r pr) (V_r pr) := by
    have hk_eq : ∀ k, timeDerivL (U_can k) pr =
        d₁ * Δ (fun z ↦ U_can k (slabMk z tr)) x -
          (clampPhi Φ η B_v (V_can k pr) *
              ⟪gradient (fun z ↦ U_can k (slabMk z tr)) x,
                gradient (fun z ↦ V_can k (slabMk z tr)) x⟫_ℝ +
            U_can k pr * deriv (clampPhi Φ η B_v) (V_can k pr) *
              ‖gradient (fun z ↦ V_can k (slabMk z tr)) x‖ ^ 2 +
            U_can k pr * clampPhi Φ η B_v (V_can k pr) * Δ (fun z ↦ V_can k (slabMk z tr)) x) +
          clampF f B_u η B_v (U_can k pr) (V_can k pr) := fun k ↦ by
      have hp := (hsol k).2.2.1 (slabMk x t0) (by simpa [space_slabMk] using hx_cl)
      simp only [space_slabMk, slabTime_slabMk] at hp
      rw [divVec_chemotaxis_flux (hPhi3.of_le (by norm_num))
        (((U_seq k).contDiff_spatialSlice t0).of_le one_le_two)
        ((V_seq k).contDiff_spatialSlice t0) x] at hp
      have hu_eq : U_can k pr = U_seq k (slabMk x t0) :=
        ((hcan_eq k pr (by simpa [pr, space_slabMk] using hx_cl)).1).trans
          ((restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (U_seq k) pr).trans
            (congrArg (U_seq k) (Subtype.ext (ParabolicSpaceTime.ext
              (by simp [pr, space_slabMk]) (by simp [pr, tr, t0])))))
      have hv_eq : V_can k pr = V_seq k (slabMk x t0) :=
        ((hcan_eq k pr (by simpa [pr, space_slabMk] using hx_cl)).2).trans
          ((restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (V_seq k) pr).trans
            (congrArg (V_seq k) (Subtype.ext (ParabolicSpaceTime.ext
              (by simp [pr, space_slabMk]) (by simp [pr, tr, t0])))))
      obtain ⟨hgU, hlU, hgV, hlV⟩ := hjet_eq k tr x hx_cl
      rw [(hdt_eq_k k).1, hlU, hgU, hgV, hlV, hu_eq, hv_eq]
      exact dt_eq_of_u_pde_boot hp
    obtain ⟨hDPhi_cd, -⟩ := deriv_contDiff2_and_bound hPhi3 hK_Phi3
    have hflux_tend : Tendsto (fun k ↦
        clampPhi Φ η B_v (V_can k pr) *
            ⟪gradient (fun z ↦ U_can k (slabMk z tr)) x,
              gradient (fun z ↦ V_can k (slabMk z tr)) x⟫_ℝ +
          U_can k pr * deriv (clampPhi Φ η B_v) (V_can k pr) *
            ‖gradient (fun z ↦ V_can k (slabMk z tr)) x‖ ^ 2 +
          U_can k pr * clampPhi Φ η B_v (V_can k pr) * Δ (fun z ↦ V_can k (slabMk z tr)) x) atTop
        (𝓝 (clampPhi Φ η B_v (V_r pr) *
            ⟪gradient (fun z ↦ U_r (slabMk z tr)) x, gradient (fun z ↦ V_r (slabMk z tr)) x⟫_ℝ +
          U_r pr * deriv (clampPhi Φ η B_v) (V_r pr) *
            ‖gradient (fun z ↦ V_r (slabMk z tr)) x‖ ^ 2 +
          U_r pr * clampPhi Φ η B_v (V_r pr) * Δ (fun z ↦ V_r (slabMk z tr)) x)) :=
      ((((hPhi3.continuous.tendsto _).comp hV_val_p).mul
          ((hgr_tend_of hU_fd1).inner (hgr_tend_of hV_fd1))).add
        (((hU_val_p.mul ((hDPhi_cd.continuous.tendsto _).comp hV_val_p)).mul
          (((hgr_tend_of hV_fd1).norm).pow 2)))).add
        ((hU_val_p.mul ((hPhi3.continuous.tendsto _).comp hV_val_p)).mul (hlap_tend_of hV_fd2))
    have hrhs_tend : Tendsto (fun k ↦
        d₁ * Δ (fun z ↦ U_can k (slabMk z tr)) x -
          (clampPhi Φ η B_v (V_can k pr) *
              ⟪gradient (fun z ↦ U_can k (slabMk z tr)) x,
                gradient (fun z ↦ V_can k (slabMk z tr)) x⟫_ℝ +
            U_can k pr * deriv (clampPhi Φ η B_v) (V_can k pr) *
              ‖gradient (fun z ↦ V_can k (slabMk z tr)) x‖ ^ 2 +
            U_can k pr * clampPhi Φ η B_v (V_can k pr) * Δ (fun z ↦ V_can k (slabMk z tr)) x) +
          clampF f B_u η B_v (U_can k pr) (V_can k pr)) atTop
        (𝓝 (d₁ * Δ (fun z ↦ U_r (slabMk z tr)) x -
          (clampPhi Φ η B_v (V_r pr) *
              ⟪gradient (fun z ↦ U_r (slabMk z tr)) x, gradient (fun z ↦ V_r (slabMk z tr)) x⟫_ℝ +
            U_r pr * deriv (clampPhi Φ η B_v) (V_r pr) *
              ‖gradient (fun z ↦ V_r (slabMk z tr)) x‖ ^ 2 +
            U_r pr * clampPhi Φ η B_v (V_r pr) * Δ (fun z ↦ V_r (slabMk z tr)) x) +
          clampF f B_u η B_v (U_r pr) (V_r pr))) :=
      ((tendsto_const_nhds.mul (hlap_tend_of hU_fd2)).sub hflux_tend).add
        ((hF_cd.continuous.tendsto _).comp (hU_val_p.prodMk_nhds hV_val_p))
    exact tendsto_nhds_unique (hdtU_lim.congr hk_eq) hrhs_tend
  have hUr_at : ∀ y, unslabFun U_r y t = U_r (slabMk y tr) :=
    fun y ↦ hUr_ev y (Ioo_subset_Icc_self ht)
  have hVr_at : ∀ y, unslabFun V_r y t = V_r (slabMk y tr) :=
    fun y ↦ hVr_ev y (Ioo_subset_Icc_self ht)
  have hU_slice : (fun y ↦ unslabFun U_r y t) = fun y ↦ U_r (slabMk y tr) := funext hUr_at
  have hV_slice : (fun y ↦ unslabFun V_r y t) = fun y ↦ V_r (slabMk y tr) := funext hVr_at
  obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := hbox_r pr (by simpa [pr, space_slabMk] using hx_cl)
  have hFG_at := hFG_box (U_r pr) ⟨hu_lo, hu_hi⟩ (V_r pr) ⟨hv_lo, hv_hi⟩
  have hflux_eq_nhds :
      (fun y ↦ (unslabFun U_r y t * clampPhi Φ η B_v (unslabFun V_r y t)) •
        gradient (fun z ↦ unslabFun V_r z t) y) =ᶠ[𝓝 x]
      (fun y ↦ (unslabFun U_r y t * Φ (unslabFun V_r y t)) •
        gradient (fun z ↦ unslabFun V_r z t) y) := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    have hb_y := hbox_r (slabMk y tr) (by simpa [space_slabMk] using subset_closure hy)
    rw [hVr_at y, hPhi_box _ ⟨hb_y.2.2.1, hb_y.2.2.2⟩]
  have hdiv_clamp_eq :
      TauCeti.PDE.divVec (fun y ↦ (unslabFun U_r y t * Φ (unslabFun V_r y t)) •
        gradient (fun z ↦ unslabFun V_r z t) y) x =
      clampPhi Φ η B_v (V_r pr) *
          ⟪gradient (fun z ↦ U_r (slabMk z tr)) x, gradient (fun z ↦ V_r (slabMk z tr)) x⟫_ℝ +
        U_r pr * deriv (clampPhi Φ η B_v) (V_r pr) *
          ‖gradient (fun z ↦ V_r (slabMk z tr)) x‖ ^ 2 +
        U_r pr * clampPhi Φ η B_v (V_r pr) * Δ (fun z ↦ V_r (slabMk z tr)) x := by
    have hdiv_congr : TauCeti.PDE.divVec
        (fun y ↦ (unslabFun U_r y t * Φ (unslabFun V_r y t)) •
          gradient (fun z ↦ unslabFun V_r z t) y) x =
        TauCeti.PDE.divVec
        (fun y ↦ (unslabFun U_r y t * clampPhi Φ η B_v (unslabFun V_r y t)) •
          gradient (fun z ↦ unslabFun V_r z t) y) x :=
      divVec_congr_nhds hflux_eq_nhds.symm
    rw [hdiv_congr]
    simp only [hUr_at, hVr_at]
    exact divVec_chemotaxis_flux (hPhi3.of_le (by norm_num))
      ((U_r.contDiff_spatialSlice tr).of_le one_le_two) (V_r.contDiff_spatialSlice tr) x
  refine ⟨(hUr_dt_at x ht).congr_deriv ?_, (hVr_dt_at x ht).congr_deriv ?_⟩
  · rw [hdiv_clamp_eq, hU_slice, hUr_at x, hVr_at x, show slabMk x tr = pr from rfl, ← hFG_at.1]
    exact hpde_Ur
  · rw [hV_slice, hUr_at x, hVr_at x, show slabMk x tr = pr from rfl, ← hFG_at.2]
    exact hpde_Vr

private lemma parabolicC2_positiveTime_limit_on_slab {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {d₁ d₂ α B_u η B_v T r₀ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v)
    (hT : 0 < T) (hr₀_pos : 0 < r₀) (hr₀T : r₀ < T)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    (hPhi_box : ∀ s ∈ Icc η B_v, clampPhi Φ η B_v s = Φ s)
    (hFG_box : ∀ u ∈ Icc 0 B_u, ∀ v ∈ Icc η B_v,
      clampF f B_u η B_v u v = f u v ∧ clampG g B_u η B_v u v = g u v)
    {U_seq V_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT}
    (hsol : ∀ k, IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g (U_seq k) (V_seq k))
    (hbox : ∀ k, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
        0 ≤ U_seq k p ∧ U_seq k p ≤ B_u ∧ η ≤ V_seq k p ∧ V_seq k p ≤ B_v)
    {D_pair : ℕ → ℕ → ℝ} (hD_nn : ∀ k m, 0 ≤ D_pair k m)
    (hD_tend : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, D_pair k m ≤ ε)
    (hdiff : ∀ k m, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
        |U_seq k p - U_seq m p| ≤ D_pair k m ∧ |V_seq k p - V_seq m p| ≤ D_pair k m) :
    ∃ (U_r V_r : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T),
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T,
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
          Tendsto (fun k ↦ U_seq k (inclusion (slab_subset_slab hr₀_pos.le le_rfl) p)) atTop
            (𝓝 (U_r p)) ∧
          Tendsto (fun k ↦ V_seq k (inclusion (slab_subset_slab hr₀_pos.le le_rfl) p)) atTop
            (𝓝 (V_r p))) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T,
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
          0 ≤ U_r p ∧ U_r p ≤ B_u ∧ η ≤ V_r p ∧ V_r p ≤ B_v) ∧
      (∀ t : Icc r₀ T, ∀ x ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun z ↦ U_r (slabMk z t)) x) ν = 0 ∧
        inner ℝ (gradient (fun z ↦ V_r (slabMk z t)) x) ν = 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Ioo r₀ T,
        HasDerivAt (unslabFun U_r x)
          (d₁ * Δ (fun y ↦ unslabFun U_r y t) x -
            TauCeti.PDE.divVec
              (fun y ↦ (unslabFun U_r y t * Φ (unslabFun V_r y t)) •
                gradient (fun z ↦ unslabFun V_r z t) y) x +
            f (unslabFun U_r x t) (unslabFun V_r x t)) t ∧
        HasDerivAt (unslabFun V_r x)
          (d₂ * Δ (fun y ↦ unslabFun V_r y t) x - α * unslabFun V_r x t +
            g (unslabFun U_r x t) (unslabFun V_r x t)) t) := by
  let B_dom : ℝ := max B_u B_v
  have hBdom_nn : 0 ≤ B_dom := le_trans hBu.le (le_max_left _ _)
  obtain ⟨C_pos, canU, canV, hCpos, hLip, hPos⟩ :=
    exists_clamped_chemotaxis_positiveTime_schauder hn hΩ hd₁ hd₂ hΦ hf hg hf_nn hg_nn
      hBu hη hBv hBdom_nn
  have hdom_k : ∀ k, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        |U_seq k p| ≤ B_dom ∧ |V_seq k p| ≤ B_dom := fun k p hp ↦ by
    obtain ⟨hu0, huB, hv0, hvB⟩ := hbox k p hp
    exact ⟨(abs_of_nonneg hu0).trans_le (huB.trans (le_max_left _ _)),
      (abs_of_pos (hη.trans_le hv0)).trans_le (hvB.trans (le_max_right _ _))⟩
  let hu_bc_k := fun k ↦ hasSliceNeu_restrictL hr₀_pos.le le_rfl hr₀T (U_seq k)
    (fun t y hy ν hν ↦ ((hsol k).2.1 t y hy ν hν).1)
  let hv_bc_k := fun k ↦ hasSliceNeu_restrictL hr₀_pos.le le_rfl hr₀T (V_seq k)
    (fun t y hy ν hν ↦ ((hsol k).2.1 t y hy ν hν).2)
  obtain ⟨U_can, hUcan_def⟩ :
      ∃ f : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T,
        ∀ k, f k = canU hr₀T (restrictL hr₀_pos.le le_rfl hr₀T (U_seq k)) (hu_bc_k k) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨V_can, hVcan_def⟩ :
      ∃ f : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T,
        ∀ k, f k = canV hr₀T (restrictL hr₀_pos.le le_rfl hr₀T (V_seq k)) (hv_bc_k k) :=
    ⟨_, fun _ ↦ rfl⟩
  have hPos_k := fun k ↦ hPos hT hr₀_pos hr₀T (U_seq k) (V_seq k) (hsol k) (hdom_k k)
  have hU_M : ∀ k, ‖U_can k‖ ≤ C_pos * (1 + r₀ ^ (-64 : ℝ)) := fun k ↦
    (congrArg Norm.norm ((hUcan_def k).trans
      (congrArg (canU hr₀T (restrictL hr₀_pos.le le_rfl hr₀T (U_seq k)))
        (Subsingleton.elim _ _)))).trans_le (hPos_k k).2.1
  have hV_M : ∀ k, ‖V_can k‖ ≤ C_pos * (1 + r₀ ^ (-64 : ℝ)) := fun k ↦
    (congrArg Norm.norm ((hVcan_def k).trans
      (congrArg (canV hr₀T (restrictL hr₀_pos.le le_rfl hr₀T (V_seq k)))
        (Subsingleton.elim _ _)))).trans_le (hPos_k k).2.2
  have hcauchy_UV : CauchySeq (fun k ↦ valueL (U_can k)) ∧
      CauchySeq (fun k ↦ valueL (V_can k)) := by
    refine ⟨?_, ?_⟩
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hD_tend (ε / (2 * C_pos)) (div_pos hε (by positivity))
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      have hlip_km := (hLip hr₀T
        (restrictL hr₀_pos.le le_rfl hr₀T (U_seq k))
        (restrictL hr₀_pos.le le_rfl hr₀T (U_seq m))
        (hu_bc_k k) (hu_bc_k m) (hD_nn k m)
        fun p hp ↦ by
          rw [restrictL_apply, restrictL_apply]
          exact (hdiff k m _ (by simpa using hp)).1).1
      have hbd_ε : C_pos * D_pair k m < ε := calc
        C_pos * D_pair k m ≤ C_pos * (ε / (2 * C_pos)) :=
          mul_le_mul_of_nonneg_left (hN k hk m hm) hCpos.le
        _ = ε / 2 := by field_simp [hCpos.ne']
        _ < ε := half_lt_self hε
      rw [dist_eq_norm, ← map_sub, hUcan_def k, hUcan_def m]
      exact hlip_km.trans_lt hbd_ε
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hD_tend (ε / (2 * C_pos)) (div_pos hε (by positivity))
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      have hlip_vm := (hLip hr₀T
        (restrictL hr₀_pos.le le_rfl hr₀T (V_seq k))
        (restrictL hr₀_pos.le le_rfl hr₀T (V_seq m))
        (hv_bc_k k) (hv_bc_k m) (hD_nn k m)
        fun p hp ↦ by
          rw [restrictL_apply, restrictL_apply]
          exact (hdiff k m _ (by simpa using hp)).2).2
      have hbd_ε : C_pos * D_pair k m < ε := calc
        C_pos * D_pair k m ≤ C_pos * (ε / (2 * C_pos)) :=
          mul_le_mul_of_nonneg_left (hN k hk m hm) hCpos.le
        _ = ε / 2 := by field_simp [hCpos.ne']
        _ < ε := half_lt_self hε
      rw [dist_eq_norm, ← map_sub, hVcan_def k, hVcan_def m]
      exact hlip_vm.trans_lt hbd_ε
  obtain ⟨U_r, -, hU_val, hU_fd1, hU_fd2, hU_dt⟩ :=
    TauCeti.PDE.exists_parabolicC2_limit_of_uniform_bounded (by norm_num : (0 : ℝ≥0) < 1 / 2)
      hU_M hcauchy_UV.1
  obtain ⟨V_r, -, hV_val, hV_fd1, hV_fd2, hV_dt⟩ :=
    TauCeti.PDE.exists_parabolicC2_limit_of_uniform_bounded (by norm_num : (0 : ℝ≥0) < 1 / 2)
      hV_M hcauchy_UV.2
  have hcan_eq : ∀ k (p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T),
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        U_can k p = restrictL hr₀_pos.le le_rfl hr₀T (U_seq k) p ∧
        V_can k p = restrictL hr₀_pos.le le_rfl hr₀T (V_seq k) p := fun k p hp ↦ by
    rw [hUcan_def k, hVcan_def k]
    exact (hPos_k k).1 p hp
  have hpt_tend : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        Tendsto (fun k ↦ U_seq k (inclusion (slab_subset_slab hr₀_pos.le le_rfl) p)) atTop
          (𝓝 (U_r p)) ∧
        Tendsto (fun k ↦ V_seq k (inclusion (slab_subset_slab hr₀_pos.le le_rfl) p)) atTop
          (𝓝 (V_r p)) := fun p hp ↦ by
    have h1 : Tendsto (fun k ↦ U_can k p) atTop (𝓝 (U_r p)) :=
      ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto _).comp hU_val
    have h2 : Tendsto (fun k ↦ V_can k p) atTop (𝓝 (V_r p)) :=
      ((BoundedContinuousFunction.evalCLM ℝ p).continuous.tendsto _).comp hV_val
    refine ⟨h1.congr fun k ↦ ?_, h2.congr fun k ↦ ?_⟩
    · exact (hcan_eq k p hp).1.trans
        (restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (U_seq k) p)
    · exact (hcan_eq k p hp).2.trans
        (restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (V_seq k) p)
  have hbox_r : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T,
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        0 ≤ U_r p ∧ U_r p ≤ B_u ∧ η ≤ V_r p ∧ V_r p ≤ B_v := fun p hp ↦ by
    obtain ⟨htU, htV⟩ := hpt_tend p hp
    have hq_cl : (inclusion (slab_subset_slab hr₀_pos.le le_rfl) p : ParabolicSpaceTime _).space ∈
        closure Ω := hp
    exact ⟨ge_of_tendsto' htU fun k ↦ (hbox k _ hq_cl).1,
      le_of_tendsto' htU fun k ↦ (hbox k _ hq_cl).2.1,
      ge_of_tendsto' htV fun k ↦ (hbox k _ hq_cl).2.2.1,
      le_of_tendsto' htV fun k ↦ (hbox k _ hq_cl).2.2.2⟩
  have hjet_eq : ∀ k (t : Icc r₀ T) (x : EuclideanSpace ℝ (Fin n)), x ∈ closure Ω →
      gradient (fun z ↦ U_can k (slabMk z t)) x =
        gradient (fun z ↦ U_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x ∧
      Δ (fun z ↦ U_can k (slabMk z t)) x =
        Δ (fun z ↦ U_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x ∧
      gradient (fun z ↦ V_can k (slabMk z t)) x =
        gradient (fun z ↦ V_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x ∧
      Δ (fun z ↦ V_can k (slabMk z t)) x =
        Δ (fun z ↦ V_seq k (slabMk z ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩)) x := by
    intro k t x hx
    let t' : Icc 0 T := ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩
    have heqU : EqOn (fun z ↦ U_can k (slabMk z t)) (fun z ↦ U_seq k (slabMk z t')) Ω :=
      fun z hz ↦ ((hcan_eq k (slabMk z t)
        (by simpa [space_slabMk] using subset_closure hz)).1).trans
        ((restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (U_seq k)
          (slabMk z t)).trans
          (congrArg (U_seq k) (Subtype.ext (ParabolicSpaceTime.ext
            (by simp [space_slabMk]) (by simp [t'])))))
    have heqV : EqOn (fun z ↦ V_can k (slabMk z t)) (fun z ↦ V_seq k (slabMk z t')) Ω :=
      fun z hz ↦ ((hcan_eq k (slabMk z t)
        (by simpa [space_slabMk] using subset_closure hz)).2).trans
        ((restrictL_apply (ha := hr₀_pos.le) (hb := le_rfl) (hab' := hr₀T) (V_seq k)
          (slabMk z t)).trans
          (congrArg (V_seq k) (Subtype.ext (ParabolicSpaceTime.ext
            (by simp [space_slabMk]) (by simp [t'])))))
    obtain ⟨hgU, hlU⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ.isOpen heqU hx
      ((U_can k).contDiff_spatialSlice t).contDiffAt ((U_seq k).contDiff_spatialSlice t').contDiffAt
    obtain ⟨hgV, hlV⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ.isOpen heqV hx
      ((V_can k).contDiff_spatialSlice t).contDiffAt ((V_seq k).contDiff_spatialSlice t').contDiffAt
    exact ⟨hgU, hlU, hgV, hlV⟩
  have hbc_r : ∀ t : Icc r₀ T, ∀ x ∈ frontier Ω, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
      inner ℝ (gradient (fun z ↦ U_r (slabMk z t)) x) ν = 0 ∧
      inner ℝ (gradient (fun z ↦ V_r (slabMk z t)) x) ν = 0 := fun t x hx ν hν ↦ by
    let p : slab (E := EuclideanSpace ℝ (Fin n)) r₀ T := slabMk x t
    let t' : Icc 0 T := ⟨t.1, hr₀_pos.le.trans t.2.1, t.2.2⟩
    have hgr_eq : ∀ (W : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hr₀T),
        gradient (fun z ↦ W (slabMk z t)) x = (InnerProductSpace.toDual ℝ _).symm
          (spatialFDerivL W p) := fun W ↦ by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ x) = _
      rw [W.fderiv_eq t x]
    have htU : Tendsto (fun k ↦ inner ℝ (gradient (fun z ↦ U_can k (slabMk z t)) x) ν) atTop
        (𝓝 (inner ℝ (gradient (fun z ↦ U_r (slabMk z t)) x) ν)) := by
      simp only [hgr_eq]
      exact ((continuous_inner.comp (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (BoundedContinuousFunction.evalCLM ℝ p).continuous).prodMk continuous_const)).tendsto _
        ).comp hU_fd1
    have htV : Tendsto (fun k ↦ inner ℝ (gradient (fun z ↦ V_can k (slabMk z t)) x) ν) atTop
        (𝓝 (inner ℝ (gradient (fun z ↦ V_r (slabMk z t)) x) ν)) := by
      simp only [hgr_eq]
      exact ((continuous_inner.comp (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (BoundedContinuousFunction.evalCLM ℝ p).continuous).prodMk continuous_const)).tendsto _
        ).comp hV_fd1
    have h0U : ∀ k, inner ℝ (gradient (fun z ↦ U_can k (slabMk z t)) x) ν = 0 := fun k ↦ by
      rw [(hjet_eq k t x (frontier_subset_closure hx)).1]
      exact ((hsol k).2.1 t' x hx ν hν).1
    have h0V : ∀ k, inner ℝ (gradient (fun z ↦ V_can k (slabMk z t)) x) ν = 0 := fun k ↦ by
      rw [(hjet_eq k t x (frontier_subset_closure hx)).2.2.1]
      exact ((hsol k).2.1 t' x hx ν hν).2
    exact ⟨tendsto_nhds_unique htU (by simp only [h0U]; exact tendsto_const_nhds),
      tendsto_nhds_unique htV (by simp only [h0V]; exact tendsto_const_nhds)⟩
  exact ⟨U_r, V_r, hpt_tend, hbox_r, hbc_r,
    parabolicC2_positiveTime_limit_pde hΩ hBu hη hBv hT hr₀_pos hr₀T hΦ hf hg hf_nn hg_nn
      hPhi_box hFG_box hsol hcan_eq hjet_eq hU_val hU_fd1 hU_fd2 hU_dt
      hV_val hV_fd1 hV_fd2 hV_dt hbox_r⟩

private lemma assemble_positiveTime_classical_sol {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {d₁ d₂ α B_u η B_v δ' η₀ M_u : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η) (hδ'_pos : 0 < δ')
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    {u_ap v_ap : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (u₀_init v₀_init : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu₀_bd : ∀ x ∈ closure Ω, 0 ≤ u₀_init x ∧ u₀_init x ≤ M_u)
    (hv₀_bd : ∀ x ∈ closure Ω, η₀ ≤ v₀_init x)
    {ε_seq : ℕ → ℝ} (hε_le_inv : ∀ k, ε_seq k ≤ 1 / ((k : ℝ) + 2))
    (huap_c0 : ∀ k, ∀ x ∈ closure Ω, |u_ap k x - u₀_init x| ≤ ε_seq k)
    (hvap_c0 : ∀ k, ∀ x ∈ closure Ω, |v_ap k x - v₀_init x| ≤ ε_seq k)
    {U_seq V_seq : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hδ'_pos}
    (hinit_k : ∀ k, ∀ y ∈ closure Ω,
      U_seq k (slabMk y ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩) = u_ap k y ∧
      V_seq k (slabMk y ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩) = v_ap k y)
    {D_pair : ℕ → ℕ → ℝ}
    (hD_tend : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, D_pair k m ≤ ε)
    (hdiff_km : ∀ k m, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 δ',
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        |U_seq k p - U_seq m p| ≤ D_pair k m ∧ |V_seq k p - V_seq m p| ≤ D_pair k m)
    (hr_pos : ∀ m : ℕ, 0 < δ' / ((m : ℝ) + 2))
    (hr_lt : ∀ m : ℕ, δ' / ((m : ℝ) + 2) < δ')
    (U_lim V_lim : ∀ m : ℕ, ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ
      (hr_lt m))
    (hlim_tend : ∀ (m : ℕ) (p : slab (E := EuclideanSpace ℝ (Fin n)) (δ' / ((m : ℝ) + 2)) δ'),
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        Tendsto (fun k ↦ U_seq k (inclusion (slab_subset_slab (hr_pos m).le le_rfl) p)) atTop
          (𝓝 (U_lim m p)) ∧
        Tendsto (fun k ↦ V_seq k (inclusion (slab_subset_slab (hr_pos m).le le_rfl) p)) atTop
          (𝓝 (V_lim m p)))
    (hlim_box : ∀ (m : ℕ) (p : slab (E := EuclideanSpace ℝ (Fin n)) (δ' / ((m : ℝ) + 2)) δ'),
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        0 ≤ U_lim m p ∧ U_lim m p ≤ B_u ∧ η ≤ V_lim m p ∧ V_lim m p ≤ B_v)
    (hlim_bc : ∀ (m : ℕ) (t : Icc (δ' / ((m : ℝ) + 2)) δ'), ∀ x ∈ frontier Ω, ∀ ν,
      TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
        inner ℝ (gradient (fun z ↦ U_lim m (slabMk z t)) x) ν = 0 ∧
        inner ℝ (gradient (fun z ↦ V_lim m (slabMk z t)) x) ν = 0)
    (hlim_pde : ∀ (m : ℕ), ∀ x ∈ Ω, ∀ t ∈ Ioo (δ' / ((m : ℝ) + 2)) δ',
      HasDerivAt (unslabFun (U_lim m) x)
        (d₁ * Δ (fun y ↦ unslabFun (U_lim m) y t) x -
          TauCeti.PDE.divVec
            (fun y ↦ (unslabFun (U_lim m) y t * Φ (unslabFun (V_lim m) y t)) •
              gradient (fun z ↦ unslabFun (V_lim m) z t) y) x +
          f (unslabFun (U_lim m) x t) (unslabFun (V_lim m) x t)) t ∧
      HasDerivAt (unslabFun (V_lim m) x)
        (d₂ * Δ (fun y ↦ unslabFun (V_lim m) y t) x - α * unslabFun (V_lim m) x t +
          g (unslabFun (U_lim m) x t) (unslabFun (V_lim m) x t)) t) :
    ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀_init v₀_init u v δ' := by
  let r_seq : ℕ → ℝ := fun m ↦ δ' / ((m : ℝ) + 2)
  have hm_mem : ∀ {t : ℝ}, t ∈ Ioo 0 δ' → t ∈ Ioo (r_seq (Nat.floor (δ' / t))) δ' :=
    fun {t} ht ↦ by
      refine ⟨?_, ht.2⟩
      dsimp only [r_seq]
      rw [div_lt_iff₀ (by positivity)]
      have hlt2 : δ' / t < (Nat.floor (δ' / t) : ℝ) + 2 := by
        linarith [Nat.lt_floor_add_one (δ' / t)]
      have hmul := mul_lt_mul_of_pos_right hlt2 ht.1
      rwa [div_mul_cancel₀ _ ht.1.ne', mul_comm] at hmul
  let u_out : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if ht : t ∈ Ioo 0 δ' then
      U_lim (Nat.floor (δ' / t)) (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht)⟩)
    else u₀_init x
  let v_out : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if ht : t ∈ Ioo 0 δ' then
      V_lim (Nat.floor (δ' / t)) (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht)⟩)
    else v₀_init x
  have hu_eq_m : ∀ m, ∀ x ∈ closure Ω, ∀ t (ht : t ∈ Ioo (r_seq m) δ'),
      u_out x t = U_lim m (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) ∧
      v_out x t = V_lim m (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) := by
    intro m x hx t ht
    have ht0 : t ∈ Ioo 0 δ' := ⟨(hr_pos m).trans ht.1, ht.2⟩
    dsimp only [u_out, v_out]
    rw [dite_eq_left ht0, dite_eq_left ht0]
    let m' := Nat.floor (δ' / t)
    have ht1 := hlim_tend m' (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht0)⟩)
      (by simpa [space_slabMk] using hx)
    have ht2 := hlim_tend m (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩)
      (by simpa [space_slabMk] using hx)
    have hincl : inclusion (slab_subset_slab (hr_pos m').le le_rfl)
        (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht0)⟩) =
        inclusion (slab_subset_slab (hr_pos m).le le_rfl)
        (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) :=
      Subtype.ext (ParabolicSpaceTime.ext (by simp [space_slabMk]) (by simp))
    exact ⟨tendsto_nhds_unique (ht1.1.congr fun k ↦ congrArg (U_seq k) hincl) ht2.1,
      tendsto_nhds_unique (ht1.2.congr fun k ↦ congrArg (V_seq k) hincl) ht2.2⟩
  have h0_not : ¬ ((0 : ℝ) ∈ Ioo 0 δ') := fun h ↦ lt_irrefl 0 h.1
  have hunif_c0 : TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ unslabFun (U_seq k) p.1 p.2)
      (Function.uncurry u_out) atTop (closure Ω ×ˢ Ico 0 δ') ∧
      TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ unslabFun (V_seq k) p.1 p.2)
      (Function.uncurry v_out) atTop (closure Ω ×ˢ Ico 0 δ') := by
    have hpt_all : ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 δ',
        Tendsto (fun k ↦ unslabFun (U_seq k) x t) atTop (𝓝 (u_out x t)) ∧
        Tendsto (fun k ↦ unslabFun (V_seq k) x t) atTop (𝓝 (v_out x t)) := by
      intro x hx t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · dsimp only [u_out, v_out]
        rw [dite_eq_right h0_not, dite_eq_right h0_not]
        refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        · refine ⟨Nat.ceil (1 / ε), fun k hk ↦ ?_⟩
          obtain ⟨hU_ev, -, -, -, -, -⟩ := unslabFun_properties (U_seq k)
          rw [hU_ev x (left_mem_Icc.mpr hδ'_pos.le), (hinit_k k x hx).1, Real.dist_eq]
          have hlt : ε_seq k < ε := calc
            ε_seq k ≤ 1 / ((k : ℝ) + 2) := hε_le_inv k
            _ < 1 / (1 / ε) := by
              rw [one_div_lt_one_div (by positivity) (by positivity)]
              calc 1 / ε ≤ Nat.ceil (1 / ε) := Nat.le_ceil _
                _ ≤ k := by exact_mod_cast hk
                _ < (k : ℝ) + 2 := by linarith
            _ = ε := one_div_one_div ε
          exact (huap_c0 k x hx).trans_lt hlt
        · refine ⟨Nat.ceil (1 / ε), fun k hk ↦ ?_⟩
          obtain ⟨hV_ev, -, -, -, -, -⟩ := unslabFun_properties (V_seq k)
          rw [hV_ev x (left_mem_Icc.mpr hδ'_pos.le), (hinit_k k x hx).2, Real.dist_eq]
          have hlt : ε_seq k < ε := calc
            ε_seq k ≤ 1 / ((k : ℝ) + 2) := hε_le_inv k
            _ < 1 / (1 / ε) := by
              rw [one_div_lt_one_div (by positivity) (by positivity)]
              calc 1 / ε ≤ Nat.ceil (1 / ε) := Nat.le_ceil _
                _ ≤ k := by exact_mod_cast hk
                _ < (k : ℝ) + 2 := by linarith
            _ = ε := one_div_one_div ε
          exact (hvap_c0 k x hx).trans_lt hlt
      · have ht_oo : t ∈ Ioo 0 δ' := ⟨ht_pos, ht.2⟩
        let m' := Nat.floor (δ' / t)
        dsimp only [u_out, v_out]
        rw [dite_eq_left ht_oo, dite_eq_left ht_oo]
        have ht_m := hlim_tend m' (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht_oo)⟩)
          (by simpa [space_slabMk] using hx)
        refine ⟨ht_m.1.congr fun k ↦ ?_, ht_m.2.congr fun k ↦ ?_⟩
        · obtain ⟨hU_ev, -, -, -, -, -⟩ := unslabFun_properties (U_seq k)
          rw [hU_ev x ⟨ht_pos.le, ht.2.le⟩]
          exact congrArg (U_seq k) (Subtype.ext (ParabolicSpaceTime.ext
            (by simp [space_slabMk]) (by simp)))
        · obtain ⟨hV_ev, -, -, -, -, -⟩ := unslabFun_properties (V_seq k)
          rw [hV_ev x ⟨ht_pos.le, ht.2.le⟩]
          exact congrArg (V_seq k) (Subtype.ext (ParabolicSpaceTime.ext
            (by simp [space_slabMk]) (by simp)))
    have hunif_of : ∀ {W : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n))
        ℝ hδ'_pos} {w_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        (∀ x ∈ closure Ω, ∀ t ∈ Ico 0 δ',
          Tendsto (fun k ↦ unslabFun (W k) x t) atTop (𝓝 (w_lim x t))) →
        (∀ k m, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 δ',
          (p : ParabolicSpaceTime _).space ∈ closure Ω → |W k p - W m p| ≤ D_pair k m) →
        TendstoUniformlyOn (fun k ↦ Function.uncurry (unslabFun (W k)))
          (Function.uncurry w_lim) atTop (closure Ω ×ˢ Ico 0 δ') :=
      fun {W w_lim} hpt_w hd_w ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hD_tend (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop N] with k hk p ⟨hx, ht⟩
      have ht_cc : p.2 ∈ Icc 0 δ' := Ico_subset_Icc_self ht
      rw [Real.dist_eq, abs_sub_comm]
      have hbd_m : ∀ m ≥ N, |unslabFun (W k) p.1 p.2 - unslabFun (W m) p.1 p.2| ≤ ε / 2 :=
        fun m hm ↦ by
          obtain ⟨hWk_ev, -, -, -, -, -⟩ := unslabFun_properties (W k)
          obtain ⟨hWm_ev, -, -, -, -, -⟩ := unslabFun_properties (W m)
          rw [hWk_ev p.1 ht_cc, hWm_ev p.1 ht_cc]
          exact (hd_w k m (slabMk p.1 ⟨p.2, ht_cc⟩)
            (by simpa [space_slabMk] using hx)).trans (hN k hk m hm)
      exact (le_of_tendsto (((continuous_const.sub continuous_id).abs.tendsto _).comp
        (hpt_w p.1 hx p.2 ht)) ((eventually_ge_atTop N).mono hbd_m)).trans_lt (half_lt_self hε)
    exact ⟨hunif_of (fun x hx t ht ↦ (hpt_all x hx t ht).1)
        (fun k m p hp ↦ (hdiff_km k m p hp).1),
      hunif_of (fun x hx t ht ↦ (hpt_all x hx t ht).2)
        (fun k m p hp ↦ (hdiff_km k m p hp).2)⟩
  have hslice_fixed : ∀ {t : ℝ} (ht : t ∈ Ioo 0 δ'),
      (fun y ↦ u_out y t) =
        (fun y ↦ U_lim (Nat.floor (δ' / t)) (slabMk y ⟨t, Ioo_subset_Icc_self (hm_mem ht)⟩)) ∧
      (fun y ↦ v_out y t) =
        (fun y ↦ V_lim (Nat.floor (δ' / t)) (slabMk y ⟨t, Ioo_subset_Icc_self (hm_mem ht)⟩)) :=
    fun ht ↦ ⟨funext fun _ ↦ dite_eq_left ht, funext fun _ ↦ dite_eq_left ht⟩
  have hjet_out_m : ∀ m, ∀ p ∈ closure Ω ×ˢ Ioo (r_seq m) δ',
      gradient (fun y ↦ u_out y p.2) p.1 = gradient (fun y ↦ unslabFun (U_lim m) y p.2) p.1 ∧
      Δ (fun y ↦ u_out y p.2) p.1 = Δ (fun y ↦ unslabFun (U_lim m) y p.2) p.1 ∧
      gradient (fun y ↦ v_out y p.2) p.1 = gradient (fun y ↦ unslabFun (V_lim m) y p.2) p.1 ∧
      Δ (fun y ↦ v_out y p.2) p.1 = Δ (fun y ↦ unslabFun (V_lim m) y p.2) p.1 := by
    intro m p ⟨hx, ht⟩
    have ht0 : p.2 ∈ Ioo 0 δ' := ⟨(hr_pos m).trans ht.1, ht.2⟩
    obtain ⟨hUm_ev, -, hUm_cd2, -, -, -⟩ := unslabFun_properties (U_lim m)
    obtain ⟨hVm_ev, -, hVm_cd2, -, -, -⟩ := unslabFun_properties (V_lim m)
    have heqU : EqOn (fun y ↦ u_out y p.2) (fun y ↦ unslabFun (U_lim m) y p.2) Ω := fun y hy ↦
      ((hu_eq_m m y (subset_closure hy) p.2 ht).1).trans (hUm_ev y (Ioo_subset_Icc_self ht)).symm
    have heqV : EqOn (fun y ↦ v_out y p.2) (fun y ↦ unslabFun (V_lim m) y p.2) Ω := fun y hy ↦
      ((hu_eq_m m y (subset_closure hy) p.2 ht).2).trans (hVm_ev y (Ioo_subset_Icc_self ht)).symm
    have hcdU : ContDiffAt ℝ 2 (fun y ↦ u_out y p.2) p.1 := by
      rw [(hslice_fixed ht0).1]; exact ((U_lim _).contDiff_spatialSlice _).contDiffAt
    have hcdV : ContDiffAt ℝ 2 (fun y ↦ v_out y p.2) p.1 := by
      rw [(hslice_fixed ht0).2]; exact ((V_lim _).contDiff_spatialSlice _).contDiffAt
    obtain ⟨hgU, hlU⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ heqU hx hcdU
      (hUm_cd2 (Ioo_subset_Icc_self ht)).contDiffAt
    obtain ⟨hgV, hlV⟩ := gradient_And_laplacian_eq_on_closure_of_eqOn_open hΩ heqV hx hcdV
      (hVm_cd2 (Ioo_subset_Icc_self ht)).contDiffAt
    exact ⟨hgU, hlU, hgV, hlV⟩
  have hcont_on_Ioo : ∀ {β : Type} [TopologicalSpace β] {F : EuclideanSpace ℝ (Fin n) × ℝ → β},
      (∀ m, ContinuousOn F (closure Ω ×ˢ Ioo (r_seq m) δ')) →
      ContinuousOn F (closure Ω ×ˢ Ioo 0 δ') := fun {β _ F} hF p ⟨hx, ht⟩ ↦ by
    let m := Nat.floor (δ' / p.2)
    have htm := hm_mem ht
    exact (hF m p ⟨hx, htm⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨univ ×ˢ Ioo (r_seq m) δ', isOpen_univ.prod isOpen_Ioo, ⟨trivial, htm⟩,
        fun q hq ↦ ⟨hq.2.1, hq.1.2⟩⟩)
  refine ⟨u_out, v_out, hδ'_pos,
    fun _ _ ↦ dite_eq_right h0_not,
    fun _ _ ↦ dite_eq_right h0_not,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    hunif_c0.1.continuousOn ((Eventually.of_forall (f := atTop) fun k ↦
      (unslabFun_properties (U_seq k)).2.1.continuousOn).frequently),
    hunif_c0.2.continuousOn ((Eventually.of_forall (f := atTop) fun k ↦
      (unslabFun_properties (V_seq k)).2.1.continuousOn).frequently),
    fun t ht _ _ ↦ ⟨by rw [(hslice_fixed ht).1]
                       exact ((U_lim _).contDiff_spatialSlice _).contDiffAt,
      by rw [(hslice_fixed ht).2]; exact ((V_lim _).contDiff_spatialSlice _).contDiffAt⟩,
    hcont_on_Ioo fun m ↦ ((unslabFun_properties (U_lim m)).2.2.2.1.mono
      (prod_mono (subset_univ _) Ioo_subset_Icc_self)).congr fun p hp ↦ (hjet_out_m m p hp).1,
    hcont_on_Ioo fun m ↦ ((unslabFun_properties (V_lim m)).2.2.2.1.mono
      (prod_mono (subset_univ _) Ioo_subset_Icc_self)).congr fun p hp ↦
        (hjet_out_m m p hp).2.2.1,
    hcont_on_Ioo fun m ↦ ((unslabFun_properties (U_lim m)).2.2.2.2.1.mono
      (prod_mono (subset_univ _) Ioo_subset_Icc_self)).congr fun p hp ↦ (hjet_out_m m p hp).2.1,
    hcont_on_Ioo fun m ↦ ((unslabFun_properties (V_lim m)).2.2.2.2.1.mono
      (prod_mono (subset_univ _) Ioo_subset_Icc_self)).congr fun p hp ↦
        (hjet_out_m m p hp).2.2.2,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ν hν ↦ ?_⟩
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · dsimp only [u_out]; rw [dite_eq_right h0_not]; exact (hu₀_bd x hx).1
    · have ht_oo : t ∈ Ioo 0 δ' := ⟨ht_pos, ht.2⟩
      dsimp only [u_out]; rw [dite_eq_left ht_oo]
      exact (hlim_box (Nat.floor (δ' / t))
        (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht_oo)⟩)
        (by simpa [space_slabMk] using hx)).1
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · dsimp only [v_out]; rw [dite_eq_right h0_not]; exact hη₀.trans_le (hv₀_bd x hx)
    · have ht_oo : t ∈ Ioo 0 δ' := ⟨ht_pos, ht.2⟩
      dsimp only [v_out]; rw [dite_eq_left ht_oo]
      exact hη.trans_le (hlim_box (Nat.floor (δ' / t))
        (slabMk x ⟨t, Ioo_subset_Icc_self (hm_mem ht_oo)⟩)
        (by simpa [space_slabMk] using hx)).2.2.1
  · let m := Nat.floor (δ' / t)
    have htm := hm_mem ht
    obtain ⟨hUm_ev, -, -, -, -, -⟩ := unslabFun_properties (U_lim m)
    obtain ⟨hVm_ev, -, -, -, -, -⟩ := unslabFun_properties (V_lim m)
    have hevU : u_out x =ᶠ[𝓝 t] unslabFun (U_lim m) x := by
      filter_upwards [Ioo_mem_nhds htm.1 htm.2] with s hs
      exact ((hu_eq_m m x (subset_closure hx) s hs).1).trans
        (hUm_ev x (Ioo_subset_Icc_self hs)).symm
    have hdiv_eq :
        TauCeti.PDE.divVec (fun y ↦ (unslabFun (U_lim m) y t * Φ (unslabFun (V_lim m) y t)) •
          gradient (fun z ↦ unslabFun (V_lim m) z t) y) x =
        TauCeti.PDE.divVec (fun y ↦ (u_out y t * Φ (v_out y t)) •
          gradient (fun z ↦ v_out z t) y) x := by
      have hfl : (fun y ↦ (unslabFun (U_lim m) y t * Φ (unslabFun (V_lim m) y t)) •
          gradient (fun z ↦ unslabFun (V_lim m) z t) y) =ᶠ[𝓝 x]
          (fun y ↦ (u_out y t * Φ (v_out y t)) • gradient (fun z ↦ v_out z t) y) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        rw [(hu_eq_m m y (subset_closure hy) t htm).1, (hu_eq_m m y (subset_closure hy) t htm).2,
          hUm_ev y (Ioo_subset_Icc_self htm), hVm_ev y (Ioo_subset_Icc_self htm),
          (hjet_out_m m (y, t) ⟨subset_closure hy, htm⟩).2.2.1]
      exact divVec_congr_nhds hfl
    refine (((hlim_pde m x hx t htm).1).congr_of_eventuallyEq hevU).congr_deriv ?_
    rw [← (hjet_out_m m (x, t) ⟨subset_closure hx, htm⟩).2.1, hdiv_eq,
      (hu_eq_m m x (subset_closure hx) t htm).1, (hu_eq_m m x (subset_closure hx) t htm).2,
      hUm_ev x (Ioo_subset_Icc_self htm), hVm_ev x (Ioo_subset_Icc_self htm)]
  · let m := Nat.floor (δ' / t)
    have htm := hm_mem ht
    obtain ⟨hUm_ev, -, -, -, -, -⟩ := unslabFun_properties (U_lim m)
    obtain ⟨hVm_ev, -, -, -, -, -⟩ := unslabFun_properties (V_lim m)
    have hevV : v_out x =ᶠ[𝓝 t] unslabFun (V_lim m) x := by
      filter_upwards [Ioo_mem_nhds htm.1 htm.2] with s hs
      exact ((hu_eq_m m x (subset_closure hx) s hs).2).trans
        (hVm_ev x (Ioo_subset_Icc_self hs)).symm
    refine (((hlim_pde m x hx t htm).2).congr_of_eventuallyEq hevV).congr_deriv ?_
    rw [← (hjet_out_m m (x, t) ⟨subset_closure hx, htm⟩).2.2.2,
      (hu_eq_m m x (subset_closure hx) t htm).1, (hu_eq_m m x (subset_closure hx) t htm).2,
      hUm_ev x (Ioo_subset_Icc_self htm), hVm_ev x (Ioo_subset_Icc_self htm)]
  · let m := Nat.floor (δ' / t)
    have htm := hm_mem ht
    rw [(hslice_fixed ht).1, (hslice_fixed ht).2]
    exact hlim_bc m ⟨t, Ioo_subset_Icc_self htm⟩ x hx ν hν

/-- **Ball-uniform local classical existence for quasilinear parabolic chemotaxis on smooth
connected domains** (`q > n`, `0 ≤ α`): given initial bounds `(M_u, η₀, M_v, R_w1q)` with
`0 ≤ M_u`, `0 < η₀ ≤ M_v`, `0 ≤ R_w1q`, there exists a strictly positive horizon `δ' > 0`
depending ONLY on `(n, Ω, d₁, d₂, α, q, Φ, f, g, M_u, η₀, M_v, R_w1q)` such that every initial
pair `(u₀, v₀)` in that ball admits a classical solution `(u, v)` on `[0, δ')`. -/
theorem exists_local_classical_chemotaxis_connected_nonneg {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {M_u η₀ M_v R_w1q : ℝ} (hMu : 0 ≤ M_u) (hη₀ : 0 < η₀) (hMv : η₀ ≤ M_v)
    (hRw1q : 0 ≤ R_w1q) :
    ∃ δ' > 0,
      ∀ {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u₀ (closure Ω) →
        (∀ x ∈ closure Ω, 0 ≤ u₀ x ∧ u₀ x ≤ M_u) →
        ContinuousOn v₀ (closure Ω) →
        (∀ x ∈ closure Ω, η₀ ≤ v₀ x ∧ v₀ x ≤ M_v) →
        domainW1pENorm Ω (ENNReal.ofReal q) v₀ ≤ ENNReal.ofReal R_w1q →
        ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v δ' := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq1_e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq1
  obtain ⟨B_u, η, B_v, δ₀, M_w1q, hBu, hη, hBv, hδ₀_pos, -, hMw1q_pos, hPhi_box, hFG_box, hBox⟩ :=
    exists_uniform_clamped_horizon_and_box hn hΩ hd₁ hd₂ hα_nn hq hΦ hf hg hf_nn hg_nn
      (M_u := M_u + 1) (η₀ := η₀ / 2) (M_v := M_v + 1) (R_w1q := R_w1q + 1)
      (by linarith) (half_pos hη₀) (by linarith) (by linarith)
  obtain ⟨δ_stab, C_stab, hδs_pos, -, hCs_pos, hStab⟩ :=
    clamped_chemotaxis_slab_diff_stability hn hΩ hd₁ hd₂ hα_nn hq hBu hη hBv hBu.le hMw1q_pos.le
      hΦ hf hg hf_nn hg_nn
  let δ' : ℝ := min δ₀ δ_stab
  have hδ'_pos : 0 < δ' := lt_min hδ₀_pos hδs_pos
  refine ⟨δ', hδ'_pos, fun {u₀ v₀} hu₀_cont hu₀_bd hv₀_cont hv₀_bd hv₀_w1q_le ↦ ?_⟩
  have hv₀_mem : MemDomainW1p Ω (ENNReal.ofReal q) v₀ :=
    domainW1pENorm_lt_top_iff.mp (hv₀_w1q_le.trans_lt ENNReal.ofReal_lt_top)
  let ε_seq : ℕ → ℝ := fun k ↦ min (η₀ / 2) 1 / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε_seq k := fun k ↦
    div_pos (lt_min (half_pos hη₀) zero_lt_one) (by positivity)
  have hε_le : ∀ k, ε_seq k ≤ min (η₀ / 2) 1 := fun k ↦
    div_le_self (le_min (half_pos hη₀).le zero_le_one) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_le_inv : ∀ k, ε_seq k ≤ 1 / ((k : ℝ) + 2) := fun k ↦
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  choose u_ap huap_cd huap_cs huap_bc huap_nn huap_c0 using fun k ↦
    exists_smooth_neumann_approx_c0 hn hΩb hu₀_cont (fun x hx ↦ (hu₀_bd x hx).1) (hε_pos k)
  choose v_ap hvap_cd hvap_cs hvap_bc hvap_c0 hvap_w1q using fun k ↦
    exists_smooth_neumann_approx_c0_w1q hn hΩb hq hv₀_cont hv₀_mem (hε_pos k)
  let u_ck := fun k ↦ ckHolder2OfSmoothCompactSupport (huap_cd k) (huap_cs k)
  let v_ck := fun k ↦ ckHolder2OfSmoothCompactSupport (hvap_cd k) (hvap_cs k)
  have hball_k : ∀ k,
      (∀ x ∈ closure Ω, (u_ck k) x ≤ M_u + 1 ∧ η₀ / 2 ≤ (v_ck k) x ∧ (v_ck k) x ≤ M_v + 1) ∧
      domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ (v_ck k) x) ≤ ENNReal.ofReal (R_w1q + 1) := by
    intro k
    have hε1 : ε_seq k ≤ 1 := (hε_le k).trans (min_le_right _ _)
    have hεη : ε_seq k ≤ η₀ / 2 := (hε_le k).trans (min_le_left _ _)
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [u_ck, v_ck, coe_ckHolder2OfSmoothCompactSupport]
      exact ⟨by linarith [hε1, (hu₀_bd x hx).2, (abs_le.mp (huap_c0 k x hx)).2],
        by linarith [hεη, (hv₀_bd x hx).1, (abs_le.mp (hvap_c0 k x hx)).1],
        by linarith [hε1, (hv₀_bd x hx).2, (abs_le.mp (hvap_c0 k x hx)).2]⟩
    · simp only [v_ck, coe_ckHolder2OfSmoothCompactSupport]
      have hrew : (fun x ↦ v_ap k x) = fun x ↦ (v_ap k x - v₀ x) + v₀ x :=
        funext fun _ ↦ (sub_add_cancel _ _).symm
      rw [hrew]
      calc domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ (v_ap k x - v₀ x) + v₀ x)
          ≤ domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v_ap k x - v₀ x) +
              domainW1pENorm Ω (ENNReal.ofReal q) v₀ :=
            domainW1pENorm_add_le_of_open hΩ.isOpen hq1_e _ _
        _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal R_w1q :=
            add_le_add ((hvap_w1q k).trans (ENNReal.ofReal_le_ofReal hε1)) hv₀_w1q_le
        _ = ENNReal.ofReal (R_w1q + 1) := by
            rw [← ENNReal.ofReal_add zero_le_one hRw1q, add_comm]
  have hsol_ex : ∀ k, ∃ U V : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ
      hδ'_pos, IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U V ∧
      ∀ y ∈ closure Ω,
        U (slabMk y ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩) = u_ck k y ∧
        V (slabMk y ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩) = v_ck k y := fun k ↦ by
    refine exists_clamped_chemotaxis_sol_of_domain_bound hn hΩb hd₁ hd₂ hα_nn hΦ hf hg hf_nn hg_nn
      hBu hη hBv (u_ck k) (v_ck k)
      (fun y hy ↦ by simp only [u_ck, coe_ckHolder2OfSmoothCompactSupport]; exact huap_nn k y hy)
      (fun y hy ν hν ↦ by
        simp only [u_ck, coe_ckHolder2OfSmoothCompactSupport]; exact huap_bc k y hy ν hν)
      (fun y hy ν hν ↦ by
        simp only [v_ck, coe_ckHolder2OfSmoothCompactSupport]; exact hvap_bc k y hy ν hν)
      hδ'_pos (le_trans hBu.le (le_max_left B_u B_v)) fun {T₁} hT₁ hT₁_le U V hcl hinit ↦ ?_
    have hae0 : (fun x ↦ V (slabMk x ⟨0, left_mem_Icc.mpr hT₁.le⟩)) =ᵐ[volume.restrict Ω]
        fun x ↦ v_ck k x := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      exact (hinit x (subset_closure hx)).2
    have hbox_T₁ := (hBox hT₁ (hT₁_le.trans (min_le_left _ _)) U V hcl
      (fun x hx ↦ by rw [(hinit x hx).1, (hinit x hx).2]; exact (hball_k k).1 x hx)
      (by rw [domainW1pENorm_congr_ae hΩ.isOpen hae0]; exact (hball_k k).2)).1
    intro p hp
    obtain ⟨hu0, huB, hv0, hvB⟩ := hbox_T₁ p hp
    exact ⟨(abs_of_nonneg hu0).trans_le (huB.trans (le_max_left _ _)),
      (abs_of_pos (hη.trans_le hv0)).trans_le (hvB.trans (le_max_right _ _))⟩
  choose U_seq V_seq hsol_k hinit_k using hsol_ex
  have hbox_all : ∀ k,
      (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 δ',
        (p : ParabolicSpaceTime _).space ∈ closure Ω →
          0 ≤ U_seq k p ∧ U_seq k p ≤ B_u ∧ η ≤ V_seq k p ∧ V_seq k p ≤ B_v) ∧
      (∀ t ∈ Ioc 0 δ',
        ‖PaperLib.Analysis.NonlinearParabolicRegularity.continuousOnClosureVecToLp
            Ω (ENNReal.ofReal q) (gradient (fun y ↦ unslabFun (V_seq k) y t))‖ ≤
          M_w1q) := fun k ↦ by
    have hae0 : (fun x ↦ V_seq k (slabMk x ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩)) =ᵐ[volume.restrict Ω]
        fun x ↦ v_ck k x := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      exact (hinit_k k x (subset_closure hx)).2
    have hb := hBox hδ'_pos (min_le_left _ _) (U_seq k) (V_seq k) (hsol_k k)
      (fun x hx ↦ by rw [(hinit_k k x hx).1, (hinit_k k x hx).2]; exact (hball_k k).1 x hx)
      (by rw [domainW1pENorm_congr_ae hΩ.isOpen hae0]; exact (hball_k k).2)
    exact ⟨hb.1, hb.2.2⟩
  let D_pair : ℕ → ℕ → ℝ := fun k m ↦ C_stab * (ε_seq k + ε_seq m)
  have hD_nn : ∀ k m, 0 ≤ D_pair k m := fun k m ↦ by dsimp [D_pair]; positivity
  have hD_tend : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ m ≥ N, D_pair k m ≤ ε := by
    intro ε hε
    let N : ℕ := Nat.ceil (2 * C_stab / ε)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have h_each : ∀ j ≥ N, ε_seq j ≤ ε / (2 * C_stab) := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have h2 : 2 * C_stab / ε < (j : ℝ) + 2 := calc
        2 * C_stab / ε ≤ N := Nat.le_ceil _
        _ ≤ j := by exact_mod_cast hj
        _ < (j : ℝ) + 2 := by linarith
      have h3 : 1 / ((j : ℝ) + 2) ≤ ε / (2 * C_stab) := by
        rw [one_div, le_div_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp h2
        rw [inv_mul_le_iff₀ hj_pos]; linarith
      exact (hε_le_inv j).trans h3
    calc D_pair k m = C_stab * (ε_seq k + ε_seq m) := rfl
      _ ≤ C_stab * (ε / (2 * C_stab) + ε / (2 * C_stab)) :=
          mul_le_mul_of_nonneg_left (add_le_add (h_each k hk) (h_each m hm)) hCs_pos.le
      _ = ε := by field_simp [hCs_pos.ne']; ring
  have hdiff_km : ∀ k m, ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 δ',
      (p : ParabolicSpaceTime _).space ∈ closure Ω →
        |U_seq k p - U_seq m p| ≤ D_pair k m ∧ |V_seq k p - V_seq m p| ≤ D_pair k m := by
    intro k m
    have hae_sub : (fun x ↦ V_seq k (slabMk x ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩) -
        V_seq m (slabMk x ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩)) =ᵐ[volume.restrict Ω]
        fun x ↦ (v_ap k x - v₀ x) - (v_ap m x - v₀ x) := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      rw [(hinit_k k x (subset_closure hx)).2, (hinit_k m x (subset_closure hx)).2]
      simp only [v_ck, coe_ckHolder2OfSmoothCompactSupport]; ring
    have hinit_w1q : domainW1pENorm Ω (ENNReal.ofReal q)
        (fun x ↦ V_seq k (slabMk x ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩) -
          V_seq m (slabMk x ⟨0, left_mem_Icc.mpr hδ'_pos.le⟩)) ≤
        ENNReal.ofReal (ε_seq k + ε_seq m) := by
      rw [domainW1pENorm_congr_ae hΩ.isOpen hae_sub]
      calc domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ (v_ap k x - v₀ x) - (v_ap m x - v₀ x))
          ≤ domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v_ap k x - v₀ x) +
              domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v_ap m x - v₀ x) :=
            domainW1pENorm_sub_le_of_open hΩ.isOpen hq1_e _ _
        _ ≤ ENNReal.ofReal (ε_seq k) + ENNReal.ofReal (ε_seq m) :=
            add_le_add (hvap_w1q k) (hvap_w1q m)
        _ = ENNReal.ofReal (ε_seq k + ε_seq m) :=
            (ENNReal.ofReal_add (hε_pos k).le (hε_pos m).le).symm
    exact (hStab hδ'_pos (min_le_right _ _) (add_nonneg (hε_pos k).le (hε_pos m).le)
      (U_seq k) (V_seq k) (U_seq m) (V_seq m) (hsol_k k) (hsol_k m)
      (fun p hp ↦ (abs_of_nonneg ((hbox_all m).1 p hp).1).trans_le ((hbox_all m).1 p hp).2.1)
      (fun t ht ↦ ⟨(hbox_all k).2 t ht, (hbox_all m).2 t ht⟩)
      (fun x hx ↦ by
        rw [(hinit_k k x hx).1, (hinit_k m x hx).1, (hinit_k k x hx).2, (hinit_k m x hx).2]
        simp only [u_ck, v_ck, coe_ckHolder2OfSmoothCompactSupport]
        have hu_d : |u_ap k x - u_ap m x| ≤ ε_seq k + ε_seq m := by
          have h1 := abs_sub_le (u_ap k x) (u₀ x) (u_ap m x)
          rw [abs_sub_comm (u₀ x)] at h1
          linarith only [h1, huap_c0 k x hx, huap_c0 m x hx]
        have hv_d : |v_ap k x - v_ap m x| ≤ ε_seq k + ε_seq m := by
          have h1 := abs_sub_le (v_ap k x) (v₀ x) (v_ap m x)
          rw [abs_sub_comm (v₀ x)] at h1
          linarith only [h1, hvap_c0 k x hx, hvap_c0 m x hx]
        exact ⟨hu_d, hv_d⟩)
      hinit_w1q).1
  have hr_pos : ∀ m : ℕ, 0 < δ' / ((m : ℝ) + 2) := fun m ↦ div_pos hδ'_pos (by positivity)
  have hr_lt : ∀ m : ℕ, δ' / ((m : ℝ) + 2) < δ' := fun m ↦
    div_lt_self hδ'_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  choose U_lim V_lim hlim_tend hlim_box hlim_bc hlim_pde using fun m ↦
    parabolicC2_positiveTime_limit_on_slab hn hΩb hd₁ hd₂ hBu hη hBv hδ'_pos (hr_pos m) (hr_lt m)
      hΦ hf hg hf_nn hg_nn hPhi_box hFG_box hsol_k (fun k ↦ (hbox_all k).1) hD_nn hD_tend hdiff_km
  exact assemble_positiveTime_classical_sol hΩ.isOpen hη₀ hη hδ'_pos
    u₀ v₀ hu₀_bd (fun x hx ↦ (hv₀_bd x hx).1) hε_le_inv huap_c0 hvap_c0
    (fun k y hy ↦ by
      simpa only [u_ck, v_ck, coe_ckHolder2OfSmoothCompactSupport] using hinit_k k y hy)
    hD_tend hdiff_km hr_pos hr_lt U_lim V_lim hlim_tend hlim_box hlim_bc hlim_pde

end BallUniformLocalExistence

end PaperLib.Analysis.PDE

end
