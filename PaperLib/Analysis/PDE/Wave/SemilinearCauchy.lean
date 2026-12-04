/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.HomogeneousPoly.SymmetricPolarization
public import PaperLib.Analysis.Wave.LinearForwardMap
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

import PaperLib.Analysis.Wave.CausalSupport
import PaperLib.Analysis.Wave.CubicProductAlgebra
import PaperLib.Analysis.Wave.FreeConeEstimate
import PaperLib.Analysis.Wave.LinearWaveCauchy
import PaperLib.Analysis.Wave.SpacetimeCompleteness
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Semilinear Wave Cauchy Well-Posedness and Backward Causal Cone Geometry

This module proves unconditionally under standard Lean axioms backward causal cone slab geometry on
four-dimensional Minkowski spacetime `Spacetime3`, continuous-representative extensionality and
symmetric multilinear pre-composition, decoupled linear variable-coefficient wave Cauchy
well-posedness (`s ≥ 2`), free-wave `L²` backward-cone energy estimates, the anisotropic spacetime
Sobolev cubic Schauder algebra (`s ≥ 3`), canonical linear propagator and symmetric cubic
multiplication operators, and uniform small-ball Cauchy well-posedness for the cubic semilinear wave
equation `□u + V u + h u^3 = f` (`s ≥ 4`).

## Main declarations

* `PaperLib.backwardConeSlab`, `PaperLib.isCompact_backwardConeSlab`,
  `PaperLib.backwardConeSlab_truncatedCylinder_eq`,
  `PaperLib.backwardConeSlab_spacetimeCylinderCompact_eq`,
  `PaperLib.integrableOn_continuousRep_sq_backwardConeSlab`
* `PaperLib.SpacetimeSobolev.eq_of_continuousRep_eq_on_timeIcc`,
  `PaperLib.obsSourceSubmodule_multilinear_eq_of_continuousRep_eq_on_timeIcc`,
  `PaperLib.ContinuousMultilinearMap.IsSymmetric.compContinuousLinearMap_right`
* `PaperLib.linearWave_unique_zero_of_contDiff`,
  `PaperLib.linearWave_inhomogeneous_wellPosed`,
  `PaperLib.freeWave_l2_truncatedCylinder_le`,
  `PaperLib.freeWave_l2_backwardCausalCone_le`,
  `PaperLib.spacetimeSobolev_cubicProd_of_compactCkBound`
* `PaperLib.linearWavePropOp`, `PaperLib.cubicWaveProdOp`,
  `PaperLib.cubicWave_smallBall_wellPosed`

## References

* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4,
  Thms. 6.2.1–6.2.2, and §6.3 Thm. 6.3.1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4 Thm. 6 & §7.2 Thm. 2,
  DOI `10.1090/gsm/019`.
* M. E. Taylor, *Partial Differential Equations III*, 2nd ed. (Springer, 2011), Ch. 13, Prop. 3.7,
  DOI `10.1007/978-1-4419-7049-7`.
* J. Shatah and M. Struwe, *Geometric Wave Equations* (AMS, 2000), DOI `10.1090/cln/002`.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations* (Springer, 2011), DOI `10.1007/978-3-642-16830-7`.
* J. Ginibre and G. Velo, *Generalized Strichartz Inequalities for the Wave Equation*, J. Funct.
  Anal. 133 (1995), 50–68, DOI `10.1006/jfan.1995.1119`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace Topology WithLp
open scoped ContDiff NNReal RealInnerProductSpace

namespace PaperLib

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Backward causal cone slab and cylinder frusta -/

section BackwardCausalConeSlab

/-- The backward causal cone slab `J⁻(S) ∩ ([0, T] × ℝ³)` in `Spacetime3` of a target set
`S ⊆ Spacetime3`, consisting of all points `q` with `q.snd ∈ [0, T]` from which a future-directed
causal displacement of speed at most `1` reaches some `p ∈ S`. -/
def backwardConeSlab (T : ℝ) (S : Set Spacetime3) : Set Spacetime3 :=
  {q : Spacetime3 |
    q.snd ∈ Set.Icc 0 T ∧ ∃ p ∈ S, q.snd ≤ p.snd ∧ ‖p.fst - q.fst‖ ≤ p.snd - q.snd}

/-- Definitional unfolding of `PaperLib.backwardConeSlab`. -/
theorem backwardConeSlab_def (T : ℝ) (S : Set Spacetime3) :
    backwardConeSlab T S =
      {q : Spacetime3 |
        q.snd ∈ Set.Icc 0 T ∧ ∃ p ∈ S, q.snd ≤ p.snd ∧ ‖p.fst - q.fst‖ ≤ p.snd - q.snd} := (rfl)

/-- Membership characterization for `PaperLib.backwardConeSlab`. -/
@[grind =]
theorem mem_backwardConeSlab_iff {T : ℝ} {S : Set Spacetime3} {q : Spacetime3} :
    q ∈ backwardConeSlab T S ↔
      q.snd ∈ Set.Icc 0 T ∧ ∃ p ∈ S, q.snd ≤ p.snd ∧ ‖p.fst - q.fst‖ ≤ p.snd - q.snd := Iff.rfl

/-- Monotonicity of `backwardConeSlab` in the target set `S`. -/
theorem backwardConeSlab_mono {T : ℝ} {S₁ S₂ : Set Spacetime3} (h : S₁ ⊆ S₂) :
    backwardConeSlab T S₁ ⊆ backwardConeSlab T S₂ :=
  fun _ ⟨ht, p, hp, hqp_t, hqp_x⟩ ↦ ⟨ht, p, h hp, hqp_t, hqp_x⟩

/-- Any subset `S` contained in `{p | p.snd ∈ [0, T]}` lies inside `backwardConeSlab T S`. -/
theorem subset_backwardConeSlab {T : ℝ} {S : Set Spacetime3}
    (hS : ∀ p ∈ S, p.snd ∈ Set.Icc 0 T) : S ⊆ backwardConeSlab T S :=
  fun q hq ↦ ⟨hS q hq, q, hq, le_rfl, by simp⟩

/-- Whenever `S ⊆ Spacetime3` is compact, `backwardConeSlab T S` is compact. -/
theorem isCompact_backwardConeSlab {T : ℝ} {S : Set Spacetime3} (hS : IsCompact S) :
    IsCompact (backwardConeSlab T S) := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hS.isBounded
  let B : ℝ := max 0 B₀
  have hp_bounds : ∀ p ∈ S, ‖p.fst‖ ≤ B ∧ p.snd ≤ B := fun p hp ↦ by
    have hpB : ‖p‖ ≤ B := (hB₀ p hp).trans (le_max_right 0 B₀)
    have hfst : ‖p.fst‖ ≤ B := (WithLp.norm_fst_le E3 p).trans hpB
    have hsnd : ‖p.snd‖ ≤ B := (WithLp.norm_snd_le E3 p).trans hpB
    rw [Real.norm_eq_abs] at hsnd
    exact ⟨hfst, (le_abs_self p.snd).trans hsnd⟩
  let R_rel : Set (Spacetime3 × Spacetime3) :=
    {qp | qp.1.snd ≤ qp.2.snd ∧ ‖qp.2.fst - qp.1.fst‖ ≤ qp.2.snd - qp.1.snd}
  have hcf : Continuous (fun z : Spacetime3 ↦ z.fst) := (WithLp.fstL 2 ℝ E3 ℝ).continuous
  have hcs : Continuous (fun z : Spacetime3 ↦ z.snd) := (WithLp.sndL 2 ℝ E3 ℝ).continuous
  have hR_closed : IsClosed R_rel :=
    (isClosed_le (hcs.comp continuous_fst) (hcs.comp continuous_snd)).inter
      (isClosed_le (((hcf.comp continuous_snd).sub (hcf.comp continuous_fst)).norm)
        ((hcs.comp continuous_snd).sub (hcs.comp continuous_fst)))
  have heq : backwardConeSlab T S =
      Prod.fst '' ((spacetimeCylinderCompact T (2 * B) ×ˢ S) ∩ R_rel) := by
    ext q
    simp only [mem_backwardConeSlab_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      mem_spacetimeCylinderCompact_iff, Prod.exists, exists_and_right, exists_eq_right, R_rel,
      Set.mem_ofPred]
    refine ⟨fun ⟨hq_t, p, hpS, hqt, hqx⟩ ↦ ?_, fun ⟨p, ⟨⟨hq_t, _⟩, hpS⟩, hqt, hqx⟩ ↦
      ⟨hq_t, p, hpS, hqt, hqx⟩⟩
    obtain ⟨hpfst, hpsnd⟩ := hp_bounds p hpS
    have htri : ‖q.fst‖ ≤ ‖p.fst‖ + ‖p.fst - q.fst‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le p.fst (p.fst - q.fst)
    exact ⟨p, ⟨⟨hq_t, by linarith [hq_t.1]⟩, hpS⟩, hqt, hqx⟩
  rw [heq]
  exact (((isCompact_spacetimeCylinderCompact T (2 * B)).prod hS).inter_right hR_closed).image
    continuous_fst

/-- Whenever `S ⊆ Spacetime3` is compact, `backwardConeSlab T S` is closed. -/
theorem isClosed_backwardConeSlab {T : ℝ} {S : Set Spacetime3} (hS : IsCompact S) :
    IsClosed (backwardConeSlab T S) := (isCompact_backwardConeSlab hS).isClosed

/-- Whenever `S ⊆ Spacetime3` is compact, `backwardConeSlab T S` is Borel measurable. -/
theorem measurableSet_backwardConeSlab {T : ℝ} {S : Set Spacetime3} (hS : IsCompact S) :
    MeasurableSet (backwardConeSlab T S) := (isClosed_backwardConeSlab hS).measurableSet

/-- Explicit frustum formula for `backwardConeSlab T` of a closed truncated cylinder
`{p | t₁ ≤ p.snd ∧ p.snd ≤ T - t₁ ∧ ‖p.fst‖ ≤ R}` when `0 ≤ t₁`, `2 * t₁ < T`, and `0 < R`. -/
theorem backwardConeSlab_truncatedCylinder_eq {T t₁ R : ℝ}
    (ht0 : 0 ≤ t₁) (ht : 2 * t₁ < T) (hR : 0 < R) :
    backwardConeSlab T {p : Spacetime3 | t₁ ≤ p.snd ∧ p.snd ≤ T - t₁ ∧ ‖p.fst‖ ≤ R} =
      {q : Spacetime3 | q.snd ∈ Set.Icc 0 (T - t₁) ∧ ‖q.fst‖ ≤ R + T - t₁ - q.snd} := by
  ext q
  simp only [mem_backwardConeSlab_iff, Set.mem_Icc, Set.mem_ofPred]
  constructor
  · rintro ⟨⟨hq0, _⟩, p, ⟨_, hpT, hpx⟩, hqp_t, hqp_x⟩
    have htri : ‖q.fst‖ ≤ ‖p.fst‖ + ‖p.fst - q.fst‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le p.fst (p.fst - q.fst)
    exact ⟨⟨hq0, hqp_t.trans hpT⟩, by linarith⟩
  · rintro ⟨⟨hq0, hqT1⟩, hqx⟩
    refine ⟨⟨hq0, by linarith⟩, ?_⟩
    rcases le_or_gt ‖q.fst‖ R with hle | hgt
    · refine ⟨mkSpacetime (max t₁ q.snd) q.fst, ?_, ?_, ?_⟩
      · simp only [mkSpacetime_snd, mkSpacetime_fst]
        exact ⟨le_max_left t₁ q.snd, max_le (by linarith) hqT1, hle⟩
      · simp only [mkSpacetime_snd]; exact le_max_right t₁ q.snd
      · simp only [mkSpacetime_fst, mkSpacetime_snd, sub_self, norm_zero]
        linarith [le_max_right t₁ q.snd]
    · have hqnorm_pos : 0 < ‖q.fst‖ := hR.trans hgt
      refine ⟨mkSpacetime (T - t₁) ((R / ‖q.fst‖) • q.fst), ?_, ?_, ?_⟩
      · simp only [mkSpacetime_snd, mkSpacetime_fst]
        refine ⟨by linarith, le_rfl, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hqnorm_pos.le),
          div_mul_cancel₀ R hqnorm_pos.ne']
      · simp only [mkSpacetime_snd]; exact hqT1
      · simp only [mkSpacetime_fst, mkSpacetime_snd]
        have hsub : (R / ‖q.fst‖) • q.fst - q.fst = (R / ‖q.fst‖ - 1) • q.fst := by
          rw [sub_smul, one_smul]
        have hneg : R / ‖q.fst‖ - 1 < 0 := sub_lt_zero.mpr ((div_lt_one hqnorm_pos).mpr hgt)
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg hneg]
        have hmul : -(R / ‖q.fst‖ - 1) * ‖q.fst‖ = ‖q.fst‖ - R := by
          field_simp [hqnorm_pos.ne']; ring
        linarith

/-- Explicit frustum formula for `backwardConeSlab T (spacetimeCylinderCompact T R)` when
`0 < T` and `0 < R`. -/
theorem backwardConeSlab_spacetimeCylinderCompact_eq {T R : ℝ} (hT : 0 < T) (hR : 0 < R) :
    backwardConeSlab T (spacetimeCylinderCompact T R) =
      {q : Spacetime3 | q.snd ∈ Set.Icc 0 T ∧ ‖q.fst‖ ≤ R + T - q.snd} := by
  have hcyl : spacetimeCylinderCompact T R =
      {p : Spacetime3 | (0 : ℝ) ≤ p.snd ∧ p.snd ≤ T - 0 ∧ ‖p.fst‖ ≤ R} := by
    ext p
    simp only [mem_spacetimeCylinderCompact_iff, Set.mem_Icc, sub_zero, Set.mem_ofPred, and_assoc]
  rw [hcyl, backwardConeSlab_truncatedCylinder_eq le_rfl (by linarith) hR]
  simp only [sub_zero]

/-- For compact `S ⊆ Spacetime3` and `u : SpacetimeSobolev ⊤ s T` (`2 ≤ s`),
`(u.continuousRep hs)^2` is Bochner integrable on `backwardConeSlab T S`. -/
theorem integrableOn_continuousRep_sq_backwardConeSlab {T : ℝ} {S : Set Spacetime3}
    (hS : IsCompact S) {s : ℕ} (hs : 2 ≤ s) (u : SpacetimeSobolev ⊤ s T) :
    IntegrableOn (fun p ↦ (u.continuousRep hs p) ^ 2) (backwardConeSlab T S) volume :=
  ((u.continuous_continuousRep hs).pow 2).continuousOn.integrableOn_compact
    (isCompact_backwardConeSlab hS)

end BackwardCausalConeSlab

/-! ### 2. Continuous-representative extensionality and symmetric pre-composition -/

section ExtensionalityAndSymmetry

/-- **Continuous-representative extensionality (under standard Lean axioms)**: when `0 < T` and
`2 ≤ s`, two whole-space fields `u, v : SpacetimeSobolev ⊤ s T` coincide whenever their continuous
representatives agree at every `p` with `p.snd ∈ [0, T]`. -/
theorem SpacetimeSobolev.eq_of_continuousRep_eq_on_timeIcc {T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s)
    {u v : TauCeti.SpacetimeSobolev ⊤ s T}
    (h : ∀ p : Spacetime3, p.snd ∈ Set.Icc 0 T → u.continuousRep hs p = v.continuousRep hs p) :
    u = v := by
  refine TauCeti.SpacetimeSobolev.ext_evalTime hT fun t ht ↦ Wkp.ext s (Lp.ext ?_)
  have hae : (Wkp.value s (u.evalTime t) : E3 → ℝ) =ᵐ[volume]
      (Wkp.value s (v.evalTime t) : E3 → ℝ) := by
    filter_upwards [u.evalTime_ae_eq_continuousRep hs t, v.evalTime_ae_eq_continuousRep hs t]
      with x hux hvx
    rw [hux, hvx]
    exact h (mkSpacetime t x) (by simpa only [mkSpacetime_snd] using ht)
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- Two continuous multilinear operators on `obsSourceSubmodule R s T` (`0 < T`, `2 ≤ s`) coincide
whenever the continuous representatives of their outputs agree on `p.snd ∈ [0, T]`. -/
theorem obsSourceSubmodule_multilinear_eq_of_continuousRep_eq_on_timeIcc
    {ι : Type*} {R T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 2 ≤ s)
    {M₁ M₂ : _root_.ContinuousMultilinearMap ℝ (fun _ : ι ↦ obsSourceSubmodule R s T)
      (obsSourceSubmodule R s T)}
    (h : ∀ (u : ι → obsSourceSubmodule R s T) (p : Spacetime3), p.snd ∈ Set.Icc 0 T →
      (M₁ u).1.continuousRep hs p = (M₂ u).1.continuousRep hs p) :
    M₁ = M₂ :=
  _root_.ContinuousMultilinearMap.ext fun u ↦
    Subtype.ext (SpacetimeSobolev.eq_of_continuousRep_eq_on_timeIcc hT hs (h u))

/-- Symmetric pre-composition of a symmetric continuous multilinear map with a continuous linear
map preserves coordinate-permutation symmetry. -/
theorem ContinuousMultilinearMap.IsSymmetric.compContinuousLinearMap_right {R ι E₀ E₁ E₂ : Type*}
    [Semiring R]
    [AddCommMonoid E₀] [Module R E₀] [TopologicalSpace E₀]
    [AddCommMonoid E₁] [Module R E₁] [TopologicalSpace E₁]
    [AddCommMonoid E₂] [Module R E₂] [TopologicalSpace E₂]
    {M : _root_.ContinuousMultilinearMap R (fun _ : ι ↦ E₁) E₂}
    (hM : PaperLib.ContinuousMultilinearMap.IsSymmetric M)
    (L : E₀ →L[R] E₁) :
    PaperLib.ContinuousMultilinearMap.IsSymmetric (M.compContinuousLinearMap fun _ ↦ L) := by
  rw [PaperLib.ContinuousMultilinearMap.isSymmetric_iff] at hM ⊢
  intro σ v
  exact hM σ (fun i ↦ L (v i))

end ExtensionalityAndSymmetry

/-! ### 3. Linear wave well-posedness, free-wave cone bounds, and cubic Schauder algebra -/

section CanonicalWaveTheorems

/-- Homogeneous uniqueness `(□ + V) w = 0 ⇒ w = 0` on `SpacetimeSobolev ⊤ s T` (`0 < T`, `2 ≤ s`)
for every smooth potential `V ∈ C^∞(ℝ^{1+3})`. -/
theorem linearWave_unique_zero_of_contDiff {T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s) :
    HasUniqueLinearWaveSolution V hs (0 : TauCeti.SpacetimeSobolev ⊤ s T) :=
  (hasUniqueLinearWaveSolution_iff V hs 0).mpr ⟨0, isLinearWaveSolution_zero V hs,
    fun _ hw ↦ HyperbolicWave.eq_zero_of_isLinearWaveSolution_continuous hV.continuous hs hT hw⟩

/-- **Linear variable-coefficient wave well-posedness and finite speed of propagation** (Rauch 2012,
*Hyperbolic Partial Differential Equations and Geometric Optics*; Evans 2010, *Partial Differential
Equations*): for every `R : ℝ`, `0 < T`, `0 ≤ M_V`, and integer Sobolev order `2 ≤ s`, there exists
`C_lin > 0` depending only on `(R, T, M_V, s)` such that for every smooth `V ∈ C^∞(ℝ^{1+3})`
bounded by `M_V` in `C^{s+2}` on `spacetimeCylinderCompact T (R + T)` and every active source
`F : obsSourceSubmodule R s T`, `(□ + V) u = F` has a unique solution `u` supported in
`closedBall 0 (R + T)` with `‖u‖ ≤ C_lin * ‖F‖` and vanishing on
`{q | q.snd ≤ t₀ ∨ R + (q.snd - t₀) < ‖q.fst‖}` whenever `F` vanishes up to time `t₀ ≥ 0`. -/
theorem linearWave_inhomogeneous_wellPosed {R T M_V : ℝ} (hT : 0 < T) (hMV : 0 ≤ M_V)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_lin : ℝ, 0 < C_lin ∧
      ∀ V : Spacetime3 → ℝ, ContDiff ℝ ∞ V →
        HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (R + T)) M_V V →
        ∀ F : obsSourceSubmodule R s T,
          HasUniqueLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) ∧
          linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) ∈
            obsSourceSubmodule (R + T) s T ∧
          ‖linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T)‖ ≤ C_lin * ‖F‖ ∧
          (∀ t₀ : ℝ, 0 ≤ t₀ → (∀ t : ℝ, t ≤ t₀ → F.1.evalTime t = 0) →
            ∀ q : Spacetime3, (q.snd ≤ t₀ ∨ R + (q.snd - t₀) < ‖q.fst‖) →
              (linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T)).continuousRep hs q =
                0) := by
  obtain ⟨C_lin, hC_pos, hC⟩ :=
    HyperbolicWave.exists_isLinearWaveSolution_norm_le (R := R) hT hMV hs
  refine ⟨C_lin, hC_pos, fun V hV hbnd F ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_norm⟩ := hC V hV (hbnd.mono_order (by omega : s ≤ s + 2)) F
  have huniqV := linearWave_unique_zero_of_contDiff hT hV hs
  have hu_eq : linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) = u.1 :=
    hu_sol.linearWaveSolution_eq_of_unique_homogeneous huniqV
  refine ⟨huniqV.of_homogeneous hu_sol, hu_eq ▸ u.2, ?_, fun t₀ _ hF q hq ↦ ?_⟩
  · rw [hu_eq]
    exact hu_norm
  · rw [hu_eq]
    exact HyperbolicWave.isLinearWaveSolution_vanish_forwardCone hV.continuous hT hs F hu_sol hF hq

/-- **Free-wave `L²` truncated-cylinder energy estimate**: for `0 ≤ t₁`, `2 * t₁ < T`, `0 < R`,
`2 ≤ s`, and any whole-space free wave `IsLinearWaveSolution 0 hs G w` (`□w = G`),
`(w.continuousRep hs)^2` is integrable on `{p | t₁ < p.snd ∧ p.snd < T - t₁ ∧ ‖p.fst‖ < R}` and
bounded in `L¹` by `T ^ 4` times the integral of `(G.continuousRep hs)^2` over
`backwardConeSlab T {p | t₁ ≤ p.snd ∧ p.snd ≤ T - t₁ ∧ ‖p.fst‖ ≤ R}`. -/
theorem freeWave_l2_truncatedCylinder_le {T t₁ R : ℝ} (ht0 : 0 ≤ t₁) (ht : 2 * t₁ < T)
    (hR : 0 < R) {s : ℕ} (hs : 2 ≤ s) {G w : TauCeti.SpacetimeSobolev ⊤ s T}
    (hw : IsLinearWaveSolution 0 hs G w) :
    IntegrableOn (fun p ↦ (w.continuousRep hs p) ^ 2)
      {p : Spacetime3 | t₁ < p.snd ∧ p.snd < T - t₁ ∧ ‖p.fst‖ < R} volume ∧
      ∫ p in {p : Spacetime3 | t₁ < p.snd ∧ p.snd < T - t₁ ∧ ‖p.fst‖ < R},
          (w.continuousRep hs p) ^ 2 ≤
        T ^ 4 * ∫ p in backwardConeSlab T
            {p : Spacetime3 | t₁ ≤ p.snd ∧ p.snd ≤ T - t₁ ∧ ‖p.fst‖ ≤ R},
          (G.continuousRep hs p) ^ 2 := by
  have hcone := HyperbolicWave.freeWave_l2_cone_energy_le ht0 ht hR hs G w hw
  rw [innerObsCylinder_def, ← backwardConeSlab_truncatedCylinder_eq ht0 ht hR] at hcone
  exact hcone

/-- **Free-wave `L²` backward causal-cone energy estimate**: for `0 < T`, `0 < R`, `2 ≤ s`, and any
whole-space free wave `IsLinearWaveSolution 0 hs G w` (`□w = G`), `(w.continuousRep hs)^2` is
integrable on `{p | 0 < p.snd ∧ p.snd < T ∧ ‖p.fst‖ < R}` and bounded in `L¹` by `T ^ 4` times the
integral of `(G.continuousRep hs)^2` over
`backwardConeSlab T (spacetimeCylinderCompact T R)`. -/
theorem freeWave_l2_backwardCausalCone_le {T R : ℝ} (hT : 0 < T) (hR : 0 < R) {s : ℕ} (hs : 2 ≤ s)
    {G w : TauCeti.SpacetimeSobolev ⊤ s T} (hw : IsLinearWaveSolution 0 hs G w) :
    IntegrableOn (fun p ↦ (w.continuousRep hs p) ^ 2)
      {p : Spacetime3 | 0 < p.snd ∧ p.snd < T ∧ ‖p.fst‖ < R} volume ∧
      ∫ p in {p : Spacetime3 | 0 < p.snd ∧ p.snd < T ∧ ‖p.fst‖ < R},
          (w.continuousRep hs p) ^ 2 ≤
        T ^ 4 * ∫ p in backwardConeSlab T (spacetimeCylinderCompact T R),
          (G.continuousRep hs p) ^ 2 := by
  have h := freeWave_l2_truncatedCylinder_le (t₁ := 0) le_rfl (by linarith) hR hs hw
  have hcyl : {p : Spacetime3 | (0 : ℝ) ≤ p.snd ∧ p.snd ≤ T - 0 ∧ ‖p.fst‖ ≤ R} =
      spacetimeCylinderCompact T R := by
    ext p
    simp only [mem_spacetimeCylinderCompact_iff, Set.mem_Icc, sub_zero, Set.mem_ofPred, and_assoc]
  rw [hcyl] at h
  simpa only [sub_zero] using h

/-- **Anisotropic spacetime Sobolev cubic Schauder algebra** (Rauch 2012, *Hyperbolic Partial
Differential Equations and Geometric Optics*; Taylor 2011, *Partial Differential Equations III*):
for every `R : ℝ`, `0 < T`, and integer Sobolev order `3 ≤ s`, there exists `C_alg > 0` depending
only on `(R, T, s)` such that for every smooth `h ∈ C^∞(ℝ^{1+3})` with `C^s` bound `M_h ≥ 0` on
`spacetimeCylinderCompact T R`, pointwise multiplication `(u₀, u₁, u₂) ↦ h · u₀ · u₁ · u₂` defines
a symmetric continuous trilinear operator on `obsSourceSubmodule R s T` of norm `≤ C_alg * M_h`. -/
theorem spacetimeSobolev_cubicProd_of_compactCkBound {R T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_alg : ℝ, 0 < C_alg ∧
      ∀ (M_h : ℝ), 0 ≤ M_h →
        ∀ (h : Spacetime3 → ℝ), ContDiff ℝ ∞ h →
          HasCompactCkBound s (spacetimeCylinderCompact T R) M_h h →
          ∃ M_op : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule R s T)
              (obsSourceSubmodule R s T),
            PaperLib.ContinuousMultilinearMap.IsSymmetric M_op ∧
            ‖M_op‖ ≤ C_alg * M_h ∧
            ∀ (u : Fin 3 → obsSourceSubmodule R s T) (p : Spacetime3),
              p.snd ∈ Set.Icc 0 T →
              (M_op u).1.continuousRep (Nat.le_of_succ_le hs) p =
                h p * ∏ i : Fin 3, (u i).1.continuousRep (Nat.le_of_succ_le hs) p :=
  ⟨HyperbolicWave.cubicProdBound s, HyperbolicWave.cubicProdBound_pos s,
    fun _ _ _h hh hbnd ↦
      ⟨HyperbolicWave.cubicProdOp R hT.le hs hh,
        PaperLib.ContinuousMultilinearMap.isSymmetric_iff.mpr
          (HyperbolicWave.cubicProdOp_perm R hT hs hh),
        HyperbolicWave.norm_cubicProdOp_le R hT.le hs hh hbnd,
        fun u _ hp ↦ HyperbolicWave.continuousRep_cubicProdOp R hT.le hs hh u hp⟩⟩

end CanonicalWaveTheorems

/-! ### 4. Canonical whole-space propagator, cubic product, and small-ball cubic well-posedness -/

section CanonicalWaveOperators

/-- Canonical continuous linear whole-space wave propagator
`Q_V : obsSourceSubmodule R s T →L[ℝ] obsSourceSubmodule (R + T) s T` realizing
`F ↦ linearWaveSolution V hs F.1` whenever `linearWaveSolution V hs` maps `obsSourceSubmodule R s T`
boundedly and linearly into `obsSourceSubmodule (R + T) s T` (and `0` otherwise). -/
def linearWavePropOp (R T : ℝ) (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) :
    obsSourceSubmodule R s T →L[ℝ] obsSourceSubmodule (R + T) s T :=
  @dite _ (∃ L : obsSourceSubmodule R s T →L[ℝ] obsSourceSubmodule (R + T) s T,
      ∀ F : obsSourceSubmodule R s T,
        (L F : TauCeti.SpacetimeSobolev ⊤ s T) =
          linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.linearWavePropOp`. -/
theorem linearWavePropOp_def (R T : ℝ) (V : Spacetime3 → ℝ) {s : ℕ} (hs : 2 ≤ s) :
    linearWavePropOp R T V hs =
      @dite _ (∃ L : obsSourceSubmodule R s T →L[ℝ] obsSourceSubmodule (R + T) s T,
          ∀ F : obsSourceSubmodule R s T,
            (L F : TauCeti.SpacetimeSobolev ⊤ s T) =
              linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

private lemma linearWaveSolution_active_props {R T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_lin : ℝ, 0 < C_lin ∧ ∀ F : obsSourceSubmodule R s T,
      HasUniqueLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) ∧
      linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) ∈
        obsSourceSubmodule (R + T) s T ∧
      ‖linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T)‖ ≤ C_lin * ‖F‖ ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → (∀ t : ℝ, t ≤ t₀ → F.1.evalTime t = 0) →
        ∀ q : Spacetime3, (q.snd ≤ t₀ ∨ R + (q.snd - t₀) < ‖q.fst‖) →
          (linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T)).continuousRep hs q = 0) :=
  by
  obtain ⟨M_V, hMV_pos, hMV_bnd⟩ :=
    exists_hasCompactCkBound_of_contDiff (isCompact_spacetimeCylinderCompact T (R + T)) hV (s + 2)
  obtain ⟨C_lin, hC_pos, hC⟩ := linearWave_inhomogeneous_wellPosed (R := R) hT hMV_pos.le hs
  exact ⟨C_lin, hC_pos, hC V hV hMV_bnd⟩

private lemma linearWavePropOp_exists {R T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s) :
    ∃ L : obsSourceSubmodule R s T →L[ℝ] obsSourceSubmodule (R + T) s T,
      ∀ F : obsSourceSubmodule R s T,
        (L F : TauCeti.SpacetimeSobolev ⊤ s T) =
          linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) := by
  let hact := linearWaveSolution_active_props (R := R) hT hV hs
  let huniq0 := linearWave_unique_zero_of_contDiff hT hV hs
  refine ⟨LinearMap.mkContinuous
    { toFun := fun F ↦
        ⟨linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T), (hact.choose_spec.2 F).2.1⟩
      map_add' := fun F₁ F₂ ↦ Subtype.ext <| by
        have hu₁ := linearWaveSolution_spec
          (((hasUniqueLinearWaveSolution_iff V hs F₁.1).mp (hact.choose_spec.2 F₁).1).exists)
        have hu₂ := linearWaveSolution_spec
          (((hasUniqueLinearWaveSolution_iff V hs F₂.1).mp (hact.choose_spec.2 F₂).1).exists)
        exact (Submodule.coe_add F₁ F₂ ▸ hu₁.add hu₂).linearWaveSolution_eq_of_unique_homogeneous
          huniq0
      map_smul' := fun c F ↦ Subtype.ext <| by
        have hu := linearWaveSolution_spec
          (((hasUniqueLinearWaveSolution_iff V hs F.1).mp (hact.choose_spec.2 F).1).exists)
        exact (Submodule.coe_smul c F ▸ hu.smul c).linearWaveSolution_eq_of_unique_homogeneous
          huniq0 }
    hact.choose (fun F ↦ (hact.choose_spec.2 F).2.2.1), fun _ ↦ rfl⟩

/-- When `0 < T` and `V ∈ C^∞(ℝ^{1+3})`, `linearWavePropOp R T V hs` evaluates to
`linearWaveSolution V hs F.1`. -/
@[grind =]
theorem coe_linearWavePropOp {R T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s)
    (F : obsSourceSubmodule R s T) :
    (linearWavePropOp R T V hs F : TauCeti.SpacetimeSobolev ⊤ s T) =
      linearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) := by
  rw [linearWavePropOp_def]
  split_ifs with hex
  · exact hex.choose_spec F
  · exact absurd (linearWavePropOp_exists hT hV hs) hex

/-- Every active source `F : obsSourceSubmodule R s T` admits a unique whole-space solution of
`IsLinearWaveSolution V hs F.1`. -/
theorem linearWavePropOp_unique_of_contDiff {R T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s)
    (F : obsSourceSubmodule R s T) :
    HasUniqueLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T) :=
  ((linearWaveSolution_active_props hT hV hs).choose_spec.2 F).1

/-- `linearWavePropOp R T V hs F` solves `(□ + V) u = F` with vanishing initial data. -/
theorem isLinearWaveSolution_linearWavePropOp {R T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s)
    (F : obsSourceSubmodule R s T) :
    IsLinearWaveSolution V hs (F : TauCeti.SpacetimeSobolev ⊤ s T)
      (linearWavePropOp R T V hs F).1 := by
  rw [coe_linearWavePropOp hT hV hs F]
  exact linearWaveSolution_spec (((hasUniqueLinearWaveSolution_iff V hs F.1).mp
    (linearWavePropOp_unique_of_contDiff hT hV hs F)).exists)

/-- Finite speed of propagation for `linearWavePropOp`: if `F` vanishes up to `t₀ ≥ 0`, then
`(linearWavePropOp R T V hs F).1.continuousRep hs` vanishes outside the forward cone. -/
theorem linearWavePropOp_continuousRep_eq_zero_of_causal {R T : ℝ} (hT : 0 < T)
    {V : Spacetime3 → ℝ} (hV : ContDiff ℝ ∞ V) {s : ℕ} (hs : 2 ≤ s)
    (F : obsSourceSubmodule R s T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hF : ∀ t : ℝ, t ≤ t₀ → F.1.evalTime t = 0) {q : Spacetime3}
    (hq : q.snd ≤ t₀ ∨ R + (q.snd - t₀) < ‖q.fst‖) :
    (linearWavePropOp R T V hs F).1.continuousRep hs q = 0 := by
  rw [coe_linearWavePropOp hT hV hs F]
  exact ((linearWaveSolution_active_props hT hV hs).choose_spec.2 F).2.2.2 t₀ ht₀ hF q hq

/-- **Uniform operator-norm bound for `linearWavePropOp`** across `C^{s+2}`-bounded potentials
on `spacetimeCylinderCompact T (R + T)`. -/
theorem norm_linearWavePropOp_le {R T M_V : ℝ} (hT : 0 < T) (hMV : 0 ≤ M_V)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_lin : ℝ, 0 < C_lin ∧
      ∀ V : Spacetime3 → ℝ, ContDiff ℝ ∞ V →
        HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (R + T)) M_V V →
        ‖linearWavePropOp R T V hs‖ ≤ C_lin := by
  obtain ⟨C_lin, hC_pos, hC⟩ := linearWave_inhomogeneous_wellPosed (R := R) hT hMV hs
  refine ⟨C_lin, hC_pos, fun V hV hbnd ↦ ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun F ↦ ?_⟩
  rw [← Submodule.norm_coe, coe_linearWavePropOp hT hV hs F]
  exact (hC V hV hbnd F).2.2.1

/-- Canonical symmetric continuous trilinear multiplication operator
`(u₀, u₁, u₂) ↦ h · u₀ · u₁ · u₂` on `obsSourceSubmodule R s T` (`3 ≤ s`), defaulting to `0`
outside the smooth admissible regime. -/
def cubicWaveProdOp (R T : ℝ) (h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule R s T)
      (obsSourceSubmodule R s T) :=
  @dite _ (∃ M_op : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule R s T)
        (obsSourceSubmodule R s T),
      PaperLib.ContinuousMultilinearMap.IsSymmetric M_op ∧
      ∀ (u : Fin 3 → obsSourceSubmodule R s T) (p : Spacetime3),
        p.snd ∈ Set.Icc 0 T →
        (M_op u).1.continuousRep (by omega : 2 ≤ s) p =
          h p * ∏ i : Fin 3, (u i).1.continuousRep (by omega : 2 ≤ s) p)
    (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `PaperLib.cubicWaveProdOp`. -/
theorem cubicWaveProdOp_def (R T : ℝ) (h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    cubicWaveProdOp R T h hs =
      @dite _ (∃ M_op : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule R s T)
            (obsSourceSubmodule R s T),
          PaperLib.ContinuousMultilinearMap.IsSymmetric M_op ∧
          ∀ (u : Fin 3 → obsSourceSubmodule R s T) (p : Spacetime3),
            p.snd ∈ Set.Icc 0 T →
            (M_op u).1.continuousRep (by omega : 2 ≤ s) p =
              h p * ∏ i : Fin 3, (u i).1.continuousRep (by omega : 2 ≤ s) p)
        (Classical.propDecidable _) (fun hex ↦ hex.choose) (fun _ ↦ 0) := (rfl)

/-- `cubicWaveProdOp` is symmetric under all permutations of `Fin 3`. -/
theorem isSymmetric_cubicWaveProdOp (R T : ℝ) (h : Spacetime3 → ℝ) {s : ℕ} (hs : 3 ≤ s) :
    PaperLib.ContinuousMultilinearMap.IsSymmetric (cubicWaveProdOp R T h hs) := by
  rw [cubicWaveProdOp_def]
  split_ifs with hex
  · exact hex.choose_spec.1
  · rw [PaperLib.ContinuousMultilinearMap.isSymmetric_iff]
    intro _ _; simp

private lemma cubicWaveProdOp_exists {R T : ℝ} (hT : 0 < T)
    {h : Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {s : ℕ} (hs : 3 ≤ s) :
    ∃ M_op : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ obsSourceSubmodule R s T)
        (obsSourceSubmodule R s T),
      PaperLib.ContinuousMultilinearMap.IsSymmetric M_op ∧
      ∀ (u : Fin 3 → obsSourceSubmodule R s T) (p : Spacetime3),
        p.snd ∈ Set.Icc 0 T →
        (M_op u).1.continuousRep (by omega : 2 ≤ s) p =
          h p * ∏ i : Fin 3, (u i).1.continuousRep (by omega : 2 ≤ s) p := by
  obtain ⟨M_h, hMh_pos, hMh_bnd⟩ :=
    exists_hasCompactCkBound_of_contDiff (isCompact_spacetimeCylinderCompact T R) hh s
  obtain ⟨_, _, h_alg⟩ := spacetimeSobolev_cubicProd_of_compactCkBound (R := R) hT hs
  obtain ⟨M_op, hsymm, _, hrep⟩ := h_alg M_h hMh_pos.le h hh hMh_bnd
  exact ⟨M_op, hsymm, hrep⟩

/-- Pointwise `continuousRep` formula for `cubicWaveProdOp` on `p.snd ∈ [0, T]`. -/
theorem cubicWaveProdOp_continuousRep {R T : ℝ} (hT : 0 < T)
    {h : Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {s : ℕ} (hs : 3 ≤ s)
    (u : Fin 3 → obsSourceSubmodule R s T) {p : Spacetime3} (hp : p.snd ∈ Set.Icc 0 T) :
    (cubicWaveProdOp R T h hs u).1.continuousRep (by omega : 2 ≤ s) p =
      h p * ∏ i : Fin 3, (u i).1.continuousRep (by omega : 2 ≤ s) p := by
  rw [cubicWaveProdOp_def]
  split_ifs with hex
  · exact hex.choose_spec.2 u p hp
  · exact absurd (cubicWaveProdOp_exists hT hh hs) hex

/-- Almost-everywhere spatial slice evaluation of `cubicWaveProdOp` at `t ∈ [0, T]`. -/
theorem cubicWaveProdOp_evalTime_ae_eq {R T : ℝ} (hT : 0 < T)
    {h : Spacetime3 → ℝ} (hh : ContDiff ℝ ∞ h) {s : ℕ} (hs : 3 ≤ s)
    (u : Fin 3 → obsSourceSubmodule R s T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (Wkp.value s ((cubicWaveProdOp R T h hs u).1.evalTime t) : E3 → ℝ) =ᵐ[volume]
      fun x ↦ h (mkSpacetime t x) *
        ∏ i : Fin 3, (u i).1.continuousRep (by omega : 2 ≤ s) (mkSpacetime t x) := by
  filter_upwards [(cubicWaveProdOp R T h hs u).1.evalTime_ae_eq_continuousRep
    (by omega : 2 ≤ s) t] with x hx
  exact hx.trans (cubicWaveProdOp_continuousRep hT hh hs u
    (by simpa only [mkSpacetime_snd] using ht))

/-- **Uniform operator-norm bound for `cubicWaveProdOp`**: bounded by `C_alg * M_h`
whenever `HasCompactCkBound s (spacetimeCylinderCompact T R) M_h h`. -/
theorem norm_cubicWaveProdOp_le {R T : ℝ} (hT : 0 < T) {s : ℕ} (hs : 3 ≤ s) :
    ∃ C_alg : ℝ, 0 < C_alg ∧
      ∀ (M_h : ℝ), 0 ≤ M_h →
        ∀ (h : Spacetime3 → ℝ), ContDiff ℝ ∞ h →
          HasCompactCkBound s (spacetimeCylinderCompact T R) M_h h →
          ‖cubicWaveProdOp R T h hs‖ ≤ C_alg * M_h := by
  obtain ⟨C_alg, hC_pos, h_alg⟩ := spacetimeSobolev_cubicProd_of_compactCkBound (R := R) hT hs
  refine ⟨C_alg, hC_pos, fun M_h hMh h hh hbnd ↦ ?_⟩
  obtain ⟨M_op, _, hnorm, hrep⟩ := h_alg M_h hMh h hh hbnd
  rwa [obsSourceSubmodule_multilinear_eq_of_continuousRep_eq_on_timeIcc hT (by omega : 2 ≤ s)
    fun u p hp ↦ (cubicWaveProdOp_continuousRep hT hh hs u hp).trans (hrep u p hp).symm]

section MultilinearHelpers

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma multilinear3_sub_fst (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂)
    (x y b c : E₁) : M ![x - y, b, c] = M ![x, b, c] - M ![y, b, c] := by
  have h := M.map_update_sub ![x, b, c] 0 x y
  rwa [show update (![x, b, c] : Fin 3 → E₁) 0 (x - y) = ![x - y, b, c] by
      ext i; fin_cases i <;> rfl,
    show update (![x, b, c] : Fin 3 → E₁) 0 x = ![x, b, c] by ext i; fin_cases i <;> rfl,
    show update (![x, b, c] : Fin 3 → E₁) 0 y = ![y, b, c] by ext i; fin_cases i <;> rfl] at h

private lemma multilinear3_sub_snd (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂)
    (a x y c : E₁) : M ![a, x - y, c] = M ![a, x, c] - M ![a, y, c] := by
  have h := M.map_update_sub ![a, x, c] 1 x y
  rwa [show update (![a, x, c] : Fin 3 → E₁) 1 (x - y) = ![a, x - y, c] by
      ext i; fin_cases i <;> rfl,
    show update (![a, x, c] : Fin 3 → E₁) 1 x = ![a, x, c] by ext i; fin_cases i <;> rfl,
    show update (![a, x, c] : Fin 3 → E₁) 1 y = ![a, y, c] by ext i; fin_cases i <;> rfl] at h

private lemma multilinear3_sub_thd (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂)
    (a b x y : E₁) : M ![a, b, x - y] = M ![a, b, x] - M ![a, b, y] := by
  have h := M.map_update_sub ![a, b, x] 2 x y
  rwa [show update (![a, b, x] : Fin 3 → E₁) 2 (x - y) = ![a, b, x - y] by
      ext i; fin_cases i <;> rfl,
    show update (![a, b, x] : Fin 3 → E₁) 2 x = ![a, b, x] by ext i; fin_cases i <;> rfl,
    show update (![a, b, x] : Fin 3 → E₁) 2 y = ![a, b, y] by ext i; fin_cases i <;> rfl] at h

private lemma multilinear3_bound_of_le
    (M : _root_.ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E₁) E₂)
    {x₁ x₂ x₃ : E₁} {b₁ b₂ b₃ N_M : ℝ} (hM : ‖M‖ ≤ N_M)
    (h1 : ‖x₁‖ ≤ b₁) (h2 : ‖x₂‖ ≤ b₂) (h3 : ‖x₃‖ ≤ b₃) :
    ‖M ![x₁, x₂, x₃]‖ ≤ N_M * b₁ * b₂ * b₃ := by
  have hb1 : 0 ≤ b₁ := (norm_nonneg _).trans h1
  have hb2 : 0 ≤ b₂ := (norm_nonneg _).trans h2
  have h := M.le_opNorm ![x₁, x₂, x₃]
  rw [show (∏ i : Fin 3, ‖(![x₁, x₂, x₃] : Fin 3 → E₁) i‖) = ‖x₁‖ * ‖x₂‖ * ‖x₃‖ by
    simp [Fin.prod_univ_three, mul_assoc]] at h
  have hprod : ‖x₁‖ * ‖x₂‖ * ‖x₃‖ ≤ b₁ * b₂ * b₃ :=
    mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hb1) h3 (norm_nonneg _) (mul_nonneg hb1 hb2)
  exact (h.trans (mul_le_mul hM hprod (by positivity) ((norm_nonneg _).trans hM))).trans_eq
    (by ring)

end MultilinearHelpers

/-- **Uniform small-ball well-posedness for the cubic semilinear wave Cauchy problem** (Rauch 2012,
*Hyperbolic Partial Differential Equations and Geometric Optics*): for every `0 < ρ`, `0 < T`,
`0 ≤ M_coeff`, and integer Sobolev order `4 ≤ s`, there exist `0 < ϱ ≤ 1` and `C_u > 0` depending
only on `(ρ, T, M_coeff, s)` such that for all smooth `V, h ∈ C^∞(ℝ^{1+3})` bounded by `M_coeff`
in `C^{s+2}` on `spacetimeCylinderCompact T (ρ + 2 * T)` and every `f ∈ sourceBall ρ s T ϱ`, the
cubic wave Cauchy problem `□u + V u + h u^3 = f` admits a unique solution `u` supported in
`closedBall 0 (ρ + T)` satisfying `‖u‖ ≤ C_u * ‖f‖`. -/
theorem cubicWave_smallBall_wellPosed {ρ T M_coeff : ℝ} (_hρ : 0 < ρ) (hT : 0 < T)
    (hM : 0 ≤ M_coeff) {s : ℕ} (hs : 4 ≤ s) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ ≤ 1 ∧
      ∃ C_u : ℝ, 0 < C_u ∧
        ∀ V h : Spacetime3 → ℝ, ContDiff ℝ ∞ V → ContDiff ℝ ∞ h →
          HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + 2 * T)) M_coeff V →
          HasCompactCkBound (s + 2) (spacetimeCylinderCompact T (ρ + 2 * T)) M_coeff h →
          ∀ f ∈ sourceBall ρ s T ϱ,
            HasUniqueCubicWaveSolution V h (Nat.le_of_succ_le (Nat.le_of_succ_le hs))
              (f : TauCeti.SpacetimeSobolev ⊤ s T) ∧
            cubicWaveSolution V h (Nat.le_of_succ_le (Nat.le_of_succ_le hs))
              (f : TauCeti.SpacetimeSobolev ⊤ s T) ∈ obsSourceSubmodule (ρ + T) s T ∧
            ‖cubicWaveSolution V h (Nat.le_of_succ_le (Nat.le_of_succ_le hs))
              (f : TauCeti.SpacetimeSobolev ⊤ s T)‖ ≤ C_u * ‖f‖ := by
  have hs2 : 2 ≤ s := Nat.le_of_succ_le (Nat.le_of_succ_le hs)
  have hs3 : 3 ≤ s := by omega
  obtain ⟨C₁, hC1_pos, hC1⟩ := norm_linearWavePropOp_le (R := ρ) hT hM hs2
  obtain ⟨C₂, hC2_pos, hC2⟩ := norm_linearWavePropOp_le (R := ρ + T) hT hM hs2
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := norm_cubicWaveProdOp_le (R := ρ + T) hT hs3
  let D_rad : ℝ := 24 * C₂ * C_alg * (M_coeff + 1) * C₁ ^ 2 + 1
  have hDrad_pos : 0 < D_rad := by positivity
  let ϱ : ℝ := min 1 (1 / Real.sqrt D_rad)
  have hϱ_pos : 0 < ϱ := lt_min zero_lt_one (by positivity)
  have hϱ_le : ϱ ≤ 1 := min_le_left 1 _
  have hϱ_sq_bound : 24 * C₂ * C_alg * M_coeff * C₁ ^ 2 * ϱ ^ 2 ≤ 1 := by
    have hle_inv : ϱ ≤ 1 / Real.sqrt D_rad := min_le_right 1 _
    have hsq_le : ϱ ^ 2 ≤ (1 / Real.sqrt D_rad) ^ 2 := by nlinarith [hϱ_pos]
    have hsqrt_sq : (Real.sqrt D_rad) ^ 2 = D_rad := Real.sq_sqrt hDrad_pos.le
    have hinv_eq : (1 / Real.sqrt D_rad) ^ 2 = 1 / D_rad := by rw [div_pow, one_pow, hsqrt_sq]
    have hϱ_D : D_rad * ϱ ^ 2 ≤ 1 := by
      rw [hinv_eq] at hsq_le
      exact (mul_le_mul_of_nonneg_left hsq_le hDrad_pos.le).trans_eq
        (mul_one_div_cancel hDrad_pos.ne')
    have hM_le : 24 * C₂ * C_alg * M_coeff * C₁ ^ 2 ≤ D_rad := by
      dsimp only [D_rad]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 24) hC2_pos.le)
        hCalg_pos.le) (sq_nonneg C₁)]
    exact (mul_le_mul_of_nonneg_right hM_le (sq_nonneg ϱ)).trans hϱ_D
  refine ⟨ϱ, hϱ_pos, hϱ_le, 2 * C₁, by positivity, fun V h hV hh hbV hbh f hf ↦ ?_⟩
  have hn1 : ‖linearWavePropOp ρ T V hs2‖ ≤ C₁ :=
    hC1 V hV (hbV.mono_set (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  have hn2 : ‖linearWavePropOp (ρ + T) T V hs2‖ ≤ C₂ :=
    hC2 V hV (hbV.mono_set (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  have hna : ‖cubicWaveProdOp (ρ + T) T h hs3‖ ≤ C_alg * M_coeff :=
    hCalg M_coeff hM h hh ((hbh.mono_order (by omega : s ≤ s + 2)).mono_set
      (spacetimeCylinderCompact_mono le_rfl (by linarith)))
  let S₁ := linearWavePropOp ρ T V hs2
  let S₂ := linearWavePropOp (ρ + T) T V hs2
  let M_op := cubicWaveProdOp (ρ + T) T h hs3
  let K_cone : Set (obsSourceSubmodule (ρ + T) s T) :=
    {u | ‖u‖ ≤ 2 * C₁ * ‖f‖ ∧
      ∀ p : Spacetime3, p.snd ∈ Set.Icc 0 T → ρ + p.snd < ‖p.fst‖ → u.1.continuousRep hs2 p = 0}
  have hcont_pt : ∀ p : Spacetime3,
      Continuous (fun u : obsSourceSubmodule (ρ + T) s T ↦ u.1.continuousRep hs2 p) := fun p ↦ by
    rw [Metric.continuous_iff]
    intro u ε hε
    let C_emb : ℝ :=
      ‖Wkp.toZeroAtInfty (E := E3) (k := 2) TauCeti.SpacetimeSobolev.finrank_E3_lt_four‖
    refine ⟨ε / (C_emb + 1), div_pos hε (by positivity), fun v huv ↦ ?_⟩
    rw [Real.dist_eq, ← Pi.sub_apply, ← TauCeti.SpacetimeSobolev.sub_continuousRep]
    have hle := (v.1 - u.1).abs_continuousRep_le hs2 p
    have hnorm_eq : ‖v.1 - u.1‖ = dist v u := by
      change ‖v - u‖ = dist v u
      rw [dist_eq_norm v u]
    have hle' : |(v.1 - u.1).continuousRep hs2 p| ≤ C_emb * dist v u := by
      simpa only [hnorm_eq] using hle
    have hlt : C_emb * dist v u < (C_emb + 1) * (ε / (C_emb + 1)) := by
      rcases eq_or_lt_of_le (norm_nonneg (Wkp.toZeroAtInfty (E := E3) (k := 2)
        TauCeti.SpacetimeSobolev.finrank_E3_lt_four)) with h0 | hpos
      · have hC0 : C_emb = 0 := h0.symm
        rw [hC0, zero_mul, zero_add, one_mul, div_one]
        exact hε
      · have h1 : C_emb * dist v u < C_emb * (ε / (C_emb + 1)) :=
          mul_lt_mul_of_pos_left huv hpos
        have h2 : C_emb * (ε / (C_emb + 1)) < (C_emb + 1) * (ε / (C_emb + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one C_emb) (div_pos hε (by positivity))
        exact h1.trans h2
    exact hle'.trans_lt (hlt.trans_eq (mul_div_cancel₀ ε (by positivity)))
  have hK_eq : K_cone = Metric.closedBall (0 : obsSourceSubmodule (ρ + T) s T) (2 * C₁ * ‖f‖) ∩
      ⋂ p ∈ {p : Spacetime3 | p.snd ∈ Set.Icc 0 T ∧ ρ + p.snd < ‖p.fst‖},
        (fun u : obsSourceSubmodule (ρ + T) s T ↦ u.1.continuousRep hs2 p) ⁻¹' {0} := by
    ext u
    simp only [K_cone, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred, and_imp]
  have hK_closed : IsClosed K_cone := by
    rw [hK_eq]
    exact isClosed_closedBall.inter
      (isClosed_biInter fun p _ ↦ isClosed_singleton.preimage (hcont_pt p))
  have hK_complete : IsComplete K_cone :=
    @IsClosed.isComplete _ _ (HyperbolicWave.completeSpace_obsSourceSubmodule (ρ + T) s T)
      K_cone hK_closed
  have h0_mem : (0 : obsSourceSubmodule (ρ + T) s T) ∈ K_cone :=
    ⟨by rw [norm_zero]; positivity, fun p _ _ ↦ by
      change (0 : TauCeti.SpacetimeSobolev ⊤ s T).continuousRep hs2 p = 0
      rw [TauCeti.SpacetimeSobolev.zero_continuousRep, Pi.zero_apply]⟩
  have hS1_cone : ∀ q : Spacetime3, q.snd ∈ Set.Icc 0 T → ρ + q.snd < ‖q.fst‖ →
      (S₁ f).1.continuousRep hs2 q = 0 := by
    intro q hqt hqx
    let r₁ : ℝ := (‖q.fst‖ - (ρ + q.snd)) / 2
    have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
    have hf0 : ∀ τ ∈ Set.Ioo (0 : ℝ) q.snd, ∀ᵐ y : E3 ∂volume,
        ‖y - q.fst‖ ≤ r₁ + (q.snd - τ) →
          (Wkp.value s (f.1.evalTime τ) : E3 → ℝ) y = 0 := fun τ hτ ↦ by
      filter_upwards [f.1.evalTime_ae_eq_continuousRep hs2 τ] with y hy hy_ball
      have htri : ‖q.fst‖ ≤ ‖y‖ + ‖y - q.fst‖ := by
        simpa only [sub_add_cancel] using norm_add_le (q.fst - y) y |>.trans_eq (by
          rw [add_comm, norm_sub_rev])
      have hfar : ρ < ‖y‖ := by dsimp only [r₁] at hy_ball; linarith [hτ.1]
      rw [hy]
      exact obsSourceSubmodule_continuousRep_eq_zero hs2 f
        (by simpa only [mkSpacetime_fst] using hfar)
    have hvan := HyperbolicWave.isLinearWaveSolution_vanish_movingBall hV.continuous hs2 hT hqt hr₁
      q.fst (isLinearWaveSolution_linearWavePropOp hT hV hs2 f) hf0
      q.snd ⟨hqt.1, le_rfl⟩ q.fst (by simp only [sub_self, norm_zero, add_zero]; positivity)
    simpa only [mkSpacetime_snd_fst] using hvan
  have hS2_cone : ∀ (G : obsSourceSubmodule (ρ + T) s T),
      (∀ p : Spacetime3, p.snd ∈ Set.Icc 0 T → ρ + p.snd < ‖p.fst‖ → G.1.continuousRep hs2 p = 0) →
      ∀ q : Spacetime3, q.snd ∈ Set.Icc 0 T → ρ + q.snd < ‖q.fst‖ →
        (S₂ G).1.continuousRep hs2 q = 0 := by
    intro G hG q hqt hqx
    let r₁ : ℝ := (‖q.fst‖ - (ρ + q.snd)) / 2
    have hr₁ : 0 < r₁ := by dsimp only [r₁]; linarith
    have hG0 : ∀ τ ∈ Set.Ioo (0 : ℝ) q.snd, ∀ᵐ y : E3 ∂volume,
        ‖y - q.fst‖ ≤ r₁ + (q.snd - τ) →
          (Wkp.value s (G.1.evalTime τ) : E3 → ℝ) y = 0 := fun τ hτ ↦ by
      filter_upwards [G.1.evalTime_ae_eq_continuousRep hs2 τ] with y hy hy_ball
      have htri : ‖q.fst‖ ≤ ‖y‖ + ‖y - q.fst‖ := by
        simpa only [sub_add_cancel] using norm_add_le (q.fst - y) y |>.trans_eq (by
          rw [add_comm, norm_sub_rev])
      have hfar : ρ + τ < ‖y‖ := by dsimp only [r₁] at hy_ball; linarith
      rw [hy]
      exact hG (mkSpacetime τ y)
        (by simpa only [mkSpacetime_snd] using ⟨hτ.1.le, hτ.2.le.trans hqt.2⟩)
        (by simpa only [mkSpacetime_snd, mkSpacetime_fst] using hfar)
    have hvan := HyperbolicWave.isLinearWaveSolution_vanish_movingBall hV.continuous hs2 hT hqt hr₁
      q.fst (isLinearWaveSolution_linearWavePropOp hT hV hs2 G) hG0
      q.snd ⟨hqt.1, le_rfl⟩ q.fst (by simp only [sub_self, norm_zero, add_zero]; positivity)
    simpa only [mkSpacetime_snd_fst] using hvan
  have hS2_mem : ∀ (G : obsSourceSubmodule (ρ + T) s T),
      (∀ p : Spacetime3, p.snd ∈ Set.Icc 0 T → ρ + p.snd < ‖p.fst‖ → G.1.continuousRep hs2 p = 0) →
      (S₂ G).1 ∈ obsSourceSubmodule (ρ + T) s T := by
    intro G hG
    rw [mem_obsSourceSubmodule_iff]
    refine TauCeti.SpacetimeSobolev.eq_zero_of_evalTime_eq_zero hT _ fun t ht ↦ ?_
    rw [TauCeti.SpacetimeSobolev.restrictSpatial_evalTime]
    apply Wkp.ext s
    rw [← Wkp.valueL_apply s 0, map_zero]
    apply Lp.ext
    let W := extComplOpens (⊤ : Opens E3)
      (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ + T))
    let hle := extComplOpens_le (⊤ : Opens E3)
      (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ + T))
    have hae_zero : ∀ᵐ x : E3 ∂(volume : Measure E3).restrict (W : Set E3),
        (S₂ G).1.continuousRep hs2 (mkSpacetime t x) = 0 := by
      filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hxW
      have hx_gt : ρ + T < ‖x‖ := by
        have hx_not := ((coe_extComplOpens (⊤ : Opens E3)
          (Metric.isClosed_closedBall (x := (0 : E3)) (ε := ρ + T))).subset hxW).1
        rwa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx_not
      exact hS2_cone G hG (mkSpacetime t x) (by simpa only [mkSpacetime_snd] using ht)
        (by simpa only [mkSpacetime_snd, mkSpacetime_fst] using by linarith [ht.2])
    have hl0 : ((0 : Lp ℝ 2 ((volume : Measure E3).restrict (W : Set E3))) : E3 → ℝ) =ᵐ[
        (volume : Measure E3).restrict (W : Set E3)] 0 :=
      Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict (W : Set E3))
    filter_upwards [Wkp.value_restrictL_ae (mu := volume) (p := 2) hle s ((S₂ G).1.evalTime t),
      ae_restrict_of_ae ((S₂ G).1.evalTime_ae_eq_continuousRep hs2 t), hae_zero, hl0]
      with x h1 h2 h3 h0
    rw [h1, h2, h3, h0, Pi.zero_apply]
  have hMop_cone : ∀ u ∈ K_cone, ∀ p : Spacetime3,
      p.snd ∈ Set.Icc 0 T → ρ + p.snd < ‖p.fst‖ →
      (M_op ![u, u, u]).1.continuousRep hs2 p = 0 := by
    intro u hu p hp1 hp2
    rw [cubicWaveProdOp_continuousRep hT hh hs3 ![u, u, u] hp1, Fin.prod_univ_three]
    have hu0 : u.1.continuousRep hs2 p = 0 := hu.2 p hp1 hp2
    change h p * (u.1.continuousRep hs2 p * u.1.continuousRep hs2 p *
      u.1.continuousRep hs2 p) = 0
    rw [hu0, zero_mul, mul_zero, mul_zero]
  classical
  let Φ : obsSourceSubmodule (ρ + T) s T → obsSourceSubmodule (ρ + T) s T := fun u ↦
    if hu : u ∈ K_cone
    then S₁ f - ⟨(S₂ (M_op ![u, u, u])).1, hS2_mem (M_op ![u, u, u]) (hMop_cone u hu)⟩
    else S₁ f
  have hΦ_val : ∀ {u}, u ∈ K_cone → (Φ u).1 = (S₁ f).1 - (S₂ (M_op ![u, u, u])).1 := by
    intro u hu
    dsimp only [Φ]
    split_ifs
    rfl
  have hf_le : ‖f‖ ≤ ϱ := (mem_sourceBall_iff f).mp hf
  have hS1_norm : ‖S₁ f‖ ≤ C₁ * ‖f‖ :=
    (S₁.le_opNorm f).trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg f))
  have hS2_nl_bound : ∀ u v : obsSourceSubmodule (ρ + T) s T,
      ‖u‖ ≤ 2 * C₁ * ‖f‖ → ‖v‖ ≤ 2 * C₁ * ‖f‖ →
      ‖(S₂ (M_op ![u, u, u] - M_op ![v, v, v])).1‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u v hu_n hv_n
    have hdiff_eq : M_op ![u, u, u] - M_op ![v, v, v] =
        M_op ![u - v, u, u] + M_op ![v, u - v, u] + M_op ![v, v, u - v] := by
      rw [multilinear3_sub_fst, multilinear3_sub_snd, multilinear3_sub_thd]
      abel
    have hb : 2 * C₁ * ‖f‖ ≤ 2 * C₁ * ϱ :=
      mul_le_mul_of_nonneg_left hf_le (by positivity)
    have hu_b : ‖u‖ ≤ 2 * C₁ * ϱ := hu_n.trans hb
    have hv_b : ‖v‖ ≤ 2 * C₁ * ϱ := hv_n.trans hb
    have h1 : ‖M_op ![u - v, u, u]‖ ≤ (C_alg * M_coeff) * (4 * C₁ ^ 2 * ϱ ^ 2) * ‖u - v‖ :=
      (multilinear3_bound_of_le M_op hna le_rfl hu_b hu_b).trans_eq (by ring)
    have h2 : ‖M_op ![v, u - v, u]‖ ≤ (C_alg * M_coeff) * (4 * C₁ ^ 2 * ϱ ^ 2) * ‖u - v‖ :=
      (multilinear3_bound_of_le M_op hna hv_b le_rfl hu_b).trans_eq (by ring)
    have h3 : ‖M_op ![v, v, u - v]‖ ≤ (C_alg * M_coeff) * (4 * C₁ ^ 2 * ϱ ^ 2) * ‖u - v‖ :=
      (multilinear3_bound_of_le M_op hna hv_b hv_b le_rfl).trans_eq (by ring)
    have hsum : ‖M_op ![u, u, u] - M_op ![v, v, v]‖ ≤
        (C_alg * M_coeff) * (12 * C₁ ^ 2 * ϱ ^ 2) * ‖u - v‖ := by
      rw [hdiff_eq]
      grw [norm_add_le, norm_add_le]
      linarith
    have hS2_le : ‖(S₂ (M_op ![u, u, u] - M_op ![v, v, v])).1‖ ≤
        C₂ * ‖M_op ![u, u, u] - M_op ![v, v, v]‖ := by
      change ‖S₂ (M_op ![u, u, u] - M_op ![v, v, v])‖ ≤ _
      exact (S₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _))
    have hconst : C₂ * ((C_alg * M_coeff) * (12 * C₁ ^ 2 * ϱ ^ 2)) ≤ 1 / 2 := by
      linarith [hϱ_sq_bound]
    calc ‖(S₂ (M_op ![u, u, u] - M_op ![v, v, v])).1‖
        ≤ C₂ * ((C_alg * M_coeff) * (12 * C₁ ^ 2 * ϱ ^ 2) * ‖u - v‖) :=
          hS2_le.trans (mul_le_mul_of_nonneg_left hsum hC2_pos.le)
      _ = (C₂ * ((C_alg * M_coeff) * (12 * C₁ ^ 2 * ϱ ^ 2))) * ‖u - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg _)
  have hΦ_maps : MapsTo Φ K_cone K_cone := by
    intro u hu
    refine ⟨?_, fun p hp1 hp2 ↦ ?_⟩
    · have hΦu_norm : ‖Φ u‖ = ‖(Φ u).1‖ := rfl
      rw [hΦu_norm, hΦ_val hu]
      have hM0 : M_op ![0, 0, 0] = 0 := M_op.map_coord_zero 0 (by simp)
      have hS2_u : ‖(S₂ (M_op ![u, u, u])).1‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
        simpa only [hM0, sub_zero] using hS2_nl_bound u 0 hu.1 (by rw [norm_zero]; positivity)
      have hS2_bound : ‖(S₂ (M_op ![u, u, u])).1‖ ≤ C₁ * ‖f‖ :=
        hS2_u.trans (by linarith [hu.1])
      have hS1_val : ‖(S₁ f).1‖ ≤ C₁ * ‖f‖ := hS1_norm
      exact (norm_sub_le _ _).trans (by linarith)
    · have hval : (Φ u).1.continuousRep hs2 p =
          (S₁ f).1.continuousRep hs2 p - (S₂ (M_op ![u, u, u])).1.continuousRep hs2 p := by
        rw [hΦ_val hu, ← Pi.sub_apply, ← TauCeti.SpacetimeSobolev.sub_continuousRep]
      rw [hval, hS1_cone p hp1 hp2, hS2_cone (M_op ![u, u, u]) (hMop_cone u hu) p hp1 hp2,
        sub_zero]
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ K_cone K_cone) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
    have hdist : dist (hΦ_maps.restrict Φ K_cone K_cone u)
          (hΦ_maps.restrict Φ K_cone K_cone v) =
        ‖(Φ u.1).1 - (Φ v.1).1‖ := by
      change dist (Φ u.1) (Φ v.1) = _
      rw [dist_eq_norm]
      rfl
    rw [hdist, hΦ_val u.2, hΦ_val v.2,
      show ((S₁ f).1 - (S₂ (M_op ![u.1, u.1, u.1])).1) -
          ((S₁ f).1 - (S₂ (M_op ![v.1, v.1, v.1])).1) =
        -((S₂ (M_op ![u.1, u.1, u.1] - M_op ![v.1, v.1, v.1])).1) by
          rw [map_sub S₂, Submodule.coe_sub]; abel,
      norm_neg]
    have hdist_uv : dist u v = ‖u.1 - v.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
    rw [hdist_uv]
    exact (hS2_nl_bound u.1 v.1 u.2.1 v.2.1).trans_eq (by norm_num)
  obtain ⟨u, hu_mem, hu_fix, -, -⟩ :=
    hΦ_contr.exists_fixedPoint' hK_complete hΦ_maps h0_mem (edist_ne_top _ _)
  have hu_eq : u.1 = (S₁ f).1 - (S₂ (M_op ![u, u, u])).1 := by
    have h1 : (Φ u).1 = u.1 := congrArg Subtype.val hu_fix
    rw [← h1, hΦ_val hu_mem]
  have hu_sol : IsCubicWaveSolution V h hs2 f.1 u.1 := by
    have ha_sol := isLinearWaveSolution_linearWavePropOp hT hV hs2 f
    have hb_sol := isLinearWaveSolution_linearWavePropOp hT hV hs2 (M_op ![u, u, u])
    have hab_sol : IsLinearWaveSolution V hs2 (f.1 - (M_op ![u, u, u]).1) u.1 := by
      rw [hu_eq]
      exact ha_sol.sub hb_sol
    rw [isLinearWaveSolution_iff] at hab_sol
    rw [isCubicWaveSolution_iff]
    refine ⟨hab_sol.1, hab_sol.2.1, fun t ht ↦ ?_⟩
    have hval_sub : Wkp.value s ((f.1 - (M_op ![u, u, u]).1).evalTime t) =
        Wkp.value s (f.1.evalTime t) - Wkp.value s ((M_op ![u, u, u]).1.evalTime t) := by
      rw [TauCeti.SpacetimeSobolev.sub_evalTime, ← Wkp.valueL_apply, map_sub, Wkp.valueL_apply,
        Wkp.valueL_apply]
    have hcoe_sub : ((Wkp.value s (f.1.evalTime t) -
          Wkp.value s ((M_op ![u, u, u]).1.evalTime t) :
          Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
        =ᵐ[volume] fun x ↦
          (Wkp.value s (f.1.evalTime t) : E3 → ℝ) x -
            (Wkp.value s ((M_op ![u, u, u]).1.evalTime t) : E3 → ℝ) x := by
      have hraw := Lp.coeFn_sub (Wkp.value s (f.1.evalTime t))
        (Wkp.value s ((M_op ![u, u, u]).1.evalTime t))
      simp only [Opens.coe_top, Measure.restrict_univ] at hraw
      filter_upwards [hraw] with x hx
      rw [hx, Pi.sub_apply]
    filter_upwards [hab_sol.2.2 t ht, hcoe_sub,
      cubicWaveProdOp_evalTime_ae_eq hT hh hs3 ![u, u, u]
        ⟨ht.1.le, ht.2.le⟩] with x hx hsub hmop
    rw [hval_sub, hsub] at hx
    rw [Fin.prod_univ_three] at hmop
    have hprod_eq : h (mkSpacetime t x) *
        ((![u, u, u] 0).1.continuousRep (by omega : 2 ≤ s) (mkSpacetime t x) *
          (![u, u, u] 1).1.continuousRep (by omega : 2 ≤ s) (mkSpacetime t x) *
          (![u, u, u] 2).1.continuousRep (by omega : 2 ≤ s) (mkSpacetime t x)) =
        h (mkSpacetime t x) * (u.1.continuousRep hs2 (mkSpacetime t x)) ^ 3 := by
      change h (mkSpacetime t x) *
          (u.1.continuousRep hs2 (mkSpacetime t x) * u.1.continuousRep hs2 (mkSpacetime t x) *
            u.1.continuousRep hs2 (mkSpacetime t x)) =
        h (mkSpacetime t x) * (u.1.continuousRep hs2 (mkSpacetime t x)) ^ 3
      ring
    rw [hmop, hprod_eq] at hx
    linear_combination hx
  have huniq : HasUniqueCubicWaveSolution V h hs2 f.1 := by
    rw [hasUniqueCubicWaveSolution_def]
    refine ⟨u.1, hu_sol, fun v hv ↦ ?_⟩
    have hv_sol : IsCubicWaveSolution V h hs2 f.1 v := hv
    have hu_sol' := hu_sol
    rw [isCubicWaveSolution_iff] at hv_sol hu_sol'
    let w := v - u.1
    let V_eff : Spacetime3 → ℝ := fun z ↦
      V z + h z * ((v.continuousRep hs2 z) ^ 2 +
        v.continuousRep hs2 z * u.1.continuousRep hs2 z + (u.1.continuousRep hs2 z) ^ 2)
    have hVeff_cont : Continuous V_eff :=
      hV.continuous.add (hh.continuous.mul ((((v.continuous_continuousRep hs2).pow 2).add
        ((v.continuous_continuousRep hs2).mul (u.1.continuous_continuousRep hs2))).add
        ((u.1.continuous_continuousRep hs2).pow 2)))
    have hw_lin : IsLinearWaveSolution V_eff hs2 0 w := by
      rw [isLinearWaveSolution_iff]
      refine ⟨?_, ?_, fun t ht ↦ ?_⟩
      · rw [TauCeti.SpacetimeSobolev.sub_evalTime, hv_sol.1, hu_sol'.1, sub_self]
      · rw [TauCeti.SpacetimeSobolev.sub_dt1, hv_sol.2.1, hu_sol'.2.1, sub_self]
      · have hbox : w.boxSlice hs2 t = v.boxSlice hs2 t - u.1.boxSlice hs2 t :=
          TauCeti.SpacetimeSobolev.sub_boxSlice v u.1 hs2 t
        have hbox_ae : ((v.boxSlice hs2 t - u.1.boxSlice hs2 t :
            Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) : E3 → ℝ)
            =ᵐ[volume] fun x ↦ (v.boxSlice hs2 t : E3 → ℝ) x -
              (u.1.boxSlice hs2 t : E3 → ℝ) x := by
          have hraw := Lp.coeFn_sub (v.boxSlice hs2 t) (u.1.boxSlice hs2 t)
          simp only [Opens.coe_top, Measure.restrict_univ] at hraw
          filter_upwards [hraw] with x hx
          rw [hx, Pi.sub_apply]
        have hz_ae : (Wkp.value s ((0 : TauCeti.SpacetimeSobolev ⊤ s T).evalTime t) : E3 → ℝ)
            =ᵐ[volume] 0 := by
          rw [TauCeti.SpacetimeSobolev.zero_evalTime, ← Wkp.valueL_apply, map_zero]
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.coeFn_zero ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))
        filter_upwards [hv_sol.2.2 t ht, hu_sol'.2.2 t ht, hbox_ae, hz_ae] with x hvx hux hb hz
        rw [hbox, hb, hz, Pi.zero_apply]
        dsimp only [w, V_eff]
        rw [TauCeti.SpacetimeSobolev.sub_continuousRep, Pi.sub_apply]
        linear_combination hvx - hux
    have hw0 : w = 0 := HyperbolicWave.eq_zero_of_isLinearWaveSolution_continuous hVeff_cont hs2 hT
      hw_lin
    exact sub_eq_zero.mp hw0
  have hsol_eq : cubicWaveSolution V h hs2 f.1 = u.1 := hu_sol.cubicWaveSolution_eq huniq
  refine ⟨huniq, hsol_eq ▸ u.2, ?_⟩
  rw [hsol_eq]
  exact hu_mem.1

end CanonicalWaveOperators

end PaperLib

end
end
