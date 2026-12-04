/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import PaperLib.Analysis.MumfordShah.BlowUp
public import PaperLib.Analysis.MumfordShah.Cracktip
public import PaperLib.Analysis.MumfordShah.CurveNetwork
public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.CalculusOfVariations.MumfordShah.RegularArcDecay
import PaperLib.Analysis.MumfordShah.Dirichlet
import PaperLib.Analysis.MumfordShah.HalfLineRigidity
import PaperLib.Analysis.MumfordShah.LocalGeometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Blow-Up Compactness at an Interior $C^1$ Loose End

This module establishes the analytic and geometric compactness ingredients for planar Dirichlet
Mumford–Shah minimizers at an interior $C^1$ loose end normalized to the origin with negative real
tangent:

1. **Spherical-barrier density upper bound**
   (`PaperLib.MumfordShah.dirichletEnergyOn_add_hausdorffMeasure_ball_le_two_pi`):
   for every Dirichlet minimizer `(u, K)` on `(B, g)` and every closed disk `closedBall x ρ ⊆ B`,
   `∫_{B_ρ(x) \ K} ‖Du‖² + μH[1](K ∩ B_ρ(x)) ≤ 2π ρ`.
2. **Interior harmonic representative**
   (`PaperLib.MumfordShah.exists_harmonicOnNhd_ae_eq_of_isMSDirichletMinimizer`):
   on the open complement `B \ K`, `u` agrees almost everywhere with a classical harmonic function.
3. **Normalized $C^1$ loose-end geometry** (`PaperLib.MumfordShah.IsNormalizedC1LooseEndAtZero`):
   cone containment near `0`, Kuratowski convergence `r_n⁻¹ K → cracktipSet`, and the radial lower
   length bound `μH[1]((r⁻¹ K) ∩ B_R(0)) ≥ R`.
4. **Harmonic blow-up compactness** (`PaperLib.MumfordShah.exists_looseEnd_harmonic_blowUp`):
   extraction of a rescaling sequence `r_n → 0⁺`, additive shifts `c_n`, and a harmonic limit
   `uLim` on `Complex.slitPlane = cracktipSetᶜ` with locally uniform convergence of values and
   derivatives, linear Dirichlet-energy growth `≤ 2π R`, and `IsMSBlowUp u K 0 uLim cracktipSet`.

## Main definitions

- `PaperLib.MumfordShah.IsNormalizedC1LooseEndAtZero`: a closed set `K` with a $C^1$ loose end at
  `0` whose initial tangent points along the negative real axis.

## Main results

- `PaperLib.MumfordShah.dirichletEnergyOn_add_hausdorffMeasure_ball_le_two_pi`
- `PaperLib.MumfordShah.exists_harmonicOnNhd_ae_eq_of_isMSDirichletMinimizer`
- `PaperLib.MumfordShah.IsNormalizedC1LooseEndAtZero.exists_cone_bound`
- `PaperLib.MumfordShah.IsNormalizedC1LooseEndAtZero.kuratowskiLim_cracktipSet`
- `PaperLib.MumfordShah.IsNormalizedC1LooseEndAtZero.hausdorffMeasure_rescale_ball_ge`
- `PaperLib.MumfordShah.exists_looseEnd_harmonic_blowUp`

## References

- A. Bonnet, *On the regularity of edges in image segmentation*, Ann. Inst. H. Poincaré C Anal.
  Non Linéaire **13** (1996), 485–528, DOI: `10.1016/s0294-1449(16)30111-1`.
- G. David, *Singular Sets of Minimizers for the Mumford–Shah Functional*, Progress in Mathematics
  **233**, Birkhäuser, 2005, ISBN `978-3-7643-7182-1`, DOI: `10.1007/b137039`.
- C. De Lellis and M. Focardi, *The Regularity Theory for the Mumford–Shah Functional on the
  Plane*, EMS Monographs in Mathematics, EMS Press, 2025, Chapter 2.
-/

public section

namespace PaperLib.MumfordShah

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace MeasureTheory NNReal Pointwise

/-! ### Step 1: Spherical-barrier density upper bound -/

/-- **Spherical-barrier density upper bound.** For any Dirichlet Mumford–Shah minimizer `(u, K)`
on `(B, g)` and any closed disk `closedBall x ρ ⊆ B` (`0 < ρ`), the local Mumford–Shah energy
inside `ball x ρ` is at most `2 * π * ρ`. -/
theorem dirichletEnergyOn_add_hausdorffMeasure_ball_le_two_pi
    {B K : Set ℂ} {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K)
    {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ B) :
    dirichletEnergyOn (Opens.interior Kᶜ)
        (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) (ball x ρ \ K) +
      μH[1] (K ∩ ball x ρ) ≤ ENNReal.ofReal (2 * Real.pi * ρ) := by
  classical
  have _ := hρ
  have hadm := hmin.isMSDirichletAdmissible
  have hKc : IsClosed K := hadm.isClosed
  let v : ℂ → ℝ := fun z ↦ if z ∈ ball x ρ then 0 else u z
  let J : Set ℂ := (K \ ball x ρ) ∪ sphere x ρ
  have hJc : IsClosed J := (hKc.inter isOpen_ball.isClosed_compl).union isClosed_sphere
  have hJsub : J ⊆ closure B := by
    rintro z (⟨hzK, _⟩ | hzs)
    · exact hadm.subset_closure hzK
    · exact subset_closure (hball (sphere_subset_closedBall hzs))
  have hJ_compl : Jᶜ = ball x ρ ∪ ((closedBall x ρ)ᶜ ∩ Kᶜ) := by
    ext z
    simp only [J, mem_compl_iff, mem_union, Set.mem_sdiff, not_or, not_and, not_not,
      mem_inter_iff, mem_ball, mem_sphere, mem_closedBall]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hlt : dist z x < ρ
      · exact Or.inl hlt
      · exact Or.inr ⟨not_le.2 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h2)), fun hzK ↦ hlt (h1 hzK)⟩
    · rintro (hlt | ⟨hgt, hzK⟩)
      · exact ⟨fun _ ↦ hlt, hlt.ne⟩
      · exact ⟨fun h ↦ False.elim (hzK h), (not_le.1 hgt).ne'⟩
  have hv_wkp : TauCeti.MemWkpLoc 2 Jᶜ 1 (Set.piecewise B v g) := by
    let O : Bool → Opens ℂ := fun b ↦
      if b then ⟨ball x ρ, isOpen_ball⟩
      else ⟨(closedBall x ρ)ᶜ ∩ Kᶜ, isClosed_closedBall.isOpen_compl.inter hKc.isOpen_compl⟩
    have hcov : Jᶜ ⊆ ⋃ b, (O b : Set ℂ) := by
      rw [hJ_compl]; rintro z (hz | hz)
      · exact mem_iUnion.2 ⟨true, hz⟩
      · exact mem_iUnion.2 ⟨false, hz⟩
    refine (TauCeti.memWkpLoc_iff_forall_inter O hcov).2 fun b ↦ ?_
    cases b
    · have hsub : Jᶜ ∩ (O false : Set ℂ) ⊆ Kᶜ := fun _ hz ↦ hz.2.2
      refine (hadm.memWkpLoc.mono hsub).congr_ae ?_
      filter_upwards [ae_restrict_mem (hJc.isOpen_compl.inter (O false).isOpen).measurableSet]
        with z hz
      have hnot : z ∉ ball x ρ := fun hb ↦ hz.2.1 (ball_subset_closedBall hb)
      simp only [Set.piecewise, v, hnot, ↓reduceIte]
    · refine (TauCeti.memWkpLoc_const (0 : ℝ)).congr_ae ?_
      filter_upwards [ae_restrict_mem (hJc.isOpen_compl.inter (O true).isOpen).measurableSet]
        with z hz
      have hzb : z ∈ ball x ρ := hz.2
      have hzB : z ∈ B := hball (ball_subset_closedBall hzb)
      simp only [Set.piecewise, v, hzB, hzb, ↓reduceIte]
  obtain ⟨Du, hDu, -⟩ := exists_weakFDeriv_of_isMSDirichletMinimizer hmin
  have hKc_int : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKc.isOpen_compl.interior_eq
  have hJc_int : (Opens.interior Jᶜ : Set ℂ) = Jᶜ := hJc.isOpen_compl.interior_eq
  obtain ⟨Dv, hDv, -⟩ :=
    (by simpa only [hJc_int] using hv_wkp : TauCeti.MemWkpLoc 2
      (Opens.interior Jᶜ : Set ℂ) 1 (Set.piecewise B v g)).exists_weakFDeriv_of_isOpen
  have hDv_ball : Dv =ᵐ[volume.restrict (ball x ρ)] 0 := by
    have hsub : (⟨ball x ρ, isOpen_ball⟩ : Opens ℂ) ≤ Opens.interior Jᶜ := by
      intro z hz; change z ∈ (Opens.interior Jᶜ : Set ℂ); rw [hJc_int, hJ_compl]; exact Or.inl hz
    have h0_b : TauCeti.HasWeakFDerivOn volume ⟨ball x ρ, isOpen_ball⟩
        (fun _ : ℂ ↦ (0 : ℝ)) 0 := by
      simpa [fderiv_const] using (contDiffOn_const (c := (0 : ℝ))).hasWeakFDerivOn_fderiv
        (Ω := (⟨ball x ρ, isOpen_ball⟩ : Opens ℂ))
    have hae : Set.piecewise B v g =ᵐ[volume.restrict (ball x ρ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hzB : z ∈ B := hball (ball_subset_closedBall hz)
      simp only [Set.piecewise, v, hzB, hz, ↓reduceIte]
    exact ((hDv.mono hsub).congr_ae hae).ae_eq h0_b
  have hDv_out : Dv =ᵐ[volume.restrict ((closedBall x ρ)ᶜ ∩ Kᶜ)] Du := by
    have hUo : IsOpen ((closedBall x ρ)ᶜ ∩ Kᶜ) :=
      isClosed_closedBall.isOpen_compl.inter hKc.isOpen_compl
    have hsubJ : (⟨(closedBall x ρ)ᶜ ∩ Kᶜ, hUo⟩ : Opens ℂ) ≤ Opens.interior Jᶜ := by
      intro z hz; change z ∈ (Opens.interior Jᶜ : Set ℂ); rw [hJc_int, hJ_compl]; exact Or.inr hz
    have hsubK : (⟨(closedBall x ρ)ᶜ ∩ Kᶜ, hUo⟩ : Opens ℂ) ≤ Opens.interior Kᶜ := by
      intro z hz; change z ∈ (Opens.interior Kᶜ : Set ℂ); rw [hKc_int]; exact hz.2
    have hae : Set.piecewise B v g =ᵐ[volume.restrict ((closedBall x ρ)ᶜ ∩ Kᶜ)]
        Set.piecewise B u g := by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with z hz
      have hnot : z ∉ ball x ρ := fun hb ↦ hz.1 (ball_subset_closedBall hb)
      simp only [Set.piecewise, v, hnot, ↓reduceIte]
    exact ((hDv.mono hsubJ).congr_ae hae).ae_eq (hDu.mono hsubK)
  have hBJ_eq : B \ J = ((B \ closedBall x ρ) \ K) ∪ ball x ρ := by
    ext z
    simp only [J, Set.mem_sdiff, mem_union, mem_ball, mem_sphere, mem_closedBall, not_or, not_and,
      not_not]
    constructor
    · rintro ⟨hzB, h1, h2⟩
      by_cases hlt : dist z x < ρ
      · exact Or.inr hlt
      · exact Or.inl ⟨⟨hzB, not_le.2 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h2))⟩,
          fun hzK ↦ hlt (h1 hzK)⟩
    · rintro (⟨⟨hzB, hgt⟩, hzK⟩ | hlt)
      · exact ⟨hzB, fun h ↦ False.elim (hzK h), (not_le.1 hgt).ne'⟩
      · exact ⟨hball (ball_subset_closedBall hlt), fun _ ↦ hlt, hlt.ne⟩
  set pw := @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))
  have hD_v : dirichletEnergyOn (Opens.interior Jᶜ) (Set.piecewise B v g) (B \ J) =
      dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) := by
    have hdisj : Disjoint ((B \ closedBall x ρ) \ K) (ball x ρ) :=
      disjoint_left.2 fun _ hz1 hzb ↦ hz1.1.2 (ball_subset_closedBall hzb)
    have hsubJ' : B \ J ⊆ (Opens.interior Jᶜ : Set ℂ) := by rw [hJc_int]; exact fun _ h ↦ h.2
    have hsubK' : (B \ closedBall x ρ) \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
      rw [hKc_int]; exact fun _ h ↦ h.2
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv hsubJ',
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsubK',
      hBJ_eq, lintegral_union isOpen_ball.measurableSet hdisj]
    have hzero : ∫⁻ z in ball x ρ, ENNReal.ofReal (‖Dv z‖ ^ 2) ∂volume = 0 := by
      have hae : (fun z ↦ ENNReal.ofReal (‖Dv z‖ ^ 2)) =ᵐ[volume.restrict (ball x ρ)]
          fun _ ↦ 0 := hDv_ball.mono fun z hz ↦ by simp [hz]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hzero, add_zero]
    have hsub_out : (B \ closedBall x ρ) \ K ⊆ (closedBall x ρ)ᶜ ∩ Kᶜ :=
      fun _ hz ↦ ⟨hz.1.2, hz.2⟩
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_out hDv_out] with z hz
    rw [hz]
  have hH_J : μH[1] J ≤ μH[1] (K \ ball x ρ) + ENNReal.ofReal (2 * Real.pi * ρ) :=
    (measure_union_le _ _).trans (by rw [hausdorffMeasure_one_sphere])
  have hD_v_le : dirichletEnergyOn (Opens.interior Jᶜ) (Set.piecewise B v g) (B \ J) ≤
      dirichletEnergyOn (Opens.interior Kᶜ) pw (B \ K) := by
    rw [hD_v]; exact dirichletEnergyOn_mono_set (sdiff_subset_sdiff_left sdiff_subset)
  have hE_u_lt : msDirichletEnergy B g u K < ⊤ := hadm.msDirichletEnergy_lt_top
  rw [msDirichletEnergy_def] at hE_u_lt
  have hE_v_lt : msDirichletEnergy B g v J < ⊤ := by
    rw [msDirichletEnergy_def]
    exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hD_v_le (lt_of_le_of_lt le_self_add hE_u_lt),
      lt_of_le_of_lt hH_J (ENNReal.add_lt_top.2
        ⟨lt_of_le_of_lt (measure_mono sdiff_subset) hadm.hausdorffMeasure_lt_top,
          ENNReal.ofReal_lt_top⟩)⟩
  have hle := hmin.energy_le (isMSDirichletAdmissible_iff.2 ⟨hJc, hJsub, hv_wkp, hE_v_lt⟩)
  rw [msDirichletEnergy_def, msDirichletEnergy_def, hD_v] at hle
  have hD_split : dirichletEnergyOn (Opens.interior Kᶜ) pw (ball x ρ \ K) +
        dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) ≤
      dirichletEnergyOn (Opens.interior Kᶜ) pw (B \ K) := by
    have hdisj : Disjoint ((B \ closedBall x ρ) \ K) (ball x ρ \ K) :=
      disjoint_left.2 fun _ hz1 hz2 ↦ hz1.1.2 (ball_subset_closedBall hz2.1)
    have hsub : ∀ {S : Set ℂ}, S \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := fun {_} _ h ↦ by
      rw [hKc_int]; exact h.2
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsub,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsub,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsub,
      add_comm, ← lintegral_union (isOpen_ball.sdiff hKc).measurableSet hdisj]
    refine lintegral_mono_set ?_
    rintro z (⟨⟨hzB, _⟩, hzK⟩ | ⟨hzb, hzK⟩)
    · exact ⟨hzB, hzK⟩
    · exact ⟨hball (ball_subset_closedBall hzb), hzK⟩
  have hH_split : μH[1] (K ∩ ball x ρ) + μH[1] (K \ ball x ρ) = μH[1] K := by
    rw [add_comm, ← measure_union disjoint_sdiff_inter
      (hKc.measurableSet.inter isOpen_ball.measurableSet), Set.sdiff_union_inter]
  have hcommon_ne : dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) +
      μH[1] (K \ ball x ρ) ≠ ⊤ :=
    (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (dirichletEnergyOn_mono_set
      (sdiff_subset_sdiff_left sdiff_subset)) (lt_of_le_of_lt le_self_add hE_u_lt),
      lt_of_le_of_lt (measure_mono sdiff_subset) hadm.hausdorffMeasure_lt_top⟩).ne
  refine (ENNReal.add_le_add_iff_right hcommon_ne).1 ?_
  calc (dirichletEnergyOn (Opens.interior Kᶜ) pw (ball x ρ \ K) + μH[1] (K ∩ ball x ρ)) +
        (dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) + μH[1] (K \ ball x ρ))
      = (dirichletEnergyOn (Opens.interior Kᶜ) pw (ball x ρ \ K) +
          dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K)) +
        (μH[1] (K ∩ ball x ρ) + μH[1] (K \ ball x ρ)) := by ac_rfl
    _ ≤ dirichletEnergyOn (Opens.interior Kᶜ) pw (B \ K) + μH[1] K :=
        add_le_add hD_split hH_split.le
    _ ≤ dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) + μH[1] J := hle
    _ ≤ dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) +
        (μH[1] (K \ ball x ρ) + ENNReal.ofReal (2 * Real.pi * ρ)) := add_le_add_right hH_J _
    _ = ENNReal.ofReal (2 * Real.pi * ρ) +
        (dirichletEnergyOn (Opens.interior Kᶜ) pw ((B \ closedBall x ρ) \ K) +
          μH[1] (K \ ball x ρ)) := by ac_rfl

/-! ### Step 2: Interior harmonic representative on `B \ K` -/

/-- A quadratic inequality `0 ≤ 2 t A + t² B` for all `t : ℝ` forces `A = 0`. -/
private theorem eq_zero_of_forall_two_mul_add_sq_nonneg {A B : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * A + t ^ 2 * B) : A = 0 := by
  by_contra hA
  have hB : 0 ≤ B := by
    by_contra hBn
    push Not at hBn
    let t : ℝ := max 1 ((2 * |A| + 1) / (-B))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ht_ge : (2 * |A| + 1) / (-B) ≤ t := le_max_right _ _
    have h1 : 2 * |A| + 1 ≤ t * (-B) := (div_le_iff₀ (neg_pos.2 hBn)).1 ht_ge
    have h2 : 2 * t * A + t ^ 2 * B ≤ t * (2 * |A| + t * B) := by
      have hA_le : 2 * t * A ≤ 2 * t * |A| :=
        mul_le_mul_of_nonneg_left (le_abs_self A) (by linarith)
      linarith
    have h3 : 2 * |A| + t * B ≤ -1 := by linarith
    have h4 : t * (2 * |A| + t * B) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith [h t]
  let t : ℝ := -A / (B + 1)
  have hden : 0 < B + 1 := by linarith
  have hval : 2 * t * A + t ^ 2 * B = -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 := by
    dsimp [t]; field_simp; ring
  have hneg : -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 < 0 := by
    have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
    have hnum : 0 < A ^ 2 * (B + 2) := mul_pos hA2 (by linarith)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (sq_pos_of_pos hden)
  linarith [h t, hval]

/-- **Interior harmonic representative.** On the open complement `B \ K` of a Dirichlet
Mumford–Shah minimizer `(u, K)` on `(B, g)` (with `B` open), `u` agrees almost everywhere with a
classical harmonic function `h : ℂ → ℝ`. -/
theorem exists_harmonicOnNhd_ae_eq_of_isMSDirichletMinimizer
    {B K : Set ℂ} (hBo : IsOpen B) {g u : ℂ → ℝ} (hmin : IsMSDirichletMinimizer B g u K) :
    ∃ h : ℂ → ℝ, HarmonicOnNhd h (B \ K) ∧ u =ᵐ[volume.restrict (B \ K)] h := by
  classical
  have hadm := hmin.isMSDirichletAdmissible
  have hKc : IsClosed K := hadm.isClosed
  have hBK_open : IsOpen (B \ K) := hBo.sdiff hKc
  let Ω : Opens ℂ := ⟨B \ K, hBK_open⟩
  obtain ⟨Du, hDu, hDu_L2⟩ := exists_weakFDeriv_of_isMSDirichletMinimizer hmin
  have hKc_int : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKc.isOpen_compl.interior_eq
  have hΩ_le : Ω ≤ Opens.interior Kᶜ := fun z hz ↦ by
    change z ∈ (Opens.interior Kᶜ : Set ℂ)
    rw [hKc_int]; exact hz.2
  have hpiece_ae : (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B)))
      =ᵐ[volume.restrict Ω] u := by
    filter_upwards [ae_restrict_mem hBK_open.measurableSet] with z hz
    simp only [Set.piecewise, hz.1, ↓reduceIte]
  have hDu_Ω : TauCeti.HasWeakFDerivOn volume Ω u Du := (hDu.mono hΩ_le).congr_ae hpiece_ae
  let gDu : ℂ → ℂ := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (Du z)
  have hDu_eq : Du = fun z ↦ innerSL ℝ (gDu z) := by
    funext z; ext w
    simp [gDu, innerSL_apply_apply]
  have hDu_inner : TauCeti.HasWeakFDerivOn volume Ω u (fun z ↦ innerSL ℝ (gDu z)) :=
    hDu_eq ▸ hDu_Ω
  have hweak : TauCeti.WeaklyHarmonicOn volume Ω u := by
    refine TauCeti.weaklyHarmonicOn_iff.2 ⟨hDu_Ω.locallyIntegrableOn, fun φ ↦ ?_⟩
    rw [hDu_inner.integral_laplacian_smul_eq_neg_integral_inner φ]
    suffices h0 : ∫ z, ⟪∇ (φ : ℂ → ℝ) z, gDu z⟫_ℝ ∂volume = 0 by
      rw [neg_eq_zero, h0]
    have hφ_cd : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
    have hφ_supp : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
    have hφ_sub : tsupport (φ : ℂ → ℝ) ⊆ B \ K := φ.tsupport_subset
    have hφ_zero_out : ∀ z, z ∉ B \ K → (φ : ℂ → ℝ) z = 0 := fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hφ_sub hmem)
    have hφ_wkp : TauCeti.MemWkpLoc 2 Kᶜ 1 (φ : ℂ → ℝ) :=
      (hφ_cd.of_le (by simp)).contDiffOn.memWkpLoc (Ω := ⟨Kᶜ, hKc.isOpen_compl⟩) Subset.rfl
    have hφ_weak : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ) (φ : ℂ → ℝ)
        (fderiv ℝ (φ : ℂ → ℝ)) :=
      ((hφ_cd.of_le (by simp)).contDiffOn).hasWeakFDerivOn_fderiv
    have hDφ_L2 : MemLp (fderiv ℝ (φ : ℂ → ℝ)) 2 (volume.restrict (B \ K)) := by
      have hcont : Continuous (fderiv ℝ (φ : ℂ → ℝ)) :=
        (hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_fderiv one_ne_zero
      exact (hcont.memLp_of_hasCompactSupport (μ := volume) (hφ_supp.fderiv ℝ)).restrict (B \ K)
    have hgradφ_zero_out : ∀ z, z ∉ B \ K → ∇ (φ : ℂ → ℝ) z = 0 := fun z hz ↦ by
      have hev : (φ : ℂ → ℝ) =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hφ_sub h)
      have hfd : fderiv ℝ (φ : ℂ → ℝ) z = 0 := by simpa using hev.fderiv_eq
      simp [gradient, hfd]
    have hIntEq : ∫ z, ⟪∇ (φ : ℂ → ℝ) z, gDu z⟫_ℝ ∂volume =
        ∫ z in B \ K, ⟪gDu z, ∇ (φ : ℂ → ℝ) z⟫_ℝ ∂volume := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [hgradφ_zero_out z hz]]
      exact setIntegral_congr_fun hBK_open.measurableSet fun z _ ↦ real_inner_comm _ _
    rw [hIntEq]
    refine eq_zero_of_forall_two_mul_add_sq_nonneg
      (B := ∫ z in B \ K, ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2) fun t ↦ ?_
    let ut : ℂ → ℝ := fun z ↦ u z + t * (φ : ℂ → ℝ) z
    have hpw_eq : Set.piecewise B ut g =
        fun z ↦ (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) z +
          t * (φ : ℂ → ℝ) z := by
      funext z
      by_cases hzB : z ∈ B
      · simp [Set.piecewise, ut, hzB]
      · have hφ0 : (φ : ℂ → ℝ) z = 0 := hφ_zero_out z fun h ↦ hzB h.1
        simp [Set.piecewise, hzB, hφ0]
    have hut_wkp : TauCeti.MemWkpLoc 2 Kᶜ 1 (Set.piecewise B ut g) := by
      rw [hpw_eq]; exact hadm.memWkpLoc.add (hφ_wkp.const_smul t)
    have hDut : TauCeti.HasWeakFDerivOn volume (Opens.interior Kᶜ) (Set.piecewise B ut g)
        (fun z ↦ Du z + t • fderiv ℝ (φ : ℂ → ℝ) z) := by
      rw [hpw_eq]; exact hDu.add (hφ_weak.const_smul t)
    have hsubBK : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
      rw [hKc_int]; exact fun _ h ↦ h.2
    have hint_Du : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2) (B \ K) volume :=
      (hDu_L2.norm.integrable_mul hDu_L2.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
    have hint_Dφ : IntegrableOn (fun z ↦ ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2) (B \ K) volume :=
      (hDφ_L2.norm.integrable_mul hDφ_L2.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
    have hDut_L2 : MemLp (fun z ↦ Du z + t • fderiv ℝ (φ : ℂ → ℝ) z) 2 (volume.restrict (B \ K)) :=
      hDu_L2.add (hDφ_L2.const_smul t)
    have hint_Dut : IntegrableOn (fun z ↦ ‖Du z + t • fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2)
        (B \ K) volume :=
      (hDut_L2.norm.integrable_mul hDut_L2.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
    have hint_cross : IntegrableOn (fun z ↦ ⟪gDu z, ∇ (φ : ℂ → ℝ) z⟫_ℝ) (B \ K) volume := by
      have h1 : MemLp gDu 2 (volume.restrict (B \ K)) :=
        hDu_L2.norm.mono'
          ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable
            hDu_L2.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ le_of_eq ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _))
      have h2 : MemLp (∇ (φ : ℂ → ℝ)) 2 (volume.restrict (B \ K)) :=
        hDφ_L2.norm.mono'
          ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_aestronglyMeasurable
            hDφ_L2.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ le_of_eq ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _))
      have h3 : Integrable (fun z ↦ ‖gDu z‖ * ‖∇ (φ : ℂ → ℝ) z‖) (volume.restrict (B \ K)) :=
        h1.norm.integrable_mul h2.norm
      exact h3.mono' (h1.aestronglyMeasurable.inner h2.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ abs_real_inner_le_norm _ _)
    have hE_ut_lt : msDirichletEnergy B g ut K < ⊤ := by
      rw [msDirichletEnergy_def]
      refine ENNReal.add_lt_top.2 ⟨?_, hadm.hausdorffMeasure_lt_top⟩
      rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDut hsubBK]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).1
        hint_Dut.hasFiniteIntegral
    have hle := hmin.energy_le
      (isMSDirichletAdmissible_iff.2 ⟨hKc, hadm.subset_closure, hut_wkp, hE_ut_lt⟩)
    rw [msDirichletEnergy_def, msDirichletEnergy_def] at hle
    have hle_D := (ENNReal.add_le_add_iff_right hadm.hausdorffMeasure_lt_top.ne).1 hle
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hsubBK,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDut hsubBK,
      ← ofReal_integral_eq_lintegral_ofReal hint_Du (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_Dut
        (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hle_D
    have hreal : ∫ z in B \ K, ‖Du z‖ ^ 2 ≤
        ∫ z in B \ K, ‖Du z + t • fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hle_D
    have hexp : ∀ z, ‖Du z + t • fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 =
        ‖Du z‖ ^ 2 + 2 * t * ⟪gDu z, ∇ (φ : ℂ → ℝ) z⟫_ℝ +
        t ^ 2 * ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 := fun z ↦ by
      have h1 : ‖Du z + t • fderiv ℝ (φ : ℂ → ℝ) z‖ = ‖gDu z + t • ∇ (φ : ℂ → ℝ) z‖ := by
        rw [← (InnerProductSpace.toDual ℝ ℂ).symm.norm_map, map_add, map_smul]; rfl
      have h2 : ‖Du z‖ = ‖gDu z‖ := ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _).symm
      have h3 : ‖fderiv ℝ (φ : ℂ → ℝ) z‖ = ‖∇ (φ : ℂ → ℝ) z‖ :=
        ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _).symm
      rw [h1, h2, h3, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right]
      ring
    have h12 : IntegrableOn (fun z ↦ ‖Du z‖ ^ 2 + 2 * t * ⟪gDu z, ∇ (φ : ℂ → ℝ) z⟫_ℝ)
        (B \ K) volume := hint_Du.add (hint_cross.const_mul (2 * t))
    have hint_eq : ∫ z in B \ K, ‖Du z + t • fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 =
        (∫ z in B \ K, ‖Du z‖ ^ 2) +
        2 * t * (∫ z in B \ K, ⟪gDu z, ∇ (φ : ℂ → ℝ) z⟫_ℝ) +
        t ^ 2 * (∫ z in B \ K, ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2) := by
      simp_rw [hexp]
      rw [integral_add h12 (hint_Dφ.const_mul (t ^ 2)),
        integral_add hint_Du (hint_cross.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  obtain ⟨h, hh, hae⟩ := hweak.exists_harmonicOnNhd_ae_eq
  exact ⟨h, hh, hae⟩

/-! ### Step 3: Normalized $C^1$ loose-end geometry and Kuratowski convergence -/

/-- A closed planar set `K` has a **normalized $C^1$ loose end at `0`** if `0 ∈ K` is a $C^1$
loose end witnessed by a $C^1$ embedded arc `γ : [0, 1] → ℂ` with `γ 0 = 0` and strictly negative
real initial velocity `γ'(0) ∈ (-∞, 0)`. -/
@[expose] def IsNormalizedC1LooseEndAtZero (K : Set ℂ) : Prop :=
  IsClosed K ∧ 0 ∈ K ∧ ∃ r₀ > 0, ∃ γ : ℝ → ℂ,
    ContDiffOn ℝ 1 γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, deriv γ t ≠ 0) ∧
    γ 0 = 0 ∧ (deriv γ 0).re < 0 ∧ (deriv γ 0).im = 0 ∧
    γ 1 ∉ ball 0 r₀ ∧ γ '' Ico 0 1 ⊆ K ∧ K ∩ ball 0 r₀ ⊆ γ '' Ico 0 1

/-- Cone containment near `0` for a normalized $C^1$ loose end: for every `ε > 0`, inside a
sufficiently small ball `ball 0 ρ`, every point of `K` lies in the sector
`{z | z.re ≤ 0 ∧ |z.im| ≤ ε * |z.re|}`. -/
theorem IsNormalizedC1LooseEndAtZero.exists_cone_bound {K : Set ℂ}
    (hK : IsNormalizedC1LooseEndAtZero K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ z ∈ K ∩ ball 0 ρ, z.re ≤ 0 ∧ |z.im| ≤ ε * |z.re| := by
  obtain ⟨_, _, r₀, hr₀, γ, hγ_cd, hγ_inj, hγ_dne, hγ0, hd_re, hd_im, _, _, hK_sub⟩ := hK
  set a : ℝ := -(deriv γ 0).re
  have ha : 0 < a := neg_pos.2 hd_re
  have hd_eq : deriv γ 0 = (-(a : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [a]
    · simp [hd_im]
  have hdiff0 : DifferentiableAt ℝ γ 0 :=
    by_contra fun hnd ↦ hγ_dne 0 ⟨le_rfl, zero_le_one⟩ (deriv_zero_of_not_differentiableAt hnd)
  have hhas : HasDerivAt γ (-(a : ℝ) : ℂ) 0 := hd_eq ▸ hdiff0.hasDerivAt
  have ho := hhas.isLittleO
  set δ : ℝ := min (a / 2) (ε * a / 2)
  have hδ : 0 < δ := lt_min (half_pos ha) (by positivity)
  obtain ⟨s, hs_pos, hs⟩ := Metric.eventually_nhds_iff.1 (ho.bound hδ)
  set t₁ : ℝ := min 1 (s / 2)
  have ht₁_pos : 0 < t₁ := lt_min zero_lt_one (half_pos hs_pos)
  have ht₁_le1 : t₁ ≤ 1 := min_le_left _ _
  have hgood : ∀ t ∈ Icc (0 : ℝ) t₁,
      (γ t).re ≤ -(a / 2) * t ∧ |(γ t).im| ≤ ε * |(γ t).re| := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0, hγ0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hts : dist t 0 < s := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hs_pos)
      have hbd := hs hts
      simp only [sub_zero, hγ0, Real.norm_eq_abs, abs_of_pos ht_pos, Complex.real_smul] at hbd
      have hre_bd : |(γ t).re - (-(a * t))| ≤ δ * t := by
        have h1 : |(γ t - (t : ℂ) * (-(a : ℝ) : ℂ)).re| ≤ ‖γ t - (t : ℂ) * (-(a : ℝ) : ℂ)‖ :=
          Complex.abs_re_le_norm _
        have h2 : (γ t - (t : ℂ) * (-(a : ℝ) : ℂ)).re = (γ t).re - (-(a * t)) := by
          simp; ring
        rw [← h2]; exact h1.trans hbd
      have him_bd : |(γ t).im| ≤ δ * t := by
        have h1 : |(γ t - (t : ℂ) * (-(a : ℝ) : ℂ)).im| ≤ ‖γ t - (t : ℂ) * (-(a : ℝ) : ℂ)‖ :=
          Complex.abs_im_le_norm _
        have h2 : (γ t - (t : ℂ) * (-(a : ℝ) : ℂ)).im = (γ t).im := by simp
        rw [← h2]; exact h1.trans hbd
      have hδ1 : δ ≤ a / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε * a / 2 := min_le_right _ _
      have hre_le : (γ t).re ≤ -(a / 2) * t := by
        have h3 := (abs_le.1 hre_bd).2
        nlinarith
      have habs_re : (a / 2) * t ≤ |(γ t).re| := by
        rw [abs_of_nonpos (by nlinarith)]
        linarith
      refine ⟨hre_le, ?_⟩
      calc |(γ t).im| ≤ δ * t := him_bd
        _ ≤ (ε * a / 2) * t := mul_le_mul_of_nonneg_right hδ2 ht_pos.le
        _ = ε * ((a / 2) * t) := by ring
        _ ≤ ε * |(γ t).re| := mul_le_mul_of_nonneg_left habs_re hε.le
  -- Bound `‖γ t‖` away from `0` on compact `[t₁, 1]`.
  have hcomp : IsCompact (Icc t₁ 1) := isCompact_Icc
  have hne : (Icc t₁ 1).Nonempty := ⟨1, ht₁_le1, le_rfl⟩
  have hcont : ContinuousOn (fun t ↦ ‖γ t‖) (Icc t₁ 1) :=
    (hγ_cd.continuousOn.mono (Icc_subset_Icc_left ht₁_pos.le)).norm
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := hcomp.exists_isMinOn hne hcont
  have hd_pos : 0 < ‖γ t_min‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hmem1 : t_min ∈ Icc (0 : ℝ) 1 := ⟨ht₁_pos.le.trans ht_min_mem.1, ht_min_mem.2⟩
    have heq : t_min = 0 := hγ_inj hmem1 ⟨le_rfl, zero_le_one⟩ (h0.trans hγ0.symm)
    linarith [ht_min_mem.1]
  refine ⟨min r₀ ‖γ t_min‖, lt_min hr₀ hd_pos, fun z hz ↦ ?_⟩
  have hzr₀ : z ∈ K ∩ ball 0 r₀ := ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
  obtain ⟨t, ht_mem, rfl⟩ := hK_sub hzr₀
  have ht_le : t ≤ t₁ := by
    by_contra hgt
    push Not at hgt
    have ht_tail : t ∈ Icc t₁ 1 := ⟨hgt.le, ht_mem.2.le⟩
    have hle : ‖γ t_min‖ ≤ ‖γ t‖ := ht_min ht_tail
    have hlt : ‖γ t‖ < ‖γ t_min‖ := by
      simpa [mem_ball, dist_zero_right] using ball_subset_ball (min_le_right _ _) hz.2
    linarith
  have hgt_res := hgood t ⟨ht_mem.1, ht_le⟩
  exact ⟨hgt_res.1.trans (by nlinarith [ht_mem.1]), hgt_res.2⟩

/-- For any sequence `r_n > 0` tending to `0`, the rescaled sets `msRescaleSet 0 (r n) K` of a
normalized $C^1$ loose end at `0` Kuratowski-converge to `cracktipSet`. -/
theorem IsNormalizedC1LooseEndAtZero.kuratowskiLim_cracktipSet {K : Set ℂ}
    (hK : IsNormalizedC1LooseEndAtZero K) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr0 : Tendsto r atTop (𝓝 0)) :
    KuratowskiLim (fun n ↦ msRescaleSet 0 (r n) K) cracktipSet := by
  rw [kuratowskiLim_iff_exists_tendsto]
  have hK' := hK
  obtain ⟨_, h0K, r₀, hr₀, γ, hγ_cd, _, hγ_dne, hγ0, hd_re, hd_im, _, hγ_sub, _⟩ := hK'
  set a : ℝ := -(deriv γ 0).re
  have ha : 0 < a := neg_pos.2 hd_re
  have hd_eq : deriv γ 0 = (-(a : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [a, hd_im]
  have hdiff0 : DifferentiableAt ℝ γ 0 :=
    by_contra fun hnd ↦ hγ_dne 0 ⟨le_rfl, zero_le_one⟩ (deriv_zero_of_not_differentiableAt hnd)
  have hhas : HasDerivAt γ (-(a : ℝ) : ℂ) 0 := hd_eq ▸ hdiff0.hasDerivAt
  constructor
  · -- Liminf: every `z ∈ cracktipSet` is approached by points of `msRescaleSet 0 (r n) K`.
    intro z hz
    rw [mem_cracktipSet_iff] at hz
    by_cases hz0 : z = 0
    · refine ⟨fun _ ↦ 0, Eventually.of_forall fun n ↦ ?_, tendsto_const_nhds.trans ?_⟩
      · rw [mem_msRescaleSet]; simpa using h0K
      · simp [hz0]
    · have hz_re_neg : z.re < 0 := by
        refine lt_of_le_of_ne hz.2 fun h0 ↦ hz0 (Complex.ext h0 hz.1)
      have hzr_pos : 0 < -z.re := neg_pos.2 hz_re_neg
      obtain ⟨s, hs_pos, hs⟩ := Metric.eventually_nhds_iff.1 (hhas.isLittleO.bound (half_pos ha))
      set t₁ : ℝ := min (1 / 2) (s / 2)
      have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (half_pos hs_pos)
      have ht₁_lt1 : t₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hre_bound : ∀ t ∈ Icc (0 : ℝ) t₁, (γ t).re ≤ -(a / 2) * t := fun t ht ↦ by
        by_cases ht0 : t = 0
        · simp [ht0, hγ0]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hts : dist t 0 < s := by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
            exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hs_pos)
          have hbd := hs hts
          simp only [sub_zero, hγ0, Real.norm_eq_abs, abs_of_pos ht_pos, Complex.real_smul] at hbd
          have h1 : |(γ t).re - (-(a * t))| ≤ (a / 2) * t := by
            have h2 : (γ t - (t : ℂ) * (-(a : ℝ) : ℂ)).re = (γ t).re - (-(a * t)) := by
              simp; ring
            rw [← h2]; exact (Complex.abs_re_le_norm _).trans hbd
          linarith [(abs_le.1 h1).2]
      have hcont_re : ContinuousOn (fun t ↦ (γ t).re) (Icc 0 t₁) :=
        Complex.continuous_re.comp_continuousOn
          (hγ_cd.continuousOn.mono (Icc_subset_Icc_right ht₁_lt1.le))
      have hev_ivt : ∀ᶠ n in atTop,
          ∃ t ∈ Icc (0 : ℝ) t₁, (γ t).re = r n * z.re := by
        have hlt : 0 < (a / 2) * t₁ / (-z.re) := by positivity
        filter_upwards [(tendsto_order.1 hr0).2 _ hlt] with n hrn
        have hval_le : (γ t₁).re ≤ r n * z.re := by
          have h1 := hre_bound t₁ ⟨ht₁_pos.le, le_rfl⟩
          have h2 : r n * (-z.re) < (a / 2) * t₁ := (lt_div_iff₀ hzr_pos).1 hrn
          linarith
        have hval_ge : r n * z.re ≤ (γ 0).re := by
          rw [hγ0, Complex.zero_re]; nlinarith [hr n]
        obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' ht₁_pos.le hcont_re ⟨hval_le, hval_ge⟩
        exact ⟨t, ht, hteq⟩
      classical
      let x : ℕ → ℂ := fun n ↦
        if h : ∃ t ∈ Icc (0 : ℝ) t₁, (γ t).re = r n * z.re then
          ((r n : ℂ)⁻¹ * γ h.choose)
        else 0
      refine ⟨x, ?_, ?_⟩
      · filter_upwards [hev_ivt] with n hn
        rw [mem_msRescaleSet]
        simp only [x, hn, ↓reduceDIte, zero_add]
        have hrn_ne : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr n).ne'
        rw [mul_inv_cancel_left₀ hrn_ne]
        exact hγ_sub ⟨hn.choose, ⟨hn.choose_spec.1.1, hn.choose_spec.1.2.trans_lt ht₁_lt1⟩, rfl⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        have hε' : 0 < ε / (2 * (-z.re)) := by positivity
        obtain ⟨ρ, hρ, hcone⟩ := hK.exists_cone_bound hε'
        have hcont0 : ContinuousAt γ 0 := hdiff0.continuousAt
        obtain ⟨δ₀, hδ₀, hγ_small⟩ :=
          Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 hcont0.tendsto ρ hρ)
        have hbd_r : 0 < min (a / 2 * t₁ / (-z.re)) (a / 2 * δ₀ / (-z.re)) :=
          lt_min (by positivity) (by positivity)
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (hev_ivt.and ((tendsto_order.1 hr0).2 _ hbd_r))
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨hex, hrn_lt⟩ := hN n hn
        have hx_eq : x n = (r n : ℂ)⁻¹ * γ hex.choose := by simp only [x, hex, ↓reduceDIte]
        have ht_mem := hex.choose_spec.1
        have ht_re := hex.choose_spec.2
        have hre_xn : (x n).re = z.re := by
          rw [hx_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ht_re]
          field_simp [(hr n).ne']
        have ht_small : hex.choose < δ₀ := by
          have h1 := hre_bound hex.choose ht_mem
          have h2 : r n < a / 2 * δ₀ / (-z.re) := lt_of_lt_of_le hrn_lt (min_le_right _ _)
          have h3 : r n * (-z.re) < a / 2 * δ₀ := (lt_div_iff₀ hzr_pos).1 h2
          nlinarith
        have hγ_ball : γ hex.choose ∈ ball (0 : ℂ) ρ := by
          rw [mem_ball, dist_zero_right]
          have hdist : dist hex.choose 0 < δ₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_mem.1]; exact ht_small
          simpa [hγ0, dist_zero_right] using hγ_small hdist
        have hγ_K : γ hex.choose ∈ K :=
          hγ_sub ⟨hex.choose, ⟨ht_mem.1, ht_mem.2.trans_lt ht₁_lt1⟩, rfl⟩
        have him_le := (hcone (γ hex.choose) ⟨hγ_K, hγ_ball⟩).2
        have him_xn : |(x n).im| ≤ ε / 2 := by
          rw [hx_eq, ← Complex.ofReal_inv, Complex.im_ofReal_mul, abs_mul,
            abs_of_pos (inv_pos.2 (hr n))]
          have h1 : |(γ hex.choose).re| = r n * (-z.re) := by
            rw [ht_re, abs_of_neg (mul_neg_of_pos_of_neg (hr n) hz_re_neg)]; ring
          calc (r n)⁻¹ * |(γ hex.choose).im|
              ≤ (r n)⁻¹ * (ε / (2 * (-z.re)) * |(γ hex.choose).re|) :=
                mul_le_mul_of_nonneg_left him_le (inv_pos.2 (hr n)).le
            _ = (r n)⁻¹ * (ε / (2 * (-z.re)) * (r n * (-z.re))) := by rw [h1]
            _ = ε / 2 := by field_simp [(hr n).ne', hzr_pos.ne', hz_re_neg.ne]
        have hdiff_eq : x n - z = ((x n).im : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [hre_xn]
          · simp [hz.1]
        rw [dist_eq_norm, hdiff_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs]
        linarith
  · -- Limsup: any subsequential limit of `x k ∈ msRescaleSet 0 (r (φ k)) K` lies in `cracktipSet`.
    rintro z ⟨φ, hφ, x, hx_mem, hx_lim⟩
    rw [mem_cracktipSet_iff]
    have hprod_lim : Tendsto (fun k ↦ (r (φ k) : ℂ) * x k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (r (φ k) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp (hr0.comp hφ.tendsto_atTop)
      simpa using h1.mul hx_lim
    have hre_le : z.re ≤ 0 := by
      obtain ⟨ρ, hρ, hcone⟩ := hK.exists_cone_bound zero_lt_one
      have hev : ∀ᶠ k in atTop, (x k).re ≤ 0 := by
        filter_upwards [Metric.tendsto_nhds.1 hprod_lim ρ hρ] with k hk
        have hmem : (r (φ k) : ℂ) * x k ∈ K ∩ ball 0 ρ := by
          refine ⟨?_, by simpa [mem_ball, dist_zero_right] using hk⟩
          have := mem_msRescaleSet.1 (hx_mem k)
          simpa using this
        have h1 := (hcone _ hmem).1
        rw [Complex.re_ofReal_mul] at h1
        exact nonpos_of_mul_nonpos_right h1 (hr (φ k))
      exact le_of_tendsto (Complex.continuous_re.tendsto z |>.comp hx_lim) hev
    have him_zero : z.im = 0 := by
      by_contra him_ne
      have hpos : 0 < |z.im| := abs_pos.2 him_ne
      set ε : ℝ := |z.im| / (2 * (|z.re| + 1))
      have hε : 0 < ε := by positivity
      obtain ⟨ρ, hρ, hcone⟩ := hK.exists_cone_bound hε
      have hev : ∀ᶠ k in atTop, |(x k).im| ≤ ε * |(x k).re| := by
        filter_upwards [Metric.tendsto_nhds.1 hprod_lim ρ hρ] with k hk
        have hmem : (r (φ k) : ℂ) * x k ∈ K ∩ ball 0 ρ := by
          refine ⟨?_, by simpa [mem_ball, dist_zero_right] using hk⟩
          have := mem_msRescaleSet.1 (hx_mem k)
          simpa using this
        have h1 := (hcone _ hmem).2
        rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_mul,
          abs_of_pos (hr (φ k))] at h1
        have h2 : r (φ k) * |(x k).im| ≤ r (φ k) * (ε * |(x k).re|) := by linarith
        exact le_of_mul_le_mul_left h2 (hr (φ k))
      have hlim_le : |z.im| ≤ ε * |z.re| :=
        le_of_tendsto_of_tendsto
          ((continuous_abs.comp Complex.continuous_im).tendsto z |>.comp hx_lim)
          (((continuous_const.mul (continuous_abs.comp Complex.continuous_re)).tendsto z).comp
            hx_lim)
          hev
      have hlt : ε * |z.re| < |z.im| := by
        dsimp [ε]
        have h1 : |z.re| < 2 * (|z.re| + 1) := by linarith [abs_nonneg z.re]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    exact ⟨him_zero, hre_le⟩

/-- Radial lower length bound for rescalings of a normalized $C^1$ loose end: for every `R > 0`,
once `r * R` is smaller than the loose-end radius `r₀`,
`ENNReal.ofReal R ≤ μH[1] (msRescaleSet 0 r K ∩ ball 0 R)`. -/
theorem IsNormalizedC1LooseEndAtZero.hausdorffMeasure_rescale_ball_ge {K : Set ℂ}
    (hK : IsNormalizedC1LooseEndAtZero K) {R : ℝ} (hR : 0 < R) :
    ∃ r_max > 0, ∀ r : ℝ, 0 < r → r < r_max →
      ENNReal.ofReal R ≤ μH[1] (msRescaleSet 0 r K ∩ ball 0 R) := by
  obtain ⟨_, _, r₀, hr₀, γ, hγ_cd, _, _, hγ0, _, _, hγ1, hγ_sub, _⟩ := hK
  refine ⟨r₀ / R, div_pos hr₀ hR, fun r hr hrmax ↦ ?_⟩
  have hrR_lt : r * R < r₀ := (lt_div_iff₀ hR).1 hrmax
  have hγ1_norm : r₀ ≤ ‖γ 1‖ := by
    simpa [mem_ball, dist_zero_right] using hγ1
  have hcont1 : ContinuousWithinAt (fun t ↦ ‖γ t‖) (Icc 0 1) 1 :=
    (hγ_cd.continuousOn.norm) 1 ⟨zero_le_one, le_rfl⟩
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, r * R < ‖γ t‖ :=
    hcont1.eventually (Ioi_mem_nhds (hrR_lt.trans_le hγ1_norm))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t₂ : ℝ := max (1 / 2) (1 - δ / 2)
  have ht₂_mem : t₂ ∈ Ico (0 : ℝ) 1 := by
    refine ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have ht₂_norm : r * R ≤ ‖γ t₂‖ := by
    have hdist : dist t₂ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht₂_mem.2)]
      have h1 : 1 - δ / 2 ≤ t₂ := le_max_right _ _
      linarith
    exact (hδ_prop ⟨hdist, ⟨ht₂_mem.1, ht₂_mem.2.le⟩⟩).le
  have hS_conn : IsConnected (γ '' Ico 0 1) :=
    (isConnected_Ico zero_lt_one).image γ (hγ_cd.continuousOn.mono Ico_subset_Icc_self)
  have h0S : (0 : ℂ) ∈ γ '' Ico 0 1 := ⟨0, ⟨le_rfl, zero_lt_one⟩, hγ0⟩
  have hge_K : ENNReal.ofReal (r * R) ≤ μH[1] (K ∩ ball 0 (r * R)) := by
    calc ENNReal.ofReal (r * R)
        ≤ μH[1] ((γ '' Ico 0 1) ∩ ball 0 (r * R)) :=
          hausdorffMeasure_one_inter_ball_ge_of_isConnected hS_conn h0S
            ⟨γ t₂, ⟨t₂, ht₂_mem, rfl⟩, by simpa using ht₂_norm⟩
      _ ≤ μH[1] (K ∩ ball 0 (r * R)) :=
          measure_mono (inter_subset_inter_left _ hγ_sub)
  have hball_eq : msRescaleSet 0 r (K ∩ ball 0 (r * R)) = msRescaleSet 0 r K ∩ ball 0 R := by
    ext z
    simp only [mem_msRescaleSet, mem_inter_iff, zero_add, mem_ball, dist_zero_right,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_mul_lt_mul_left h2 hr.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, mul_lt_mul_of_pos_left h2 hr⟩⟩
  rw [← hball_eq, hausdorffMeasure_one_msRescaleSet 0 hr]
  calc ENNReal.ofReal R
      = ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r * R) := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 hr).le, inv_mul_cancel_left₀ hr.ne']
    _ ≤ ENNReal.ofReal r⁻¹ * μH[1] (K ∩ ball 0 (r * R)) :=
        mul_le_mul_right hge_K _

/-! ### Step 4: Harmonic blow-up compactness -/

/-- Exact real Lebesgue volume of a complex disk `ball x s` (`0 ≤ s`). -/
private theorem volume_real_ball_complex (x : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (ball x s) = Real.pi * s ^ 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball, Complex.finrank_real_complex]
  have hgam : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by norm_num
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal Real.pi_pos.le]; ring

/-- Cantor diagonal subsequence extraction from a countable family of bounded real sequences. -/
private theorem exists_strictMono_tendsto_forall_of_bdd {f : ℕ → ℕ → ℝ}
    (hbdd : ∀ m, ∃ M : ℝ, ∀ n, |f n m| ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, ∃ L : ℝ, Tendsto (fun k ↦ f (ψ k) m) atTop (𝓝 L) := by
  classical
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ),
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ L : ℝ, Tendsto (fun k ↦ f (φ (θ k)) m) atTop (𝓝 L) := by
    intro m φ; obtain ⟨M, hM⟩ := hbdd m
    obtain ⟨L, _, θ, hθ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ abs_le.1 (hM (φ n))
    exact ⟨θ, hθ, L, hlim⟩
  let α : ℕ → ℕ → ℕ := Nat.rec (fun n ↦ (hstep 0 id).choose n)
    (fun k prev ↦ prev ∘ (hstep (k + 1) prev).choose)
  have hα_mono : ∀ k, StrictMono (α k) := fun k ↦ by
    induction k with
    | zero => exact (hstep 0 id).choose_spec.1
    | succ k ih => exact ih.comp (hstep (k + 1) (α k)).choose_spec.1
  have hα_lim : ∀ k, ∃ L : ℝ, Tendsto (fun n ↦ f (α k n) k) atTop (𝓝 L) := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 id).choose_spec.2
    | succ k => exact (hstep (k + 1) (α k)).choose_spec.2
  have hsub_le : ∀ m k, m ≤ k → ∃ β : ℕ → ℕ, StrictMono β ∧ α k = α m ∘ β := fun m k hmk ↦ by
    induction hmk with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨β, hβ, heq⟩ := ih
      exact ⟨β ∘ (hstep (k + 1) (α k)).choose, hβ.comp (hstep (k + 1) (α k)).choose_spec.1,
        congrArg (· ∘ (hstep (k + 1) (α k)).choose) heq⟩
  let ψ : ℕ → ℕ := fun k ↦ α k k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ hα_mono k <|
    lt_of_lt_of_le (Nat.lt_succ_self k) ((hstep (k + 1) (α k)).choose_spec.1.id_le (k + 1))
  refine ⟨ψ, hψ_mono, fun m ↦ ?_⟩
  obtain ⟨L, hL⟩ := hα_lim m
  refine ⟨L, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL ε hε
  refine ⟨max m N, fun k hk ↦ ?_⟩
  obtain ⟨β, hβ, heq⟩ := hsub_le m k (le_trans (le_max_left _ _) hk)
  have hψk : ψ k = α m (β k) := by change α k k = α m (β k); rw [heq]; rfl
  rw [hψk]; exact hN (β k) ((le_trans (le_max_right _ _) hk).trans (hβ.id_le k))

/-- Star-convexity of `Complex.slitPlane` from `1`: every segment `[1, z]` with
`z ∈ Complex.slitPlane` lies in `Complex.slitPlane`. -/
private theorem segment_one_subset_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    segment ℝ (1 : ℂ) z ⊆ Complex.slitPlane := by
  rintro w ⟨a, b, ha, hb, hab, rfl⟩
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · left
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_one]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [show b = 1 by linarith, hre]
    · nlinarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · left; simp [show a = 1 by linarith]
    · right
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero hb_pos.ne' him

/-- Pulling back an almost-everywhere equality `f₁ =ᵐ[volume.restrict W] f₂` under positive
rescaling `z ↦ r • z` yields almost-everywhere equality of `msRescaleFun 0 r f₁` and
`msRescaleFun 0 r f₂` on any measurable set `S` mapped into `W`. -/
private theorem ae_eq_msRescaleFun_of_ae_eq {W S : Set ℂ} (hWm : MeasurableSet W)
    (hSm : MeasurableSet S) {r : ℝ} (hr : 0 < r) {f₁ f₂ : ℂ → ℝ}
    (hae : f₁ =ᵐ[volume.restrict W] f₂) (hmap : MapsTo (fun z : ℂ ↦ (r : ℝ) • z) S W) :
    msRescaleFun 0 r f₁ =ᵐ[volume.restrict S] msRescaleFun 0 r f₂ := by
  have hzeroW : volume {w ∈ W | f₁ w ≠ f₂ w} = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hWm, ae_iff] at hae
    simpa [not_imp] using hae
  have hpre : volume ((fun z : ℂ ↦ (r : ℝ) • z) ⁻¹' {w ∈ W | f₁ w ≠ f₂ w}) = 0 := by
    have hpre_eq : (fun z : ℂ ↦ (r : ℝ) • z) ⁻¹' {w ∈ W | f₁ w ≠ f₂ w} =
        r⁻¹ • {w ∈ W | f₁ w ≠ f₂ w} := by
      ext z; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne')]
    rw [hpre_eq, Measure.addHaar_smul, hzeroW, mul_zero]
  rw [Filter.EventuallyEq, ae_restrict_iff' hSm, ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hpre
  simp only [Set.mem_ofPred_eq, not_imp] at hz
  refine ⟨hmap hz.1, fun heq ↦ hz.2 ?_⟩
  simp only [msRescaleFun_apply, zero_add, Complex.real_smul] at heq ⊢
  rw [heq]

/-- Rescaled harmonicity and Dirichlet energy upper bound `≤ 2π R` on any subset `S` of an open
domain `U ⊆ ball 0 R \ msRescaleSet 0 r K`. -/
private theorem harmonicOnNhd_and_lintegral_fderiv_rescale_le
    {B K : Set ℂ} (hBo : IsOpen B) {g u h : ℂ → ℝ}
    (hmin : IsMSDirichletMinimizer B g u K)
    (hh : HarmonicOnNhd h (B \ K)) (huh : u =ᵐ[volume.restrict (B \ K)] h)
    {r R c : ℝ} (hr : 0 < r) (hR : 0 < R) (hB_sub : closedBall (0 : ℂ) (r * R) ⊆ B)
    {U : Opens ℂ} (hU_sub : (U : Set ℂ) ⊆ ball (0 : ℂ) R \ msRescaleSet 0 r K) :
    HarmonicOnNhd (fun z ↦ msRescaleFun 0 r h z + c) (U : Set ℂ) ∧
    ∀ S ⊆ (U : Set ℂ),
      ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ (fun w ↦ msRescaleFun 0 r h w + c) z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * R) := by
  classical
  have hKc : IsClosed K := hmin.isMSDirichletAdmissible.isClosed
  have hmap : MapsTo (fun z : ℂ ↦ (r : ℝ) • z) (U : Set ℂ) (B \ K) := fun z hz ↦ by
    have hz' := hU_sub hz
    refine ⟨hB_sub ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hz'.1) hr).le
    · have hnot := hz'.2
      rw [mem_msRescaleSet] at hnot
      simpa [Complex.real_smul] using hnot
  have hharm : HarmonicOnNhd (fun z ↦ msRescaleFun 0 r h z + c) (U : Set ℂ) := by
    have h1 : HarmonicOnNhd (fun z ↦ h ((r : ℝ) • z)) (U : Set ℂ) :=
      ((TauCeti.harmonicOnNhd_comp_smul_right_iff r hr.ne').2 hh).mono hmap
    have h2 : HarmonicOnNhd (fun z ↦ r ^ (-(1 / 2 : ℝ)) • h ((r : ℝ) • z) + c) (U : Set ℂ) :=
      fun z hz ↦ ((h1 z hz).const_smul (c := r ^ (-(1 / 2 : ℝ)))).add (harmonicAt_const (c := c))
    convert h2 using 1
    funext z; simp [msRescaleFun_apply, Complex.real_smul]
  refine ⟨hharm, fun S hSU ↦ ?_⟩
  have hD_eq : ∫⁻ z in S,
        ENNReal.ofReal (‖fderiv ℝ (fun w ↦ msRescaleFun 0 r h w + c) z‖ ^ 2) ∂volume =
      dirichletEnergyOn U (fun w ↦ msRescaleFun 0 r h w + c) S :=
    (dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
      (hharm.contDiffOn.of_le (by norm_num)) hSU).symm
  rw [hD_eq, dirichletEnergyOn_add_const _ _ _ hSU]
  have hae_pw : h =ᵐ[volume.restrict (B \ K)]
      (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))) := by
    filter_upwards [huh.symm, ae_restrict_mem (hBo.sdiff hKc).measurableSet] with w hw1 hw2
    simp only [Set.piecewise, hw2.1, ↓reduceIte, hw1]
  have hae_res := ae_eq_msRescaleFun_of_ae_eq (hBo.sdiff hKc).measurableSet U.isOpen.measurableSet
    hr hae_pw hmap
  rw [dirichletEnergyOn_congr_ae hae_res hSU]
  let Ωr : Opens ℂ := (Opens.interior Kᶜ).comap ⟨fun z : ℂ ↦ 0 + (r : ℂ) * z, by fun_prop⟩
  have hKc_int : (Opens.interior Kᶜ : Set ℂ) = Kᶜ := hKc.isOpen_compl.interior_eq
  have hU_le : U ≤ Ωr := fun z hz ↦ by
    change (0 : ℂ) + (r : ℂ) * z ∈ (Opens.interior Kᶜ : Set ℂ)
    rw [hKc_int]
    have hnot := (hU_sub hz).2
    rwa [mem_msRescaleSet] at hnot
  have hS_res : S ⊆ msRescaleSet 0 r (ball (0 : ℂ) (r * R) \ K) := fun z hz ↦ by
    have hz' := hU_sub (hSU hz)
    have hnot : z ∉ msRescaleSet 0 r K := hz'.2
    rw [mem_msRescaleSet] at hnot ⊢
    refine ⟨?_, hnot⟩
    simp only [zero_add, mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hz'.1) hr
  have hsub_int : ball (0 : ℂ) (r * R) \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    rw [hKc_int]; exact fun _ h ↦ h.2
  calc dirichletEnergyOn U
          (msRescaleFun 0 r (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B)))) S
      ≤ dirichletEnergyOn Ωr
          (msRescaleFun 0 r (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B)))) S :=
        dirichletEnergyOn_mono_opens hU_le hSU
    _ ≤ dirichletEnergyOn Ωr
          (msRescaleFun 0 r (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B))))
          (msRescaleSet 0 r (ball (0 : ℂ) (r * R) \ K)) :=
        dirichletEnergyOn_mono_set hS_res
    _ = ENNReal.ofReal r⁻¹ * dirichletEnergyOn (Opens.interior Kᶜ)
          (@Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B)))
          (ball (0 : ℂ) (r * R) \ K) :=
        dirichletEnergyOn_rescale 0 hr hsub_int
    _ ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal (2 * Real.pi * (r * R)) :=
        mul_le_mul_right (le_trans le_self_add
          (dirichletEnergyOn_add_hausdorffMeasure_ball_le_two_pi hmin (mul_pos hr hR) hB_sub)) _
    _ = ENNReal.ofReal (2 * Real.pi * R) := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 hr).le]; congr 1; field_simp [hr.ne']

/-- **Harmonic blow-up compactness at a normalized $C^1$ loose end.** Given a Dirichlet
Mumford–Shah minimizer `(u, K)` on `(B, g)` (`B` open, `0 ∈ B`) with a normalized $C^1$ loose end
at `0`, and an interior harmonic representative `h` of `u` on `B \ K`, there exist a positive
sequence `r_n → 0`, additive constants `c_n : ℝ`, and a harmonic function `uLim : ℂ → ℝ` on
`cracktipSetᶜ = Complex.slitPlane` such that:
1. `msRescaleSet 0 (r n) K` Kuratowski-converges to `cracktipSet`;
2. `h_n := fun z ↦ msRescaleFun 0 (r n) h z + c n` and `fderiv ℝ h_n` converge uniformly to `uLim`
   and `fderiv ℝ uLim` on every compact subset of `cracktipSetᶜ`;
3. `IsMSBlowUp u K 0 uLim cracktipSet`;
4. `∫⁻ z in ball 0 R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ≤ ENNReal.ofReal (2π R)`
   for every `R > 0`. -/
theorem exists_looseEnd_harmonic_blowUp
    {B K : Set ℂ} (hBo : IsOpen B) (h0B : (0 : ℂ) ∈ B) {g u h : ℂ → ℝ}
    (hmin : IsMSDirichletMinimizer B g u K)
    (hh : HarmonicOnNhd h (B \ K)) (huh : u =ᵐ[volume.restrict (B \ K)] h)
    (hloose : IsNormalizedC1LooseEndAtZero K) :
    ∃ (r : ℕ → ℝ) (c : ℕ → ℝ) (uLim : ℂ → ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      HarmonicOnNhd uLim cracktipSetᶜ ∧
      KuratowskiLim (fun n ↦ msRescaleSet 0 (r n) K) cracktipSet ∧
      (∀ C : Set ℂ, IsCompact C → C ⊆ cracktipSetᶜ →
        TendstoUniformlyOn (fun n z ↦ msRescaleFun 0 (r n) h z + c n) uLim atTop C ∧
        TendstoUniformlyOn (fun n z ↦ fderiv ℝ (fun w ↦ msRescaleFun 0 (r n) h w + c n) z)
          (fderiv ℝ uLim) atTop C) ∧
      IsMSBlowUp u K 0 uLim cracktipSet ∧
      (∀ R : ℝ, 0 < R →
        ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (2 * Real.pi * R)) := by
  classical
  have hKc : IsClosed K := hmin.isMSDirichletAdmissible.isClosed
  have hslit : cracktipSetᶜ = Complex.slitPlane := by
    ext w; simp [Complex.mem_slitPlane_iff]
  obtain ⟨R_B, hR_B, hballB⟩ := Metric.isOpen_iff.1 hBo 0 h0B
  obtain ⟨ρ₁, hρ₁, _⟩ := hloose.exists_cone_bound zero_lt_one
  set r_init : ℝ := min (R_B / 4) (ρ₁ / 4)
  have hr_init : 0 < r_init := lt_min (by positivity) (by positivity)
  let r0 : ℕ → ℝ := fun n ↦ r_init / (n + 1 : ℝ)
  have hr0_pos : ∀ n, 0 < r0 n := fun n ↦ div_pos hr_init (by positivity)
  have hr0_lim : Tendsto r0 atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hKur0 : KuratowskiLim (fun n ↦ msRescaleSet 0 (r0 n) K) cracktipSet :=
    hloose.kuratowskiLim_cracktipSet hr0_pos hr0_lim
  let c0 : ℕ → ℝ := fun n ↦ -(msRescaleFun 0 (r0 n) h 1)
  let h0 : ℕ → ℂ → ℝ := fun n z ↦ msRescaleFun 0 (r0 n) h z + c0 n
  have hh0_one : ∀ n, h0 n 1 = 0 := fun n ↦ by simp [h0, c0]
  -- Eventual harmonicity and `L²` gradient bound on any ball `closedBall x (2s) ⊆ cracktipSetᶜ`.
  have hball_harm_grad : ∀ (x : ℂ) {s : ℝ}, 0 < s → closedBall x (2 * s) ⊆ cracktipSetᶜ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
        HarmonicOnNhd (h0 n) (ball x (2 * s)) ∧
        ∀ y ∈ closedBall x s, ‖fderiv ℝ (h0 n) y‖ ≤ M := by
    intro x s hs hsub_slit
    set R_x : ℝ := ‖x‖ + 2 * s + 1
    have hRx : 0 < R_x := by positivity
    have hevK : ∀ᶠ n in atTop, closedBall x (2 * s) ⊆ (msRescaleSet 0 (r0 n) K)ᶜ :=
      hKur0.eventually_subset_compl_of_isCompact (isCompact_closedBall x (2 * s)) hsub_slit
    have hevB : ∀ᶠ n in atTop, r0 n * R_x < R_B / 2 := by
      have hpos : 0 < (R_B / 2) / R_x := by positivity
      filter_upwards [(tendsto_order.1 hr0_lim).2 _ hpos] with n hn
      exact (lt_div_iff₀ hRx).1 hn
    set M : ℝ := Real.sqrt (2 * R_x) / (s / 2)
    refine ⟨M, by positivity, ?_⟩
    filter_upwards [hevK, hevB] with n hK_disj hB_lt
    have hB_sub : closedBall (0 : ℂ) (r0 n * R_x) ⊆ B :=
      (closedBall_subset_ball (hB_lt.trans (by linarith))).trans hballB
    have hU_sub : ball x (2 * s) ⊆ ball (0 : ℂ) R_x \ msRescaleSet 0 (r0 n) K := fun z hz ↦ by
      refine ⟨?_, hK_disj (ball_subset_closedBall hz)⟩
      rw [mem_ball, dist_zero_right]
      have h1 : ‖z - x‖ < 2 * s := by simpa [mem_ball, dist_eq_norm] using hz
      linarith [norm_le_insert' z x]
    obtain ⟨hharm_n, hlint_le⟩ := harmonicOnNhd_and_lintegral_fderiv_rescale_le hBo hmin hh huh
      (hr0_pos n) hRx hB_sub (U := ⟨ball x (2 * s), isOpen_ball⟩) hU_sub (c := c0 n)
    refine ⟨hharm_n, fun y hy ↦ ?_⟩
    have hysub : closedBall y (s / 2) ⊆ ball x (2 * s) := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖z - y‖ ≤ s / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 : ‖y - x‖ ≤ s := by simpa [mem_closedBall, dist_eq_norm] using hy
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by ring_nf
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ < 2 * s := by linarith
    have hgrad_harm : HarmonicOnNhd (∇ (h0 n)) (closedBall y (s / 2)) :=
      (hharm_n.mono hysub).gradient
    have hmv := hgrad_harm.measureReal_ball_mul_norm_sq_le_setIntegral (μ := volume)
    rw [volume_real_ball_complex y (by positivity)] at hmv
    have hint_le : ∫ z in ball y (s / 2), ‖∇ (h0 n) z‖ ^ 2 ∂volume ≤ 2 * Real.pi * R_x := by
      have hint : IntegrableOn (fun z ↦ ‖∇ (h0 n) z‖ ^ 2) (ball y (s / 2)) volume :=
        (((hgrad_harm.continuousOn.norm).pow 2).integrableOn_compact
          (isCompact_closedBall y (s / 2))).mono_set ball_subset_closedBall
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * Real.pi * R_x),
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hgrad_eq : ∀ z, ‖∇ (h0 n) z‖ = ‖fderiv ℝ (h0 n) z‖ := fun z ↦
        (InnerProductSpace.toDual ℝ ℂ).symm.norm_map _
      simp_rw [hgrad_eq]
      exact hlint_le (ball y (s / 2)) (ball_subset_closedBall.trans hysub)
    have hnorm_eq : ‖fderiv ℝ (h0 n) y‖ = ‖∇ (h0 n) y‖ :=
      ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _).symm
    rw [hnorm_eq]
    have hsq : ‖∇ (h0 n) y‖ ^ 2 ≤ M ^ 2 := by
      have h1 : Real.pi * (s / 2) ^ 2 * ‖∇ (h0 n) y‖ ^ 2 ≤ 2 * Real.pi * R_x := hmv.trans hint_le
      have h2 : (s / 2) ^ 2 * ‖∇ (h0 n) y‖ ^ 2 ≤ 2 * R_x := by nlinarith [Real.pi_pos]
      have hMsq : M ^ 2 = 2 * R_x / (s / 2) ^ 2 := by
        dsimp [M]; rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hMsq, le_div_iff₀ (sq_pos_of_pos (half_pos hs))]; linarith
    have hle_abs := sq_le_sq.1 hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity : 0 ≤ M)] at hle_abs
  -- Uniform gradient bound on every compact subset of `cracktipSetᶜ`.
  have hcomp_grad : ∀ C : Set ℂ, IsCompact C → C ⊆ cracktipSetᶜ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
        (∀ z ∈ C, DifferentiableAt ℝ (h0 n) z ∧ ‖fderiv ℝ (h0 n) z‖ ≤ M) ∧
        HarmonicOnNhd (h0 n) C := by
    intro C hCc hCsub
    have hcov_ball : ∀ x ∈ C, ∃ s > 0, closedBall x (2 * s) ⊆ cracktipSetᶜ := fun x hx ↦ by
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isClosed_cracktipSet.isOpen_compl x (hCsub hx)
      exact ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hrb⟩
    let s : ℂ → ℝ := fun x ↦ if hx : x ∈ C then (hcov_ball x hx).choose else 1
    have hs_pos : ∀ x ∈ C, 0 < s x := fun x hx ↦ by
      simp only [s, hx, ↓reduceDIte]; exact (hcov_ball x hx).choose_spec.1
    have hs_sub : ∀ x ∈ C, closedBall x (2 * s x) ⊆ cracktipSetᶜ := fun x hx ↦ by
      simp only [s, hx, ↓reduceDIte]; exact (hcov_ball x hx).choose_spec.2
    obtain ⟨t, htC, ht_sub⟩ := hCc.elim_nhds_subcover (fun x ↦ ball x (s x))
      (fun x hx ↦ isOpen_ball.mem_nhds (mem_ball_self (hs_pos x hx)))
    have hper : ∀ x ∈ t, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
        HarmonicOnNhd (h0 n) (ball x (2 * s x)) ∧
        ∀ y ∈ closedBall x (s x), ‖fderiv ℝ (h0 n) y‖ ≤ M :=
      fun x hx ↦ hball_harm_grad x (hs_pos x (htC x hx)) (hs_sub x (htC x hx))
    let M : ℂ → ℝ := fun x ↦ if hx : x ∈ t then (hper x hx).choose else 0
    have hM0 : ∀ x ∈ t, 0 ≤ M x := fun x hx ↦ by
      simp only [M, hx, ↓reduceDIte]; exact (hper x hx).choose_spec.1
    have hMev : ∀ x ∈ t, ∀ᶠ n in atTop,
        HarmonicOnNhd (h0 n) (ball x (2 * s x)) ∧
        ∀ y ∈ closedBall x (s x), ‖fderiv ℝ (h0 n) y‖ ≤ M x := fun x hx ↦ by
      simp only [M, hx, ↓reduceDIte]; exact (hper x hx).choose_spec.2
    refine ⟨∑ x ∈ t, M x, Finset.sum_nonneg hM0, ?_⟩
    filter_upwards [(Filter.eventually_all_finset t).2 hMev] with n hn
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht_sub hz)
      have hharm_z : HarmonicAt (h0 n) z :=
        (hn x hxt).1 z (ball_subset_ball (by linarith [hs_pos x (htC x hxt)]) hzx)
      exact ⟨hharm_z.1.differentiableAt (by norm_num),
        ((hn x hxt).2 z (ball_subset_closedBall hzx)).trans (Finset.single_le_sum hM0 hxt)⟩
    · obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht_sub hz)
      exact (hn x hxt).1 z (ball_subset_ball (by linarith [hs_pos x (htC x hxt)]) hzx)
  -- Pointwise boundedness on `cracktipSetᶜ` via star-convexity from `1`.
  have hpt_bdd : ∀ z ∈ cracktipSetᶜ, ∃ B : ℝ, ∀ n, |h0 n z| ≤ B := by
    intro z hz
    have hseg_sub : segment ℝ (1 : ℂ) z ⊆ cracktipSetᶜ := by
      rw [hslit] at hz ⊢; exact segment_one_subset_slitPlane hz
    have hseg_comp : IsCompact (segment ℝ (1 : ℂ) z) := by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    obtain ⟨M, _, hev⟩ := hcomp_grad (segment ℝ (1 : ℂ) z) hseg_comp hseg_sub
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨max (M * ‖z - 1‖) (∑ k ∈ Finset.range N, |h0 k z|), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · refine le_trans ?_ (le_max_left _ _)
      have hbd := (convex_segment (1 : ℂ) z).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ ((hN n hn).1 w hw).1) (fun w hw ↦ ((hN n hn).1 w hw).2)
        (left_mem_segment ℝ (1 : ℂ) z) (right_mem_segment ℝ (1 : ℂ) z)
      simpa [hh0_one n, Real.norm_eq_abs] using hbd
    · push Not at hn
      exact (Finset.single_le_sum (f := fun k ↦ |h0 k z|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hn)).trans (le_max_right _ _)
  -- Countable dense sequence in `cracktipSetᶜ` and Cantor diagonal subsequence `ψ`.
  have hne_slit : Nonempty ↥(cracktipSetᶜ : Set ℂ) :=
    ⟨⟨1, by rw [hslit, Complex.mem_slitPlane_iff]; left; norm_num⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq ↥(cracktipSetᶜ : Set ℂ)
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ :=
    exists_strictMono_tendsto_forall_of_bdd (f := fun n m ↦ h0 n (q m).1)
      (fun m ↦ hpt_bdd (q m).1 (q m).2)
  -- Local uniform Cauchy property of `h0 (ψ ·)` on every ball `ball x s` with
  -- `closedBall x (2 * s) ⊆ cracktipSetᶜ`.
  have hball_cauchy : ∀ (x : ℂ) {s : ℝ}, 0 < s → closedBall x (2 * s) ⊆ cracktipSetᶜ →
      UniformCauchySeqOn (fun k z ↦ h0 (ψ k) z) atTop (ball x s) := by
    intro x s hs hsub_slit
    obtain ⟨M, hM0, hev⟩ := hcomp_grad (closedBall x s) (isCompact_closedBall x s)
      ((closedBall_subset_closedBall (by linarith)).trans hsub_slit)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set δ : ℝ := min (s / 2) (ε / (6 * (M + 1)))
    have hδ : 0 < δ := lt_min (half_pos hs) (by positivity)
    obtain ⟨t, htC, ht_sub⟩ := (isCompact_closedBall x s).elim_nhds_subcover (fun y ↦ ball y δ)
      (fun _ _ ↦ isOpen_ball.mem_nhds (mem_ball_self hδ))
    have hex_q : ∀ y ∈ closedBall x s, ∃ m : ℕ, (q m).1 ∈ ball y δ ∩ ball x s := by
      intro y hy
      have hne_inter : (ball y δ ∩ ball x s).Nonempty := by
        have hy_cl : y ∈ closure (ball x s) := by rw [closure_ball x hs.ne']; exact hy
        exact (Metric.mem_closure_iff.1 hy_cl δ hδ).imp fun w hw ↦
          ⟨by rw [mem_ball, dist_comm]; exact hw.2, hw.1⟩
      have hopen_sub : IsOpen ((Subtype.val : ↥(cracktipSetᶜ : Set ℂ) → ℂ) ⁻¹'
          (ball y δ ∩ ball x s)) := (isOpen_ball.inter isOpen_ball).preimage continuous_subtype_val
      have hne_sub : ((Subtype.val : ↥(cracktipSetᶜ : Set ℂ) → ℂ) ⁻¹'
          (ball y δ ∩ ball x s)).Nonempty := by
        obtain ⟨w, hw⟩ := hne_inter
        exact ⟨⟨w, hsub_slit (closedBall_subset_closedBall (by linarith)
          (ball_subset_closedBall hw.2))⟩, hw⟩
      exact hq_dense.exists_mem_open hopen_sub hne_sub
    let mq : ℂ → ℕ := fun y ↦ if hy : y ∈ closedBall x s then (hex_q y hy).choose else 0
    have hmq : ∀ y ∈ closedBall x s, (q (mq y)).1 ∈ ball y δ ∩ ball x s := fun y hy ↦ by
      simp only [mq, hy, ↓reduceDIte]; exact (hex_q y hy).choose_spec
    have hfcauchy : ∀ y ∈ t, ∃ N : ℕ, ∀ j k, N ≤ j → N ≤ k →
        |h0 (ψ j) (q (mq y)).1 - h0 (ψ k) (q (mq y)).1| < ε / 3 := fun y _ ↦ by
      obtain ⟨L, hL⟩ := hψ_lim (mq y)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL (ε / 6) (by positivity)
      refine ⟨N, fun j k hj hk ↦ ?_⟩
      have hj' : |h0 (ψ j) (q (mq y)).1 - L| < ε / 6 := by simpa [Real.dist_eq] using hN j hj
      have hk' : |h0 (ψ k) (q (mq y)).1 - L| < ε / 6 := by simpa [Real.dist_eq] using hN k hk
      calc |h0 (ψ j) (q (mq y)).1 - h0 (ψ k) (q (mq y)).1|
          = |(h0 (ψ j) (q (mq y)).1 - L) - (h0 (ψ k) (q (mq y)).1 - L)| := by ring_nf
        _ ≤ |h0 (ψ j) (q (mq y)).1 - L| + |h0 (ψ k) (q (mq y)).1 - L| := abs_sub _ _
        _ < ε / 3 := by linarith
    let Ny : ℂ → ℕ := fun y ↦ if hy : y ∈ t then (hfcauchy y hy).choose else 0
    set N : ℕ := max N₀ (t.sup Ny)
    refine ⟨N, fun j hj k hk z hz ↦ ?_⟩
    have hj0 : N₀ ≤ ψ j := (le_max_left _ _).trans (hj.trans (hψ_mono.id_le j))
    have hk0 : N₀ ≤ ψ k := (le_max_left _ _).trans (hk.trans (hψ_mono.id_le k))
    obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht_sub (ball_subset_closedBall hz))
    have hNy_le : Ny y ≤ N := (Finset.le_sup hyt).trans (le_max_right _ _)
    have hmid : |h0 (ψ j) (q (mq y)).1 - h0 (ψ k) (q (mq y)).1| < ε / 3 := by
      have hspec := (hfcauchy y hyt).choose_spec
      have hNy_eq : Ny y = (hfcauchy y hyt).choose := by simp only [Ny, hyt, ↓reduceDIte]
      exact hspec j k (hNy_eq ▸ hNy_le.trans hj) (hNy_eq ▸ hNy_le.trans hk)
    have hlip : ∀ n, N₀ ≤ n →
        |h0 n z - h0 n (q (mq y)).1| ≤ M * ‖z - (q (mq y)).1‖ := fun n hn ↦ by
      have h1 := (convex_closedBall x s).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ ((hN₀ n hn).1 w hw).1) (fun w hw ↦ ((hN₀ n hn).1 w hw).2)
        (ball_subset_closedBall (hmq y (htC y hyt)).2) (ball_subset_closedBall hz)
      simpa [Real.norm_eq_abs] using h1
    have hdist_zq : ‖z - (q (mq y)).1‖ < 2 * δ := by
      have h1 : ‖z - y‖ < δ := by simpa [mem_ball, dist_eq_norm] using hzy
      have h2 : ‖(q (mq y)).1 - y‖ < δ := by
        simpa [mem_ball, dist_eq_norm] using (hmq y (htC y hyt)).1
      calc ‖z - (q (mq y)).1‖ = ‖(z - y) - ((q (mq y)).1 - y)‖ := by ring_nf
        _ ≤ ‖z - y‖ + ‖(q (mq y)).1 - y‖ := norm_sub_le _ _
        _ < 2 * δ := by linarith
    have hM_bound : M * ‖z - (q (mq y)).1‖ < ε / 3 := by
      have hδ_le : δ ≤ ε / (6 * (M + 1)) := min_le_right _ _
      have hlt : 2 * δ ≤ ε / (3 * (M + 1)) := by
        have h2 : 2 * (ε / (6 * (M + 1))) = ε / (3 * (M + 1)) := by field_simp; ring
        linarith
      calc M * ‖z - (q (mq y)).1‖ ≤ M * (2 * δ) := mul_le_mul_of_nonneg_left hdist_zq.le hM0
        _ ≤ M * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_left hlt hM0
        _ < (M + 1) * (ε / (3 * (M + 1))) := by gcongr; linarith
        _ = ε / 3 := by field_simp [(by positivity : (M + 1 : ℝ) ≠ 0)]
    rw [Real.dist_eq]
    calc |h0 (ψ j) z - h0 (ψ k) z|
        = |(h0 (ψ j) z - h0 (ψ j) (q (mq y)).1) +
            ((h0 (ψ j) (q (mq y)).1 - h0 (ψ k) (q (mq y)).1) -
              (h0 (ψ k) z - h0 (ψ k) (q (mq y)).1))| := by ring_nf
      _ ≤ |h0 (ψ j) z - h0 (ψ j) (q (mq y)).1| +
            (|h0 (ψ j) (q (mq y)).1 - h0 (ψ k) (q (mq y)).1| +
              |h0 (ψ k) z - h0 (ψ k) (q (mq y)).1|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
      _ < ε := by linarith [hlip (ψ j) hj0, hlip (ψ k) hk0]
  -- Pointwise limit `uLim`, compact/locally uniform convergence, and harmonicity on `cracktipSetᶜ`.
  have hpt_conv : ∀ x ∈ cracktipSetᶜ, ∃ L : ℝ, Tendsto (fun k ↦ h0 (ψ k) x) atTop (𝓝 L) := by
    intro x hx
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isClosed_cracktipSet.isOpen_compl x hx
    have hc := hball_cauchy x (s := r / 4) (by positivity)
      ((closedBall_subset_ball (by linarith)).trans hrb)
    exact cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_ball_self (by positivity)))
  let uLim : ℂ → ℝ := fun z ↦ if hz : z ∈ cracktipSetᶜ then (hpt_conv z hz).choose else 0
  have huLim_pt : ∀ z ∈ cracktipSetᶜ, Tendsto (fun k ↦ h0 (ψ k) z) atTop (𝓝 (uLim z)) :=
    fun z hz ↦ by simp only [uLim, hz, ↓reduceDIte]; exact (hpt_conv z hz).choose_spec
  have hcomp_unif : ∀ C : Set ℂ, IsCompact C → C ⊆ cracktipSetᶜ →
      TendstoUniformlyOn (fun k z ↦ h0 (ψ k) z) uLim atTop C := by
    intro C hCc hCsub
    have hball_u : ∀ x ∈ C, ∃ s > 0,
        TendstoUniformlyOn (fun k z ↦ h0 (ψ k) z) uLim atTop (ball x s) := fun x hx ↦ by
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isClosed_cracktipSet.isOpen_compl x (hCsub hx)
      have hsub2 : closedBall x (2 * (r / 4)) ⊆ cracktipSetᶜ :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hsub1 : ball x (r / 4) ⊆ cracktipSetᶜ :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub2
      exact ⟨r / 4, by positivity,
        (hball_cauchy x (by positivity) hsub2).tendstoUniformlyOn_of_tendsto
          fun z hz ↦ huLim_pt z (hsub1 hz)⟩
    let s : ℂ → ℝ := fun x ↦ if hx : x ∈ C then (hball_u x hx).choose else 1
    have hs_pos : ∀ x ∈ C, 0 < s x := fun x hx ↦ by
      simp only [s, hx, ↓reduceDIte]; exact (hball_u x hx).choose_spec.1
    have hs_u : ∀ x ∈ C, TendstoUniformlyOn (fun k z ↦ h0 (ψ k) z) uLim atTop (ball x (s x)) :=
      fun x hx ↦ by simp only [s, hx, ↓reduceDIte]; exact (hball_u x hx).choose_spec.2
    obtain ⟨t, htC, ht_sub⟩ := hCc.elim_nhds_subcover (fun x ↦ ball x (s x))
      (fun x hx ↦ isOpen_ball.mem_nhds (mem_ball_self (hs_pos x hx)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Filter.eventually_all_finset t).2 fun x hx ↦
      Metric.tendstoUniformlyOn_iff.1 (hs_u x (htC x hx)) ε hε] with k hk
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht_sub hz)
    exact hk x hxt z hzx
  have hloc_unif : TendstoLocallyUniformlyOn (fun k z ↦ h0 (ψ k) z) uLim atTop cracktipSetᶜ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isClosed_cracktipSet.isOpen_compl).2
      fun C hCsub hCc ↦ hcomp_unif C hCc hCsub
  have huLim_harm : HarmonicOnNhd uLim cracktipSetᶜ := by
    intro x hx
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isClosed_cracktipSet.isOpen_compl x hx
    set s : ℝ := r / 4
    have hs : 0 < s := by positivity
    have hsub2 : closedBall x (2 * s) ⊆ cracktipSetᶜ :=
      (closedBall_subset_ball (by dsimp [s]; linarith)).trans hrb
    obtain ⟨_, _, hev⟩ := hball_harm_grad x hs hsub2
    have hev_ψ : ∀ᶠ k in atTop, HarmonicOnNhd (h0 (ψ k)) (ball x (2 * s)) :=
      (hψ_mono.tendsto_atTop.eventually hev).mono fun _ h ↦ h.1
    exact (TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball hev_ψ
      (hloc_unif.mono (ball_subset_closedBall.trans hsub2))) x (mem_ball_self (by positivity))
  -- Uniform convergence of `fderiv ℝ (h0 (ψ k))` to `fderiv ℝ uLim` on compact subsets.
  have hcomp_fderiv : ∀ C : Set ℂ, IsCompact C → C ⊆ cracktipSetᶜ →
      TendstoUniformlyOn (fun k z ↦ fderiv ℝ (h0 (ψ k)) z) (fderiv ℝ uLim) atTop C := by
    intro C hCc hCsub
    have hball_fd : ∀ x ∈ C, ∃ s > 0,
        TendstoUniformlyOn (fun k z ↦ fderiv ℝ (h0 (ψ k)) z) (fderiv ℝ uLim) atTop (ball x s) := by
      intro x hx
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isClosed_cracktipSet.isOpen_compl x (hCsub hx)
      set s : ℝ := r / 4
      have hs : 0 < s := by positivity
      have hsub2 : closedBall x (2 * s) ⊆ cracktipSetᶜ :=
        (closedBall_subset_ball (by dsimp [s]; linarith)).trans hrb
      obtain ⟨_, _, hev⟩ := hball_harm_grad x hs hsub2
      have hev_ψ : ∀ᶠ k in atTop, HarmonicOnNhd (h0 (ψ k)) (ball x (2 * s)) :=
        (hψ_mono.tendsto_atTop.eventually hev).mono fun _ h ↦ h.1
      obtain ⟨K_est, hK_est⟩ :=
        TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
          (E := ℂ) (F := ℝ) (μ := volume) x (r := s) (R := 2 * s) (by linarith)
      have hunif2 := hcomp_unif _ (isCompact_closedBall x (2 * s)) hsub2
      refine ⟨s, hs, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
      set V : ℝ := volume.real (ball x (2 * s))
      have hV : 0 < V := by dsimp [V]; rw [volume_real_ball_complex x (by positivity)]; positivity
      set δ : ℝ := ε / (2 * ((K_est : ℝ) + 1) * V)
      have hδ : 0 < δ := by positivity
      filter_upwards [hev_ψ, Metric.tendstoUniformlyOn_iff.1 hunif2 δ hδ] with k hk_harm hk_unif
      intro z hz
      have hdiff_harm : HarmonicOnNhd (fun w ↦ h0 (ψ k) w - uLim w) (ball x (2 * s)) :=
        fun w hw ↦ (hk_harm w hw).sub (huLim_harm w (hsub2 (ball_subset_closedBall hw)))
      have hdiff_int : IntegrableOn (fun w ↦ h0 (ψ k) w - uLim w) (ball x (2 * s)) volume := by
        refine IntegrableOn.of_bound measure_ball_lt_top
          (hdiff_harm.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet) δ ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
        have h1 := hk_unif w (ball_subset_closedBall hw)
        rw [Real.dist_eq, abs_sub_comm] at h1
        simpa [Real.norm_eq_abs] using h1.le
      have hfd_sub : fderiv ℝ (fun w ↦ h0 (ψ k) w - uLim w) z =
          fderiv ℝ (h0 (ψ k)) z - fderiv ℝ uLim z := fderiv_sub
        ((hk_harm z (ball_subset_ball (by linarith) hz)).1.differentiableAt (by norm_num))
        ((huLim_harm z (hsub2 (closedBall_subset_closedBall (by linarith)
          (ball_subset_closedBall hz)))).1.differentiableAt (by norm_num))
      have hnorm_le := (hK_est hdiff_harm hdiff_int z (ball_subset_closedBall hz)).2
      rw [hfd_sub] at hnorm_le
      have hint_le : ∫ w in ball x (2 * s), ‖h0 (ψ k) w - uLim w‖ ∂volume ≤ δ * V := by
        calc ∫ w in ball x (2 * s), ‖h0 (ψ k) w - uLim w‖ ∂volume
            ≤ ∫ _ in ball x (2 * s), δ ∂volume := by
              refine setIntegral_mono_on hdiff_int.norm (integrableOn_const measure_ball_lt_top.ne)
                isOpen_ball.measurableSet fun w hw ↦ ?_
              have h1 := hk_unif w (ball_subset_closedBall hw)
              rw [Real.dist_eq, abs_sub_comm] at h1
              simpa [Real.norm_eq_abs] using h1.le
          _ = V * δ := by rw [setIntegral_const, smul_eq_mul]
          _ = δ * V := mul_comm _ _
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖fderiv ℝ (h0 (ψ k)) z - fderiv ℝ uLim z‖
          ≤ (K_est : ℝ) * ∫ w in ball x (2 * s), ‖h0 (ψ k) w - uLim w‖ ∂volume := hnorm_le
        _ ≤ (K_est : ℝ) * (δ * V) := mul_le_mul_of_nonneg_left hint_le K_est.coe_nonneg
        _ < ((K_est : ℝ) + 1) * (δ * V) := by gcongr; linarith
        _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : ((K_est : ℝ) + 1) ≠ 0), hV.ne']
        _ < ε := half_lt_self hε
    let s : ℂ → ℝ := fun x ↦ if hx : x ∈ C then (hball_fd x hx).choose else 1
    have hs_pos : ∀ x ∈ C, 0 < s x := fun x hx ↦ by
      simp only [s, hx, ↓reduceDIte]; exact (hball_fd x hx).choose_spec.1
    have hs_unif : ∀ x ∈ C, TendstoUniformlyOn (fun k z ↦ fderiv ℝ (h0 (ψ k)) z) (fderiv ℝ uLim)
        atTop (ball x (s x)) := fun x hx ↦ by
      simp only [s, hx, ↓reduceDIte]; exact (hball_fd x hx).choose_spec.2
    obtain ⟨t, htC, ht_sub⟩ := hCc.elim_nhds_subcover (fun x ↦ ball x (s x))
      (fun x hx ↦ isOpen_ball.mem_nhds (mem_ball_self (hs_pos x hx)))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Filter.eventually_all_finset t).2 fun x hx ↦
      Metric.tendstoUniformlyOn_iff.1 (hs_unif x (htC x hx)) ε hε] with k hk
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht_sub hz)
    exact hk x hxt z hzx
  -- Assemble the final sequence `r := r0 ∘ ψ`, `c := c0 ∘ ψ`.
  let r : ℕ → ℝ := r0 ∘ ψ
  let c : ℕ → ℝ := c0 ∘ ψ
  have hr_pos : ∀ n, 0 < r n := fun n ↦ hr0_pos (ψ n)
  have hr_lim : Tendsto r atTop (𝓝 0) := hr0_lim.comp hψ_mono.tendsto_atTop
  have hKur : KuratowskiLim (fun n ↦ msRescaleSet 0 (r n) K) cracktipSet :=
    hloose.kuratowskiLim_cracktipSet hr_pos hr_lim
  refine ⟨r, c, uLim, hr_pos, hr_lim, huLim_harm, hKur,
    fun C hCc hCsub ↦ ⟨hcomp_unif C hCc hCsub, hcomp_fderiv C hCc hCsub⟩, ?_, ?_⟩
  · -- Prove `IsMSBlowUp u K 0 uLim cracktipSet`.
    refine isMSBlowUp_iff.2 ⟨r, hr_pos, hr_lim, hKur, fun U _ _ hUsub ↦ ⟨c, fun C hCc hCU ↦ ?_⟩⟩
    have hCsub : C ⊆ cracktipSetᶜ := hCU.trans hUsub
    have hevK := hKur.eventually_subset_compl_of_isCompact hCc hCsub
    refine ⟨hevK, ?_⟩
    obtain ⟨R_C, hR_C⟩ := hCc.isBounded.subset_ball (0 : ℂ)
    set R' : ℝ := max R_C 1
    have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hevB : ∀ᶠ n in atTop, r n * R' < R_B / 2 := by
      have hpos : 0 < (R_B / 2) / R' := by positivity
      filter_upwards [(tendsto_order.1 hr_lim).2 _ hpos] with n hn
      exact (lt_div_iff₀ hR').1 hn
    have hev_ae : ∀ᶠ n in atTop,
        (fun z ↦ msRescaleFun 0 (r n) u z + c n - uLim z) =ᵐ[volume.restrict C]
        fun z ↦ h0 (ψ n) z - uLim z := by
      filter_upwards [hevK, hevB] with n hCK hB_lt
      have hmap : MapsTo (fun z : ℂ ↦ (r n : ℝ) • z) C (B \ K) := fun z hz ↦ by
        have hz_norm : ‖z‖ < R' :=
          lt_of_lt_of_le (by simpa [mem_ball, dist_zero_right] using hR_C hz) (le_max_left _ _)
        refine ⟨hballB ?_, ?_⟩
        · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
          exact (mul_lt_mul_of_pos_left hz_norm (hr_pos n)).trans (hB_lt.trans (by linarith))
        · have hnot : z ∉ msRescaleSet 0 (r n) K := hCK hz
          rw [mem_msRescaleSet] at hnot
          simpa [Complex.real_smul] using hnot
      have hae_uh := ae_eq_msRescaleFun_of_ae_eq (hBo.sdiff hKc).measurableSet hCc.measurableSet
        (hr_pos n) huh hmap
      filter_upwards [hae_uh] with z hz
      simp only [h0, r, c, Function.comp_apply] at hz ⊢
      rw [hz]
    have hnorm_lim : Tendsto (fun n ↦ eLpNorm (fun z ↦ h0 (ψ n) z - uLim z) 2 (volume.restrict C))
        atTop (𝓝 0) := by
      have hvolC : volume C ≠ ⊤ := hCc.measure_lt_top.ne
      obtain ⟨_, _, hev_C⟩ := hcomp_grad C hCc hCsub
      have hev_harm : ∀ᶠ n in atTop, HarmonicOnNhd (h0 (ψ n)) C :=
        (hψ_mono.tendsto_atTop.eventually hev_C).mono fun _ h ↦ h.2
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      by_cases hε_top : ε = ⊤
      · exact ⟨0, fun _ _ ↦ by simp [hε_top]⟩
      set δ : ℝ := ε.toReal / (2 * ((volume C) ^ (1 / 2 : ℝ)).toReal + 1)
      have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hε_top) (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hev_harm.and (Metric.tendstoUniformlyOn_iff.1 (hcomp_unif C hCc hCsub) δ hδ))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hmeas : AEStronglyMeasurable (fun z ↦ h0 (ψ n) z - uLim z) (volume.restrict C) :=
        ((hN n hn).1.continuousOn.sub (huLim_harm.continuousOn.mono hCsub)).aestronglyMeasurable
          hCc.measurableSet
      have hle_lp : eLpNorm (fun z ↦ h0 (ψ n) z - uLim z) 2 (volume.restrict C) ≤
          (volume.restrict C Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ := by
        refine eLpNorm_le_of_ae_bound hmeas ?_
        filter_upwards [ae_restrict_mem hCc.measurableSet] with z hz
        have h1 := (hN n hn).2 z hz; rw [Real.dist_eq, abs_sub_comm] at h1
        simpa [Real.norm_eq_abs] using h1.le
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ← one_div, mul_comm] at hle_lp
      refine hle_lp.trans ?_
      have hfin : (volume C) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hvolC).ne
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_toReal hε_top]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [ENNReal.toReal_nonneg (a := ε),
        ENNReal.toReal_nonneg (a := (volume C) ^ (1 / 2 : ℝ))]
    exact hnorm_lim.congr' (hev_ae.mono fun n hn ↦ (eLpNorm_congr_ae hn).symm)
  · -- Prove Dirichlet energy upper bound `∫⁻_{ball 0 R \ cracktipSet} ‖fderiv uLim‖² ≤ 2π R`.
    intro R hR
    have hcomp_en : ∀ C : Set ℂ, IsCompact C → C ⊆ ball (0 : ℂ) R \ cracktipSet →
        ∫⁻ z in C, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume ≤
          ENNReal.ofReal (2 * Real.pi * R) := by
      intro C hCc hCsub
      have hC_slit : C ⊆ cracktipSetᶜ := fun _ h ↦ (hCsub h).2
      have hevB : ∀ᶠ n in atTop, r n * R < R_B / 2 :=
        ((tendsto_order.1 hr_lim).2 _ (by positivity : 0 < (R_B / 2) / R)).mono
          fun _ hn ↦ (lt_div_iff₀ hR).1 hn
      have hev_le : ∀ᶠ n in atTop,
          ∫⁻ z in C, ENNReal.ofReal (‖fderiv ℝ (h0 (ψ n)) z‖ ^ 2) ∂volume ≤
            ENNReal.ofReal (2 * Real.pi * R) := by
        filter_upwards [hevB, hKur.eventually_subset_compl_of_isCompact hCc hC_slit] with
          n hB_lt hCK
        have hB_sub : closedBall (0 : ℂ) (r n * R) ⊆ B :=
          (closedBall_subset_ball (hB_lt.trans (by linarith))).trans hballB
        let Un : Opens ℂ := ⟨ball (0 : ℂ) R \ msRescaleSet 0 (r n) K,
          isOpen_ball.sdiff (by rw [msRescaleSet_def]; exact hKc.preimage (by fun_prop))⟩
        exact (harmonicOnNhd_and_lintegral_fderiv_rescale_le hBo hmin hh huh (hr_pos n) hR hB_sub
          (U := Un) Subset.rfl (c := c n)).2 C fun z hz ↦ ⟨(hCsub hz).1, hCK hz⟩
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hvolC : volume C < ⊤ := hCc.measure_lt_top
      obtain ⟨M_u, hM_u⟩ := hCc.exists_bound_of_continuousOn
        (((huLim_harm.contDiffOn.continuousOn_fderiv_of_isOpen
          isClosed_cracktipSet.isOpen_compl (by norm_num)).mono hC_slit).norm)
      have hM0 : ∀ z ∈ C, ‖fderiv ℝ uLim z‖ ≤ max M_u 0 := fun z hz ↦
        le_trans (by simpa using hM_u z hz) (le_max_left _ _)
      set ε' : ℝ := (ε : ℝ)
      have hε' : 0 < ε' := by positivity
      set δ : ℝ := min 1 (ε' / (2 * (2 * max M_u 0 + 1) * (volume.real C + 1)))
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      obtain ⟨n, hn_le, hn_unif⟩ :=
        (hev_le.and (Metric.tendstoUniformlyOn_iff.1 (hcomp_fderiv C hCc hC_slit) δ hδ)).exists
      have hpt : ∀ z ∈ C, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ≤
            ENNReal.ofReal (‖fderiv ℝ (h0 (ψ n)) z‖ ^ 2) +
              ENNReal.ofReal (ε' / (volume.real C + 1)) := fun z hz ↦ by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : ‖fderiv ℝ uLim z - fderiv ℝ (h0 (ψ n)) z‖ < δ := by
          simpa [dist_eq_norm] using hn_unif z hz
        have ha : ‖fderiv ℝ uLim z‖ ≤ ‖fderiv ℝ (h0 (ψ n)) z‖ + δ := by
          have h1 := norm_add_le (fderiv ℝ uLim z - fderiv ℝ (h0 (ψ n)) z) (fderiv ℝ (h0 (ψ n)) z)
          rw [sub_add_cancel] at h1; linarith
        have hsum : ‖fderiv ℝ uLim z‖ + ‖fderiv ℝ (h0 (ψ n)) z‖ ≤ 2 * max M_u 0 + 1 := by
          have h1 := norm_le_insert' (fderiv ℝ (h0 (ψ n)) z) (fderiv ℝ uLim z)
          rw [norm_sub_rev] at h1; have hδ1 : δ ≤ 1 := min_le_left _ _
          linarith [hM0 z hz]
        have hsq_diff : ‖fderiv ℝ uLim z‖ ^ 2 - ‖fderiv ℝ (h0 (ψ n)) z‖ ^ 2 ≤
            (2 * max M_u 0 + 1) * δ := by
          rw [show ‖fderiv ℝ uLim z‖ ^ 2 - ‖fderiv ℝ (h0 (ψ n)) z‖ ^ 2 =
            (‖fderiv ℝ uLim z‖ + ‖fderiv ℝ (h0 (ψ n)) z‖) *
              (‖fderiv ℝ uLim z‖ - ‖fderiv ℝ (h0 (ψ n)) z‖) by ring]
          by_cases hsign : 0 ≤ ‖fderiv ℝ uLim z‖ - ‖fderiv ℝ (h0 (ψ n)) z‖
          · exact mul_le_mul hsum (by linarith) hsign (by positivity)
          · push Not at hsign
            exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign.le).trans (by positivity)
        have hδ_le : (2 * max M_u 0 + 1) * δ ≤ ε' / (volume.real C + 1) := by
          have h1 : δ ≤ ε' / (2 * (2 * max M_u 0 + 1) * (volume.real C + 1)) := min_le_right _ _
          have hpos1 : (0 : ℝ) < 2 * max M_u 0 + 1 := by positivity
          have hpos2 : (0 : ℝ) < volume.real C + 1 := by positivity
          calc (2 * max M_u 0 + 1) * δ
              ≤ (2 * max M_u 0 + 1) * (ε' / (2 * (2 * max M_u 0 + 1) * (volume.real C + 1))) :=
                mul_le_mul_of_nonneg_left h1 hpos1.le
            _ = ε' / (2 * (volume.real C + 1)) := by field_simp [hpos1.ne', hpos2.ne']
            _ ≤ ε' / (volume.real C + 1) := by gcongr; linarith
        linarith
      calc ∫⁻ z in C, ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2) ∂volume
          ≤ ∫⁻ z in C, (ENNReal.ofReal (‖fderiv ℝ (h0 (ψ n)) z‖ ^ 2) +
              ENNReal.ofReal (ε' / (volume.real C + 1))) ∂volume :=
            setLIntegral_mono_ae' hCc.measurableSet (Eventually.of_forall hpt)
        _ = (∫⁻ z in C, ENNReal.ofReal (‖fderiv ℝ (h0 (ψ n)) z‖ ^ 2) ∂volume) +
              ENNReal.ofReal (ε' / (volume.real C + 1)) * volume C := by
            rw [lintegral_add_right _ measurable_const, lintegral_const,
              Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (2 * Real.pi * R) + (ε : ℝ≥0∞) := by
            refine add_le_add hn_le ?_
            rw [← ENNReal.ofReal_toReal hvolC.ne, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_coe_nnreal]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Measure.real, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [ENNReal.toReal_nonneg (a := volume C)]
    let Cm : ℕ → Set ℂ := fun m ↦ closedBall (0 : ℂ) R ∩
      {z | 1 / ((m : ℝ) + 1) ≤ R - ‖z‖ ∧ 1 / ((m : ℝ) + 1) ≤ Metric.infDist z cracktipSet}
    have hCm_comp : ∀ m, IsCompact (Cm m) := fun m ↦
      (isCompact_closedBall (0 : ℂ) R).inter_right <|
        (isClosed_le continuous_const (continuous_const.sub continuous_norm)).inter
          (isClosed_le continuous_const (Metric.continuous_infDist_pt cracktipSet))
    have hCm_sub : ∀ m, Cm m ⊆ ball (0 : ℂ) R \ cracktipSet := fun m z hz ↦ by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨by rw [mem_ball, dist_zero_right]; linarith [hz.2.1],
        fun hzk ↦ by linarith [hz.2.2, Metric.infDist_zero_of_mem hzk]⟩
    have hCm_mono : Monotone Cm := fun m₁ m₂ hle z hz ↦
      have h1 : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      ⟨hz.1, h1.trans hz.2.1, h1.trans hz.2.2⟩
    have hCm_union : ⋃ m, Cm m = ball (0 : ℂ) R \ cracktipSet := by
      refine subset_antisymm (iUnion_subset hCm_sub) fun z hz ↦ ?_
      have hzR : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz.1
      have hinf_pos : 0 < Metric.infDist z cracktipSet :=
        (isClosed_cracktipSet.notMem_iff_infDist_pos ⟨0, by simp [mem_cracktipSet_iff]⟩).1 hz.2
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hzR) hinf_pos)
      exact mem_iUnion.2 ⟨m, by rw [mem_closedBall, dist_zero_right]; exact hzR.le,
        hm.le.trans (min_le_left _ _), hm.le.trans (min_le_right _ _)⟩
    let F : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖fderiv ℝ uLim z‖ ^ 2)
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp (((measurable_fderiv ℝ uLim).norm).pow_const 2)
    have hset_eq : ∫⁻ z in ball (0 : ℂ) R \ cracktipSet, F z ∂volume =
        ⨆ m, ∫⁻ z in Cm m, F z ∂volume := by
      rw [← hCm_union, ← lintegral_indicator
        (MeasurableSet.iUnion fun m ↦ (hCm_comp m).measurableSet)]
      have hind_eq : (⋃ m, Cm m).indicator F = fun z ↦ ⨆ m, (Cm m).indicator F z := by
        funext z
        by_cases hz : z ∈ ⋃ m, Cm m
        · obtain ⟨m₀, hm₀⟩ := mem_iUnion.1 hz
          rw [Set.indicator_of_mem hz]
          exact le_antisymm (le_iSup_of_le m₀ (by rw [Set.indicator_of_mem hm₀]))
            (iSup_le fun m ↦ Set.indicator_le_self _ _ z)
        · rw [Set.indicator_of_notMem hz]
          exact le_antisymm zero_le (iSup_le fun m ↦ by
            rw [Set.indicator_of_notMem fun hm ↦ hz (mem_iUnion.2 ⟨m, hm⟩)])
      rw [hind_eq, lintegral_iSup (fun m ↦ hF_meas.indicator (hCm_comp m).measurableSet)
        (fun m₁ m₂ hle z ↦ Set.indicator_le_indicator_of_subset (hCm_mono hle) (fun _ ↦ zero_le) z)]
      exact iSup_congr fun m ↦ lintegral_indicator (hCm_comp m).measurableSet _
    rw [hset_eq]
    exact iSup_le fun m ↦ hcomp_en (Cm m) (hCm_comp m) (hCm_sub m)

end PaperLib.MumfordShah
