/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Bounded `C²` Domains, Reaction Nonlinearities, and Classical Semilinear Parabolic Systems

Foundational standard Lean axioms definitions and structural lemmas for weakly coupled `m`-component
semilinear
reaction–diffusion systems on bounded `C²` domains `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`):

1. **Bounded `C²` domains (`PaperLib.PDE.IsC2BoundedDomain`)**: local `C²` boundary-flattening
   diffeomorphisms mapping `Ω ∩ U` onto `{x ∈ U | 0 < Φ x ⟨0, hn⟩}` and `frontier Ω ∩ U` onto
   `{x ∈ U | Φ x ⟨0, hn⟩ = 0}`, equivalence with the interior-sign chart formulation, placement in
   the domain hierarchy `IsC2AlphaDomain → IsC2BoundedDomain → IsC11Domain`, regular-openness
   `interior (closure Ω) = Ω`, ball and interval witnesses, and non-examples (`∅`, `univ`).
2. **Intrinsic outward unit normals (`PaperLib.PDE.IsOuterUnitNormal`)**: chart-independent outward
   unit normal via local `C¹` defining functions, uniqueness `IsOuterUnitNormal.unique`, inward-ray
   entrance `IsOuterUnitNormal.exists_inward_ray`, and the radial outward normal on Euclidean balls.
3. **Admissible and quasi-positive reactions (`PaperLib.PDE.IsAdmissibleParabolicReactionOn`,
   `PaperLib.PDE.IsQuasiPositiveReactionOn`)**: spatial `α`-Hölder regularity (`α > 0`) on
   `closure Ω` and uniform local Lipschitz regularity in the state variable on `[-R, R]^m`, joint
   continuity on `closure Ω ×ˢ univ`, uniform boundedness on compact state boxes, and nonnegative
   orthant retraction `retractNonnegVec` transferring regularity from `[0, ∞)^m` to `ℝ^m`.
4. **Classical Dirichlet and Neumann system solutions
   (`PaperLib.PDE.IsClassicalDirichletSystemSolutionOn`,
   `PaperLib.PDE.IsClassicalNeumannSystemSolutionOn`)**: horizon monotonicity, spatial-closure
   congruence, positive time-shift invariance, and identification of
   `lpNorm f ⊤ (volume.restrict Ω)` with `sSup ((fun x ↦ |f x|) '' closure Ω)` for
   `f ∈ C(closure Ω)`.

## Main declarations

* `PaperLib.PDE.IsC2BoundedDomain`, `PaperLib.PDE.isC2BoundedDomain_def`,
  `PaperLib.PDE.isC2BoundedDomain_iff`, `PaperLib.PDE.isC2BoundedDomain_iff_charts`,
  `PaperLib.PDE.IsC2AlphaDomain.isC2BoundedDomain`, `PaperLib.PDE.IsC2BoundedDomain.isC11Domain`,
  `PaperLib.PDE.IsC2BoundedDomain.interior_closure_eq`, `PaperLib.PDE.isC2BoundedDomain_ball`,
  `PaperLib.PDE.isC2BoundedDomain_Ioo_oneDim`, `PaperLib.PDE.not_isC2BoundedDomain_univ`,
  `PaperLib.PDE.not_isC2BoundedDomain_empty`.
* `PaperLib.PDE.IsOuterUnitNormal`, `PaperLib.PDE.isOuterUnitNormal_def`,
  `PaperLib.PDE.isOuterUnitNormal_iff`, `PaperLib.PDE.IsOuterUnitNormal.unique`,
  `PaperLib.PDE.IsOuterUnitNormal.exists_inward_ray`, `PaperLib.PDE.isOuterUnitNormal_ball`.
* `PaperLib.PDE.IsAdmissibleParabolicReactionOn`, `PaperLib.PDE.IsQuasiPositiveReactionOn`,
  `PaperLib.PDE.IsAdmissibleParabolicReactionOn.continuousOn_uncurry`,
  `PaperLib.PDE.IsAdmissibleParabolicReactionOn.exists_norm_le_on_box`,
  `PaperLib.PDE.retractNonnegVec`,
  `PaperLib.PDE.isAdmissibleParabolicReactionOn_comp_retractNonnegVec`,
  `PaperLib.PDE.isQuasiPositiveReactionOn_comp_retractNonnegVec`.
* `PaperLib.PDE.IsClassicalDirichletSystemSolutionOn`,
  `PaperLib.PDE.IsClassicalNeumannSystemSolutionOn`,
  `PaperLib.PDE.IsClassicalDirichletSystemSolutionOn.mono`,
  `PaperLib.PDE.IsClassicalNeumannSystemSolutionOn.mono`,
  `PaperLib.PDE.IsClassicalDirichletSystemSolutionOn.congr_on_closure`,
  `PaperLib.PDE.IsClassicalNeumannSystemSolutionOn.congr_on_closure`,
  `PaperLib.PDE.IsClassicalDirichletSystemSolutionOn.shift`,
  `PaperLib.PDE.IsClassicalNeumannSystemSolutionOn.shift`,
  `PaperLib.PDE.lpNorm_top_eq_sSup_closure_of_continuousOn`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open TauCeti.PDE (IsC11Domain IsC2AlphaDomain isC11Domain_iff isC2AlphaDomain_iff
  isC2AlphaDomain_ball isC2AlphaDomain_Ioo_oneDim not_isC11Domain_univ not_isC11Domain_empty)
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Bounded `C²` Euclidean domains -/

section C2BoundedDomain

variable {n : ℕ}

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C²` if every boundary point
`x₀ ∈ frontier Ω` admits a local `C²` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighborhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{x ∈ U | 0 < Φ x ⟨0, hn⟩}` and
`frontier Ω ∩ U` onto `{x ∈ U | Φ x ⟨0, hn⟩ = 0}`. -/
def IsC2BoundedDomain (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        Ω ∩ U = {x ∈ U | 0 < Φ x ⟨0, hn⟩} ∧
        frontier Ω ∩ U = {x ∈ U | Φ x ⟨0, hn⟩ = 0}

/-- Definitional unfolding of `PaperLib.PDE.IsC2BoundedDomain`. -/
theorem isC2BoundedDomain_def (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC2BoundedDomain hn Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            Ω ∩ U = {x ∈ U | 0 < Φ x ⟨0, hn⟩} ∧
            frontier Ω ∩ U = {x ∈ U | Φ x ⟨0, hn⟩ = 0}) := by
  rw [IsC2BoundedDomain]

@[grind =]
theorem isC2BoundedDomain_iff (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC2BoundedDomain hn Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            Ω ∩ U = {x ∈ U | 0 < Φ x ⟨0, hn⟩} ∧
            frontier Ω ∩ U = {x ∈ U | Φ x ⟨0, hn⟩ = 0} := by
  rw [IsC2BoundedDomain]

/-- Every bounded `C²` domain is open. -/
theorem IsC2BoundedDomain.isOpen {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : IsOpen Ω := hΩ.1

/-- Every bounded `C²` domain is bounded. -/
theorem IsC2BoundedDomain.isBounded {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : Bornology.IsBounded Ω := hΩ.2.1

/-- Every bounded `C²` domain is nonempty. -/
theorem IsC2BoundedDomain.nonempty {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : Ω.Nonempty := hΩ.2.2.1

/-- The closure of every bounded `C²` domain is compact. -/
theorem IsC2BoundedDomain.isCompact_closure {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The frontier of every bounded `C²` domain is compact. -/
theorem IsC2BoundedDomain.isCompact_frontier {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Every bounded `C²` domain has finite Lebesgue measure. -/
theorem IsC2BoundedDomain.measure_lt_top {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- Every bounded `C²` domain has strictly positive Lebesgue measure. -/
theorem IsC2BoundedDomain.measure_pos {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : 0 < volume Ω :=
  pos_iff_ne_zero.mpr (hΩ.isOpen.measure_ne_zero volume hΩ.nonempty)

/-- The frontier of every bounded `C²` domain is nonempty. -/
theorem IsC2BoundedDomain.frontier_nonempty {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : (frontier Ω).Nonempty := by
  have hcompl : Ωᶜ.Nonempty := by
    obtain ⟨C, hC⟩ := hΩ.isBounded.subset_closedBall 0
    let y : EuclideanSpace ℝ (Fin n) := (max C 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    refine ⟨y, fun hy ↦ ?_⟩
    have hy_le : ‖y‖ ≤ C := by simpa [mem_closedBall, dist_zero_right] using hC hy
    have hy_norm : ‖y‖ = max C 0 + 1 := by
      simp [y, norm_smul, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max C 0 + 1)]
    linarith [le_max_left C 0]
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hcl_sub : closure Ω ⊆ Ω := fun x hx ↦ by
    by_contra hx_not
    have hx_fr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
    rw [hfr] at hx_fr
    exact hx_fr
  have hclopen : IsClopen Ω := ⟨isClosed_of_closure_subset hcl_sub, hΩ.isOpen⟩
  rcases isClopen_iff.mp hclopen with rfl | rfl
  · obtain ⟨x, hx⟩ := hΩ.nonempty
    exact hx
  · obtain ⟨z, hz⟩ := hcompl
    exact hz (mem_univ z)

/-- For any open set `Ω` and local chart `(U, V, Φ, Ψ)` satisfying
`∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩`, the frontier intersection `frontier Ω ∩ U` automatically
equals `{x ∈ U | Φ x ⟨0, hn⟩ = 0}`. -/
private lemma chart_inter_and_frontier_eq {hn : 0 < n} {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hU : IsOpen U) (hV : IsOpen V)
    (hΦ_cont : ContinuousOn Φ U) (hΨ_cont : ContinuousOn Ψ V)
    (hΦUV : MapsTo Φ U V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) :
    Ω ∩ U = {x ∈ U | 0 < Φ x ⟨0, hn⟩} ∧ frontier Ω ∩ U = {x ∈ U | Φ x ⟨0, hn⟩ = 0} := by
  refine ⟨Set.ext fun x ↦ ⟨fun ⟨hxΩ, hxU⟩ ↦ ⟨hxU, (hchart x hxU).mp hxΩ⟩,
    fun ⟨hxU, hpos⟩ ↦ ⟨(hchart x hxU).mpr hpos, hxU⟩⟩, Set.ext fun x ↦ ?_⟩
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hx_fr, hxU⟩ ↦ ⟨hxU, ?_⟩, fun ⟨hxU, hzero⟩ ↦ ⟨?_, hxU⟩⟩
  · have hx_not : x ∉ Ω := fun hxΩ ↦ hx_fr.2 (hΩ_open.interior_eq.symm ▸ hxΩ)
    have hle : Φ x ⟨0, hn⟩ ≤ 0 := not_lt.mp ((hchart x hxU).not.mp hx_not)
    refine le_antisymm hle (not_lt.mp fun hneg ↦ ?_)
    let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun z ↦ Φ z ⟨0, hn⟩) ⁻¹' Iio 0
    have hW_open : IsOpen W :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
        hΦ_cont).isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨z, ⟨hzU, hz_neg⟩, hzΩ⟩ := mem_closure_iff.mp hx_fr.1 W hW_open ⟨hxU, hneg⟩
    linarith [(hchart z hzU).mp hzΩ, show Φ z ⟨0, hn⟩ < 0 from hz_neg]
  · have hx_not_int : x ∉ interior Ω := by
      rw [hΩ_open.interior_eq]
      exact fun hxΩ ↦ (ne_of_gt ((hchart x hxU).mp hxΩ)) hzero
    refine ⟨mem_closure_iff.mpr fun N hN hxN ↦ ?_, hx_not_int⟩
    have hyV : Φ x ∈ V := hΦUV hxU
    have hΨ_at : ContinuousAt Ψ (Φ x) := hΨ_cont.continuousAt (hV.mem_nhds hyV)
    have hnhds : V ∩ Ψ ⁻¹' (N ∩ U) ∈ 𝓝 (Φ x) := by
      refine Filter.inter_mem (hV.mem_nhds hyV)
        (hΨ_at.preimage_mem_nhds ((hN.inter hU).mem_nhds ?_))
      rw [hL hxU]
      exact ⟨hxN, hxU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let y₁ : EuclideanSpace ℝ (Fin n) := Φ x + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hy₁_ball : y₁ ∈ ball (Φ x) ε := by
      rw [mem_ball, dist_eq_norm, show y₁ - Φ x = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
        by simp [y₁], norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
        PiLp.norm_single, norm_one, mul_one]
      linarith
    obtain ⟨hy₁V, hΨN, hΨU⟩ := hball hy₁_ball
    refine ⟨Ψ y₁, hΨN, (hchart (Ψ y₁) hΨU).mpr ?_⟩
    rw [hR hy₁V]
    have hcoord : y₁ ⟨0, hn⟩ = Φ x ⟨0, hn⟩ + ε / 2 := by simp [y₁]
    linarith

/-- Equivalence between `IsC2BoundedDomain` and the interior-sign chart characterization matching
`IsC11Domain` and `IsC2AlphaDomain`. -/
theorem isC2BoundedDomain_iff_charts (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC2BoundedDomain hn Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧
            MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩ := by
  refine ⟨fun ⟨hO, hB, hne, hch⟩ ↦ ⟨hO, hB, hne, fun x₀ hx₀ ↦ ?_⟩,
    fun ⟨hO, hB, hne, hch⟩ ↦ ⟨hO, hB, hne, fun x₀ hx₀ ↦ ?_⟩⟩
  · obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦ, hΨ, hΦUV, hΨVU, hL, hR, hΩU, _⟩ := hch x₀ hx₀
    refine ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, fun x hxU ↦ ?_⟩
    have hmem := Set.ext_iff.mp hΩU x
    simp only [mem_inter_iff, mem_ofPred_eq] at hmem
    exact ⟨fun hxΩ ↦ (hmem.mp ⟨hxΩ, hxU⟩).2, fun hpos ↦ (hmem.mpr ⟨hxU, hpos⟩).1⟩
  · obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, hmem⟩ := hch x₀ hx₀
    obtain ⟨hΩU, hfrU⟩ := chart_inter_and_frontier_eq hO hU hV hΦ.continuousOn hΨ.continuousOn
      hΦUV hL hR hmem
    exact ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦ, hΨ, hΦUV, hΨVU, hL, hR, hΩU, hfrU⟩

/-- Every bounded `C^{2,α}` domain is a bounded `C²` domain. -/
theorem IsC2AlphaDomain.isC2BoundedDomain {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) : IsC2BoundedDomain hn Ω := by
  rw [isC2BoundedDomain_iff_charts]
  obtain ⟨hO, hB, hne, hch⟩ := (isC2AlphaDomain_iff hn Ω α).mp hΩ
  refine ⟨hO, hB, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, _, _, hmem⟩ := hch x₀ hx₀
  exact ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, hmem⟩

/-- A `C¹` map on an open set containing `closedBall x r` is Lipschitz on `ball x r`. -/
private lemma exists_lipschitzOnWith_ball_of_contDiffOn_one_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} {x : E} {r : ℝ}
    (hs : IsOpen s) (hg : ContDiffOn ℝ 1 g s) (hsub : closedBall x r ⊆ s) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (ball x r) := by
  have hcont : ContinuousOn (fun y ↦ ‖fderiv ℝ g y‖) (closedBall x r) :=
    ((hg.fderiv_of_isOpen hs (m := 0) (by norm_num)).continuousOn.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ (hg.contDiffAt (hs.mem_nhds (hsub (ball_subset_closedBall hy)))).differentiableAt
      one_ne_zero)
    (fun y hy ↦ ?_) (convex_ball x r)⟩
  have hle : ‖fderiv ℝ g y‖ ≤ M := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hM y (ball_subset_closedBall hy)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact hle.trans (Real.le_coe_toNNReal M)

/-- Shrinking a local diffeomorphism `(U, V, Φ, Ψ)` around `x₀ ∈ U` into open sub-neighborhoods
`U' ⊆ ball x₀ r` and `V' ⊆ ball (Φ x₀) ρ`. -/
private lemma shrink_chart_to_balls_aux
    {E : Type*} [NormedAddCommGroup E]
    {U V : Set E} {Φ Ψ : E → E} {x₀ : E} {r ρ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr : 0 < r) (hρ : 0 < ρ)
    (hsubU : ball x₀ r ⊆ U) (hsubV : ball (Φ x₀) ρ ⊆ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) :
    ∃ U' V' : Set E,
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ U' ⊆ ball x₀ r ∧ V' ⊆ ball (Φ x₀) ρ ∧
      MapsTo Φ U' V' ∧ MapsTo Ψ V' U' ∧ LeftInvOn Ψ Φ U' ∧ RightInvOn Ψ Φ V' := by
  let U' : Set E := ball x₀ r ∩ Φ ⁻¹' ball (Φ x₀) ρ
  let V' : Set E := ball (Φ x₀) ρ ∩ Ψ ⁻¹' U'
  have hU'_open : IsOpen U' := by
    have heq : U' = ball x₀ r ∩ (U ∩ Φ ⁻¹' ball (Φ x₀) ρ) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hsubU hx.1, hx.2⟩) (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦc.isOpen_inter_preimage hU isOpen_ball)
  have hV'_open : IsOpen V' := by
    have heq : V' = ball (Φ x₀) ρ ∩ (V ∩ Ψ ⁻¹' U') :=
      Subset.antisymm (fun _ hy ↦ ⟨hy.1, hsubV hy.1, hy.2⟩) (fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΨc.isOpen_inter_preimage hV hU'_open)
  refine ⟨U', V', hU'_open, hV'_open, ⟨mem_ball_self hr, mem_ball_self hρ⟩,
    inter_subset_left, inter_subset_left, ?_, fun _ hy ↦ hy.2,
    hL.mono (inter_subset_left.trans hsubU), hR.mono (inter_subset_left.trans hsubV)⟩
  intro x hx
  exact ⟨hx.2, by simpa [Set.mem_preimage, hL (hsubU hx.1)] using hx⟩

/-- Every bounded `C²` domain is a bounded `C^{1,1}` domain. -/
theorem IsC2BoundedDomain.isC11Domain {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : IsC11Domain hn Ω := by
  rw [isC11Domain_iff]
  obtain ⟨hO, hB, hne, hch⟩ := (isC2BoundedDomain_iff_charts hn Ω).mp hΩ
  refine ⟨hO, hB, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦ, hΨ, hmem⟩ := hch x₀ hx₀
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hV (Φ x₀) (hΦUV hx₀U)
  have hcU : closedBall x₀ (δ₁ / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hδ₁)).trans hB₁
  have hcV : closedBall (Φ x₀) (δ₂ / 2) ⊆ V :=
    (closedBall_subset_ball (half_lt_self hδ₂)).trans hB₂
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_ball_of_contDiffOn_one_aux hU
    (hΦ.fderiv_of_isOpen hU (m := 1) (by norm_num)) hcU
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzOnWith_ball_of_contDiffOn_one_aux hV
    (hΨ.fderiv_of_isOpen hV (m := 1) (by norm_num)) hcV
  obtain ⟨U', V', hU', hV', hx₀U', hU'sub, hV'sub, hΦ', hΨ', hL', hR'⟩ :=
    shrink_chart_to_balls_aux hU hV (half_pos hδ₁) (half_pos hδ₂)
      (ball_subset_closedBall.trans hcU) (ball_subset_closedBall.trans hcV)
      hΦ.continuousOn hΨ.continuousOn hL hR
  exact ⟨U', V', Φ, Ψ, max K₁ K₂, hU', hV', hx₀U', hΦ', hΨ', hL', hR',
    (hΦ.of_le (by norm_num)).mono (hU'sub.trans (ball_subset_closedBall.trans hcU)),
    (hΨ.of_le (by norm_num)).mono (hV'sub.trans (ball_subset_closedBall.trans hcV)),
    (hK₁.mono hU'sub).weaken (le_max_left K₁ K₂),
    (hK₂.mono hV'sub).weaken (le_max_right K₁ K₂),
    fun x hx ↦ hmem x (hcU (ball_subset_closedBall (hU'sub hx)))⟩

/-- Every bounded `C²` domain is regular open (`interior (closure Ω) = Ω`). -/
theorem IsC2BoundedDomain.interior_closure_eq {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) : interior (closure Ω) = Ω :=
  hΩ.isC11Domain.interior_closure_eq

/-- Every open Euclidean ball of positive radius in `ℝⁿ` (`n ≥ 1`) is a bounded `C²` domain. -/
theorem isC2BoundedDomain_ball (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsC2BoundedDomain hn (ball c R) :=
  IsC2AlphaDomain.isC2BoundedDomain (isC2AlphaDomain_ball hn c hR le_rfl)

/-- Every nonempty bounded open interval `(a, b) ⊆ ℝ¹` is a bounded `C²` domain. -/
theorem isC2BoundedDomain_Ioo_oneDim {a b : ℝ} (hab : a < b) :
    IsC2BoundedDomain zero_lt_one {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} :=
  IsC2AlphaDomain.isC2BoundedDomain (isC2AlphaDomain_Ioo_oneDim hab le_rfl)

/-- The whole space `ℝⁿ` (`n ≥ 1`) is not a bounded `C²` domain. -/
theorem not_isC2BoundedDomain_univ (hn : 0 < n) :
    ¬ IsC2BoundedDomain hn (univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ not_isC11Domain_univ hn h.isC11Domain

/-- The empty set is not a bounded `C²` domain. -/
theorem not_isC2BoundedDomain_empty (hn : 0 < n) :
    ¬ IsC2BoundedDomain hn (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ not_isC11Domain_empty hn h.isC11Domain

end C2BoundedDomain

/-! ### 2. Intrinsic outward unit normals via local `C¹` defining functions -/

section OuterUnitNormal

variable {n : ℕ}

/-- A vector `ν` is an outward unit normal to `Ω ⊆ ℝⁿ` at `x₀` if `x₀ ∈ frontier Ω`, `‖ν‖ = 1`,
and there exist an open neighborhood `U ∋ x₀` and a `C¹` local defining function `ψ : ℝⁿ → ℝ` on
`U` with `gradient ψ x₀ ≠ 0`, `Ω ∩ U = {x ∈ U | ψ x < 0}`, `frontier Ω ∩ U = {x ∈ U | ψ x = 0}`,
and `ν = ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀`. -/
def IsOuterUnitNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 ψ U ∧ gradient ψ x₀ ≠ 0 ∧
      Ω ∩ U = {x ∈ U | ψ x < 0} ∧ frontier Ω ∩ U = {x ∈ U | ψ x = 0} ∧
      ν = ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀

/-- Definitional unfolding of `PaperLib.PDE.IsOuterUnitNormal`. -/
theorem isOuterUnitNormal_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ ν : EuclideanSpace ℝ (Fin n)) :
    IsOuterUnitNormal Ω x₀ ν =
      (x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
          IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 ψ U ∧ gradient ψ x₀ ≠ 0 ∧
          Ω ∩ U = {x ∈ U | ψ x < 0} ∧ frontier Ω ∩ U = {x ∈ U | ψ x = 0} ∧
          ν = ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀) := by
  rw [IsOuterUnitNormal]

@[grind =]
theorem isOuterUnitNormal_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ ν : EuclideanSpace ℝ (Fin n)) :
    IsOuterUnitNormal Ω x₀ ν ↔
      x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
          IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 ψ U ∧ gradient ψ x₀ ≠ 0 ∧
          Ω ∩ U = {x ∈ U | ψ x < 0} ∧ frontier Ω ∩ U = {x ∈ U | ψ x = 0} ∧
          ν = ‖gradient ψ x₀‖⁻¹ • gradient ψ x₀ := by
  rw [IsOuterUnitNormal]

/-- Frontier membership projection from `IsOuterUnitNormal`. -/
theorem IsOuterUnitNormal.mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hν : IsOuterUnitNormal Ω x₀ ν) :
    x₀ ∈ frontier Ω := hν.1

/-- Unit-norm projection from `IsOuterUnitNormal`. -/
theorem IsOuterUnitNormal.norm_eq_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hν : IsOuterUnitNormal Ω x₀ ν) :
    ‖ν‖ = 1 := hν.2.1

/-- Directional derivative of a `C¹` function `ψ` along a ray `s ↦ x₀ + s • v` at `s = 0`. -/
private lemma hasDerivAt_ray_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀U : x₀ ∈ U) (hψ : ContDiffOn ℝ 1 ψ U) (v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ ψ (x₀ + s • v)) ⟪gradient ψ x₀, v⟫_ℝ 0 := by
  have hdiff : DifferentiableAt ℝ ψ x₀ :=
    (hψ.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have h0 : x₀ + (0 : ℝ) • v = x₀ := by simp
  have hf : HasFDerivAt ψ (fderiv ℝ ψ (x₀ + (0 : ℝ) • v)) (x₀ + (0 : ℝ) • v) := by
    rw [h0]; exact hdiff.hasFDerivAt
  have hc := hf.comp_hasDerivAt 0 hline
  rw [h0, ← inner_gradient_left] at hc
  exact hc

/-- Chart independence and uniqueness of `IsOuterUnitNormal` at any boundary point `x₀`. -/
theorem IsOuterUnitNormal.unique {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ ν₁ ν₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsOuterUnitNormal Ω x₀ ν₁) (h₂ : IsOuterUnitNormal Ω x₀ ν₂) :
    ν₁ = ν₂ := by
  by_contra hne
  obtain ⟨hx₀_fr, hnorm₁, U₁, ψ₁, hU₁, hx₀U₁, hψ₁_cd, hgrad₁_ne, hΩU₁, hfrU₁, hν₁_eq⟩ := h₁
  obtain ⟨_, hnorm₂, U₂, ψ₂, hU₂, hx₀U₂, hψ₂_cd, hgrad₂_ne, hΩU₂, hfrU₂, hν₂_eq⟩ := h₂
  have hinner_lt : ⟪ν₁, ν₂⟫_ℝ < 1 := by
    have hsq : 0 < ‖ν₁ - ν₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, hnorm₁, hnorm₂] at hsq
    linarith
  let w : EuclideanSpace ℝ (Fin n) := ν₂ - ν₁
  have hg₁_pos : 0 < ‖gradient ψ₁ x₀‖ := norm_pos_iff.mpr hgrad₁_ne
  have hg₂_pos : 0 < ‖gradient ψ₂ x₀‖ := norm_pos_iff.mpr hgrad₂_ne
  have hgrad₁_eq : gradient ψ₁ x₀ = ‖gradient ψ₁ x₀‖ • ν₁ := by
    rw [hν₁_eq, smul_smul, mul_inv_cancel₀ hg₁_pos.ne', one_smul]
  have hgrad₂_eq : gradient ψ₂ x₀ = ‖gradient ψ₂ x₀‖ • ν₂ := by
    rw [hν₂_eq, smul_smul, mul_inv_cancel₀ hg₂_pos.ne', one_smul]
  have hw₁_neg : ⟪gradient ψ₁ x₀, w⟫_ℝ < 0 := by
    rw [hgrad₁_eq, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hnorm₁]
    nlinarith
  have hw₂_pos : 0 < ⟪gradient ψ₂ x₀, w⟫_ℝ := by
    rw [hgrad₂_eq, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hnorm₂]
    have hcomm : ⟪ν₂, ν₁⟫_ℝ = ⟪ν₁, ν₂⟫_ℝ := real_inner_comm ν₁ ν₂
    nlinarith
  have hψ₁0 : ψ₁ x₀ = 0 := ((Set.ext_iff.mp hfrU₁ x₀).mp ⟨hx₀_fr, hx₀U₁⟩).2
  have hψ₂0 : ψ₂ x₀ = 0 := ((Set.ext_iff.mp hfrU₂ x₀).mp ⟨hx₀_fr, hx₀U₂⟩).2
  have hd₁ := hasDerivAt_ray_zero hU₁ hx₀U₁ hψ₁_cd w
  have hd₂ := hasDerivAt_ray_zero hU₂ hx₀U₂ hψ₂_cd w
  have hev₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ψ₁ (x₀ + s • w) < 0 := by
    have hlt := hd₁.tendsto_slope_zero_right.eventually (Iio_mem_nhds hw₁_neg)
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs hs_pos
    rw [zero_smul, add_zero, zero_add, hψ₁0, sub_zero, smul_eq_mul] at hs
    exact neg_of_mul_neg_right hs (inv_nonneg.mpr (le_of_lt hs_pos))
  have hev₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ψ₂ (x₀ + s • w) := by
    have hgt := hd₂.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hw₂_pos)
    filter_upwards [hgt, self_mem_nhdsWithin] with s hs hs_pos
    rw [zero_smul, add_zero, zero_add, hψ₂0, sub_zero, smul_eq_mul] at hs
    exact pos_of_mul_pos_right hs (inv_nonneg.mpr (le_of_lt hs_pos))
  have hline_cont : Continuous (fun s : ℝ ↦ x₀ + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hevU : ∀ᶠ s in 𝓝[>] (0 : ℝ), x₀ + s • w ∈ U₁ ∩ U₂ := by
    have h0 : x₀ + (0 : ℝ) • w ∈ U₁ ∩ U₂ := by simpa using ⟨hx₀U₁, hx₀U₂⟩
    exact mem_nhdsWithin_of_mem_nhds
      (hline_cont.continuousAt.preimage_mem_nhds ((hU₁.inter hU₂).mem_nhds h0))
  obtain ⟨s, ⟨hs₁, hs₂⟩, hsU₁, hsU₂⟩ := ((hev₁.and hev₂).and hevU).exists
  have hzΩ : x₀ + s • w ∈ Ω := ((Set.ext_iff.mp hΩU₁ (x₀ + s • w)).mpr ⟨hsU₁, hs₁⟩).1
  have hz_neg₂ : ψ₂ (x₀ + s • w) < 0 := ((Set.ext_iff.mp hΩU₂ (x₀ + s • w)).mp ⟨hzΩ, hsU₂⟩).2
  linarith

/-- Moving inward from `x₀ ∈ frontier Ω` along `-ν` immediately enters `Ω`. -/
theorem IsOuterUnitNormal.exists_inward_ray {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hν : IsOuterUnitNormal Ω x₀ ν) :
    ∃ r > 0, ∀ s ∈ Ioo (0 : ℝ) r, x₀ - s • ν ∈ Ω := by
  obtain ⟨hx₀_fr, _, U, ψ, hU, hx₀U, hψ_cd, hgrad_ne, hΩU, hfrU, hν_eq⟩ := hν
  have hg_pos : 0 < ‖gradient ψ x₀‖ := norm_pos_iff.mpr hgrad_ne
  have hψ0 : ψ x₀ = 0 := ((Set.ext_iff.mp hfrU x₀).mp ⟨hx₀_fr, hx₀U⟩).2
  have hinner_neg : ⟪gradient ψ x₀, -ν⟫_ℝ < 0 := by
    rw [hν_eq, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖gradient ψ x₀‖⁻¹ * ‖gradient ψ x₀‖ ^ 2 = ‖gradient ψ x₀‖ := by
      field_simp [hg_pos.ne']
    linarith
  have hd := hasDerivAt_ray_zero hU hx₀U hψ_cd (-ν)
  have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), ψ (x₀ - s • ν) < 0 := by
    have hlt := hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hinner_neg)
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs hs_pos
    rw [zero_smul, add_zero, zero_add, hψ0, sub_zero, smul_eq_mul, smul_neg, ← sub_eq_add_neg] at hs
    exact neg_of_mul_neg_right hs (inv_nonneg.mpr (le_of_lt hs_pos))
  have hline_cont : Continuous (fun s : ℝ ↦ x₀ - s • ν) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hevU : ∀ᶠ s in 𝓝[>] (0 : ℝ), x₀ - s • ν ∈ U :=
    mem_nhdsWithin_of_mem_nhds
      (hline_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx₀U)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_neg.and hevU)
  refine ⟨r, hr_pos, fun s hs ↦ ?_⟩
  have hmem : s ∈ ball (0 : ℝ) r ∩ Ioi 0 := by
    refine ⟨?_, hs.1⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  obtain ⟨hψ_neg, hsU⟩ := hr_sub hmem
  exact ((Set.ext_iff.mp hΩU (x₀ - s • ν)).mpr ⟨hsU, hψ_neg⟩).1

/-- Outward unit normal at `x₀ ∈ sphere c R` on a Euclidean ball `ball c R` (`n ≥ 1`, `R > 0`). -/
theorem isOuterUnitNormal_ball (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ sphere c R) :
    IsOuterUnitNormal (ball c R) x₀ (R⁻¹ • (x₀ - c)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfront : frontier (ball c R) = sphere c R := frontier_ball c hR.ne'
  have hx₀_norm : ‖x₀ - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx₀
  have hunit : ‖R⁻¹ • (x₀ - c)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx₀_norm, inv_mul_cancel₀ hR.ne']
  have hgrad : gradient (fun x ↦ ‖x - c‖ ^ 2 - R ^ 2) x₀ = (2 : ℝ) • (x₀ - c) := by
    have hfd : fderiv ℝ (fun x ↦ ‖x - c‖ ^ 2 - R ^ 2) x₀ = _ :=
      (((hasStrictFDerivAt_norm_sq (x₀ - c)).hasFDerivAt.comp x₀
        ((hasFDerivAt_id x₀).sub_const c)).sub_const (R ^ 2)).fderiv
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd]
    simp [real_inner_smul_left, inner_sub_left]
  refine ⟨hfront.symm ▸ hx₀, hunit, univ, fun x ↦ ‖x - c‖ ^ 2 - R ^ 2, isOpen_univ, mem_univ x₀,
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).contDiffOn,
    ?_, ?_, ?_, ?_⟩
  · rw [hgrad]
    intro h0
    have : ‖(2 : ℝ) • (x₀ - c)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx₀_norm] at this
    linarith
  · ext x
    simp only [mem_inter_iff, mem_univ, and_true, mem_ofPred_eq, true_and, mem_ball, dist_eq_norm,
      sub_neg]
    exact ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg (x - c)]) h,
      fun h ↦ by nlinarith [norm_nonneg (x - c)]⟩
  · rw [hfront]
    ext x
    simp only [mem_inter_iff, mem_univ, and_true, mem_ofPred_eq, true_and, mem_sphere,
      dist_eq_norm, sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (x - c), hR]⟩
  · rw [hgrad, norm_smul, Real.norm_of_nonneg zero_le_two, hx₀_norm, smul_smul]
    congr 1
    field_simp [hR.ne']

end OuterUnitNormal

/-! ### 3. Admissible and quasi-positive parabolic reactions -/

section ReactionPredicates

variable {n m : ℕ}

/-- A reaction field `F : ℝⁿ → (Fin m → ℝ) → (Fin m → ℝ)` is admissible on `Ω` if there exists a
spatial Hölder exponent `α > 0` such that on every state box `{z | ∀ i, |z i| ≤ R}` (`R ≥ 0`),
`x ↦ F x z` is uniformly `α`-Hölder on `closure Ω` and `z ↦ F x z` is uniformly Lipschitz for
all `x ∈ closure Ω`. -/
def IsAdmissibleParabolicReactionOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∃ α : ℝ≥0, 0 < α ∧ ∀ R : ℝ, 0 ≤ R →
    ∃ C L : ℝ≥0,
      (∀ z : Fin m → ℝ, (∀ i, |z i| ≤ R) → HolderOnWith C α (fun x ↦ F x z) (closure Ω)) ∧
      (∀ x ∈ closure Ω, LipschitzOnWith L (F x) {z : Fin m → ℝ | ∀ i, |z i| ≤ R})

/-- Definitional unfolding of `PaperLib.PDE.IsAdmissibleParabolicReactionOn`. -/
theorem isAdmissibleParabolicReactionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsAdmissibleParabolicReactionOn Ω F =
      (∃ α : ℝ≥0, 0 < α ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ C L : ℝ≥0,
          (∀ z : Fin m → ℝ, (∀ i, |z i| ≤ R) → HolderOnWith C α (fun x ↦ F x z) (closure Ω)) ∧
          (∀ x ∈ closure Ω, LipschitzOnWith L (F x) {z : Fin m → ℝ | ∀ i, |z i| ≤ R})) := by
  rw [IsAdmissibleParabolicReactionOn]

@[grind =]
theorem isAdmissibleParabolicReactionOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsAdmissibleParabolicReactionOn Ω F ↔
      ∃ α : ℝ≥0, 0 < α ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ C L : ℝ≥0,
          (∀ z : Fin m → ℝ, (∀ i, |z i| ≤ R) → HolderOnWith C α (fun x ↦ F x z) (closure Ω)) ∧
          (∀ x ∈ closure Ω, LipschitzOnWith L (F x) {z : Fin m → ℝ | ∀ i, |z i| ≤ R}) := by
  rw [IsAdmissibleParabolicReactionOn]

/-- Every admissible parabolic reaction on `Ω` is jointly continuous on `closure Ω ×ˢ univ`. -/
theorem IsAdmissibleParabolicReactionOn.continuousOn_uncurry
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) ↦ F p.1 p.2)
      (closure Ω ×ˢ univ) := by
  obtain ⟨α, hα, hboxes⟩ := isAdmissibleParabolicReactionOn_iff _ _ |>.mp hF
  intro ⟨x₀, z₀⟩ ⟨hx₀, _⟩
  let R : ℝ := ‖z₀‖ + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨C, L, hHol, hLip⟩ := hboxes R hR_nn
  have hz₀_R : ∀ i, |z₀ i| ≤ R := fun i ↦
    (Real.norm_eq_abs (z₀ i) ▸ norm_le_pi_norm z₀ i).trans (by dsimp only [R]; linarith)
  have hcont_x : ContinuousWithinAt (fun x ↦ F x z₀) (closure Ω) x₀ :=
    (hHol z₀ hz₀_R).continuousOn hα x₀ hx₀
  rw [Metric.continuousWithinAt_iff] at hcont_x ⊢
  intro ε hε
  obtain ⟨δ_x, hδ_x, hx_close⟩ := hcont_x (ε / 2) (half_pos hε)
  let δ_z : ℝ := min 1 ((ε / 2) / ((L : ℝ) + 1))
  have hδ_z : 0 < δ_z := lt_min one_pos (div_pos (half_pos hε) (by positivity))
  refine ⟨min δ_x δ_z, lt_min hδ_x hδ_z, fun ⟨x, z⟩ ⟨hx, _⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdx : dist x x₀ < δ_x :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdz : dist z z₀ < δ_z :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hz_R : ∀ i, |z i| ≤ R := fun i ↦ by
    have h1 : |z i - z₀ i| ≤ dist z z₀ := Real.norm_eq_abs _ ▸ dist_le_pi_dist z z₀ i
    have h2 : dist z z₀ < 1 := hdz.trans_le (min_le_left _ _)
    have h3 : |z₀ i| ≤ ‖z₀‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm z₀ i
    have htri := abs_sub_abs_le_abs_sub (z i) (z₀ i)
    dsimp only [R]
    linarith
  have hlip_xz := (hLip x hx).dist_le_mul z hz_R z₀ hz₀_R
  have hLz_lt : (L : ℝ) * dist z z₀ < ε / 2 := by
    have hlt : dist z z₀ < (ε / 2) / ((L : ℝ) + 1) := hdz.trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (L : ℝ) + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    nlinarith [dist_nonneg (x := z) (y := z₀), NNReal.coe_nonneg L]
  have hx_lt : dist (F x z₀) (F x₀ z₀) < ε / 2 := hx_close hx hdx
  calc dist (F x z) (F x₀ z₀)
      ≤ dist (F x z) (F x z₀) + dist (F x z₀) (F x₀ z₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hlip_xz.trans_lt hLz_lt) hx_lt
    _ = ε := add_halves ε

/-- On a bounded set `Ω`, every admissible parabolic reaction is uniformly bounded on
`closure Ω ×ˢ {z | ∀ i, |z i| ≤ R}` for any `R ≥ 0`. -/
theorem IsAdmissibleParabolicReactionOn.exists_norm_le_on_box
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∀ x ∈ closure Ω, ∀ z : Fin m → ℝ, (∀ i, |z i| ≤ R) → ‖F x z‖ ≤ M := by
  have hbox_eq : {z : Fin m → ℝ | ∀ i, |z i| ≤ R} = closedBall 0 R := by
    ext z
    simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR,
      Real.norm_eq_abs]
  have hcomp : IsCompact (closure Ω ×ˢ {z : Fin m → ℝ | ∀ i, |z i| ≤ R}) := by
    rw [hbox_eq]
    exact hbdd.isCompact_closure.prod (isCompact_closedBall 0 R)
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    (hF.continuousOn_uncurry.mono (prod_mono le_rfl (subset_univ _)))
  exact ⟨max M₀ 0, le_max_right M₀ 0, fun x hx z hz ↦
    (hM₀ (x, z) ⟨hx, hz⟩).trans (le_max_left M₀ 0)⟩

/-- A reaction `F : ℝⁿ → (Fin m → ℝ) → (Fin m → ℝ)` is quasi-positive on `Ω` if whenever
`z ≥ 0` componentwise has `z i = 0`, the `i`-th reaction component satisfies `0 ≤ F x z i` for all
`x ∈ Ω`. -/
def IsQuasiPositiveReactionOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ x ∈ Ω, ∀ z : Fin m → ℝ, (∀ j, 0 ≤ z j) → ∀ i : Fin m, z i = 0 → 0 ≤ F x z i

/-- Definitional unfolding of `PaperLib.PDE.IsQuasiPositiveReactionOn`. -/
theorem isQuasiPositiveReactionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsQuasiPositiveReactionOn Ω F =
      (∀ x ∈ Ω, ∀ z : Fin m → ℝ, (∀ j, 0 ≤ z j) → ∀ i : Fin m, z i = 0 → 0 ≤ F x z i) := by
  rw [IsQuasiPositiveReactionOn]

@[grind =]
theorem isQuasiPositiveReactionOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsQuasiPositiveReactionOn Ω F ↔
      ∀ x ∈ Ω, ∀ z : Fin m → ℝ, (∀ j, 0 ≤ z j) → ∀ i : Fin m, z i = 0 → 0 ≤ F x z i := by
  rw [IsQuasiPositiveReactionOn]

/-- Componentwise nonnegative retraction `z ↦ fun i ↦ max (z i) 0` onto `[0, ∞)^m`. -/
def retractNonnegVec (z : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ max (z i) 0

/-- Definitional unfolding of `PaperLib.PDE.retractNonnegVec`. -/
theorem retractNonnegVec_def (z : Fin m → ℝ) :
    retractNonnegVec z = fun i ↦ max (z i) 0 := by
  funext i; rw [retractNonnegVec]

@[simp, grind =]
theorem retractNonnegVec_apply (z : Fin m → ℝ) (i : Fin m) :
    retractNonnegVec z i = max (z i) 0 := by
  rw [retractNonnegVec]

/-- `retractNonnegVec` is `1`-Lipschitz on `Fin m → ℝ`. -/
theorem lipschitzWith_retractNonnegVec : LipschitzWith 1 (retractNonnegVec (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [retractNonnegVec_apply, retractNonnegVec_apply, Real.dist_eq]
  have h1 : |max (z₁ i) 0 - max (z₂ i) 0| ≤ |z₁ i - z₂ i| := by
    rcases le_total (z₁ i) 0 with h10 | h01 <;> rcases le_total (z₂ i) 0 with h20 | h02
    · rw [max_eq_right h10, max_eq_right h20, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right h10, max_eq_left h02, zero_sub, abs_neg, abs_of_nonneg h02,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left h01, max_eq_right h20, sub_zero, abs_of_nonneg h01,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h01, max_eq_left h02]
  exact h1.trans (Real.dist_eq (z₁ i) (z₂ i) ▸ dist_le_pi_dist z₁ z₂ i)

/-- Precomposing a reaction defined on `[0, ∞)^m` with `retractNonnegVec` yields an admissible
parabolic reaction on `ℝ^m` whenever it satisfies the Hölder–Lipschitz bounds on nonnegative state
boxes `[0, R]^m`. -/
theorem isAdmissibleParabolicReactionOn_comp_retractNonnegVec
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {α : ℝ≥0} (hα : 0 < α)
    (hnonneg_boxes : ∀ R : ℝ, 0 ≤ R →
      ∃ C L : ℝ≥0,
        (∀ z : Fin m → ℝ, (∀ i, z i ∈ Icc 0 R) → HolderOnWith C α (fun x ↦ F x z) (closure Ω)) ∧
        (∀ x ∈ closure Ω, LipschitzOnWith L (F x) {z : Fin m → ℝ | ∀ i, z i ∈ Icc 0 R})) :
    IsAdmissibleParabolicReactionOn Ω (fun x z ↦ F x (retractNonnegVec z)) := by
  rw [isAdmissibleParabolicReactionOn_iff]
  refine ⟨α, hα, fun R hR ↦ ?_⟩
  obtain ⟨C, L, hHol, hLip⟩ := hnonneg_boxes R hR
  have hmaps : MapsTo (retractNonnegVec (m := m))
      {z : Fin m → ℝ | ∀ i, |z i| ≤ R} {z : Fin m → ℝ | ∀ i, z i ∈ Icc 0 R} :=
    fun z hz i ↦ ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hz i)) hR⟩
  refine ⟨C, L * 1, fun z hz ↦ hHol (retractNonnegVec z) (hmaps hz), fun x hx ↦ ?_⟩
  exact (hLip x hx).comp lipschitzWith_retractNonnegVec.lipschitzOnWith hmaps

/-- Precomposing a quasi-positive reaction with `retractNonnegVec` preserves quasi-positivity and
agrees with `F` on `[0, ∞)^m`. -/
theorem isQuasiPositiveReactionOn_comp_retractNonnegVec
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hqp : IsQuasiPositiveReactionOn Ω F) :
    IsQuasiPositiveReactionOn Ω (fun x z ↦ F x (retractNonnegVec z)) := by
  rw [isQuasiPositiveReactionOn_iff] at hqp ⊢
  intro x hx z hz i hzi
  have heq : retractNonnegVec z = z := funext fun j ↦ by simp [max_eq_left (hz j)]
  rw [heq]
  exact hqp x hx z hz i hzi

end ReactionPredicates

/-! ### 4. Classical Dirichlet and Neumann reaction–diffusion system solutions -/

section ClassicalSolutions

variable {n m : ℕ}

/-- Classical solution `u : ℝ → ℝⁿ → (Fin m → ℝ)` on `[0, T)` of the weakly coupled `m`-component
Dirichlet reaction–diffusion system `∂ₜuᵢ - dᵢ Δ uᵢ = Fᵢ(x, u)` in `(0, T) × Ω` with homogeneous
Dirichlet boundary condition `u = 0` on `[0, T) × frontier Ω`, `C¹(closure Ω)` spatial regularity
on `(0, T)`, and initial datum `u₀` on `closure Ω`. -/
def IsClassicalDirichletSystemSolutionOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) : Prop :=
  0 < T ∧
  (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
    (Ico 0 T ×ˢ closure Ω)) ∧
  (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
  (∀ t ∈ Ico 0 T, ∀ y ∈ frontier Ω, ∀ i, u t y i = 0) ∧
  (∀ t ∈ Ioo 0 T, ∀ i,
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closure Ω) ∧ ∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
  (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
    HasDerivAt (fun s ↦ u s x i)
      (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
  (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
    ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
      |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)

/-- Definitional unfolding of `PaperLib.PDE.IsClassicalDirichletSystemSolutionOn`. -/
theorem isClassicalDirichletSystemSolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u =
      (0 < T ∧
      (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
        (Ico 0 T ×ˢ closure Ω)) ∧
      (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
      (∀ t ∈ Ico 0 T, ∀ y ∈ frontier Ω, ∀ i, u t y i = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ i,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousOn g (closure Ω) ∧ ∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
      (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
        HasDerivAt (fun s ↦ u s x i)
          (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
      (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
        ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
          |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)) := by
  rw [IsClassicalDirichletSystemSolutionOn]

@[grind =]
theorem isClassicalDirichletSystemSolutionOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u ↔
      0 < T ∧
      (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
        (Ico 0 T ×ˢ closure Ω)) ∧
      (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
      (∀ t ∈ Ico 0 T, ∀ y ∈ frontier Ω, ∀ i, u t y i = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ i,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousOn g (closure Ω) ∧ ∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
      (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
        HasDerivAt (fun s ↦ u s x i)
          (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
      (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
        ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
          |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B) := by
  rw [IsClassicalDirichletSystemSolutionOn]

/-- Classical solution `u : ℝ → ℝⁿ → (Fin m → ℝ)` on `[0, T)` of the weakly coupled `m`-component
Neumann reaction–diffusion system `∂ₜuᵢ - dᵢ Δ uᵢ = Fᵢ(x, u)` in `(0, T) × Ω` with homogeneous
Neumann boundary condition `⟪∇uᵢ, ν⟫ = 0` on `(0, T) × frontier Ω` and initial datum `u₀` on
`closure Ω`. -/
def IsClassicalNeumannSystemSolutionOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) : Prop :=
  0 < T ∧
  (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
    (Ico 0 T ×ˢ closure Ω)) ∧
  (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
  (∀ t ∈ Ioo 0 T, ∀ i,
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closure Ω) ∧
      (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
      (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν → ⟪g y, ν⟫_ℝ = 0)) ∧
  (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
    HasDerivAt (fun s ↦ u s x i)
      (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
  (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
    ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
      |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)

/-- Definitional unfolding of `PaperLib.PDE.IsClassicalNeumannSystemSolutionOn`. -/
theorem isClassicalNeumannSystemSolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u =
      (0 < T ∧
      (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
        (Ico 0 T ×ˢ closure Ω)) ∧
      (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
      (∀ t ∈ Ioo 0 T, ∀ i,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousOn g (closure Ω) ∧
          (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
          (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν → ⟪g y, ν⟫_ℝ = 0)) ∧
      (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
        HasDerivAt (fun s ↦ u s x i)
          (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
      (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
        ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
          |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)) := by
  rw [IsClassicalNeumannSystemSolutionOn]

@[grind =]
theorem isClassicalNeumannSystemSolutionOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u ↔
      0 < T ∧
      (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
        (Ico 0 T ×ˢ closure Ω)) ∧
      (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
      (∀ t ∈ Ioo 0 T, ∀ i,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousOn g (closure Ω) ∧
          (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
          (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν → ⟪g y, ν⟫_ℝ = 0)) ∧
      (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
        HasDerivAt (fun s ↦ u s x i)
          (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
      (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
        ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
          |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B) := by
  rw [IsClassicalNeumannSystemSolutionOn]

/-- Horizon monotonicity for classical Dirichlet system solutions (`0 < T₁ ≤ T₂`). -/
theorem IsClassicalDirichletSystemSolutionOn.mono {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T₁ T₂ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T₂ u)
    (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ T₁ u := by
  rw [isClassicalDirichletSystemSolutionOn_iff] at hu ⊢
  obtain ⟨_, hcont, hu0, hbc, hgrad, hcd, hpde, hloc⟩ := hu
  refine ⟨hT₁, fun i ↦ (hcont i).mono (prod_mono (Ico_subset_Ico_right hle) le_rfl), hu0,
    fun t ht ↦ hbc t (Ico_subset_Ico_right hle ht),
    fun t ht ↦ hgrad t (Ioo_subset_Ioo_right hle ht),
    fun t ht ↦ hcd t (Ioo_subset_Ioo_right hle ht),
    fun t ht ↦ hpde t (Ioo_subset_Ioo_right hle ht),
    fun t ht ↦ ?_⟩
  obtain ⟨ε₀, hε₀, _, B, hB⟩ := hloc t (Ioo_subset_Ioo_right hle ht)
  let ε : ℝ := min ε₀ (min t (T₁ - t) / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos (lt_min ht.1 (sub_pos.mpr ht.2)))
  have hsub_ε₀ : Icc (t - ε) (t + ε) ⊆ Icc (t - ε₀) (t + ε₀) :=
    Icc_subset_Icc (by linarith [min_le_left ε₀ (min t (T₁ - t) / 2)])
      (by linarith [min_le_left ε₀ (min t (T₁ - t) / 2)])
  have hsub₁ : Icc (t - ε) (t + ε) ⊆ Ioo 0 T₁ := fun s hs ↦ by
    have h2 : ε ≤ min t (T₁ - t) / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1, min_le_left t (T₁ - t), ht.1],
      by linarith [hs.2, min_le_right t (T₁ - t), ht.2]⟩
  exact ⟨ε, hε, hsub₁, B, fun s hs ↦ hB s (hsub_ε₀ hs)⟩

/-- Horizon monotonicity for classical Neumann system solutions (`0 < T₁ ≤ T₂`). -/
theorem IsClassicalNeumannSystemSolutionOn.mono {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T₁ T₂ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T₂ u)
    (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ T₁ u := by
  rw [isClassicalNeumannSystemSolutionOn_iff] at hu ⊢
  obtain ⟨_, hcont, hu0, hneu, hcd, hpde, hloc⟩ := hu
  refine ⟨hT₁, fun i ↦ (hcont i).mono (prod_mono (Ico_subset_Ico_right hle) le_rfl), hu0,
    fun t ht ↦ hneu t (Ioo_subset_Ioo_right hle ht),
    fun t ht ↦ hcd t (Ioo_subset_Ioo_right hle ht),
    fun t ht ↦ hpde t (Ioo_subset_Ioo_right hle ht),
    fun t ht ↦ ?_⟩
  obtain ⟨ε₀, hε₀, _, B, hB⟩ := hloc t (Ioo_subset_Ioo_right hle ht)
  let ε : ℝ := min ε₀ (min t (T₁ - t) / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos (lt_min ht.1 (sub_pos.mpr ht.2)))
  have hsub_ε₀ : Icc (t - ε) (t + ε) ⊆ Icc (t - ε₀) (t + ε₀) :=
    Icc_subset_Icc (by linarith [min_le_left ε₀ (min t (T₁ - t) / 2)])
      (by linarith [min_le_left ε₀ (min t (T₁ - t) / 2)])
  have hsub₁ : Icc (t - ε) (t + ε) ⊆ Ioo 0 T₁ := fun s hs ↦ by
    have h2 : ε ≤ min t (T₁ - t) / 2 := min_le_right _ _
    exact ⟨by linarith [hs.1, min_le_left t (T₁ - t), ht.1],
      by linarith [hs.2, min_le_right t (T₁ - t), ht.2]⟩
  exact ⟨ε, hε, hsub₁, B, fun s hs ↦ hB s (hsub_ε₀ hs)⟩

/-- Spatial-closure congruence for classical Dirichlet system solutions on an open set `Ω`. -/
theorem IsClassicalDirichletSystemSolutionOn.congr_on_closure
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu₁ : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u₁)
    (heq : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u₂ t x = u₁ t x) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u₂ := by
  rw [isClassicalDirichletSystemSolutionOn_iff] at hu₁ ⊢
  obtain ⟨hT, hcont, hu0, hbc, hgrad, hcd, hpde, hloc⟩ := hu₁
  have hev_x : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
      EventuallyEq (𝓝 x) (fun y ↦ u₂ t y i) (fun y ↦ u₁ t y i) := fun t ht x hx i ↦
    Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦
      congrFun (heq t ⟨ht.1.le, ht.2⟩ y (subset_closure hy)) i
  have hev_t : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
      EventuallyEq (𝓝 t) (fun s ↦ u₂ s x i) (fun s ↦ u₁ s x i) := fun t ht x hx i ↦
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      congrFun (heq s ⟨hs.1.le, hs.2⟩ x (subset_closure hx)) i
  refine ⟨hT,
    fun i ↦ (hcont i).congr fun p hp ↦ congrFun (heq p.1 hp.1 p.2 hp.2) i,
    fun x hx i ↦ (congrFun (heq 0 ⟨le_rfl, hT⟩ x hx) i).trans (hu0 x hx i),
    fun t ht y hy i ↦
      (congrFun (heq t ht y (frontier_subset_closure hy)) i).trans (hbc t ht y hy i),
    fun t ht i ↦ ?_,
    fun t ht i ↦ (hcd t ht i).congr fun x hx ↦
      congrFun (heq t ⟨ht.1.le, ht.2⟩ x (subset_closure hx)) i,
    fun t ht x hx i ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨g, hg_cont, hg_eq⟩ := hgrad t ht i
    refine ⟨g, hg_cont, fun x hx ↦ ?_⟩
    have hgr : gradient (fun y ↦ u₂ t y i) x = gradient (fun y ↦ u₁ t y i) x := by
      simp only [gradient, Filter.EventuallyEq.fderiv_eq (hev_x t ht x hx i)]
    exact hgr.trans (hg_eq x hx)
  · have hlap : Laplacian.laplacian (fun y ↦ u₂ t y i) x =
        Laplacian.laplacian (fun y ↦ u₁ t y i) x :=
      (InnerProductSpace.laplacian_congr_nhds (hev_x t ht x hx i)).self_of_nhds
    rw [hlap, heq t ⟨ht.1.le, ht.2⟩ x (subset_closure hx)]
    exact (hpde t ht x hx i).congr_of_eventuallyEq (hev_t t ht x hx i)
  · obtain ⟨ε, hε, hsub, B, hB⟩ := hloc t ht
    refine ⟨ε, hε, hsub, B, fun s hs x hx i ↦ ?_⟩
    have hs_Ioo : s ∈ Ioo 0 T := hsub hs
    rw [Filter.EventuallyEq.deriv_eq (hev_t s hs_Ioo x hx i),
      (InnerProductSpace.laplacian_congr_nhds (hev_x s hs_Ioo x hx i)).self_of_nhds]
    exact hB s hs x hx i

/-- Spatial-closure congruence for classical Neumann system solutions on an open set `Ω`. -/
theorem IsClassicalNeumannSystemSolutionOn.congr_on_closure
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu₁ : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u₁)
    (heq : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u₂ t x = u₁ t x) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u₂ := by
  rw [isClassicalNeumannSystemSolutionOn_iff] at hu₁ ⊢
  obtain ⟨hT, hcont, hu0, hneu, hcd, hpde, hloc⟩ := hu₁
  have hev_x : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
      EventuallyEq (𝓝 x) (fun y ↦ u₂ t y i) (fun y ↦ u₁ t y i) := fun t ht x hx i ↦
    Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦
      congrFun (heq t ⟨ht.1.le, ht.2⟩ y (subset_closure hy)) i
  have hev_t : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
      EventuallyEq (𝓝 t) (fun s ↦ u₂ s x i) (fun s ↦ u₁ s x i) := fun t ht x hx i ↦
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
      congrFun (heq s ⟨hs.1.le, hs.2⟩ x (subset_closure hx)) i
  refine ⟨hT,
    fun i ↦ (hcont i).congr fun p hp ↦ congrFun (heq p.1 hp.1 p.2 hp.2) i,
    fun x hx i ↦ (congrFun (heq 0 ⟨le_rfl, hT⟩ x hx) i).trans (hu0 x hx i),
    fun t ht i ↦ ?_,
    fun t ht i ↦ (hcd t ht i).congr fun x hx ↦
      congrFun (heq t ⟨ht.1.le, ht.2⟩ x (subset_closure hx)) i,
    fun t ht x hx i ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨g, hg_cont, hg_eq, hg_bc⟩ := hneu t ht i
    refine ⟨g, hg_cont, fun x hx ↦ ?_, hg_bc⟩
    have hgr : gradient (fun y ↦ u₂ t y i) x = gradient (fun y ↦ u₁ t y i) x := by
      simp only [gradient, Filter.EventuallyEq.fderiv_eq (hev_x t ht x hx i)]
    exact hgr.trans (hg_eq x hx)
  · have hlap : Laplacian.laplacian (fun y ↦ u₂ t y i) x =
        Laplacian.laplacian (fun y ↦ u₁ t y i) x :=
      (InnerProductSpace.laplacian_congr_nhds (hev_x t ht x hx i)).self_of_nhds
    rw [hlap, heq t ⟨ht.1.le, ht.2⟩ x (subset_closure hx)]
    exact (hpde t ht x hx i).congr_of_eventuallyEq (hev_t t ht x hx i)
  · obtain ⟨ε, hε, hsub, B, hB⟩ := hloc t ht
    refine ⟨ε, hε, hsub, B, fun s hs x hx i ↦ ?_⟩
    have hs_Ioo : s ∈ Ioo 0 T := hsub hs
    rw [Filter.EventuallyEq.deriv_eq (hev_t s hs_Ioo x hx i),
      (InnerProductSpace.laplacian_congr_nhds (hev_x s hs_Ioo x hx i)).self_of_nhds]
    exact hB s hs x hx i

/-- Positive time-shift of a classical Dirichlet system solution: for `0 < T₀ < T`,
`s ↦ u (T₀ + s)` solves on `[0, T - T₀)` starting from `u T₀`. -/
theorem IsClassicalDirichletSystemSolutionOn.shift {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u)
    (hT₀ : T₀ ∈ Ioo 0 T) :
    IsClassicalDirichletSystemSolutionOn Ω d F (u T₀) (T - T₀) (fun s x ↦ u (T₀ + s) x) := by
  rw [isClassicalDirichletSystemSolutionOn_iff] at hu ⊢
  obtain ⟨_, hcont, _, hbc, hgrad, hcd, hpde, hloc⟩ := hu
  have hshift_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (T₀ + p.1, p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hshift_maps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (T₀ + p.1, p.2))
      (Ico 0 (T - T₀) ×ˢ closure Ω) (Ico 0 T ×ˢ closure Ω) :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.1, hT₀.1], by linarith [hp.1.2]⟩, hp.2⟩
  refine ⟨sub_pos.mpr hT₀.2,
    fun i ↦ (hcont i).comp hshift_cont.continuousOn hshift_maps,
    fun x _ i ↦ by simp,
    fun s hs y hy i ↦ hbc (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ y hy i,
    fun s hs i ↦ hgrad (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ i,
    fun s hs i ↦ hcd (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ i,
    fun s hs x hx i ↦ ?_,
    fun s hs ↦ ?_⟩
  · have h1 := hpde (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ x hx i
    exact (h1.comp s ((hasDerivAt_id s).const_add T₀)).congr_deriv (mul_one _)
  · obtain ⟨ε₀, hε₀, _, B, hB⟩ :=
      hloc (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩
    let ε : ℝ := min ε₀ (min s (T - T₀ - s) / 2)
    have hε : 0 < ε := lt_min hε₀ (half_pos (lt_min hs.1 (sub_pos.mpr hs.2)))
    have hsub₁ : Icc (s - ε) (s + ε) ⊆ Ioo 0 (T - T₀) := fun τ hτ ↦
      ⟨by linarith [hτ.1, min_le_right ε₀ (min s (T - T₀ - s) / 2),
          min_le_left s (T - T₀ - s), hs.1],
       by linarith [hτ.2, min_le_right ε₀ (min s (T - T₀ - s) / 2),
          min_le_right s (T - T₀ - s), hs.2]⟩
    refine ⟨ε, hε, hsub₁, B, fun τ hτ x hx i ↦ ?_⟩
    have hτ_mem : T₀ + τ ∈ Icc (T₀ + s - ε₀) (T₀ + s + ε₀) :=
      ⟨by linarith [hτ.1, min_le_left ε₀ (min s (T - T₀ - s) / 2)],
       by linarith [hτ.2, min_le_left ε₀ (min s (T - T₀ - s) / 2)]⟩
    have hτ_Ioo : T₀ + τ ∈ Ioo 0 T := by
      have hτ0 : τ ∈ Ioo 0 (T - T₀) := hsub₁ hτ
      exact ⟨by linarith [hτ0.1, hT₀.1], by linarith [hτ0.2]⟩
    have h1 := hpde (T₀ + τ) hτ_Ioo x hx i
    have hder : deriv (fun r ↦ u (T₀ + r) x i) τ = deriv (fun r ↦ u r x i) (T₀ + τ) :=
      (((h1.comp τ ((hasDerivAt_id τ).const_add T₀)).congr_deriv (mul_one _)).deriv).trans
        h1.deriv.symm
    rw [hder]
    exact hB (T₀ + τ) hτ_mem x hx i

/-- Positive time-shift of a classical Neumann system solution: for `0 < T₀ < T`,
`s ↦ u (T₀ + s)` solves on `[0, T - T₀)` starting from `u T₀`. -/
theorem IsClassicalNeumannSystemSolutionOn.shift {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u)
    (hT₀ : T₀ ∈ Ioo 0 T) :
    IsClassicalNeumannSystemSolutionOn Ω d F (u T₀) (T - T₀) (fun s x ↦ u (T₀ + s) x) := by
  rw [isClassicalNeumannSystemSolutionOn_iff] at hu ⊢
  obtain ⟨_, hcont, _, hneu, hcd, hpde, hloc⟩ := hu
  have hshift_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (T₀ + p.1, p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hshift_maps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (T₀ + p.1, p.2))
      (Ico 0 (T - T₀) ×ˢ closure Ω) (Ico 0 T ×ˢ closure Ω) :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.1, hT₀.1], by linarith [hp.1.2]⟩, hp.2⟩
  refine ⟨sub_pos.mpr hT₀.2,
    fun i ↦ (hcont i).comp hshift_cont.continuousOn hshift_maps,
    fun x _ i ↦ by simp,
    fun s hs i ↦ hneu (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ i,
    fun s hs i ↦ hcd (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ i,
    fun s hs x hx i ↦ ?_,
    fun s hs ↦ ?_⟩
  · have h1 := hpde (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩ x hx i
    exact (h1.comp s ((hasDerivAt_id s).const_add T₀)).congr_deriv (mul_one _)
  · obtain ⟨ε₀, hε₀, _, B, hB⟩ :=
      hloc (T₀ + s) ⟨by linarith [hs.1, hT₀.1], by linarith [hs.2]⟩
    let ε : ℝ := min ε₀ (min s (T - T₀ - s) / 2)
    have hε : 0 < ε := lt_min hε₀ (half_pos (lt_min hs.1 (sub_pos.mpr hs.2)))
    have hsub₁ : Icc (s - ε) (s + ε) ⊆ Ioo 0 (T - T₀) := fun τ hτ ↦
      ⟨by linarith [hτ.1, min_le_right ε₀ (min s (T - T₀ - s) / 2),
          min_le_left s (T - T₀ - s), hs.1],
       by linarith [hτ.2, min_le_right ε₀ (min s (T - T₀ - s) / 2),
          min_le_right s (T - T₀ - s), hs.2]⟩
    refine ⟨ε, hε, hsub₁, B, fun τ hτ x hx i ↦ ?_⟩
    have hτ_mem : T₀ + τ ∈ Icc (T₀ + s - ε₀) (T₀ + s + ε₀) :=
      ⟨by linarith [hτ.1, min_le_left ε₀ (min s (T - T₀ - s) / 2)],
       by linarith [hτ.2, min_le_left ε₀ (min s (T - T₀ - s) / 2)]⟩
    have hτ_Ioo : T₀ + τ ∈ Ioo 0 T := by
      have hτ0 : τ ∈ Ioo 0 (T - T₀) := hsub₁ hτ
      exact ⟨by linarith [hτ0.1, hT₀.1], by linarith [hτ0.2]⟩
    have h1 := hpde (T₀ + τ) hτ_Ioo x hx i
    have hder : deriv (fun r ↦ u (T₀ + r) x i) τ = deriv (fun r ↦ u r x i) (T₀ + τ) :=
      (((h1.comp τ ((hasDerivAt_id τ).const_add T₀)).congr_deriv (mul_one _)).deriv).trans
        h1.deriv.symm
    rw [hder]
    exact hB (T₀ + τ) hτ_mem x hx i

/-- Every scalar function continuous on `closure Ω` of a bounded `C²` domain `Ω` belongs to
`L^∞(Ω, volume.restrict Ω)`. -/
theorem memLp_top_of_continuousOn_closure {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2BoundedDomain hn Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) :
    MemLp f ⊤ (volume.restrict Ω) := by
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf
  have hcont_Ω : ContinuousOn f Ω := hf.mono subset_closure
  exact memLp_top_of_bound (hcont_Ω.aestronglyMeasurable hΩ.isOpen.measurableSet) M
    ((ae_restrict_mem hΩ.isOpen.measurableSet).mono fun x hx ↦ hM x (subset_closure hx))

/-- On any bounded `C²` domain `Ω`, the essential supremum `lpNorm f ⊤ (volume.restrict Ω)` of a
function `f` continuous on `closure Ω` equals `sSup ((fun x ↦ |f x|) '' closure Ω)`. -/
theorem lpNorm_top_eq_sSup_closure_of_continuousOn {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω)) :
    lpNorm f ⊤ (volume.restrict Ω) = sSup ((fun x ↦ |f x|) '' closure Ω) := by
  let S : Set ℝ := (fun x ↦ |f x|) '' closure Ω
  obtain ⟨x₀, hx₀Ω⟩ := hΩ.nonempty
  have hSne : S.Nonempty := ⟨|f x₀|, x₀, subset_closure hx₀Ω, rfl⟩
  have hScomp : IsCompact S := hΩ.isCompact_closure.image_of_continuousOn hf.abs
  have hSbdd : BddAbove S := hScomp.bddAbove
  have hS_nn : 0 ≤ sSup S :=
    (abs_nonneg (f x₀)).trans (le_csSup hSbdd ⟨x₀, subset_closure hx₀Ω, rfl⟩)
  have hf_lp := memLp_top_of_continuousOn_closure hΩ hf
  have hle₁ : lpNorm f ⊤ (volume.restrict Ω) ≤ sSup S := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hf_lp.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hS_nn (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact le_csSup hSbdd ⟨x, subset_closure hx, rfl⟩
  have hle₂ : sSup S ≤ lpNorm f ⊤ (volume.restrict Ω) := by
    set M := lpNorm f ⊤ (volume.restrict Ω)
    have hae : ∀ᵐ x ∂volume.restrict Ω, ‖f x‖ ≤ M := ae_le_lpNorm_exponent_top hf_lp
    have hΩ_le : ∀ x ∈ Ω, |f x| ≤ M := fun x hx ↦ by
      by_contra hgt
      push Not at hgt
      let W : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ (fun z ↦ |f z|) ⁻¹' Ioi M
      have hW_open : IsOpen W :=
        (hf.abs.mono subset_closure).isOpen_inter_preimage hΩ.isOpen isOpen_Ioi
      have hW_ne : W.Nonempty := ⟨x, hx, hgt⟩
      have hW_pos : volume W ≠ 0 := hW_open.measure_ne_zero volume hW_ne
      have hW_zero : volume W = 0 := by
        have h1 : ∀ᵐ z ∂volume, z ∈ Ω → |f z| ≤ M := by
          simpa [Real.norm_eq_abs] using ae_imp_of_ae_restrict hae
        exact measure_mono_null (fun z ⟨hzΩ, hzM⟩ ↦ fun hle_z ↦ not_le_of_gt hzM (hle_z hzΩ)) h1
      exact hW_pos hW_zero
    have hcl_le : ∀ y ∈ closure Ω, |f y| ≤ M := fun y hy ↦ by
      by_contra hgt
      push Not at hgt
      have hcw := hf.abs y hy
      rw [Metric.continuousWithinAt_iff] at hcw
      obtain ⟨δ, hδ, hclose⟩ := hcw ((|f y| - M) / 2) (by linarith)
      obtain ⟨z, hzΩ, hz_dist⟩ := Metric.mem_closure_iff.mp hy δ hδ
      rw [dist_comm] at hz_dist
      have h1 := hclose (subset_closure hzΩ) hz_dist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1, hΩ_le z hzΩ]
    exact csSup_le hSne (by rintro _ ⟨y, hy, rfl⟩; exact hcl_le y hy)
  exact le_antisymm hle₁ hle₂

/-- Pointwise bound `|f x| ≤ lpNorm f ⊤ (volume.restrict Ω)` for all `x ∈ closure Ω` when `f` is
continuous on `closure Ω` and `Ω` is a bounded `C²` domain. -/
theorem abs_le_lpNorm_top_of_continuousOn_closure {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    |f x| ≤ lpNorm f ⊤ (volume.restrict Ω) := by
  rw [lpNorm_top_eq_sSup_closure_of_continuousOn hΩ hf]
  exact le_csSup (hΩ.isCompact_closure.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

end ClassicalSolutions

end PaperLib.PDE

end
