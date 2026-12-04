module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Annular Domains and Boundary Geometry

This module develops the topological and differential-geometric properties of annular regions
`D \ closure ω` formed by removing the closure of an inner domain `ω` from a strictly larger
outer domain `D`.

## Main Definitions

- `FreeBoundary.annularRegion`: the annular region `D \ closure ω` associated with sets `D` and
  `ω` in a topological space.
- `FreeBoundary.IsAdmissibleC2AlphaInclusion`: predicate stating that `D, ω ⊆ ℝⁿ` are simply
  connected `C^{2,α}` domains with `closure ω ⊆ D` such that `D \ closure ω` is connected.

## Main Results

- `FreeBoundary.disjoint_frontier_of_closure_subset`, `FreeBoundary.closure_annularRegion_eq`,
  `FreeBoundary.frontier_annularRegion_eq`: topological separation, closure, and frontier
  identities for `D \ closure ω`.
- `FreeBoundary.exists_pos_dist_closure_frontier`,
  `FreeBoundary.exists_pos_norm_sub_closure_frontier`: positive separation between `closure ω`
  and `frontier D` in proper metric and normed spaces.
- `FreeBoundary.isC2AlphaDomain_annularRegion` and
  `FreeBoundary.IsAdmissibleC2AlphaInclusion.isC2AlphaDomain_annularRegion`: the annular region
  of nested `C^{2,α}` domains is again a `C^{2,α}` domain.
- `FreeBoundary.c1OutwardNormal_annularRegion_outer` and
  `FreeBoundary.c1OutwardNormal_annularRegion_inner`: the outward unit normal of `D \ closure ω`
  coincides with the outward unit normal of `D` on `frontier D` and with the negation of the
  outward unit normal of `ω` on `frontier ω`.
- `FreeBoundary.isAdmissibleC2AlphaInclusion_concentricBalls`,
  `FreeBoundary.not_isAdmissibleC2AlphaInclusion_concentricBalls_dim1`,
  `FreeBoundary.not_isAdmissibleC2AlphaInclusion_self`: non-degenerate witness in dimension
  `n ≥ 2` and sharpness counterexamples.

## Axioms

All results are proved under standard Lean axioms.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace FreeBoundary

/-! ### Annular regions and basic set-theoretic API -/

section Basic

variable {E : Type*} [TopologicalSpace E]

/-- The annular region `D \ closure ω` obtained by removing the closure of `ω` from `D`. -/
def annularRegion (D ω : Set E) : Set E :=
  D \ closure ω

/-- Unfolding equality for `FreeBoundary.annularRegion`. -/
theorem annularRegion_def (D ω : Set E) : annularRegion D ω = D \ closure ω := by
  rw [annularRegion]

/-- Membership characterization for `FreeBoundary.annularRegion`. -/
@[simp, grind =]
theorem mem_annularRegion_iff {D ω : Set E} {x : E} :
    x ∈ annularRegion D ω ↔ x ∈ D ∧ x ∉ closure ω := by
  rw [annularRegion_def, Set.mem_sdiff]

/-- The annular region `D \ closure ω` is contained in the outer set `D`. -/
theorem annularRegion_subset (D ω : Set E) : annularRegion D ω ⊆ D := by
  rw [annularRegion_def]
  exact Set.sdiff_subset

/-- If `D` is open, then `annularRegion D ω` is open. -/
theorem isOpen_annularRegion {D ω : Set E} (hD : IsOpen D) : IsOpen (annularRegion D ω) := by
  rw [annularRegion_def]
  exact hD.sdiff isClosed_closure

/-- The annular region `D \ closure ω` is disjoint from `closure ω`. -/
theorem disjoint_annularRegion_closure (D ω : Set E) :
    Disjoint (annularRegion D ω) (closure ω) := by
  rw [annularRegion_def]
  exact disjoint_sdiff_left

end Basic

/-! ### Topological boundary and closure separation -/

section TopologicalSeparation

variable {E : Type*} [TopologicalSpace E]

/-- If `D` is open and `closure ω ⊆ D`, then `frontier D` and `frontier ω` are disjoint. -/
theorem disjoint_frontier_of_closure_subset {D ω : Set E} (hD : IsOpen D)
    (hsub : closure ω ⊆ D) : Disjoint (frontier D) (frontier ω) := by
  rw [Set.disjoint_left]
  intro x hxD hxω
  have hx_notD : x ∉ D := by
    rw [← hD.interior_eq]
    exact hxD.2
  exact hx_notD (hsub (frontier_subset_closure hxω))

/-- If `D` and `ω` are open with `closure ω ⊆ D` and `ω` is regular open
(`interior (closure ω) = ω`), then `closure (annularRegion D ω) = closure D \ ω`. -/
theorem closure_annularRegion_eq {D ω : Set E} (hD : IsOpen D) (hω : IsOpen ω)
    (hsub : closure ω ⊆ D) (hreg : interior (closure ω) = ω) :
    closure (annularRegion D ω) = closure D \ ω := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    refine ⟨closure_mono (annularRegion_subset D ω) hx, ?_⟩
    have hsub_compl : annularRegion D ω ⊆ ωᶜ := fun y hy ↦ by
      rw [mem_annularRegion_iff] at hy
      exact fun hyω ↦ hy.2 (subset_closure hyω)
    exact (closure_minimal hsub_compl hω.isClosed_compl) hx
  · rintro x ⟨hxclD, hxnotω⟩
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    by_cases hxD : x ∈ D
    · have hnot_sub : ¬ (U ∩ D ⊆ closure ω) := by
        intro hUD
        have hxint : x ∈ interior (closure ω) :=
          interior_maximal hUD (hU.inter hD) ⟨hxU, hxD⟩
        rw [hreg] at hxint
        exact hxnotω hxint
      obtain ⟨y, ⟨hyU, hyD⟩, hynotcl⟩ := Set.not_subset.mp hnot_sub
      exact ⟨y, hyU, mem_annularRegion_iff.mpr ⟨hyD, hynotcl⟩⟩
    · have hxnotcl : x ∉ closure ω := fun h ↦ hxD (hsub h)
      have hopen : IsOpen (U \ closure ω) := hU.sdiff isClosed_closure
      obtain ⟨y, ⟨hyU, hynotcl⟩, hyD⟩ :=
        _root_.mem_closure_iff.mp hxclD (U \ closure ω) hopen ⟨hxU, hxnotcl⟩
      exact ⟨y, hyU, mem_annularRegion_iff.mpr ⟨hyD, hynotcl⟩⟩

/-- If `D` and `ω` are open with `closure ω ⊆ D` and `interior (closure ω) = ω`, then
`frontier (annularRegion D ω) = frontier D ∪ frontier ω`. -/
theorem frontier_annularRegion_eq {D ω : Set E} (hD : IsOpen D) (hω : IsOpen ω)
    (hsub : closure ω ⊆ D) (hreg : interior (closure ω) = ω) :
    frontier (annularRegion D ω) = frontier D ∪ frontier ω := by
  ext x
  rw [frontier, (isOpen_annularRegion hD).interior_eq,
    closure_annularRegion_eq hD hω hsub hreg, Set.mem_sdiff, Set.mem_sdiff,
    mem_annularRegion_iff, mem_union, frontier, hD.interior_eq, frontier, hω.interior_eq,
    Set.mem_sdiff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hxclD, hxnotω⟩, hnot⟩
    by_cases hxD : x ∈ D
    · right
      refine ⟨?_, hxnotω⟩
      by_contra hnotcl
      exact hnot ⟨hxD, hnotcl⟩
    · left
      exact ⟨hxclD, hxD⟩
  · rintro (⟨hxclD, hxnotD⟩ | ⟨hxclω, hxnotω⟩)
    · refine ⟨⟨hxclD, fun hxω ↦ hxnotD (hsub (subset_closure hxω))⟩, ?_⟩
      rintro ⟨hxD, _⟩
      exact hxnotD hxD
    · refine ⟨⟨subset_closure (hsub hxclω), hxnotω⟩, ?_⟩
      rintro ⟨_, hxnotcl⟩
      exact hxnotcl hxclω

/-- In a proper metric space, if `ω` is bounded, `D` is open, `closure ω ⊆ D`, and `frontier D`
is nonempty, then `closure ω` and `frontier D` are separated by a strictly positive distance. -/
theorem exists_pos_dist_closure_frontier {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {D ω : Set X} (hω_bdd : Bornology.IsBounded ω) (hD : IsOpen D) (hsub : closure ω ⊆ D)
    (hfrD : (frontier D).Nonempty) :
    ∃ d₀ > 0, ∀ x ∈ closure ω, ∀ y ∈ frontier D, d₀ < dist x y := by
  by_cases hne : (closure ω).Nonempty
  · have hcomp : IsCompact (closure ω) := hω_bdd.isCompact_closure
    have hcont : ContinuousOn (fun x ↦ Metric.infDist x (frontier D)) (closure ω) :=
      (Metric.continuous_infDist_pt (frontier D)).continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
    have hx₀_not : x₀ ∉ frontier D := by
      intro hmem
      have : x₀ ∉ D := by
        rw [← hD.interior_eq]
        exact hmem.2
      exact this (hsub hx₀)
    have hpos : 0 < Metric.infDist x₀ (frontier D) :=
      (isClosed_frontier.notMem_iff_infDist_pos hfrD).mp hx₀_not
    refine ⟨Metric.infDist x₀ (frontier D) / 2, half_pos hpos, fun x hx y hy ↦ ?_⟩
    have hle1 : Metric.infDist x₀ (frontier D) ≤ Metric.infDist x (frontier D) := hmin hx
    have hle2 : Metric.infDist x (frontier D) ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hne] at hx⟩

/-- Normed-space version of `FreeBoundary.exists_pos_dist_closure_frontier`. -/
theorem exists_pos_norm_sub_closure_frontier {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {D ω : Set X} (hω_bdd : Bornology.IsBounded ω) (hD : IsOpen D) (hsub : closure ω ⊆ D)
    (hfrD : (frontier D).Nonempty) :
    ∃ d₀ > 0, ∀ x ∈ closure ω, ∀ y ∈ frontier D, d₀ < ‖x - y‖ := by
  obtain ⟨d₀, hd₀, hdist⟩ := exists_pos_dist_closure_frontier hω_bdd hD hsub hfrD
  refine ⟨d₀, hd₀, fun x hx y hy ↦ ?_⟩
  simpa [dist_eq_norm] using hdist x hx y hy

end TopologicalSeparation

/-! ### Admissible `C^{2,α}` domain inclusions -/

section AdmissibleInclusion

/-- A pair `(D, ω)` of domains in `ℝⁿ` (`n ≥ 1`) forms an admissible `C^{2,α}` inclusion if both
`D` and `ω` are simply connected `C^{2,α}` domains with `closure ω ⊆ D` and connected annular
region `D \ closure ω`. -/
def IsAdmissibleC2AlphaInclusion {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  TauCeti.PDE.IsC2AlphaDomain hn D α ∧
  TauCeti.PDE.IsC2AlphaDomain hn ω α ∧
  IsSimplyConnected D ∧
  IsSimplyConnected ω ∧
  closure ω ⊆ D ∧
  IsConnected (annularRegion D ω)

/-- Unfolding equality for `FreeBoundary.IsAdmissibleC2AlphaInclusion`. -/
theorem isAdmissibleC2AlphaInclusion_def {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleC2AlphaInclusion hn α D ω =
      (TauCeti.PDE.IsC2AlphaDomain hn D α ∧
        TauCeti.PDE.IsC2AlphaDomain hn ω α ∧
        IsSimplyConnected D ∧
        IsSimplyConnected ω ∧
        closure ω ⊆ D ∧
        IsConnected (annularRegion D ω)) := by
  rw [IsAdmissibleC2AlphaInclusion]

/-- Logical equivalence characterization of `FreeBoundary.IsAdmissibleC2AlphaInclusion`. -/
@[simp]
theorem isAdmissibleC2AlphaInclusion_iff {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleC2AlphaInclusion hn α D ω ↔
      TauCeti.PDE.IsC2AlphaDomain hn D α ∧
        TauCeti.PDE.IsC2AlphaDomain hn ω α ∧
        IsSimplyConnected D ∧
        IsSimplyConnected ω ∧
        closure ω ⊆ D ∧
        IsConnected (annularRegion D ω) := by
  rw [IsAdmissibleC2AlphaInclusion]

/-- The outer domain of an admissible `C^{2,α}` inclusion is a `C^{2,α}` domain. -/
theorem IsAdmissibleC2AlphaInclusion.isC2AlphaDomain_outer {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    TauCeti.PDE.IsC2AlphaDomain hn D α :=
  (isAdmissibleC2AlphaInclusion_iff hn α D ω).mp h |>.1

/-- The inner domain of an admissible `C^{2,α}` inclusion is a `C^{2,α}` domain. -/
theorem IsAdmissibleC2AlphaInclusion.isC2AlphaDomain_inner {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    TauCeti.PDE.IsC2AlphaDomain hn ω α :=
  (isAdmissibleC2AlphaInclusion_iff hn α D ω).mp h |>.2.1

/-- The outer domain of an admissible `C^{2,α}` inclusion is simply connected. -/
theorem IsAdmissibleC2AlphaInclusion.isSimplyConnected_outer {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    IsSimplyConnected D :=
  (isAdmissibleC2AlphaInclusion_iff hn α D ω).mp h |>.2.2.1

/-- The inner domain of an admissible `C^{2,α}` inclusion is simply connected. -/
theorem IsAdmissibleC2AlphaInclusion.isSimplyConnected_inner {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    IsSimplyConnected ω :=
  (isAdmissibleC2AlphaInclusion_iff hn α D ω).mp h |>.2.2.2.1

/-- The closure of the inner domain is contained in the outer domain. -/
theorem IsAdmissibleC2AlphaInclusion.closure_subset {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    closure ω ⊆ D :=
  (isAdmissibleC2AlphaInclusion_iff hn α D ω).mp h |>.2.2.2.2.1

/-- The annular region of an admissible `C^{2,α}` inclusion is connected. -/
theorem IsAdmissibleC2AlphaInclusion.isConnected_annularRegion {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    IsConnected (annularRegion D ω) :=
  (isAdmissibleC2AlphaInclusion_iff hn α D ω).mp h |>.2.2.2.2.2

/-- The annular region of an admissible `C^{2,α}` inclusion is nonempty. -/
theorem IsAdmissibleC2AlphaInclusion.nonempty_annularRegion {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    (annularRegion D ω).Nonempty :=
  h.isConnected_annularRegion.nonempty

/-- The frontier of the annular region of an admissible inclusion is `frontier D ∪ frontier ω`. -/
theorem IsAdmissibleC2AlphaInclusion.frontier_eq {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    frontier (annularRegion D ω) = frontier D ∪ frontier ω :=
  frontier_annularRegion_eq h.isC2AlphaDomain_outer.isOpen h.isC2AlphaDomain_inner.isOpen
    h.closure_subset h.isC2AlphaDomain_inner.interior_closure_eq

/-- The outer and inner frontiers of an admissible inclusion are disjoint. -/
theorem IsAdmissibleC2AlphaInclusion.disjoint_frontiers {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    Disjoint (frontier D) (frontier ω) :=
  disjoint_frontier_of_closure_subset h.isC2AlphaDomain_outer.isOpen h.closure_subset

/-- The closure of the annular region of an admissible inclusion is `closure D \ ω`. -/
theorem IsAdmissibleC2AlphaInclusion.closure_eq {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    closure (annularRegion D ω) = closure D \ ω :=
  closure_annularRegion_eq h.isC2AlphaDomain_outer.isOpen h.isC2AlphaDomain_inner.isOpen
    h.closure_subset h.isC2AlphaDomain_inner.interior_closure_eq

end AdmissibleInclusion

/-! ### `C^{2,α}` regularity and outward unit normals of annular domains -/

section Geometry

private theorem mem_closure_iff_nonneg_of_chart {n : ℕ} {hn : 0 < n}
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hL : LeftInvOn Ψ Φ U)
    (hR : RightInvOn Ψ Φ V) (hΦcont : ContinuousOn Φ U) (hΨcont : ContinuousOn Ψ V)
    (hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) :
    x ∈ closure Ω ↔ 0 ≤ Φ x ⟨0, hn⟩ := by
  constructor
  · intro hxcl
    by_contra hneg
    push Not at hneg
    have hcont_coord : ContinuousOn (fun z ↦ Φ z ⟨0, hn⟩) U :=
      (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.comp_continuousOn hΦcont
    have hWopen : IsOpen (U ∩ {z | Φ z ⟨0, hn⟩ < 0}) :=
      hcont_coord.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨z, ⟨hzU, hzneg⟩, hzΩ⟩ :=
      _root_.mem_closure_iff.mp hxcl (U ∩ {z | Φ z ⟨0, hn⟩ < 0}) hWopen ⟨hxU, hneg⟩
    simp only [Set.mem_ofPred_eq] at hzneg
    have hzpos : 0 < Φ z ⟨0, hn⟩ := (hchart z hzU).mp hzΩ
    linarith
  · intro hnn
    rcases hnn.eq_or_lt with hzero | hpos
    · rw [_root_.mem_closure_iff]
      intro W hW hxW
      have hyV : Φ x ∈ V := hΦUV hxU
      have hVopen : IsOpen (V ∩ Ψ ⁻¹' (W ∩ U)) :=
        hΨcont.isOpen_inter_preimage hV (hW.inter hU)
      have hy_mem : Φ x ∈ V ∩ Ψ ⁻¹' (W ∩ U) := ⟨hyV, by
        change Ψ (Φ x) ∈ W ∩ U
        rw [hL hxU]
        exact ⟨hxW, hxU⟩⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen (Φ x) hy_mem
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
      let y' : EuclideanSpace ℝ (Fin n) := Φ x + (ε / 2) • e₀
      have he₀_norm : ‖e₀‖ = 1 := by
        simp [e₀, PiLp.norm_single]
      have hy'_ball : y' ∈ Metric.ball (Φ x) ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y' - Φ x = (ε / 2) • e₀ := by simp [y']
        rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
      obtain ⟨hy'V, hy'WU⟩ := hball hy'_ball
      have hΨy'W : Ψ y' ∈ W := hy'WU.1
      have hΨy'U : Ψ y' ∈ U := hy'WU.2
      have hcoord : Φ (Ψ y') ⟨0, hn⟩ = ε / 2 := by
        rw [hR hy'V]
        simp [y', e₀, ← hzero]
      have hΨy'Ω : Ψ y' ∈ Ω := (hchart (Ψ y') hΨy'U).mpr (by rw [hcoord]; linarith)
      exact ⟨Ψ y', hΨy'W, hΨy'Ω⟩
    · exact subset_closure ((hchart x hxU).mpr hpos)

private theorem iteratedFDeriv_two_comp_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : E → F) (y : E) :
    iteratedFDeriv ℝ 2 (fun z ↦ Ψ (-z)) y = iteratedFDeriv ℝ 2 Ψ (-y) := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.neg ℝ
  have hcomp : (fun z ↦ Ψ (-z)) = Ψ ∘ g := rfl
  rw [hcomp, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  have hpre : (g ⁻¹' (Set.univ : Set E)) = Set.univ := rfl
  have hrew := g.iteratedFDerivWithin_comp_right Ψ uniqueDiffOn_univ (Set.mem_univ (g y)) 2
  rw [hpre] at hrew
  rw [hrew]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, g,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.neg_apply]
  have hfun : (fun i : Fin 2 ↦ -v i) = fun i : Fin 2 ↦ (-1 : ℝ) • v i := by
    ext i
    simp
  rw [hfun, ContinuousMultilinearMap.map_smul_univ]
  simp

private theorem frontier_subset_frontier_annularRegion_outer {E : Type*} [TopologicalSpace E]
    {D ω : Set E} (hD : IsOpen D) (hsub : closure ω ⊆ D) :
    frontier D ⊆ frontier (annularRegion D ω) := by
  intro x hx
  have hxnotD : x ∉ D := by
    rw [← hD.interior_eq]
    exact hx.2
  have hxnotcl : x ∉ closure ω := fun h ↦ hxnotD (hsub h)
  rw [frontier, (isOpen_annularRegion hD).interior_eq]
  refine ⟨?_, fun hmem ↦ hxnotD (annularRegion_subset D ω hmem)⟩
  rw [_root_.mem_closure_iff]
  intro U hU hxU
  have hopen : IsOpen (U \ closure ω) := hU.sdiff isClosed_closure
  obtain ⟨y, ⟨hyU, hynotcl⟩, hyD⟩ :=
    _root_.mem_closure_iff.mp hx.1 (U \ closure ω) hopen ⟨hxU, hxnotcl⟩
  exact ⟨y, hyU, mem_annularRegion_iff.mpr ⟨hyD, hynotcl⟩⟩

/-- If `D` and `ω` are `C^{2,α}` domains with `closure ω ⊆ D` and nonempty annular region
`D \ closure ω`, then `annularRegion D ω` is a `C^{2,α}` domain. -/
theorem isC2AlphaDomain_annularRegion {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : TauCeti.PDE.IsC2AlphaDomain hn D α)
    (hω : TauCeti.PDE.IsC2AlphaDomain hn ω α)
    (hsub : closure ω ⊆ D) (hne : (annularRegion D ω).Nonempty) :
    TauCeti.PDE.IsC2AlphaDomain hn (annularRegion D ω) α := by
  rw [TauCeti.PDE.isC2AlphaDomain_iff]
  refine ⟨isOpen_annularRegion hD.isOpen, hD.isBounded.subset (annularRegion_subset D ω), hne,
    fun x₀ hx₀ ↦ ?_⟩
  rw [frontier_annularRegion_eq hD.isOpen hω.isOpen hsub hω.interior_closure_eq] at hx₀
  rcases hx₀ with hx₀D | hx₀ω
  · obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦhol, hΨhol, hchart⟩ :=
      ((TauCeti.PDE.isC2AlphaDomain_iff hn D α).mp hD).2.2.2 x₀ hx₀D
    let U' : Set (EuclideanSpace ℝ (Fin n)) := U \ closure ω
    let V' : Set (EuclideanSpace ℝ (Fin n)) := V ∩ Ψ ⁻¹' U'
    have hU' : IsOpen U' := hU.sdiff isClosed_closure
    have hV' : IsOpen V' := hΨcd.continuousOn.isOpen_inter_preimage hV hU'
    have hx₀notD : x₀ ∉ D := by
      rw [← hD.isOpen.interior_eq]
      exact hx₀D.2
    have hx₀U' : x₀ ∈ U' := ⟨hx₀U, fun h ↦ hx₀notD (hsub h)⟩
    refine ⟨U', V', Φ, Ψ, K, hU', hV', hx₀U', ?_, ?_, hL.mono Set.sdiff_subset,
      hR.mono inter_subset_left, hΦcd.mono Set.sdiff_subset, hΨcd.mono inter_subset_left,
      hΦhol.mono Set.sdiff_subset, hΨhol.mono inter_subset_left, ?_⟩
    · intro x hx
      refine ⟨hΦUV hx.1, ?_⟩
      change Ψ (Φ x) ∈ U'
      rw [hL hx.1]
      exact hx
    · intro y hy
      exact hy.2
    · intro x hx
      rw [mem_annularRegion_iff]
      exact ⟨fun h ↦ (hchart x hx.1).mp h.1, fun h ↦ ⟨(hchart x hx.1).mpr h, hx.2⟩⟩
  · obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦhol, hΨhol, hchart⟩ :=
      ((TauCeti.PDE.isC2AlphaDomain_iff hn ω α).mp hω).2.2.2 x₀ hx₀ω
    let U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ D
    let V' : Set (EuclideanSpace ℝ (Fin n)) := Neg.neg ⁻¹' (V ∩ Ψ ⁻¹' U')
    let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -Φ x
    let Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ (-y)
    have hU' : IsOpen U' := hU.inter hD.isOpen
    have hV' : IsOpen V' :=
      (hΨcd.continuousOn.isOpen_inter_preimage hV hU').preimage continuous_neg
    have hx₀U' : x₀ ∈ U' := ⟨hx₀U, hsub (frontier_subset_closure hx₀ω)⟩
    have hΦ'UV' : MapsTo Φ' U' V' := fun x hx ↦ by
      change -(-Φ x) ∈ V ∧ Ψ (-(-Φ x)) ∈ U'
      rw [neg_neg, hL hx.1]
      exact ⟨hΦUV hx.1, hx⟩
    have hΨ'VU' : MapsTo Ψ' V' U' := fun y hy ↦ hy.2
    have hL' : LeftInvOn Ψ' Φ' U' := fun x hx ↦ by
      simp [Φ', Ψ', hL hx.1]
    have hR' : RightInvOn Ψ' Φ' V' := fun y hy ↦ by
      simp [Φ', Ψ', hR hy.1]
    have hΦ'cd : ContDiffOn ℝ 2 Φ' U' := (hΦcd.mono inter_subset_left).neg
    have hΨ'cd : ContDiffOn ℝ 2 Ψ' V' := hΨcd.comp contDiffOn_id.neg (fun y hy ↦ hy.1)
    have hΦ'hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ') U' := by
      intro x₁ hx₁ x₂ hx₂
      have h1 : iteratedFDeriv ℝ 2 Φ' x₁ = -iteratedFDeriv ℝ 2 Φ x₁ :=
        iteratedFDeriv_neg_apply (f := Φ)
      have h2 : iteratedFDeriv ℝ 2 Φ' x₂ = -iteratedFDeriv ℝ 2 Φ x₂ :=
        iteratedFDeriv_neg_apply (f := Φ)
      rw [h1, h2, edist_neg_neg]
      exact hΦhol x₁ hx₁.1 x₂ hx₂.1
    have hΨ'hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ') V' := by
      intro y₁ hy₁ y₂ hy₂
      rw [iteratedFDeriv_two_comp_neg Ψ y₁, iteratedFDeriv_two_comp_neg Ψ y₂]
      simpa [edist_neg_neg] using hΨhol (-y₁) hy₁.1 (-y₂) hy₂.1
    have hchart' : ∀ x ∈ U', x ∈ annularRegion D ω ↔ 0 < Φ' x ⟨0, hn⟩ := fun x hx ↦ by
      have hcl := mem_closure_iff_nonneg_of_chart hU hV hΦUV hL hR
        hΦcd.continuousOn hΨcd.continuousOn hchart hx.1
      rw [mem_annularRegion_iff]
      simp only [Φ', PiLp.neg_apply, Left.neg_pos_iff]
      constructor
      · rintro ⟨_, hxnotcl⟩
        by_contra hnn
        push Not at hnn
        exact hxnotcl (hcl.mpr hnn)
      · intro hneg
        refine ⟨hx.2, fun hxcl ↦ ?_⟩
        have hnn := hcl.mp hxcl
        linarith
    exact ⟨U', V', Φ', Ψ', K, hU', hV', hx₀U', hΦ'UV', hΨ'VU', hL', hR', hΦ'cd, hΨ'cd,
      hΦ'hol, hΨ'hol, hchart'⟩

/-- The annular region of an admissible `C^{2,α}` inclusion is a `C^{2,α}` domain. -/
theorem IsAdmissibleC2AlphaInclusion.isC2AlphaDomain_annularRegion {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω) :
    TauCeti.PDE.IsC2AlphaDomain hn (annularRegion D ω) α :=
  FreeBoundary.isC2AlphaDomain_annularRegion h.isC2AlphaDomain_outer h.isC2AlphaDomain_inner
    h.closure_subset h.nonempty_annularRegion

/-- On the outer boundary `frontier D`, the outward unit normal of `annularRegion D ω` agrees with
the outward unit normal of `D`. -/
theorem c1OutwardNormal_annularRegion_outer {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : TauCeti.PDE.IsC1Domain hn D) (hsub : closure ω ⊆ D)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier D) :
    TauCeti.PDE.c1OutwardNormal hn (annularRegion D ω) z =
      TauCeti.PDE.c1OutwardNormal hn D z := by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((TauCeti.PDE.isC1Domain_iff hn D).mp hD).2.2.2 z hz
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U \ closure ω
  let V' : Set (EuclideanSpace ℝ (Fin n)) := V ∩ Ψ ⁻¹' U'
  have hU' : IsOpen U' := hU.sdiff isClosed_closure
  have hV' : IsOpen V' := hΨcd.continuousOn.isOpen_inter_preimage hV hU'
  have hznotD : z ∉ D := by
    rw [← hD.isOpen.interior_eq]
    exact hz.2
  have hzU' : z ∈ U' := ⟨hzU, fun h ↦ hznotD (hsub h)⟩
  have hΦ'UV' : MapsTo Φ U' V' := fun x hx ↦ by
    refine ⟨hΦUV hx.1, ?_⟩
    change Ψ (Φ x) ∈ U'
    rw [hL hx.1]
    exact hx
  have hchart' : ∀ x ∈ U', x ∈ annularRegion D ω ↔ 0 < Φ x ⟨0, hn⟩ := fun x hx ↦ by
    rw [mem_annularRegion_iff]
    exact ⟨fun h ↦ (hchart x hx.1).mp h.1, fun h ↦ ⟨(hchart x hx.1).mpr h, hx.2⟩⟩
  have hzf : z ∈ frontier (annularRegion D ω) :=
    frontier_subset_frontier_annularRegion_outer hD.isOpen hsub hz
  rw [TauCeti.PDE.c1OutwardNormal_eq_of_chart (isOpen_annularRegion hD.isOpen) hU' hV' hΦ'UV'
      (fun _ hy ↦ hy.2) (hL.mono Set.sdiff_subset) (hR.mono inter_subset_left)
      (hΦcd.mono Set.sdiff_subset) (hΨcd.mono inter_subset_left) hchart' hzU' hzf,
    TauCeti.PDE.c1OutwardNormal_eq_of_chart hD.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd
      hchart hzU hz]

/-- On the inner boundary `frontier ω`, the outward unit normal of `annularRegion D ω` is the
negation of the outward unit normal of `ω`. -/
theorem c1OutwardNormal_annularRegion_inner {n : ℕ} {hn : 0 < n}
    {D ω : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) (hω : TauCeti.PDE.IsC1Domain hn ω) (hsub : closure ω ⊆ D)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier ω) :
    TauCeti.PDE.c1OutwardNormal hn (annularRegion D ω) z =
      -TauCeti.PDE.c1OutwardNormal hn ω z := by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((TauCeti.PDE.isC1Domain_iff hn ω).mp hω).2.2.2 z hz
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ D
  let V' : Set (EuclideanSpace ℝ (Fin n)) := Neg.neg ⁻¹' (V ∩ Ψ ⁻¹' U')
  let Φ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -Φ x
  let Ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ (-y)
  have hU' : IsOpen U' := hU.inter hD
  have hV' : IsOpen V' :=
    (hΨcd.continuousOn.isOpen_inter_preimage hV hU').preimage continuous_neg
  have hzU' : z ∈ U' := ⟨hzU, hsub (frontier_subset_closure hz)⟩
  have hΦ'UV' : MapsTo Φ' U' V' := fun x hx ↦ by
    change -(-Φ x) ∈ V ∧ Ψ (-(-Φ x)) ∈ U'
    rw [neg_neg, hL hx.1]
    exact ⟨hΦUV hx.1, hx⟩
  have hΨ'VU' : MapsTo Ψ' V' U' := fun _ hy ↦ hy.2
  have hL' : LeftInvOn Ψ' Φ' U' := fun x hx ↦ by simp [Φ', Ψ', hL hx.1]
  have hR' : RightInvOn Ψ' Φ' V' := fun y hy ↦ by simp [Φ', Ψ', hR hy.1]
  have hΦ'cd : ContDiffOn ℝ 1 Φ' U' := (hΦcd.mono inter_subset_left).neg
  have hΨ'cd : ContDiffOn ℝ 1 Ψ' V' := hΨcd.comp contDiffOn_id.neg (fun _ hy ↦ hy.1)
  have hchart' : ∀ x ∈ U', x ∈ annularRegion D ω ↔ 0 < Φ' x ⟨0, hn⟩ := fun x hx ↦ by
    have hcl := mem_closure_iff_nonneg_of_chart hU hV hΦUV hL hR
      hΦcd.continuousOn hΨcd.continuousOn hchart hx.1
    rw [mem_annularRegion_iff]
    simp only [Φ', PiLp.neg_apply, Left.neg_pos_iff]
    constructor
    · rintro ⟨_, hxnotcl⟩
      by_contra hnn
      push Not at hnn
      exact hxnotcl (hcl.mpr hnn)
    · intro hneg
      refine ⟨hx.2, fun hxcl ↦ ?_⟩
      have hnn := hcl.mp hxcl
      linarith
  have hzf : z ∈ frontier (annularRegion D ω) := by
    rw [frontier_annularRegion_eq hD hω.isOpen hsub hω.interior_closure_eq]
    exact Or.inr hz
  rw [TauCeti.PDE.c1OutwardNormal_eq_of_chart (isOpen_annularRegion hD) hU' hV' hΦ'UV' hΨ'VU'
      hL' hR' hΦ'cd hΨ'cd hchart' hzU' hzf,
    TauCeti.PDE.c1OutwardNormal_eq_of_chart hω.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd
      hchart hzU hz]
  have hfn : (fun w ↦ Φ' w ⟨0, hn⟩) = -(fun w ↦ Φ w ⟨0, hn⟩) := by
    ext w
    simp [Φ']
  rw [hfn, TauCeti.gradient_neg, norm_neg, smul_neg, neg_neg]

/-- Outer-boundary outward unit normal specialization for an admissible `C^{2,α}` inclusion. -/
theorem IsAdmissibleC2AlphaInclusion.c1OutwardNormal_outer {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier D) :
    TauCeti.PDE.c1OutwardNormal hn (annularRegion D ω) z =
      TauCeti.PDE.c1OutwardNormal hn D z :=
  c1OutwardNormal_annularRegion_outer h.isC2AlphaDomain_outer.isC11Domain.isC1Domain
    h.closure_subset hz

/-- Inner-boundary outward unit normal specialization for an admissible `C^{2,α}` inclusion. -/
theorem IsAdmissibleC2AlphaInclusion.c1OutwardNormal_inner {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {D ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsAdmissibleC2AlphaInclusion hn α D ω)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier ω) :
    TauCeti.PDE.c1OutwardNormal hn (annularRegion D ω) z =
      -TauCeti.PDE.c1OutwardNormal hn ω z :=
  c1OutwardNormal_annularRegion_inner h.isC2AlphaDomain_outer.isOpen
    h.isC2AlphaDomain_inner.isC11Domain.isC1Domain h.closure_subset hz

end Geometry

/-! ### Non-degenerate witness and sharpness counterexamples -/

section Examples

/-- In dimension `n ≥ 2`, the annular region between concentric open balls `B(c, R)` and `B(c, r)`
with `0 < r < R` is connected. -/
theorem isConnected_annularRegion_balls {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsConnected (annularRegion (Metric.ball c R) (Metric.ball c r)) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  have hS : IsConnected (Set.Ioo r R ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (isConnected_Ioo hR).prod (isConnected_sphere hrank 0 zero_le_one)
  let f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p ↦ c + p.1 • p.2
  have hf : Continuous f := continuous_const.add (continuous_fst.smul continuous_snd)
  have himg : f '' (Set.Ioo r R ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      annularRegion (Metric.ball c R) (Metric.ball c r) := by
    ext x
    rw [mem_annularRegion_iff, closure_ball c hr.ne', Metric.mem_ball, Metric.mem_closedBall,
      not_le]
    constructor
    · rintro ⟨⟨t, u⟩, ⟨⟨hrt, htR⟩, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      have hdist : dist (c + t • u) c = t := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (hr.trans hrt).le]
      rw [hdist]
      exact ⟨htR, hrt⟩
    · rintro ⟨hxR, hxr⟩
      have hpos : 0 < ‖x - c‖ := by
        rw [← dist_eq_norm]
        exact hr.trans hxr
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simpa [dist_eq_norm] using hxr
      · simpa [dist_eq_norm] using hxR
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      · simp [f, smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hS.image f hf.continuousOn

/-- Concentric open balls `B(c, R)` and `B(c, r)` (`0 < r < R`) in `ℝⁿ` (`n ≥ 2`) form an
admissible `C^{2,α}` inclusion for every `α ≤ 1`. -/
theorem isAdmissibleC2AlphaInclusion_concentricBalls {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {α : ℝ≥0} (hα : α ≤ 1) :
    IsAdmissibleC2AlphaInclusion (by omega : 0 < n) α (Metric.ball c R) (Metric.ball c r) := by
  rw [isAdmissibleC2AlphaInclusion_iff]
  refine ⟨TauCeti.PDE.isC2AlphaDomain_ball (by omega) c (hr.trans hR) hα,
    TauCeti.PDE.isC2AlphaDomain_ball (by omega) c hr hα,
    (convex_ball c R).isSimplyConnected (Metric.nonempty_ball.mpr (hr.trans hR)),
    (convex_ball c r).isSimplyConnected (Metric.nonempty_ball.mpr hr),
    closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR),
    isConnected_annularRegion_balls hn c hr hR⟩

/-- In dimension `1`, concentric open balls `B(0, R)` and `B(0, r)` (`0 < r < R`) do not form an
admissible `C^{2,α}` inclusion because the annular region is disconnected. -/
theorem not_isAdmissibleC2AlphaInclusion_concentricBalls_dim1 {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (α : ℝ≥0) :
    ¬ IsAdmissibleC2AlphaInclusion zero_lt_one α
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) := by
  intro h
  have hconn := h.isConnected_annularRegion.isPreconnected
  let A : Set (EuclideanSpace ℝ (Fin 1)) :=
    annularRegion (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)
  let U₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
  let U₂ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hU₂ : IsOpen U₂ := isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
  have hcov : A ⊆ U₁ ∪ U₂ := by
    intro x hx
    rw [mem_annularRegion_iff, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) hr.ne',
      Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hne : x 0 ≠ 0 := by
      intro h0
      have hxzero : x = 0 := by
        ext i
        fin_cases i
        exact h0
      rw [hxzero, norm_zero] at hx
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  let m : ℝ := (r + R) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hm_gt : r < m := by dsimp [m]; linarith
  have hm_lt : m < R := by dsimp [m]; linarith
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 m
  have hx₁_norm : ‖x₁‖ = m := by
    simp [x₁, PiLp.norm_single, Real.norm_of_nonneg hm_pos.le]
  have hx₁_mem : x₁ ∈ A := by
    rw [mem_annularRegion_iff, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) hr.ne',
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, hx₁_norm]
    exact ⟨hm_lt, not_le.mpr hm_gt⟩
  have hx₂_mem : -x₁ ∈ A := by
    rw [mem_annularRegion_iff, closure_ball (0 : EuclideanSpace ℝ (Fin 1)) hr.ne',
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, norm_neg, hx₁_norm]
    exact ⟨hm_lt, not_le.mpr hm_gt⟩
  have hne₁ : (A ∩ U₁).Nonempty := ⟨x₁, hx₁_mem, by simp [U₁, x₁, hm_pos]⟩
  have hne₂ : (A ∩ U₂).Nonempty := ⟨-x₁, hx₂_mem, by simp [U₂, x₁, hm_pos]⟩
  obtain ⟨z, -, hz₁, hz₂⟩ := hconn U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  exact lt_asymm (show 0 < z 0 from hz₁) (show z 0 < 0 from hz₂)

/-- No set `D` forms an admissible `C^{2,α}` inclusion with itself. -/
theorem not_isAdmissibleC2AlphaInclusion_self {n : ℕ} (hn : 0 < n) (α : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ IsAdmissibleC2AlphaInclusion hn α D D := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty_annularRegion
  rw [mem_annularRegion_iff] at hx
  exact hx.2 (subset_closure hx.1)

end Examples

end FreeBoundary
